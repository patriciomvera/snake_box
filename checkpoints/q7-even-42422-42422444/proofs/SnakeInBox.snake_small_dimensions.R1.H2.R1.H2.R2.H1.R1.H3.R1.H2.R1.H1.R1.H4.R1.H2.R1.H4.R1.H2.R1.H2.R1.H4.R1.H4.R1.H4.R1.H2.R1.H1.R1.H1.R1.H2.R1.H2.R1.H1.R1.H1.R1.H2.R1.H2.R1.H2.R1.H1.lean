import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s31448 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1080943082922860560) (lf 1108000970611015762) (lf 548869)) (node (lf 97318524477583) (lf 8855256902879259574312) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439662223) (lf 135247849357345) (lf 122609439662223) (lf 122609439662223)) (node (lf 8121147509) (lf 891790796242845710) (lf 8121147509) (lf 8121147509))) (node (node (lf 113811198713999) (lf 1135019264605519939) (lf 113811198713999) (lf 113811198713999)) (node (lf 93696104730989123407757334) (lf 9150548925446248644652) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 17247928428) (lf 119311441748119) (lf 119311441748119)) (node (lf 3187075) (lf 909818394260586518) (lf 3187075) (lf 3187075))) (node (node (lf 118207768879251) (lf 9371657641756916432920) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124061) (lf 9298239994716249522262) (lf 4094124061) (lf 4094124061)) (node (lf 6241869853) (lf 7748380183268449107976) (lf 6241869853) (lf 6241869853)) (node (lf 3227943) (lf 135253487173658) (lf 3227943) (lf 3227943))) (node (node (lf 29140078370853) (lf 6420241643651337650206) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468216364308684866) (lf 1157562552718147598) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 197920146980936) (lf 891789696731217932) (lf 197920146980936) (lf 197920146980936)) (node (lf 3514795) (lf 7748524314949199642662) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205152083657170948) (lf 954849988058832926) (lf 1071972167820623954) (lf 9740205152083657170948)) (node (lf 3288703017) (lf 9372062974519473537064) (lf 3288703017) (lf 3288703017)) (node (lf 7583965257) (lf 1107976778603741222) (lf 7583965257) (lf 7583965257)) (node (lf 1702429936633724986) (lf 9224119712466432475150) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 44533509398537) (lf 1144046255204073539) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076653869361651925158) (lf 9371864822732938641460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 630578717038575624) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 1071967772055814166) (lf 3514795) (lf 3514795))) (node (node (lf 84628054252200188107210760) (lf 6346391615862070296604) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341807) (lf 88519813054472) (lf 4228341807) (lf 4228341807)) (node (lf 16980353181) (lf 111059802161160) (lf 16980353181) (lf 16980353181)) (node (lf 3227955) (lf 111061814788132) (lf 3227955) (lf 3227955))) (node (node (lf 11678318759) (lf 6862999530218191224862) (lf 11678318759) (lf 11678318759)) (node (lf 13490512009) (lf 88520753315862) (lf 13490512009) (lf 13490512009)) (node (lf 69826438094895) (lf 9224119711366920847372) (lf 69826438094895) (lf 69826438094895)) (node (lf 3342701) (lf 1107976775717978150) (lf 3342701) (lf 3342701)))) (node (node (node (lf 24740152582149) (lf 900814488306475052) (lf 24740152582149) (lf 24740152582149)) (node (lf 1466419) (lf 7822230229749414133804) (lf 1466419) (lf 1466419)) (node (lf 1522266157712302146) (lf 945864778902454305) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 114852675792889672121417788) (lf 111060204748814) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7674638256168252850312) (lf 8043492064049366286352) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639129) (lf 9372062982216054931510) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 909805199181332488) (lf 14564384969) (lf 14564384969)) (node (lf 3277079) (lf 108856349065242) (lf 3277079) (lf 3277079))) (node (node (lf 10478020867438799962124) (lf 8855193845887406506012) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 17114325151) (lf 88520081571852) (lf 17114325151) (lf 17114325151)) (node (lf 14967038159) (lf 7305550241306580729868) (lf 14967038159) (lf 14967038159)) (node (lf 3547567) (lf 945864778902454308) (lf 3547567) (lf 3547567))) (node (node (lf 101166882300070) (lf 9297996769550045495326) (lf 101166882300070) (lf 101166882300070)) (node (lf 59929625468941) (lf 13557047322) (lf 59929625468941) (lf 59929625468941)) (node (lf 111225898279995991998988336) (lf 945866981818122252) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3277175) (lf 1126010969463406642) (lf 3277175) (lf 3277175)))) (node (node (node (lf 918828892453707914) (lf 1144009971319988270) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11363716799950966136882) (lf 9371783753541599313964) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14832804051) (lf 141303217733742) (lf 14832804051) (lf 14832804051)) (node (lf 140204310388927) (lf 945838390623027222) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 98966516727954) (lf 9371765723749927010320) (lf 98966516727954) (lf 98966516727954)) (node (lf 3959840795) (lf 9372026963314640552008) (lf 3959840795) (lf 3959840795)) (node (lf 121510733439179) (lf 945830694041632776) (lf 121510733439179) (lf 121510733439179)) (node (lf 3473693) (lf 891810587452260378) (lf 3473693) (lf 3473693))) (node (node (lf 86441664369572614550798350) (lf 8855274910680699322396) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515697) (lf 88520215707662) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 8781325796003048243212) (lf 1826977) (lf 1826977)) (node (lf 3293523) (lf 1126015363751493668) (lf 3293523) (lf 3293523))) (node (node (lf 7315365933) (lf 9150566932148176764958) (lf 7315365933) (lf 7315365933)) (node (lf 12322920488879407095878) (lf 97859890610209) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 66528440148023) (lf 675618011847245838) (lf 66528440148023) (lf 66528440148023)) (node (lf 3416479) (lf 945864780647383110) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 872488965) (lf 783709902542848024) (lf 135253487173740) (lf 872488965)) (node (lf 131404458746023) (lf 7600959370658021179432) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781587041621250719886) (lf 141304022384676) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140754200477880) (lf 1071934784022020110) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 113811198828687) (lf 1117005965339246659) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802102669479) (lf 9371927868729675431980) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976631495) (lf 141304022384748) (lf 122609976631495) (lf 122609976631495)) (node (lf 3252619) (lf 7305712376390724501526) (lf 3252619) (lf 3252619))) (node (node (lf 100615985488019) (lf 6641602569237720039448) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107741) (lf 9298276037806919712880) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 7305712368694143107080) (lf 8389369933) (lf 8389369933)) (node (lf 3408169) (lf 115456506216474) (lf 3408169) (lf 3408169))) (node (node (lf 1315079681447624741) (lf 7895981169550786134046) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117661570236615) (lf 1157516373765963798) (lf 117661570236615) (lf 117661570236615)) (node (lf 68727060930637) (lf 1071933684510392332) (lf 68727060930637) (lf 68727060930637)) (node (lf 3228003) (lf 945866983562952742) (lf 3228003) (lf 3228003)))) (node (node (node (lf 110512261243017) (lf 1144001175226966046) (lf 1126030756914511980) (lf 110512261243017)) (node (lf 7583703081) (lf 7527055302971760164908) (lf 7583703081) (lf 7583703081)) (node (lf 14027448521) (lf 111062620839986) (lf 14027448521) (lf 14027448521)) (node (lf 139654890217690) (lf 801718806245687310) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 82209907429036952849055752) (lf 5829873768000938803216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653868811560468630) (lf 9150422830154240180278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 909804099669688328) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 945838392368316438) (lf 3211529) (lf 3211529))) (node (node (lf 12416393353) (lf 6862900449926877265948) (lf 12416393353) (lf 12416393353)) (node (lf 8523341879) (lf 111059801481224) (lf 8523341879) (lf 8523341879)) (node (lf 8523604059) (lf 8781596009781667708936) (lf 8523604059) (lf 8523604059)) (node (lf 3391797) (lf 91267250044964) (lf 3391797) (lf 3391797))) (node (node (lf 26940786663461) (lf 7379517371482252951582) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564270217) (lf 2416189466) (lf 14564270217) (lf 14564270217)) (node (lf 140203907735759) (lf 801717706734059532) (lf 140203907735759) (lf 140203907735759)) (node (lf 3309935) (lf 909835988325941298) (lf 3309935) (lf 3309935)))) (node (node (node (lf 42334217805837) (lf 963864884029186092) (lf 42334217805837) (lf 42334217805837)) (node (lf 168229171806259) (lf 9150395803058917769260) (lf 168229171806259) (lf 168229171806259)) (node (lf 119861130461395) (lf 108862456561734) (lf 119861130461395) (lf 119861130461395)) (node (lf 140754468946108) (lf 1126010967047487502) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1728659) (lf 6641602564839673528336) (lf 1728659) (lf 1728659)) (node (lf 16711622837) (lf 8043744288718243676218) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 675614713312362504) (lf 16711885013) (lf 16711885013)) (node (lf 3424537) (lf 130849265975322) (lf 3424537) (lf 3424537))) (node (node (lf 14832345229) (lf 9297933718055750565916) (lf 14832345229) (lf 14832345229)) (node (lf 1056825) (lf 891801246301208588) (lf 1056825) (lf 1056825)) (node (lf 14966972575) (lf 8781289767206029213708) (lf 14966972575) (lf 14966972575)) (node (lf 3260743) (lf 1107994367903711268) (lf 3260743) (lf 3260743))) (node (node (lf 101166882300040) (lf 7896125284738862252062) (lf 101166882300040) (lf 101166882300040)) (node (lf 14027432139) (lf 17247862810) (lf 14027432139) (lf 14027432139)) (node (lf 1153054011731607728) (lf 1107996568403755020) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3424633) (lf 97864320385074) (lf 3424633) (lf 3424633)))) (node (node (node (lf 43432789811215) (lf 1116992771199623222) (lf 43432789811215) (lf 43432789811215)) (node (lf 103366442524850) (lf 9150485875051465343020) (lf 103366442524850) (lf 103366442524850)) (node (lf 1810645) (lf 137452510461985) (lf 1810645) (lf 1810645)) (node (lf 9445881521099197104318) (lf 1107967979624284182) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 116560313417880) (lf 9372026932528314974224) (lf 116560313417880) (lf 116560313417880)) (node (lf 94905178124558541550665754) (lf 9298086866831360507980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003676356819) (lf 1125974681820807176) (lf 138003676356819) (lf 138003676356819)) (node (lf 3408159) (lf 1107983372787269658) (lf 3408159) (lf 3408159))) (node (node (lf 999903581619609750) (lf 8043681221830785957916) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 2105521) (lf 801729253887852558) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 747674506507796492) (lf 1810593) (lf 1810593)) (node (lf 3359063) (lf 130849669234724) (lf 3359063) (lf 3359063))) (node (node (lf 12617908397) (lf 9298239963929923944478) (lf 12617908397) (lf 12617908397)) (node (lf 114912858300615) (lf 108860308766756) (lf 114912858300615) (lf 114912858300615)) (node (lf 1684412239320891446) (lf 8781325797102559870990) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3359103) (lf 9224317901636362715206) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1122313) (lf 711654507528044572) (lf 1126030762283319406) (lf 1122313)) (node (lf 1071953480082833550) (lf 8855364989270316662824) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1712209) (lf 111061815533606) (lf 1712209) (lf 1712209)) (node (lf 2056315) (lf 6567788565847425204238) (lf 2056315) (lf 2056315))) (node (node (lf 927837191354318991) (lf 1117009263874179139) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135802505322675) (lf 9298276000423524368428) (lf 135802505322675) (lf 135802505322675)) (node (lf 118211661586583) (lf 1157560360137310318) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 8781451902290172985366) (lf 3318163) (lf 3318163))) (node (node (lf 963870386017198226) (lf 9371765728147973521432) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16980091067) (lf 10805583898) (lf 16980091067) (lf 16980091067)) (node (lf 14832853197) (lf 909835985507368968) (lf 14832853197) (lf 14832853197)) (node (lf 3260715) (lf 135247849947162) (lf 3260715) (lf 3260715))) (node (node (lf 1368103) (lf 9297933719155262193694) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 111061480161302) (lf 1646665) (lf 1646665)) (node (lf 1639378441600868428) (lf 6567788564747913576460) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3178857) (lf 1107996570148585510) (lf 3178857) (lf 3178857)))) (node (node (node (lf 109962438312073) (lf 900812289283219496) (lf 109962438312073) (lf 109962438312073)) (node (lf 11879702673) (lf 9150368781461153497132) (lf 11879702673) (lf 11879702673)) (node (lf 16174948557) (lf 141299190431794) (lf 16174948557) (lf 16174948557)) (node (lf 139654822838458) (lf 9224173755661961019406) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 114908697059465) (lf 7600761199080276983824) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639543) (lf 9371864823832450269238) (lf 8120639543) (lf 8120639543)) (node (lf 5973401625) (lf 630578722407284744) (lf 5973401625) (lf 5973401625)) (node (lf 3244303) (lf 1071939182069121046) (lf 3244303) (lf 3244303))) (node (node (lf 50029859676187) (lf 7895918118056491204636) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325103) (lf 88519813791752) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 74774576201736) (lf 6376054815) (lf 6376054815)) (node (lf 3391803) (lf 111062620192804) (lf 3391803) (lf 3391803))) (node (node (lf 3825541159) (lf 9150404802561591132190) (lf 3825541159) (lf 3825541159)) (node (lf 120410282221707) (lf 141298384551962) (lf 120410282221707) (lf 120410282221707)) (node (lf 139654084813006) (lf 9224173754562449391628) (lf 139654084813006) (lf 139654084813006)) (node (lf 3506545) (lf 891810590539431986) (lf 3506545) (lf 3506545)))) (node (node (node (lf 86321394720907) (lf 1135001672419401772) (lf 86321394720907) (lf 86321394720907)) (node (lf 102266796671155) (lf 9371765739143089799212) (lf 102266796671155) (lf 102266796671155)) (node (lf 1744981) (lf 108862456627270) (lf 1744981) (lf 1744981)) (node (lf 2089087) (lf 9076743918260092289038) (lf 2089087) (lf 2089087))) (node (node (lf 10537345171) (lf 7895981161854204739600) (lf 10537345171) (lf 10537345171)) (node (lf 1531963) (lf 9371927876426256826426) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 7748308125674411048968) (lf 16711884953) (lf 16711884953)) (node (lf 3195163) (lf 891803990382395418) (lf 3195163) (lf 3195163))) (node (node (lf 17044242358287) (lf 7600842270470639566876) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564857) (lf 1157540562351046668) (lf 1564857) (lf 1564857)) (node (lf 1056863) (lf 675616911664529420) (lf 1056863) (lf 1056863)) (node (lf 3391821) (lf 130855440597028) (lf 3391821) (lf 3391821))) (node (node (lf 19998818348) (lf 9298077834343338311710) (lf 19998818348) (lf 19998818348)) (node (lf 121509793849485) (lf 10805477402) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528305913909) (lf 945832895347048460) (lf 66528305913909) (lf 66528305913909)) (node (lf 3187075) (lf 9224443991430813040690) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1216014782356914191) (lf 1135009369000796218) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 65424767508503) (lf 9371864818334892130348) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003847) (lf 1071972170840522834) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056893) (lf 111060741029910) (lf 1056893) (lf 1056893))) (node (node (lf 47832447000599) (lf 8043483061248158040088) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126004373065261234) (lf 9372026965513663807564) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1126021967399051474) (lf 945830694041714696) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3178789) (lf 1071965570347876378) (lf 3178789) (lf 3178789))) (node (node (lf 270367) (lf 8855419025868775440412) (lf 270367) (lf 270367)) (node (lf 680003) (lf 945844441963970574) (lf 680003) (lf 680003)) (node (lf 2105553) (lf 945832893064888332) (lf 2105553) (lf 2105553)) (node (lf 3391835) (lf 137447141703716) (lf 3391835) (lf 3391835))) (node (node (lf 103365905588364) (lf 6641602578033813061672) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912858267791) (lf 13557047332) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905775308983) (lf 747675606019424270) (lf 136905775308983) (lf 136905775308983)) (node (lf 3539327) (lf 1126008766681940038) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 40134926016521) (lf 756691603313459230) (lf 1071972167417954386) (lf 40134926016521)) (node (lf 1450033) (lf 9150548923247225389096) (lf 1450033) (lf 1450033)) (node (lf 5436465169) (lf 141298385125414) (lf 5436465169) (lf 5436465169)) (node (lf 69827243499579) (lf 747675610717143054) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 44531361898509) (lf 1135026961187029059) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015642742935) (lf 9297996778346138517550) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068439) (lf 1157562559697469558) (lf 135804653068439) (lf 135804653068439)) (node (lf 3424517) (lf 8781541974282720559126) (lf 3424517) (lf 3424517))) (node (node (lf 31337759301641) (lf 9371909843336049639448) (lf 31337759301641) (lf 31337759301641)) (node (lf 12684992669) (lf 725156514947497992) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 9076689871766028861448) (lf 16980353237) (lf 16980353237)) (node (lf 3457327) (lf 137447141703706) (lf 3457327) (lf 3457327))) (node (node (lf 161631833489447) (lf 7895990176750040891422) (lf 161631833489447) (lf 161631833489447)) (node (lf 5436416009) (lf 88520753250326) (lf 5436416009) (lf 5436416009)) (node (lf 1957999) (lf 747674511205515276) (lf 1957999) (lf 1957999)) (node (lf 3342697) (lf 945847188998209574) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13624270987) (lf 1134999473396146216) (lf 13624270987) (lf 13624270987)) (node (lf 16174686381) (lf 6862999537914772619308) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 1157560356110778418) (lf 16174948497) (lf 16174948497)) (node (lf 68727732019261) (lf 8781541969884674048014) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 114910844559497) (lf 6346391609265000529936) (lf 114910844559497) (lf 114910844559497)) (node (lf 8120639529) (lf 9150548930943806783542) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 639585916293333000) (lf 8120901705) (lf 8120901705)) (node (lf 3457297) (lf 9224443976037650251798) (lf 3457297) (lf 3457297))) (node (node (lf 1270064574955225115) (lf 9297870667660967264284) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12819292319) (lf 1157507577001721868) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 639588114645499916) (lf 14967070935) (lf 14967070935)) (node (lf 3440961) (lf 97864319909924) (lf 3440961) (lf 3440961))) (node (node (lf 89462576903014139050622984) (lf 7896044219945569435678) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 113263389532298) (lf 108862456250394) (lf 113263389532298) (lf 113263389532298)) (node (lf 139654017433774) (lf 8781541968785162420236) (lf 139654017433774) (lf 139654017433774)) (node (lf 3162487) (lf 111062620667954) (lf 3162487) (lf 3162487)))) (node (node (node (lf 112710479093899) (lf 918829986596020270) (lf 112710479093899) (lf 112710479093899)) (node (lf 1482805) (lf 8043618180232095678508) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711230546) (lf 115462278226002) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 115457138711701987074490430) (lf 82465788215318) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 14295670931) (lf 9297933711458680799248) (lf 14295670931) (lf 14295670931)) (node (lf 34638576115739) (lf 9150512912042392404040) (lf 34638576115739) (lf 34638576115739)) (node (lf 67626341195803) (lf 74769206820872) (lf 67626341195803) (lf 67626341195803)) (node (lf 3326235) (lf 1071947978161569818) (lf 3326235) (lf 3326235))) (node (node (lf 52228882915343) (lf 7379535384781250838556) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548473) (lf 1107974028415385612) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 7305586270103599759372) (lf 1827037) (lf 1827037)) (node (lf 3457359) (lf 115455969345572) (lf 3457359) (lf 3457359))) (node (node (lf 3288703013) (lf 8855401012569777553438) (lf 3288703013) (lf 3288703013)) (node (lf 1695823) (lf 137449758998554) (lf 1695823) (lf 1695823)) (node (lf 1675407238955171892) (lf 76973599457292) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3309947) (lf 1071967775277039686) (lf 3309947) (lf 3309947)))) (node (node (node (lf 96216999387275) (lf 1117002666804314179) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424633258007) (lf 9371873825534146887724) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215151126) (lf 1157560358258262098) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105597) (lf 82471157006358) (lf 2105597) (lf 2105597))) (node (node (lf 1252047979033067543) (lf 7895918115857467949080) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 137451705688242) (lf 9298239990318203011150) (lf 137451705688242) (lf 137451705688242)) (node (lf 1810525) (lf 1107960283042971656) (lf 1810525) (lf 1810525)) (node (lf 3309861) (lf 115462277578778) (lf 3309861) (lf 3309861))) (node (node (lf 1319071) (lf 9372026939125384740892) (lf 1319071) (lf 1319071)) (node (lf 1745101) (lf 1157555955648282638) (lf 1745101) (lf 1745101)) (node (lf 8121098313) (lf 1107962482066145292) (lf 8121098313) (lf 8121098313)) (node (lf 3408225) (lf 7748434242956652068902) (lf 3408225) (lf 3408225))) (node (node (lf 7449600047) (lf 9297933724652820332584) (lf 7449600047) (lf 7449600047)) (node (lf 113813078204559) (lf 17247862820) (lf 113813078204559) (lf 113813078204559)) (node (lf 136356019486902) (lf 945833992576516110) (lf 136356019486902) (lf 136356019486902)) (node (lf 774698305241579536) (lf 1126008766682005574) (lf 774698305241579536) (lf 774698305241579536)))))) (node (node (node (node (node (lf 17314627588) (lf 1116971880478695440) (lf 1126015369120530514) (lf 17314627588)) (node (lf 131403519221927) (lf 9150404808059149271080) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532684431) (lf 135248588226596) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121131097) (lf 111060204158990) (lf 8121131097) (lf 8121131097))) (node (node (lf 96217938911371) (lf 1144026463994478659) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107957927) (lf 9298122878036193493036) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 135250735710316) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195139) (lf 747680008763654166) (lf 3195139) (lf 3195139))) (node (node (lf 100615985504407) (lf 6715371531134182948888) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107771) (lf 9372026971011221946454) (lf 8389107771) (lf 8389107771)) (node (lf 6241820749) (lf 747672312182259720) (lf 6241820749) (lf 6241820749)) (node (lf 3260711) (lf 137452510461978) (lf 3260711) (lf 3260711))) (node (node (lf 24741763391493) (lf 6641602572536254922782) (lf 24741763391493) (lf 24741763391493)) (node (lf 1468220762355195970) (lf 88520752578582) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 197920146980904) (lf 111060069941260) (lf 197920146980904) (lf 197920146980904)) (node (lf 3539297) (lf 891803992932794406) (lf 3539297) (lf 3539297)))) (node (node (node (lf 92919001391241) (lf 1080950779504255006) (lf 9076870056433054236754) (lf 92919001391241)) (node (lf 3288702993) (lf 9372080988917983051816) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 1125991177113255974) (lf 5436416017) (lf 5436416017)) (node (lf 140204713140443) (lf 7305712371992677990414) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 82209907356971112272592904) (lf 1135043453861691459) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9076653869361651925142) (lf 9150666023434607001652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 6124949611188743929864) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 111060741685270) (lf 3547567) (lf 3547567))) (node (node (lf 10330573028833030774792) (lf 6420178592157042720796) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228341791) (lf 88519813136392) (lf 4228341791) (lf 4228341791)) (node (lf 1826911) (lf 1107996568135319560) (lf 1826911) (lf 1826911)) (node (lf 3277107) (lf 945847186716147748) (lf 3277107) (lf 3277107))) (node (node (lf 12215189671) (lf 7896017198347805163550) (lf 12215189671) (lf 12215189671)) (node (lf 114912455614601) (lf 141297311449110) (lf 114912455614601) (lf 114912455614601)) (node (lf 1648386740367253582) (lf 7305712370893166362636) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3211631) (lf 1071947978564812838) (lf 3211631) (lf 3211631)))) (node (node (node (lf 24740957921293) (lf 918828887084392492) (lf 24740957921293) (lf 24740957921293)) (node (lf 32439284441139) (lf 7896017206044386557996) (lf 32439284441139) (lf 32439284441139)) (node (lf 1522266157846519874) (lf 945864784204152902) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 114852675792886373586534460) (lf 1071967771518943246) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7674638256168252833928) (lf 9297870661063897497616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622839) (lf 9372080996614564446262) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 7748272096877392019464) (lf 16711885015) (lf 16711885015)) (node (lf 3293463) (lf 13556285466) (lf 3293463) (lf 3293463))) (node (node (lf 10478164998020239958042) (lf 6641602571436743295004) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516153) (lf 141296639705100) (lf 516153) (lf 516153)) (node (lf 17114587351) (lf 909805199449767948) (lf 17114587351) (lf 17114587351)) (node (lf 3162439) (lf 108858899480612) (lf 3162439) (lf 3162439))) (node (node (lf 96768366002312) (lf 9371783745845017919518) (lf 96768366002312) (lf 96768366002312)) (node (lf 1495254456089575501) (lf 17248632858) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 132507191877809) (lf 111060070531084) (lf 132507191877809) (lf 132507191877809)) (node (lf 3309943) (lf 945853785531105330) (lf 3309943) (lf 3309943)))) (node (node (node (lf 918828892453732493) (lf 1080962874132160564) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11363716799950966136868) (lf 7896107278036934131756) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14832804051) (lf 13557047412) (lf 14832804051) (lf 14832804051)) (node (lf 9445881521099734106334) (lf 82470620053526) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 116558702772370) (lf 8043618164838932889616) (lf 116558702772370) (lf 116558702772370)) (node (lf 8254873651) (lf 9372062992111659581512) (lf 8254873651) (lf 8254873651)) (node (lf 138003542139091) (lf 74774038659080) (lf 138003542139091) (lf 138003542139091)) (node (lf 3490077) (lf 111062620192794) (lf 3490077) (lf 3490077))) (node (node (lf 86441664369572614550765582) (lf 9150422815860589019164) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515681) (lf 88520215789582) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 675616917704327180) (lf 1810649) (lf 1810649)) (node (lf 3342675) (lf 130849266565156) (lf 3342675) (lf 3342675))) (node (node (lf 7315234829) (lf 9298140884738121613342) (lf 7315234829) (lf 7315234829)) (node (lf 12322848423588720590862) (lf 97867339808804) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 69826975031351) (lf 6124994650483552600078) (lf 69826975031351) (lf 69826975031351)) (node (lf 3441021) (lf 8781596043866528170054) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 2483101701) (lf 1080947480969371672) (lf 137452510462060) (lf 2483101701)) (node (lf 131403384938639) (lf 7896107275837910876200) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297806) (lf 801732003941990438) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153058410315055288) (lf 78073110495246) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 783713206245908618) (lf 1135020364117164099) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135802102669463) (lf 9150666019036560490540) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068499) (lf 130852689182830) (lf 135804653068499) (lf 135804653068499)) (node (lf 3260675) (lf 909824991330451478) (lf 3260675) (lf 3260675))) (node (node (lf 118209782210711) (lf 7895990173451506008088) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107381) (lf 9372063014101892137072) (lf 12685107381) (lf 12685107381)) (node (lf 6241755165) (lf 909824990390927368) (lf 6241755165) (lf 6241755165)) (node (lf 3162411) (lf 1126015363751493658) (lf 3162411) (lf 3162411))) (node (node (lf 1315075283132653572) (lf 8043555122140730982430) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 13826064583) (lf 801729254424723478) (lf 13826064583) (lf 13826064583)) (node (lf 68727060930605) (lf 76973598867468) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260771) (lf 111061815361574) (lf 3260771) (lf 3260771)))) (node (node (node (lf 92369178460297) (lf 774711499381112872) (lf 9224480053213180903534) (lf 92369178460297)) (node (lf 7583703057) (lf 7600842279266732589100) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 141300801617970) (lf 16174948559) (lf 16174948559)) (node (lf 139654890217658) (lf 8781451897892126474254) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 79724190736521) (lf 6346382602065745772560) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655861) (lf 8855337975369133785142) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 7748263089678137262088) (lf 5973401685) (lf 5973401685)) (node (lf 3293449) (lf 8781596017478249103382) (lf 3293449) (lf 3293449))) (node (node (lf 14563877001) (lf 7379409283991684235292) (lf 14563877001) (lf 14563877001)) (node (lf 4228243487) (lf 141300801273864) (lf 4228243487) (lf 4228243487)) (node (lf 6376087583) (lf 945830696323792904) (lf 6376087583) (lf 6376087583)) (node (lf 3424565) (lf 1107976775717404708) (lf 3424565) (lf 3424565))) (node (node (lf 22542605918217) (lf 7896026205547059920926) (lf 22542605918217) (lf 22542605918217)) (node (lf 972891882211819656) (lf 10804822042) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140203907735727) (lf 8781451896792614846476) (lf 140203907735727) (lf 140203907735727)) (node (lf 3342703) (lf 7748524321546269409330) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9887652997286160605188) (lf 981879282807103532) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 102816619602099) (lf 9297969755648862617644) (lf 102816619602099) (lf 102816619602099)) (node (lf 117661972979858) (lf 141300532609094) (lf 117661972979858) (lf 117661972979858)) (node (lf 1153060609606779068) (lf 945833994321805326) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12013723795) (lf 6862963493724590800912) (lf 12013723795) (lf 12013723795)) (node (lf 12416524441) (lf 8855419042361449857082) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 6124994647185017716744) (lf 14564368537) (lf 14564368537)) (node (lf 3473689) (lf 7784923162) (lf 3473689) (lf 3473689))) (node (node (lf 14832607389) (lf 9371720694350722990108) (lf 14832607389) (lf 14832607389)) (node (lf 1056817) (lf 111061480079372) (lf 1056817) (lf 1056817)) (node (lf 17114587295) (lf 639588120685297676) (lf 17114587295) (lf 17114587295)) (node (lf 3293511) (lf 1126008766681628708) (lf 3293511) (lf 3293511))) (node (node (lf 3959808045) (lf 8043699237328807100446) (lf 3959808045) (lf 3959808045)) (node (lf 114912724082829) (lf 130849265950746) (lf 114912724082829) (lf 114912724082829)) (node (lf 140753663295664) (lf 1126010966913269772) (lf 140753663295664) (lf 140753663295664)) (node (lf 3449251) (lf 1125997771565662258) (lf 3449251) (lf 3449251)))) (node (node (node (lf 43433863553039) (lf 927843783054745658) (lf 43433863553039) (lf 43433863553039)) (node (lf 1499191) (lf 7600977387255553949740) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 141304023040122) (lf 1761367) (lf 1761367)) (node (lf 9445881518900173848766) (lf 747680004066017302) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1237015) (lf 9372080975723843518480) (lf 1237015) (lf 1237015)) (node (lf 138001394393267) (lf 9371900864724097204300) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003676356811) (lf 801715503818375176) (lf 138003676356811) (lf 138003676356811)) (node (lf 3440927) (lf 111063962533914) (lf 3440927) (lf 3440927))) (node (node (lf 999903581619609742) (lf 8043699236229295472668) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105505) (lf 1157522970298957838) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 801717702841548812) (lf 1777873) (lf 1777873)) (node (lf 3424599) (lf 1108016358136594468) (lf 3424599) (lf 3424599))) (node (node (lf 11812577420) (lf 9372026940224896368670) (lf 11812577420) (lf 11812577420)) (node (lf 131405666967755) (lf 141300532297764) (lf 131405666967755) (lf 131405666967755)) (node (lf 1684415537855774774) (lf 675618017215954958) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3383707) (lf 1071965570348187718) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 13745036271621) (lf 774704902311346204) (lf 135253487173748) (lf 13745036271621)) (node (lf 1071961176731410574) (lf 9150512894450206359592) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465229) (lf 141300801519654) (lf 5436465229) (lf 5436465229)) (node (lf 69827377979483) (lf 7305658328797149446158) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 927837191354310794) (lf 1135023662652096579) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 100617327796375) (lf 9372080991117006307372) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164759) (lf 1126030759531855982) (lf 135804116164759) (lf 135804116164759)) (node (lf 3326211) (lf 909835986446893078) (lf 3326211) (lf 3326211))) (node (node (lf 963870386419859607) (lf 8043618169236979400728) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685058221) (lf 17247862817) (lf 12685058221) (lf 12685058221)) (node (lf 16980353243) (lf 7748524298456525225992) (lf 16980353243) (lf 16980353243)) (node (lf 3309867) (lf 137447141638170) (lf 3309867) (lf 3309867))) (node (node (lf 30239724216359) (lf 9371720695450234617886) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436416071) (lf 141300801388566) (lf 5436416071) (lf 5436416071)) (node (lf 1639378441600868396) (lf 7305658327697637818380) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3211625) (lf 1126010968658100262) (lf 3211625) (lf 3211625)))) (node (node (node (lf 900812294652559497) (lf 918826688061136936) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686383) (lf 9297942734051098345516) (lf 16174686383) (lf 16174686383)) (node (lf 14027432081) (lf 1071954578654478386) (lf 14027432081) (lf 14027432081)) (node (lf 2072701) (lf 909835985910022158) (lf 2072701) (lf 2072701))) (node (node (lf 114910844559503) (lf 8043483056850111528976) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825639449) (lf 9371873831031705026614) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 9076428662987640897544) (lf 5973385289) (lf 5973385289)) (node (lf 3293455) (lf 82471157596182) (lf 3293455) (lf 3293455))) (node (node (lf 50031738724379) (lf 8043492070646436053020) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325087) (lf 1157560353292206088) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 1071931485890396168) (lf 8523604047) (lf 8523604047)) (node (lf 3350935) (lf 945853783786012708) (lf 3350935) (lf 3350935))) (node (node (lf 2751782921) (lf 9297978755151535980574) (lf 2751782921) (lf 2751782921)) (node (lf 120410416439435) (lf 97859890585626) (lf 120410416439435) (lf 120410416439435)) (node (lf 139654084812974) (lf 909835985775804428) (lf 139654084812974) (lf 139654084812974)) (node (lf 3539313) (lf 9076689894855773044786) (lf 3539313) (lf 3539313)))) (node (node (node (lf 95117487743115) (lf 1144008871808360492) (lf 95117487743115) (lf 95117487743115)) (node (lf 100067639189650) (lf 7379535393577343860780) (lf 100067639189650) (lf 100067639189650)) (node (lf 64327403610195) (lf 1107994370789785670) (lf 64327403610195) (lf 64327403610195)) (node (lf 69827243729007) (lf 9224317870850037137422) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 12147957907) (lf 8043555114444149587984) (lf 12147957907) (lf 12147957907)) (node (lf 4094124083) (lf 9372026955618059157562) (lf 4094124083) (lf 4094124083)) (node (lf 1794139) (lf 675614718144200712) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 111061814788122) (lf 3244315) (lf 3244315))) (node (node (lf 34636696870935) (lf 6862999529118679597084) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564849) (lf 141296640294924) (lf 1564849) (lf 1564849)) (node (lf 761945) (lf 675616912335618060) (lf 761945) (lf 761945)) (node (lf 3457357) (lf 13556940836) (lf 3457357) (lf 3457357))) (node (node (lf 19998916652) (lf 7896134291938117009438) (lf 19998916652) (lf 19998916652)) (node (lf 14027432077) (lf 17247928346) (lf 14027432077) (lf 14027432077)) (node (lf 68727329169461) (lf 9076743917160580661260) (lf 68727329169461) (lf 68727329169461)) (node (lf 3219847) (lf 9224480020227832070194) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1216014783430656015) (lf 1144016568389754938) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 34638307680279) (lf 8043708252224643252268) (lf 34638307680279) (lf 34638307680279)) (node (lf 47834326425623) (lf 1157555960211685458) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056889) (lf 945838390623109142) (lf 1056889) (lf 1056889))) (node (node (lf 47832447049751) (lf 6198817661073102192664) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126004373065261234) (lf 9372062994310682837068) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1126021967399051466) (lf 74774038741000) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3195173) (lf 108859436351514) (lf 3195173) (lf 3195173))) (node (node (lf 270365) (lf 9150566931048665137180) (lf 270365) (lf 270365)) (node (lf 14295867593) (lf 1157540562485264398) (lf 14295867593) (lf 14295867593)) (node (lf 1712289) (lf 76973061914636) (lf 1712289) (lf 1712289)) (node (lf 3539291) (lf 1126035154961088548) (lf 3539291) (lf 3539291))) (node (node (lf 1433647) (lf 7822194198753371848744) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 17248632868) (lf 131405666967695) (lf 131405666967695)) (node (lf 140204310192311) (lf 801718802353176590) (lf 140204310192311) (lf 140204310192311)) (node (lf 702640711203520528) (lf 1071965570750857286) (lf 702640711203520528) (lf 702640711203520528))))) (node (node (node (node (lf 40134926082057) (lf 774706001822973982) (lf 115456506429522) (lf 40134926082057)) (node (lf 3288719401) (lf 9150666016837537234984) (lf 3288719401) (lf 3288719401)) (node (lf 5436448841) (lf 1071947981584711718) (lf 5436448841) (lf 5436448841)) (node (lf 1702429936701104218) (lf 8781397854696597929998) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 44531361898505) (lf 1144034160575987779) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505322663) (lf 9371783754641110941742) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 5239505895649074839560) (lf 135804116066455) (lf 135804116066455)) (node (lf 3449251) (lf 891795197376643094) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346057) (lf 9372026936926361485336) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980091053) (lf 1157502079175065608) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 945866981549686792) (lf 14832803997) (lf 14832803997)) (node (lf 3506479) (lf 1126035154961088538) (lf 3506479) (lf 3506479))) (node (node (lf 161631833538599) (lf 8855220868584682405918) (lf 161631833538599) (lf 161631833538599)) (node (lf 12101460473106039095304) (lf 141297311383574) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 69826572574799) (lf 8781397853597086302220) (lf 69826572574799) (lf 69826572574799)) (node (lf 3178861) (lf 9224317884044176670758) (lf 3178861) (lf 3178861)))) (node (node (node (lf 111060205011083) (lf 1144006672785104936) (lf 111060205011083) (lf 111060205011083)) (node (lf 11879653521) (lf 7379508371979579588652) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 1157562555134066738) (lf 1728595) (lf 1728595)) (node (lf 68727329366109) (lf 891790799330131982) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6493974569610265067656) (lf 6862900443329807499280) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639513) (lf 9371909859828724056118) (lf 8120639513) (lf 8120639513)) (node (lf 5973286937) (lf 6124958618387998687240) (lf 5973286937) (lf 5973286937)) (node (lf 3490065) (lf 1125982378402938902) (lf 3490065) (lf 3490065))) (node (node (lf 1270064576834273307) (lf 9371657643955939688476) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 17114325175) (lf 76968028749836) (lf 17114325175) (lf 17114325175)) (node (lf 14967070927) (lf 639588115316588556) (lf 14967070927) (lf 14967070927)) (node (lf 3473729) (lf 1107983372787269668) (lf 3473729) (lf 3473729))) (node (node (lf 97318121824393) (lf 8043618172535514284062) (lf 97318121824393) (lf 97318121824393)) (node (lf 119860459298954) (lf 108860308766746) (lf 119860459298954) (lf 119860459298954)) (node (lf 1974385) (lf 891789699818504204) (lf 1974385) (lf 1974385)) (node (lf 3211639) (lf 1071967773934862386) (lf 3211639) (lf 3211639)))) (node (node (node (lf 774704907479523466) (lf 963865983540813870) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 64325255864371) (lf 8855274919476792344620) (lf 64325255864371) (lf 64325255864371)) (node (lf 1531287651155116117) (lf 115462277963858) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 140204578889967) (lf 747680004065935382) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 14295474329) (lf 9371720687753653223440) (lf 14295474329) (lf 14295474329)) (node (lf 4228341787) (lf 8855401035659521736776) (lf 4228341787) (lf 4228341787)) (node (lf 67626072694811) (lf 747672307484540936) (lf 67626072694811) (lf 67626072694811)) (node (lf 3375389) (lf 91267250044954) (lf 3375389) (lf 3375389))) (node (node (lf 52231030431771) (lf 7600896313666168111132) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548465) (lf 1157562552583929868) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 909809597496344588) (lf 1827033) (lf 1827033)) (node (lf 3195219) (lf 1071972167417741348) (lf 3195219) (lf 3195219))) (node (node (lf 4094009381) (lf 9150548917749667250206) (lf 4094009381) (lf 4094009381)) (node (lf 44535523106831) (lf 141304022384666) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023543) (lf 1107962482066817036) (lf 2023543) (lf 2023543)) (node (lf 3342715) (lf 111063962910790) (lf 3342715) (lf 3342715)))) (node (node (node (lf 113809185431691) (lf 1135017065582231619) (lf 113809185431691) (lf 113809185431691)) (node (lf 65425170161703) (lf 9150539918246993887276) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215052822) (lf 1157562557281550418) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105593) (lf 1107967979624366102) (lf 2105593) (lf 2105593))) (node (node (lf 1252047979033116695) (lf 8043492068447412797464) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1548349) (lf 9372026969911710318676) (lf 1548349) (lf 1548349)) (node (lf 6241869909) (lf 1125974681820889096) (lf 6241869909) (lf 6241869909)) (node (lf 3326245) (lf 13556875290) (lf 3326245) (lf 3326245))) (node (node (lf 1319069) (lf 6715371534432717832222) (lf 1319069) (lf 1319069)) (node (lf 14228750536) (lf 141296774578190) (lf 14228750536) (lf 14228750536)) (node (lf 8121098281) (lf 1125976880844062732) (lf 8121098281) (lf 8121098281)) (node (lf 3440993) (lf 8781451911086266007590) (lf 3440993) (lf 3440993))) (node (node (lf 7449468943) (lf 8855247895680004816936) (lf 7449468943) (lf 7449468943)) (node (lf 131406606491851) (lf 130849265975329) (lf 131406606491851) (lf 131406606491851)) (node (lf 1144050661371592886) (lf 78073110413326) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 783705504496336912) (lf 115462277791826) (lf 783705504496336912) (lf 783705504496336912)))))) (node (node (node (node (node (lf 1204363) (lf 1134986279256612880) (lf 130855440597100) (lf 1204363)) (node (lf 131403519221903) (lf 9371765736944066543656) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297862) (lf 141303753916452) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 113643749955258445950812216) (lf 945833992576598030) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 113810124955787) (lf 981897974504865859) (lf 113810124955787) (lf 113810124955787)) (node (lf 135802102669491) (lf 8855419034664868462636) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441649815) (lf 141303753916524) (lf 119311441649815) (lf 119311441649815)) (node (lf 3219847) (lf 8781397859094644441110) (lf 3219847) (lf 3219847))) (node (node (lf 118208171548823) (lf 7895963151853741735960) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107765) (lf 9298239996915272777818) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 8781397851398063046664) (lf 8389369941) (lf 8389369941)) (node (lf 3309863) (lf 115455969345562) (lf 3309863) (lf 3309863))) (node (node (lf 29139809902597) (lf 6862963501421172195358) (lf 29139809902597) (lf 29139809902597)) (node (lf 1468220762757849154) (lf 82465788272662) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 197919609782312) (lf 945832893064970252) (lf 197919609782312) (lf 197919609782312)) (node (lf 3162467) (lf 8781541983078813581350) (lf 3162467) (lf 3162467)))) (node (node (node (lf 110511187435657) (lf 1116979577060089886) (lf 9224444009022999085138) (lf 110511187435657)) (node (lf 7583703085) (lf 6641611587432091074604) (lf 7583703085) (lf 7583703085)) (node (lf 7583965201) (lf 891810593559330866) (lf 7583965201) (lf 7583965201)) (node (lf 139105067032763) (lf 909824990793580558) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 82209907429036952849072140) (lf 1144050653250650179) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076626847213796245654) (lf 9372026952319524274228) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 6567671468958578475016) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3383707) (lf 1107996569074843670) (lf 3383707) (lf 3383707))) (node (node (lf 10268893321) (lf 6641539521041959993372) (lf 10268893321) (lf 10268893321)) (node (lf 8523341883) (lf 747686057956655112) (lf 8523341883) (lf 8523341883)) (node (lf 6376087639) (lf 1126010966644834312) (lf 6376087639) (lf 6376087639)) (node (lf 3309875) (lf 91266713174052) (lf 3309875) (lf 3309875))) (node (node (lf 12215238823) (lf 8043591150937750011934) (lf 12215238823) (lf 12215238823)) (node (lf 119310502125705) (lf 1125988427595989014) (lf 119310502125705) (lf 119310502125705)) (node (lf 1648379043718479918) (lf 909824990659362828) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3244399) (lf 1107976775718043686) (lf 3244399) (lf 3244399)))) (node (node (node (lf 42333143965709) (lf 927836086473351212) (lf 42333143965709) (lf 42333143965709)) (node (lf 168228903354419) (lf 8043591158634331406380) (lf 168228903354419) (lf 168228903354419)) (node (lf 120410953392339) (lf 945864782056669254) (lf 120410953392339) (lf 120410953392339)) (node (lf 139105067049149) (lf 111060204814350) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1237139) (lf 6420223621556246741008) (lf 1237139) (lf 1237139)) (node (lf 12416622761) (lf 8043699252721969889338) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 9224011622776840503304) (lf 14564384921) (lf 14564384921)) (node (lf 3326231) (lf 115454224138266) (lf 3326231) (lf 3326231))) (node (node (lf 85837127663781805736280076) (lf 6862963500321660567580) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516145) (lf 747686058225090572) (lf 516145) (lf 516145)) (node (lf 14967038111) (lf 7748272099076415275020) (lf 14967038111) (lf 14967038111)) (node (lf 3211591) (lf 1071965570347876388) (lf 3211591) (lf 3211591))) (node (node (lf 101166412513416) (lf 7600977379558972555294) (lf 101166412513416) (lf 101166412513416)) (node (lf 1495245659191222284) (lf 115459526115354) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 140753663541456) (lf 1071967771384725516) (lf 140753663541456) (lf 140753663541456)) (node (lf 3342711) (lf 8781596032871411892274) (lf 3342711) (lf 3342711)))) (node (node (node (lf 1171471) (lf 1116991671687995444) (lf 1171471) (lf 1171471)) (node (lf 12416622771) (lf 8043681230626878980140) (lf 12416622771) (lf 12416622771)) (node (lf 1745107) (lf 17248632948) (lf 1745107) (lf 1745107)) (node (lf 9445881521099734106302) (lf 1071939182068449302) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 116560313385106) (lf 7600977371862391160848) (lf 116560313385106) (lf 116560313385106)) (node (lf 67623924949019) (lf 9372081006510169096264) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003542139083) (lf 74774575529992) (lf 138003542139083) (lf 138003542139083)) (node (lf 3522845) (lf 97863783039002) (lf 3522845) (lf 3522845))) (node (node (lf 855771900802154638) (lf 9297996768450533867548) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 2105529) (lf 747686058359308302) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 9076473701182937939980) (lf 1810641) (lf 1810641)) (node (lf 3391829) (lf 135247849947172) (lf 3391829) (lf 3391829))) (node (node (lf 59926403915789) (lf 9371927861033094037534) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920488879407095822) (lf 108856349065249) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1684415537923154006) (lf 6567716508253387145230) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3506557) (lf 945864781184254022) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 2483134469) (lf 1116976278525206552) (lf 130855440646254) (lf 2483134469)) (node (lf 855780697969049742) (lf 9371846801737359360040) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8781650092566125265038) (lf 891803996489564198) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153058410315055288) (lf 1107963581577854990) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 927828394321764490) (lf 1144027563506122819) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105015642841255) (lf 9298239971626505338924) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631447) (lf 141303217029230) (lf 122609976631447) (lf 122609976631447)) (node (lf 3285391) (lf 7748434234160559046678) (lf 3285391) (lf 3285391))) (node (node (lf 819742003801809042) (lf 8855256894083166552088) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12685107373) (lf 9372081028500401651824) (lf 12685107373) (lf 12685107373)) (node (lf 8389369885) (lf 7748434226463977652232) (lf 8389369885) (lf 8389369885)) (node (lf 3195179) (lf 130849266565146) (lf 3195179) (lf 3195179))) (node (node (lf 1315079681179164676) (lf 8855211861385427648542) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 14362935495) (lf 1157522970835828758) (lf 14362935495) (lf 14362935495)) (node (lf 62129722466349) (lf 1107962482066227212) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309923) (lf 1071967773129556006) (lf 3309923) (lf 3309923)))) (node (node (node (lf 109961364504713) (lf 783718698635870248) (lf 109961364504713) (lf 109961364504713)) (node (lf 11879702701) (lf 8043564137036567134252) (lf 11879702701) (lf 11879702701)) (node (lf 14027448465) (lf 1157540564901183538) (lf 14027448465) (lf 14027448465)) (node (lf 1144052860663316666) (lf 801718806782558222) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 97316511015053) (lf 6420169578360718196752) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825655849) (lf 9150485880549023481910) (lf 3825655849) (lf 3825655849)) (node (lf 5973401673) (lf 630578721870413832) (lf 5973401673) (lf 5973401673)) (node (lf 3293453) (lf 945838392905187350) (lf 3293453) (lf 3293453))) (node (node (lf 7969822190145161576584) (lf 7526983236581629083676) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341855) (lf 945844441561317384) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 9076743914961557405704) (lf 6376054863) (lf 6376054863)) (node (lf 3359031) (lf 1125991174495322148) (lf 3359031) (lf 3359031))) (node (node (lf 2751782949) (lf 8043600158137004769310) (lf 2751782949) (lf 2751782949)) (node (lf 120410416455883) (lf 17247272986) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507191861423) (lf 801717707270930444) (lf 132507191861423) (lf 132507191861423)) (node (lf 3408241) (lf 891810590002561074) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9887797121270329483268) (lf 1080958476085649452) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 102816619585683) (lf 9371756731943835041836) (lf 102816619585683) (lf 102816619585683)) (node (lf 119860996235410) (lf 1071965573770756166) (lf 119860996235410) (lf 119860996235410)) (node (lf 1153060609606779068) (lf 8781596013080202592270) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14161207443) (lf 7379472327789397770256) (lf 14161207443) (lf 14161207443)) (node (lf 16711622825) (lf 9150566947541339553850) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 7305586267904576503816) (lf 16711885001) (lf 16711885001)) (node (lf 3490073) (lf 135247849357338) (lf 3490073) (lf 3490073))) (node (node (lf 990895282853224588) (lf 6862972507520915324956) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 96718788214909369626001440) (lf 141300801306636) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778333) (lf 9076437672385918910476) (lf 778333) (lf 778333)) (node (lf 3342663) (lf 115462277578788) (lf 3342663) (lf 3342663))) (node (node (lf 163831125229612) (lf 8855355976573503766558) (lf 163831125229612) (lf 163831125229612)) (node (lf 14832738507) (lf 130852689133594) (lf 14832738507) (lf 14832738507)) (node (lf 68727597867093) (lf 945832894810177548) (lf 68727597867093) (lf 68727597867093)) (node (lf 3506553) (lf 1071954575634579506) (lf 3506553) (lf 3506553)))) (node (node (node (lf 43433863667727) (lf 981886979388497978) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772796951) (lf 7896125292435443646508) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426915254355) (lf 115459526328402) (lf 65426915254355) (lf 65426915254355)) (node (lf 2105473) (lf 801723200399769622) (lf 2105473) (lf 2105473))) (node (node (lf 30238650343447) (lf 5829873772398985314328) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001528610995) (lf 8855401037858544992332) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003407855819) (lf 891787497707962376) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490079) (lf 945864778902454298) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140627843072142) (lf 9371864809538799108124) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9445588753034933305504) (lf 891801246435426318) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 891789696731136012) (lf 2105561) (lf 2105561)) (node (lf 3539287) (lf 1126030756914511908) (lf 3539287) (lf 3539287))) (node (node (lf 103365905588364) (lf 9298275992726942973982) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912858300559) (lf 13556285473) (lf 114912858300559) (lf 114912858300559)) (node (lf 140204444672215) (lf 9224047654872394416142) (lf 140204444672215) (lf 140204444672215)) (node (lf 3408255) (lf 108859436662854) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 22541666230281) (lf 837755297094647836) (lf 137452510462068) (lf 22541666230281)) (node (lf 8781505959783715618958) (lf 8855392010868080934952) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465225) (lf 945847192018108454) (lf 5436465225) (lf 5436465225)) (node (lf 69827377979451) (lf 909818393723715598) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1187857) (lf 1117010363385823299) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 7600878309163263246382) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068487) (lf 1157562559160598638) (lf 135804653068487) (lf 135804653068487)) (node (lf 3350935) (lf 7748524306153106620438) (lf 3350935) (lf 3350935))) (node (node (lf 963870386419851410) (lf 9371864807339775852568) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685058205) (lf 17247928353) (lf 12685058205) (lf 12685058205)) (node (lf 14832853149) (lf 891787500258377736) (lf 14832853149) (lf 14832853149)) (node (lf 3326251) (lf 130849669234714) (lf 3326251) (lf 3326251))) (node (node (lf 1324087980348211239) (lf 6715398556030482104350) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5973286983) (lf 945844442500841494) (lf 5973286983) (lf 5973286983)) (node (lf 1639371844329504812) (lf 909818393589497868) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3260777) (lf 945847188461338662) (lf 3260777) (lf 3260777)))) (node (node (node (lf 9597722763) (lf 1080956277062393896) (lf 9597722763) (lf 9597722763)) (node (lf 11879686313) (lf 9371729710346070769708) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 1157555958064201778) (lf 16174948553) (lf 16174948553)) (node (lf 68727732084845) (lf 7748524301755060109326) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 97316510998665) (lf 9371648630159615164432) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639541) (lf 9371900852629469298742) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 9224002615577585745928) (lf 8120901717) (lf 8120901717)) (node (lf 3408145) (lf 1071939182471790614) (lf 3408145) (lf 3408145))) (node (node (lf 50031738740763) (lf 8855148809891132719132) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325179) (lf 725157614727577612) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 9224479997138087886856) (lf 6375989279) (lf 6375989279)) (node (lf 3375425) (lf 97863783039012) (lf 3375425) (lf 3375425))) (node (node (lf 3288670245) (lf 9371765731446508404766) (lf 3288670245) (lf 3288670245)) (node (lf 119860593524939) (lf 97865192325146) (lf 119860593524939) (lf 119860593524939)) (node (lf 131957436039342) (lf 7748524300655548481548) (lf 131957436039342) (lf 131957436039342)) (node (lf 3178869) (lf 9224263847445717893170) (lf 3178869) (lf 3178869)))) (node (node (node (lf 112709673787531) (lf 837765192699297838) (lf 112709673787531) (lf 112709673787531)) (node (lf 102266662445202) (lf 7527109346167288709164) (lf 102266662445202) (lf 102266662445202)) (node (lf 64327672045651) (lf 1157562556476244038) (lf 64327672045651) (lf 64327672045651)) (node (lf 115457138711704186634616894) (lf 78073111085070) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14295441555) (lf 8855211853688846254096) (lf 14295441555) (lf 14295441555)) (node (lf 67624059232283) (lf 9371864833728054919240) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626206978075) (lf 8781325793804024987656) (lf 67626206978075) (lf 67626206978075)) (node (lf 3277083) (lf 945847186716147738) (lf 3277083) (lf 3277083))) (node (node (lf 52228882915351) (lf 8043591149838238384156) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564833) (lf 1157555955514064908) (lf 1564833) (lf 1564833)) (node (lf 1056857) (lf 6124994649384040972300) (lf 1056857) (lf 1056857)) (node (lf 3359055) (lf 135253487173668) (lf 3359055) (lf 3359055))) (node (node (lf 19998916654) (lf 9298086841542593069086) (lf 19998916654) (lf 19998916654)) (node (lf 14832738445) (lf 135250735710234) (lf 14832738445) (lf 14832738445)) (node (lf 1675407239156768820) (lf 9224317869750525509644) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3244411) (lf 945866985710436422) (lf 3244411) (lf 3244411)))) (node (node (node (lf 1216014783430770703) (lf 954873077803057219) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 30239992635415) (lf 8855364991469339918380) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003799) (lf 141301337981010) (lf 65426781003799) (lf 65426781003799)) (node (lf 1056881) (lf 82470620135446) (lf 1056881) (lf 1056881))) (node (node (lf 1252030385236410391) (lf 6420178589958019465240) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 137451705696443) (lf 9372081008709192351820) (lf 137451705696443) (lf 137451705696443)) (node (lf 1126020867820241098) (lf 1071931485487136776) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3227941) (lf 1107994367903711258) (lf 3227941) (lf 3227941))) (node (node (lf 270361) (lf 9298140883638609985564) (lf 270361) (lf 270361)) (node (lf 1679561) (lf 141296774512654) (lf 1679561) (lf 1679561)) (node (lf 9445732885817342951584) (lf 1071933684510310412) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3318163) (lf 7305712385186817523750) (lf 3318163) (lf 3318163))) (node (node (lf 3154436111) (lf 8855211866882985787432) (lf 3154436111) (lf 3154436111)) (node (lf 122609439695047) (lf 115459526115364) (lf 122609439695047) (lf 122609439695047)) (node (lf 139654621749462) (lf 891790796242763790) (lf 139654621749462) (lf 139654621749462)) (node (lf 711647910458277904) (lf 9076870049835984470086) (lf 711647910458277904) (lf 711647910458277904))))) (node (node (node (node (lf 9740061028098951421956) (lf 783713201077731358) (lf 1108000964973789266) (lf 9740061028098951421956)) (node (lf 3288719377) (lf 9298239969427482083368) (lf 3288719377) (lf 3288719377)) (node (lf 7583965261) (lf 1157555957258895398) (lf 7583965261) (lf 7583965261)) (node (lf 1702429936701104186) (lf 747675611254013966) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 26939175837705) (lf 1117024657037197379) (lf 26939175837705) (lf 26939175837705)) (node (lf 135801968320663) (lf 9372026949020989390894) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 5534653800828964536328) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3482023) (lf 945866982489210902) (lf 3482023) (lf 3482023))) (node (node (lf 10330573015638421454856) (lf 9372080980121890029592) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16980091037) (lf 725157614459142152) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 111059802095624) (lf 16980353229) (lf 16980353229)) (node (lf 3162419) (lf 801731996492808228) (lf 3162419) (lf 3162419))) (node (node (lf 100617059377319) (lf 9297942726354516951070) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399367) (lf 1071945232067444758) (lf 14027399367) (lf 14027399367)) (node (lf 69826572574767) (lf 747674511742386188) (lf 69826572574767) (lf 69826572574767)) (node (lf 3195245) (lf 1071947978162143270) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1155085) (lf 783720897659125804) (lf 1155085) (lf 1155085)) (node (lf 16174686377) (lf 7527082324569524437036) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 111063963279430) (lf 50033618231379) (lf 50033618231379)) (node (lf 114852675792889672658419772) (lf 9224263827654508593166) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7674566190327676371080) (lf 7526983229984559317008) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639157) (lf 9150666024534118629430) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 6567680476157833232392) (lf 8120901657) (lf 8120901657)) (node (lf 3522833) (lf 91262015537178) (lf 3522833) (lf 3522833))) (node (node (lf 1270064576834289691) (lf 6346436651858344083484) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819226783) (lf 88520081489932) (lf 12819226783) (lf 12819226783)) (node (lf 17114587355) (lf 6124958620587021942796) (lf 17114587355) (lf 17114587355)) (node (lf 3506497) (lf 1125997771565187108) (lf 3506497) (lf 3506497))) (node (node (lf 101716168335497) (lf 8855274911780210950174) (lf 101716168335497) (lf 101716168335497)) (node (lf 119860593516682) (lf 13556260890) (lf 119860593516682) (lf 119860593516682)) (node (lf 7584211053) (lf 9076689873965052117004) (lf 7584211053) (lf 7584211053)) (node (lf 3228023) (lf 111062620733490) (lf 3228023) (lf 3228023)))) (node (node (node (lf 918820095555379338) (lf 1080959575597277230) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 64325524299827) (lf 9150422824656682041388) (lf 64325524299827) (lf 64325524299827)) (node (lf 14564368595) (lf 17248632940) (lf 14564368595) (lf 14564368595)) (node (lf 140204578824415) (lf 891795194289274902) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 14295670937) (lf 6715398548333900709904) (lf 14295670937) (lf 14295670937)) (node (lf 8254906427) (lf 9150548940839411433544) (lf 8254906427) (lf 8254906427)) (node (lf 104576584825608357357961242) (lf 801715503818293256) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3391773) (lf 1107976775717404698) (lf 3391773) (lf 3391773))) (node (node (lf 52231030431759) (lf 7896044218846057807900) (lf 52231030431759) (lf 52231030431759)) (node (lf 1548449) (lf 725162012908371982) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 7748308127873434304524) (lf 1827025) (lf 1827025)) (node (lf 3227987) (lf 115456506216484) (lf 3227987) (lf 3227987))) (node (node (lf 3020201997) (lf 9371909846634584522782) (lf 3020201997) (lf 3020201997)) (node (lf 52232104501263) (lf 91262015537185) (lf 52232104501263) (lf 52232104501263)) (node (lf 69827109511255) (lf 1071933684913651724) (lf 69827109511255) (lf 69827109511255)) (node (lf 3375485) (lf 1107996572296069190) (lf 3375485) (lf 3375485)))) (node (node (node (lf 96217938927759) (lf 1080976068271767619) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633159703) (lf 9298113870836938735660) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 141303216980076) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105585) (lf 1125982378402283542) (lf 2105585) (lf 2105585))) (node (node (lf 87421443301523) (lf 8855148807692109463576) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094124085) (lf 9150566962934502342742) (lf 4094124085) (lf 4094124085)) (node (lf 6241869901) (lf 7305658325498614562824) (lf 6241869901) (lf 6241869901)) (node (lf 3162407) (lf 130855440597018) (lf 3162407) (lf 3162407))) (node (node (lf 1319065) (lf 7895963155152276619294) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 1107974028549603342) (lf 1630279) (lf 1630279)) (node (lf 7583899689) (lf 747674506507878412) (lf 7583899689) (lf 7583899689)) (node (lf 3473761) (lf 801732000922091558) (lf 3473761) (lf 3473761))) (node (node (lf 61026049777679) (lf 7379517376979811090472) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717199) (lf 141303216980004) (lf 131405532717199) (lf 131405532717199)) (node (lf 139654554370230) (lf 747675606019506190) (lf 139654554370230) (lf 139654554370230)) (node (lf 918813493921603600) (lf 1071972173591986258) (lf 918813493921603600) (lf 918813493921603600)))))) (node (node (node (node (node (lf 1196170) (lf 1143993478645571600) (lf 13556940908) (lf 1196170)) (node (lf 105015105872015) (lf 8043618178033072422952) (lf 105015105872015) (lf 105015105872015)) (node (lf 8191291231262545068174) (lf 137449758998564) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140754200477912) (lf 78072573624334) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 113811198697611) (lf 1080977167783411779) (lf 113811198697611) (lf 113811198697611)) (node (lf 101717107859607) (lf 9298140892434703007788) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 137449758998636) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227907) (lf 747680009300525078) (lf 3227907) (lf 3227907))) (node (node (lf 118209782161559) (lf 8855193843688383250456) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107757) (lf 9372026973210245202010) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 747672312719130632) (lf 6241820701) (lf 6241820701)) (node (lf 3326247) (lf 1071972167417741338) (lf 3326247) (lf 3326247))) (node (node (lf 29140078338053) (lf 7822194193255813709854) (lf 29140078338053) (lf 29140078338053)) (node (lf 118211393167559) (lf 88520752660502) (lf 118211393167559) (lf 118211393167559)) (node (lf 197920146653224) (lf 76973061996556) (lf 197920146653224) (lf 197920146653224)) (node (lf 3195235) (lf 891803993469665318) (lf 3195235) (lf 3195235)))) (node (node (node (lf 110512261177481) (lf 1134993975838007326) (lf 130849669234796) (lf 110512261177481)) (node (lf 3288670225) (lf 6862972516317008347180) (lf 3288670225) (lf 3288670225)) (node (lf 14027448525) (lf 111062620192801) (lf 14027448525) (lf 14027448525)) (node (lf 140204578660539) (lf 7748434229762512535566) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 82209907429036952849072136) (lf 1144052852273938499) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653869361651826838) (lf 8043618185729653817398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 7305541231908302716936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178761) (lf 1126010967584358422) (lf 3178761) (lf 3178761))) (node (node (lf 12416393367) (lf 6715326497336932417564) (lf 12416393367) (lf 12416393367)) (node (lf 4228309023) (lf 801729253485199368) (lf 4228309023) (lf 4228309023)) (node (lf 6376087631) (lf 945830695786921992) (lf 6376087631) (lf 6376087631)) (node (lf 3326259) (lf 1071947978161569828) (lf 3326259) (lf 3326259))) (node (node (lf 1384489) (lf 6863008537417445982238) (lf 1384489) (lf 1384489)) (node (lf 14027399305) (lf 1157562553255018518) (lf 14027399305) (lf 14027399305)) (node (lf 1648386740299874350) (lf 7748434228663000907788) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3285391) (lf 1125991174495961126) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42334217707533) (lf 954857684640227372) (lf 42334217707533) (lf 42334217707533)) (node (lf 168229171789875) (lf 8855247897879028072492) (lf 168229171789875) (lf 168229171789875)) (node (lf 120410953375891) (lf 1157540566243360838) (lf 120410953375891) (lf 120410953375891)) (node (lf 140754468946140) (lf 1107996568537972750) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1466515) (lf 6420241635954756255760) (lf 1466515) (lf 1466515)) (node (lf 12416622745) (lf 9371864826031473524794) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 675614712641273864) (lf 14564368585) (lf 14564368585)) (node (lf 3408153) (lf 7248052250) (lf 3408153) (lf 3408153))) (node (node (lf 10478164998020239958028) (lf 8043555121041219354652) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1056831) (lf 801729253753634828) (lf 1056831) (lf 1056831)) (node (lf 17114587343) (lf 639588120148426764) (lf 17114587343) (lf 17114587343)) (node (lf 3227975) (lf 108859436351524) (lf 3227975) (lf 3227975))) (node (node (lf 828759099802173576) (lf 7822338308443889827870) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12249124504285802504204) (lf 10805411866) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 140753663541424) (lf 111060070596620) (lf 140753663541424) (lf 140753663541424)) (node (lf 3408249) (lf 1071954575231909938) (lf 3408249) (lf 3408249)))) (node (node (node (lf 25840603766799) (lf 1135006070465912884) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058227) (lf 8855337969871575646252) (lf 12685058227) (lf 12685058227)) (node (lf 1777877) (lf 141303754604662) (lf 1777877) (lf 1777877)) (node (lf 9445881521099733975230) (lf 82471156924438) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 116560313417874) (lf 9371864802941729341456) (lf 116560313417874) (lf 116560313417874)) (node (lf 8254873627) (lf 8855365009061525962828) (lf 8254873627) (lf 8254873627)) (node (lf 122610245066955) (lf 1107960283042889736) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359007) (lf 1071954575231434778) (lf 3359007) (lf 3359007))) (node (node (lf 999887088878010510) (lf 9371783744745506291740) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1450145) (lf 1157516373229092878) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 76968230076428) (lf 2105565) (lf 2105565)) (node (lf 3424597) (lf 137447141638180) (lf 3424597) (lf 3424597))) (node (node (lf 103365905588364) (lf 9150666011339979096094) (lf 103365905588364) (lf 103365905588364)) (node (lf 100949364644900102929432590) (lf 108862456250404) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1684415537923153974) (lf 909809597630562318) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3539325) (lf 9076743949046417866822) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1170955695131000837) (lf 1134990677303123992) (lf 1108016363773804654) (lf 1170955695131000837)) (node (lf 1071961176731410598) (lf 9371864816135868874792) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8781650092016033906830) (lf 111061814788129) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140754200232120) (lf 1125977980355772430) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 927837190414786698) (lf 1080980466318344259) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 105015642841239) (lf 9372026947921477763116) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804116164807) (lf 1108016361022341230) (lf 135804116164807) (lf 135804116164807)) (node (lf 3293443) (lf 801723204292198422) (lf 3293443) (lf 3293443))) (node (node (lf 963857191877664914) (lf 9150404799263056248856) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12685107357) (lf 9372081032898448162936) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 8781451894593591590920) (lf 14832853205) (lf 14832853205)) (node (lf 3244331) (lf 7785512986) (lf 3244331) (lf 3244331))) (node (node (lf 1315079681447600132) (lf 9150359766565317345310) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 14362984647) (lf 1157533965952270358) (lf 14362984647) (lf 14362984647)) (node (lf 68726792233005) (lf 1125976880844144652) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342691) (lf 111061815427110) (lf 3342691) (lf 3342691)))) (node (node (node (lf 109962438246537) (lf 837761894164414504) (lf 109962438246537) (lf 109962438246537)) (node (lf 11879702697) (lf 8855220876281263800364) (lf 11879702697) (lf 11879702697)) (node (lf 14027432137) (lf 97867340283954) (lf 14027432137) (lf 14027432137)) (node (lf 138555311210682) (lf 9076599803072016171022) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 97316511015049) (lf 6862891436130552741904) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825655833) (lf 9371846809433940754486) (lf 3825655833) (lf 3825655833)) (node (lf 8120901719) (lf 8781280757807751200776) (lf 8120901719) (lf 8120901719)) (node (lf 3211535) (lf 9224317875248083648534) (lf 3211535) (lf 3211535))) (node (node (lf 32437673631771) (lf 7600770212876601507868) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325111) (lf 88519813726216) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 9224317867551502254088) (lf 8523604055) (lf 8523604055)) (node (lf 3522871) (lf 891810587452260388) (lf 3522871) (lf 3522871))) (node (node (lf 3288670247) (lf 8855256897381701435422) (lf 3288670247) (lf 3288670247)) (node (lf 113813212455051) (lf 91270269943834) (lf 113813212455051) (lf 113813212455051)) (node (lf 140203773255855) (lf 9076599801972504543244) (lf 140203773255855) (lf 140203773255855)) (node (lf 3482023) (lf 8781541989675883348018) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9887797121271134789636) (lf 1116987273641484332) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 837769598330101906) (lf 7896026213243641315372) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 119861130453138) (lf 1157555959406379078) (lf 119861130453138) (lf 119861130453138)) (node (lf 140754468700348) (lf 945833994858676238) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 14161436819) (lf 7600833256674315042832) (lf 14161436819) (lf 14161436819)) (node (lf 16711622809) (lf 9298140900131284402234) (lf 16711622809) (lf 16711622809)) (node (lf 14564270233) (lf 909809597227909128) (lf 14564270233) (lf 14564270233)) (node (lf 3522841) (lf 137447141048346) (lf 3522841) (lf 3522841))) (node (node (lf 1302559) (lf 7527055294175667142684) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 945844441829752844) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 9224011624975863758860) (lf 778329) (lf 778329)) (node (lf 3457353) (lf 13556875300) (lf 3457353) (lf 3457353))) (node (node (lf 163831125229612) (lf 9150503881753393463326) (lf 163831125229612) (lf 163831125229612)) (node (lf 13758980237) (lf 141303216979994) (lf 13758980237) (lf 13758980237)) (node (lf 68727597867061) (lf 8781596011980690964492) (lf 68727597867061) (lf 68727597867061)) (node (lf 3539321) (lf 9076870038840868192306) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1215997190170869775) (lf 1080966172667043898) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 65424767508519) (lf 9150503889449974857772) (lf 65424767508519) (lf 65424767508519)) (node (lf 65427317907539) (lf 141301337915474) (lf 65427317907539) (lf 65427317907539)) (node (lf 1056895) (lf 891795194289356822) (lf 1056895) (lf 1056895))) (node (node (lf 47830836387863) (lf 6862891440528599253016) (lf 47830836387863) (lf 47830836387863)) (node (lf 104466222637234) (lf 9371927886321861476428) (lf 104466222637234) (lf 104466222637234)) (node (lf 999920078253867210) (lf 111059801505800) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522847) (lf 108858899480602) (lf 3522847) (lf 3522847))) (node (node (lf 1318945) (lf 8043735265026314502172) (lf 1318945) (lf 1318945)) (node (lf 581699) (lf 141300801323022) (lf 581699) (lf 581699)) (node (lf 1777825) (lf 111060069859340) (lf 1777825) (lf 1777825)) (node (lf 3359067) (lf 135247850012708) (lf 3359067) (lf 3359067))) (node (node (lf 12617883788) (lf 9372080983420424912926) (lf 12617883788) (lf 12617883788)) (node (lf 131405666967751) (lf 13557309476) (lf 131405666967751) (lf 131405666967751)) (node (lf 140204444672183) (lf 78067741704206) (lf 140204444672183) (lf 140204444672183)) (node (lf 3506559) (lf 1107994367904022598) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 40133852274697) (lf 918820090991370268) (lf 1126035160329830518) (lf 40133852274697)) (node (lf 1071961176664227982) (lf 8855401018067335692328) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965263) (lf 1157540564095877158) (lf 7583965263) (lf 7583965263)) (node (lf 68727731871803) (lf 7748380186566983991310) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 9346855575561) (lf 1080983764853276739) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418967) (lf 8043618181331607306286) (lf 135801968418967) (lf 135801968418967)) (node (lf 122609976533143) (lf 141303753916532) (lf 122609976533143) (lf 122609976533143)) (node (lf 3416479) (lf 891795196839772182) (lf 3416479) (lf 3416479))) (node (node (lf 1253401) (lf 8855401009271242670104) (lf 1253401) (lf 1253401)) (node (lf 16980091061) (lf 630578716837249032) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 8781541966586139164680) (lf 14832804045) (lf 14832804045)) (node (lf 3359023) (lf 1126030756914511898) (lf 3359023) (lf 3359023))) (node (node (lf 161631296618535) (lf 6862972508620426952734) (lf 161631296618535) (lf 161631296618535)) (node (lf 4899528713) (lf 1157540563022135318) (lf 4899528713) (lf 4899528713)) (node (lf 1639378441399271468) (lf 7748380185467472363532) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3309929) (lf 8781596026274342125606) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13624254603) (lf 1116985074618228776) (lf 13624254603) (lf 13624254603)) (node (lf 11879686289) (lf 6715425585324827770924) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 97865192865842) (lf 14027399313) (lf 14027399313)) (node (lf 68727732084797) (lf 891790798793261070) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 114908697043081) (lf 6198817656675055681552) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825541145) (lf 8855401025763917086774) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 5534662808028219293704) (lf 5973385241) (lf 5973385241)) (node (lf 3440913) (lf 9076870023447705403414) (lf 3440913) (lf 3440913))) (node (node (lf 1270046982769180699) (lf 9150296715071022415900) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819292335) (lf 725162012774154252) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 5534662810227242549260) (lf 8523603999) (lf 8523603999)) (node (lf 3408193) (lf 1071954575231434788) (lf 3408193) (lf 3408193))) (node (node (lf 2751766537) (lf 7600896314765679738910) (lf 2751766537) (lf 2751766537)) (node (lf 981897982156300426) (lf 141299189956634) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1144046262788145326) (lf 891789699281633292) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3277173) (lf 945866984368259122) (lf 3277173) (lf 3277173)))) (node (node (node (lf 95118293049483) (lf 900815587818102830) (lf 95118293049483) (lf 95118293049483)) (node (lf 102266796662930) (lf 7600896322462261133356) (lf 102266796662930) (lf 102266796662930)) (node (lf 1531274456747122770) (lf 115462277578785) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 115457138711704186097745982) (lf 9076870019049658892302) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 14295474323) (lf 9150359758868735950864) (lf 14295474323) (lf 14295474323)) (node (lf 4228341811) (lf 8855365006862502707272) (lf 4228341811) (lf 4228341811)) (node (lf 52232909905947) (lf 9076473698983914684424) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293467) (lf 91266713174042) (lf 3293467) (lf 3293467))) (node (node (lf 34636696870927) (lf 6863008536317934354460) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105535) (lf 141296640360460) (lf 2105535) (lf 2105535)) (node (lf 106390194915959185433296928) (lf 6567716507153875517452) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408207) (lf 137452510461988) (lf 3408207) (lf 3408207))) (node (node (lf 1417261) (lf 8043744273325080887326) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 141303753916442) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1675405039931916340) (lf 1071933684510982156) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3277179) (lf 111063962845254) (lf 3277179) (lf 3277179)))) (node (node (node (lf 87420906365067) (lf 1080973869248479299) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424633258023) (lf 9298086849239174463532) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426780905495) (lf 1108000967859552338) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105599) (lf 1071939182068531222) (lf 2105599) (lf 2105599))) (node (node (lf 1252047977422454807) (lf 6862900447727854010392) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 137451571470514) (lf 9150666037728258162766) (lf 137451571470514) (lf 137451571470514)) (node (lf 1126021967331868874) (lf 74774575611912) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260709) (lf 1126008766681628698) (lf 3260709) (lf 3260709))) (node (node (lf 270353) (lf 9371927859933582409756) (lf 270353) (lf 270353)) (node (lf 1745097) (lf 1071945231530573838) (lf 1745097) (lf 1745097)) (node (lf 2900034) (lf 76973598785548) (lf 2900034) (lf 2900034)) (node (lf 3375457) (lf 909824992404193318) (lf 3375457) (lf 3375457))) (node (node (lf 7449468967) (lf 9150359772062875484200) (lf 7449468967) (lf 7449468967)) (node (lf 131405532717255) (lf 141301337702436) (lf 131405532717255) (lf 131405532717255)) (node (lf 139654621749430) (lf 111060204077070) (lf 139654621749430) (lf 139654621749430)) (node (lf 756683906732064784) (lf 9224444002425929318470) (lf 756683906732064784) (lf 756683906732064784))))) (node (node (node (node (lf 9740205152083120300036) (lf 837756396606275614) (lf 1126015363751706706) (lf 9740205152083120300036)) (node (lf 7583703087) (lf 9372026945722454507560) (lf 7583703087) (lf 7583703087)) (node (lf 5436448785) (lf 141298385190950) (lf 5436448785) (lf 5436448785)) (node (lf 1702428837122097210) (lf 9076545759876487626766) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 44531361882121) (lf 1135039055815114819) (lf 44531361882121) (lf 44531361882121)) (node (lf 7010591510958326464662) (lf 8043618184630142189620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 630578716367486984) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3490053) (lf 111060741619734) (lf 3490053) (lf 3490053))) (node (node (lf 10330573028833030774806) (lf 6198817663272125448220) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4228341815) (lf 725162012505718792) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 1071967771116290056) (lf 14832738461) (lf 14832738461)) (node (lf 3195187) (lf 891803990382395428) (lf 3195187) (lf 3195187))) (node (node (lf 100067236446375) (lf 9371729702649489375262) (lf 100067236446375) (lf 100067236446375)) (node (lf 14564270279) (lf 1157555956185153558) (lf 14564270279) (lf 14564270279)) (node (lf 62129856700463) (lf 9076545758776975998988) (lf 62129856700463) (lf 62129856700463)) (node (lf 3244397) (lf 91267250618406) (lf 3244397) (lf 3244397)))) (node (node (node (lf 15944059559941) (lf 837764093187670060) (lf 15944059559941) (lf 15944059559941)) (node (lf 16174686353) (lf 7600869300864496861228) (lf 16174686353) (lf 16174686353)) (node (lf 1522263958689046594) (lf 141300801781830) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 114852675792889672658288700) (lf 945866981952339982) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7674638256168252850316) (lf 7895918111459421437968) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639145) (lf 9372026953419035902006) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 7305550239107557474312) (lf 14564384981) (lf 14564384981)) (node (lf 3211543) (lf 97859890610202) (lf 3211543) (lf 3211543))) (node (node (lf 1286173) (lf 6862945485923151052828) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 141296639623180) (lf 17114325167) (lf 17114325167)) (node (lf 14967070879) (lf 6567680478356856487948) (lf 14967070879) (lf 14967070879)) (node (lf 3522881) (lf 111063962533924) (lf 3522881) (lf 3522881))) (node (node (lf 828759099802173576) (lf 9150422816960100646942) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1679437) (lf 13557309466) (lf 1679437) (lf 1679437)) (node (lf 7584194641) (lf 9224263826554996965388) (lf 7584194641) (lf 7584194641)) (node (lf 3252619) (lf 1107996570953891890) (lf 3252619) (lf 3252619)))) (node (node (node (lf 918828891648401546) (lf 1116988373153112110) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64324987412517) (lf 9297996777246626889772) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368595) (lf 130855441014894) (lf 14564368595) (lf 14564368595)) (node (lf 140204578824383) (lf 111060740947990) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 14295670941) (lf 7527055287578597376016) (lf 14295670941) (lf 14295670941)) (node (lf 67624193450011) (lf 9298239987019668127816) (lf 67624193450011) (lf 67624193450011)) (node (lf 12765696389844770185242) (lf 111059801423880) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3440925) (lf 1125991174495322138) (lf 3440925) (lf 3440925))) (node (node (lf 86441664369572614550798358) (lf 8043618171436002656284) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105533) (lf 1157507577135939598) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 675616917167456268) (lf 2105567) (lf 2105567)) (node (lf 3277139) (lf 1108000964973576228) (lf 3277139) (lf 3277139))) (node (node (lf 7315234853) (lf 8855419026968287068190) (lf 7315234853) (lf 7315234853)) (node (lf 61028197523471) (lf 91270269943844) (lf 61028197523471) (lf 61028197523471)) (node (lf 69827109511223) (lf 9076870017950147264524) (lf 69827109511223) (lf 69827109511223)) (node (lf 3391869) (lf 1126010970805583942) (lf 3391869) (lf 3391869)))) (node (node (node (lf 113810124972175) (lf 1117004865827602499) (lf 113810124972175) (lf 113810124972175)) (node (lf 93694038668630720082395158) (lf 8855401020266358947884) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415315) (lf 10805477484) (lf 135804250415315) (lf 135804250415315)) (node (lf 3162371) (lf 6567788570245471715350) (lf 3162371) (lf 3162371))) (node (node (lf 100615582834835) (lf 9297870665461944008728) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094124077) (lf 9150666042126304673878) (lf 4094124077) (lf 4094124077)) (node (lf 8389369947) (lf 909818393321062408) (lf 8389369947) (lf 8389369947)) (node (lf 3211559) (lf 13556940826) (lf 3211559) (lf 3211559))) (node (node (lf 1319057) (lf 8043537107742221467678) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 1157560353694859278) (lf 47834058006599) (lf 47834058006599)) (node (lf 8120770601) (lf 801717702841630732) (lf 8120770601) (lf 8120770601)) (node (lf 3490145) (lf 909835987520634918) (lf 3490145) (lf 3490145))) (node (node (lf 91277957943850287122137102) (lf 7896026211044618059816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131406606491847) (lf 10805477412) (lf 131406606491847) (lf 131406606491847)) (node (lf 2039929) (lf 801718802353258510) (lf 2039929) (lf 2039929)) (node (lf 954842291477438480) (lf 115462277857362) (lf 954842291477438480) (lf 954842291477438480)))))))
set_option maxRecDepth 524288 in
private def p31448 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e142bb49158cf619dc579867915ea173c2e68aa115d6037c06e896d122a05cc2868309028e12f415d8123140b1b743f086c69223184433b867915ea159c2af835f06ae0bd42798ac70c2e2bba3a7c7af0e9d0f1e33b867d157e0f1c557867b0af22b02470c36906be07a23d6c0d3000d0f1e33b867b158219f455f867915860dd45588589078e2ad42e68c80878f15c48a280110ada0eac33b867d157e19e4561837515621624589841d0a124514008867b158219b41b4836506ae15ec50281c7034a294401e8ab3078e24443a886970d6a1de43d68557227a2384115910f014944f633b857106d60da4060808100fa44f2528c67706ea2ac48a280110ae20dac1b480c314a22382559c6770cfa2afc33c8ac306ea2ac42c49145002215c41b58369000a00d48958bc901822dd44da88e102a201a45cd8ab3070e0452488c6770cf62b0425e891101aa001a8a2c6770cf62b0433e8abf06d20d942bd8a05039219dc33e8abf0cf62b042bd8a050cf22b0c8a28029004e24444708175084a0dd455885090b12294401e80a90d6a1a5c3a883c694a319dc33e8abf0cf22b0c2c4836906be2d4c02381ed14a1451e05486b70d361b240915145845208ac502802711c1450e30882f4a2831f1c89fc7e10fbd42e685c8198a21f1704032910e8d9f1a8c367513d956614d44da4bf996a607745fc513b8ace0dac1af814ca27303140b4513786be0d5c42e82f2a11f0b8c847475f8886000c3af87a70d151a9e00f86fd0fa21a9a855c6ff03351c1e38390ab070544d613a8684a26712441c751318cee151c2ba512f8a2a0532896c33302d52526280852522190bfe896830305fe2522896c945060e2592886d10d028d44562af8677222944ae1ab855f02d5441e2ab910708b544a601b8006a23f05ec28a911ea24f05ec187832f06d9449622584eea24708b40f65121818e0bba88fc53b0ae9172e33e84350b9544762af856106d9446e33e85caa2331cdc1a6503d8aee40f40e851178b7a1692881d1030699059e0bc8166a22b16cc20651138fd21b6a888c6a30f05443e2cc82128f931a6c3e4510d8aae1b743f08778a21743bc0a051098aae115c883c7790ecb1f843b2477f8d421dfc2ab51058ab6101a881c7350fd31fac3f45101875a13ba87fc6d10d7f1f4c35f460d899a183287ec32f21f70cc40d250f9827a1d74369c7bf0da543de09f80e0a1eb0bb4146825696832d0c5a0836c981308d418981e6980f301c604836c8e5705f4872856d06d9098e0a382630dbe1f2c39550f3862609a2878c313046a0db20b2c17902c943be371834d0d421cf2876c51d0c9d23ce0bc817d11e543ae19782eea1d31b54873c7a70e2104b60be84cf025943960be812ca1c70cc417a50e182f20ccc0b247d9827a187c36b87750fb1437e03a90db0e8d437603a870121b71efc35850d98cb617f286bc0c9000d196633785330cb143563378658a1a71f8436e50d18ce219d42c950cf88ca1132866c75d21971efc3ea47698fd61da23aac7eb0ea94326385879b8fa21e6a340c1d10e161a043cd8596a18f1a043cd8590a18b1bfc0cb47878f0e15da861c7030d831e9c360505989b6416242ec1910cfa19e433b85670abe0da41ab885d212618a42d885b3041a021c1fe84ef2183033c00350bf8eea1d2a343c68700051a5638384430d2a1d8a85ec1f503a942ee055808ca17341f437e4aff8cfa19ec57f50b7818e001a85ac6950e2942ce38990b180061a3e348868ea15f1a5438350ad8e0e0e14855c6950e9941561b890548d5f1f4c35746858d0a066a55ec67d0cf615f42bf8abca0b30dc482c4aff8afa15fc57f50a98cfa19dc2d8505988e241561c2844313eb1d143e9875a90bb19e433b885d0c5119fe33f80028e1f00340c746898e1e062c34486f48df71a5437d41cfa07e073a42ec85d13ea19e433b862b05a241541688371207e41624fac1910cfa0da41b2835f18e62fdc0e081e918de06b40ef85bd13e911061b88440a14f41f4385505586e240fc82a505b8006416c0c750a586e2173c2e68247211a1102851c7750ec142861b885d3212d427e3d3875ea13b07dc0e8509b85c241ca37fc5770dfe1f4c3c35099818a001a84bc4410d1b1d7c346878aa12b0ec400350938cf219dc1af835721230bbc315508f86e2110c124908d8ec21dd4392508b83fa066a42ec6790cee13b442e862aa11306b40cc508784ee41ce2bb907304911a1637f86850e3e0922842d0330e3d420e38f86850dfe0662840c27704911e2e3c58576a0ef032483b507f8e3a41f63e886f0a0f741e48398576a0f3097c123507788ca039a83ac577048e41ce3c590718f4e1c8a837c7bf0d0d41ae81f81d290bb0b44630819106ae0da4107906f03ee40bc38786890f12217433d857b20d5217633e885d0aed41be0fb902f20db1c3434286ff032d41ae42f8576a0d309ac0cd50678cf619dc24785f4a0cb0b841245063819e095a830c0cb000d417e0c6905d8006416e37887d10cfd416681781d320af077c5fe5055a05e31f2829c035000d41462bb8385209f1e1c826c7d30e89412e2bb903d03a941263df870ea08f1a24822c7890aed410e2fa8297093d4106817903f8aee40f6387903b8f7e1e2281cc1f7205e40de0cd90358e1a40ce3e986fea06307dc5cf502f83ee0752816c36f187d) (ReplayFast.packedGroup 6 0x2c3418481730cda0d7c1ab834d01fe18142f083c7020627ac1918ad304960bba06bc67d0cee089c50f812515d5028e33b867d0e6e19e4586830902e6015c33d8b0b0cda15c41b58369020a041c4f583c705620c9c1a68125018623a41138aeb143d016633b867b0cfa2c2c36380591236028c33c86770cfa2c3433d8b0b0b9e2e8c33b867b0cfa2c2c12c813f00ae15c41b5836906ca049406280c311d2011418380d70392283206bc37301cd028e33b867b0cfa2c2c15a8679161a173c184850d00ae0da41b28b3904c6049458d81c9036e287a02cc2b502e612f408f40578cf219dc33e8b0d0cf62c2c01e80fd123605d425e82bb00b21ae402c86790cee19f4586867b1616037c55285cf00ae001c0628ba280b319e433b867d161a19ec58580df154a173c14089eb01fa246c15d84bd007a19b41b2835701d603b41e380590546176c30287c70d2e1b7406b80a312f1035e0ba850d15dd028e33b867b0cfa2c2c07e891b057612f43368679161a037c55285cf01d60a044f580ed078e0d941ab80590546176c30287c70d2e1f7c394830506be098402b800701ae2f4c57d85050c7e1844172810080af19e433b867d161a19ec58580df154a173c02b40598cfa19dc07e891b050227ac0778b0301d619e4586867b1616037c55285cf014615b42af86b70942033c00390f712f2015e02b8059151e060411246c98c022f5a35bc67b0cee0a542fb40df8d7a19dc33d867d161603f448d82bb097a05d401e8679161a031c06f8007006a1cbc09186c70d921a5c34d86dd0d6e2bbc4bc805700a2016454788e9044a088c20f80a88e5f19f433b857106d60da41b280110392030450f801511d11cb60ba8abe81bf19e433b867d161a1434282897901be2bea384c34d02421ce42fdc7cb0d910a062fd8281000d1ae64bc850d15de281408f46b58e720d322fdc36b0d710a062af836b06ae44e2080c2f315a5028e05190990cfa19dc1b5836906ae00d42fd820d22562a744f5806711d20154029822511ce040460c40a38cee19f407e891b01460a042fd80070cfa19dc2af836b06ca0d5c0638169053e27ac07683c68d230d941af80c704d117ee33c86770cfa2c342b3855f06be0d5c01a803716ce217417a84f317022b4c30b8b068503028c33b867d0abe0dac1ab806502da27ac0a881011761028e0518b890cfa19dc0808b5f05022a7481884030b6d0a065c4810116be19dc33e836906ae083c20185b0820319f433b836906ae019408040a3971219f433b836906ae028c5af8101841a0a02051cb89171e17ec0f9810100ca19dc33d867d161603f448d82bb097a05d401e88a1002202ac09088e9005600b436481a707221a6c0cb86b70e0a028c34884190e960e022fdcb890cee19f454e85b320610a060fa8a9c84ff19f433b8571222a16da0dcc175228d057636487cb0d6d04062b8856d06d20d940e383ab122103f60ae80fd0cfa19dc0038035006e06e44bc827f01ff19e433b867d161a19ec58585cd0b9e2bec06e8aa481fb03ac33e86770cf22c3433d8b0b0cda03f4068810101fe032c06689eb12f22c0c1e385fb095e1784158832717ae31e461c8131025e42945698605226e1f3c14086a30e5d0ae60fd8c1c84ff19e433b867d161a0c24286836b225627ac075867b161619b42b3855f06be0d5c5e98b7b026204bc0ab8b0715a613cc177861110ba090431f8c1f0fba0a4c35283c70e5a0ac413f415d86d20d941af835702ba1caa0dcc6790cee19f4586867b03722c2a0aec03d02ba001c1b586790cee19f4586867b161619b42b3855f06ae032406a80d301a205a457d8aa512f227ac28285cd060a2c545778bd30dc604c43508b070fca13c4308863e82bb0dac33c86770cfa2c3433d8b0b0abe0d5c01a816d13d605744bc81b981b6016402b8afb044a2a3c2e681818b1e32020aec171006a004401e86790cee19f4586867b161619b41b4835f06ae14341848aef0dba1a5c384873711c22a3c0ae8a1f057208841a6832b064e0c8c54e83c715a608348758191049606e40c08aa482bb19dc33d867d161600a40118ae111d2088c33e86770cf22c3428684230cda12e40b987790aae14c458187370d6a0c242b6836501520294008801702ba246c1a690e50562041c1e346cd8f021b32887c039000d423633e8677041616ca579c10721c92bc614e85f695df0c240a34a518192112a506c67d0cee28342bc8a50941b19f433b8a0d15c12bae1b4836503912b562ab80a50d3a1df2563c6e70eed2b0e0a680e295831b243e5877a8d7300d4895469d8d3a1ae23b9c6a30ee51b9e3f586e6957f048c5028146956b17ac559c71f0f771f4c3dd4ab1a11a0912345c68b00052abe09280c5022124566258c6f08e23212473c67d0cf219dc473891516192a8626d908e94e3030c4744a518afe287a506c57b1419283e24f85f4922b163454948e78cfa19dc47349118cfa19ec33b8b0b143e15fc57048e78b12163c54746bd86ca0d7c134463d8d461af2183c3690cee19e457a867d15e20d7c0f88a710b162fe2112c8e10cee19ec579867915ea19f4578836906ca29c42c585790af62b5450781c90022009c5fc867d0cee2bc447384250cf22bd4538858b16260c1c112866d007a017c48a80a9006e1ad448886970fbe18f24b6d04f0aed098e0b982628f0b)) (q (ReplayFast.packedGroup 6 0x239c5054a1386de0e14826870c93d7313c2388c7291cf19ec4f58aff11cd28463e9874507030dbc1c04a0b93d62b742bd8a0a941b19f433c8057160a18545654a0986de0e142d28a058faa1d1a501c5cd14291e2631a85770c3e432c3c448e986de23a23eac7bf0f491bc63e886f10315188631090470fa91a3e001868f0e0928062bb80030d1e1e324f5c67d13d527f6149811491cb19f433d867911c927ae50b8aff15b5247633d867700ae283448e857d15c5279631090cd088525e623b905092ef09ac83947158e2a188439987da92cf0dbc1c280030e8a1f4c341468d8d1a110a4a5c67d0cf6252c55e8aab0af62ab23b0c7610885252e33e867b1402280c2bc89fc9277284450985791411247633d8677141a288248dc27520e5244632985a691d742cc0ea47a38fa61e8a474d0ad0335239e2bc8a1891cb2c2450e857f15bd237e30c86170451236e517859b145522d652a8945008a232a3f2c61314bd1f8e5aa81e318f91f7e52c8615150d1f762d0859f00ad1f1e5e782e719291e3e46f88e500da22f23b9c577209e0e023a5c2250cfa19e4573859b14d6162c574473982a201d4001906f0d61088e00b8223008606e239bc237017d1cbe29e866a8e570a3c12b833302191ca621c823f0181193618e864c8e0f10bc28885748ddf05f4082816c8dc710dc05f46dd819e113a320c3090c811b1e2ac855d07ad1af62608541085215d235dc557158e058a35cc173060204cc0a146a582be13743b986ee8d4712c4077811e828f05dc022850b028d1a8615d84bd0aae2b0408f469b8e0e066234bc3d706f508a634b86790cee19ec58780570af6288c1b4836503920e8411446978cf219dc33d8b0f00ae15e457246918dfe06621e3c78f0aed08a611483c686d70f3c01b805c845319e433b867b161e015c00885790af62b9451182290052009c48e88eb057612f421281b9007a015c33b86790cf62c3c2bc8ae50af6288c01388eb00520dac2b3835f0d2e1a6c3488ac28d3744ec0744697807a19e433b836906be0dcc57a804703ce2a4a321c5070e5908a602b86790cee08a41158a23004e23aa22dc7b10f021aea22cc22b084a02921e3c0570cf219dc2b8856d06d20d940e483ab144615f4572430783be2eb2182c7810dc50a061d0803081af035c4bb8967026a24ea06bc0d7138604c456842638b7a2f3a081c10305ce0b8461d42618d461bba081cbdb05c62eda02cc22511ce0162080c3a1005d035e099812f13c9028e17381d280b319dc1b4835f16a607b402c88b50092236a02cc045008e252a02bc67d0cee159c1b5835f00ae01640a6897881370e84016405980ae19e433b867d161a19ec585857106d60da41b2835f06ae0164075809b01861cac474891b014608940228b1b002a287c5ab85cf154a30244738b52814715c402b80d70ace0f5a04dc6790cee19f458683090a1a19ec585801101362bec13080a3123612f408140ff82e60402051c26101ae19e433b867d161a0c24286817300ae19b42b8856706d20d7c07f81430dc61a843f2864303e2028a130c0d700b203ac33e86770ace157c1b5835702d227ac0988b0708ca13ba04dc0d700b203ac33c86770cfa2c34184850d0cf62c2c33685670abe0dac1ab85cd096a026c0b489eb02622c1c27984ef0c2210ec31f80d98fc61a6c06c409b8cee19ec33e8b0b096a19e458685cd061214340b9814301361b7a0c0c4b5020705cc15d8101824628140a140fd82e6137c3b786a50db6050a06bc05901d6015c33e86770abe0dac1ab816913d6035c58381310a562cfc07e891b0cee19ec33e8b0b057612f433c8b0d061214340b980570cda15c41b5836902861b7434b86c70ef2048c2ab8011013e29c207ec6770cfa0d5c2af805901d60dac0b489eb0262040206bc6770cfa035c07e891b020303fc5e940fd81ae19dc33e83570abe0164075836b02d227ac33c8b0d0cf62c2c2b380ef160603f40808afb088a18ac27840fd8cee19f433d8b0b01ae19e458680fd15f604062e68bd281b31d9c22c40d78cee19f41ab855f00b203ac1b5816913d60d7c0978ad301b22bec8a180d681b319dc33e83570abe0164075836b02d227ac0978ad301fa246c0a880ff01b200e45bd40d981b2001a07ec6770cfa0d5c2af805901d60dac0b489eb0cf22c3433d8b0b0cda15b42b384bd057603bc0768b03078e111425084f10bb6184406f85cf154a092c35e40df8612143431f91410c09036633b867d06ae157c02c80eb06d605a44f5812f15a619e458683090a1a19ec585866d0ada0d7c06382f30c2213b406b8afb01b20354552891b0b9e0ad425e80ef0c7e2c0c3ef84a10d2e176c3e3860481af19e433b867d161a0c24286867b161619b42e684b50c7e1f8c04dc69b0ece116a02cc0590d2e1b7404d80d70cee19f402b835f06d207c40f18a8e81af19dc33e805706be0da40f88bf9151d028e1eb88e70449026e33b867d0cf22c34184850d013305cc0a340598cee19f40b9867b16161b1c02c891b097a0aec08f405980b203fc5d1405980ae19dc33e857106d60da402c88e9024a030a02cc6770cf619f458580a3160612bc3bc86e90cf22c34286817300ae19b402c834305620f1c081812513d614c42ab81630136026458d40598f8e19dc33e8059154a19ec58580a3160612bc06b87370cf2) (ReplayFast.packedGroup 6 0x17a8cac54902d5464e1ec8384a3230334829518f84f209228c6c313045a0db28c5c6332305461612c9184a31318c4315851322a92d465a88b4f06d9461e85981d0a30b09dc12251838c0217528c0c431223545fe3e087029d1b031c746517d818e3eaa8bdc125005945e62388382a2ef17248bac42b0715440e8818656a2e70e44235838ca2e34294737516f88d60e128b6c46b0bd545ae1708a928f5742d43d55169818e3cca8b3c465089545960d081a5057e0a8c1a981c8a2c7414c6da5161a0e21a2a8afc44d089611f48a0515d87de437a8add05d03154566317862b06761cba8abc6310c520c443275155862e193a8a9c2c30c150c6618c805ca2a3033c12a514f84d62b728a6c1d322971c8c123514987420e32154d14903a50a96154835105494206170908086330c640f4514985a218c2582c1f31609451e0d98198a28b032489e514381921194528844d06f611f41ce91408e9f1d3c3bb514189c613a42ba513d88c2113289dc36706ba05ec0bf81e900c544e6064844ca26f18bc327834f0cd544be3cd8784a25b11941bd512b88c20dea888c0c9089d02b6056805aa21b42fc1c2510b87220dea87bd0bf070543ce0629052a1e316f42c250ed8d661c4a873c2791901437e1ce838a95ef06ac57b50cd83f60742856c00b2161429613e819aa0ff09dc549506f8dda0d32827c1f50335411e3ac8776a087130c305503b89a6110a818d0a703a1320612f8244988f0d640f44c3b8bd215fc0cc4c3985a2307e135825684a309641688250983b077c0c74c0983ea07423dbc5e90bca0ca633783290f6e195a5d6c12500612e8e18b8ac0971f0e5c1c14b7b84d62d7e0d381a28f5f1ebc2bb4b578e2607424fac38313ea10fa5a9c2eb04a92cfe15f82a2967319742d84b1b85a2074a58ac09700992c3e0ef8afa961b0e441c14b0b88e211d47374b0788562c0a582c6510b712c0e11e911a95ff0e846724afb836e2bde005818a95eb09ac0d247b588d61ed233fc6870cfe412483e879383a6063c168879295df069c0d04aeb84160682558cab1087d2ba61358ae1834a068c0f981a715c12b9e13581d503e60692572c39115c70f641c54ae18d12074256fc45106f52b7612f8adb848a2b6683f818e95af0a4c0d24ad381960a4c12b49e585c22af24a4c1a70fd707cc0d047e1801a062a3e9c6010fa31e1c3e5c7bb0bd10c3618681ec8f7f049407147b78efe1fba3dac3d9071d1ebe851843e8f4f1a0c82683828f3f15f42ca479384b209523c8c5eb0886194426986308d2b0dc434a478186e22792352c1710d491dd60b9910c8e8305cc88546a182e62522111c4230445037e33880de8c8705d435044b7896e190a0c0c50703011cae065872a8d4705d435146418ce21902399c2c521e105160b98144828705cc0a1414182e6050232ac66f0ca9195e33786568c0b19cc302438386de0e0a054c177015102960bb80a4824705d4091411d82ea047208fc175023d04860ba81208c7f19c431f45c18cea1702372c7410dc91a4e3c086928ddb1e0437640038e66000a393c7330e4d1b6639986d88d8b1ccc36246d78eea1b5a361c7750d851ab63ba86ac8d571dd435547598f5e1d623a9c7af0ea51c663d78718801f1f2c007476b8f961daa3b3c7cb0ecd1dc63f087708ea31f843a847318fc21cc23b7c7eb0edd1e363d387b68dab1e9c36a47838f7e1e7a3bec7d30f251aa63e986a88ef71f443da47798fa21e422bbc78d0aed155e3c185568eef1df42ab473d8ef6155a39dc7790aad1a7e3bb8556869b1cf41a646998e760d32007c699001d1a4e34f800e80071a4c00146838d06000a21fc371087d110e1b8844282bf05c40af416182e20582053c177014d0e161b7838482c705c40b146ef8a8a1bba397c6770e5d183633d860c8c9b19e4326473782fe1cda371c17f0dc511660bb84588d73140435c4ac782f644ba561c17922592b0633c90ec957f0b1487940c382fe030a05ec17f017902ee0bf80ba818305fc06040bf82fe02fa0a6c17b029905b60bc816c82d305e40b445c98cfa17222e3c67d0b8d171633e85c48c9f19e4327460f8cf6183a335c6770cd5182e33d860a8c1319ec30446078cf6181a0b5c17902d519a633b86688ccf19dc33346658cee1992331c6770cc5192e33c864a8c9319e432446478cf2191a394c17f0e512af6124872303a51cfe1a6855722221cfa556c6f10df92aae85c818a954b077c81e47358e6a0d3254ec34d0e821cfa549c24903aa1c8e8738722951f00d4055805e950f18cc31747a58b7616ca207c403071d10262bb903b0f49085e207855d081108461088353042d1a6e1b7869a8e2f1fac38b4a71879e07c2535d04d0de5283e235868c8e8b17dc14e8a0e8da31d143e986d08ec319ec33b85f704d61d8248ec67b0cee15b42af891c8ec315dc3c690730eea237c3b04a2b86de25b2511c6530c41288612f818891d319ec33b85f70bea09ac23588e8943f054486f46b38eea1aca50cc4770709247682185f691cf239c48e4a1786de0dc462346b18f7e05443588074929718042f4493b8cfa24ec4a5857f0af62b5a4a5c67d0cf62bdc2be8ad891cf252c4734a158cf219dc27686288f831e9c3e047d78f4e1f5a4a5c5e3129527ae4f58c90941701ac03688be927719f433d893a857307d415c48e78cf6))) (q (q (ReplayFast.packedGroup 6 0x19dc2fa846b083a31ec346c3710d19107633d86770bee09ac2fa846b09a6016433c856d0abe0d5c315885d05a2107424f816921261adc8f58bb117121a945b383f9132700e404946a582a204f487f80fa883b215484941038cf619dc3528b9b0206322442e8c1915e201640818c890d4a2e6c33b86790c5218ac1688c6f190a32245e4885d1832134c1b8855f06ae1e2c84f844308d624541c7841d07f2178c0b59073186219b606589fc883b08a402b84d306e22c4c33690450f161b4c84f8443088211ac236846f0a0a0e3c1d68225083a1cec09d913f0c81040e02c8c6f02062f2242ac67b0cee0a5c2fb46a58d4a2f223c0c6530f011a9602c8c6f06e219e433b835f06ae040c64486290c56217426982ef18321adc642827f88ea1a32081c3710cee159c2af835f06ae184426d82e709e20bd45688a0d0b3a412a02cc6770abe0d7c1ab8a1500b21a9413f8103173632240b482f517920b9c42a906707f2321452a865302a2270a42ac27f0b321a942b8855f10a9040e13f85990d4a15c42af810310ab1034183c03921ad040e0818a1506ae0d7c17a827f0b321a941b4906707f2084c52a81fb03aa215481f4103942a0d5c1af899304fe166435280590cf219dc1b4810320ce0fe41098a5503f607a41838a35146618545d3815117b5040e50a810304fe166406786a50ae2157c887840c932701642af8357132e264c4cd8169142a19f433c89e906be0d5c17a8bdb0c2a26f24cdc5bd04fd264e02c855f06ae05a402b82290b1619dc1b4835f1325265e02c86770abe0da41af835702d2265c02b82290b16264e0f48992932f28541ab835f05ea01642af816904fe1a941ec867d0cf20da44cb85bd13d226f4081861518aa2e9c4cd81cb03d226324cdc67d133628248f584770d6e32624cbca1506ae0d7c17a80590abe05a413f85990d4a19f41b4906707f2084c52a81fb132e266c17385bd19112976359807494ab2dd45c08b7f0f8f194c3d6c5bd00ad09fe352827f0766435a13fca550d4a0f6402c8a150cf619dc2b6855f06be0d5c1dd80050072113c17a87ad07ee09fc25281f323d617dc3e386b704d62e3453047ad8abe0d5c0b48b9f179e2de40a887ac94ab1a941ec8059142a19f433d86770ae2295452e85f704d61f1c5b58065222a07cc8f586b717192ede8768074971b2edc5498b8c976f075438686af00ea05445498bb68f8f19f433b81030d6e47ac2d987c696d7297450a835706be295417a867906d2298463e8c95079e07a464687e30c6a297a530c67b0cee17dc13586a507fa09fc0f991eb0d6e2a4c5b54a5d94aa01642af86a5075a15b42529110934f26e44d380f111ed295602c855f06ae05a435283ad142a0d7c8f283f9173e2f3c5bc815105ea1eb664a86790cee1f1c4dd89c10c26270a352ca1506be0d5c17a80590abe0d5c0b490a9142a15c41b4835f0a1207c45a186a5019e001c01c8213017e1eb446d87c6860f2fe4173830717911eb64c288db144e232c0338b7880b328541ab805906be0bd485480cd0ace14240a68b430d4a4544901803908ca1eb407146a586be0da40f4835705ea19f433d86790cee0d94081826914ae298452d8a5d14be28e42cd91c28a1300dc1e783b880b303340758a15087619f433c85710ace157c1b4835f06ae4824248920505e2001c01c8037075e0ecc081911502d602fc891814d00b22d0c52a8a5f128a29644c285090a52184c098832d0d4948260669207089d48162489204a40f0ecc0035205942a0d7c1ab920505260bd483152058cfa15c48f5911500724182901c0cd142a157c1af835702d60bd48a890632406041c1af8465000e11340718037158d480e066844b01ba043a5f5c1e900b52a965528beaa4030f643b95167819e459a5c9c2e320e525e635b829318ce25e45c951f38cf219dc2b3855f23e52b8e33e867b0b7a2b8c44e90450f0e1f543be87bb071a445c2c1846b03e6069c2f481a10326304a3e8c2790fa1301e42e8c1297f30da41b2835f06ae32240ef8c0696872fe40ef81e31685179632985e4a25f44bc2cb51ff8ef61e125e1c2e7178547f60d68196a3f742bc3cc51f988ea252a8fbc26b23eb096412951f389de18a28f8c67d0cf227e42bd8a8ca3df0da41ab81a3041d47b61b89044a3d719f433b836906ae083c10683fd0b6147a630085e4a3cf054403a51e58cfa19dc1fb85b08e2b1c540ea51e38fae1c428f0cc2d0d6e305a8efc5d320b547760fe8196a3b707dc0cb51d9818e09528ebc601191942ae0fb90aa8bcf179c8eac7c10f15243648680ef135d474e63c865318f547461718abc918b025c46251cf8c021e1c3be8586a39b077483e87e091b719f433b88daa39707dc81e51c98bf6048a8e3c35f06ae0bd246dd1c711b628d28e3c7dd0cfa19dc53a859d14f147160ee83c70df61f82084c10902d1470e2e78c8ca383053418a80e4a37f146c187814ca37b143c27951bb82d205ac8dcc0c5221d46de11985c8a36b0844109822f034546ce19e816aa36316f489785948b4719442d151af8c02160a8d6d0a308852bd60f98af492ef07cc0e58976a35711c41c251a9857a0a8a83fc2e120fd469e2a38404a34b031c7bc51a383ee43128d0c26b0345467e0f9826b1525467613b819892ef25dc0d2519b89a6433e06490cea33309f40cc51978182) (ReplayFast.packedGroup 6 0x19dc02c85b303e616c41ec85710abe101c61f908d11d2304a1afc35f00ae016433b867d0cf2040c3158c6b0b6607cc5e181d486bf41241af410380b2015c8e3810316de4234603410380ae471c33b82d10cfa01642d981f30b6215c42af8065080e0754081904918ce0d7e02b8c5d0cf60da41af8bf303d231940ef8601109e4112114c29302190166470805718ba318433e8bf303be107402c83bf0b7a21348d8405980ae31745f981df18c201640d3867d0cf619e41b48365039216f45478a8d151621341148b4c883b15c42af836906ae102c10988da8453015c0068c650b9e417a0e7c5cf0b25016620e859100b2159c0e7867d0cf619e433b8af9045217d41c388e4845319e433e80590ace2be40e786790cfa287433d8b09045223941d083871602177460281b7166501660e7841d00ae016433e867b0bca2fcc632863518d6040c6338601143615b457145e5883a16462de80588acf01641ec81cf00ae19f433c8bf30ace08a42cd8a1d071615b602b83a1036e2caa2b3c05717e60f640e7841d00b219f433d8c650b7a0e2c1bb83a1165606dc5018a1a839f107402b80590cf219dc816856d0c560b442b387dd17e6077c0e7456780ae15c42af8405083a016433e86790ace16f457c456786be0da40f480570ae2157c202841d00b2159c1af836903d2015c2b8855f080a107402c867d0b7a29d22b6c35f06d207a402b85710abe1014816841d00b219e433b835717e630fc63581df11b647bc107856d14ee29e44bc861505e2295a2b6c41d00ae2fcc0ef8c6b06be0da40f480590ada18d4632456d8cfa19e4114859b1519159e2c7874b06ea24ea20ec05718b910262048910857347542f242258f1607e683882448207015c83391f280b3318402bc8e100ae01648f281f91922475c08141e1806e4262081c10300b2479402b8c7d06e21e1483e81e10cf619f45458679152216245378375079e2ff45348b550afa1f820fcc05903c2015c8f28c7d02060dc433e867b0cf207e45488a8b0b1229bc1e7837917fa32345aa8a7b001a477a0fcc10300b2479402b81f903c20dc464687af0cf20da41b2835f0b9a17448f88a4b0d4a07020f0c05723ca07820fcc05700b2479463e905700b2479402b846b020619dc33d85f519220e3c63e83710cf207e42ee841d044a41141d690490c522a240e988df192907e602c91e506d20d5c2358057020619ec1c783f904262de41c6839106e228c415c878503421de40d3858680b3040c02c867d0cee015c62785b303e6312c1b88aa480b3040c1b8805700b219f433d86770ace16cc0fc85f5123a424c2358c350ec232520fcc0570cfa19dc2b385b318fa01640fc856d0abe12744f581e114fe1624536867b150219f453f83750af2298a2b3c10300b247ac2b385910d1a245423886c88d1b040c1b880570cfa19dc3468c7d0b620f64828468d83f216442c5867d0abe15b402c91eb0ace12742c78aed02060dc433b8787209a1a348c985b08d1b015c1e787e283f3015c02c867d0cee07e43a2868d0b651d1633c835f06ae1d1448e9093186a0bc464a82e314bd1d1633c856d0abe12744f58a828d1b07e42c8c10306e207cc81e45678cf619dc2b6855f0e8907e602c86790cee159c2af835f06ae2d0c01b83cf0776001c27891210c55078682b8c7c8207016402b8c7323ca19dc33e8c6f0b6607cc50b903d03be2fda02bc0590206078402b81f90c6a31d20fcc1030b7a078402b80590c2208a48e9879d03f2040c2b3855f06d20d941af83570b220efc0f18b51006e13c41dd4057820607840fc805706e216f482290cb0f0616441df87d5168600dc28483bb07b2134c2d281cb0c3d015e0f081030b7a015c32986350d1a325a364c1df18091a362de80570c261a32352c6b704d107e608187ad00b2040c0f086c903f21e7430885670abe16f42ca83bf09e21a923cec0590f421c9c3ce90330d7e1e0c33d86770bee09ac2fa846b03c2040c3e38c2d23c2215448e908b172e2dcc07d803907f2066c0a781f301251f1e33e8679208a092430a85bd113d1b260fc81e102061b2434686130b2e1e0c8f6468d8cee19ec2fa846b0d191b260f083bf0d4a134c1b886770cf607e450785f48d4b184433c836906be0d5c1dd803705ea07b43ef88df0fc907e60f086110206016433c836906be0d5c0fc83bf083a194c8e986a5077600dc17a8bd703da136c3ef46a58c22159c2af84f0883b015c2c4822883f31f1c0fc8c7883c3040c02c86790cee078431486a507760efc5fc841c8d4b16642af836906be0d5c01c803717b605ac17a8b8104262d6c0f681fb03c6260451381351459107663d81f986e246c20f0c6a5083a134c08180590cfa19e433b85670abe0da41af84f10c5621740f08c1703f2412482281e917ee077c131c5bd109907e6168805903aa07cc0fd8b7300720694126800683c30b444cb837105a216643c3878b0efa427c0f0826317a61b248d78581034e0e4433c867b0cfa2c2422190a108d62a8c12588e683c30dc482290490f16427c36a844303aa11040e9813d027611d423781fb03f2141c0f081e302c61ba48698098932f2f5c64b83710f1641142de86d5213e412402b813d027611040e9832d0a6e11540f081e30caa444c04c46a580b219e433b85670abe0d7c1ab909109e1107626980590cf6)) (q (ReplayFast.packedGroup 6 0x23bc1a386050f6204c44578425083225842d4895a8c0b1a6425e82bb0ad20d74308864b0cfa19c426c84d502fe05bc0bd857306ce1dfc3e6911b0c0a18dc39f87b3026222bc11589608f6705fc0bc88bb045626f21a3c56906ba1844325867d0d3215841aa86690b32199c2ed87b3068d23be0bc817b137e04c44b1467d82f205ec33e47b382fe05ec3d88131065622bc4a684250b5625823d8c17f02f222ec2128419137a16a44db469982f205ec0be88ef026223da1a3c34506860d1c26c84d502f205bc0bd857306ce12f43bf87cd0f62446c30286350b8226f4098896085bf18442b0835502c619a42cc86670bb615a41ae864b02fe05e40b7857306ce05f488d88f105be26ec4718acf12262b34565867106120aec25e822b084a1a643678a9d02a6047a16fc17f02f205bc16a82df0c2a04bc4f089e311821ecc4ef48f182fe05bc0bd817d12be25d44b988b311e225c416a82df0f6719c415d84bd0456109454e86998f9e1ecc30286350b811a36097850d13c518560bc817b02fa23ec09788f082c715a41ae86110c9605fc0bc817b0ae60d9c06b8615185a238c0b1868d0456281a346c17b12be15a41ae86110c962b3c286830902f226ec29b832d0cde05bc2b983670d1a2a743f890d50bb61a64503d11b15951a660b7817d122605fc471856f06c6109439f84bd0c162b32346c17d122615bc15d82b3159a0b2454f467b8ae60d9c88d41638ad20d74308864b02f205ec06b8615185a257c5678309137614dc196817f11c619bc2b983670b321724565859d0456109433d817d122605fc4718179137605bc1b38355041e084c0328163154e06745038015056e029c34e869882c703b4157906f02c518560bc817b0c3218543464c2d82f205ec309867d8cfa2702615c1f720fd306600284ed11ce112428b8c1796120db25f5c36706ba05ec0bf8bea982707740c54c078a72127a602c17502e211cc07b46d38da604e25fec1fb0b492fe625a85cd0c092fde256852d0aad0b26164860e97e7077c0e94bdb853a28b25ebc38d08520e3a5e9d0a7031d2ede5db81d4979f07bc26d90f897930eec21383bc97871df43794bb18266091a5d3c7210eba091c220825908a2039a5cfc54b0ccd24ee2138237089e24ec2264b9b891e0e3a5cbc12900552e368228b898faa445a55dc371212d1f860f287e0956f11d43c049dd8cb616c24ecc17f02fa00b248bc17902fa2adc4ec80ed122d24660bc817d157627740768918970311ac0874b7f84d203a25bdc17f02f202325bcc17f02f20fe40464ad995b2091a5bac27518192dce31a912e8d6b047c2fd86b496df0c841a64b6b87b202325b3c25901d12d6e175862a950310b45404b55858a0af40d141ef89b6110a0f5c1eb06b607ba253c0310056130421b836c82bb0aec25e812102ba029a251c4a70ab6128a5a6c4c109392d0e033832b02c52cce15f822f033a071a595c54b02d9272e06789cb04ae4384199816b091a2caa4e5c0cf0672272c0b58b2b8a7e113a589c4db08812c2626384bf07192c1e2fe85f70906183a580c5590aca102a57cc33b0a8617cc3354af180720fe41dc4aed8b9645d488d4ae3846616b4519838a958b0ff41dc4ac38986181a552c29903492a8e239843e94bb10ac2e247a994ba1ea254dc2c103452a66324864f0ab2144c3358630951f38947dd83df1f512a361a0854b02d52a2622880e49507144c3254a818462020405f4a7f8a8e29e619d866694ef16c453ac5b914df08cc88d4a6d87160e3c4fec53913f929862de859494bf15148d94a57897e129252ac6350c3928d604b801e946710d42e44a31899a183a516c20b0349289e24d8110942f17dc2fe84c30c1d28562a38668941f0b2c0864a0d8c021e5c2c34a098a7615042274a0389da113a4fec4c10e0d27ae1e6839f06d9272e19c810b0a8a05b24cdc3390a92085c205816d0852042c1c649978a92152c2dc422982f205f4114498582f605f406380e2930305fc0be802a8b5b10ac2d691b68f2f42fc3cb4979886a17124b5c54502cd24ee25f891d8a820db248ac65b0be923a62d985b9160e0682473c4ed07751786819904d070617840cc48e58be2454a470c4bf088a128246fc0cd0926112a46dc2cd0c1d0aae18f82ab22310ad615a85cf0c0921562a1885490bb02442a2810b067205a242ac33b0be6199a3f2c31b0c951f8e11f80c28fbf126c1c747dd8a8a2b0a3e3c4d10c1d1eb609583a9005908de288851708990176030805d046e03023d0c5630292118c07380e3058e43923cec6af0d7e01d43da80fa80af015c8c6476180ae450a3a5c05722bd1d1602b91408e0f015c38346bd80ae1af2399c057223d1b2602b87328aeb015c893436d80ae15d217cc05706d90bde17b834f05f11ade0ef8a208d4b47fc2ea468d80b2278a33ec13112c919ee54c8a9b0c262a5a33cc1e303a119de3c3877d21e117964b589cb025e2b122c8c921131604cc4c24571815600b22b6c1450acf116434e86e08abf07cc549441d8efa1eec2c38b7b0bd1101e0d9819686d30b9c0ea436592f627fc077890286bf09d41224357a16a074a081c6010b7a227202ccacf025e25d202bc0570cee19e4081862b18d60d7c633836500b219f42d884030cf617dc13585b303e60da41ab820d0d6e30ac1718a9286cb015c1af8c670cfa) (ReplayFast.packedGroup 6 0x10c022912e82b705f40bc88ff055e0aec4d985ef13d9055e1b3857302f215a41ae81570c96004c5ec911b137a277c30b89e882af2a1c2b98367223615a41ae81790c9e27a20aad0d30285054e0f9808a814305ec0bc80a10c6e24e2050c17902f624cc494801300b318cc30b862f17b1004e2b7836302fe05e40b7817b06ba15a40be80a100b2054c09a813311da22a433d89350cea10940aa81570b32004c06b8631064a192c32b89390fd213fc34f84bd0c1e24da009c05902a604d4099815d02ae05540bd817f02f222a433d8935084a08ac33a817d11da02842b7836302de0d742b483670026176c32d864b190e24e427f83030b161cf43bf85910f92183c49b82bb0af60ad41a6891f124a0c7c55f8927052a0702009c17b02f205f4476856f06c60d742b4860b126e0aec009816309fe056a0b1c15d02f605fc0bc88a9084a19d40be88ed02de472439e401382f605fc0bc88a902fa23b4408801282af05ec02c8153026a05e4099867b126a02841ae85690c9e0b6c0ab415d82f605e40be88ed096212f44988537126d055602c817b02f215841ae856906aa14a406b819502f601640a98133026a05e41ae856902aa0c0c0adc64f127105560a98059026a04cc0bc817b0a52035c293892f0b5e248c190817d11da14944988537126e0aec2a7817f115219ec49a822b0cea15bc0b78573069a15e4366892b070e0eac008812282a705fc0bc857306ce054c45d815b02f205fc0a988bb00b21a640bd892905be23bc15d84bd02aa14040b7815d01ae14a40b1855682bb055402c869905be23bc25e817902f6054c494850102de05742ab82bb02fe22ec0b1c81f02c6004e0098a0082c71b3c091415d80b205e40bd815301420d742b483670a4e26dc0ae89bd02c6192c64385e50cf9058e1ae856902c50b6e2b0835d0ad20d540cac66902c7193c317415d8ae60d9c2d485c882ab05e40a9857306ce19d40aa415b884a055688d89bc82a715a41ae81530c960554318415382a605ec02c81310cf625840aa80a102af18b464385bd1925054e0bf817b00b204c4457867b12c210940bc815501ae19bc0a9852b0d3202842b7836302de0d742b485990cae1fbc318864b0cfa13fc3bf84bd0c1e23ba0aac17b00b204c42b9836702aa446c4b0415582a605ec02c81310d3202842b7836302f205f40aa815b02ae23bc2f7853712ae044c0768ba50cb6182a0abc59902fe05ec09888af129a019c212822b0cea2054295869902de12f40ab877f0d3e155c38d86e70c7a07fc5a180a70af603b40cc80130d1d056e02c813102b505560a98059026205540adc15b11de055c02c8699097a0aec0bf817b026222bc212822b0cea054c295816f06ba15a41b3873f0c9e07a417f415b82f604c434c817902fa17bc29b8957022603b45cc85bd173905560bf817b026222bc21286750a561a640b785990b5e256c034815702aa23bc2f7853712ae257407684b10d75055625e815482af05ec1ae856909fe193c4b2415582fe05ec4578425045619d42b7816f0ae61a7c2ab87550c7a0f9c053857906fa00441d5895882a705fc0bd8059026222bc40a8699014205e41a2832d02ae054c195832701ae25344ab85ab0bde2584477842502ba005400990b1127e1c1431b819d032a18e4611865b02c5016616d857306ce281c0be82db12260b7c566834302f6257c0bf88e302f226ec0b7835d0ad2016411584bd05760c241a3815b02aa1ad21a3c3090a1a109411584bd05761cfc0a9864286870b6c2b983670cea281a02cc64f00b10b6e050817f02f205bc0bd8615068e04bc18088c105b6153c2aa84b1097a275c4f083430a6e035c302864109b22a72320c56f02f20adc46d897e8c0b15bc1b187f10caa17c62ed860a8a6f15bc1b185ed0c150d0e0bc817b063e0c944d685ef01ad0b6e0bc8347025e05fc4608615014205bc0bd835d0ad214dc16d8343055e0aec4d689e10cf6277c21285ef01ae18142ed85f113ae14bc32a87ef0efe193c34646058ade0d8c30545ef8ade0d8c2f7860a85b70b6c30241638ac20d540b1463986ce0d54107463786ba15a432745ab8ae60d9c2d585c88c0b0d1c097817f02f2230430284d984561362302c347025e05e40b78537060219ec4ef8a9d0fce0d742b4864f068e04bc050817902f60d741b3868d13c619042f2c58b03d2164229bc1790cea136633d89de868f05ec1ae8569068e193c4ba434782f205ec49983230c2a0c0c16f897305762a1c338817b02fe22cc0bc8933014215840b7857306ce0d5464383470cce035c29b911b12e208ac2de9102868f176c0508c870ce205ec0bf88b302f205bc2b98367223625c411585790b122a744b485e50f9e2fe41b9896e85bf15bc1b1860e82c718bc33340a18ac20d5430881630cce0b7c2f785ed01420b9c0bc817d022615a41ae86110c9626ec5678ac9154e03cc5cc863517410286308856106aa199c2ed86690ad20d74325817902de05f426a84db09b20d1c34c867d0ce2028409887b1134e26e425884798e7a1dac23c40a18ce205e40be811302fe05bc0bd8929115e255c4ae80ed055e0c9c258847917321db43b486390d9e1cd434f80a102410d1e0bc817b0c090b7e0b1856906ba1844325817902f60b7c1a38605826a04cc30b8938868f18442b083550cce176c334817f02f6)))) (q (q (q (ReplayFast.packedGroup 6 0x1eca5fcc27517f11ece1b787b297f303ec36086bf0e921d6c3d84bf7815600aa02dc0ab00b52fce1ec8bd9945628425e8c0c51cd92efe17081d2974b069c8ce4b9f8346467c0d04b9d818a39625ccc27503312de61358b43822e03e259fc0c51ccd03de07b80fb055e048a595c0030e9b1d343b187b0962b03147314b11818a3992573c0c51d052b860628e8e957711cc8474a07834e00aa457c1a1034a0afc0e440b59576031c05a8005077222bc1cb8a06915f0654269836f15c20dbc4574ae195c20324695893319c12b860648d0c915f001467b8cf119d633cc3c588e70fae33644578cfa95bf03147594abb800a0ee43b9c3d9032a134c55d8772959f031473a477386de1dca566c0c51ced2aee1c88adf15752b260628eb4957f031473c496192c2165255ac27915692a7e14e81a281ab136c6f740b5879e02d406880d506d600941bd40b5800a0ee45538a9f01692a9e2338a9c953f02dc214802c816b00141dc81950a762a7c1b6873308d20dac03080b501d12a7e0028bea953b0ea41bd4a99877e442a1a2c5a5068a47f2543c1ad036e340253ad05d161d297e11882f894a70a542fc4a198cb629d44ee4a1188e60e12507c1f7230d281e1b792008f8f11cc28483cf07b21f1c0ca49ef953245624f6c473070527ae14181a493c708bc10949d78ab2158c24f49c185f244742b7849e937f25d407149bd8a7646f24dcc125155e297c08649b7806e0f2c1b683e9077126ce11c823f00bd269e1fa83ca816b02d44d2c31303d12686134831501c5014626284c101c601440164975858e1314872497382f605fc02d4971827e04ea4b7c1df15c11aae35586f892d30a540cf49658c6a187a4b1c18f0b2e25863c186f492bf15ac25246b5865e0be21e5c3cb0d6925762d7895b834a2cfc0d04959869e0d6c1ac82a30392068a4a9c6010fa10b6e4a982db124a04cc4d242db826a0b6a4a9c953153e04c44d046258c4a0c443254127824a049c08381a312af069411781c892ab0f1c83990b515cd24761de8bc912390a1e1438a0f0345253687590fb05dd251e32d8628928b06f40d1493f8a7e059a231c0c908c60524073493b82fa05ec07041f9831a07e437b4939867e19a249bc5130c8d24d6328861c923f033c48f493385c241ea493c6fb0e4e249a495c25f124d24a632d85f6924f06340d391a10489248e063891f852a094a243c29d0cb643640d185f7090e236a47fc293014923ee0fb90a491ef00dc86b48f183ee47f2477c0cf04a5117e22f881491db0b9c81748e585a24542470c47d07192306238864c917711cc32648b38a1e145c1dd48af8c6a0b9430f481f835a207a455c44b0a1e305a40fc27d033245fc4a5481588fa112a408c3f7071d1f9e066848108be112a3f1c4d303291f3e1fb83bd14da0ee23e6ca51089a14e425247c9806e0fac1e583b88f8f134c82a47b38f1615dc84f90bf0f630e143d7c3d920760ef23b6c4ed11ce24ec1de4769a0fa1c7483c435f84be0d7a38dc27504491c2617186cc8dd30b848b090788d9b077c5e98bf28d770b8483c46b587a20db234cc4f100251a360628de08d0327f41de467da1ca04b433dc4c5071119361b887ae85ff05d417f4643882a2fda155c2fd055512ee1ce89ea844712ec11146418ce6190a050c22b014118f60068c128c73002458a463786de28620e2c2cd064d070e0e283610385185629c88e08453032c114432d81960cb2181c3350605181626482c88bdf00e45bc45e586822e7a2f0c3411655170616787c68b57130c472453788721f8a286c0cf089513fe28e87e489ef148432644f58bc2161a26cc42d017d116e1a98361053d0296065825281431094052845b0141107627b855909e90f9e0028125155e1f74086434788ee0e0a1a2c7d50e010d0e14e81a4865b0a5c12943278992183a181c6270a7a19a2180c49b07190b7630c82dc85ff12f415d870885bf067410742dd864a195216dc12f12a90ad63bd85d8832b00dc1dd416f8c0210720adc25f20b5055e247844e82a70ff41de40fd818e095a050c22b0b81016632985ea8027004c5e3805903be2eaa02cc35d06ce07a407e803d00b2004c0bd80a102fe232c46988ab0a56054c2808301028a184436d876f09bd03f60bd801300b20d9c1ae81ed178e2cf40f1817f1196234c0a9861111560c0428080a10a5603f20a9c17f06ba15a43258bd90c2e236202cc01301422f1c0bf817d00b22efc0ab80370072054c59e8b611642078c0338069005a07441c8809b0e1a28445dc4157877e0eea0a9c03700722cf404b8b6080b305ec0098bc702fe01640eb81e3167a056c02d405980262efc0bd817f06ba0d9c02c836b03d901660bd80130142055c59e815300b220fc0e989450e2600fc8584163802e294a0a9c157167a05ec4a3803f02c6054c0e88713109642c20b1c17b128e00fc4258b6100ce461a0abc17f02f6055a02cc0a10a560c8c0098bc700b22d840b086e90ee2058c3408153807205fc0bc815282c713fc30b84de80b3004c0508bc700ce0744385879b00b2165a0aec6e5028505560aa86e882b700dc5df40a18c6e02820abc03700b50286317801317b22f1c050863517a102860bc8013178e2f642b4835d0c96055c0508b1113c627042808619060227bc0ad82dd02f205fc461822b104e05bc1a68305028a) (ReplayFast.packedGroup 6 0x415c2fa48fb8f0e40cc47d51c3818e3c728d2c0c51cd546863cd8592a33f03140638e90a33b031c7bd5193818a3a828c6c0c71dcd45fe36080fa80b31e2c3e0805898c7031c6315175818e3afa8b7c0c71e61169e1ec85a6a2d30b8c76f5161866a19aa8afc3bf236140e61708275207142ce859902ea2b703140648e94a217126c2074c35835a442a570c0c715c12f4661a80cb17a1450e74580cf1d39450624d85f8a27f03146f5512f81923f925c4d08503fa2e2438051279bf2033c6f9512383ea1ce2890c15105c207ec5db511f94ee28642a184a09f8b031c7e2511da192165288cc1df03a1445657290f092571bec393892aa2272f0c878510b8d1e4772200c40107e20db2883c49508020e3a60cc38f17ae0fd460c4e4fa1d6393a87fc545011931d628984ee849331d412450fb8dfe413a87cc49521df0ffc1c750dd9e4a42140fe90dc972f06f45cb4b7f82fa0d740bd836316fd31868588c60a1d7001434047a983fa1ea2870c0c71e5d43460638ee0a17705444dbc1fb0f51269e4d384eb09ca26da85cc1fb230d1ea63d491168e331c6437050a985c60922616c40f0806082c5168aeb215230b442e50a9881e100c1058a2d15d62174013838aa14b1b5409e50a183e60f6403a509785c240ba4d3c3bd134e0eea1d2c483074a0e32849c3370419424630084750fa1423e63c80748d0317bc340508d88ea1932845d0ef028d421613a908aa0ff3c9c1708c6ea0df07d43424977a07e0b845df897703a9411e82383e0a0d707dc342506783be2efa816c0052059415e2fc833b14294146241838ca05b22cc60b468195e20fe41c58681071d30160638c049f87265c0b4471b818e1c6a602c0c91f85003e063800e816b171c4bc823f047a00ba007c0b5180a003c7984c379d1603347db4c05818e301405a800f18c530160638c0498530b0c3074c05980a40b461b800f016a319c006800b1b4a342c6138c2908e60dbc00285770c9a42fc36190a308aa114c50889ed08860f6429384150e7a17ec07b814f02a242ec7124c37801e30dc82b502d816a003c6114e63835a456a64ac0c91929318e0628e8a868b16f41a24c23818e3b8a0dac1b51df1301600780b50e3703247db41b5819e3b8a007c00f036a304c00781b506de1c6c06483c7216a0b845df81d520e625dc828471b8192003c0da8ec4801f02d40da8f4f036a02d40078e8c8abf277450c85c30b95003e0da80b5001d056e0ad8a18801f11cc1b78bed17e23d4c2bb83c70c9a42fc85190b508aa114c50889ed08860e4c1cb85270e7a3b0c0018bbf03c6003a0dac1b50abe2c546118ade8abf1c6c611855e8e37157c12f81b506de0f1c11286fb04d61adc0d381ad0346031472d455f836a02d481e427381923e52136c0c9203506d60da80b5205a02d40da8c6304be09b438d8f8a84db02d40da8efb18c60b84136855f20f21c7483e81a1034e2884549836f12ed09b6135827304da068c0d3825f08e60b8483c871f0e4a1c7482686bf214641f43bd8c051546110c510845508a6135c0ed81d914220e0c20a90670e7d318e05a8c6320ad24ce0ef87228e370dbc38d41b59cc6097c05a836f03be24cc83d83c70f1641143c382250c7a0b5c16986c50df6427c3c1904d04da11cc3268c050d6e110c86889ed1422115422981b50a4e0e4c39f50678ce219cc2ea472385c22efc39190789cc702d463190571cc54176838844301f604d4124505788e60dbc1e3878b0f0e1934362909f209a301422189ed1422149c27d83950726441a756c0c501923ab282ac2e303a9414613a8f22a07b03147514c138192304a81dc0c9018a3aa2816c0c91ff53ace0648f589d1f03247824e8d818a39c2731c0c91ffd343609f813899ef03247a64c87818a397a31ec0c91df1056e21889dc816b032431e815b22d202d40ad863d1b0a0dbc7ac8c871d89325e0f181d298d705446354c13818a39ca31ec15b016a0dbc64b8c13001a42c437c863d034e06b4064836f21621c4c8d281a103e619e40638fc2992f0dbc64b825f1932032467b4c99801a326267bc15b016a0dbc4998d709933077482d4c978192056c05a836f1ba200345004c95818a3a32609c0c91825324e2a4816899130f648b74c13818e369a0adc0c71912304c0ad8bd09913031c609815b016a3224648c00d18cd323632d8630991303146ab4c85835a18f2556c1ad155a47f23d7c1a103e619e20adc15b06de1ebc0628c131cb20b846428e74990f0b84642c1e320d51ebe0ad80b506de15dc3d780c51aa5136611d84d898fb00ac3718030847308e488d4ad98cb623a20adc0b502b600340628ad918fa1c943d78d5e98fb35cc35d8dd895b302d41b78c550aee1ebc6a8415b818a31ec3d780b506de056c7598e631abe097c17081dd15b1056e0ef8c5502b6399a63dc36f0aed31e686d904486bf0d7c8428b9880e31abc0384c75827a1b5c3924c7386de0f1a637c1f5226931ae23b80fa98cf0dbc5004c65a172063253ac00b14e931863898c088b470f642d14c5d86de42c262ac1df189f0b848354c4b83e6429261fc3df06de07ec5c647738a120f3c3b94c35818e39b2349c69306992e660d68b989863069415f81a08f5f11cc00290bf21461ebc50840b5879e02d2616c23b115d169e32885a698470dbc49947b388e61eca609c473000a)) (q (ReplayFast.packedGroup 6 0x22c2b7856106c605fc1ae836706aa05f45a080091646233c04d8bf5093e1a3c239803f06c60d9c4c08931038200045d58b63018e25dc5f14b63a21e2fba498c8c716c605445d5403f82fe05e40bd88bf007e24c25b2c3af000d242e0fa906d18111b564cc80ed12151a2e1b88a008d0f231c34586d50d0d2d3e83482568d0f054409b92850d0d2d1630785f4966f11cc3af492585ea2492562c03915892c7e01c8b7a94530a540d246d383f623aa343c1510da61a1a4e2c3d912cd253e0fb8bcc924b004c2b0856909e1243e0459289166923760ee8722918f022c5d0808b118e2cdc5f580371721233e0648b68918f022c5c3800d118e237412c88cf031e1be4045846524aa2e5246ec8c706c60d744c28268919f022c0ee8b86918f022c49d80c7171605f40bd80e908ca2e545c1800508a22e1c12f88c7119e06240c681d7001a25cc59b48cf82f205ec37c86f7214641c42208bb1048e04d449248c781162e1c0bf817d034e00ac0db8b1e9163243c0778ab89033123c1b1817906ce0dc45968bc502a207245fa81b7103122a62328a508f1f022c5c1847717a91a560d681888d1f2d240068be68bd71a3c0cb422982fe2f8c5938c0b03ea17aa045c8cf0196022c009817902fa04340f3c24b1275022e0bf817906ce0d544678229181a022c46781e701962da20f3c8cf019605e40be8b8103cd17ae04b81dd118d079e46780cb02f205f446e88cf019622c44678c0d019644a41b3835d03ce233c065836706aa08a41068c0d0bd62d945a29207019642543c745eb9842233c065836706aa08a41068c0d09a6001c1d883b30d2a2dc4221875b20661eec2f58651033607dc2dc8b768d2b1e3c34a8b4e8f1f05fc0bc817b11521e3c4e28a290086253a4e2c06700d62712610c8cf045231dc6108b7d235a413a606c5610ad24a4427746958d2a413a490c921070525464a890bc91bb09ac08647a786ba0d542769282842b2db4606856102fe05e42b9836706aa313410a840d03fa2372046c36f0f4d022e01c808d250e022a948c0cd02f205ec0be929096d305ec0be846501c52a5654a8966925f0b845e24921872e2c72467c36306ba0314134893a8d33158434c48b182f205f45b448ad83ea4312454c17f02f222c446788a9009222e403688c6915305fc0bc817b115a01b445448cf82f205ec0238069008a2482458c8b1008a24ba458c17f02f6233c02488b098bf07ec2044c3d88e611dc63b4b69852e043254acc3d07be317a4a8d035209d23d607880f311e924be0bc817b12a2019c49748dd952a2374034899496bb2d945b48b6120722d72949c1f515594a46087844501c54a3e1b88c58a51b0dbc61e4a7186ba0d9c538528b87be0e125efc1b703662f7a944cb47166e2cf417090a4a50f0ff410750b3982a42cc638528589a60b44009528385de004a940c46708d20db293fc33505e949f62b283aaa4f715042504797872e161c3cb8382992749c40d2833d05f10cce0678333192549e629e86dca4ef1b7492684bf0a82129293ac29524e149ce324864f09c6146492647958f1a1e52938c1a3045e0692937c1bb04020682936c66b0e5e150c36e526b898a132c225526989860b22933c23b01854996173926385c63afa930c4bf0a320db292fc3390222059a325c3170c9546a612591a8a40b3bac9028fd489fb13f43b8c73b0ee2137a92ec00f000d496e1188212a4b305ac2ac814c94bf0cdc52f52578a42193a11fc439047d2bce1608af28d6b0af435a514b85c2452c5df525586e242c261dc7bb206641342388277187645e2142c28504ca094a88ed11d03a1146e07080e50a360532579c4c515e52ec65d88440a4a73b0c7ab84db1e99494658584731e91305e60b840ca49f3e247c984db1da54936067844ca46722cc919524b8a220eb42795249852e17f2089c8df09260a5c19680dd0225491e7058e7902a23b2a922c4a3094213041c54c938672095a047c08b1926023a921c4751eb54906290814ca47f031c127523d8a9201fc0b3523b824a043a11fc23f017d48e619b823305f148de266860696730ffc59c5235922a30a486c5233897e2472918c50f097e14e41b64bc9979244c41de522f83ea07ec7cb522d83be2ab2915c4db214948a6228864c983330645014051897e01423afc3710ebd1e8606487a08cf7133c33d4c7598ea18aa913c1f311d5489611a831b03d9488e1fb838a9f8700e410583fd1f86024a832c72720c9488609f921f84b2039a90ec3f9071d1a0601c8680a437445c5028380a43303140638d56a42f031c0628e889567031473745e9956617a290ac0c71f5d484e14d8207034903d60b8817501e9484623a8fdc8ce319bc338861c9273150c49c520f847a172272ec0c51cb94836238843ea41711c43c047198e320262904c55d09e1481626d8fdea40705445e75201847603028ffc5430cc547ce3298714a3e303146f151ef88ea09e4345875f0d8241c407d8135231d47b60fd8368a3d70b8413b906e8f3b05443ce51e582a204f28f0c1fb03a941ae13a82e320d51a661aa856906ba0bcc34c4a0f83be283a4b0c66b0c51062e4b0818aa3bf0b0c82151d783ee44628eac2e72179474e2a18668a39300546554927924e0f1a8e3c0c71be546b638284d3235945fe0a8917f0d1527960ef89e4a14b0544852868aa0af) (ReplayFast.packedGroup 6 0x4a021b2c00324c10d8e001923886bb000c919435580062f2217cc00312390bce0019230855f000c35a42a78006305a138c0031925093600184008453000c81642238006269a10ac003183107b6001876c83cf000c1e541d780061f3a0dfc00314d906e600184a68327000c4fe417f800612ea02bc00300ad05f6001876082f7000c3a5417980061d120a9c0030e0d046600186bc81e7000c89840ed80061b2206fc00306d9023600182f88117000c1c7853b17ae22aa01fc29704ad004e01c815280070abc001801316c2037c0768bb90f1e0dbc0bd817f01e60dac59e856f01161584252803f02f242c44b38713141619e45e3401381be000c0768bb90f1e0dbc079856f01161584252803f007202345958bc4800703cc06f856f0116158407684a5007e231c001808d002631dc6298473042a1c4c4e2817b02fe0dac5ac8179012207cc33c8c828027037c2b7808b0ac203b425280f30006023401c88c702fe00fc0bc8013187a2dac4b3401381be15bc045856101da1294079808d118e310c23a8c4302f605fc1b58b49007e08543af871309a6004c1688c971891023650180cf0f4d000e07980df0ade022c2b080ed094a064c0dc808d00060dc44678c428007037c2b7808b0ac203b425280f3032606e404688c7007e000c3b188cf188611d408c843f184a11444c2408d918e05440bd817f06d600fc1b784770d0e02348bf827102f205fc45f817d11f20d741b3822303da26220dcc8c7032605440bd817f01e60dac06f856f0116158407684a5007e05e46298b5906de1a1c4678c3d117e011402189c914e226220c9c8c701be03b401f8b6d16fa0dbc23b8683011a41341c888c708ee05fc0be802d124103ce076803f251a2802076c0ed06ba0d54079928282330dc48f740f38ac215a40dc80f30ac2022c2b780df09da1284076838d06ee2dfa079c11901db1584045856f01be233c250817d02fe026c01f88c706c615cc1b3835503ae0a9c0df8229081e083488d85b507b20fdc94780ed01e62f7c5908b1d22462c92079c8c702f205f41b240ed86ce0d8c0df88c703ce064c07680f301e223ca0c9c19317be2c92076c8c702f205f448280ed12f908a61b1835501160a9c2b083670cd6083c2f782290d1e0bcc126859d03cd1a3e2b783630c161a3c55c857b13fd1a3e2b783630c160d542b0866b02f21a3c4ca89b5136216742ee8c8e8d1f15bc1b1860b118e05f407788b10af6240a114c8c702f205f4114890d122d17be2b983670b91079e463817902fa079c36a424d918e093460d42f3918e05e40be891901e603c4480424d84fa323a114c8c702f205f448b80f301e223f20f3c8c702f205f447a41d78ac2022c2b780df119e12840be817f013615a41b38355115e075c00984ef0bde204410941d782fa05fc04d836706c607240f381a281bf233c157803f02fe05ec0be8229178a0dc406f836b167a075c1268bb901362c848588bab178e1be40f28afa849b00fc463847312ce2f341ec83df163e2d8206fc22901be0abc2b0856909de1a3c00982d1178a0dc401f88eb03e6253c5148bae84530abc06f803f0ac215a41268229251e13bc009868f05a20bcc8594229849a231c1b1817f02f20d9c0be82290d32026c2f78b2d16e2054404b8bf5039206dc45b4699849a037c1578c4306de022c1b3836306aa0d744e081d718e200fc2b7860f17ea31b45298a0f1829075e045856f0ac215cc32d81d714ed09361b8803f1401079e12681e68d1f0d742b4864f128d0bce14a922703490abe1ae8355119e2492114c36302fe05ec1ae836706aa31641b58b50842b00fc858925506de310a06fc8cf01bd046e32d8929033a16ca06fc11b01be0d9c2b9911b011615bc2b085690d3213bc4ee81d7a46a0fdc24f411b81be0d742b4864f06aa004c4a382f281bf08542ed80df0c220466467869881bf0d8c1ae826912760d9c2b9911b06ba15a4327856f06c6183c134817f02fa001411481a3005609ac06f81d7164e2f8c6178c33036e16f44fd8a1d0b9e286a06fc3670ae6446c1ae85690c9e15bc1b1860f118e05ec0be8bff18fe322c59885bd036e241c4a08a1d1436046408d80de83af00fc0eb88cf0d162fd20ebc03f04be2b740fc81d712e606dc58c81e5165d08a6007803f06c605fc1b3817d034e072404d802d189a31445f38c2518920e44878892b0f3108561b3835506ba0bbc0098743041e134c0f4856f06c6183c045829f0bf211ac01f88c70ac205fc0bd856902fa085427789c106d6026c2f7868f055e2064114875f125e42ca10ac36706aa0d7417780130e86083c2b0856f06c6183c045829f0bee19a42fc846b007e05fc0bc8573091e1e9c8d38091055e2a5410a47438ade0d8c307808b06aa0a7c2b085691252233c278421581160d8c1aa829f118e30945ba8214855f022c157468f86ba0d54177801309a600fc1b18367121e0dc45a842af96ba2dda0dcc8cf09dd00fe01f817b22762fac0be800506f2038a01fc8c7011615bc2b0836302fe05e41ae836706aa05f401f800d00162c64467809b13b22d4424f868f072211cc4f687430e921de43608931117e03ec47c82af140e16142c38425045612f40dc4931807e00340058b1906c60d9c0008981038224c459e8b23018e25dc5a34b23a21e2d2a498c8c7166a054459e403f918e))) (q (q (ReplayFast.packedGroup 6 0x184464831d12860c4451c82fb06b60d3c2ad84a9099a13042678a491486242415d808900ca01f409186cb0d3a029c04cd11b148d022646381430dbe17ec08f86a301d605b44c1407d862e0c6c2678909099a292415d86730982290c18e89430952156c0b9831114720d6417d835b069e019403e8045013a027c51e808902861ae40978a45130605a407586410a5a14bc51f8a4d0c46492a044c6df060a434c2fd834d0e761a8c190852d130628940448a3e80fb133c484801513e200442668a490576130452184a901321b6c36f86e10e2e17ec34e811f08b203c45238a371666071c5198a2503221664190821d03fd018618e831b062e250c0b9831114720bec1ad834f03022424030855b095213342608a49148619cc15d80ff0022030c060803d01321b7c18286e50bf61a8c4c1807d00fe289451f81750a5a291c2ab84130cb103fe15d867301fe1cb4097803d118e260c061807d02d2009c51280eb13e20c8410d82fe80c30c5c18d81811212020418e831105f60d6c06f80610dc6030c0328011004e27c415b8a391286048407f814309621b6c52186e705b504860978133130614fc52240618102037c18b831b0302242401e80610022009c05589f1056e0c6c18b82fb063a250c25b8a41062228e41a788c7028a1b6c36f86e70ede17ec1b289830a8a059452180eb096204821b2c52306360c4418b8a390646057c0778365148501860c0835b00c2030216dc5231472151429c898305b60586191816080c300d418d8317063a03a41b9806083030d641ad8025025a030c87980c081030c7418d831712860c4451c835905f6147428c8513148a04cc0a186e10d3a02040748025030102064a18a3d1192011420f80e90102060609680c501cd020600880290152089c4f8402386360c5c0a08023147e0c4451c8323063a250c097867302e60bec1ad84f90aa6141c2858501148228f4522853b05e6037c52184cb098e242451d80ef0576057c37586e70bf61cd431f8011002e23240608081144a087c0aad181148d050618d8317063a250c2ae856b0282142c2808a3d148a054c2188a3b0af2291a0a0c31b06220c5c51c831d128604bc17d81550822159451c8323025e19cc0b981610282434c39d84b9095e28ec5218119086e28fc03488c88283105c51c402386360c4418b8a3906460c744a1812f0ce605cc17d835b0046290c0a0847b0db6434c373876f02c2019403488c9018200441b28a41096a060439d8909082a009451d436586360c4418b8a39063a250c09782f306ca29142a184df949a186426f4141862e0c6c0118a43063a250c2838141097e290223dc31706360c4451c831d1286105e09782fb0285008e18d8311062e28e4191831d128604bc339817306b612bc01186e708f61a7c20b8413148e19668c08a3c88f70d6c18b831b063a250c1888a39025e0c8c01186eb0ed612bc1a785070a02290452281410ab6132c2638909147603bc1bf847b0bb6177452686230ccd050618d8317063a250c2808a4509f2050406f402382c2057c032806901de232448480c1004600944f8857f1475050618d8311062e28e4191831d128604bc17d835b0a7214f45218a4d0bba232c32c87ed0fde434c376816100ca01a446480bf007a0502465c31b062e0d6c2cc859b0b92291a463c12f0266260c522853f02d522fe20d873b21a6051401e8045017e23221a4c3491ace078c76348b78a9605a2167c4d1059e182a458c50f088a13c2455c5ed2085029e21280a6903320647a181e31b0120660ef81dd1b6d18fe077812081b3036431f47cfa45e385a3d3c30b06620232220d071213e1f5c12384410ba6187a3ccc40310ba103a3c7cb55018a0a4c133827102191db624490ee8ec7117406f4761836e444c587474b88520eaa3a4c36f12da45e23a2cab5231d1d0e266842901bd1c562a2849c8e0f151408684a28dab0fbc06f46cf83ba00348c346c9a4be05aa35ec4e507751ad60ee8d988d431a847e582e71dc91a8617182e11e25195e32b8db105c235ea32bc2e705c635aa2c8c5990cad13f60ef8f0e869307740ef8d728567149c20984fc82eb087c5b74163895215ac35a82b30022058c54286c90cea0304061803d0eea14c4296898b00fe29ca0b1c011095215ac0ba852506921a842ab803d0dca030c35c816311950d2608b86751516132407442b3895205d42c885250566155c33a834914b604cc07f42b38dca1b3c35c8123056628e22c8c4a90ab605d452c8a4514ca2a14159867501fe048c09786cb0d9e164434e864302d629cc032807f11a6029e11580a68d6b12a40ba867305761ad409185fb0e7a1494532857915091ad633985ff08d612a42ad856b00221ad401e87750d4214c4296898b0d9229cc03f80c08d6b05d400880c30d6a1af436485010a4a1b54339873b21a6190407580ef028605a42c846d594d2005c46b46c994ca005c46946bd8d7a299c21288cc8d7b005c21088d48d6b298c00b88d08d3314fc2a286dc8d1f09d40cdc19b218603ea344c0c524751a1e17387148bdf06ec0de808c8ae7337c68e8cef1a4224cc685456f889626f422745698d12074a2b0c359058a146a25dc4bf0939129e0fa8bb6887f0384071825908a22ac2200c429086a27721e5c7c909ca037a1b6c25704a643f4185808c8007000c52f43678006) (ReplayFast.packedGroup 6 0x39a07fc65b0b6503c626083870e95030e17686310676095a060c03502d502a62b584c3071a1032053c34f06b6084a04fc3a10715027611880be813314ec2054089867e199a040c3530ccd01fe1fb90df08c2117406f8489102101f69318ece80c308f4519402386360c5c0118061119201fc52084330872291c33a842d069e0bec1ac831114720c744a180810a0e1574208856502e601f42ab873d0dca1d9c0a186b908ae04bc4638a450876260c03b83b909dd01f618d831700460184464842d147e10dc51d84390132291a030c07f00460c5c18d831d12860c4451c835905f60d3c030855100fa28ec2178429086a28f451f8a47008a051c299852d0a4e08ac3708a4d1486291434e86231156116442a8a4900ca28dc15888c7063e1d0203ec34f05f60d6418e831706360c4451c802300fe01844a18a410a0e104404488c702861b843a9807d148e027451f8427147a01141e2409d862e0c6c04cc3590a6614b45268a431156029a03ec2fb063a0c6c18b807f0622008c1a78a3906b201842158a3f0a66149c03e8a4c81130d3c17d8359063a0c5c18d83111472008c03f80610aba15944a18065011228fc299852d0a4e29345218a450c4622ac3348a490af2291c2188ac509e50226213842b147a291c0228567028d01864a180811482141c2ae841102e603a40448a470cea1dd434f8557008a1d543728a3d028610bc09788c71476260c0328169020a290c030837f07c5022621a843106f50206520856b0a9e12cc25a84ab14762924521842f085210dc21a88ab147a28fc4648a47149a0c942cd81470db61fa42f890d480ff008c18e831b062e250c0b9831114720bec03f8a47086a10e42188a3b119228f40408555097212b45248a430b56071451b89f1063e089c156908a81030c7418d83171286008c03f8a47086228f4285842b147e10e4464843514761574208817305f6051c37086e50d3a02042ab86430a66149c5218a4d148a188c4584081863a0c6c18b8943004601fc5238431147a10e44648045086a28ec20886730696292405481c5003227c203fc023063a0c6c18b894302e60c4451c867500fe29142808081085e109c51d8a3f0112290c04c864281130c6c18b807f148a0c4451c831d12861ae418d831700fe29140118081084e28fc293842f14760c744a185010cea15ac2088173062228e41ac86db21a61fa439d84b91492182c45585db05ba2932040c31b06220c5c51c831d128601fc52281330a02008c20882fb069e28f404085250a4e14ac5218a3f130610b421488c91476011411581450ada1b84032869d0dde02a400b890881030c6c18b831114720c744a1807f148a19d4011855d08220d3c0408a490282260c28081730d72434c39d84af097a290c484810502d101fe33a8023063a0c6c18b89430102292404486110c46293404f8a3d0a16027452180c10a6628fc214807e81830c6c188831714720c94011831d12860bec0a08983018219542ed85df0c2a042c51b40c18a1610440b987ed0fde434c3bf81470972232421b8a3a813f10bc03f409d895e19d401184110aca0c7418d8317128605cc1888a39064a0272044c0230aca191a040c0230ad60d643074061884e28fa011c31706360c744a1835900c2141c5208023064e2922011c31b062e0c744a180610a0229142838a410a1628f42a684f906b6008c4c1853f01be131c0aa807f8af228ea03eca450c4624da030c31b062e0d640308a3b0112291c03e860f014d01f618d831700fa29340308a3b0112291c210831d12860c4417d835b069e158c03f84c309a2290c48481630c46191a03fc31b062e018451d8089014e291a03ec07d00fe037c18d831700c228ec0448a470842020418e8943062228e417d835b069e027c053c5791491027e25481730986134452189090a5e1cf42ab87750bf61b9401e8143025e260c0b480eb023a004400b80c3119101fe040831b062e018451d831d12860c4451c82fb06b6147428c8513147a290452284b300fd027629785dd0efe1fbc32a86110c8d026637286b880ff106c0b981330c320acc29488bf147e155c03286e504c205840a28983008a01fc464408986b6446a040c31706360d6c33a809880fb0c5c18d831114720c744a181210ab6148c2ac8061147605cc17d835b00fa23240408983064602243f8809d013e155c20a8421147e291c079853b149a29142e486190b21027e18b831b062228e418e89430242156c2ac8a3b0cde29340798543147e290c1bf8389177502762ad852306360c4418b8a3906b212e42568a491486182c29c85430bb6291452686190ca9022617d835b0dca09840a28161007a019405f4081824205cc2a585490a8a293451f8a430cde0574321407d862e0c6c1888a39063a250c090806114760bec0a184231472250c090855b0a4615640b986db0dca02243b7809d130601a451f80f30a822934521866f095a155a030c31d06360c5c4a1831114720bec0408061119201f406f8121028628e44a180df0242148c36d87e90dce1dbc044809d13060c8c034815f147e0464079853b1486293452286190caa11d426e409d8a4614fc2a584df1489022636d876f0dce1fa43728a3912860484291817305b6290c0b089830a7e152c2a48a45149a28fc33783250c32195420c84dd08da155a03ec3170636)) (q (ReplayFast.packedGroup 6 0x75c87588d1159244fc1ec854c84db003c49d826d04e63e7c7f68f0f0d7634c48a4846b15be2e6413a87050e061b0c851905c8d77401c005800f1fda00140eb90eb204e30d472a4273927609cc76b86bb127609b41398ae71dae003c7c1825f000a1c7c392871d0d7e428c83e88bf1a060e848a4838b08d6110c2698f8b21d60eec70c84d102a224147d0427386be41ec1708b1484db09cc498826c92770dc4139826d06e224c61af903a925f00140eb863d190e22dc78047218e4200140eb82411256097c77d83c51e051c8600281d704be24cc1708247173e1c7439081a720fa41240c681d5001607cc0d288e90be6452468e492ba2ba43e41b3800503ae03244698a19129a0c2c187831101d2251c2e08505122a0e1c1bd4925898a026a490c31d24ad24764bc891994ba0e2a119c2330b8d245e1a88a1692231e14112907d04d62d7c35b490f801e393c7f2490983be2422166c929059a285a486c371078d0f160ef83c49213453c4b7490786222532482c47504f203ea481c38b071e130448192450802447a481c55d223d24061b889768b4b0f644688f4e815302a4303411f8f461692049c00507fa024c08f85b891ff1bfc5cc48fd84f247e247cc1f3171923d60ef864a8a570dc43c2864d0ef211ac1c6838f07220f6429590f091e70b443dd879091af420c64048d5834e1ada469d0f90cb631d464648d1871600141c783bd03260ee2467c1b323b91aae35580e6919b138406f41c788ca071a465c25f117d14a624d87df0d1204942a486c889eb14a412b4339872e06cc3be84f482230014088410986720422042c0852329232628886c709e5231e6a281dd1c0922fe0db800b0319042e289810a916f0dc484841bb8ad606ea25bc36f096d02a626680a880e3002403848b181d64942455c37124550f2e27583ca80a3001402846e7858a1b9a3f8c0c705f90cbe19791a8850b031c14247ef88060e2a285c0c70a1518962898624807f032c01f431983d608d418c4437886e009c90047ed878e42d486647e9908a206c034806d0ff2027441e47c595c606823d5c0cb05260442353c6a7032d1e9e06189608f33155c1794795886e02f23c7c3710aed1dfe0f983688edf07240e182bf03491a9635281dd03be351a3b5c5410a8616e23b3c2e111d506e60dc802c8eab15042a185b0885710ac2dc4753898210dc06f474b84ee09e47424145897e05123a0c1f71c251cd624180de8373037c26280bf017a08ec0dc47319aca09d46d7472d9a2e36e404b8e388e2f06b40ee8658863f077c6c242ab863e0aaa377c7790b051bb60bc844e85ff0cc417f82ee8dd7150c8b046e7846a0722372c5110a72037a13fc37104fd1416288853b2201036628280d88dc314ec27283e901bd1b7e1b783df18bd1b6e87b8c7a8607033c14b803f09260c0c2fe4537923e0a5429b46d58cb649fa365c539094a158c27946b985360a2404646ab937e112a352cd3b03c6381a351cd6d1b76368c6db89331b011a7e01c81d68d3b16f41c88979106a19da341c7850b7a431a30ac55d0c2919a601a80ab011d0b7e117833705bd19668ed8655a06a42721b2c365122106ee1d487ad025602fc0dd80308c9707ec86687ab222d04161bd851d22aa04145604643834a070231fc4f10769186610485b88c2b0fec53b460b847a07022f8ca2b068d177e33791028b93097c35245919b86077c6c14163836e058c587415382a613ac363456d819a0a4c2b3c53704a5155e2ae856b093d15561f8839d0711154e1e480de8aa31324302915304a5153e1b887848a9b07f45c6454b876a0bcc1c7415d819a057229fc8ef0a6f14a4831453387d2437a295c94917190cd62fc85f7066a474a294c30b21fa49c4265450b84ce2d4a0f6c03903d91406227844d09bf122426ec46101bd13461e683c907ea05fc82880de89972d5404644bd800a112c244844d08be0c9c27084b9873a037a25bc57707be44321f6c3ed077112be1c6927b071512b6092810c88f70ffc36a446d85ea093a22cc9dd0b7208cc849443984ea45aa219c49b1021108e0a88421929603ec36287c4882f0b840008954881b0824474833b03490f16171914c86ff0f7c90d40ad806a02b21b2ca0507090d362b59104869714fc8d94071812e01c43414341829e0cf62358114864f0dec1d7838a85fb0a14491829524ea095c3d381a485d3123c04542ab85fa090c155873105d1088e01b8222855f0c2c1574323806e07b2190c49707ea0e22182c47301f10bfe1a7835b04190bee226844b09c211fc06f42dd82a211cc5e742db84be00340ee8ada8577100c3cc85370b690a8615e82a1069e09a215bc24b22b102ee11d80ba856714744a342b18c02460c3ca8586855b1aac00f426181ca0af40c0422b8a3e038a113c29d068646cc08a421d9dd600dc6b6421b954a0a6419e810c838f112c0bac12701ca038c5aa8174838b0494226844b01ca038c24683150a2a09a416281b8830326840724175862a09a20b1cbc30b0d05861ad836104d1057e7a0825f1fc90576248808a82ab055475284911fb9055624784931d25051e8e080e2828b1314071408b8116113a0a1c1250f1e23fa0a0c4ed089904ce22584e1023104be36e835d2499048e1ec8508824316e41c7865122d9047e1a088b6823b08f415f808c82172a0c3258105863a) (ReplayFast.packedGroup 6 0x8a41368f6b04f203247ad816f04e711d4211426d81a6090403784d11ea108a60378ec881a701bc0698ec9012a08a487588d104da0f645c4806f1d7909b60378dee845301bc76140d381a605440b780d302a201bc11440d380de034c0b78229845243ac81c8dfc845301bc81c8f2082df01bc70490eb1ea1034e037907f019201bc0698705210a1e3c79140d380de1b0c06983d9071e23442358f2104ea03ea069c6b303f601d204ac06f001e3d0c56780c71e6a3b1c04a8e0702a2034c7b185a521ba01bc7598ec7018e240479a40d380de003c7a1800503ae3d3a04ac06f001e3d0c8758f4e80df031c03740938c6a2642037c09301a609b40078fad03be01bc7ba81ad121501be069826d001e024c0648fab06e23eb40ef8fb10fda3ebc90b8a751a1243440a880eb02de3ecc114870d0d5e09cc47481f3128201bc1ec809514ee1eb45cb8557168909ce328865b1f6a18d413942299f5a077c88c80a303e62b647da416f81260194069826d001e485c07590d101923eac1b88fad03be3ec43f68faf081a05940a885db0c0211d4251878713b605bc91b822884e70b9c05191e30c39024e069826d001e024c0638fad1f62388c7ba81df242e03ac0648fab06e229d43c283c71a1241f43bc879b216a09cc0e88faf03e616f40d08593034e06242e785828c870f3c5624093835a034c136800f242e03ac06380c91f5a388c7d581df06e243148e581f3242a024c7d442af87f6037a151c1fb128108a61b8864d078e1e1422886fb0f360dec06bc3bf0b2a165c2be85d30311034e063826d01a63b9406b81df01a609b40028cdd07420e2c1ec8c2303ae43ac8c6864b238d035e069826d03be2c3c83e80d714ea0dc40da40d7800a075c87588d107b2035c3258ee681af153c893408f8476023a069c2a304da1c6c13680c90546034c06b90eb11fa29d42b940d79c4e32f41b88a7481a70a8c1368005074245241c5854101921c6c0ef80d31c4e0dc471281d70a6608a4715915f06f5034e13682a307421c6c0ef838b2292150487587ef07e23eec1b3837b1212093428f851d07aa07ac06b85c101a63ef4157864314f6174c54846438ba2173c53e42af949629242e68a4081af03241bd8505077e077c062803101d200b40d3823b04b20b14540923d0312190c37a82af15f241243c180d703a216742ca49098ac613142b886968e3738a48758fb8854709b4498800505461c6c0eb88d107b223d448442a384da24c40ef83710fda24ec4a482a32232479c38983d9215a23441c583a10ae50a8e136893b01d60dc4497800503e607d44aa81d71eee29d420681a5186223a42b982a30be645224aac93b06e23eec8ce84d1034a3f3c135894d88ea1f4a4a4c37118f1250688c90ed23cd24ee002919f03ae318a498c005180a2b847dc837102a2075c4688fc707b207ec847492f84da00147e48fbd03ae23440ef8fcd07b2192a493c00b001a3292487c39f20a1059e4b581670a920e3a484c0c91f8923f61b88fb68d6f0b2c54d46779f6e169e26d8fc089fb2e34572867684db09b42d386b712760dc40078ef31e1e13f447e8f150a560f1c8d884510df60efc5878aff06f523f62d386b7001e3bcc2cc89408d6f169c13686b7120224c235bc5a704da0324062894911fa242446883d91202169c064902111ea243a268c8d107ea14cc1b390eb0d6e13440b08b5506f609a41d08911814e22ba484c9011ffd23f62d3800503ae03247ff83710b4e00140eb826d185a0314064894904823a8c7228a7502a22794833857304d61c341d081a50d5e42841c547338b7a054441147218f0a08943bc826b034a068c0f981a7222a2e3235bc0050a6623441fa84d104520eec1bd839f070e1b8439990570b8203a22f4c60108ea09e42f490e68b4f244412f826d0192031400286b70b4e075c390892f05c2091c38f87bb1ff63a7c47e90088b4f09b406280c912221adc484825f129a2c547478f0d124e089482288b7001609ac3ea8f1119c606944a283a103e62c1c2d3838a929b09b406280c912221adc4a4c977121300141b88e8f1d523fec0eb90eb11a2406472583d922411ade13686b700022422497c26d0e4224ba488c26d0192003c4888eef12023f82488c0c9001e24cc77683710d6f097c488826c84e7082c2068aeb0cd2069c3f086a284db003c136827312920d7c35b89331cb91ade4a4827304da001435b81d711a20f641af88d712662c4246bc1f706891ade4a4827306be235c35b86f3206623c48c946b7929206b413986b704d9235e8ae894904e606b446b827706be09b40628ea521f2253446587e1199e356c1d083a512852536139894906be097c0d688d704ee0314752915d04da1bcc37b903320e247f483c82e103ea0f146f38f03080628624a4c9491299253e31a82e50fb12536007827304da24cc768494984da00144a48ed303ae43ac4688ed91be20f6447a494984e624cc136469d836e1a724a1c36701be24161ea837a91ff4524140846b168509ce1398f8f04e603247cc8371018a3a1c76d800f1f0e43ac29988d107ea08a470e857702a21b0c85689051a0e3e941d084d106f509ce139893b06e223fc59f4941800a3c540eb8efe92770324784427384e63ab435d826c9263003c897427384da09cc35dc27513c909ce1b8826d001e00140628e9b207a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x234c3e187b9217e1de41a385810b7a36e247cc06f04ae094c313822091a715446c34815a28a037a3e8c4d917591c76262814689b30e2c037800722f601ec26c46ef80de022a2a8c8f90e3a01bc6ec8da91ae61bbc1b888d31b9a370c29986811a8e272c0a887d11bb6180441286070aa220523e8c157091e1d8e27384e10ec61432377c7d11a8e1c746d48dd9115a36643f88593053e1bbc6ed8d5f04d625346e647d191f21a046e146ef9bb223e41be806f0dde022c174846b1bb6207c3e88d98915b06b445641219896048247cc6d511f223cc48082951bb5240614f88f291ff22fc5358b8e91f336dc36186d506de37646e688f308e223fa392c26b053d1b0e47c86d51bb223cc2c98d5f1b6e376c23b86010f2e32b414f826b12961f0c361829f051a09ac037800701f21c9408b85ef08ca099c07248ff853e23f613587d28f2f06dc3cb48f98daa14dc479c71d1b511b566cc86d51b6d1e963c282b30ef219443d291ae817300b401880b903811b5636a9089215e31ca470c6af0c511b566cc826b11c209f46db8ddb00de1c746d4825304ae0c2c168836f04ca285c36a90411bad23862d781ad0e3a01bc6d48d5f11a6095c129825920be002c65683e7221e370a3edc25f20bd1c763ed871c91a70dbc1b886ef1b992346092917b006208ec03b81c106a205aa38ec8d10e4e1c7400083c68e4b06840d18b790dc51c76468871d20fa1c7c35f87251bb2361c12f818d034e06dc0d68cad1b32068c13590b106de0dc46db8dcd11fe1bba468cdd920f2361a3edc2e11ae51f466ec87d312a609ac14f8da88f1f158c0a3476986c231f2174c06f05d11c860378a270b82450238dc31d24811bbe6af815d1b6d1b8e018802b00f208c437146af819e49cc18b8b528d1b42f461c904e8d0711c4330cc7b214607ba325c85514fe0e3a30ec3df142647822f5c27705c625422f3c4710e9905ce12f83c482e305c40b981388b9f01bc89445af80de001a2d2c06f221d168e8fb81988b270a4c14f452b865a0a5c11444fd87a60dea27ac25923160ada268c4f504a5116e26286e488470e2c2ab408f86a6023a20dc76911950db62f781a085ff07d42f542efa126245c10642d9943215ac91a42bd99e238142de8d85017a002404b880114010ace30085e6853f49c4037836d16aa094a114c65b21b2088693485f6815307ec8f0879d0e1902565a982530506023203ec2570c5e095418b82bd011901be03e806f001e00145598095159a075c746409580fa01bc609837117a22afc0078ab3012a0b648d28e8d21d623441ec854d0d1901f604a806f00fa02a48ba822122de43ac46883d9018e3cdc85d8dfe844301f403780a9000a075c8b7416f85ce4792069c39f11c102a603e806f001e438203ec06f001e01f4760800f00de01f40548f1f04ea03247a08371213502a6007807d00de03247a0837112ee3b0203ec0c901a602a48ae807d080629dc3288c2d000a075c075809500de240c7ab863505c618743ed8727215209d479040d3815200140eb806f1ea501f606480050152075c037807d1d860544701407d81d6059c00280a903ae090403780d302de2bb41a9835b05de01f448183ff0b5231d431840d38482001405481d700de01f44958f5301a63d3203ec241083a494c17b89bb05c201f20b7c16f01d6059c00280a903ae025403782210b660a7c07f8229048203ac15282b3071a12bc4d484c30af226c2159c3a1246e070c4d8857b12f50a7e12080eb083a494c17f82b304ea19844d6829f05860afc4f0857b12fd0886075824102ce001405481d7012a01bc110841d24a60bfc13a89ad08b6424a17fd2531e523af44a78f2c8567090407582a5045226b2110c1f301d609040b380050152075c8ae806f12062ce42d7836704420acc277851305fe18aa159c24101d60a94314863106220b44560837b246e0e1c1598279135626d42ee89b0856744d47954221a2ba243c91a80df070e0dec28282b282df03ac1208167000a02a40eb806f02de088420d80ff05fe234a20dc24101d60a944d7822984ea09e4795422180de00140eb816f12061034495822112ba18c44838628844301bc00281d702de24ac8ae8b3906ce240c04a850509de144c1bd89cd13d20e842c7916512b2263410181e882df107492989de81a722dc7aa40a9848203ac04a806f123a034c0b782210b7a08a487588d107ea0f6420d8167019213447628e051ebe054430080a913cd106e075809500de382c92389b6845308840378cf6844305bc069822104520b661b880950e4216f43c2852b0ba2174c3bc84510b022a643414229921e0dc404a85bd0aee1e1c85187a304da09ac14482290c1e110c235838f0b4617d2136c1a3034a069c0f984fc845301bc04a83710f1641c4002907305a208a48548f708453134c31786330d060efc1dd8f52844309040378371012a05bc069826d04423dbc2bb827900b21e1c83990a311e63dc2110c0950482034c0b7826d04520882136c37101d611ac1c7914907b223e48b2422986e205bc069809504d6068c0d387210b7a1e1429585d10ddd08860378371012a05bc06982291802300c39085bd0aee1e14295825d04b617442e9907321461de43cd845508a63b342c9868305b2110c2c1858109ae088420d873e84530dc484687d10ba208920b7c06f1ed2) (ReplayFast.packedGroup 6 0x1274070915682b340d48ed40e1803a12741b784d309da11142238fd71fb63bac79f81df0e463ea4357862b05a212f40e982590e261b5c05cc97101cd00761b783711e820dbc1b88fe1093a12e437a90490a9636d40f280b9003a455c3cc8c0700de1c7205cc36f06e23f5424e84e50551007624e915700de0dbc1b88fd50a7212e4379854b1b6a1aa400e80b91a2606dc38e836f06e23f5400080df080a0e8c1bd8e35072228d205cc539000e0ec41bd84c100970e9c06f401d86de0dc47ea8eed0a72134c07584b90de6152c6da86f70f1a1be436b86ad0d523f947f0849d0002114425d837906ee0bcc20883a31c6a00746898bad024a158450b829d017100760f281b7012e18e4025801d078204fc08b80e104b246242eb82d10c82056409e454b86de0dc47ea80370a120f3c0ca86bd02320dec84c879889730dbc1b88fd50b9e0dbc1b88fe1093a00046da81e5031e09640af80c716a6094c28d84c5020e301c4eb9156893b0dc41b7846b0ca2150c25c854b1faa3f8425d8fe51fce12745a684c31e8218048f488790f7a1ee43c1907d06f60efc1e78db503ca1e7c3f0454b80de12e4328836f000211ac2a58fd71fb63f745618f3f0c0247a43dc907d08ca433c44886231146174c60e454b897213b40a0832303da12fc54684c706de07ac40c884b02623bd4303884f0c023bca098c135026220fc8df8812898f0dbc0f58819103512e62f984b900de152c12c8253098e057e1b8836f02be3eaa2a5c4b900de196c1b8836f0002152c7f08fe31e82077c0c786f5209243348878e348a9712e429ac06f098f11940a044b986e20dbc7ea84650971008e011864e897b000436644b98be60dbc1b88fd51dd63f6c7eb806f089a3cfc47c89331f51037613e80dc8867109c86f4405879a154a200c2e706d243a48f243f789c64512022c6010c0e2292021c3f70086011442143f7902e011c40943ed86e2370468d80971c7d0f8629c854107690e8e01c83ec869713ec3b8430b81be05e4246844e858f42bc093d0b50d1901fe1fb8127058e0e2c219838f092e01fc21a8080858f0b1c1fb881107160e8c1da42c787ee027c093806b0876204429c84f10a1e145416383f7041b039c10680e2810329dc0408aec8587095c1858252811314f430a407f824e0fdc2da85b105860222035c07f00d50cfe27388cc80d70fdc19f83b5024e204429c863f0aca01ac21983f7076a204429c838b024e29dc04486670b6a0d4c2e5406b87ee0cfc09383b9006e01ac7578ea91aba398404f81e305ce334473981d303af429c57d406b80d601fe03f84bd03ad0c761a58a7680d70fdc18e806a874705fc2a186148697022433385b506a64602049c2e318dd01ae1a583f7076a049c1dc88110a7218fc289850f0a2a159407592450d3e24fc01b809f14ee02f42f681eb00d634bc6618ce1195634ac0a881e3012501ae0358e531bf235143528e0505ce00241bfc1b70ad101ae0f5806b02a23c2c6b88f090692025c31a88d880d70dfc03588bd138e24b44e889cf008617346e8437f930e263c4c888b90b9a025c6e8406b8b1a163c4ea88c313d201ac537899c869703ac09383f70d3e407c72585330a1229dc6e685e1067e0ed404f84d31a4e02f47828009012e0b9c0a887f521490cfe1fb831d8a6629dc1c588110a8605fa093c127058f00140eb412787ee049c1da84eb09ca0e2c40884c10971049e8948126845706cc2c2420d858e19f2093c31d041a049c1fb881106fe25d41158146863b0fdc1c5838f092e05fa106c3f7013d049e1fb833f069e0d6c1ac834b01ca039c33d830f063a052c093838b037e10bc316865d01bd049e1fb867b0d3e0ed4275838b1022037c21a83a3080216d42d890e515e6083409381a286ff0dcc1c5433f867e0d2e1fb838b0a660dcc2a5433f87ee0394073867b04460534563851f07690cee0ef903101290b0e3aa8810855b3fa41568f9b03ba00349498c851ca61bd434f9049213a4092156c03d0586394c0ee82ad24460e2c81290cd0e1641f419d81a703422a040808afb1a5d0cee1618e5303ba0ab49119025219a473438542ad801a0e441d08d2f012e2bec0db82ac862307dc81b909c85871a7c1fc90250716407c1c883a10ec234ba118c5ab058618341c6419ba39e45cc3e94127867e1cbc105834b033a031408681270229062629a83e0830f00ec0034133830e41d206ec15103ea066a05fc2ed20c6454419d918880f301bc05f840500f204cc22640bf80de282203cc8b3098e037a001c003053e0a341b6826700f102560ef818880f30a7c14a82830c12234c0d081a704d601bc12a8b5305a20c4403c8d8d1b1e362c300863511460acc3d286531b1101e646981a1034e077c2b481d3000240fa001c29f050601bc0018255012a49bc2ba819d00de001c03c80dc812b0a7c146806f000609540ce800700760dfc073837706f21194234802f150208c405f83b5012a48221bfc28d05060a54490830f0aea053456382f5040615643d340dd81ce0ddc017400380de001c14f819d03e60a54141828d0b2601bc37180dd0256099c001808d005e080c100839102021f3414f829504d6164c46987c306fe358c6e88ddd1a9636ec23a84b686ff234c3e185811ab235841bf8d368f8736f46ef837f1a9916063008581129611d423b8db48b03)) (q (ReplayFast.packedGroup 6 0x11f41ce80df0552120c078849100de113427bc51504190fb615880e905520fb2241c3a107db1064037837b046e1a5a158c3ed034e03841b78fdd07de120c24a8fdb02360e440148457056213dc5b3449586de3f5c07084951fbd120e1f7836f055236cc7198d110176025c24144958c6a3f6a241c0e901c20f8a22bc36f1fb63f7491b81be87df119407443ed81d211941b782a901d2123c6d98fd701c23f7c23f8fdb11b618d4037844d1e7e24dc0f288a3112621442e8823503e20c4c43343e386de3f5c7ef8fdb0c6a201449b91388553063415442c581be0eac1a2418d81d2123c070847f08ca0dbc7eb8fdf1fb618d40d3800111b601bc2268f3f09a624dc44988a30ba2063437a90cb0c3619442fb826b18ca07e47bf85371f510aa607482a9058a0b24115848d09020c5e066836f1fba3f5c0708fdf1fb618d418b80df068a44f491b8513037d0c5e1d3811a84570dbc7ee8fd701c23f7c08d84c1094a156491b822a859311f424483a1068a037c23284fc858b03a41b78d11058a0c5a154c0e900220aa41648316868b1184482431788fa124424484650f4213f406f42c981d20aa400882c5886e122423e839d01be137c1ea806f089a14540318235188e0722154c01101c20dbc7ef8fd71fba09a426083ab0aca2b0c115cfdb0c8e08aa134c23301d1046e1b78fdd1fae03847ef8ac302363f6a119c36f1fba3f5c0708fdf08ca03240828ac31fb608ae31a81bf8c02228a081c37120023fec07081032005007e1b88dc11a360dbc7ea81a700023d340e187e10de61aa43be801f21e20fb46168ffc81d30dbc1b88fd5037e0e8407490011ff603848018fff158618d430088a30c920d6c1ac81c8837f0dc407490011ff603848018fff1586046e31a86011146191c28c822a82073ff48ff85bd0ca62282074c0e106de0dc47ea84950906236c0818ffb20063ffc31a811b1ffa24742de889d113e191c3248565062e03a4431411b81c20dbc1b88fd5092a120c46d810322ba046c076860a82370dbc1b88fd522ba104424188db1ff603848018fff0c6a046c44e88a30a3a192443f831b0b1a213a08dc36f06e23f548ae841101c2125424188db02063fec8018fff0c6a316c62b860301d208cc1c383a106ce13e40df811b0c9106fe1b8889f1126222c43385bf0dce214422b858d0eca220439d81bf0a4e2262119c3711ff603848018fff0c6a069c0008f4d031a1bdc3c685d908a208ac44f857910f508ae28e837a82370d6c0e440e986de0dc47ea84111ff60384801863504b21744074811b0af2227c28c888e823721ec28c887481d30dbc1b88fd50822126c24a83a1025a0d9c07485211125040e1b88ffb20063ffc31a836f1faa0d841ac82c50c92219c45185d111262bb444f85bd1ffa45741b340e1803a08ac081915d01c203b688d8a6f047a0682070c06907c608ac081801d081a45741b88ffb1ffe1d541b3823304d20e1c037837b020a03842618ac30dca251a070c3710aa6046c8008601114603842c580ed109d09a600e810300d20f8c1b88ffb1ffe27741c5900107220e843008d1b02c63d32119c10307c60dc40348fff046627748008ac3055108ce03483e3003a040c8ae875506ce223c1b88fff070e01bc082889f0b9a174c44e926910c5040e1f1837100d200747fd8ffd0206437c1f883d91c7e23d47a6410387c60dc40348ffb1ffa16f400e822b123a3ffc0818495090610443f88f4d1f6e097c4318b5505920d9c134889d111e19142e6889e84570dc403483e30466400400e822b1ff63ffc56183710c023e247a681ad106e070c1d087ef1c7e0bbe0ef890a84670074115823307c60dc40348f891ff6196c53b84031e9a38fc0fa83ee845708cc115810386e201a41f190011ffa3fec7ff8ac30b8a040a115c37100d20f8c7fe82331f123fec00e841105de2c0471f838b07220e842de8d1b0456233a177c06907c60dc41778f89068a3fea115d1fb04550fbe000922c868b0dc4000806f20a63d346e081e515590bbe1b881f71f1108ce1f1837100d23e2400e85650ad60e74119849b05de3ff41a281fd1c7e093421142ef873a196c1f787ef0b6216e42e182ee868b0dc41f180691ffa0074119849b00d20f8c1ce83711ff6108c1ec83451e9908ce00e915d0aea0dc403483e31ffa40047fd8fff158616f430082328aeb0dc403483e3003a45740fb8ffc8aa7154c44e88790afa20da2a9c553106215e441a45538afe15ec43b454b83be15a21f1c3f707c5127640185cd100910ce41285cd104d0f8e00e847d09120f8c06f4419873a10cc1bd43e3886605f21b9c84d109e15ec41540e1912221942e988a280d300741b8806b01c201a4244848f09da0bce8ab86eb226d01a6070801d06e201ac29985c508221a04179849d0446037c29185390a8215141f08069092e12ba034c67306e20dbc1d0879506e612e44478801112e221c41184b502ee13ec20c80690eee1d641f144b9878212e42de8601203512e6300902085e7007407082f306e201ac29985c5113a127406f85410a86151424b8889114a20942cd8e4d1d560544783449d803a130425f844780de0c9c0034411892a1cd21e0d01d0b7a408a179c5330986037c24a8ac28467217c119889c8553180444e40e188d20f3400e84e50d7a0ed41c38326803b03841fb801c81c3) (ReplayFast.packedGroup 6 0x22542f1886886bb0ebc2d7433187920c7e1ba80aa863b06dc7a640ab86f202aa18dc4651fa9062e0f5882a815702ac1c5818b00de0dc41b78fd5089a046c23f86e4831701bc1e783cd03160c3689c845b028d062e1e780ab077e005c1b8836f03161014372852303d60e2c6228c411e822064422882b1096211c42081b709f61054259874f0735062e00b837106de130c1c58fe103163d02055c06f16ca02aa0c5c37106de00046da81e50aa616ec11c818b108215fc42740ab81560dc47fd80e120063d342a0806f002e3ffc31a830d01be191c261883910f615fc451430d877e0dc4000851f07aa37040f2921f12c502ae03782370a82037c23e847f063a046a00bc017008a02ac2a0830d062e0c6c18ec3ad22710c6e02280ab0a820c3418b801706f6130408c833f22890c5e25f84dc861b02ac214842706f6005c1868045088a0d72186c0ab002e01141d983af228a0b1608c912c8157011400b80ab098212fc89c82c507620dea162c0e1002e0114055856b0ab612fc89c89370a1211fc0c6836f07720c7490781eb1032059e4288845109a059c18940ab802e0b141e486e5077a00e40708017008a063416283c90dca10142458543079a191c18685bb0eaa02aa189c31b1fed02ae1b788db06260c5c18d831f111a226c0558617045e084c1988872863f184c2cd888486373fac31a8ff2862f0dbc453888b1146166c7fa86011fe50c4e7f885bd1fed0c360708017058a0f343238045080a150c1e486e5079e0efc0c6830d16061d52186c36f241e221c44b889f1142184c7f88dbf1fee078c2d0911c8157166c05542c986de07ac40c88450ff221340b3872c858b005c022818d01c20dbc28483b5126e236c0f58819088a0cfc421884710a2213c1bd85cd086a3fb4156c589109906360c6848908fa10141f4838704d3137c1bd418da1be122423e8405031907c6299818d867e0ed2022c0170b9e005c070837106de01146ea82ad1ec101160f58371041a01140f88017031a0b9c1b8806b00c221342de8f04846707dc3e7420d858a078c18f41f1802e0dc40c6806b01c240941738f06808b0dc40d380e1008a407c0748f6082cf03842cd859f10a624e441e4045834e0dc4000816701d20b240d380e903e20114269837103a61c443eb89651eb907c600b8371031a01ac0d3800107f207ac0b380e91eb6361470281e303f620fc41e833113c5059e6e68f59017707742b44045802e0dc40c6806b008a07c41db809f00720e2c030816701760e441068ea91b9a349c7258f0502a2025c3fa420d834e08340f181d30e1a1df487882330b0908361b88d5d1b9e35143998d7083e3005c1b8818d00d6069c07083bf079a0f24208920f23fe08340f88269058a03a4164c1e31b090b166e681dd1eb109a60e990c906e22134429884b108a184c2cd8597203108361b8886d10de21ac439859b0c2640646e7887103c613fc41f41f1846a0c320c6c36f06e23f840d38f4101d20dbc1b880e11fd20dc41b782e71dd9011602280170d02011407580e106e20dbc7f4818d22b6414a0c6c36f06e23d047f081a706de0dc46da87e10dea41240f280a31dd90116022836f06e206346da8e351fc203847f48fe51e8207940f8859302e63eaa0f8c36f06e23d0400092931f0106360f08016808b005c2e780e1002e121424d8497080a0dc403591ff008a06346e7801706e201ac07084850936125c202806123fe01140c6901903e208347ad84b91586077c0f5884e84670dc480c80bb05521ff42c685890ff24894402418d83e20dc40358061031a194c134420d86e208cc05d820d1002194c154ce4d012e34a20f8c37100d6018472883c10b9e374c11981f11a5909a62de85cf041a08ce1d084d8841b0dc46ea8e531a5e07c605d80971001063680e8653203d01161b8806b00c2220c450818d06e24074022901a831b16342c48853114e0c6c32440e98002152a030c23d00c245da055c59f10c1005e074801708fa11fc2608268804310cc4104017802e03a40f884610aca0634055806f0a0214540108387041900860f8806f01d208dc895401781d207c423085650ab202ac01080e106de3f7c7eb8d11058a499c037844d1fb60f8c1d589370c6a005a0f8c1f1055200d486b80e883e303a415483ef04660084070836f1b663f5c79f81e51fbe191c7ed863510a208d40f8831301920392119c489049a437c06f418d855203a4066905301d2069c1b784911b663f5c0708fdf00023bac0f182e70ad23cfa055c021055203a41b780ab046608ac0c680eb0922124c0aa8fd71b6612540f188db1fb6046c3008457244a213a115c4c1097e24220c6c2a9004208cc074818d08c2137c06f848b0455063605580e909060632119c3a7016200b20c6c36f015636cc7eb80e11fbe069c79f87e103ca1bd482480a31dd502ae154802101d215c401a818d059202ac2608317094a150487f4021855203a426282cb004212740c682c9005208ca18bc48d062d127601a909921c9008608b80e9034e0dbc000849d1fae36cc28e84930a42344408d839100421aa437987e11e7d1486074851d09261274014811a8a3b0b2c26280e901c24394232802906f62324867449d8596131424890e508ca120a1f6c36f208d0aa607484650551005e407801710f50ac624e87fe85530ac41f680e90912))) (q (q (ReplayFast.packedGroup 6 0xa5430280450bf104c61b8836f1fca3f9c30381be81d30dbc1b88fe5009a007428592350c9e3f9c30386011e8221fc4518b0f036e1624379877d235d022601080e101020dc41b78fe308ca0dbc68b836f1fd60dc47f182391e8a00bc7fb8ff30626191c04481731f5d02261b78f4506e23f8c2868017036e20e2017c04d003a239c0028a0280430384040804d06e20dbc0108fe3225a0dbc02683711fc607e41d3833f076a0dbc1b88fe3067e451408c9110804300bc0708081009a00840fc8089074e0cfc1da9145055d0226026912c80430134562837106de38d4010837b011206541da881903d60fec0fa884b1dda3e0409882a8811307cc026808906f6143c562837106de38d42788eed003a03a43e483eb0b72197c8dd837106de1a2426381511d2903a6026802786ce0dea010c04d158a0dc41b78e3507520e9c03783771fc23f94074808901be144c2728fe90c6a20e402280270052236c364802081d30dc41b78f411fc201345628e35076a065440c83fb03d607d40748eed10963e0409a82a9875a206a134c1f51f0100be0d380e1010207cc1b781a1005e3e140d68f44805f07cc0d381a1009a0dc41b78ac5005e3e040fa8e34805f07e4017823989c245120fcc45d153900be562811b000a00bc1d3833f01be0fec1da411b87720eec1f5833e805f44a4017823f0b6a16cc21680f281c302040f9837106de3f54070846502070dbc1b88fd5009a3f6c1bd8f3f07520e9c0378fd7089a112c0bc80171fbe24dc0d086351efe06b441c40e18102013407081f106f50386040836f1a22040c02683ab0aca10d408d80e1002e3f5c79f81b7106a20cc2c4858d10721f94415411b81020dbc6888391023607c61b783710635046e1b783711faa3f6c000850d1e7e3ea40db88cb04be1bcc0fc877d04d6161c2ff811a82070dc41b78fd50002117479f810307221304266850d1fb63ea40db88cb04be1bcc0fc877d04d6161c08dc6010bf23f72081c37106de3f5422e806f089611fc08d4081809a0204078c39f16120dea040c10301020dc40789149071a01bc1bb81f100d6487480c8f5b0b9e373c3ca81df03d60aa43fc41f1872207cc02683711ffa3fec7ff840f0b6a38fc1ff800706ea070c21b876f11b6007c20682350182018c490802081e3020400b80f103170e8414085c10aa503c60f981030102005c1b880f103e2154c2f6818b0b663ff20c5c01703420dc403585cf20323e5c6948f5b1b9e07940d9818a81e303c40f8c06f002e06841b883870b6a001c7fe803700720cc2081c0d302060e741d0806f06ee0574225844d0912037c28a86aa82070204081419389be1bb42b7838882070e3417480f1802e2b0c2a940ab8a6607c419f83f5102902061b880ab032607cc07881030806103c8ae8b9b01c212240404103847215542e240f1832607cc0788103047311ac00b848f092206848078ea11f1a403440f8f5082070e3c5eb8099222103c63b6915d04720e8439480f101a6037c2308269071e14341f684490b52144c174815d09a624fc0f9923722ca0a9408180211dfe40548098fbd05ca0e6a010c2b100ce0082134d15d047203841c3848f010108e6069804d04d20e32078d15d01e20e34701846b091e12440768e471bce08e470a40f181a645741d08cc107de0ffc07880df08c2391428683ed1c0638947248df705ca106a1f7d15d071e44cc235848f1bce03b47238e151c0608e640f8e4483270dc40c982391ff90dd61b88e3f03e606841ba4239a2ba0dc411c8e3f01da0dd60fa8f8884730dc43f78403081e437c1d080171a3608e47fd831d1e9a077c415419386e202ae035891c809b0dd40c9804d06e202aa1cdc15104f20922081cea502060e6a18fd11108ca0324288853b2249040e75286011d4502ae1b78fd50206109c055838c820701340c9837106de3f541f787df07f201341b8836f1faa0c7c218915d02050fe6026819306e20dbc1c78fd487df01341b8836f1faa0fbc217831f071d0fbe026837106de3f541c48423063d064e232819314a10fb60bc84488327119406480e1009a064c05584fd119211320c9c19308990d7622e833e86630dc480c8dcf1c9a34a47cb81e30366242a026c33106ba0e3c02643e39c9a394c3298e50876f16f472543af875e0b841738fb4875f3b841718ef6809b0cc4026911101924252073c0c901cd01361e7837106de3f846da81e306de0dc40268fab1dda057c8a5404f86e20dbc5df8eec809b0dbc1b88fe5077e0d741e783c91fc20ebc02782d106623bb41738fe909d61014026850b158207ac428404da3b20dbc1b88fe10c7612a412c836f06e236d46228c411fc200047a081eb031e211442486f90dea14b435690490f06013433c8595084a167c1f6404f86de0dc46da800103a61c4c38586ad0f36013c2cb813f1fca18d47f484eb018e0d9c0738259097a3d021d7c36f06e23bb41b783711fc20f3c6da81e3077e0ebc7f480a30e161e6c2cb86351fc90ebe1df835d079e0dbc1b88fe11b6a078c1e483bd000a00e471a83af03a61c2c3cd85970c6618a454681eb0fd10ebe1b8836f05a20b847d58255174618ba1d6c40d02d50af652e81c3017a0ebc1b880bd03860af46938e4b1f2a0eb46e643af86e234a47cb8dcf1c9a0eb604b81b30fed0af61b882bd0b7a2a1c41a439b914a) (ReplayFast.packedGroup 6 0x56017801506de0dc42e78db50036010c38d8023005e00541b78371003201347f0804f0b5a0ee2011c02f002a0dbc1b885cf1b6a006c01c8e351fc2008c0f180e91a25010e0268048804700bc1b78371002a013400d80190b9e36d47f081e30ff2010c38d804f14de10d41bd80db0059006e00c85cf005e0dbc1b88015009a2a0400d80050072027411f85651fc2206402783b50c4a008c8aa825502bd006e02680190b9e2a041dc4019805e0dbc1b880151fc200bc00a836f06e2173c6da801f1e8207940f5883c802b01345788533003200542e780bc802b011c00a8017071d00560238019002a0dc4035802f003e068c10887fb105a142400d4047803200541b8806b00d2011c0d29271010307241a891b480d300540d18047803214cc1b8806b005e173c15e4019a292005c09a8100802b173c026802700d20dc401780150a6601ac1b88d2f1ca6375404b901f204a007c05e87fb236e16f44004015808e01a41b8806b005e006429985cf0c9602f400a819d023246dc04091df011102061b880811002201c3fb83c10ca606dc7ad4119833a192c1c6838f073e16b48a980890102200c400857b0fed02261b88089107622842bd88a481030dc408c809707c60204702411986e2374c6e78d850ca602060db883a802b006429985cf017a011c034864b06e201ac017801f1862005443087fb071a216c1f18089012e18346e985dd10bd00661b8806b0422005400c401b8102058c04b81b31b2d0056023806906e201ac017801f002e173c42a8af3105a21844048089002a006c3fd879510ad022669486531a59011e1b8806b005e007c02385cf042207ac08c401986e201ac1088135003e1fec044882d02020dc4035802f02c6006400a885710120e74160812d018a0e3c89482bc82c734040d68cf0826b173c299802f013a1cdc00f83710233083441e404786e201ac14d80470232496c0d04119802e10dc1c64047921e173c1448295053a0a6c2ed806906e201ac017801f009a0464023801705be0e348a4838f17ae216442d87fb025a0fd450a8177083e20240b680df10c212c440e84f90a5e03bc3378478808f01341b881a110661fdc053821305e208b4417882b008e0b8c6d34119921e173c144829d05360dc4035802f034e068408080a7042643941b1822d0c1e04d40d3804d06e20dcc406887f0232200a09ac1a7009a0dc42ff857b06e6200443e880b0233011c8e4410b89360452034c069071e0fa408c806906e201ac017804d2292173c05e8a5d071a0e7c37081eb041a211c421884d1092212c3fc8675084a12ac2928177021504661b8806b009a04641dc88b307d20fd4153411980d204641d9838e823301341da83e907ea0d9a085c3710a064422017c04d01c20464232802f003e01341b7823900de0ed4273850903d62064423883d1086211428184130216166456291b3103606241bd86470eae1d4422583c30982013c21a80de82170134232836f0232142440c81eb076a01bc01788a906f6042c4bc81668233013411c802082070bec273844c81170ed41f582ae809f013409a804f0b16163c43e404f809a22042c6889e80430b14454401f8206022c00f804f00421664026818b04720dec037844b089a046426083e10ea60cfc28483a707460b2203cc37b085201e2081c18b003e0dbc0f981031a22058c79f808b0042166402688a906f6005c34e418b88ca022a0b1c01f06de3f5a079c42901e504d60268851055a210a045c01f06de0dc47f0804f004207ec71a8f4103be019c0f5826280cf01bc829401f80ce013405581f3003e0684010837115e2022a013c09f22920fd40134067809a02ac027801f0316019a055c46511520dec1d080aa804f0fa41c380268157034c23280c9091212441bd839d070e140427b80de80cf013c00f802106e2019c68d831d1069020670b81b31985019e1b885bd1ff5007e01081f3009a0dc400b9149071a0e3c1cf801f243a173c055843700de001c0f5876f06a6021403381fb076d019e027884d026a1a92024c0430ffa1fcc02487f8803f005c1c6839100ce020400b914906e201bc829801f1ff5020600b86ee80cf02240f981a5002e0e341c78bd7073e019c010859906e20202033c0210b3201944cd8437160203cc09a859d100e019c4144135809e20040338822826307ec0fb8e1481c3034c055408b8b3208ca044c0172292070a040c099222238fa027c04f00421664026836f01120dec52e808b03e202041dc408b811200842cc8918811300842cc8978810300e40fd8740809f07cc0d080210b3208f42e34045819e022a010c04d010203840108089008a07cc027823906f601bc226844b09ce130408c80df086a16d2027c37106de3f941b783711fc201340228f411a262b1471a81f503be3e04027803706f636d40f5879501d1013e1b783711fc201347a081df1a262b141dc83bb0a760fac098805d06f614541c881190e862bec0b186f50c0241247f3804f14a63eaa098c36f06e23f847a081df1a2638d46da81eb017a03a604b87f8808b0dc41b7804501d200bc7768fe11fca3eac1b8836f12663d02074c37106de03a42328fe481d31194022837106de3f847d58fe902e63d02022c04d158a07cc1b8836f08ca119c2348e351a263f847f280e91fd2191c31a826908ce1194098892312d2)) (q (ReplayFast.packedGroup 6 0x1f4a1e3c0010ecd0f0e00087ec878300043c44071800201c21dcc001239d0ede000904a875b0004310439d80021b3a1cdc00111d50e2600090a4870f000448d43758002313a02cc00100b10dce000897686e3000447d436f800231821b1c00118a90d56000917e8667000485c43318002398a18fc00119310c7600086e88637000453a431380022dca181c00117190ae600082b885f700048d842f18002288a16fc00121590b26000867e858b00043c242c18002411215fc0010aed0af600087868563000485842af80021ce2156c00120b50aa60009072854f00048434221865a0a5c1109248853700040d691a2802b124c00a428983be09a632a88f084c7031c83084ad155e08f42608714847b03e411e424d8156119406491490832117c24486e5227a037a122c0ab09220c7c899423d895a2abc2a288d0844f08940678465219e14343658481091a13cc2b282370a2a0dec3df83aa844b033c0558465219e08dc286848909e5086e000907a83af0e4436d41779bea414c6b6416b84b22392026c04d071904360d680308217069406287df0936042c00380870a92089a03bc3970e9100a600080291dc63b0c1e386fb1dfe097c112826b00ed029684c8125155e031401a821b021a12640b54077814a3bea014c0770fe20004761807700523c0477f8601078e1e1437d87791df605dc775815f04d60a7c0d18ee3034e1724510858b235d05de0008efb1e023b0c77f83c70df60294135819b0fa606dc235914919bd029603b829f034623547714085800206840d181f304d610243da805880ef00047618ed31dfe01dc771835f1cbe097c0d680c520be00346b79053115a37da03bc0771cbe029477f8ed31d8606b40148bbd178202147758efb000211cc142864d0aee1e2c0188bd908a642fc85187d704d627b422180fd142e0e4c29382d10ca229541a54085800202940bb83a1071a11ac0148ec30c9a2804228800d08320dec6b783d5082101de00080a5052e032c161817720c200fc7618ed3050a04941f384ad0e56414c0428077011a0bd46b7802b047a07748e581d6847f002c0f84233800206ac1e380310df609ac8fa88be83e3000450041d793ba3bf20dfc001078d029678080291d86029477181bf1cbe17a477f41bf9e023b4c0528ee3005205dc0758c8701823bac61d81130e3e4612052cec31e023b4c0d680a51cbe09f401840a59da63b0c0d681771e0200a40df8eeb1dfe06f41c88bad22f603e411d80a504ca07020dfc177019603020deca0d22f103061d080c082ef000466f8ec300162802089c113024a2a22089c471241a27d43ad839120662e945d640f9a2f603e45d640c1a2f62eb406080f984760afc0e040c1800e2abc256849711a100c60008690805318f477c80290896119477c40158dba143418182970226436400a4029837e030423581771dd63be476181d7092611fc72f8eff03e223fc66f85371dc6091438f904d0d7e0e0c07c8391022e00c40de802883e3096412f891f1dc5075e77f800108d606fc3e98f00837f09ac0df8ee3018211ac0bb8eeb1df23b0c77f825f11fe337c0eb847f128a068c014c001034e3b0c77f8ee304be11940648181219e00a482f837b001a1b941e98d6e83af09ac0df8ee31e0209e472f81771dd611ac76181bf1dc63bfc12f88ff19be3be406080cd128a11940928180838b033423281c4837f0a7c06041b58a2a13ca060cec31df211ac76980c1036a3c0423f81771dd606b4844869b0dfa0e4483e8465219e0dec77d86e50fc213f46b741b59d86422438187c112963bfa060cef901823c041358ed3037e3b8c47792691dfe418c2fb8efb219e000416884d30c4e1e2478140c188d609ac77c8ed3037e3b8c0da81771dd63b0c77f881f0c02397c3cb848d19be41841618465219e1efc2568ac7066603020ead04d171d06fe13b82751e02124c72f419d800242aa0c4c001044905de77c86ef02ee3be42358491091e397c7808eff03123b8c13c894b0f761c7c8738ec28313000478080cf11fa159a0bbcef91da605dc8a48cdf1d86002c0ce81891dc5067677c916702ef00042478f010922397c13e846b02ed062e0008b92831300040d687db1dfd0136026838a82ef1f4c77f416d8922103a0b3c0012395057e00084710fa504d61d08446823300043c5410f89d61394025837b00de4252025c3a9009504060fa867881d3196c48a84c9004502761eb845d06aa455a044c1dd001a4a4a034c001238a36e2027c0012189013623e824c809307748e840478a8e198a021c2e122d1007e0ef81dd1b510076364810e803300043694017800243ea00ac6992379000600b8465003200541b78f3f1fae007400f800103be2f4c0e8401d802e010c067801f04b2095416881d5002e010c92680cf04aa0b4400c801506de3f5c269801d1fbe1c443eb89651fb5010e021801d8032005c00e8a508087006400a836f1fae3ea479f801506de00647ed825f00021c247ef402f8c8e24dc230924c804717d461485fc8033005c02680aa802f00541b88f4d002e00541b8836f1faa013400c809f074245241bd8541003710b41b34019802a0dc468d801903be3fea00cc01f03ae074200bc01506e20dbc7ea80170202006200bc01506e20dbc7ea80172292006668d801f1ff63d3488c90a7161d005600a85cf03d5) (ReplayFast.packedGroup 6 0x383217cc0332132378413a847320ca1d32150c1f100be0df426e803305c247ac837826b04ea0a84002831505f207d41b581b3009d0dae650812719e50be601982cd05f239dc6a9902f00821c4a17cc3411b12049c7b142cd8cb60b3417c434187be18741a084a6862b363473d800919f212b455781250a8a1c5425d878e85431374170906f04ea47ac01983d103e2017c26e803306d60a8400490991aa50a8615083152132332218ac37d213239dc32d806f0c2a04ac4eb8557093e455c50c8505154d04ae91a80e90ac604ac0a342a1a1320c6473a411384ee11c4002824103220494089843f05420c5438d8ac707ce18ba1e8d0991cf50be632d8929142e17043b44223806e436449484c3079606541e882f880bf137401984f700be3804170826880bf017c11144f78066133427b84ff0066049c7b1807f1e8513fe700807f1c1113de6c0807f1b1113761c080b90072497222ccc7b214642fc23887b0887b00246c64381817200cc1c086811e5d0e0623080b886df00240f842fb801e44a205cc5cf006602e47028d85024e3d6205cc033017237fc6bf81271e69098e1ef87a8817302e4019819100e634ec0f880091972031c70582631c1a0a141768e090cb614ac50b8de117e61162176c1f705d9098e1be81910bb6057c114c26b04fa098c6f0407380de02f2020c3df03ea42fc359838100e6010432c909d0afa1c343d18bfc824f078c26340bd857a06fc8198126817300cc0c880b91c0a36147a0853300fe07d410880db19e2070c05e81b3118902e6019822900fe02e46ff8d7f1e6e0dbc0048ceb004e3cd41df81e305f502e603f80330172382435281668173031c019807f017210f40048d89036613c221ec07f006610f406d8cf48173495405c436f86de078c79a43e38b7a28ba114c0331e5e38046c084dd1e8a07c40048ced07c6031c0fa8191209e09ac12982291e92098c8b844dd9c0210f60fa80c705db067461c83b681731c14389868c8113114421e80b88067022401b925d006502de05b80de85230a4417680fc84d307d41db4089811200e426c826909ba426429a8da71b9a1aec6ae426989b2022401c803309ba42640f584f709d60fa400f82691b5513de27b837d0876128c0c882a50bce11c43939081003e355c13e8a4e89ef36bc6ed873113c9107e0069255083d13ae56283fd02b51026389870503ee102481744dd8112118601c90b686d711cc0a88bf881130dac04484d907d234fa20fc6f9190902261b581f5011247f43809049223223ca1f4c2e102650dae1b581ad0d4a0b04018904904d6107c0e9436b80660df407884dc86330f7c1f4431789da02fc4708a0302821184936409d8792145c2768317000a0272078c00d03ea0ac43828713209e09ac0784297852e0f9a18bc4ed14060c5c177c54322ad09460c1816681e3077418f8251039903766428d448067173c019405f879e03c2019c03301ba1a04177800d0016036c64d81f500bd0bbe34580dc81b704d41bc802680bf47f4857890c806716940f8800b006632fc0d682ef1a2900ce27b8037079e065435e84eb00960dec01980b706cd00ce1e7837b006e0dac02f80db063200ca27cc1df098d13de0f8800d09ba3502156c25f055913c60fb804e8663077419844e583be138e37882c489c306b492a83eb0e0a168a266c2e105150856064832283db03240f6415982b2475a06ec0dd0a6a085403784e304d238d40ee9162842b1a0410a82690b9e231a10ac5cf035a022417788d282af069c1f740dd899a01fc34080dd1c9a07d48fe87012092446480c40dd8d0201fc0d684ed02ba01bc10a832302ae11ac06e8e571bd2352413e800d03ba2aaa06ec0891bbe03746b044cd899a01bc27044e3835a0bbc7f044e187da38d48b184d9835a0fba266c06f03da0c8c26684d889bb06b40c882ef0da9136671c80891b711336276806f099305045018461897e0de4230808a898f104c60444c1801a07743c9418f85a20eda0b5c16b031d0c2e066830a897b10640bd44b985621c4a259c277002d0b260ee82c889630e2c25785410ad6102a0cfc1c9033d12a62328a51219e122c23f84e302f2012c27e448985c6122224ec2e3026500b61d0802d2291125e13c818a8177069c05d43d788e21d7a0bac26b02bd00b603784af000e158c2b580f100a20f5a00dc3a1071645240628125005a05d424b801a893718040db85868933077438741c7819a071a24ace6907c2399a248c00d03e1029614e80a4891f427c08c410b853a042a099c1bf03e242d409981d28913062c242caf5076d11e60fd83b688cf180478c44578e4a0f82155c243176a2ecc155444985c60eda223c1f3076d11163e582bc886f074c8f18964886b09ac0c44197a066413432d8199032e09ac0f990d9191216e2219c77d057908de279823703af075c1bd41b58192119486788df08961aac24581b48863232c37d81be885f413415e442d85a224d2214c1fd009d008e29e802287e70fcc0ad442383be0d5e1ab81be866b0cd412b441f85a203f2209d0b5037d10261688b4e87f323c415887048603077c164428b83ee0eda0cdc49b06021c8448a828b14610006000819a87df00048e243ed800222b2099c00102650bfe00082fe87d7000482f42b380020aca1f4c0010a9909b6000826c87c7000437f43e18002)))) (q (q (q (ReplayFast.packedGroup 6 0xa5c73841938742120c8ae80d3032508160a88204851309f41f0428585ce09a2130c2e1076d097606483f708ca433c52880b3028e11f412dcac706b24392128c0c9059908f6327862c845f07ec358422b86e600a2102c38101f5072e17383b68387070c005800d1935070e65c80091a7506f613c82f8831300ec86b417d8742034c1c5834508f5000613c800082f7033c05e405987c23ad402c8eba82c70d6c4884159811a080c1b6415384aa13d412b412b834a068413581a7000103668ae806f0dde03640bd41298196058a061c0cf062d01f6061807c811f08bc047410585961582073c0c904c102761e7809c805f1abc01740d988ba137a062c56b0455030606284ac817f01bc08240b381921aaa057ccf10012361202fc27703120aa41f082b30062097412d83250a5e06bc2ef404d87e2437a00ac1cb00de07340198015037a00341e34015809a0df400a80eb039a017c0de800d035a414c05f90cf09d2119422583f70a16053436181470d56039c0a28129009609642528179011a0dec19d88f9084e02cc0f9885c80bf07341e981cd0182319c006800b0a160df40758cab1ba20c546e98291050a023405787ad0aa20a246e7820502561dac24f404d839a017c06c804d001a09841b5404d81b207340ac83f720a6433c0be845f02a601320acc33100be0dac0e640d987ce017e00a80eb01b2017c13081cd001a002c285905307ee05346538465219e038c2a8844b09d249ac144804b094a037c6dc83f306f5036606081cd00be0034005916320a632ac1d087ef04a2373a00ac0c1192a005426c81cd00660f1a00ac1cd006600541e8823c802b00cc14d81cd02b20df40608611032200540d683d120a6142c1fb87e708ca053430386c30c9e1efc0ef81eb038627dc4fc893d13e612d42e6830901b10a6e14d83e78182073426c843e853703040e6829b07a2414c6ae429b818207340c8829b035a0f441f3823320a632ac04b852b072237441dc8dd287cf414c6e7436ba0a6368a0acc0c1039a00cc23c815906d605b67db8e8b1f5205b47dd436b839a00cc1b5805f001a414c1308db286d703040e6803300be00341b54159818200cc0ac81cc86d7414c6e04159835a0fe423c800d02b20faa188c2e10051030603780c10066129a0e5c1ad039503060e68033037a00341e381bd001a03040e680330622414c0d68dc7062a0bb46e4836b1b890c4601981cd20a6002c0068db319520e843f78251097506f60e68033037a0cc41e341bd85620c040e6842b20a61542060c0c1039a00cc0de9053083e36920dec311039a00cc0de823da0a6356a0dec033039a0c44119805f035a064482990611952371c11e839104a206f46e2852b07cd0c4600684e0818307340c8868b001a002c1889053097a355c0608ca4897b0734829800b001a12f464e81ad074213c43f78d6086231a2c005800d039a130482981ad09e236e46d1852b062113068298d588623064482990991b7a329c6dd823d035a0c4225ec1cd20a600cc0c88233018232a225dd0531b89129e1f4802888f330dc0659142887f414c6d3442b8e261be426043ff89722efa0aac40f02aa3a74885900087a306fc37d83d087d7414c6e143e7a0a637221e9c03524b9094612884f087a342d426043c7a0a636920e5c133009e0b140188243039641f434a43818d8204621bbc1ad07de326a1b5c1970579073601981cd0051005e13e8016839b01bc0e643418c021e5a18ac477103d0c461c883b885ff09dc17cc2e105510b666888ca9059b11940be83d302f50aae85f8b8e81ff196c21580fe852f13e474f426188ca12f210ac1c118f907b61ad81610a3507361f483ed006638940d68e41037e00c437d826b23ea02520d5d14907fe01444a14199a46a0d3416c4163807e0a5c00340f19b4a371c1af8d5a817301442574097847a426202fc2b10e0a06b402f406b832206ac0b1405f833247dc1f540338a6a00cc02f8ec50066017c05c809705c201ac82980f11eb613ac1538f5e81e340e460940b98066017c762803300be01ac70280b903ea0b8434291eb04d63d7c11184791eb501ae2d2806a812f00cc02f84dd1d8901ae02f80331b0a38140fa806b01e233c40048097072e06cc35340f180be00cc76280b900d600cc02f8e0505c241bc8f5826b04ea3d7c73980f1059a3d6a078cc13068102e6019805f01723b12035c03300be38140fa8d8501e20734078803300be3d040358f5b1d8a40e46158e731ebe304c29441cd99e200241e38ec481e300cc02f83811d8900ce07881ed01e200cc02f84911ae2142432183d91e0e235c78240f181e20854019805f1bf2017c01984f91e0903c602f80330a6a35c40788df8835309ac111405f8b9e073413081a900be359c15581f1001233648878b9d069211cc13a864d06221144764810f00250aae02f81a9039a45d488742a18692131a130c1a900be07343408ec0839b06a402f8def1ace049c76341a9835200e402f9099039a12446b58d5104ea07c40c481850061073623081a98922017c1f68d3881e3003415887130e0a077430881f505fe413c0e681a9063e03c4155405f8876169402f4113985639ea02fc5cf03e2017c26e8033054234ec0048cb905f20b840898de104ea1a9455e4113800a09040c88125022608f41458e09059a0ddc13041138226) (ReplayFast.packedGroup 6 0x64c00287b317a1064e0c98f1c81a7034c0b681f9042a3caa0fcc1190fae0afc85190bf1e4a07e4735847313da2a8c221839108a2134c75e80bf03de251c79641f983f23ca210ac2c1209204643e082bf217e11c48d583d90a1235f47928f290cf22c148f441f98a563cb40ebc6350371034e0b6806f017a10ec0698471221e176c08c87c11c1606344a582291971034e01981d703f200e4562864320c21ecc1df8d531cfa39e40698e7483f304643eb82bf214600cc7078e0b1c0e18d40dc8de108e607bc6f741d79c1a00e483087b31cf5074e7b982e71d9906e601f842d044105b60b68f1d1e6603240c9c193221e37fa0c9c0331d7e0b0482491d51e7905ee0fc811a82db05b479182c1209214d475e8f2d0146430401b8d7d03c63c920b6c0451d8a05b42308e0482db00cc1428f60808b00cc067910f058206fc82482c71bde383c05182e7008a00dc3524045819e443c705812f09a60f04703404182da01047a88f3100de0bb2020c16d0066010479b8ebf008a3cf2020c16d006601040bd8f451d923db40c980331eda0b9c01c82691c11064e8308e7708e619820bdc16d006605ec76080451e9505ee0b685a5006605ec70783191ecd05ee2d7803703ee0edc0b382e7069101060b680411e623d3406782ed1ea101060b680411e5e3d040c9817b1c0101e61e7846500f21422020c16d03723b147ad8f3303a638140eb8005006e3614204804118b9075e70290611eb239cc0a8826283a7118479941b982da06e475f80331e7a011479b41b9a1ae1194867850d076211ac0eb4193819e443a0c6c339057905b60b68f20831710bc5c7416d82da00e48e1800682db05b46fe417d942208bc3a3416d9e3e3c9c1ef81fb06063c920aec0170d6e0a744ab8a9e82af07748a640e783ba039a0aac1df041a414c72541218fa202aa083c1bf09ca42d40d387ae81570e84000914901560e2a073c00d15d20b6a070c1f50891006e00d802881571504257856b005901560ee83c2807707740e9402d898a158c0dc401b80763cc401d801b1eee00547e080e1229211ac07a401b80760e841c58f3100de001c00d83c7010e055c0d0401b80763cc400d802d074a3a2c7dc806f000e0e841c583d9071a11ac7128297001a369402a846911ea11ec7dd402d800200b201dc10701c200ec1d087ef00de452415f81bf20a611ac85190b503de039c00a80aa820f0fa41b98f2081370e84000838d071601bc2a080c5000e1284043807b034a041c04d403b81c20e841c6838b00de11ac003803b245201562a083a108320dec20583d500aa249423d41138f3a0af207ac48f03dd039e84b8f5081c300047db8f4d1ffe24cc7fd40d983da08540828c7c80030574174800081573d5c80a88dd1b9500c60d98ca0800300c4067800120a6063412680ab219e091446440d383c60c4a02fc1e302cd011e8ff8047071d00c6018805f01a610ec2cc800106fa01fc0b640d380be00c403f8fbf01a600c4000807f00be3ddc201827d023206fc3e090af0241017e018817d01b20004207846b00fe10ec1be805f02a90366073817d04ea036407040e7806205f406c8001081e11ac13a82a703161114170846681c30aa40c582e11e35036606c803080bf09dc15382e1092900c6069805f054a038407382f71eee03d47488fcf1dce3f447e6827d0c020b9c0188aa9034e06cc16782811a1d03d607a83711d1503d677480451fa5039e02f80d301ce3dec00a8f3681cf017c06980e7002a39b4069805f01ce00541b88f3a81cf03847bb405f82fa034c073805f01ea3adc165902a81eb1d2c0c9405f82fa039c06980151ed61d2c112861101ea2f2c02f8f1481eb005430890810e3e1afc07a805f1ed1039e070817d03ee044c12880e704c239a2128cc2b0051044e0708015005240e4089417d81a605f472d8e8705c2086c735417d81a609440be8edd1f4a0b8410d8f2a84a30934122c25104b9089617f8e64837b0b841c3419383160a9c1708f1682fb09e40de818b1dbd039e81c906b1e35034e00080d3049a005c064905322ca256410082070996146a042c6530e890116173828a802f1adc872400181c2005c00082e91c8e380c70a81ad037e42bc8cc82451bcd000600b800105d2391a000c0171c8a09146f380011c8603647248309092e3892000c601002e09146f380e71c92021415c81a7000211ac0228e24802f03840be8017066105fe235916682fb03840bf82e9002e08947df80cf035a10a480782331a4605f40c9422585d20914752835f2025005e0bf8191048a005c148417f82fe063411283151e4108960bf8225031b14cc0c687630db9089616c822502fd0b660bf80cf05b105fe0bf832501c20cc61748f54864b03840bf80e7048a3d5c79884971ce105fe070817f05d23efc8098431049a348a0bfc32501c30634070838d071e0fd40bf4325819200a419282e706623ddc10d8f8e86630b9c24e82cd1f790c9601482d91f820dcc7c942d983e20df4005800d049a0b6218bd1ff24f2198a18ac0cf0a6e01142688f5508d609ac1f08f528613033c29b804509a2391c235826b07c2391217cc3e120290b36223812a859709d40c541cb83f6072a159c1dd037e42d405142af9ce20054740429b9eaa12cc79041cd9c2a0734701429786aa2bd41574081a4e202040d142919d02)) (q (ReplayFast.packedGroup 6 0x2bac1058e710072142c08e8bf30b69020e037808281131fac0e840838106443c7988491078d021e8298dc71b9211c44a54083a21e08aa026c4710f21005e03780168093082c51683fd1326265c0844017802e443c01480490106414c0264083a0a612446ea404d85663702024c017221e3d32023c3731d81005e00b8049221e1074041905305fa013404d820705260a34043802909b630b402382e7088e30b40308065034222bc933835b046a0bd41738ad1152e29644718acb03ba077c2ce80a0810f09ac80b8ea708ea0be2041c0170092443c616825d1ea1012600b910f009200a40418aeb034e28b414982fd20a6021c0448db3001a077417385688113136c3418dc901123a92043c08707de36fa044c00d166d021e6488dca8107414c04184db05fa0b9c13d82fd05ce1a0c6e48085882600ea041c4911b950126887841d002e0bf49298049145a0a4c251802905fa3cfc5168293041627ac304827708e62bf47aa86011ea5012601c8f3e802f005c024910f083a0214014801b20a60bdc04182e70036249c6d28d0b03ba0dfa041c02904fa0afc8518b1309560b9426d86d70276141c09f813d0a6205c4235838f185a01940038089174e021c03d8061115e096486588e3159608640ab8671084a2b52024c085002e443c20e90530216443c01484db145a09ac105859905ee0b9c54b80491f523694041800d04f1012617384db00ca064415f8249157a012436b90a30656076c0ec813b162607fc28387188217005c8879053010a00a41f4810b01070b9c26d8fa91b4a003401d8007166e1c4c74590a306860a740f780830679042e17384db1f523efc9058fba810b443c04240ef801a07745748abc810b08ac7e04017810a443c20e925305ee30b40148f5724ca04548839213021605a44dd801b1e6239c413e890f01de005c48941159eae011c5688f550ca63d42042c289010a484c08a8a2d17b63f0c13592531e7e3cc455d8e70822b00e48878f3e810b0bdc1449265221e10749298085145a00a413582751e7d021601c8f2f1e8a3d243298781010a2b4423585e50cca0a6408a4289a21e3d5a142c0391e810a0601c8f44810b166401c8f4b1e9239bc585808484fb07bc550875d04d641243bf81a484f73f641788fdc84f3169c1eb8fbe84ef39f43418e7a84eb3cc47ab8f5508e22a82103c1a3034a49c40e4820706b22d54236411f823e0af2137cfc71a1e06dc27242699cfa378472c8e7b05ce07ec26d91f284c70a4c0408ad684bb0bf48878f571eaa00a492982e70ca61a1c55b81f315ae39c2128c0cd043d018603087c4849b0dcc66c42459b06078c7a7422f992e3c92114c1f30d1d08960048d8284430a744dc834283af493452b86dc831f0a4c336906308d6088204bc3731bdd00e604b80391ea1025e0eb82250072025c1be80051ea614dc7aa8c7b057a42fc3dd85931ce211dc31b83e123d209ac2d0818f20c5089601c80971e610886168861c843f124c227414f829e11ac336421581821c5455741f9887a33e20ebc09700723cc406381d682fb0f7c0be41d79e9a3cc41be800505fa3d547a9872502bd06761ef81fb06c9025e04b80391e42064e2668028812f00e411540458826325a01cc0970072011479b83731d91056e1b98d66812f056c01c809706e63b1a04bc15b0b9e0af43d185a50b7a025c35283751bdd063689486a482b7011479a815b03c60bec6bf415b878616946ff40d3858a18d48d0403986fa001401c8f2700663db40df82e3216a0e1c85e8e772372382201cc0391e4a0b043ea85bd012e16946fe403980660df400280d31ece0c640ce8e0f04ea00e484c8e7c81a70df400282e3051501e61be8004808b09041be8045000901d625c80a2808b011406382fd018e443c03a807917f63b247b48f6b0c0231ec238868311821d2408c90a30886115422983930f82135c3db407980ea034c0ad8471057e04641608079217e1e34824816d1c1644a40a986a5163505b61ef91aa82b7383461f8f6481a70b0482480d30dbe052e3418dee81a73b348f68e0c80eb3d6c7628e05058231ec1ef81fb21b642fc1c2807523ce11ac0a7866d1ce5025e1ef8bfc80f312dc8878e0e808b033c0208465219e164c2868239028e139c93587f10949010601b80788027117437640058082001479f8f2f1e3e00cc7a580451e82025c037854f057e04643bd90a30fae004c7a38f430c6a110c30f861b08d60b4432882550bea09642ff85d4802706fc85782c1209201bc26980130d1a380204bcf1f1e5e01147a48f411e5e43847a380971cde2c2c144409780663d2c15f90a30a9e1de45f48be51d822c4c26d81ef08a2114c22a846b08de025c676910f225204943448aaf0f7e051c147814b24b1025e0df90af0366451c20383b9235e09ec13785e30732087c1d682d50e7d01160228f1e800b01040028f3101a63d347908f31012e3d548b78f4f1e9a04643eb82bf214642fc0df8bed17e216647a9815b1ce211cc5ec89ed1546110c20a839508aa149c3bb8759058e0f920adcf530a56075c7ab40979e4206343a48cef072245bc04b8f531ce209f40af40d3857e42fc0698f5508ca433c286853908d60e0c1c2839107b20dec0ad851109e5034e79082bf217e033c0c68cef1ea61194286846b07060f841c8827d012e39c2002c16d01a6) (ReplayFast.packedGroup 6 0x3ec0a880288157173c64e8cb3193e09cc658409781560e848a480b90b5d01f68ae80ed167201bc268828321ea164c03f83a102b212bc1ad82eb0ac613bc03e406d81560e848a485cf096100b60378300804f1fc4004401f8012098c56b8293128a029c13880c08013009c04b8f31004e025c004801f0072011c79e8f350b9e039c6bf4009804e025c79880bb012e009c0168f3d1e66007c6ff85cf1afe00246758ebf24ca01b416e8f3b1cda2f44110402d8176009c04b8f33003e00e479c86111bfe2f842cc837d0b9e35fc0048ceb005a31ec79d813b857a048685f87bb037502961e785090f42008204bc0a5004e025a08ac65b02421132077c2e10276488412340a5804e029407740e7a4ca0112052c01f004e039c11580a5003e009c1be8039005a18442cc82bf057a42fc3dd83731d8a2ea476581bb1d9900b62e7802c81df0dcc2448ece81cf00e4023822a80db11c40df9059179e42d40368368814b029405d85cf082e00a2052c1f1004e056c1268027814a009c07740a5804e02ec0f6800d1a7200341094027814a009c08a801f01ce23dc014837d044a3f047dc80e985ce108a073c0a5022a02ec0068da51b5214d432b8422814b009c08a80bb001a007c0b885cf1f6e00a415f82bd217e428c3dd80e70cee3f04221868308e63efc0528e8a81cf309c7db837d0c2203a42cc8fbd0376039c7df41bb88e21d24460815f235647a41ca839308aa0f7419440e986fa2a3c07441719b4e35ac0b88db10cae0b741db86831aae07cc1a18dae82e306ec6d3837d05820afc82490bf046236ac0b88dad1b5236bc88c8af502bd08c66b5817d02da355c90c82211b5d089686b8465219e12a40e28a51034313a4028c051094904ce23981ee822b129c05d81150a6a04ca08ac115017604ce2e7800d0cae04ca08ac0bb004e007c0d0800d001e44a4469837d005a077c1e181151ae9079e01b83cb07760ef41fd81e684270d8c46941a18176003400f806f0c2244a40d0859904260dcc6bc421382320af41b9909f0f8241346b88b3b1aee48348bc91ab08e2180422a845307260f743db41a18426377c0d08dda8427084c099847105c235c2109c133096e0b846ba410f88e611c475240e99f7223d47dd402d8cb605c430a85630ad60ea4016915701d2043a103c1dd0b2107b62e7822a83973fec7fe81a187be23d20b8c487246a155c24f8541223d0576750816d1d4904ae66b81e1196504864a3851922ad009e01380bb0016249c2e78d0a823b0b9c26d84368177319c00f4061872e126a013c3e903e2002c006801f0052009c64f8061093a33a2030c5350a122fcc6704047801e0862013ccc703c2327a00fc061003e009c79784891e95009e013801f1e62018400f80271e7a37fc03f8f3703963afa013c489004e007c03085cf1ead009e02380270035011e244801f00c2363c1b78cfa803f007c0238fa901760324894801f008e018409040bb803e011c7d4801f008e3eac08e8061003e0ebc030801f008e3ed405d800d0b9e368a05dcee11c4622ac744921703c204946d181ed017631f208ecd0905be1be408e41219b460ebc042411d961e3eb2083c4cf075503be71285cf1a7e00340838e28804f0e840908533229210441e6802680c301840238f2f1e6205c467585cf06de35fa030c01f008e3ea400f80471c463eb40ef83c31f5e10340308ad900de07cc894839d1b45018616081bf20921bec88c81f30342256c0f081a70fc2368a00fc047003e01fc7dc807f0036047200fc047003e389471480ef03be38bc7158e2d00c218042de826d025608c419b8213045a2a2a00fc047003e006c7dd8d0b040e3ee2077c06f02e2173c487816302ba02040f686b8803f011c160904902e2173c493801f219a09ba073c65b090e06644eb855722ae28641a68c06808f08ac03780e701de011a082c1050345086627684c881df039c894800701de0874779800d03ba0ab2077c0ef12660c7400688d281df0b840778dba840f0b7c0fd81df16ad039e07382071c06006c01482e11982106c722420781ce025c073807f02e2173c0e1808104d61a9456e8abd05c237ea073c0e7045508060ef83c281cf05c403f85cf010209ac0f880e7049a056e004815a81cf002c0738d3305b632ba073c1fb15260b8467280e7193d020604081a483ff33cc0048d8683b30894677417181b6006a082d271020a07220abc2e7005104564998ddc816307740ef8d5e81370fdc18580b122f50126024910e810f414c469401780de005c08a809b0fe2021c340801b1f72047618d8d0a8137021c340801720a6026c08a811d02aa0c041e88dc282ab00340058ca8823b021c34089271f72041c6d2401780de04540438681002e1fc47984017802e021c34081151e62134414190f50a1602341008f5502563d4a08ac0870d0208aa084c00d0016329a050c00d001632aa043c0a10106021c575806f221e3d340d3806520a60554271800d0016000c65540a18106031c0438083050a414c08483d11b99021e08a80870106028488781091fad021e0438115818e020a085c50b02b1021e04180a1221e021a084c1df037e108c37d90b505a2074412a81f304b22bbc04a408782321f04345800d07d60bf421182d104ae09ac04340a1810602842308f3e8143005c0418039001e443c516828d0b26))) (q (q (ReplayFast.packedGroup 6 0x14c0468226814b39047218e491c8a077c2de80d2811b0024029805101d601d403ec0cf00023904180800d0016350c6608465219e001c0d0850c80eb014400480530002030c02080558d4a0b04162904920fa00ec69c80a31a9d00ee006803a80a30024029853700a100ee0ee816b0075014603a800900a6014402a807d044e01f42b6808502fe3a947518341199d01f62b680cf008e0b04824807d08d6143436e835d09ce1f2405881d10a7e07cc53c88e880fb0afc85f807d001a002c1c280ab0246327203ec2bf060242fc5c782c90156334a03ac05100aa002402980750052089c042817f00f9021606780e680fb0544633800b0242348c210826b029d01d60048053019e01d41e880aa80eb0024029805100aa011c067807520c60b0c17a835106a608240cf40758012014c02a8051008e01d41338283051a15b4046820308ca143411c80b310aa05342d98037079e26ca03ac00900a6014402a804722a223bc14682f5061e41da02ec0010dba1dac0eb40518012014c29b805500ba0024029805100ea15b47504075822605fc0fd928b0e8e412488c8e9e80bb0024029805100aa030c02e856d1d72399417384231d6101764e5818f0002010405883c280a30024029853700a600240bf805d00a60024113805500ba00a403a80eb00a6002403e800b019e061c0008d1f000e433c2748051115101f60678301200901d61ef81fb143e4a2a02ec0550012014c0bf80cf0002030c02e8075008235d4786800d060101d60678001008201d4006800b0007000c6574075860240a403a8dd680bb0f7c0fd928b0e8e436c82491e722323c440ce8f1280ab0024029856d0002015402e8e9280db033c1e8405d8ada000474b80cf00fa0c0202ac00900a6015402e800100da00a47ef80e91fad01b62b680cf000201f403683011ddd01b62b6806d00fb033c006807d00020294084406d819e00041808ff105ce0e2404284d311a600dc097405d80ae033c0008fd70636042a02bc0cf0431015602b800900a6000402a85931d25015602980010082017474c80551ab101762b6800880af002402980cf0002017402b806d1fba247c14a833508ca49a4286406d8012014c067806d001a0bf400080411b7901b603680cf00020bf477a40578012014c02e800100ae3f647ef85db062e272c014815105ce029a02bc5db062e033c00089cb026e003402b815102720b9c08780a783f6194c4cf89c3014e438a09cc001008236fa09bc00100da3bc402081fb073a35b2036c0cf00020ac4180871300da077419980a31fed01b6000806d021f01046dc406d85621c4c8f68ff080bb033c02e82fd0002030c7ee405d8002176c0618fd90786077c7eb4057a25235b2029c05703e201b40298e3f00121fc402b81f100da014c02e800d0012043c0768143005206fc15f86d9216a42fc80090031d3a316c17380a302a20d1c31b813d026e076c1ca839307ba13543ba410f8396014e00480530fe20024723829f02ea3912029c0090fe2002402e80530b3204e40a18029057e0af408790bf21461eec0f78c69202e06ec80a413981da0022029c0090fe201740048053028600a415f810f214607bc25b901080a701741be8217001a002400180c7028642dc28590f5094600a40b285ef057e043c85f805302a20572036c05703e2017400680ab00110176005806d1a3601b4004800b014207846688cc319c2054401b83cf02b234a43e487f10a12065402e8d2d07b2134c09f86370da204e20acc00b1a4e0f7c151406d801601b466081c3001607843e38cb6829f002c68e80fd02570b44211412180163482036c02700da04ac00581211a46002c6928683005104862cc86111a460afc15e8b2902423482095c06d001600340a781591a6a04ac2398ce705ce480a0acc47108b20afc01b90a3196a07bc64f414f8b3218440a78cb30f8e04aa0a7c459057e0af401b90bf0f762c5c0dd8cb080db002c006814f001601b4691414f829e04ac23884b7195e078466a414f8f8e32bc0be8c9e80eb077403a411383f60f7c56982d1176e053c30e410580120a4c065810481eb0f3c3f1406d88e212dc03b8d1e80af07c403680090fe20034004824100ae45f46da91291fa9015e005800d001203d402b81131a2238cc7ef80c70286001c15f8e93043a481436b816e822701bc085c0e71a21015e00480f50216015c0a19205057e3a4c85192110885015e00480f51c66002408980f50216085c0638143000e142c87a84a3005205942f78e9302a24844029c97d13a6060c0c289891346014c132805714162662089c0f5001a36ca085c00b1a2103d600680ab0016042468c83cf03c2065466684d304fd03b603780e7a1ea1344141810a815701bc03ed129000501b60f8800b001a00243f8809700da326c2e78cc080db00243f8809703e2002c036807d015634b46978ce105ce0b34695407d801201fc3f88097001601f468d40978b26025a055c07f00121fc400580ab199e02ee56b80cb0526080c0d181c90d6e2d5414387ab0fba093a055c00b1a46349423a80f5005101f6004807f0fe2002c03e8593053e09ac05d807f0016348a036c1f100121fc400580ab003e01b40408cd11a52028413581fb0b9e044c01440ab83e200243f8801f00da0204135800d001602ac69180bb999e02e623a81190d82) (ReplayFast.packedGroup 6 0x1f43f780810e2e164484e4081858a41f46428dc480fb031c0c3404f80be013a03ac119213e103c014846b03de402a027c2bf009e4952038c07100e70fb40d683ef1a8d01c6162907d03be13e457b837680bf031c829805700e2001c02f83a122ba06ac1c5407180ae031c8298233017a330202fc3ed0149015e00c85a500ae3d3a02ec0a31be5015e00c85a5003200a492980671eae0b9c12284371ea50156000900280a30284057404f82aa0762020c0010081011e00081d6807b000493b4027802e3c8a00fc0830011005e00b80088033006401e80191c1e06fc85a80191c06006400f8e05019237bc0c680a2803f00640048dfd004e00647058e0f003e37fc171801902320354220401f803e00241208004803f007c00c803d801237f4013c0330399007e00c8e0f001237f400f8e09058241244768dee803f006403f8e028033006400f80091e46011c00c801f1ec2007c00c8009004e3c8a00fc03d0012007c78f8f2100fe3c9c0fd81bf0b9e42d46be86791e4900f600f804f00ae00f2027c03d0066013c7a8807303263cc2027c03d006607d4004802900e63cc48f58f550872066c157403d807a3d5c0fa8157076d00f601e85cf00fe013c7b68f6700be363a027c1bf216a013c03f8f6302ce23b41a4404f8232427c02783a100de001c193845116260a82027c1bf216a07d433c8031009d00f6040803d01c23db40fe8050807b007c02e807f01c23d2a00fc01f0032002401e8f23008f00cc7a6403d86fa00240028009007a3ca400f80471e562f7401c86110b320152023c03d001200e400f8f211d7a0b8403a82a9035235f201ec00900f2011c00f81f5007a00cc5f68bf10d160edc02782d305ae06cc0d781b10d25011e00f80331b0600cc0938f4e803f007c00c8009008e3c8c0708f60808f007c0048071003e0024023807d0ee635f203ecf2d05c601d60df90b5045d011e3b9801f037e42d40708d8f02023d9a013c1f500e9007e1be80808033000400c801f00123c7c0008056803f00640008f4b1e8e002478f843b03ea009c7a48f43008e3cbc04982e320aa007c38880cd043e1f5c2698964808f000400c8009008e3c7a00cc07d0a6a00e403e8019001e010c15f90bf08ca433c52883b108d60166586837a8087010c081856b0792046a021c45d06f2046a00cc059001200647928f2d1e52010c8cd83c081030024002407d807200040048059053601c40cc846b00de124c23f811502f200a407f8f211ce2054411440719e4201760708f5680b30024000800480af00cc79f4027819200042f58026808f033c023405389da0452028c2611d9d011e0fa8449004f06fc1638f2e803307d425984491ee5002600480270fe20062013c0090a6e009c02880090002380401c80cf008e08647014047804e01446f780011c0238340048e070ada378470782e7008e17c40228397015632e2023c02700a2380a013c047004e0062023c0510012000402380391e8a433c2c9843b003e000426981fb1d8210047a584ed1e7d011e004856d08760144029801f1cea396473880471cfa39e41738045078203d46a94053801214dc067800100a2014c7a18ec102a2015c10c8f4b1e8e0b9c31a919b0fb1015e0008f3e80a70024067805100a608640428f5500ae33ba029c56d058241240298f731d9a074c7b28f6f06d201641e04053857e42fc08c86c1019e11dc02984571d9501660f984d300b9014e31b8c6b07b209ac12b82c324fe186417a401f9ce60004737401980a2007c7018051003e381470680190b3213fc23880530296383a029c0510012166427f80ed031632e200fc05100a63d7c00f8f410032002402c8f6100e239cc14981a503e601d61db82e71d8901c60288ec500a23d0423b800900b23d847ae82e7090a0f8202cc59301da39cc6788057857a11dc0ea405380a2014c7aa805300a23b3400f8f490032002402b8f7303a60b7473d82930b9e06940f9814303f20e6a02bcf490b2603b473d8cf9057e22c41554053803e0064028800900a6015c038800900a2050c02c40718012014400c801f00a6015c03880bb1ce101c6028805903c2041202cce6f1cb21a0c73e40578b3218442c98e791cde2e1402ac13b18f5014e00f8051116206fc36280eb00a2002414f826b01f611143009246803f006400f805100fe3d3200fc051003201fc7aa8009003201fc02880c7003e164c738401f80fe134413580b88033002402880190072380404b8e030b9e070c0f8401980a2002400f80970031007e01c8ec11e8a07ec7a38039018e3d2416283b70ef60b4417381531e95006602880190052007c040816304d601541c7838d17ae2c0404c839f01e6014c738805724863daa02bc0a905a20b9c11e8f5680ab11ac029c2051ce1006602885cf003233641b78d66803300240408283051a007c0b185cf00a201641c7838d07b20fd4096866b00a6031c003851b07660cbc31880191cee09a4739401980aa3dac0e981f90031014e1c6826b00a60a0c096828d00ad0166235808104d6007c028805301022bcc004828d02c6015e2e7806f13de092c28d405588ea05446c2807119e1014e10280591cf5014600480530a6e015c0048053044e00240298051019e44a402a40578012014c03a856d00a2015c03e407580a201d404680090b26379a046c0750012)) (q (ReplayFast.packedGroup 6 0x3469e4063865a032c12c831f00c50196709802580ca009404f8cba804b38542e78d3d037e1bec00c80250fc23862032ce150b9e34f40df86fb0a6600641fa83671c3204d40f28afb1975015e70f804b0bb63854003c0071c3e01fc70d806519760b143bc8e190b7a46bc012c1b70031001e70f8e13000e32ec01080771c2d001e0108e171c3e384c63d815f217e09ac0038e1300420e441d482150049001e0108e171c26387c0af826b1c32001c45b8e1101fa04ac00c40078042378c8f88057000d01960108e1707423854299813506ce114484683211bc5018e8948d3c80b300140048020809700240028e1c8043032400c80211c4238740008e131c32077c232844b057a0c4c235904d077e0162018c0cd09da012c0a08a030472027422e808b00610076066801d089d008600480c903e20064010800d1a7a0c8c70a404980920022009c0cd06161204009844a80b711c482687bb235645e48f4894b07b60e541944057824a015c07c8707022100d62768001089e050425f84a50ab20bba012ce1f068e378a00dc0250036018c012801b03be016c005806700ca0ffc1998df08037173c00d4025806a0094031c23f1a05009601a802503e2077c0058d05037e43cc85a90cd1975016e1b18cda804b00d40128f8319fa077c005805a804b00d403180c911ee433c23284d3037e0094014406587fe3b62031c23f1a02332c5ec83d90a1233fa02dc3ff1da100d601a90f303c2018a01ac05b006a38641b18df0806b00d4829405b80b63e141008f8280b7016c03288f700c5016e02d8f971d0a1f1c7c6405b87be0afc0fd90bf023e16f402d401d89d20072031c1bf216a3e2c7c68131223101468668f84806b00d4334834f06a20d4c0284035806a083c1a7835100a307a40e0806300a100d601a822d011e02b4031c0d117ed017e3d98e8680bb097c7c7405b9d0628447ca4055879e00dc0bd404380de010a028c03500b5013e31a804e808b0b9c022404f856a0b12025c4ed04a100ce24680b722f5008e2ad8539004500c68ab854305e500ae86784e907ee1194528853501920004829804b018a026c02840258db21c9c0774005800a005400c8025005601bc8298033002a06fc85a806f00323cc47a78d83048a011433c816705a207cc7a882570fde0e8415d402b800a00cc0148033002a0064170806f20a6360c0228f4e804b00940028033002a3cfa012c005002a00940c88078804b00940338005006600a40158033002a046483890811ea900ae00280150072009403781f1057a065c0d38031000e00ac0198191037a0aba015c125175a00ac03d855e806307fc01882e1008900960028021802a0062002c04f019201748298021009e09040008191000a009401482c12092081c051805480bb013c2328021249a1434012805d00be14e41a284f280bf0064027802108ca1434235800107220af4826838300be01d202ec0250312013a012c04f08ca0084286924d0a72032411c88f7028e0094935805d067d0096010804f0322090400080050472119492680c9028e49ac19f807300e1008602780c90042414c0278021060e00944548465000206d4031848d0902433c46484f324fa0dea028c37b0d2e1b1c4af40258042013c183806b009e119401083070192414c000844b219e11ac24588c909e60dec28a839101c6009436d81eb05ee0ebc40c88b50d450086027802100a215942ae84f3219d01460288021009e006423280c900fa038c03881490102112c867848d09e502060da80638002433c36588a880a30084027801908ca01441d384fd038a13640784051809e008445480010312014423280c908fe122c86786e501be0dec28a846301c605844d2802500c501ae454800100a3071436590ce8043013c00c8465000208e4035808101060f241bd88a900420e4423585090db60142041c23908ca032403e818101ca051c1b089a5006e0f3c8cb407d88ca000408388a900fa0dea040c23908ca032446f8103219e02cc2b5912904b6051a035c04f00321194064800100e6040c45485cf057a4134040805180d60142040c46b047211940648383070a0e441ec837b0a120c3203ec45b219d01ce1d383c906f5017620283a280af234407c80c080ab13646e5404f80ae013c02e806f00e5013e03e805d00ae013c0df86fb09f2077c08686950846090c2d28e26809f015c027805d00fa0152035c1bf0df613e40ef84d9021a1a5421182431a7d015627c80550b4a06fc37d84f903be01ac26c86951a96097c69f406b806e07843d9806a80ab169402a407d80ba015c063805f00e7443c894807280eb0fb471b406b9bca37b40b98dea80bb015c035805d201612747dc405d83be0b140df84f920fa42bc85a90890d2a1364211824300ea0174718407580ce195a035c05700be031c26c83ed010e390202fc1df058a41f40df90af08460b44844869504d6096491f40559c76388c0b98e3c80a33eb471b8ff10bd63fba027c057009e173c2d280db00e1013e02b804f1ff6015420981df014600a2027c04f0036015c02f80510d4201d4145900480a30fb411f805080bf0b1483e801b03be2bdc2b94051998a127465e404f80be015c027820d00a20e8403587ef058a059c83e8c851b9d01ae16284c720fa0372028c06b00a2138a027c05f00ae013c1d081bf216a) (q (ReplayFast.packedGroup 6 0x124400085cf1b31000600885cf0b4a001c000800900fe077c1609049219a12446cd4001802600040f0801080030df4006806506fa003401680011b2e0df400680130022077c00583572372328c00782d1025203f40ba8d9e802700440078013002a12442e78d54802b06fc37d82c10f060afc85190bf03be2f6445d847313da0f6422184d301ae0ed2009c00106fa00342e780651b2d003600a80110012004c0f8800d1b2200dc0f087b31cfd005600885cf00bd004e0008f791f2a0d8c76a40098002001400b800919fa08fc000803e801300140008009002e0042004c001002e3c7c0008ed10b4a001c7c0800f03e200346c983cf1f062a9c0df81df001242d402281e700a100260ef811c8007005c000c005002a00240f8800b001a000c0008d990026340a00ac0030002005400c804500a6004200cc003002a00240f8800d0002108c00882e7008600dc6b440158012077c0f8800d0006000400a8045037e108c37d82e7002200e402a8d68802b000c00880310069004e02a80108013006400280250007007c29f828d000215b429b805d00920024575820b002600f4048823b0006446c2db88550cce14f488840138002002429f856d050603b403383f70a16013c0a684650095000e2b2855d09e6011a000c013000a000c000801b002a3e14140803300ca36e200ac01b002a004c0028001000616f400e80290046077c0db80d319fa011401683c3001a01646c984a90055007600080030066206400a81a7037e42d4044401b8026001400080031f063d0c019806d1b6d00560028001000600547c18f4300660fbc6db4015802600140008003002a3e14140803300d100560028001058a06fc83e90b5002a003c7a38033007636ea00ac5bd058a1de42c1879b20fa000400d8015004614dc7a4401583be073c04a40138002000c0098feb037e42bc00a8f8303ee47f47a1401580060004009801d1f59004e000800300263ebc01381c7000a3e12009c0010006007c010802f0082004c00780151ff10106001802280270b0482482c520fa00041b181df0026433402d402f804200140118173005100760e380268007000c0048003003a00bc29b85a5044d00be00f8002803b000c00f800300ce14dc017804d24da0a7c4708b5b056e2b1c83b4003800a00440018005060e007201ccafb19b5007601c80070582412486680410039000e01c800300c20b0482482c520fa001403580570076366c020c041002101ae1b18ed880c300147ce40038072007c0198537058a0b0483e8779209200ec6ef8ddd00c2000a032c00d0059015e0028f7a807b00f402b404f809e4392019c0670011009e0138241003d009e00280270066017c031c5a50031017e00e805f092235a202fc723001d00ce2e78027804e00441888386804f0014120801f0066003c01389331cb5008e21d8005004500860008020807b0004365803c80bb1a640b4403580de00d2029c06f00a5016e037817680af01bc2b7404f80de49aa026c06f21e9012e03780e2808b00442e78da103e20034796403f802e3c7a019c01f1cd5009e00f8e828047009c0008f1e804300147ba400f9e52003c7c380211f4601fc008400f9db6003c7be83631f3d003e008800f00463e62007c0331f4a00440078f9f0602108c00682d11b3a00fc01b805e806701147be80331f323e7c15e87bb057e428c76d868308463e9c168804d00de307a022cf9f037e42d40ef804480673e7c0df90b503be00cc7be8045977e3b6a019cedb1f3e06fc85a81df0146108c7d382d10d5e18bc276801080433ca4010823f1a0d008600885990b4a173c00382111f3e00840f580b503f60f8a014c023002100961838010804714d447b8fa71f3e36740228eda804336740f18f9e803b077c35a40119f1e00447bb8f210622086a009c25f093100467c580131f123c8415f90a3004200740088f930742452423584230c9a110c168845109a602fc317401380263e2a008cf8f00463e447908f891efe30446078011058206fc15f87830d8a42fc85180251d022a8c2398bd913da110c22884fb08a610541c8852706f61cf43bb8f8b077e17ec3ac801d03be298407b83e502a20d2a012cf21007e0b442118f8a8047008c6ca8f7f004a319a011c0c720a6001c7c48f7f08e23e3c60782bf057a42fc851838502da0f747c5801d00b6193427d8442803b004c7c78611249e0072010ccff047e3c8200ec02905ce10dc0ef8f2080270074067801300023dfc23290cf14a2089c011846b046d00760098f931eee3c8402e83c4802700840f880131d0200047bf806f1e42002c67f905308ca433c254800714a200a426984e902a2129463d81450dae3432009d1911e42002c67f812507ee1f9c00e8013074e00ca010cd95004200960068f20804300046338f7e803710cc8d740079c2a008470b801b1c4204643eb909f0a9e41f40128e130096001c70f806f1c32006431a804f08a2015c45f8cbb00c6378c0dc812522520362031c0211c2e006c7108119213e04cc6f840578fae1b04709804b0042385c12c825f01ca384408b81b904a6378c1358304809f012c31a80211c2e2a8c0278de304be06e470840078bb6001c025401b8032006c2488d3c8037018c708801900ae012c00d825f086a088a031c05700ca008470b801900c6378c3d981f1006e) (ReplayFast.packedGroup 0 0xa000c00080050006018c00840018022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31448 : (runProg 6 (evenMask 217) (s31448,get4 s31448 0) p31448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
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
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h34 h37 h50 h51 h52 h53 h57 h66 h67 h74 h77 h85 h98 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u114 (R u113 (R u98 Z2551 98) 113) 114)
  have u118 := (R u114 (R u113 (R u98 Z2554 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2556 98) 113) 114)
  have u82 := (R u114 (R u113 (R u98 Z2558 98) 113) 114)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s31448 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4035,(R Z7801 u37 37),(R u1 Z7 1)⟩,⟨Z1180,Z5359,Z1180,Z1180⟩,⟨Z2021,(R Z6393 u82 82),Z2021,Z2021⟩,⟨(R u52 Z3054 52),(R Z7086 u82 82),(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨Z336,Z4615,Z336,Z336⟩,⟨Z1385,Z5496,Z1385,Z1385⟩,⟨Z2219,(R (R Z6680 u118 118) u122 122),Z2219,Z2219⟩,⟨Z3318,(R Z7324 u37 37),Z3318,Z3318⟩⟩,⟨⟨Z542,Z4936,Z542,Z542⟩,⟨(R u32 Z1522 32),Z5858,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2352 48),Z6811,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3501,(R (R Z7466 u37 37) u77 77),Z3501,Z3501⟩⟩,⟨⟨Z894,Z5208,Z894,Z894⟩,⟨(R (R Z1788 u3 3) u51 51),Z6168,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),(R Z6950 u82 82),(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩,⟨Z3763,Z7598,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4227,(R Z7827 u122 122),(R Z165 u3 3)⟩,⟨(R u32 Z1212 32),Z5416,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2047 48),Z6442,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7106,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z372,Z4719,Z372,Z372⟩,⟨Z1408,Z5624,Z1408,Z1408⟩,⟨Z2238,(R Z6717 u82 82),Z2238,Z2238⟩,⟨Z3337,(R Z7373 u37 37),Z3337,Z3337⟩⟩,⟨⟨Z590,Z5058,Z590,Z590⟩,⟨(R u32 Z1574 32),(R Z5970 u77 77),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2390 112),(R (R Z6860 u37 37) u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3557,(R (R Z7493 u37 37) u82 82),Z3557,Z3557⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5236,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u98 Z1848 98),(R Z6282 u122 122),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2807,Z6970,Z2807,Z2807⟩,⟨Z3817,(R Z7625 u118 118),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z259,Z4331,Z259,Z259⟩,⟨Z1254,Z5436,Z1254,Z1254⟩,⟨(R (R Z2108 u9 9) u57 57),Z6573,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3182,(R (R Z7147 u37 37) u118 118),Z3182,Z3182⟩⟩,⟨⟨Z404,Z4779,Z404,Z404⟩,⟨(R u96 Z1445 96),Z5706,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),(R Z6740 u37 37),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3427,(R (R Z7402 u77 77) u82 82),Z3427,Z3427⟩⟩,⟨⟨(R Z692 u10 10),Z5084,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1608 96),(R Z6046 u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2432 112),Z6892,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3620,(R Z7532 u82 82),Z3620,Z3620⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5266,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1944,(R (R Z6319 u37 37) u77 77),Z1944,Z1944⟩,⟨Z2864,(R Z7009 u37 37),Z2864,Z2864⟩,⟨Z3855,(R Z7711 u37 37),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4419,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1330 u10 10),Z5463,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u98 Z2167 98),(R Z6616 u37 37),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3255,(R Z7300 u77 77),Z3255,Z3255⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4848,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u21 Z1483 21),Z5785,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2326,(R Z6786 u77 77),Z2326,Z2326⟩,⟨Z3455,(R Z7435 u77 77),Z3455,Z3455⟩⟩,⟨⟨Z748,Z5144,Z748,Z748⟩,⟨(R u96 Z1652 96),(R Z6110 u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),Z6928,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3704,(R Z7551 u82 82),Z3704,Z3704⟩⟩,⟨⟨(R u21 Z1104 21),Z5304,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1998 u37 37),(R Z6357 u82 82),(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z3009,(R Z7054 u82 82),Z3009,Z3009⟩,⟨Z3875,(R Z7777 u118 118),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4067,(R (R Z7810 u37 37) u118 118),(R u1 Z36 1)⟩,⟨Z1192,Z5374,Z1192,Z1192⟩,⟨Z2026,(R Z6400 u82 82),Z2026,Z2026⟩,⟨(R (R Z3100 u116 116) u122 122),(R Z7091 u82 82),(R (R Z3100 u116 116) u122 122),(R (R Z3100 u116 116) u122 122)⟩⟩,⟨⟨Z346,Z4639,Z346,Z346⟩,⟨Z1395,Z5502,Z1395,Z1395⟩,⟨Z2226,(R Z6688 u118 118),Z2226,Z2226⟩,⟨Z3322,Z7344,Z3322,Z3322⟩⟩,⟨⟨Z550,Z4953,Z550,Z550⟩,⟨(R u32 Z1535 32),Z5869,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2362 48),Z6830,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3509,(R (R Z7471 u77 77) u122 122),Z3509,Z3509⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5216,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6244,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2748,(R Z6955 u82 82),Z2748,Z2748⟩,⟨Z3769,(R Z7605 u37 37),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z187,Z4251,(R Z7845 u118 118),Z187⟩,⟨(R u32 Z1219 32),Z5422,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2061 112),(R Z6503 u37 37),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7123 u118 118),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z379,Z4751,Z379,Z379⟩,⟨Z1412,Z5660,Z1412,Z1412⟩,⟨Z2242,(R Z6723 u37 37),Z2242,Z2242⟩,⟨Z3352,(R Z7378 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u74 Z605 74),Z5062,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1579 32),(R Z5997 u37 37),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2404 48),Z6865,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3564,(R (R Z7498 u82 82) u122 122),Z3564,Z3564⟩⟩,⟨⟨Z990,Z5248,Z990,Z990⟩,⟨(R u98 Z1859 98),(R (R Z6293 u77 77) u82 82),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2821,(R Z6987 u118 118),Z2821,Z2821⟩,⟨Z3824,(R Z7697 u37 37),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z267,Z4347,Z267,Z267⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5440,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6582 u118 118),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R Z3206 u118 118) u122 122),(R Z7151 u37 37),(R (R Z3206 u118 118) u122 122),(R (R Z3206 u118 118) u122 122)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4800,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1452 96),Z5738,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),(R Z6765 u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3434,(R (R Z7407 u77 77) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u74 Z715 74),Z5100,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1638 32),Z6066,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2436 112),Z6897,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3647,(R Z7537 u82 82),Z3647,Z3647⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5279,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u98 Z1951 98),(R (R Z6332 u77 77) u118 118),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2890 u118 118),(R Z7014 u37 37),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3860,(R (R Z7724 u118 118) u122 122),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z309,Z4503,Z309,Z309⟩,⟨(R (R Z1355 u82 82) u122 122),Z5470,(R (R Z1355 u82 82) u122 122),(R (R Z1355 u82 82) u122 122)⟩,⟨(R u98 (R u74 Z2180 74) 98),(R Z6625 u37 37),(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨Z3261,(R Z7305 u77 77),Z3261,Z3261⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4900,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1489,Z5794,Z1489,Z1489⟩,⟨Z2333,(R Z6792 u77 77),Z2333,Z2333⟩,⟨Z3462,(R Z7442 u77 77),Z3462,Z3462⟩⟩,⟨⟨(R Z773 u77 77),Z5152,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1656 96),Z6126,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),(R Z6933 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3716,(R (R Z7561 u82 82) u122 122),Z3716,Z3716⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5308,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2004,(R Z6367 u82 82),Z2004,Z2004⟩,⟨(R (R Z3023 u51 51) u57 57),Z7064,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3880,Z7781,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4123,(R Z7814 u37 37),Z141⟩,⟨(R Z1197 u85 85),Z5393,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2030,(R Z6419 u37 37),Z2030,Z2030⟩,⟨Z3105,Z7096,Z3105,Z3105⟩⟩,⟨⟨(R Z351 u67 67),Z4663,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1399,Z5506,Z1399,Z1399⟩,⟨Z2230,Z6696,Z2230,Z2230⟩,⟨Z3326,Z7349,Z3326,Z3326⟩⟩,⟨⟨(R Z562 u67 67),Z5001,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1549 96),(R Z5895 u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2376 112),(R Z6848 u37 37),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3522,(R (R Z7481 u77 77) u118 118),Z3522,Z3522⟩⟩,⟨⟨Z936,Z5220,Z936,Z936⟩,⟨Z1818,(R Z6262 u37 37),Z1818,Z1818⟩,⟨(R (R Z2755 u50 50) u53 53),Z6960,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3793,(R Z7610 u37 37),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4275,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1235 96),Z5428,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2070 112),(R Z6516 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7127,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z386,Z4760,Z386,Z386⟩,⟨(R u32 Z1420 32),Z5679,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2249 48),(R Z6728 u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3385,(R Z7388 u118 118),Z3385,Z3385⟩⟩,⟨⟨Z622,Z5067,Z622,Z622⟩,⟨(R u96 Z1600 96),(R Z6018 u122 122),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),(R (R Z6875 u118 118) u122 122),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3591,(R (R Z7514 u37 37) u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u52 Z998 52),Z5255,(R u52 Z998 52),(R u52 Z998 52)⟩,⟨Z1906,(R Z6300 u77 77),Z1906,Z1906⟩,⟨(R (R Z2834 u115 115) u117 117),Z6991,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3831,(R Z7702 u122 122),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z275,Z4363,Z275,Z275⟩,⟨(R (R Z1302 u81 81) u121 121),Z5453,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2136,(R Z6590 u122 122),Z2136,Z2136⟩,⟨Z3211,Z7156,Z3211,Z3211⟩⟩,⟨⟨(R u74 Z486 74),Z4807,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1466,Z5746,Z1466,Z1466⟩,⟨(R u112 Z2287 112),Z6772,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3443,(R Z7414 u77 77),Z3443,Z3443⟩⟩,⟨⟨Z735,Z5107,Z735,Z735⟩,⟨(R u96 Z1644 96),Z6076,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2459 48),(R Z6917 u77 77),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3672,(R (R Z7542 u37 37) u82 82),Z3672,Z3672⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5283,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1959,(R (R Z6338 u77 77) u122 122),Z1959,Z1959⟩,⟨Z2962,(R Z7019 u122 122),Z2962,Z2962⟩,⟨Z3866,Z7729,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4547,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1370,Z5480,Z1370,Z1370⟩,⟨Z2203,Z6638,Z2203,Z2203⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7312 u37 37) u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z522,Z4916,Z522,Z522⟩,⟨(R Z1514 u85 85),Z5813,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R Z2344 u77 77),(R Z6799 u82 82),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3488,(R Z7457 u77 77),Z3488,Z3488⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5183,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6142,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2484 112),(R Z6939 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3735,(R (R Z7565 u82 82) u122 122),Z3735,Z3735⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5314,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2010,(R (R Z6371 u37 37) u82 82),Z2010,Z2010⟩,⟨Z3035,(R Z7069 u77 77),Z3035,Z3035⟩,⟨Z3886,(R Z7790 u118 118),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4191,(R Z7823 u118 118),Z160⟩,⟨Z1201,Z5405,Z1201,Z1201⟩,⟨(R u48 Z2039 48),(R Z6432 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3121,(R Z7102 u118 118),Z3121,Z3121⟩⟩,⟨⟨Z357,Z4703,Z357,Z357⟩,⟨Z1403,Z5540,Z1403,Z1403⟩,⟨Z2234,Z6712,Z2234,Z2234⟩,⟨Z3332,Z7366,Z3332,Z3332⟩⟩,⟨⟨Z573,Z5046,Z573,Z573⟩,⟨(R u96 Z1559 96),Z5954,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2386 112),Z6854,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3540,(R (R Z7487 u77 77) u122 122),Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5229,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u52 Z1837 52),(R Z6274 u118 118),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2787,(R Z6966 u118 118),Z2787,Z2787⟩,⟨Z3800,(R Z7615 u122 122),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4307,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1242 96),Z5432,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),Z6528,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3167,Z7141,Z3167,Z3167⟩⟩,⟨⟨Z398,Z4769,Z398,Z398⟩,⟨(R u32 Z1431 32),Z5695,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2259 48),(R Z6734 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3395,Z7394,Z3395,Z3395⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5071,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),Z6040,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2428 112),(R Z6886 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3616,(R (R Z7519 u82 82) u122 122),Z3616,Z3616⟩⟩,⟨⟨Z1010,Z5262,Z1010,Z1010⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6314 u77 77),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R Z2839 u115 115) u117 117),Z7005,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3850,(R (R Z7707 u37 37) u118 118),Z3850,Z3850⟩⟩⟩,⟨⟨⟨Z282,Z4387,Z282,Z282⟩,⟨Z1307,Z5459,Z1307,Z1307⟩,⟨(R Z2159 u10 10),(R Z6602 u37 37),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3236,(R (R Z7293 u77 77) u82 82),Z3236,Z3236⟩⟩,⟨⟨(R u74 Z495 74),Z4811,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1478,Z5765,Z1478,Z1478⟩,⟨Z2311,(R (R Z6779 u77 77) u82 82),Z2311,Z2311⟩,⟨Z3449,(R Z7419 u77 77),Z3449,Z3449⟩⟩,⟨⟨Z739,Z5138,Z739,Z739⟩,⟨(R u96 Z1648 96),Z6094,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),Z6923,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3684,(R (R Z7547 u82 82) u118 118),Z3684,Z3684⟩⟩,⟨⟨(R u21 Z1096 21),Z5299,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1977,(R Z6346 u77 77),Z1977,Z1977⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7028 u118 118) u122 122),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3871,(R Z7772 u37 37),Z3871,Z3871⟩⟩⟩,⟨⟨⟨Z329,Z4579,Z329,Z329⟩,⟨Z1376,Z5487,Z1376,Z1376⟩,⟨Z2212,Z6648,Z2212,Z2212⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7317 u82 82) u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4931,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1518 u77 77) u85 85),Z5833,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨Z2348,(R Z6804 u82 82),Z2348,Z2348⟩,⟨Z3495,(R (R Z7461 u37 37) u77 77),Z3495,Z3495⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5189,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u114 (R u98 Z1755 98) 114),Z6156,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨(R u52 Z2645 52),(R Z6944 u77 77),(R u52 Z2645 52),(R u52 Z2645 52)⟩,⟨Z3759,Z7581,Z3759,Z3759⟩⟩,⟨⟨(R u21 Z1163 21),Z5325,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2016,(R (R Z6384 u82 82) u118 118),Z2016,Z2016⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7075 u77 77),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,⟨Z3991,(R Z7795 u122 122),Z3991,Z3991⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),Z4039,(R Z7802 u37 37),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17)⟩,⟨Z1181,Z5360,Z1181,Z1181⟩,⟨Z2022,(R Z6395 u82 82),Z2022,Z2022⟩,⟨(R u52 Z3066 52),(R (R Z7087 u37 37) u82 82),(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨Z340,Z4619,Z340,Z340⟩,⟨Z1388,Z5497,Z1388,Z1388⟩,⟨Z2223,(R Z6682 u118 118),Z2223,Z2223⟩,⟨Z3319,(R Z7327 u118 118),Z3319,Z3319⟩⟩,⟨⟨Z544,Z4940,Z544,Z544⟩,⟨(R u32 Z1523 32),Z5859,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2359 48),(R Z6813 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3503,(R (R Z7467 u37 37) u77 77),Z3503,Z3503⟩⟩,⟨⟨Z895,Z5209,Z895,Z895⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6234 u77 77),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),(R (R Z6951 u37 37) u82 82),(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩,⟨Z3764,(R Z7600 u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z184,Z4239,Z7828,Z184⟩,⟨(R u32 Z1215 32),Z5417,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2048 48),Z6446,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3134,Z7119,Z3134,Z3134⟩⟩,⟨⟨Z375,Z4723,Z375,Z375⟩,⟨Z1409,Z5647,Z1409,Z1409⟩,⟨Z2239,Z6718,Z2239,Z2239⟩,⟨Z3339,(R (R Z7374 u37 37) u122 122),Z3339,Z3339⟩⟩,⟨⟨(R Z591 u10 10),Z5059,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1575 32),(R Z5974 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2401,(R Z6861 u37 37),Z2401,Z2401⟩,⟨Z3559,(R Z7494 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5241,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1851,(R Z6284 u122 122),Z1851,Z1851⟩,⟨(R (R Z2808 u51 51) u53 53),Z6983,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3820,(R Z7627 u122 122),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z261,Z4335,Z261,Z261⟩,⟨Z1255,Z5437,Z1255,Z1255⟩,⟨(R (R Z2109 u9 9) u57 57),Z6574,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3184,(R Z7148 u37 37),Z3184,Z3184⟩⟩,⟨⟨Z405,Z4782,Z405,Z405⟩,⟨(R u96 Z1446 96),Z5707,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),Z6741,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3428,(R (R (R Z7403 u37 37) u77 77) u82 82),Z3428,Z3428⟩⟩,⟨⟨(R Z694 u10 10),Z5089,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1628 32),(R Z6048 u82 82),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2433 112),(R Z6893 u37 37),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3642,(R (R Z7534 u82 82) u118 118),Z3642,Z3642⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z5267,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R (R Z1945 u34 34) u37 37),(R (R Z6320 u37 37) u77 77),(R (R Z1945 u34 34) u37 37),(R (R Z1945 u34 34) u37 37)⟩,⟨Z2876,(R (R Z7011 u37 37) u118 118),Z2876,Z2876⟩,⟨Z3856,(R Z7713 u118 118),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4455,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1333 u10 10),Z5467,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2169 74),(R (R Z6619 u37 37) u122 122),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3258,(R (R Z7302 u77 77) u118 118),Z3258,Z3258⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4854,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u21 Z1484 21),Z5787,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2327,(R (R Z6788 u77 77) u118 118),Z2327,Z2327⟩,⟨Z3456,(R (R Z7436 u37 37) u77 77),Z3456,Z3456⟩⟩,⟨⟨Z749,Z5145,Z749,Z749⟩,⟨(R u96 Z1653 96),(R Z6114 u82 82),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),(R Z6929 u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3706,(R (R Z7557 u82 82) u118 118),Z3706,Z3706⟩⟩,⟨⟨(R u21 Z1105 21),Z5305,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1999 u37 37),(R Z6358 u82 82),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z3018,Z7055,Z3018,Z3018⟩,⟨Z3876,Z7778,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4107,(R (R Z7811 u37 37) u118 118),(R u1 Z38 1)⟩,⟨Z1193,Z5376,Z1193,Z1193⟩,⟨Z2027,Z6406,Z2027,Z2027⟩,⟨(R Z3101 u122 122),(R (R Z7092 u82 82) u122 122),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R Z347 u67 67),Z4643,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1396,Z5503,Z1396,Z1396⟩,⟨Z2227,(R Z6690 u122 122),Z2227,Z2227⟩,⟨Z3323,(R Z7345 u37 37),Z3323,Z3323⟩⟩,⟨⟨Z557,Z4973,Z557,Z557⟩,⟨(R u96 Z1546 96),Z5870,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2363 48),(R Z6831 u37 37),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3517,(R Z7473 u77 77),Z3517,Z3517⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5217,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6250,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2749,(R (R Z6956 u82 82) u122 122),Z2749,Z2749⟩,⟨Z3771,(R (R Z7607 u37 37) u118 118),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4255,Z7851,(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1221 32),Z5423,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),(R Z6504 u37 37),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7124,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z380,Z4753,Z380,Z380⟩,⟨(R u32 Z1414 32),Z5668,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2243 48),Z6724,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3357,Z7379,Z3357,Z3357⟩⟩,⟨⟨(R u74 Z606 74),Z5063,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1580 32),(R Z6000 u37 37),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2405 48),(R Z6866 u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3566,(R Z7499 u82 82),Z3566,Z3566⟩⟩,⟨⟨Z992,Z5252,Z992,Z992⟩,⟨(R Z1869 u116 116),(R (R Z6294 u77 77) u82 82),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2822,Z6988,Z2822,Z2822⟩,⟨Z3825,Z7698,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4351,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1281,Z5441,Z1281,Z1281⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6584 u118 118),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R Z3207 u122 122),(R Z7153 u118 118),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u65 Z446 65),Z4802,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1456 96),Z5743,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),Z6766,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3436,(R (R (R Z7408 u77 77) u82 82) u122 122),Z3436,Z3436⟩⟩,⟨⟨(R u74 Z716 74),Z5101,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1640 32),(R Z6070 u37 37),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2437 112),(R Z6898 u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3649,(R Z7538 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R u21 Z1044 21),Z5280,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1954,(R Z6333 u77 77),Z1954,Z1954⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z7015 u37 37),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩,⟨Z3861,(R Z7726 u118 118),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z310,Z4523,Z310,Z310⟩,⟨Z1360,Z5473,Z1360,Z1360⟩,⟨Z2189,(R Z6628 u37 37),Z2189,Z2189⟩,⟨Z3262,(R Z7307 u82 82),Z3262,Z3262⟩⟩,⟨⟨Z512,Z4903,Z512,Z512⟩,⟨Z1499,Z5801,Z1499,Z1499⟩,⟨Z2335,(R Z6795 u82 82),Z2335,Z2335⟩,⟨Z3463,(R (R Z7453 u37 37) u77 77),Z3463,Z3463⟩⟩,⟨⟨(R Z774 u77 77),Z5160,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1657 96),Z6128,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),(R Z6935 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3719,(R Z7562 u82 82),Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5309,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2006,(R Z6368 u82 82),Z2006,Z2006⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7065 u122 122),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3881,(R Z7787 u118 118),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z4131,(R (R Z7815 u37 37) u122 122),Z152⟩,⟨(R Z1198 u85 85),Z5394,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2032 48),(R Z6420 u37 37),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3108,Z7098,Z3108,Z3108⟩⟩,⟨⟨(R Z352 u67 67),Z4667,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1400,Z5508,Z1400,Z1400⟩,⟨Z2231,Z6698,Z2231,Z2231⟩,⟨Z3327,(R Z7362 u37 37),Z3327,Z3327⟩⟩,⟨⟨(R Z563 u67 67),Z5007,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1556 96),(R Z5934 u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2377 112),Z6849,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3524,(R (R Z7482 u77 77) u118 118),Z3524,Z3524⟩⟩,⟨⟨Z941,Z5221,Z941,Z941⟩,⟨(R u52 Z1824 52),(R Z6264 u37 37),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6962,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3794,(R Z7611 u37 37),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4279,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1236 96),Z5429,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2071 112),Z6518,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3158,(R Z7137 u37 37),Z3158,Z3158⟩⟩,⟨⟨Z389,Z4763,Z389,Z389⟩,⟨(R u32 Z1425 32),Z5686,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2253 48),Z6729,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3388,(R (R Z7389 u118 118) u122 122),Z3388,Z3388⟩⟩,⟨⟨Z628,Z5068,Z628,Z628⟩,⟨(R u96 Z1601 96),Z6024,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2409 48),(R Z6878 u122 122),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3613,(R Z7515 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u52 Z999 52),Z5256,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1912,(R Z6305 u77 77),Z1912,Z1912⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7001 u37 37),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3832,Z7703,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z276,Z4367,Z276,Z276⟩,⟨(R (R Z1304 u81 81) u121 121),Z5454,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2139,Z6594,Z2139,Z2139⟩,⟨Z3222,Z7157,Z3222,Z3222⟩⟩,⟨⟨(R u74 Z488 74),Z4808,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u21 Z1471 21),Z5749,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2295,(R Z6774 u118 118),Z2295,Z2295⟩,⟨Z3445,(R (R Z7415 u37 37) u77 77),Z3445,Z3445⟩⟩,⟨⟨Z736,Z5116,Z736,Z736⟩,⟨(R u96 Z1645 96),(R Z6084 u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2461 48),(R Z6918 u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3675,(R (R (R Z7543 u37 37) u82 82) u122 122),Z3675,Z3675⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5286,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u98 Z1963 98),(R (R Z6340 u77 77) u122 122),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2965,Z7020,Z2965,Z2965⟩,⟨Z3868,Z7732,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4551,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1372,Z5483,Z1372,Z1372⟩,⟨Z2204,Z6640,Z2204,Z2204⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7313 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z531,Z4921,Z531,Z531⟩,⟨(R Z1515 u77 77),Z5815,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R Z2345 u77 77),(R (R Z6801 u82 82) u118 118),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3489,(R (R Z7458 u77 77) u122 122),Z3489,Z3489⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5184,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1749 98),Z6144,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2485 112),(R (R Z6941 u77 77) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3741,(R Z7566 u82 82),Z3741,Z3741⟩⟩,⟨⟨Z1148,Z5320,Z1148,Z1148⟩,⟨Z2013,(R (R Z6372 u37 37) u82 82),Z2013,Z2013⟩,⟨Z3044,(R Z7071 u77 77),Z3044,Z3044⟩,⟨Z3979,(R Z7791 u122 122),Z3979,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4195,(R (R Z7824 u118 118) u122 122),Z161⟩,⟨(R u32 Z1206 32),Z5412,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2041 48),Z6434,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7103,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z360,Z4707,Z360,Z360⟩,⟨Z1404,Z5541,Z1404,Z1404⟩,⟨Z2235,Z6713,Z2235,Z2235⟩,⟨Z3333,(R Z7367 u122 122),Z3333,Z3333⟩⟩,⟨⟨Z574,Z5053,Z574,Z574⟩,⟨(R u96 Z1560 96),Z5956,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2387 112),(R Z6856 u37 37),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3542,(R Z7488 u77 77),Z3542,Z3542⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5231,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1840 u34 34),(R Z6276 u118 118),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2795,Z6967,Z2795,Z2795⟩,⟨Z3810,Z7617,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4311,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1244 96),Z5433,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,Z6532,Z2083,Z2083⟩,⟨Z3175,(R Z7142 u122 122),Z3175,Z3175⟩⟩,⟨⟨Z400,Z4773,Z400,Z400⟩,⟨(R u32 Z1432 32),Z5697,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2260 48),Z6735,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3397,(R Z7396 u122 122),Z3397,Z3397⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5072,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1605 96),(R Z6041 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2429 112),(R Z6887 u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3617,(R Z7520 u82 82),Z3617,Z3617⟩⟩,⟨⟨Z1021,Z5263,Z1021,Z1021⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6315 u77 77),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2840,(R Z7006 u122 122),Z2840,Z2840⟩,⟨Z3852,(R Z7708 u37 37),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4399,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1311,Z5460,Z1311,Z1311⟩,⟨(R (R Z2162 u10 10) u34 34),(R Z6603 u37 37),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3248,(R Z7294 u77 77),Z3248,Z3248⟩⟩,⟨⟨(R u74 Z498 74),Z4812,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u21 Z1480 21),Z5775,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2314,(R Z6780 u77 77),Z2314,Z2314⟩,⟨Z3451,(R (R Z7420 u77 77) u122 122),Z3451,Z3451⟩⟩,⟨⟨Z740,Z5140,Z740,Z740⟩,⟨(R u96 Z1649 96),Z6100,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),(R Z6924 u37 37),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3699,(R Z7548 u82 82),Z3699,Z3699⟩⟩,⟨⟨(R u21 Z1100 21),Z5300,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1984,(R Z6348 u77 77),Z1984,Z1984⟩,⟨Z2999,(R Z7029 u118 118),Z2999,Z2999⟩,⟨Z3872,(R (R Z7773 u37 37) u122 122),Z3872,Z3872⟩⟩⟩,⟨⟨⟨Z330,Z4583,Z330,Z330⟩,⟨Z1378,Z5491,Z1378,Z1378⟩,⟨Z2214,Z6652,Z2214,Z2214⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7318 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4932,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1519,Z5849,Z1519,Z1519⟩,⟨(R u48 Z2349 48),(R Z6805 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3496,(R (R (R Z7463 u37 37) u77 77) u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5196,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R Z6160 u122 122),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u52 Z2646 52),(R Z6945 u77 77),(R u52 Z2646 52),(R u52 Z2646 52)⟩,⟨Z3760,Z7584,Z3760,Z3760⟩⟩,⟨⟨(R u21 Z1164 21),Z5348,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2017,(R Z6385 u82 82),Z2017,Z2017⟩,⟨(R Z3050 u115 115),(R (R Z7079 u77 77) u122 122),(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z3995,(R (R Z7798 u37 37) u118 118),Z3995,Z3995⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4043,(R (R Z7808 u37 37) u118 118),(R u65 Z28 65)⟩,⟨Z1184,Z5362,Z1184,Z1184⟩,⟨Z2024,(R Z6396 u82 82),Z2024,Z2024⟩,⟨Z3075,(R Z7088 u82 82),Z3075,Z3075⟩⟩,⟨⟨Z341,Z4631,Z341,Z341⟩,⟨Z1390,Z5499,Z1390,Z1390⟩,⟨Z2224,(R Z6684 u118 118),Z2224,Z2224⟩,⟨Z3320,Z7328,Z3320,Z3320⟩⟩,⟨⟨Z545,Z4946,Z545,Z545⟩,⟨(R u32 Z1532 32),Z5864,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2360 48),Z6814,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3505,(R (R Z7469 u77 77) u118 118),Z3505,Z3505⟩⟩,⟨⟨Z897,Z5211,Z897,Z897⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6237 u82 82),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),(R Z6952 u82 82),(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩,⟨Z3765,Z7601,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z185,Z4243,Z7829,Z185⟩,⟨(R u32 Z1216 32),Z5418,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2050 48),Z6498,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3141,(R Z7120 u37 37),Z3141,Z3141⟩⟩,⟨⟨Z377,Z4727,Z377,Z377⟩,⟨Z1410,Z5649,Z1410,Z1410⟩,⟨Z2240,Z6720,Z2240,Z2240⟩,⟨Z3341,(R Z7375 u37 37),Z3341,Z3341⟩⟩,⟨⟨(R u74 Z593 74),Z5060,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1576 32),Z5978,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2402 48),(R Z6862 u37 37),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3560,(R (R Z7496 u82 82) u118 118),Z3560,Z3560⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5242,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1853,Z6290,Z1853,Z1853⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6984 u37 37),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3821,(R Z7630 u122 122),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z262,Z4339,Z262,Z262⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5438,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2110,Z6575,Z2110,Z2110⟩,⟨Z3194,(R (R Z7149 u37 37) u122 122),Z3194,Z3194⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4785,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u96 Z1450 96),Z5720,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),Z6747,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3430,(R (R Z7404 u77 77) u82 82),Z3430,Z3430⟩⟩,⟨⟨Z695,Z5091,Z695,Z695⟩,⟨(R u32 Z1629 32),Z6050,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2434 112),Z6894,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3644,(R Z7535 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z5277,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R (R Z1946 u34 34) u37 37),(R Z6322 u77 77),(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,⟨(R (R Z2887 u116 116) u118 118),(R Z7012 u37 37),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩,⟨Z3857,Z7714,Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z300,Z4459,Z300,Z300⟩,⟨(R u74 Z1336 74),Z5468,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u98 (R u74 Z2171 74) 98),(R (R Z6620 u37 37) u122 122),(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨Z3259,(R Z7303 u77 77),Z3259,Z3259⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4868,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1485,Z5788,Z1485,Z1485⟩,⟨Z2329,(R (R Z6790 u77 77) u122 122),Z2329,Z2329⟩,⟨Z3458,(R (R Z7439 u77 77) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R Z771 u77 77),Z5146,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1654 96),Z6118,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),Z6930,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3708,(R (R Z7559 u82 82) u118 118),Z3708,Z3708⟩⟩,⟨⟨Z1114,Z5306,Z1114,Z1114⟩,⟨(R Z2001 u37 37),(R Z6365 u82 82),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7057,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3878,(R Z7779 u122 122),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4111,(R (R Z7812 u37 37) u122 122),(R u1 Z41 1)⟩,⟨(R Z1195 u85 85),Z5381,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2028,Z6414,Z2028,Z2028⟩,⟨(R Z3103 u116 116),(R Z7093 u82 82),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z348 u67 67),Z4647,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1397,Z5504,Z1397,Z1397⟩,⟨Z2228,(R Z6692 u122 122),Z2228,Z2228⟩,⟨Z3324,Z7346,Z3324,Z3324⟩⟩,⟨⟨(R Z559 u67 67),Z4998,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1547 96),Z5871,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2364 48),Z6832,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3519,(R (R Z7479 u77 77) u118 118),Z3519,Z3519⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5218,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6252,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2750,(R Z6957 u82 82),Z2750,Z2750⟩,⟨Z3773,(R Z7608 u37 37),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4259,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1229 96),Z5426,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2065 112),Z6508,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3155 u117 117),(R Z7125 u122 122),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z382,Z4754,Z382,Z382⟩,⟨(R u32 Z1418 32),Z5669,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2247 48),(R Z6726 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3378,(R Z7380 u122 122),Z3378,Z3378⟩⟩,⟨⟨Z616,Z5064,Z616,Z616⟩,⟨(R u32 Z1582 32),Z6002,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2406 48),Z6867,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3572,(R Z7500 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u52 Z993 52),Z5253,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1899,(R (R Z6296 u77 77) u82 82),Z1899,Z1899⟩,⟨Z2823,(R Z6989 u122 122),Z2823,Z2823⟩,⟨Z3827,(R Z7700 u118 118),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4355,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1292,Z5442,Z1292,Z1292⟩,⟨(R (R Z2134 u97 97) u121 121),Z6586,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R Z3208 u118 118),Z7154,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u65 Z447 65),Z4803,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1457 96),Z5744,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),Z6770,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3437,(R (R Z7409 u77 77) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R Z721 u77 77),Z5104,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1642 32),(R Z6072 u37 37),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2456 48),Z6899,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3651,(R (R Z7539 u37 37) u82 82),Z3651,Z3651⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5281,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u98 Z1955 98),(R Z6334 u77 77),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2958,(R Z7017 u118 118),Z2958,Z2958⟩,⟨Z3863,(R Z7727 u122 122),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z320,Z4535,Z320,Z320⟩,⟨Z1363,Z5475,Z1363,Z1363⟩,⟨Z2192,(R Z6634 u118 118),Z2192,Z2192⟩,⟨Z3264,(R Z7309 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z518,Z4904,Z518,Z518⟩,⟨Z1505,Z5803,Z1505,Z1505⟩,⟨Z2338,(R Z6797 u82 82),Z2338,Z2338⟩,⟨Z3465,(R Z7454 u77 77),Z3465,Z3465⟩⟩,⟨⟨Z775,Z5164,Z775,Z775⟩,⟨(R u96 Z1658 96),Z6134,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),(R Z6937 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3724,(R Z7563 u82 82),Z3724,Z3724⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5310,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2007,(R (R Z6369 u37 37) u82 82),Z2007,Z2007⟩,⟨Z3031,Z7067,Z3031,Z3031⟩,⟨Z3882,(R (R Z7788 u118 118) u122 122),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4147,(R (R Z7816 u37 37) u122 122),Z158⟩,⟨Z1199,Z5399,Z1199,Z1199⟩,⟨(R u48 Z2035 48),Z6422,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3109,(R Z7099 u37 37),Z3109,Z3109⟩⟩,⟨⟨Z353,Z4683,Z353,Z353⟩,⟨Z1401,Z5524,Z1401,Z1401⟩,⟨Z2232,Z6700,Z2232,Z2232⟩,⟨Z3328,Z7363,Z3328,Z3328⟩⟩,⟨⟨(R Z564 u67 67),Z5028,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1557 96),(R Z5942 u122 122),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2378 112),(R Z6851 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3525,(R (R Z7483 u77 77) u122 122),Z3525,Z3525⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5223,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u52 Z1826 52),Z6266,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6963 u37 37),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3797,(R Z7613 u118 118),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4299,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1238 96),Z5430,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),Z6520,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3163,Z7138,Z3163,Z3163⟩⟩,⟨⟨Z391,Z4767,Z391,Z391⟩,⟨(R u32 Z1426 32),Z5692,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2254 48),Z6730,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3393,(R Z7392 u122 122),Z3393,Z3393⟩⟩,⟨⟨Z634,Z5069,Z634,Z634⟩,⟨(R u96 Z1602 96),Z6030,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2410 48),Z6883,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3614,(R (R Z7517 u82 82) u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u52 Z1002 52),Z5257,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6307 u77 77),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2836 u115 115) u117 117),Z7002,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3842,Z7704,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z277,Z4379,Z277,Z277⟩,⟨(R (R Z1305 u81 81) u121 121),Z5455,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2142,Z6600,Z2142,Z2142⟩,⟨Z3234,(R (R Z7164 u118 118) u122 122),Z3234,Z3234⟩⟩,⟨⟨(R u74 Z489 74),Z4809,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1476,Z5760,Z1476,Z1476⟩,⟨Z2305,Z6775,Z2305,Z2305⟩,⟨Z3446,(R Z7416 u77 77),Z3446,Z3446⟩⟩,⟨⟨Z737,Z5122,Z737,Z737⟩,⟨(R u96 Z1646 96),Z6088,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2466 48),Z6919,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3680,(R (R Z7544 u37 37) u82 82),Z3680,Z3680⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5290,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u98 Z1968 98),(R Z6342 u77 77),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7021,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3869,(R Z7769 u37 37),Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4563,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1374,Z5484,Z1374,Z1374⟩,⟨Z2205,(R Z6644 u122 122),Z2205,Z2205⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7315 u82 82) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4923,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5816,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R Z2346 u77 77),(R Z6802 u82 82),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3491,(R Z7459 u77 77),Z3491,Z3491⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5185,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u114 (R u98 Z1750 98) 114),(R Z6152 u118 118),(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨(R u112 Z2487 112),(R Z6942 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3756,Z7579,Z3756,Z3756⟩⟩,⟨⟨(R u21 Z1160 21),Z5323,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2014,(R Z6374 u82 82),Z2014,Z2014⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7073 u77 77),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,⟨Z3983,Z7792,Z3983,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z4199,(R Z7825 u118 118),(R Z162 u3 3)⟩,⟨(R u32 Z1209 32),Z5413,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2044 48),Z6436,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7104 u122 122),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z365,Z4711,Z365,Z365⟩,⟨Z1406,Z5583,Z1406,Z1406⟩,⟨Z2236,Z6715,Z2236,Z2236⟩,⟨Z3335,(R Z7370 u37 37),Z3335,Z3335⟩⟩,⟨⟨(R Z587 u10 10),Z5056,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1561 96),Z5958,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2388 112),(R (R Z6858 u37 37) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3553,(R Z7490 u82 82),Z3553,Z3553⟩⟩,⟨⟨Z967,Z5233,Z967,Z967⟩,⟨(R u98 Z1845 98),Z6278,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2796,(R Z6968 u122 122),Z2796,Z2796⟩,⟨Z3811,(R Z7623 u118 118),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z247,Z4315,Z247,Z247⟩,⟨(R u96 Z1245 96),Z5434,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,(R Z6570 u37 37),Z2084,Z2084⟩,⟨Z3180,Z7144,Z3180,Z3180⟩⟩,⟨⟨Z401,Z4775,Z401,Z401⟩,⟨(R u96 Z1440 96),Z5702,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),Z6737,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3399,(R (R Z7398 u77 77) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5073,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1606 96),(R Z6042 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2430 112),Z6888,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3618,(R Z7521 u82 82),Z3618,Z3618⟩⟩,⟨⟨Z1023,Z5264,Z1023,Z1023⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z6317 u37 37) u77 77),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u52 Z2841 52),Z7007,(R u52 Z2841 52),(R u52 Z2841 52)⟩,⟨Z3853,(R (R Z7709 u37 37) u122 122),Z3853,Z3853⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4407,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1314,Z5461,Z1314,Z1314⟩,⟨(R u98 Z2164 98),(R (R Z6612 u37 37) u118 118),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3251,(R Z7298 u77 77),Z3251,Z3251⟩⟩,⟨⟨(R u74 Z501 74),Z4814,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u21 Z1481 21),Z5776,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2318,(R Z6782 u77 77),Z2318,Z2318⟩,⟨Z3452,(R Z7421 u77 77),Z3452,Z3452⟩⟩,⟨⟨Z744,Z5142,Z744,Z744⟩,⟨(R u96 Z1650 96),Z6106,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),Z6925,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3701,(R (R Z7549 u82 82) u122 122),Z3701,Z3701⟩⟩,⟨⟨(R u21 Z1101 21),Z5302,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1995,(R Z6349 u82 82),Z1995,Z1995⟩,⟨Z3005,(R Z7031 u122 122),Z3005,Z3005⟩,⟨Z3873,(R Z7774 u37 37),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z334,Z4607,Z334,Z334⟩,⟨Z1380,Z5492,Z1380,Z1380⟩,⟨Z2217,(R Z6676 u118 118),Z2217,Z2217⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7319 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z539,Z4933,Z539,Z539⟩,⟨(R u32 Z1520 32),Z5854,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2350 48),Z6809,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3498,(R (R Z7464 u37 37) u77 77),Z3498,Z3498⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5202,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,Z6162,Z1765,Z1765⟩,⟨(R u52 Z2647 52),(R Z6946 u82 82),(R u52 Z2647 52),(R u52 Z2647 52)⟩,⟨Z3761,(R Z7585 u122 122),Z3761,Z3761⟩⟩,⟨⟨Z1167,Z5353,Z1167,Z1167⟩,⟨Z2019,(R Z6388 u82 82),Z2019,Z2019⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7082 u82 82),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,⟨Z4015,(R Z7799 u37 37),Z4015,Z4015⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z4047,(R (R (R Z7809 u37 37) u118 118) u122 122),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1191,Z5368,Z1191,Z1191⟩,⟨Z2025,(R Z6398 u82 82),Z2025,Z2025⟩,⟨(R (R Z3099 u116 116) u122 122),(R (R Z7090 u82 82) u118 118),(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩⟩,⟨⟨Z342,Z4635,Z342,Z342⟩,⟨Z1394,Z5501,Z1394,Z1394⟩,⟨Z2225,(R Z6686 u118 118),Z2225,Z2225⟩,⟨Z3321,(R Z7329 u122 122),Z3321,Z3321⟩⟩,⟨⟨Z548,Z4948,Z548,Z548⟩,⟨(R u32 Z1534 32),Z5865,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2361 48),(R Z6815 u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3506,(R Z7470 u77 77),Z3506,Z3506⟩⟩,⟨⟨Z900,Z5215,Z900,Z900⟩,⟨Z1796,(R Z6238 u82 82),Z1796,Z1796⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),(R (R Z6954 u82 82) u118 118),(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩,⟨Z3767,(R Z7602 u122 122),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z186,Z4247,(R (R Z7843 u118 118) u122 122),Z186⟩,⟨(R u32 Z1218 32),Z5420,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),(R Z6501 u37 37),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3147,Z7121,Z3147,Z3147⟩⟩,⟨⟨Z378,Z4731,Z378,Z378⟩,⟨Z1411,Z5658,Z1411,Z1411⟩,⟨Z2241,Z6722,Z2241,Z2241⟩,⟨Z3351,(R Z7376 u37 37),Z3351,Z3351⟩⟩,⟨⟨(R u74 Z594 74),Z5061,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1578 32),Z5986,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2403 48),(R Z6864 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3561,(R Z7497 u82 82),Z3561,Z3561⟩⟩,⟨⟨Z989,Z5247,Z989,Z989⟩,⟨(R u98 Z1857 98),Z6292,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6985,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3823,(R Z7631 u122 122),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z263,Z4343,Z263,Z263⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5439,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2122,Z6576,Z2122,Z2122⟩,⟨(R (R Z3205 u118 118) u122 122),(R Z7150 u37 37),(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4799,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u96 Z1451 96),Z5724,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2279 112),(R Z6764 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3433,(R (R (R Z7406 u77 77) u82 82) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R Z697 u10 10),Z5097,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1631 32),Z6058,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2435 112),(R Z6896 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3645,(R (R Z7536 u82 82) u122 122),Z3645,Z3645⟩⟩,⟨⟨(R Z1040 u116 116),Z5278,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1950 u34 34),(R (R Z6330 u77 77) u118 118),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2888 u116 116) u118 118),(R (R Z7013 u37 37) u122 122),(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩,⟨Z3859,(R Z7723 u118 118),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z308,Z4463,Z308,Z308⟩,⟨(R u74 Z1339 74),Z5469,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u98 (R u74 Z2177 74) 98),(R Z6624 u37 37),(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨Z3260,(R (R Z7304 u77 77) u122 122),Z3260,Z3260⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4875,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u21 Z1486 21),Z5792,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2332,(R Z6791 u77 77),Z2332,Z2332⟩,⟨Z3460,(R Z7440 u77 77),Z3460,Z3460⟩⟩,⟨⟨(R Z772 u77 77),Z5147,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1655 96),Z6120,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),(R (R Z6932 u77 77) u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3710,(R (R Z7560 u82 82) u118 118),Z3710,Z3710⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5307,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2002,(R Z6366 u82 82),Z2002,Z2002⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7060 u37 37),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3879,Z7780,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u34 34),Z4115,(R Z7813 u37 37),(R (R Z61 u10 10) u34 34)⟩,⟨(R Z1196 u85 85),Z5389,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2029,(R Z6417 u37 37),Z2029,Z2029⟩,⟨(R (R Z3104 u116 116) u122 122),(R Z7094 u82 82),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨(R Z349 u67 67),Z4659,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1398,Z5505,Z1398,Z1398⟩,⟨Z2229,Z6694,Z2229,Z2229⟩,⟨Z3325,(R Z7348 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R Z560 u67 67),Z4999,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1548 96),Z5872,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2375 112),Z6835,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3521,(R (R (R Z7480 u77 77) u118 118) u122 122),Z3521,Z3521⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5219,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6260,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2754,(R Z6958 u82 82),Z2754,Z2754⟩,⟨Z3774,(R (R Z7609 u37 37) u122 122),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4271,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1232 96),Z5427,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2067 112),(R Z6514 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7126,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z385,Z4757,Z385,Z385⟩,⟨(R u32 Z1419 32),Z5671,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2248 48),Z6727,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3384,Z7382,Z3384,Z3384⟩⟩,⟨⟨Z621,Z5065,Z621,Z621⟩,⟨(R u96 Z1599 96),(R Z6010 u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),Z6868,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3579,(R Z7513 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u52 Z996 52),Z5254,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1901,(R Z6298 u77 77),Z1901,Z1901⟩,⟨Z2833,Z6990,Z2833,Z2833⟩,⟨Z3830,Z7701,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4359,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R Z1301 u81 81),Z5448,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R (R Z2135 u97 97) u121 121),Z6588,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R (R Z3210 u118 118) u122 122),(R Z7155 u122 122),(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4805,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1458 96),Z5745,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2286 112),(R Z6771 u37 37),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3439,(R (R Z7410 u77 77) u82 82),Z3439,Z3439⟩⟩,⟨⟨Z724,Z5106,Z724,Z724⟩,⟨(R u96 Z1643 96),Z6074,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),Z6900,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3656,(R (R (R Z7541 u37 37) u82 82) u118 118),Z3656,Z3656⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5282,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u98 Z1957 98),(R Z6336 u77 77),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2959,Z7018,Z2959,Z2959⟩,⟨Z3864,Z7728,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4539,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1369,Z5478,Z1369,Z1369⟩,⟨Z2201,(R Z6636 u118 118),Z2201,Z2201⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7311 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z519,Z4910,Z519,Z519⟩,⟨(R (R Z1513 u77 77) u85 85),Z5810,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨(R Z2343 u77 77),(R (R Z6798 u37 37) u82 82),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3467,(R (R Z7456 u77 77) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z777,Z5173,Z777,Z777⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6140 u37 37),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2483 112),(R (R Z6938 u37 37) u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3733,(R (R Z7564 u82 82) u122 122),Z3733,Z3733⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5312,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2009,(R (R Z6370 u37 37) u82 82),Z2009,Z2009⟩,⟨Z3032,(R (R Z7068 u77 77) u82 82),Z3032,Z3032⟩,⟨Z3885,(R Z7789 u118 118),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4155,(R Z7817 u37 37),Z159⟩,⟨(R Z1200 u85 85),Z5404,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2038 48),Z6424,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3115,Z7100,Z3115,Z3115⟩⟩,⟨⟨Z354,Z4695,Z354,Z354⟩,⟨Z1402,Z5537,Z1402,Z1402⟩,⟨Z2233,(R Z6704 u122 122),Z2233,Z2233⟩,⟨Z3331,(R Z7365 u118 118),Z3331,Z3331⟩⟩,⟨⟨Z565,Z5043,Z565,Z565⟩,⟨(R u96 Z1558 96),Z5953,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2385 112),Z6852,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3536,(R Z7485 u77 77),Z3536,Z3536⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5224,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u52 Z1828 52),Z6268,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6964,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3799,Z7614,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4303,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1241 96),Z5431,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2074 112),(R Z6523 u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3165,(R Z7140 u118 118),Z3165,Z3165⟩⟩,⟨⟨Z392,Z4768,Z392,Z392⟩,⟨(R u32 Z1430 32),Z5694,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2255 48),Z6732,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3394,Z7393,Z3394,Z3394⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5070,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),Z6038,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),Z6885,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3615,(R Z7518 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u52 Z1005 52),Z5260,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z1919 u97 97),(R Z6308 u77 77),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R Z2838 u115 115),(R Z7004 u118 118),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3847,(R Z7705 u37 37),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z281,Z4383,Z281,Z281⟩,⟨(R (R Z1306 u81 81) u121 121),Z5456,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R (R Z2158 u10 10) u34 34),(R Z6601 u37 37),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z3235,Z7168,Z3235,Z3235⟩⟩,⟨⟨(R u74 Z492 74),Z4810,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u21 Z1477 21),Z5764,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2308,Z6777,Z2308,Z2308⟩,⟨Z3447,(R (R Z7418 u77 77) u118 118),Z3447,Z3447⟩⟩,⟨⟨Z738,Z5127,Z738,Z738⟩,⟨(R u96 Z1647 96),(R Z6092 u122 122),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2471 48),Z6921,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3682,(R (R Z7545 u37 37) u82 82),Z3682,Z3682⟩⟩,⟨⟨Z1095,Z5298,Z1095,Z1095⟩,⟨(R Z1974 u118 118),(R Z6344 u77 77),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7027 u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3870,(R (R Z7771 u37 37) u118 118),Z3870,Z3870⟩⟩⟩,⟨⟨⟨Z328,Z4575,Z328,Z328⟩,⟨Z1375,Z5486,Z1375,Z1375⟩,⟨Z2209,Z6646,Z2209,Z2209⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7316 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4926,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R Z1517 u77 77) u85 85),Z5832,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨(R Z2347 u77 77),(R (R Z6803 u82 82) u122 122),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3493,(R Z7460 u77 77),Z3493,Z3493⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5186,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u114 (R u98 Z1752 98) 114),Z6154,(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R Z6943 u77 77) u122 122),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3758,(R Z7580 u37 37),Z3758,Z3758⟩⟩,⟨⟨(R u21 Z1161 21),Z5324,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2015,(R Z6376 u82 82),Z2015,Z2015⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7074 u37 37) u77 77),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,⟨Z3987,Z7793,Z3987,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z4211,(R Z7826 u118 118),(R Z164 u3 3)⟩,⟨(R u32 Z1210 32),Z5414,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2045 48),(R Z6440 u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7105,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z366,Z4715,Z366,Z366⟩,⟨Z1407,Z5603,Z1407,Z1407⟩,⟨Z2237,(R Z6716 u77 77),Z2237,Z2237⟩,⟨Z3336,(R (R Z7372 u37 37) u118 118),Z3336,Z3336⟩⟩,⟨⟨(R Z588 u10 10),Z5057,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1573 32),Z5966,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2389 112),(R Z6859 u37 37),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3555,(R Z7492 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5234,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u98 Z1846 98),Z6280,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2797,Z6969,Z2797,Z2797⟩,⟨Z3813,(R (R Z7624 u118 118) u122 122),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z258,Z4327,Z258,Z258⟩,⟨(R u96 Z1247 96),Z5435,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6572 u37 37),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3181,(R Z7145 u37 37),Z3181,Z3181⟩⟩,⟨⟨Z403,Z4778,Z403,Z403⟩,⟨(R u96 Z1444 96),Z5704,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),Z6739,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3424,(R (R Z7400 u77 77) u82 82),Z3424,Z3424⟩⟩,⟨⟨Z671,Z5077,Z671,Z671⟩,⟨(R u96 Z1607 96),(R Z6044 u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2431 112),Z6890,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3619,(R (R Z7531 u37 37) u82 82),Z3619,Z3619⟩⟩,⟨⟨(R Z1036 u82 82),Z5265,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1924,(R (R Z6318 u37 37) u77 77),Z1924,Z1924⟩,⟨(R u52 Z2852 52),Z7008,(R u52 Z2852 52),(R u52 Z2852 52)⟩,⟨Z3854,(R Z7710 u37 37),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4411,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1316,Z5462,Z1316,Z1316⟩,⟨(R u74 Z2166 74),(R Z6614 u37 37),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3252,(R (R Z7299 u37 37) u77 77),Z3252,Z3252⟩⟩,⟨⟨(R u74 Z504 74),Z4817,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1482,Z5784,Z1482,Z1482⟩,⟨(R Z2319 u37 37),(R (R Z6785 u37 37) u77 77),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3454,(R Z7422 u77 77),Z3454,Z3454⟩⟩,⟨⟨Z747,Z5143,Z747,Z747⟩,⟨(R u96 Z1651 96),Z6108,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),(R Z6927 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3703,(R Z7550 u82 82),Z3703,Z3703⟩⟩,⟨⟨(R u21 Z1102 21),Z5303,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1996,(R Z6350 u82 82),Z1996,Z1996⟩,⟨Z3006,Z7032,Z3006,Z3006⟩,⟨Z3874,(R Z7775 u37 37),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z335,Z4611,Z335,Z335⟩,⟨Z1381,Z5495,Z1381,Z1381⟩,⟨Z2218,(R (R Z6678 u118 118) u122 122),Z2218,Z2218⟩,⟨Z3317,Z7321,Z3317,Z3317⟩⟩,⟨⟨Z541,Z4935,Z541,Z541⟩,⟨(R u32 Z1521 32),Z5857,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2351 48),(R Z6810 u37 37),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3500,(R (R (R Z7465 u37 37) u77 77) u122 122),Z3500,Z3500⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5203,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,Z6164,Z1770,Z1770⟩,⟨(R u52 Z2648 52),(R Z6948 u82 82),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3762,(R Z7597 u37 37),Z3762,Z3762⟩⟩,⟨⟨Z1173,Z5357,Z1173,Z1173⟩,⟨Z2020,(R (R Z6390 u82 82) u122 122),Z2020,Z2020⟩,⟨Z3052,(R Z7084 u82 82),Z3052,Z3052⟩,⟨Z4023,(R (R Z7800 u37 37) u122 122),Z4023,Z4023⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31448 ok31448)
