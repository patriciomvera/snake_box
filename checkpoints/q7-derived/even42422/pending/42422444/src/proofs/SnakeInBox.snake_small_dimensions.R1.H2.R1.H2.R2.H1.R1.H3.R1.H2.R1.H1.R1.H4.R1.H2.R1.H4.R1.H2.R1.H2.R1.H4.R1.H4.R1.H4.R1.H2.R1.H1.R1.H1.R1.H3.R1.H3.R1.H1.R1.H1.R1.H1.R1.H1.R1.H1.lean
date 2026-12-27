import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s42766 : Store4 := (node (node (node (node (node (node (lf 1335429) (lf 756694358065217564) (lf 1335429) (lf 1335429)) (node (lf 134152768102548) (lf 8043735271623384268840) (lf 134152768102548) (lf 134152768102548)) (node (lf 1089990970954113218) (lf 9395552268) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9445854496202495295672) (lf 1098986069003108388) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 936845490254913676) (lf 1135001675037114412) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 8389107757) (lf 115454224138273) (lf 8389107757) (lf 8389107757)) (node (lf 9150562459341049888920) (lf 1125977980355788814) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3408145) (lf 1098993765584617510) (lf 3408145) (lf 3408145))) (node (node (lf 846764701413228692) (lf 1117004868713644108) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 178125984563269) (lf 909808493555515400) (lf 178125984563269) (lf 178125984563269)) (node (lf 1990891) (lf 81366679339028) (lf 1990891) (lf 1990891)) (node (lf 3342661) (lf 1044943972181000242) (lf 3342661) (lf 3342661))) (node (node (lf 12617908397) (lf 6862963500321660567580) (lf 12617908397) (lf 12617908397)) (node (lf 112713566560397) (lf 1071964470836232200) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846332147) (lf 909811792090578970) (lf 16846332147) (lf 16846332147)) (node (lf 3473785) (lf 137452510462026) (lf 3473785) (lf 3473785)))) (node (node (node (lf 40133852274697) (lf 1134996726765027356) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825655849) (lf 8043618185729653817398) (lf 3825655849) (lf 3825655849)) (node (lf 134704738771141) (lf 115458116829196) (lf 134704738771141) (lf 134704738771141)) (node (lf 9372081034555501134010) (lf 1071984262045827108) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 12282224793) (lf 837768497676632116) (lf 12282224793) (lf 12282224793)) (node (lf 4228341791) (lf 13153894433) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357895706) (lf 9529868302) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490077) (lf 107756703334442) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 1080981569252753494) (lf 1318945) (lf 1318945)) (node (lf 117661167575234) (lf 2818867208) (lf 117661167575234) (lf 117661167575234)) (node (lf 136905372803241) (lf 1098959680723828756) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227987) (lf 1099005860212703282) (lf 3227987) (lf 3227987))) (node (node (lf 104465417232526) (lf 9297996768450533867548) (lf 104465417232526) (lf 104465417232526)) (node (lf 100949364644900102929465358) (lf 1044950569250865160) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104933028069) (lf 9076680874462378754074) (lf 139104933028069) (lf 139104933028069)) (lf 3383707))) (node (node (node (lf 918828892453732493) (lf 1080953531370700830) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416524441) (lf 76974471086088) (lf 12416524441) (lf 12416524441)) (node (lf 119311441748167) (lf 9002677718788222386190) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754468946108) (lf 130849266024486) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 84628054252200188107194376) (lf 963870386754863158) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325167) (lf 76968229961736) (lf 17114325167) (lf 17114325167)) (node (lf 6241820701) (lf 9002920913168100835342) (lf 6241820701) (lf 6241820701)) (node (lf 3424553) (lf 945864778902454314) (lf 3424553) (lf 3424553))) (node (node (lf 3691372583) (lf 7822122127965194256400) (lf 3691372583) (lf 3691372583)) (node (lf 114912455614661) (lf 111055640772616) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846250187) (lf 7748524305053594992660) (lf 16846250187) (lf 16846250187)) (node (lf 3318163) (lf 9224317900536851087428) (lf 3318163) (lf 3318163))) (node (node (lf 11879702701) (lf 8043555122140730982430) (lf 11879702701) (lf 11879702701)) (node (lf 1071970524325265550) (lf 639588115450806284) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 66528440148023) (lf 9224443978236673507354) (lf 66528440148023) (lf 66528440148023)) (lf 918823943845543952))) (node (node (node (lf 927837191354318991) (lf 1080956280485314600) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 94905178124558541550600218) (lf 10805690382) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385289) (lf 909805195020763150) (lf 5973385289) (lf 5973385289)) (node (lf 1153061708850118846) (lf 13153894438) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 119857371906203) (lf 1144016570873266234) (lf 119857371906203) (lf 119857371906203)) (node (lf 1564849) (lf 78068681129992) (lf 1564849) (lf 1564849)) (node (lf 778321) (lf 9224443971639603740686) (lf 778321) (lf 778321)) (node (lf 3506487) (lf 15972810794) (lf 3506487) (lf 3506487))) (node (node (lf 127555698294953) (lf 6346391615862070296604) (lf 127555698294953) (lf 127555698294953)) (node (lf 1486246157188956235) (lf 135247849406472) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1080995317913600174) (lf 9224470996535902896148) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3375473) (lf 127556637229126) (lf 3375473) (lf 3375473))) (node (node (lf 31339638579237) (lf 9371783745845017919518) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432137) (lf 9002677717688710758412) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955258445950812216) (lf 127550328487972) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 810737553325326360)))) (node (node (node (node (lf 13221666949) (lf 819744752848519196) (lf 13221666949) (lf 13221666949)) (node (lf 31339772796967) (lf 9150395803058917769260) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158341) (lf 9395585036) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827377979451) (lf 1071965570347876388) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 46732801155093) (lf 837765199141748782) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107357) (lf 10804871206) (lf 12685107357) (lf 12685107357)) (node (lf 67626206978123) (lf 909805195020812302) (lf 67626206978123) (lf 67626206978123)) (node (lf 3522833) (lf 1071984262045827110) (lf 3522833) (lf 3522833))) (node (node (lf 34636696870927) (lf 963883580894396494) (lf 34636696870927) (lf 34636696870927)) (node (lf 8412670172896167502018) (lf 1071938082556772360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1089999767986520226) (lf 945837291111497748) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3539273) (lf 1126008766681628722) (lf 3539273) (lf 3539273))) (node (node (lf 103365905588364) (lf 8043564128240474112028) (lf 103365905588364) (lf 103365905588364)) (node (lf 114362968260748) (lf 945864778902454280) (lf 114362968260748) (lf 114362968260748)) (node (lf 16846315731) (lf 1107970178647670810) (lf 16846315731) (lf 16846315731)) (node (lf 3219847) (lf 8781695129655400267858) (lf 3219847) (lf 3219847)))) (node (node (node (lf 24740957921293) (lf 783715955963707422) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825639449) (lf 8043735281518988918842) (lf 3825639449) (lf 3825639449)) (node (lf 1098997070630109380) (lf 9076842996352382992396) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9372076526007534436538) (lf 16778215460) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 12215107736) (lf 954862087988478004) (lf 12215107736) (lf 12215107736)) (node (lf 8523341879) (lf 945866983227408458) (lf 8523341879) (lf 8523341879)) (node (lf 138003407790235) (lf 8560172033800502018062) (lf 138003407790235) (lf 138003407790235)) (node (lf 3440927) (lf 127550328553514) (lf 3440927) (lf 3440927))) (node (node (lf 270353) (lf 1080983768276009050) (lf 270353) (lf 270353)) (node (lf 57729259987013) (lf 111055640756232) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621449384) (lf 909808493555761172) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3391829) (lf 1099009158747635762) (lf 3391829) (lf 3391829))) (node (node (lf 130854635823246) (lf 8043699236229295472668) (lf 130854635823246) (lf 130854635823246)) (node (lf 114912858300559) (lf 15570108424) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664461525) (lf 8560181047596826542106) (lf 139104664461525) (lf 139104664461525)) (lf 3506559))) (node (node (node (lf 25840603766799) (lf 774711505823563816) (lf 25840603766799) (lf 25840603766799)) (node (lf 1531963) (lf 8657387528) (lf 1531963) (lf 1531963)) (node (lf 14564384967) (lf 693632411296284686) (lf 14564384967) (lf 14564384967)) (node (lf 69826975227999) (lf 107756703334438) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 972878685320454292) (lf 1135007172595253302) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 516153) (lf 882782497342062600) (lf 516153) (lf 516153)) (node (lf 6376087639) (lf 9002956941965119864846) (lf 6376087639) (lf 6376087639)) (node (lf 3309867) (lf 945866977925742634) (lf 3309867) (lf 3309867))) (node (node (lf 22542605918217) (lf 8043492064049366286352) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906183) (lf 130849265991688) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129856700463) (lf 8560199058696801173524) (lf 62129856700463) (lf 62129856700463)) (node (lf 3473761) (lf 130855037943876) (lf 3473761) (lf 3473761))) (node (node (lf 11879686313) (lf 8043591150937750011934) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 7453124193896525578252) (lf 7583965263) (lf 7583965263)) (node (lf 140204444672215) (lf 111055640772644) (lf 140204444672215) (lf 140204444672215)) (lf 981874338628845584))) (node (node (node (lf 82209907356971112272592904) (lf 783720904101576748) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 137451705696443) (lf 88520618557460) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973286937) (lf 1098956382188896270) (lf 5973286937) (lf 5973286937)) (node (lf 1056881) (lf 1044943972181000230) (lf 1056881) (lf 1056881))) (node (node (lf 1286173) (lf 954873083104755784) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 9529573384) (lf 1548449) (lf 1548449)) (node (lf 1056857) (lf 81366679322644) (lf 1056857) (lf 1056857)) (node (lf 3506491) (lf 1108016358136594474) (lf 3506491) (lf 3506491))) (node (node (lf 32438747504683) (lf 6862900449926877265948) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053962173263995074) (lf 111055640870920) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 111225898279995991730552880) (lf 10335059994) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3482023) (lf 130855172161606) (lf 3482023) (lf 3482023))) (node (node (lf 29140480991253) (lf 8043735266125826129950) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027399313) (lf 84671790792716) (lf 14027399313) (lf 14027399313)) (node (lf 136905775554777) (lf 135247849406500) (lf 136905775554777) (lf 136905775554777)) (lf 900809545872900120)))) (node (node (node (node (lf 319503) (lf 918823944650850332) (lf 319503) (lf 319503)) (node (lf 65425170161703) (lf 9298113870836938735660) (lf 65425170161703) (lf 65425170161703)) (node (lf 102762974726248130400632852) (lf 1098955282677383180) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13946297033705294348346) (lf 13556596772) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 117108525703317) (lf 954858789453594670) (lf 117108525703317) (lf 117108525703317)) (node (lf 16980091061) (lf 1056806) (lf 16980091061) (lf 16980091061)) (node (lf 52232909840411) (lf 1071934784022069262) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424537) (lf 15972810790) (lf 3424537) (lf 3424537))) (node (node (lf 10551960966121102983182) (lf 1135020366734786638) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 8412670172895966150788) (lf 84665214124040) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 1098959680723795988) (lf 1908841) (lf 1908841)) (node (lf 3342667) (lf 1098989367538040882) (lf 3342667) (lf 3342667))) (node (node (lf 25841409253391) (lf 7379535384781250838556) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232104534087) (lf 1098987168514752520) (lf 52232104534087) (lf 52232104534087)) (node (lf 66528305913909) (lf 909811792090644506) (lf 66528305913909) (lf 66528305913909)) (node (lf 3375485) (lf 134155988795496) (lf 3375485) (lf 3375485)))) (node (node (node (lf 86321394720901) (lf 878304192522305566) (lf 86321394720901) (lf 86321394720901)) (node (lf 8120639513) (lf 9298140900131284402234) (lf 8120639513) (lf 8120639513)) (node (lf 1098997070629994644) (lf 137448349712396) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 14020102025499227619388) (lf 1126034055449444388) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14362787998) (lf 1116991674574110772) (lf 14362787998) (lf 14362787998)) (node (lf 12819325111) (lf 1098993765584617505) (lf 12819325111) (lf 12819325111)) (node (lf 137453651968154) (lf 8560181040999756775438) (lf 137453651968154) (lf 137453651968154)) (node (lf 3178789) (lf 135247849472042) (lf 3178789) (lf 3178789))) (node (node (lf 1319057) (lf 1117024659922944112) (lf 1319057) (lf 1319057)) (node (lf 57729259986953) (lf 130849265975304) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255299691) (lf 1098959680723894292) (lf 8255299691) (lf 8255299691)) (node (lf 3424599) (lf 8560181070686570725444) (lf 3424599) (lf 3424599))) (node (node (lf 3288719377) (lf 9298113862040845713436) (lf 3288719377) (lf 3288719377)) (node (lf 131405532717255) (lf 1126027458379579400) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298276040563618513076) (lf 8781559990880253329434) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 734173610343907344))) (node (node (node (lf 43433863667727) (lf 819747502097350696) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638576115755) (lf 137449758998536) (lf 34638576115755) (lf 34638576115755)) (node (lf 16577650899) (lf 8559982882616152113166) (lf 16577650899) (lf 16577650899)) (node (lf 115457138711704186097745982) (lf 127550328553510) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 50031738724379) (lf 927843788759089210) (lf 50031738724379) (lf 50031738724379)) (node (lf 499761) (lf 1044912086343319560) (lf 499761) (lf 499761)) (node (lf 6376054863) (lf 9003056021156922195982) (lf 6376054863) (lf 6376054863)) (node (lf 3522863) (lf 1107996566926999594) (lf 3522863) (lf 3522863))) (node (node (lf 31338833174537) (lf 5829873772398985314328) (lf 31338833174537) (lf 31338833174537)) (node (lf 1044949476249747652) (lf 3355787272) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 140203907735759) (lf 9224317874148572020756) (lf 140203907735759) (lf 140203907735759)) (node (lf 3162467) (lf 7748542346939895201862) (lf 3162467) (lf 3162467))) (node (node (lf 16174686377) (lf 7527109338470707314718) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 9076437672385918910476) (lf 5436448785) (lf 5436448785)) (node (lf 140204310192311) (lf 134148203528228) (lf 140204310192311) (lf 140204310192311)) (lf 1144003925214478352))) (node (node (node (lf 97316511015053) (lf 900814494413422636) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094124085) (lf 1044916484390002708) (lf 4094124085) (lf 4094124085)) (node (lf 16711885015) (lf 891790796242862094) (lf 16711885015) (lf 16711885015)) (node (lf 2105585) (lf 945866977925742630) (lf 2105585) (lf 2105585))) (node (node (lf 85837127663781805736280084) (lf 1117002669690388552) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9445588753034933305504) (lf 1125977980355592200) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777873) (lf 909808493555646484) (lf 1777873) (lf 1777873)) (node (lf 3440961) (lf 891820483057057842) (lf 3440961) (lf 3440961))) (node (node (lf 1342130966965370923) (lf 7822131141761518780444) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 42336231399437) (lf 130849266089992) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507191877809) (lf 945840589646381082) (lf 132507191877809) (lf 132507191877809)) (node (lf 3277173) (lf 9224480031222948347974) (lf 3277173) (lf 3277173))) (node (node (lf 64324987297813) (lf 9298140884738121613342) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033618231379) (lf 1044912086343516172) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775325369) (lf 115454224252964) (lf 136905775325369) (lf 136905775325369)) (lf 963859940656201752)))) (node (node (node (node (lf 2751668233) (lf 981874339434151964) (lf 2751668233) (lf 2751668233)) (node (lf 16577454263) (lf 9297996778346138517550) (lf 16577454263) (lf 16577454263)) (node (lf 119311307530389) (lf 9076680866765797359628) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204713140411) (lf 14093533220) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 954848893111279748) (lf 1116988376039227438) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 9298010295745849426076) (lf 127550328553505) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626072694811) (lf 891790796242960398) (lf 67626072694811) (lf 67626072694811)) (node (lf 3277083) (lf 1099009158747635750) (lf 3277083) (lf 3277083))) (node (node (lf 10671579279) (lf 1080980469741125716) (lf 10671579279) (lf 10671579279)) (node (lf 1468220762757857351) (lf 10334978056) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66527500509225) (lf 909808493555695636) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359055) (lf 1098993765584617522) (lf 3359055) (lf 3359055))) (node (node (lf 91277957943850287122169870) (lf 7896044218846057807900) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028197556239) (lf 1071967769371164680) (lf 61028197556239) (lf 61028197556239)) (node (lf 1675407238955171892) (lf 1071941381091901466) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3473789) (lf 137454926381166) (lf 3473789) (lf 3473789)))) (node (node (node (lf 112711552966797) (lf 954852741804097566) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622839) (lf 9298113888429124780108) (lf 16711622839) (lf 16711622839)) (node (lf 65427317907527) (lf 7305577264003856629774) (lf 65427317907527) (lf 65427317907527)) (node (lf 139105067245757) (lf 111055640805414) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10330428900450345582600) (lf 900819991971561526) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12819292335) (lf 1108019657409740916) (lf 12819292335) (lf 12819292335)) (node (lf 8389369947) (lf 7748542316153569624078) (lf 8389369947) (lf 8389369947)) (node (lf 3309861) (lf 1071964470836232234) (lf 3309861) (lf 3309861))) (node (node (lf 160532187676709) (lf 1144050655733727352) (lf 160532187676709) (lf 160532187676709)) (node (lf 57729796874249) (lf 2818883592) (lf 57729796874249) (lf 57729796874249)) (node (lf 8255266859) (lf 107762072190996) (lf 8255266859) (lf 8255266859)) (node (lf 3359067) (lf 7748542345840383574084) (lf 3359067) (lf 3359067))) (node (node (lf 7583703085) (lf 9371927859933582409756) (lf 7583703085) (lf 7583703085)) (node (lf 1071971074416656582) (lf 1126030756914511880) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9298276040562678857908) (lf 9224317877447106904090) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 810737552788455440))) (node (node (node (lf 113811198828687) (lf 927833893154439208) (lf 113811198828687) (lf 113811198828687)) (node (lf 67623924949035) (lf 78073982910478) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973401685) (lf 78067876003854) (lf 5973401685) (lf 5973401685)) (node (lf 140204310388927) (lf 135247849472038) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120407194837147) (lf 981891933633462330) (lf 120407194837147) (lf 120407194837147)) (node (lf 401441) (lf 693632409685573640) (lf 401441) (lf 401441)) (node (lf 6375989279) (lf 135249460641806) (lf 6375989279) (lf 6375989279)) (node (lf 3326259) (lf 15570108458) (lf 3326259) (lf 3326259))) (node (node (lf 89464347826477860678582308) (lf 8043492068447412797464) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1663051) (lf 115454224187400) (lf 1663051) (lf 1663051)) (node (lf 140203773485231) (lf 134150351650836) (lf 140203773485231) (lf 140203773485231)) (node (lf 3309923) (lf 9224281872839343685702) (lf 3309923) (lf 3309923))) (node (node (lf 168228903354419) (lf 8043618172535514284062) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448525) (lf 666609714020384780) (lf 14027448525) (lf 14027448525)) (node (lf 1144050111280234678) (lf 107756703268900) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 774708756306296856))) (node (node (node (lf 792721505079378060) (lf 963864889196724268) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 4094074925) (lf 891797397272313882) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 9529769998) (lf 14564368537) (lf 14564368537)) (node (lf 3482023) (lf 1107996566926999590) (lf 3482023) (lf 3482023))) (node (node (lf 103914386186389) (lf 954875282128011340) (lf 103914386186389) (lf 103914386186389)) (node (lf 1728707) (lf 81366679191560) (lf 1728707) (lf 1728707)) (node (lf 2900074) (lf 1071938082556903444) (lf 2900074) (lf 2900074)) (node (lf 3547567) (lf 1098986069003108402) (lf 3547567) (lf 3547567))) (node (node (lf 33538124898341) (lf 9150296715071022415900) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249052440094493458444) (lf 891820483057057800) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1153054011731607728) (lf 1125984577425555482) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3375481) (lf 9076843030437243453514) (lf 3375481) (lf 3375481))) (node (node (lf 134702591025301) (lf 7600959370658021179432) (lf 134702591025301) (lf 134702591025301)) (node (lf 120410953392339) (lf 76968632827916) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445854497302812360920) (lf 137447141163044) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 1134996726496591896))))) (node (node (node (node (node (lf 13020446852) (lf 774708756574732316) (lf 13020446852) (lf 13020446852)) (node (lf 134153036538004) (lf 9372062974519473537064) (lf 134153036538004) (lf 134153036538004)) (node (lf 1744981) (lf 1107962482066243596) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 1107993268392067108) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 1144008874291871788) (lf 1220629) (lf 1220629)) (node (lf 8389107741) (lf 127550328438817) (lf 8389107741) (lf 8389107741)) (node (lf 1794139) (lf 78068681359374) (lf 1794139) (lf 1794139)) (node (lf 3440913) (lf 1108000964973576230) (lf 3440913) (lf 3440913))) (node (node (lf 846764701413228684) (lf 1135019267223158860) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 178126521434181) (lf 945837291111350280) (lf 178126521434181) (lf 178126521434181)) (node (lf 1925283) (lf 81367216209940) (lf 1925283) (lf 1925283)) (node (lf 3211591) (lf 1071965570347876402) (lf 3211591) (lf 3211591))) (node (node (lf 11812577420) (lf 8043555121041219354652) (lf 11812577420) (lf 11812577420)) (node (lf 114912724033677) (lf 1107993268392067080) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662547) (lf 945840589646413850) (lf 16443662547) (lf 16443662547)) (node (lf 3506553) (lf 9076870052035007725642) (lf 3506553) (lf 3506553)))) (node (node (node (lf 40134926016521) (lf 1144003926019784732) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825655833) (lf 8043681238323460374586) (lf 3825655833) (lf 3825655833)) (node (lf 119311307415701) (lf 127552744914956) (lf 119311307415701) (lf 119311307415701)) (node (lf 9372081034555501002938) (lf 1099005860212703268) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 14429708441) (lf 900818892459933748) (lf 14429708441) (lf 14429708441)) (node (lf 8523341883) (lf 1098986069003108385) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855819) (lf 1071934784022134798) (lf 138003407855819) (lf 138003407855819)) (node (lf 3522845) (lf 108856349179946) (lf 3522845) (lf 3522845))) (node (node (lf 270367) (lf 1117010366271782998) (lf 270367) (lf 270367)) (node (lf 117661570228418) (lf 3355738120) (lf 117661570228418) (lf 117661570228418)) (node (lf 132506789159081) (lf 1125981278890704916) (lf 132506789159081) (lf 132506789159081)) (node (lf 3277139) (lf 1108013059601662002) (lf 3277139) (lf 3277139))) (node (node (lf 130854635831471) (lf 9371783744745506291740) (lf 130854635831471) (lf 130854635831471)) (node (lf 100949364644900102929432590) (lf 14093533192) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028053) (lf 9224254827052323602458) (lf 139104933028053) (lf 139104933028053)) (lf 3408255))) (node (node (node (lf 918828892453707908) (lf 1116982328389730334) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16711622825) (lf 2416189448) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415315) (lf 693632410356760590) (lf 135804250415315) (lf 135804250415315)) (node (lf 140754468896956) (lf 134148203560998) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 12416393365) (lf 981884785264377910) (lf 12416393365) (lf 12416393365)) (node (lf 17114325151) (lf 76968364179464) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 9076707889463073259534) (lf 8389369933) (lf 8389369933)) (node (lf 3522857) (lf 13288128554) (lf 3522857) (lf 3522857))) (node (node (lf 1324087980348211239) (lf 8043483056850111528976) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 119310502125765) (lf 115454224154632) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 8781541973183208931348) (lf 1957999) (lf 1957999)) (node (lf 3375457) (lf 127556503011396) (lf 3375457) (lf 3375457))) (node (node (lf 11879702697) (lf 6862972508620426952734) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 639588115719241740) (lf 1712209) (lf 1712209)) (node (lf 69826975031351) (lf 2818883620) (lf 69826975031351) (lf 69826975031351)) (lf 927831143100301328))) (node (node (node (lf 113261375897743) (lf 1116985077504344104) (lf 113261375897743) (lf 113261375897743)) (node (lf 138001394393243) (lf 1071934785297694734) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901717) (lf 1044913185855143950) (lf 8120901717) (lf 8120901717)) (node (lf 1056895) (lf 1071964470836232230) (lf 1056895) (lf 1056895))) (node (node (lf 981886983952629915) (lf 918844286085726280) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564833) (lf 882783596853706760) (lf 1564833) (lf 1564833)) (node (lf 1056863) (lf 693635709831168020) (lf 1056863) (lf 1056863)) (node (lf 3522871) (lf 16375513130) (lf 3522871) (lf 3522871))) (node (node (lf 15570698409) (lf 6420178592157042720796) (lf 15570698409) (lf 15570698409)) (node (lf 1486246157188972619) (lf 137447141097480) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1144045712696787118) (lf 84665751076890) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3408241) (lf 8781695123058330501190) (lf 3408241) (lf 3408241))) (node (node (lf 33538661834789) (lf 8043681222930297585694) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948557) (lf 693631310845132812) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955258445145505848) (lf 344100) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 819744752580083736)))) (node (node (node (node (lf 122889) (lf 837759151358033948) (lf 122889) (lf 122889)) (node (lf 34638307680295) (lf 9297969755648862617644) (lf 34638307680295) (lf 34638307680295)) (node (lf 46734814781461) (lf 1071933684510441484) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727732002875) (lf 1098987168514752548) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 46732801187861) (lf 900815593925050414) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091067) (lf 115459526115366) (lf 16980091067) (lf 16980091067)) (node (lf 51133398212635) (lf 945833992576647182) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293461) (lf 1099005860212703270) (lf 3293461) (lf 3293461))) (node (node (lf 52228882915343) (lf 981897979403911246) (lf 52228882915343) (lf 52228882915343)) (node (lf 7822338331541218279556) (lf 1098959680723648520) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 1044916484390043668) (lf 16443580645) (lf 16443580645)) (node (lf 3162443) (lf 945866977925742642) (lf 3162443) (lf 3162443))) (node (node (lf 1433647) (lf 6862999529118679597084) (lf 1433647) (lf 1433647)) (node (lf 112713499443340) (lf 1044943972181000200) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007157) (lf 1125984577425588250) (lf 2007157) (lf 2007157)) (node (lf 3244411) (lf 9003056058540317540434) (lf 3244411) (lf 3244411)))) (node (node (node (lf 42333143965709) (lf 810737553727979550) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639541) (lf 8043744288718243676218) (lf 8120639541) (lf 8120639541)) (node (lf 972894631594852500) (lf 130851279847436) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2072701) (lf 1099009158747635748) (lf 2072701) (lf 2072701))) (node (node (lf 14362591384) (lf 963869287243235380) (lf 14362591384) (lf 14362591384)) (node (lf 4228243487) (lf 1044946175029739594) (lf 4228243487) (lf 4228243487)) (node (lf 137453652033738) (lf 107761669537806) (lf 137453652033738) (lf 137453652033738)) (node (lf 3473695) (lf 409642) (lf 3473695) (lf 3473695))) (node (node (lf 1319071) (lf 1117012565295038554) (lf 1319071) (lf 1319071)) (node (lf 40136939708425) (lf 115454224138248) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992018976014504) (lf 945837291111596052) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3424597) (lf 1108016358136594482) (lf 3424597) (lf 3424597))) (node (node (lf 1450033) (lf 9298077833243826683932) (lf 1450033) (lf 1450033)) (node (lf 131405666967751) (lf 1071984262045827080) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104664461493) (lf 9076689881661633511450) (lf 139104664461493) (lf 139104664461493)) (lf 3539327))) (node (node (node (lf 43432789811215) (lf 783718705078321192) (lf 43432789811215) (lf 43432789811215)) (node (lf 67624059232307) (lf 127550328414216) (lf 67624059232307) (lf 67624059232307)) (node (lf 16577667287) (lf 7305604285601620901902) (lf 16577667287) (lf 16577667287)) (node (lf 115457138711704186634747998) (lf 108856349179942) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1269787) (lf 1144014371850010678) (lf 1269787) (lf 1269787)) (node (lf 516145) (lf 891789696731021320) (lf 516145) (lf 516145)) (node (lf 6376087631) (lf 9224317870850037137422) (lf 6376087631) (lf 6376087631)) (node (lf 3326251) (lf 13556596778) (lf 3326251) (lf 3326251))) (node (node (lf 57727112241189) (lf 7527046280379342618640) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 134148203528200) (lf 128107132035269) (lf 128107132035269)) (node (lf 61030076637231) (lf 115458653700116) (lf 61030076637231) (lf 61030076637231)) (node (lf 3490145) (lf 134153572876356) (lf 3490145) (lf 3490145))) (node (node (lf 11879686289) (lf 6863008537417445982238) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 78074720927756) (lf 5436465169) (lf 5436465169)) (node (lf 140204444672183) (lf 127550328455204) (lf 140204444672183) (lf 140204444672183)) (lf 1080953530431176720))) (node (node (node (lf 82209907429036952849072140) (lf 810742501865848876) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 137451571470490) (lf 882786895388745748) (lf 137451571470490) (lf 137451571470490)) (node (lf 8120901657) (lf 78068144455694) (lf 8120901657) (lf 8120901657)) (node (lf 2105599) (lf 13288128550) (lf 2105599) (lf 2105599))) (node (node (lf 15944730714125) (lf 963880282359513160) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515697) (lf 1071934784021839880) (lf 1515697) (lf 1515697)) (node (lf 729121) (lf 81367216193556) (lf 729121) (lf 729121)) (node (lf 3350935) (lf 1126030756914511914) (lf 3350935) (lf 3350935))) (node (node (lf 58827026571307) (lf 7379409283991684235292) (lf 58827026571307) (lf 58827026571307)) (node (lf 1053962173398212802) (lf 115454224252936) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161131920359472) (lf 1125984577425539098) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3506545) (lf 135253218738246) (lf 3506545) (lf 3506545))) (node (node (lf 64324987412517) (lf 8043744273325080887326) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948497) (lf 9224065668171392303116) (lf 16174948497) (lf 16174948497)) (node (lf 136905775554745) (lf 137447141097508) (lf 136905775554745) (lf 136905775554745)) (lf 918823944382414872)))) (node (node (node (node (lf 581647) (lf 927831143905607708) (lf 581647) (lf 581647)) (node (lf 11437512784544570728498) (lf 9298140892434703007788) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 102762974726248130400518164) (lf 1107962482066341900) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13946306040904549089338) (lf 1107996566926999588) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 117110136316053) (lf 963865988708352046) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992669) (lf 2105382) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195803) (lf 1098956382188945422) (lf 67626341195803) (lf 67626341195803)) (node (lf 3473689) (lf 16375513126) (lf 3473689) (lf 3473689))) (node (node (lf 10551960982613844549658) (lf 1144027565989544014) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1630279) (lf 84665750994952) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 1125981278890672148) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375437) (lf 1126010965704917042) (lf 3375437) (lf 3375437))) (node (node (lf 61026049810471) (lf 7527109337371195686940) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197556295) (lf 945866977925742600) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727329169461) (lf 945840589646479386) (lf 68727329169461) (lf 68727329169461)) (node (lf 3391869) (lf 135255500439656) (lf 3391869) (lf 3391869)))) (node (node (node (lf 95118293082253) (lf 900809546275553310) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639157) (lf 9371927876426256826426) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 9076870017950147264524) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658288700) (lf 3355787302) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253401) (lf 1135006073083625524) (lf 1253401) (lf 1253401)) (node (lf 12819325103) (lf 1108013059601661985) (lf 12819325103) (lf 12819325103)) (node (lf 1126020317460381850) (lf 108861181181966) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195173) (lf 909834881834975274) (lf 3195173) (lf 3195173))) (node (node (lf 29140078370853) (lf 1135039058432458864) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120437257) (lf 134148203511816) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960523) (lf 1125981278890770452) (lf 7449960523) (lf 7449960523)) (node (lf 3473751) (lf 108864805060676) (lf 3473751) (lf 3473751))) (node (node (lf 7583703087) (lf 8855419025868775440412) (lf 7583703087) (lf 7583703087)) (node (lf 113813078204559) (lf 16778215432) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298276040563618382004) (lf 9076707896060143026202) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 756694357259911184))) (node (node (node (lf 96217938927759) (lf 837761900606865448) (lf 96217938927759) (lf 96217938927759)) (node (lf 34638576115739) (lf 666609719321985036) (lf 34638576115739) (lf 34638576115739)) (node (lf 16577650887) (lf 8781343811501069385742) (lf 16577650887) (lf 16577650887)) (node (lf 115457138711701987074490430) (lf 409638) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 50031738740763) (lf 954865386523361338) (lf 50031738740763) (lf 50031738740763)) (node (lf 499745) (lf 9395339272) (lf 499745) (lf 499745)) (node (lf 8523604055) (lf 9076842997451894620174) (lf 8523604055) (lf 8523604055)) (node (lf 3162419) (lf 1126010965704917034) (lf 3162419) (lf 3162419))) (node (node (lf 57727112241161) (lf 6862891440528599253016) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874296258756) (lf 107756703268872) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 140203907735727) (lf 8781695095570539806740) (lf 140203907735727) (lf 140203907735727)) (node (lf 3195235) (lf 8560199086184591867974) (lf 3195235) (lf 3195235))) (node (node (lf 16174686353) (lf 7600896314765679738910) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 666609713080860684) (lf 7583965257) (lf 7583965257)) (node (lf 1144050661371822294) (lf 135247849373732) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 734172511369134104))) (node (node (node (lf 114908697059469) (lf 918828892922937388) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094124077) (lf 10805739540) (lf 4094124077) (lf 4094124077)) (node (lf 14564384921) (lf 909805195020779534) (lf 14564384921) (lf 14564384921)) (node (lf 3252619) (lf 13556596774) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280076) (lf 1135017068199903304) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 693635708220506120) (lf 1614019) (lf 1614019)) (node (lf 1777825) (lf 945837291111481364) (lf 1777825) (lf 1777825)) (node (lf 3473729) (lf 909834881834975282) (lf 3473729) (lf 3473729))) (node (node (lf 1417261) (lf 7895918118056491204636) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 134148203626504) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789224625) (lf 10335076378) (lf 132506789224625) (lf 132506789224625)) (node (lf 3211639) (lf 8781596046065551425610) (lf 3211639) (lf 3211639))) (node (node (lf 93089501971846011145191444) (lf 9371927861033094037534) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 185823237144659) (lf 9395535884) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641238745) (lf 127550328553508) (lf 136905641238745) (lf 136905641238745)) (lf 981874339165716504)))) (node (node (node (node (lf 4899151881) (lf 981891931620196380) (lf 4899151881) (lf 4899151881)) (node (lf 135252682408119) (lf 9371783754641110941742) (lf 135252682408119) (lf 135252682408119)) (node (lf 134704470319301) (lf 108861046964236) (lf 134704470319301) (lf 134704470319301)) (node (lf 139105067032763) (lf 1098993765584617508) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 954862087519273109) (lf 1135002774548742190) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1564735) (lf 1318962) (lf 1564735) (lf 1564735)) (node (lf 67626072629275) (lf 909805195020877838) (lf 67626072629275) (lf 67626072629275)) (node (lf 3375389) (lf 1108016358136594470) (lf 3375389) (lf 3375389))) (node (node (lf 12819095707) (lf 1117009266760155220) (lf 12819095707) (lf 12819095707)) (node (lf 118211393167559) (lf 1107970178647539720) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621361844068098120) (lf 945837291111530516) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3457359) (lf 1126015363751493682) (lf 3457359) (lf 3457359))) (node (node (lf 91277957943850287122137102) (lf 8043618171436002656284) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197523471) (lf 1098989367538040840) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104933028083) (lf 1098962979258777626) (lf 139104933028083) (lf 139104933028083)) (node (lf 3506557) (lf 9224471046013926146158) (lf 3506557) (lf 3506557)))) (node (node (node (lf 774704907479523460) (lf 963859941058854942) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416622761) (lf 88520216551438) (lf 12416622761) (lf 12416622761)) (node (lf 12618104422856315822162) (lf 7453151216593801478158) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140754468946164) (lf 115454224187430) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10330573015638421438472) (lf 918834390481076278) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12819292319) (lf 1126035157578367094) (lf 12819292319) (lf 12819292319)) (node (lf 6241869853) (lf 8560199055398266290190) (lf 6241869853) (lf 6241869853)) (node (lf 3326245) (lf 1098986069003108394) (lf 3326245) (lf 3326245))) (node (node (lf 30239724216359) (lf 1144052854756982908) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135164195684672269221896) (lf 3355754504) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7181262891) (lf 8781532965983954173972) (lf 7181262891) (lf 7181262891)) (node (lf 3391835) (lf 8560199085085080240196) (lf 3391835) (lf 3391835))) (node (node (lf 3288670225) (lf 6862945487022662680606) (lf 3288670225) (lf 3288670225)) (node (lf 936862535504150670) (lf 1126035154961088520) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023543) (lf 134150754304026) (lf 2023543) (lf 2023543)) (lf 819744752043212816))) (node (node (node (lf 95668115996815) (lf 954855490918711336) (lf 95668115996815) (lf 95668115996815)) (node (lf 67623924949019) (lf 78073983025166) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401673) (lf 78068144439310) (lf 5973401673) (lf 5973401673)) (node (lf 1153061709118619886) (lf 137447141163046) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 120409073885339) (lf 1080966176089964602) (lf 120409073885339) (lf 120409073885339)) (node (lf 96718788214909369626001440) (lf 78067741605896) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 137448483930126) (lf 8523603999) (lf 8523603999)) (node (lf 3375413) (lf 1071984262045827114) (lf 3375413) (lf 3375413))) (node (node (lf 89464347826477860678582280) (lf 7822176175558769311768) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 50033081294923) (lf 127550328487944) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203773255855) (lf 135249863294996) (lf 140203773255855) (lf 140203773255855)) (node (lf 3342691) (lf 8781596043866528170054) (lf 3342691) (lf 3342691))) (node (node (lf 168229171789875) (lf 8855274911780210950174) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448521) (lf 7231790286609372577804) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 108856349114404) (lf 2039929) (lf 2039929)) (lf 878296495538143256))) (node (node (node (lf 936836693155233932) (lf 981879287706239020) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 4094074909) (lf 10805788698) (lf 4094074909) (lf 4094074909)) (node (lf 16711885001) (lf 1071934784022036494) (lf 16711885001) (lf 16711885001)) (node (lf 3514795) (lf 1126010965704917030) (lf 3514795) (lf 3514795))) (node (node (lf 103914386186381) (lf 963882481382768716) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 81367216062472) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1098959680723779604) (lf 1925349) (lf 1925349)) (node (lf 3178821) (lf 1107993268392067122) (lf 3178821) (lf 3178821))) (node (node (lf 24741897609229) (lf 9297870667660967264284) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249052440094493409292) (lf 909834881834975240) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 9445818464106941382832) (lf 84665751126042) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3408249) (lf 130855440597066) (lf 3408249) (lf 3408249))) (node (node (lf 134702859460757) (lf 9150485872852442087464) (lf 134702859460757) (lf 134702859460757)) (node (lf 981902380739748034) (lf 882782497342275596) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9445854497302812360888) (lf 945863679390810148) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1144003925751349272))))) (node (node (node (node (node (lf 10000375941) (lf 783715955829489692) (lf 10000375941) (lf 10000375941)) (node (lf 1098981675520925844) (lf 6862999537914772619308) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 48933972369477) (lf 1125976880844161036) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827377979499) (lf 1044943972181000228) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 29139004497941) (lf 810743601377476654) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107381) (lf 294945) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978131) (lf 882783596853936142) (lf 67626206978131) (lf 67626206978131)) (node (lf 3457297) (lf 1126015363751493670) (lf 3457297) (lf 3457297))) (node (node (lf 846764701413179532) (lf 1144026466477916236) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 178126521466949) (lf 1044916484389896200) (lf 178126521466949) (lf 178126521466949)) (node (lf 1990819) (lf 882786895388786708) (lf 1990819) (lf 1990819)) (node (lf 3424585) (lf 1098987168514752562) (lf 3424585) (lf 3424585))) (node (node (lf 103365905588364) (lf 9297933718055750565916) (lf 103365905588364) (lf 103365905588364)) (node (lf 114362968260804) (lf 1126007667169984520) (lf 114362968260804) (lf 114362968260804)) (node (lf 16846348531) (lf 10335109146) (lf 16846348531) (lf 16846348531)) (node (lf 3539321) (lf 9076897073632771997770) (lf 3539321) (lf 3539321)))) (node (node (node (lf 40134926082057) (lf 756694358199435294) (lf 40134926082057) (lf 40134926082057)) (node (lf 8120639543) (lf 8043699252721969889338) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771093) (lf 8781695091172493295628) (lf 134704738771093) (lf 134704738771093)) (node (lf 9372081034554964132026) (lf 1108013059601661988) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14429905049) (lf 918833290969448500) (lf 14429905049) (lf 14429905049)) (node (lf 4228309039) (lf 945864784204152902) (lf 4228309039) (lf 4228309039)) (node (lf 120410684874907) (lf 1098956382189010958) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359007) (lf 111055640870954) (lf 3359007) (lf 3359007))) (node (node (lf 270365) (lf 1135024764781297750) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 107756703219720) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 882786895388885012) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293523) (lf 16375513138) (lf 3293523) (lf 3293523))) (node (node (lf 130853696299150) (lf 8043681221830785957916) (lf 130853696299150) (lf 130853696299150)) (node (lf 114912858300615) (lf 1098993765584617480) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104933028021) (lf 7453376403172240179226) (lf 139104933028021) (lf 139104933028021)) (lf 3441023))) (node (node (node (lf 1171471) (lf 1134996726899245086) (lf 1171471) (lf 1171471)) (node (lf 16711622809) (lf 2550407176) (lf 16711622809) (lf 16711622809)) (node (lf 14564384979) (lf 693632410490978318) (lf 14564384979) (lf 14564384979)) (node (lf 2089087) (lf 135247849406502) (lf 2089087) (lf 2089087))) (node (node (lf 14563877013) (lf 1080963977066709046) (lf 14563877013) (lf 14563877013)) (node (lf 9371806279240076607646) (lf 76968632614920) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241755165) (lf 9224281842053018107918) (lf 6241755165) (lf 6241755165)) (node (lf 3244331) (lf 1107994367903711274) (lf 3244331) (lf 3244331))) (node (node (lf 1384489) (lf 6198817656675055681552) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 127550328455176) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826572574799) (lf 9002902902068126203924) (lf 69826572574799) (lf 69826572574799)) (node (lf 3408225) (lf 8781695121958818873412) (lf 3408225) (lf 3408225))) (node (node (lf 11879702673) (lf 8043564129339985739806) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 639588116256112652) (lf 5436465229) (lf 5436465229)) (node (lf 1684415537923154006) (lf 3355754532) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 954852740864573456))) (node (node (node (lf 1187857) (lf 1134999476013858856) (lf 1187857) (lf 1187857)) (node (lf 138001528610971) (lf 1098956383061966862) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385241) (lf 9529753614) (lf 5973385241) (lf 5973385241)) (node (lf 1056893) (lf 1098986069003108390) (lf 1056893) (lf 1056893))) (node (node (lf 119859250954395) (lf 918844288233209928) (lf 119859250954395) (lf 119859250954395)) (node (lf 1548473) (lf 891790796242665480) (lf 1548473) (lf 1548473)) (node (lf 778273) (lf 9002704743684521541652) (lf 778273) (lf 778273)) (node (lf 3359035) (lf 16778215466) (lf 3359035) (lf 3359035))) (node (node (lf 15570763945) (lf 6641539521041959993372) (lf 15570763945) (lf 15570763945)) (node (lf 120410416455883) (lf 107756703334408) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 909811792090529818) (lf 1974385) (lf 1974385)) (node (lf 3441009) (lf 9003056051943247773766) (lf 3441009) (lf 3441009))) (node (node (lf 33538661834773) (lf 8043699237328807100446) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027432081) (lf 693631311247785996) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955257345633878072) (lf 130849266024484) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 837759151089598488)))) (node (node (node (node (lf 319497) (lf 878304192388087836) (lf 319497) (lf 319497)) (node (lf 65425170161715) (lf 8043618180232095678508) (lf 65425170161715) (lf 65425170161715)) (node (lf 64327135158293) (lf 1125976880844193804) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727731871803) (lf 1107994367903711268) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1243039680132481045) (lf 918829992434565166) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12685058221) (lf 127550328455201) (lf 12685058221) (lf 12685058221)) (node (lf 67626206978075) (lf 1044913185855193102) (lf 67626206978075) (lf 67626206978075)) (node (lf 3375385) (lf 1108013059601661990) (lf 3375385) (lf 3375385))) (node (node (lf 52231030431771) (lf 1080977171206242382) (lf 52231030431771) (lf 52231030431771)) (node (lf 8412634141899923931268) (lf 1107966880112607240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 9932423188) (lf 15638241477) (lf 15638241477)) (node (lf 3244363) (lf 13556596786) (lf 3244363) (lf 3244363))) (node (node (lf 26941189349415) (lf 8043591149838238384156) (lf 26941189349415) (lf 26941189349415)) (node (lf 114362968211596) (lf 13288128520) (lf 114362968211596) (lf 114362968211596)) (node (lf 68727597867093) (lf 882790193923768346) (lf 68727597867093) (lf 68727597867093)) (node (lf 3277179) (lf 9224480037820018114642) (lf 3277179) (lf 3277179)))) (node (node (node (lf 42334217707533) (lf 819744752982736926) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825541145) (lf 8855419042361449857082) (lf 3825541145) (lf 3825541145)) (node (lf 1098997070630109332) (lf 134149814779916) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 68727732084797) (lf 1108016358136594468) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14362787992) (lf 981883685752750132) (lf 14362787992) (lf 14362787992)) (node (lf 8523341871) (lf 13557309514) (lf 8523341871) (lf 8523341871)) (node (lf 120410617757850) (lf 8781532962685419290638) (lf 120410617757850) (lf 120410617757850)) (node (lf 3490079) (lf 130849266090026) (lf 3490079) (lf 3490079))) (node (node (lf 1319069) (lf 1135026963804553306) (lf 1319069) (lf 1319069)) (node (lf 57730333745223) (lf 127550328438792) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117020815994978472) (lf 1044916484390141972) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3359063) (lf 1108019656671526962) (lf 3359063) (lf 3359063))) (node (node (lf 3288719405) (lf 8043708243428550230044) (lf 3288719405) (lf 3288719405)) (node (lf 114912858267791) (lf 1099005860212703240) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104664330421) (lf 9224263834251578359834) (lf 139104664330421) (lf 139104664330421)) (lf 734170311808974864))) (node (node (node (lf 43433863553039) (lf 878297596123529256) (lf 43433863553039) (lf 43433863553039)) (node (lf 33539064422427) (lf 2105352) (lf 33539064422427) (lf 33539064422427)) (node (lf 135804116164807) (lf 7453178238191565750286) (lf 135804116164807) (lf 135804116164807)) (node (lf 115457138711704186634747966) (lf 111055640870950) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 32437673631771) (lf 900822190994817082) (lf 32437673631771) (lf 32437673631771)) (node (lf 516129) (lf 909804095508938760) (lf 516129) (lf 516129)) (node (lf 8523604059) (lf 127552879132686) (lf 8523604059) (lf 8523604059)) (node (lf 3359023) (lf 1071967769371164714) (lf 3359023) (lf 3359023))) (node (node (lf 26940786663433) (lf 8043618164838932889616) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906181) (lf 135247849373704) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826438094895) (lf 8781596016378737475604) (lf 69826438094895) (lf 69826438094895)) (node (lf 3514795) (lf 137452107808836) (lf 3514795) (lf 3514795))) (node (node (lf 16174686381) (lf 8043600158137004769310) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 8781289767206029213708) (lf 5436448841) (lf 5436448841)) (node (lf 136905775308983) (lf 311332) (lf 136905775308983) (lf 136905775308983)) (lf 1116982327450206224))) (node (node (node (lf 82209907429036952849072136) (lf 819749701120606252) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 137451705688218) (lf 909815645347594260) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564384981) (lf 78068681326606) (lf 14564384981) (lf 14564384981)) (node (lf 2105597) (lf 1071965570347876390) (lf 2105597) (lf 2105597))) (node (node (lf 51129237069845) (lf 981894680869027912) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515681) (lf 1098956382188716040) (lf 1515681) (lf 1515681)) (node (lf 663585) (lf 882786895388770324) (lf 663585) (lf 663585)) (node (lf 3375425) (lf 1108019656671526954) (lf 3375425) (lf 3375425))) (node (node (lf 1342130966160048171) (lf 7526983236581629083676) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1679437) (lf 127550328553480) (lf 1679437) (lf 1679437)) (node (lf 132507192074449) (lf 84665751093274) (lf 132507192074449) (lf 132507192074449)) (node (lf 3539313) (lf 137452242026566) (lf 3539313) (lf 3539313))) (node (node (lf 64324987412501) (lf 8855419026968287068190) (lf 64324987412501) (lf 64324987412501)) (node (lf 8855378520966094717072) (lf 76968364376076) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136905775456473) (lf 108856349179940) (lf 136905775456473) (lf 136905775456473)) (lf 927831143637172248)))) (node (node (node (node (lf 581671) (lf 954852741669879836) (lf 581671) (lf 581671)) (node (lf 11437512784544570728486) (lf 9298276000423524368428) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 119311307530437) (lf 1125976880844259340) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204713140459) (lf 1126010965704917028) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 117110136348821) (lf 981880387217866798) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091053) (lf 344097) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694859) (lf 1107963581577904142) (lf 67626072694859) (lf 67626072694859)) (node (lf 3490073) (lf 16509747238) (lf 3490073) (lf 3490073))) (node (node (lf 86441664369572614550798350) (lf 963886879429279828) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 47834058006599) (lf 891797393312530440) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 81367216242708) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391821) (lf 14093533234) (lf 3391821) (lf 3391821))) (node (node (lf 61026049810447) (lf 7600896313666168111132) (lf 61026049810447) (lf 61026049810447)) (node (lf 43435743043599) (lf 1044946171204288520) (lf 43435743043599) (lf 43435743043599)) (node (lf 1675407239156768820) (lf 1044919782925025306) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3416479) (lf 9003083092232709718120) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112710479126669) (lf 918823944785068062) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639145) (lf 8855365006862502707272) (lf 12416639145) (lf 12416639145)) (node (lf 48934106587207) (lf 9076897039547911536652) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102025499227422780) (lf 107756703268902) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 31337759285257) (lf 1144013272338382900) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819325087) (lf 16510099574) (lf 12819325087) (lf 12819325087)) (node (lf 6241869909) (lf 8781541969884674048014) (lf 6241869909) (lf 6241869909)) (node (lf 3227941) (lf 945863679390810154) (lf 3227941) (lf 3227941))) (node (node (lf 160531650773029) (lf 1144046257687216240) (lf 160531650773029) (lf 160531650773029)) (node (lf 48933166948361) (lf 135247849357320) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960491) (lf 7305793440084505690132) (lf 7449960491) (lf 7449960491)) (node (lf 3490135) (lf 8781541999571487998020) (lf 3490135) (lf 3490135))) (node (node (lf 3288703017) (lf 9150566931048665137180) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717199) (lf 1099009158747635720) (lf 131405532717199) (lf 131405532717199)) (node (lf 9150688575524852891828) (lf 9224281848650087874586) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 774708755769425936))) (node (node (node (lf 113810124972175) (lf 900812295390167080) (lf 113810124972175) (lf 113810124972175)) (node (lf 67624193450011) (lf 9395511308) (lf 67624193450011) (lf 67624193450011)) (node (lf 1108004270019068102) (lf 9076491716680959082510) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140204578889967) (lf 130849266090022) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1270064576834289691) (lf 963872585778118714) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 466993) (lf 1107962482066030600) (lf 466993) (lf 466993)) (node (lf 6376054815) (lf 130851414065166) (lf 6376054815) (lf 6376054815)) (node (lf 3277107) (lf 1098993765584617514) (lf 3277107) (lf 3277107))) (node (node (lf 26940786647049) (lf 8043483061248158040088) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044953874766045382) (lf 108856349114376) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 132507191861423) (lf 9003056024455457079316) (lf 132507191861423) (lf 132507191861423)) (node (lf 3228003) (lf 111063962566726) (lf 3228003) (lf 3228003))) (node (node (lf 8855234388183685070992) (lf 7822257243650597011486) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436416017) (lf 666609713215078412) (lf 5436416017) (lf 5436416017)) (node (lf 1144050661371822262) (lf 137447141064740) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 734173610880778264))) (node (node (node (lf 114910844559503) (lf 927836092177694764) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094124061) (lf 1098959680723755028) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 945833992576614414) (lf 14564368585) (lf 14564368585)) (node (lf 3350935) (lf 1071967769371164710) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736230924) (lf 1144024267454660680) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630403) (lf 81366276538376) (lf 1630403) (lf 1630403)) (node (lf 1712289) (lf 1044916484390027284) (lf 1712289) (lf 1712289)) (node (lf 3506497) (lf 1044942872669356082) (lf 3506497) (lf 3506497))) (node (node (lf 26941055131685) (lf 8043492070646436053020) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132458639373) (lf 135247849472008) (lf 51132458639373) (lf 51132458639373)) (node (lf 1153054011731804368) (lf 1071941381091803162) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3252619) (lf 9076743951245441122378) (lf 3252619) (lf 3252619))) (node (node (lf 93091568025198314593337364) (lf 6862963506918730334248) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 185823505580115) (lf 1098955282677268492) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905641238713) (lf 409636) (lf 136905641238713) (lf 136905641238713)) (lf 1080953530968047640)))) (node (node (node (node (lf 4899282953) (lf 1080953531236483100) (lf 4899282953) (lf 4899282953)) (node (lf 1515577) (lf 8043618184630142189620) (lf 1515577) (lf 1515577)) (node (lf 117112149942421) (lf 8560199054298754662412) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204578660539) (lf 1126015363751493668) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 954862087250813060) (lf 1144009973803499566) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4228341815) (lf 135247849472033) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825608357357961290) (lf 945833992576712718) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3391773) (lf 1126030756914511910) (lf 3391773) (lf 3391773))) (node (node (lf 12819095695) (lf 1135023665269669972) (lf 12819095695) (lf 12819095695)) (node (lf 963883583378350274) (lf 1125984577425457160) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 136905372803301) (lf 9932455956) (lf 136905372803301) (lf 136905372803301)) (node (lf 3539279) (lf 15570108466) (lf 3539279) (lf 3539279))) (node (node (lf 131403519221903) (lf 8855274910680699322396) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465414) (lf 1107996566926999560) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104664576213) (lf 7453367395972985421850) (lf 139104664576213) (lf 139104664576213)) (node (lf 3539325) (lf 9224480053213180903534) (lf 3539325) (lf 3539325)))) (node (node (node (lf 918820095555379332) (lf 981874339568369694) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416622745) (lf 88520619204628) (lf 12416622745) (lf 12416622745)) (node (lf 12618104419557713788998) (lf 7748299121773691174926) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1153060609606975676) (lf 127550328487974) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10330573028833030774804) (lf 927841589735833654) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 17114325175) (lf 639588113840177160) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 111060204470286) (lf 6241820749) (lf 6241820749)) (node (lf 3211559) (lf 1126007667169984554) (lf 3211559) (lf 3211559))) (node (node (lf 3154452519) (lf 5829873768000938803216) (lf 3154452519) (lf 3154452519)) (node (lf 99135754527527676485877768) (lf 107756703236104) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846282987) (lf 9002893894868871446548) (lf 16846282987) (lf 16846282987)) (node (lf 3440987) (lf 9224281871739832057924) (lf 3440987) (lf 3440987))) (node (node (lf 7583703081) (lf 8043537107742221467678) (lf 7583703081) (lf 7583703081)) (node (lf 1071971074416656526) (lf 5682236762817187397644) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 69827109511255) (lf 137449289236506) (lf 69827109511255) (lf 69827109511255)) (lf 837759150552727568))) (node (node (node (lf 113260302041231) (lf 963862690173468712) (lf 113260302041231) (lf 113260302041231)) (node (lf 67623924883483) (lf 945833995731091470) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901719) (lf 78068681310222) (lf 8120901719) (lf 8120901719)) (node (lf 1153061709118619838) (lf 945863679390810150) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 120409073901723) (lf 1116994973108994106) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564861) (lf 78067875823624) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 9003083042754686468110) (lf 778333) (lf 778333)) (node (lf 3391797) (lf 1099005860212703274) (lf 3391797) (lf 3391797))) (node (node (lf 89464347826477860678565896) (lf 8043618169236979400728) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12175328519692063703115) (lf 344072) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1144046262788374734) (lf 9003083046053221351444) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3211625) (lf 9076743949046417866822) (lf 3211625) (lf 3211625))) (node (node (lf 168229171806259) (lf 9150422816960100646942) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948559) (lf 81373255860236) (lf 16174948559) (lf 16174948559)) (node (lf 66528440393833) (lf 111055640805412) (lf 66528440393833) (lf 66528440393833)) (lf 783715955561054232))) (node (node (node (lf 7674638256168252850316) (lf 1080958479508570156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107765) (lf 2550431777) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 1098956382188912654) (lf 14564270233) (lf 14564270233)) (node (lf 3547567) (lf 14093533222) (lf 3547567) (lf 3547567))) (node (node (lf 103914386137229) (lf 981896879892283468) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 882786895388639240) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 1107966880112738324) (lf 1990885) (lf 1990885)) (node (lf 3260741) (lf 1126007667169984562) (lf 3260741) (lf 3260741))) (node (node (lf 33538124849165) (lf 9371657643955939688476) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082885) (lf 1044942872669356040) (lf 114912724082885) (lf 114912724082885)) (node (lf 1153054011328954544) (lf 882790193923702810) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3424633) (lf 134153975529546) (lf 3424633) (lf 3424633))) (node (node (lf 103366442524820) (lf 7822338313941447966760) (lf 103366442524820) (lf 103366442524820)) (node (lf 1089988771796639938) (lf 891789696731234316) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 9445854497302812229816) (lf 1044942872669356068) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 734173611149213724))))) (node (node (node (node (node (lf 13221601413) (lf 810737553593761820) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 7822230229749414133804) (lf 1499191) (lf 1499191)) (node (lf 51132995625029) (lf 76969169731596) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827377979483) (lf 13288128548) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 46731190542357) (lf 819750800632234030) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107373) (lf 135247849357345) (lf 12685107373) (lf 12685107373)) (node (lf 51133398278171) (lf 891790796242894862) (lf 51133398278171) (lf 51133398278171)) (node (lf 3490065) (lf 15570108454) (lf 3490065) (lf 3490065))) (node (node (lf 1302559) (lf 954876381639639118) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 9932275720) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 891794094777745428) (lf 1597603) (lf 1597603)) (node (lf 3457353) (lf 1107994367903711282) (lf 3457353) (lf 3457353))) (node (node (lf 12617883788) (lf 6862972507520915324956) (lf 12617883788) (lf 12617883788)) (node (lf 936861435992506508) (lf 909835981346619400) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577880275) (lf 1071941381091835930) (lf 16577880275) (lf 16577880275)) (node (lf 3187075) (lf 9224480033421971603530) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155085) (lf 774708756708950046) (lf 1155085) (lf 1155085)) (node (lf 3825639465) (lf 8043708259921224646714) (lf 3825639465) (lf 3825639465)) (node (lf 134704470204565) (lf 9003056020057410568204) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298289549712696230074) (lf 16375513124) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429905055) (lf 927840490224205876) (lf 14429905055) (lf 14429905055)) (node (lf 4228309023) (lf 13288874054) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855771) (lf 7453367389375915655182) (lf 138003407855771) (lf 138003407855771)) (node (lf 3408159) (lf 115454224252970) (lf 3408159) (lf 3408159))) (node (node (lf 270361) (lf 1144031964036055126) (lf 270361) (lf 270361)) (node (lf 48933166964805) (lf 108856349065224) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117024664621449416) (lf 891794094777843732) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3342675) (lf 16778215474) (lf 3342675) (lf 3342675))) (node (node (lf 1071961176731410574) (lf 7822338307344378200092) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405666967755) (lf 1108000964973576200) (lf 131405666967755) (lf 131405666967755)) (node (lf 136905641074869) (lf 7748524308352129875994) (lf 136905641074869) (lf 136905641074869)) (lf 3473791))) (node (node (node (lf 2080514063) (lf 1144003926154002462) (lf 2080514063) (lf 2080514063)) (node (lf 9150418326558640242840) (lf 8657354760) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804250415303) (lf 693632410759413774) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827243729007) (lf 137447141097510) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 14564139161) (lf 1116992774085738550) (lf 14564139161) (lf 14564139161)) (node (lf 516157) (lf 76969169485832) (lf 516157) (lf 516157)) (node (lf 8389369885) (lf 8781596013080202592270) (lf 8389369885) (lf 8389369885)) (node (lf 3260715) (lf 1126008766681628714) (lf 3260715) (lf 3260715))) (node (node (lf 26940786663461) (lf 6862900443329807499280) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035271) (lf 311304) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826572574767) (lf 7748542319452104507412) (lf 69826572574767) (lf 69826572574767)) (node (lf 3440993) (lf 9076843027138708570180) (lf 3440993) (lf 3440993))) (node (node (lf 16174686383) (lf 6862999530218191224862) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 7305550241306580729868) (lf 5436465225) (lf 5436465225)) (node (lf 1684415537855774774) (lf 107756703236132) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 963859940119330832))) (node (node (node (lf 9346855575561) (lf 1144006675268616232) (lf 9346855575561) (lf 9346855575561)) (node (lf 104466222637210) (lf 81366410862612) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901705) (lf 1071934784022020110) (lf 8120901705) (lf 8120901705)) (node (lf 1056889) (lf 1107993268392067110) (lf 1056889) (lf 1056889))) (node (node (lf 119859250970779) (lf 927851485340483656) (lf 119859250970779) (lf 119859250970779)) (node (lf 1548465) (lf 1044913185854963720) (lf 1548465) (lf 1548465)) (node (lf 761945) (lf 81366410887188) (lf 761945) (lf 761945)) (node (lf 3391803) (lf 1099009158747635754) (lf 3391803) (lf 3391803))) (node (node (lf 127555698294953) (lf 6715326497336932417564) (lf 127555698294953) (lf 127555698294953)) (node (lf 1053955576194228418) (lf 108856349179912) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 13577380161132323012656) (lf 945840589646364698) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3457393) (lf 9076843028238220197958) (lf 3457393) (lf 3457393))) (node (node (lf 64325524299827) (lf 8043708244528061857822) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948553) (lf 693631311784656908) (lf 16174948553) (lf 16174948553)) (node (lf 136905775554793) (lf 134148203560996) (lf 136905775554793) (lf 136905775554793)) (lf 878304192119652376)))) (node (node (node (node (lf 581641) (lf 900809546141335580) (lf 581641) (lf 581641)) (node (lf 65424633258023) (lf 9150539918246993887276) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135043605) (lf 9395650572) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827243499579) (lf 945866977925742628) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 99516339658901) (lf 927837191689322542) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685058205) (lf 311329) (lf 12685058205) (lf 12685058205)) (node (lf 52232909905947) (lf 9529802766) (lf 52232909905947) (lf 52232909905947)) (node (lf 3408153) (lf 1126027458379579430) (lf 3408153) (lf 3408153))) (node (node (lf 10551816850933027127310) (lf 1117005968225271886) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8412670170696942895236) (lf 1125981278890524680) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 1071938082556919828) (lf 16443547845) (lf 16443547845)) (node (lf 3293515) (lf 1071967769371164722) (lf 3293515) (lf 3293515))) (node (node (lf 34637770743847) (lf 6863008536317934354460) (lf 34637770743847) (lf 34637770743847)) (node (lf 1695823) (lf 1071965570347876360) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 891797393312727066) (lf 68727597867061) (lf 68727597867061)) (node (lf 3342715) (lf 130857453863016) (lf 3342715) (lf 3342715)))) (node (node (node (lf 42334217805837) (lf 837759151492251678) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639529) (lf 9150566947541339553850) (lf 8120639529) (lf 8120639529)) (node (lf 1098995421161226388) (lf 135249326424076) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14020102025499227619420) (lf 1108019656671526948) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 117659959279768) (lf 1080962877555081268) (lf 117659959279768) (lf 117659959279768)) (node (lf 8523341855) (lf 1071967769371164705) (lf 8523341855) (lf 8523341855)) (node (lf 137453652033690) (lf 9076680867865308987406) (lf 137453652033690) (lf 137453652033690)) (node (lf 3522847) (lf 134148203626538) (lf 3522847) (lf 3522847))) (node (node (lf 1319065) (lf 1144034163059310682) (lf 1319065) (lf 1319065)) (node (lf 48933166964745) (lf 294920) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 9932521492) (lf 1925227) (lf 1925227)) (node (lf 3408215) (lf 7748524331441874059332) (lf 3408215) (lf 3408215))) (node (node (lf 3288719401) (lf 8043735265026314502172) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967695) (lf 1108013059601661960) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298276040563618513108) (lf 111061009776666) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 734172510832263184))) (node (node (node (lf 3154370575) (lf 810740302842593320) (lf 3154370575) (lf 3154370575)) (node (lf 67624059232283) (lf 135248588226568) (lf 67624059232283) (lf 67624059232283)) (node (lf 14430134471) (lf 7748326143371455447054) (lf 14430134471) (lf 14430134471)) (node (lf 115457138711704186634616894) (lf 115454224252966) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 50029859676187) (lf 918836589504331834) (lf 50029859676187) (lf 50029859676187)) (node (lf 1056831) (lf 945832893064773640) (lf 1056831) (lf 1056831)) (node (lf 6376087583) (lf 8781695092272004923406) (lf 6376087583) (lf 6376087583)) (node (lf 3457327) (lf 1098989367538040874) (lf 3457327) (lf 3457327))) (node (node (lf 57727649128487) (lf 7822320286348798918672) (lf 57727649128487) (lf 57727649128487)) (node (lf 972891882211819716) (lf 137447141064712) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 132507192090799) (lf 9002956945263654748180) (lf 132507192090799) (lf 132507192090799)) (node (lf 3539297) (lf 9224480030123436720196) (lf 3539297) (lf 3539297))) (node (node (lf 11879653521) (lf 7379535385880762466334) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 9002650696090946486284) (lf 7583965261) (lf 7583965261)) (node (lf 140204310421719) (lf 130849265991716) (lf 140204310421719) (lf 140204310421719)) (lf 1134996725959720976))) (node (node (node (lf 82209907429036952849055752) (lf 837764099630121004) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1548349) (lf 945837291111456788) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 882783596853903374) (lf 14564384969) (lf 14564384969)) (node (lf 2105593) (lf 1107994367903711270) (lf 2105593) (lf 2105593))) (node (node (lf 85835946946058649289785356) (lf 1080973872671359048) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1450145) (lf 1107963581577674760) (lf 1450145) (lf 1450145)) (node (lf 106390194915959185433296928) (lf 891794094777729044) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408193) (lf 1126034055449444394) (lf 3408193) (lf 3408193))) (node (node (lf 1342130966965354539) (lf 7600770212876601507868) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 51132458688581) (lf 409608) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507192074417) (lf 909811792090546202) (lf 132507192074417) (lf 132507192074417)) (node (lf 3178869) (lf 9076870049835984470086) (lf 3178869) (lf 3178869))) (node (node (lf 33538661720085) (lf 9150566932148176764958) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 76969169682444) (lf 1728595) (lf 1728595)) (node (lf 136905775456441) (lf 111055640870948) (lf 136905775456441) (lf 136905775456441)) (lf 954852741401444376)))) (node (node (node (node (lf 1677860873) (lf 963859940924637212) (lf 1677860873) (lf 1677860873)) (node (lf 16577405111) (lf 8043618181331607306286) (lf 16577405111) (lf 16577405111)) (node (lf 134704738771155) (lf 107761535320076) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204713140443) (lf 1044950569250865188) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 810733705035423876) (lf 1080959579020197934) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16980091037) (lf 1318954) (lf 16980091037) (lf 16980091037)) (node (lf 50033349713947) (lf 1125977980355821582) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522841) (lf 16778215462) (lf 3522841) (lf 3522841))) (node (node (lf 10551960982613844549646) (lf 981901277938794580) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 5839118407) (lf 1044919782924828680) (lf 5839118407) (lf 5839118407)) (node (lf 62129453998121) (lf 882786895388819476) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457357) (lf 1071972167417741362) (lf 3457357) (lf 3457357))) (node (node (lf 61026049777679) (lf 7822257242551085383708) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232104534031) (lf 13556596744) (lf 52232104534031) (lf 52232104534031)) (node (lf 1675405039931916340) (lf 10335174682) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3441021) (lf 9076870068527682142312) (lf 3441021) (lf 3441021)))) (node (node (node (lf 112711552868493) (lf 927831144039825438) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639129) (lf 8043735291414593568844) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003847) (lf 666610813532012558) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020102025498824769596) (lf 108856349114406) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 48929945329673) (lf 837769597188259894) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114325179) (lf 16778535034) (lf 17114325179) (lf 17114325179)) (node (lf 6241869901) (lf 9076689875064563744782) (lf 6241869901) (lf 6241869901)) (node (lf 3260709) (lf 13153894442) (lf 3260709) (lf 3260709))) (node (node (lf 160532187643941) (lf 1135043456478969976) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259970569) (lf 137447141048328) (lf 57729259970569) (lf 57729259970569)) (node (lf 8255266891) (lf 8560172037099036901396) (lf 8255266891) (lf 8255266891)) (node (lf 3539287) (lf 9076689904751377694788) (lf 3539287) (lf 3539287))) (node (node (lf 3288702993) (lf 9298140883638609985564) (lf 3288702993) (lf 3288702993)) (node (lf 131405532684431) (lf 1108016358136594440) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298262528114529304756) (lf 8781596019677272358938) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 783715955024183312))) (node (node (node (lf 113811198713999) (lf 918826693899681832) (lf 113811198713999) (lf 113811198713999)) (node (lf 32439015923739) (lf 693632416597884942) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777753) (lf 9224065669270903930894) (lf 1777753) (lf 1777753)) (node (lf 140204578824383) (lf 134148203626534) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 102815008792731) (lf 981886984287633466) (lf 102815008792731) (lf 102815008792731)) (node (lf 1056825) (lf 1125976880843948040) (lf 1056825) (lf 1056825)) (node (lf 8523604047) (lf 134149948997646) (lf 8523604047) (lf 8523604047)) (node (lf 3309875) (lf 1126015363751493674) (lf 3309875) (lf 3309875))) (node (node (lf 57727112224777) (lf 6862900447727854010392) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874766045380) (lf 111055640805384) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 140203773485263) (lf 130851816718356) (lf 140203773485263) (lf 140203773485263)) (node (lf 3260771) (lf 9076707920249398837318) (lf 3260771) (lf 3260771))) (node (node (lf 32439284441139) (lf 7896044219945569435678) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 666609713483513868) (lf 7583965201) (lf 7583965201)) (node (lf 1117028513516011702) (lf 3355787300) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 756694357796782104))) (node (node (node (lf 114910844559501) (lf 954857689941966892) (lf 114910844559501) (lf 114910844559501)) (node (lf 8389107771) (lf 88521021112346) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 1044913185855160334) (lf 16711885013) (lf 16711885013)) (node (lf 3449251) (lf 1098989367538040870) (lf 3449251) (lf 3449251))) (node (node (lf 86322065875085) (lf 927853684363739212) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 81366410756104) (lf 1663171) (lf 1663171)) (node (lf 140751985574048) (lf 9932406804) (lf 140751985574048) (lf 140751985574048)) (node (lf 3522881) (lf 13153894450) (lf 3522881) (lf 3522881))) (node (node (lf 26941055131661) (lf 8855148809891132719132) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344237589254090412032012) (lf 137447141163016) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1153054011731804336) (lf 1107970178647638042) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 3277175) (lf 8781695125257353756746) (lf 3277175) (lf 3277175))) (node (node (lf 93091568025198314593222676) (lf 8043618178033072422952) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 185823505596499) (lf 1107962482066227212) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905641107641) (lf 135247849472036) (lf 136905641107641) (lf 136905641107641)) (lf 1116982327987077144)))) (node (node (node (node (lf 22541666230281) (lf 1116982328255512604) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825655861) (lf 9297996781644673400884) (lf 3825655861) (lf 3825655861)) (node (lf 134704470319253) (lf 111060070252556) (lf 134704470319253) (lf 134704470319253)) (node (lf 9372081034555501134042) (lf 15570108452) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 954862087519248516) (lf 819754099167117364) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4228341807) (lf 945863679390810145) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961242) (lf 1044913185855258638) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3473693) (lf 1126034055449444390) (lf 3473693) (lf 3473693))) (node (node (lf 855771900802187406) (lf 1144030864524427348) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 113263121064130) (lf 2550431752) (lf 113263121064130) (lf 113263121064130)) (node (lf 136905372803273) (lf 1071938082556952596) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162451) (lf 1071984262045827122) (lf 3162451) (lf 3162451))) (node (node (lf 131404458745999) (lf 9150422815860589019164) (lf 131404458745999) (lf 131404458745999)) (node (lf 100948774286038799349235726) (lf 1126010965704917000) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664576181) (lf 7748515301152875118618) (lf 139104664576181) (lf 139104664576181)) (node (lf 3359103) (lf 9224480056511715786868) (lf 3359103) (lf 3359103)))) (node (node (node (lf 918828891648401540) (lf 981891931754414110) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16711622837) (lf 137449759055994) (lf 16711622837) (lf 16711622837)) (node (lf 12618104422856315822150) (lf 8781316789903305113614) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1153060609606975676) (lf 344102) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10330573028833030774792) (lf 954863187500105782) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819226783) (lf 666609712007053320) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 8781559984283183562766) (lf 8389369941) (lf 8389369941)) (node (lf 3326247) (lf 909835981346619434) (lf 3326247) (lf 3326247))) (node (node (lf 3691323431) (lf 6862891436130552741904) (lf 3691323431) (lf 3691323431)) (node (lf 99135754527527676485861384) (lf 108856349081608) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040943819) (lf 9224254823753788719124) (lf 16040943819) (lf 16040943819)) (node (lf 3490139) (lf 9076743947946906239044) (lf 3490139) (lf 3490139))) (node (node (lf 7583703057) (lf 6862963501421172195358) (lf 7583703057) (lf 7583703057)) (node (lf 1071971074416623758) (lf 639588115316588556) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 69827109511223) (lf 9076870025646728658970) (lf 69827109511223) (lf 69827109511223)) (lf 900809545336029200))) (node (node (node (lf 113261375783055) (lf 981877088682983464) (lf 113261375783055) (lf 113261375783055)) (node (lf 94905178124558541550665754) (lf 9529729038) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401625) (lf 891790796242845710) (lf 5973401625) (lf 5973401625)) (node (lf 1153061709118554302) (lf 1044942872669356070) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 102265185861787) (lf 1135009371618508858) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564857) (lf 78068144259080) (lf 1564857) (lf 1564857)) (node (lf 778329) (lf 9076870019049658892302) (lf 778329) (lf 778329)) (node (lf 3359031) (lf 1108013059601661994) (lf 3359031) (lf 3359031))) (node (node (lf 12349472937) (lf 6198817663272125448220) (lf 12349472937) (lf 12349472937)) (node (lf 1486246156383649867) (lf 130849266024456) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1144046262788374702) (lf 9076897043945958047764) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3285391) (lf 9224317901636362715206) (lf 3285391) (lf 3285391))) (node (node (lf 1482805) (lf 9297996769550045495326) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 8781316788803793485836) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445950943320) (lf 115454224187428) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 878297595049787416))) (node (node (node (lf 936845490254913678) (lf 1116987276527599660) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4094009373) (lf 8657387556) (lf 4094009373) (lf 4094009373)) (node (lf 16711884953) (lf 1107963581577871374) (lf 16711884953) (lf 16711884953)) (node (lf 3375377) (lf 1071972167417741350) (lf 3375377) (lf 3375377))) (node (node (lf 720662262378037388) (lf 1080976071694614604) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1459212463857270853) (lf 891794094777597960) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1876131) (lf 1125981278890655764) (lf 1876131) (lf 1876131)) (node (lf 3293509) (lf 909835981346619442) (lf 3293509) (lf 3293509))) (node (node (lf 103365905588364) (lf 8043537106642709839900) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912724082829) (lf 13153894408) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577896691) (lf 891797393312661530) (lf 16577896691) (lf 16577896691)) (node (lf 3449251) (lf 135253487173706) (lf 3449251) (lf 3449251))) (node (node (lf 134153036562613) (lf 8043699242826365239336) (lf 134153036562613) (lf 134153036562613)) (node (lf 1089990970819895490) (lf 1044912086343532556) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 9445854497302006923448) (lf 13153894436) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 878288799225069596))))))
set_option maxRecDepth 524288 in
private def p42766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b2a866c5351dc9432e21b90c9892a431e1b18ff507ed06a60cb81951c6d06960d282e103511b363d086cc8ecf0f5c27787490ed21d9c82f4a938d6204d2526ca4d152541461fc85ae9f5b0464073478d890609247ea47338e361da439947778ebe1dda3c5c75f0f191ac627c90510d61127624e864f0e7e1d343d446138c263eb43c550c582f605ba861c42b0b5d1e3e08c80b08d971b2c30986eb0f1d1d5e3ab83f6a17b14e485e50c18a723eba85fc11900c51d6e3ad84f8a17b09747d750bb8a763e8a339c53b0ce5284e5068609142542e6025804d138942de0928087045a030285ac021036e00a4842459d8b3a16a428450b38cd206f428b856a820b13cc147810486a70fac0e9807e86a30d442788352a1630a5c320502b87b240aa857c3e109ed15a63348568a15b0fa403e463f8b5a18fa855c66d047e16942fe50a9825a0412853c2830c6941de23783db09ed261609183c500a21bbe2779077022d18de13e8665035a261437786368677118417e833aa14b117c05e50a3825200ac26280f4a143049413f802901e9427e17482e707ca00d404046378cca12fc2c986369a4f07ac0f88d26a13b160c17c841f07fd426e118846b0d0b13bc34280bc82bb08bc0ae470982be14a2344c6890df21c22838c087098241c284cc76b0d0f1d34343507b837e0f5c0354377896e0dda827c57f1467142c284467b824a0a0c263867b20f527ce092904e93c3049c118846b017a41f42f249b98f361a863a686a08ddf1e4c37749a38a1e14224bec9e11372268c069897c93c327cc4f080cf1465425e17a85089f530c1c1c646af85ea160c7d4467d8cfa1aba84ac515045e3fa67f4856a93e7034406689f2a12709740b7508f824a423a848c463024a08c4043908f81821a74078508d8506131c31990590bc1422e115812508d6021405e5071824e41c2844c2db017e1bc4348c77f0d21421e37882daa08f411c16d5085824e030403790838d221dfc34146e38cfa1b8a36fc7a10dbd42067fe80f2a0ff08c42f080c120fb1e0c34ac74d0d2941ee14180f4a0bb163c82e507989de01ac33c8748a0ef1a943a146858d221dfc3a346798cf21a1283ac7610d4b1e84352507380120c42838c0c10d3a03d23b9c7890ee541be2938160a0db1254826506b812a16ba36ec58f04fa07d42f286dd0f2a1dea834c30520a7414c09b47038cfa1a2218cc3190e0613e2833c20b1fd5419637d83048ea31d4427c4fa389f23e8c1af469d8d3a1e5434747078cf21d9a2dcc7810b671da438344fd8b7213f42d95063810610c2361c67d0d8541860028002a0bf06fc1eb856aa0bb09f431b505b8506131c2f2863720b31dec3c9c7950f25415e20887290ef5415618287010d7604e2829c6b90dff1d0437f46978cfa1a5a37dc4f90df641463c38750a09f131c14180f10cf71a8433d879b0c6d413612c8fd492970464070475586e205ec033894a8d8b113c822467382da1b1433987550a7613e2825c66b09ed2616152821f05b526064c0827704e626124c0c98105022682824c2db0bc6411e33b86f0a08b0bd4191434f87c20d3a821cffd01e9406e277901b082540fe277903f0c9d41062778ff1207f40443a1503d825a13da3cfc79f0f421e4281dc12d05120ac41785039a04e12b281bc2eb206b0b7c0d05033838206121a7c307069d40c623a842ca05f0bcc1ed902309ee0d9423a83108afb19c41f3857ca05b19c42be502b86ca0eea814c6ef05b53e9627c8fa502d9408e1ed902309ed409e1fd83fd0b1212c2812c36507110c3e179830ea02f405c16d502386860eea810c2f50005407e2c285d2940719f43a7477d8cc6199c50146778cee1df27fec4ef0d3a1e543a240ef9ffa03ba0f9c29d03e5407609680390205406e3a287298f2a1ca23a5c67b0e9613ba80cc2db1fe2405e37690118f421e7a70ec3650959385670e84971c2907ce138821f03ae0b6c80881f2a02b1e5436e501383ee0b6c808c6dd0f2a1bba807c47b0bfd403612d8ea0a017143418750098a4a1802803c1c9051a05fa802c5410709400e2c28508a0030a340ff4fff87c20c1c1ab4ffd8d420b6c33d86f49ff7195c2b14ff98562099a7fbc6990d8f1d7c3634ff58e1a1c82329c66309a6194a372c7a10dc90dde1ad8376863b0bd418e4ff38cc6135c3294ff18cc6194a7f7c665098e0b6c07a86ef1fdb1e5434e4feb8cd215a47f4c2db0ece1da4379472d8f421cb27f3c7610e331e8438c47538ea613e27dcc38f1f7519d633a86ca8eeb14ec1b18fb902e11afe33a86be8e1b1dd438646b58d8a04d433986b49fcb10247eb46bb8cea1aea7f1c5351f5d3f8617b800707020c427efc3051fbb3ecc38f4fdb8012000a392c7410e491d5e3ab84f89fb3164c7ebc4f907ea1d5e3ab87238ebe1c8a7eac3f703ba3f4e39287410dad3f461078fbf89f23efc0ee4fcf841e07727e6c75709f13f2e09c86d31f931e1c3584fc79f863f167df84f89f8707ac0ed4fa39f461c327e0c4f903b63efe3ab8fbd8ebe1b527d3cfa702dd3eee7da83629f731b24387c7410e1d3ede00380029f6b3eb43864a4d801a2932385c70b1f671e1c37d4fb1860e0e12381c7530f121c0a7d7c4f91f4a05c27d6c6731f571d5427c4fa9889e10027d3c4f91f4b1b147d1c7750ea91af63c486bc9f430f4c0de85170ad1) (ReplayFast.packedGroup 6 0x8484251898dfe0c0a18cc5bd06314206141802b2101461e004830ca30b1de4808864ea307049413f802f21014606089867d09dd45fe3a48750a2fb07c409b517b8a761b1a8bcc3f9095543ce29d90f2a2ef14ec7d750f3a1e60d7a8bac44f080145ce192915c8d971b2c0b8517187f210a27d1c3711f4545be43088670a8e212a8b6c89d0a8a225a35ac6b502dd45ae35281168dbb08ac36e51698f261d0a8b3cfa12132402a018c0df0062016a37dc6fb0605459612c8fbea2c712541fb4757892a1d5a7e2cfc503b145861b284aaa2bf114c822515d88a60c827d2c1931f49456e38387a686f71c541bd51598e361e9a549c17b1525455e2ad8660a2ab08e42ff42d582521d1c3a286790d2201b416a80c0a2a703fc081828f013945461448102a29f0afc08f514d848203228a5c589094e0ffa8a4c2b9228f08dc10d51458c661e4c8145143809a01b28a0c2b504cd44fe2538fb2a27b158c1ee902ca27700547785139850a099a89bd02d05ce190a89ac00d15a13f9e1d18fe70ad144ce2c091318b5a189a897c00d16cd44b61078142a2570f8c816512988aa02aa893c4091a2144960e68578a2470cac58b501787ba0c7a7d5d0170ca11c3624b8fab09f21c343929026a2430034575511f8ac2074c02f511d80162cfa88dc3f3064a10cc19050f3a1e61c4288cc44f0d8a0c841ed9118a1fb003c87e511986420d2427b5117875643c288ac621057a1982889c6292223187c1458642a21f0a44321510d847217f2884d1090079442e1d58347063d44261498180a20f106c1875105889e0c82881c50f08360c4228dc5dd0a354176192905ca20314ac29382430bf941fe287830c9f671624200472180e200ea38fc1f90b690bfe1f987210e3e1c347d9835f20fe0bfa87fc53d146543f60058c5ea1f70f8c2bc4309868a439418f838f06123e8a871c3dd0af10c26286843306da438c18450f9852e189a87bc40d07e528ce2c08a32a1eb07140d150f38cea05b2878c341063d18961a2831e8c47189428086229c13005470450ef801e2b0a876c6ad05b543ae33b87a4a1d31ab437450e78e361d1a872c3450641438e201905aa19b143486684f8a1c311c42fe50cd8e1e1c941af836d219a0c2286fc1eb03b1437610d90db846e02aa86cc3371629435e097812b0155435613290b4a0b7416c27c50cd88060fca85bc7070ad109961318264a16b160429e86290c4e195c31c82f0a16707b40ec50b187ca01fa132c26505e142b623f809ca14f0a5c85450718ef61e4c319505da0ba0c7a813d02706c610cc83850a5892e0c7c190838f08660d8c7fa9026a1371c9435c5095876e0c7a848c2950c8542360f48fcaa0ff0c941c7831e9fbf102c7ef4fcb9f9607624d1c2f30b02268a4c2c2ab130941ee3a587a88b8b0c9418f451b8b8a146c32285650ab941c61c79044a0bb0e3c1af505b8e4a0fca7efcfdf07e5410e07b80e48e170d7c38582fea04f125c1fb5009838a01fa7f7c1bd21292786092904281df049407747a187aa42d23cac66521191e26093909a8dbb199436e47878cca416a3bfc66720fd1dc617c90268edf04947f7476988ca41c23afc4c121211d7623290b68e9b199c4f0433b879a0cea3a0c12721491cfe33290a68df3199c82e466f8cde40222f2c6670bc9178e33385e28bbf199c2ef40f3824a03ca078c12501e103d609280f48c9f198c32746518cc61942325c6630c951936331864c80d304a403445e18cce1782318c6650c6101be094806e80d704a4035456b8cd215aa060c127018102ee09380ba817b049c05e40b9824e02e205fc127017d18ce33286328c5f199431746358cca18d22b3c6690acd1b4637c86d08d471be435147358e9a1cfa375c74d0e691ab63a686ac8db31bac36c468b8e821a2a38dc7690e351c5e3b487168d9f1da436747318efe1cc2395c77f0e551c163bf87048e771e5439d47158f2a1c52373c7950dcd1ce63d087388eb31d7c3b846998ebe1a623a7c7890eb91d263c3876e89f31d6427c44ef8e9e13ba3a3c74909dd1d163a384ee8e871d1427746f58e8613ba16dc6f505b51bce37982da893b19942668607097212727dbc2f31f6d044609181108227048c089411582460452087c123021d01b6094806c822f048c08b50738a624332336c3d3216518fe336863ea01f19bc807505f8cda42c280ec1312159402e094907a9f4319a482f4a0385e641ca1a7c475069d19c6179900a810304c4040407b826201ea03cc13100f101fe098807e820304b4080430d85e60c3203ec13100f903fe09680fe820704b4081436785ee0d9a2bdc6710af515e633885788aef19c42bb45758ce215d2185c2f306150c46179831087fb0be41fe43fb85f20fea335c6691f410c26179830886430bd4190431f85ea0c7a1ffc2f907fd100617c840086d70bdc1b540c9825e03221b4c2f706d1190e33686428c0319bc30046618cd619822ffc66f0bfd17f633785fc8bf719bc2fd45f98cde17e208fc12b023d197e335865e8cbb19ac32e465b8cd6196a320c66d0c8118f6336863c8c7719b431d435382620d4a378c29320391b060ad82db0de21dfc36046f785b613bc50186f6a1a700345b746ed8dda0b6a36ac2db0df21bda363c1dd02e21b1c36a50d182320172191c2f5076e0c8a09ac16d027a04d2867c5370a72)) (q (ReplayFast.packedGroup 6 0x4ac4a383d70796276c2a889d292a704ac096812f12a6033c4ab431985960b3c249848d0256048409684f505de11ac302874b0a221dac816856713b6033c4ce424f8c060b8c16a865f0a860ba432081310256048427a82ef025e0c648168955049e27644a68a3112ba28bc5168665050608c423581bf07ae286438186970daa042412ad00b01d602f2127c13102560484127825512b203344f789f1129246cc4f6495582620484096812f133626dc4da894312aa26cc12782552367199411881bf07ae1b5450cc76d0acd0c6630182e305aa19742dd865f05d219042888a19063128ae2a18131025a250c91783cb136615444d64a1984ba2a5a509c0cd098e27c24acc12b025a04bc4ac80cd12a91816333823108d6464c2f143198a8604c40958121025a04bc4ec894d1462266c4ae8a2f0cca131c118846b0bc61e043c18707245e28b42a88a2709b20f2c3a542d585d2180c32081310256048409684f505de04bc4be86632366498c4ec894d1462266c4ae84db098e49bc18c81b7037e06ec0d88a13145a27dc50c9125205a14842918555145e288c513846b00420f54025874705aa19e40758068863304b44cd82e90c06190451884c7050604ac4ec84db055e04bc4ae8131129a198c09084f505de49cc16d86d50f563fc42dd9275145a40b418c8a2f0a3e288c1ea84690ded0c66096899b05d2180c3208a31098e181409589d909b604bc4ae8131129a198c09085bd08d628ac3a583d50796288c18c8a2706362a9a93ac1210daa1db4097895d0262253427982ed07ae48bc37b851108d617fc51752738256276426d82af025e2574098894d0cc613cc1768121045a088c118822913ee28845178a1d24e228b41eb92730bfe495c2dd85cd14523fc4515845920f549ce28885250ad2288c3b584690e9549c627a82ef0a4240b2937c2e90c061904095812d12fa46cc93184f505de150c2bc8a2d0a8e2864936c2ef05c6068a935c06d24d319e43795267844649968768116a36704ac096860f0c1246ca931c12b025a181c860d0c113bd498690c82f09c03498467d840b1c014986204840d19d94636928918c951b08f40498a4b88f20322522ca8d1496052c5224a8d8292055c5464a9d852e02448544a87953a07ac543525f88c616342f0525d81b2040a92dc65d21fe198292cc0392151495e11f85a70c0149560e58080a4a71084178525186420f6c822524f851a07f2819c295206549361b483d906d5492e1ee857aa493060c43951138a82444a923c3d90b123ecc8f283fea48b102c1fa5243883211141fd52418a7e0daa91fc2a104c243a408a519985da04ac171812f01524664055523d8caa157291dc13102560ecc02e52398bce16c291bc0f102261a9434d5235817a48ce3489086a4230a0c319468b87be4842046c68b0dfe023400d8302a46312641fb4187823242a406f418383060b9c0c3522f837e0f5c2b4522d857e154c330522b846211ac914c0bf210601b2913c46f08a9489602482ab022d488e1e884bd0e89488611a921f8386058290ec2310bc14476008911ca4370ad408f521988ea11b41904fdd88120fcc7ee8302a42f0af42e886608c7f0a4431f521587660d9a2bec57d202e40b2787c53f076a0d9a781c3e900fd326664c8f0307320e6c77f4f039e1e0e5478152138586047a64dc3df010132666518c990726326a908c1c500ae01f2907c61d0cb9455e1609156a41b188c31485810c85482e15e865ca41315742b19207838e40b2902c31f23e24112901c371060148068b48632a3ff0cdc18051fd87ce15ea77acf0106563bd28fdc453015947e61ec83bca3ef17542ec84710c0147d612080a882cf14940b351f389463eca8f8c46f20ed47be1a182f0a3db0724143826ca3d7103c18151e987ba15540e3857aa3cf0f9c2ba51e588da0bc28b2c53922c9478e32a85d2a3c3128c1b451df852604028eec55d00ae157a8edc5cd2219476623885fea28b139c27484eb0c120a8c8a251d788a2161c1fe466f848619ba0acc6c30daa082c0ac51d5810a1d028e9c29d043e40a28e8c4c7005e03cc4dc8634a39f08ac2c785e0a39b06e42b351cb857a174432e51c988fe091406451c783a602028e2c46f08fa02b22a7c54f0af1470e81685792383190429e91bf9466190a8dec005012d46ee34e80bca37311fc300459f8b3e0a4428491b78a7a19028dac34d0a59446627f8528a1ab010c01e81cb00fd29365269118a16b293486a50af949a42d2132ca4d04c941de52690aea07b293483b502f949a40ba81dca4d2079408e526903a89ef293481142f1949a13da136ca4d05e109ae12c825d19c5080e13582dd04d9080610182e5040146ce8cb89f0a183033c4d04a1b84b2430250cca191436181c50b51b1a2b615a27e0c2591f81414e8298302a07f136c157903ea35f0abc3284a2583da3f124f2d0110ca127064d489e5019a28924dfc4a701c125864b089c101a226fa8d6c3f9095946ae28185050c3e037431051a981e6402c34fc6790d3d469e118846b0bc646962b491a38e0e1e028d0c4331f733ee4822519f84ba05c28cec569213201b28cdc2770ded4666229821aa32f28c406689b68d8f096436346898d120cf28cacfc9026d464e33b87449f6b3ef40ec435d9f6a0d728c8c00501ee027a8c7c7930e7d46361ab8320a317) (q (ReplayFast.packedGroup 6 0x42c16d86870d2a09523aec283098e0f5c0df846b04621bdc27781090e06402c07587888313124c0b388d711b204bc4ae812d133604c44a6812b13b2093c27982ed02420ba44a18189045a088c11489f71442287493889b3145a25f41eb84db0eba190c2fe866f232e16ec51184c708d240fa3aec12f12ba04b44cd812b13b204842c585a70b4a28a48cb84c108ca4802249c16711ae236409589d9049e04b417484f505de19a43318665147e28b44be91970c2a46fc816418982ce25244a18189025e2574096899b0262253409589d9049e048417482db20521a543c9883f13ee007c3ae8a290926190c8cb8959898e1cfa41fc1671292250c0c4824f107d252646b88d90256276409682af054e25f44d98a20928704b40b3899b02562764174827b050628744da9196907f04bc4ae812d133604c44a6812b13b213cc09082db20521a543c9871d144619bc2498a2908ca021c05e471d8d2a1a1c234897e8927162c2d19197098e18ca0c4c131129a06ec0df89f724e228b20b3c24f026204ac090812d12b2059c0668275107e252441e818909be13a4273846508be11a423589e913d6278c4f784930c9225f438e89430daa06ec0df89bd130627b24a1c4f3025608b411489bd1392169c337471d89e60bb409587ab0f3a193c2dd85fd0b16168c4c6464989e60bb417185c90bfe496c2fe4493825620f441f812d053a0a8c4e689b312f906260958167019a20f40988949107e09d44ac824f05da048409682e9092626f400f81bb045a19244be871d13da19a41eb8943053a27344d989ef0a2a0624842806f0106021434189c90cee17942c58204831304ac09682e905de009c014818912c1250e11681bb003e0b6c4aa868712851c76098812b1292048427a82ef0af215442a789e700c227141e590b9053e28ec935464992b208b4098812b019a25240dd801f04ea048427a82ef0cc60a8c4aa86d505b603ac3d5868700de13841eb865113da150c2bc44938256059c066883d0262252441f8959049e048409682e90e3a124c1648223046208a44e689ef139249c44f683d7136625f432485bb0b9a27ac269864f0f521d2c50989b58b4a190a324c12b025a033441f883d136625f4098894907ae09d427982ed024242ac2ff910d142627c431185110b162aec31987990f361c1c3a58649245d26ce27982ed05c6172c2ff925b2219124e0b380cd0256093c0968493053e0a7415189c5139a25f493689ad05da0b8c10d49ad8caa2ada2a7c4f505de154c2bc449382ce033438e8131025625241278121025a0ba427a82ef092606c40df89c513da153c2bc89830a8615542a989e313ce25f490683d509ae19043288a1320f5263631989f08927059c066812b092627244ac81311292048438e8275210e1a4436a879d05d2263432185ad134a27a2249c12102ce033438e8275210e1a444ac8085092603024d2c087002e03024c6c167019a093c0958a130e7e27c24c1c4f505de148c816497f80420f544bac0c1128703ac037471d825619a433389ed24e227ba249c167025603344ac8131002e25220b3c95905da04c40958121025a0ba4177812f12ea250c1508493136e190c38e85a50b46263404d89af04e208a40448465147a25544bf9271136606fc8438691018200840b389a492ab007c0dd881ba466030238ec2e9025a124c4db86410c86160409589750542206c40c895909ea0bbc4da823108d61c7481689b312aa18544c18271131a16ac2844989804e01ba4c1c12d0262250c1eb81bf08d608c4333858b02420b8c36a87850eda48742dd86610a86159a4aac12d0262250c17784f5092626dc4ac89b5046211ac38e902d136606fc33382e90c82190c2c0812b12ea0a8412781210c5225f4297854109b62a5c12686d50f5619442a28fbb15591c7609689b50cce0ba432086430b1604ac4ba82a10262250c40d8819024213d4177851121fe17942bc8785136606fc36a82730302260a366c2e30c2a413c92d4493825604b44ba82a10262250c4ac84f50c5609dc24989b512aa188c4e085110d9a06dc0d881bf130626244d9855322491b36315862308d608c4332812d0262250c095897502420b8c36a86ed0f0a1c743b686cd0bc616ec330854314563fac4d985510aa626b44c484d900960e8c00a819a938318ac118846b12aa188c332812d0262250c09084f505de0b8c81689b3037e0f5c36a87851382178c7f585bb0a8619824e0c79d025a0bbc27a902d136618ac127812b0a26269431886350bba16342618ab5135e27042c28307200a189a4aac24f156d124e315824f092618163118ab6892718ac27982ed05c6124c330865d0bfa14f42c08626892704ac097849285ab1bb436f8212849f04ac171812f0c060b5432e824f0927172c2e480ae891b1d1418cc7310875093e16a82e90c061904095812d049e0c6406980d10c1a25ea18cc60305c619742dd865f026204b44cf8319091a2554067893f07ae0f2c4ce8551132912364a9846b04620ba4301864114321994249848d0262048409684f505de18143a585110f0640b42f0862d0dee255c067893f037e26724abc1310256251c0df89da8633180c4a982e30cbe150c32e85bb12ae0c624cfc12b025a2774067899e943304ac09690c092af04c40968955019e0aac49f898707ae154c4ce49558262) (ReplayFast.packedGroup 6 0x24f40978951049e048427083cb07aa25bc4b583550aaa059c4be896312f20a8c0d882311f550186076824f026204ac090812d05d213d4177895300c220c44b48947105e1564057899f0462124c27083d70796276c4e9857906aa15548e1854312fa270c50c82ad03620a0c7d5449381da254c057899f08d608c42ac812b025a01844b484bb0262251c127812109ea0bbc249897d099a1d2c27787a90e061a5c27d85790a861944165897f0e7e273c00f8983137513ee0768953015e267c2358121025604b4030896909761564249897d099a2032249c0ed12a602bc4cf846b04621564095812d00c225a425d8131128e048427a82ef09f613bc24985790eb9124e2ac80ed12a602bc4cf846b025604b403089690976048427d84ef0d2e1c0c3a58783046220bc0988947106213d4177876f13a620fc816854f0a22042c4e185e5143206c4026858d12fe01ac4ea8493139d20fe09580610ab203b44a980af133e11ac09689690976048427d880d89de08c4098875d128d1dbe2ac80ed12a602bc4cf846b025604b403089690976048427d84ef046204c44a383550ebb255c00b873f8d2e1c0c4ba44fb81da02bc4cf812b025a01844b484bb105e20c44a9824f0992124424784cb13ae274c1aa89db09f61cfc2ab875d03132adc32a81888ebb04ac18d83b1139e144c555418989e60ba422a85890c4e06241ff473f88d604ac417812d12d220c417482e30cc2197c2dd85cf0e3a150431385090c8616ac2c585a9138e48744ea808520ad1c7627a83b9089a2aa227dc061025603b426589d306aa255c26489d712a602bc4cf846b046220bc0988947025a25a441882e909ea0b8c28884fb0cc2197c2dd85cf0bc61e0c38e89cf06360ee42a0904f0d9b190c31344fb8a22018409589db01da04b44b484bb105e04c44a38831049e150c085922f1432463c3b1435589ea0bbc2a88578815f15640958061105e20c4076812d06aa13ec05784c9099a275c324897c8ab304ac030882f1062093c09682e909ea0bbc33486630cca28fc4ed897d13be40b4366864289f704ac030882f025a25a441880ed12a613cc176846508be11a44ea89d7139e19244be816712ae124c27d85ff0c02495c2e685a3138e272c50c827d010a08a4154876e89f7059c4ab812b13b60d54098894705de0b8c28885251376007c03786870ed615a42a185470346270a249c12b0262251c096896909ea009c0158fa913a1059e27a82ef02cd0d560958131128e13d417783d707aa276c4e781678a3e40b2057c0ed025604b40308969097604843a584ef0f361a5c076812b025a01844b484bb12a6093c17480af0b16190c39f8a18815f04ac0988947025a25a4174921113be190c2d185a513aa271c11489a480c303b44a981310256048409682e9025e033c267893f00c225f433180af133a0f5c0b386410c8648342c5854106aa267c2d185a5132e262c04d84b508ca02243a18a6d0e52125c208435585d2059c3208061241a150427d86430b1604c409680ed019e24fc057899d07ae04ac4be8663099e254c27a823108d6124c2ac851313220d5409680ed019e02bc4ce84cf025601844be8663026224fc1eb82e902ce1904906895308d62a5c297824f02421d2c3d4875b04aa19d42a381708ab3048455585e50916464a249c5db026204b449f899d07ae048427a85110a4e17943c1874b06ab12dc25a89931f62265a0b3c061049e1812084c2e90a7a4832057c12d00c203b4067880d1016093c27a82ef0af240b4085860480c304c409680ed019e24fc09584f505de02bc4ce85790a9e15444c3806100922982057c12d01da033c406880b025604bc0848167015e267a0b3c131025a033c49f898707ae19a42678953024211ac0b386f50d4a48920b3c12d05d212e44d083550c81042608480ed019e04b417181670cc2197c2dd8493133e156425c89a106ab18541aa455981da254c2358231026204b4067893f07ae06fc3348109099e048417482ef0dee1d2c3c185e10b16190c0c08980892704b4067880d101604ac09780af936619240574167826204b4067893f07ae19a4406880b099e254c09085430ab2156c4ca804b06aa059c4cf86491332117c377416788d6059a1aac12d101a202c17484b9096a26844cb81898b3a190a0b3c131025a24fc1eb81bf0cd213cc09084f50e961bd43b587190ad20e8c288851306260d544c84109826204b407680cf127e2034405895302560b2c157810905560a9c4be8987131e153c4d9899d133e0f5c00b922a81db04ac096816713b203b45168189055e0aac4be854f142d06260968167133604ac4ec88d911ae13d417780ed145a15e4816810b232e0a0c2638543025e25740c48a2f08d608c42498131129a093c090875d12fa136c32887a90f561d2c36a83cb0362289c2aa8a168ebb13d417785790262253409589d90242153c2a88a17144e06c426c83cb0ded095626d91ae821b41c42f2410b85d24702076c12f02ce25740c48a2f08d608c4249812d133604c44a6812b13b2048417482ef037e0f5c08691970c82190c08580ed04fe0604506410b91ae2364097895d0262253409589d9025a0abc08482ab054e25f49158a1714421b3400f922113ed03b608583d7037e1bdc16d80ed0d2a02f2085c1bf021504360df846b04620a0c3ae810b821a)))) (q (q (ReplayFast.packedGroup 6 0x1bfc39289cda2360c0a4e5c0f7013127260e681d3007d271e257836a938b00ec8588042851b0a340c049c383fe0a3c04c49c188da10c24dec28503fd0fce7e983f293770cac82949b788fa0d5a4d9c0db134926b6158826c92af0dfc178495392a6255a4d2c2890201268612b8fc6933b267465f85351911267e12b81da933b14cc29d8c9093374934178499989e210c24cbc6550c3d26566268c530726312a4c9c03d052600fa4c8c43107f9263e1c98cbc931b328c0f58cdc92ff25fc62081e919490106143804093173ed435b49878582197a4c1c6431ff218824bfc1eb03e230da4bec6550ba925de4bb8c7a92f7110419049798326322a4b3c967064125de00a8cb492eb0d2422483208d731ae409b497388ee17e24b8c1eb20a525be002809c92db11cc04e496b888a0ff2381c4a30e06491c1b54969864a1bea4b3c43320b525961c7915e92c70ca437d496199b614dc65e495f84b214e47e3495d8656052482943b187620c7c82291f106cd255e61e840f199125560e381a092a710242058c4082b308840ac4951824e499a3b3c6690ecd0c6e093831a85df04a417740af824e02ba085c12902152536091903e929313148c146cb8a721b2a4a3c6671fdd156614e855886ab04a41aa49438252488a49fc27123a524f61a091ee91b3018485747a188d21e823c4c6670f111dfe093877e8b530f642d445a5837e16922abc1b30aad20fe29e9002901b08a48ea47ff850247423b7c50d23691d7633289f286ef0f141bb448f88d6123a0b3c3d702cd143e263921082cb143c0048427061d058e0b282eb02c51cfe009911c8e3b14f491e471588d64872381c54123c11a7e2c291e28cdf0a4c92c464988ee495a311c2c30cb9185623d866e8c0b09148dc45cf88e2476a2e3c3eb238d16ae15b920e8b5313c41ed830d0616143c21645a587ae01ac84c81668b3f119c28985e28b3b0a4431e4567838206822acc271043e1bca2abc5490ad1153e6588ccf072632ea27dc1c309eb0ae40d0449385d60b9c0fe4491817e085436f868c891f08c42f1435584e606dc36a433f8182104c394868e863711ac118908885df06fc1eb8fe8849f1d0c38a8378849b14d47d242058b0e11342004189876a49020b3c1bf0acd038e32385c680c304ac09680e300c229ea098c69f00dd048625c860d0941042e11689548213142c2f3852681db142c2f38528815f08c4235904880c313cc17681310256048409682e9025e093c076806101a603444a8893d015e25dc33481bf07ae042c0b38543031225f408482a30c8219444bd87a30f4e404425c82770f261c1c37a86330ad211ac2c585110c0225e20c4c1670a86042c09680ed00c2034c098812b01a224f4057897707ae19a43ff87fd02420ba40c48205245e1dac3a584b9096a25ec4b886410c8618542ce420581da018406980d102ce042c096812b015e25dc12789ad0a2206240968131025624f41eb81bf0cd204bc4a884f305da17fc4bc82310a2625ac102812d026204ac49e812f002e2542102c12d026204ac49e812f12a2048427a80bf0d261a4433c874500de12dc25a802712da3ea44b84167849e0ba40b386430c0a04b4076806101a604ac06882e90c8625ec13b84b9021604c449e80af12ee0f5c334824f024206240d3c7430f2618d20c4c12d02561ffc09789510ffa117c23589730c9225e20b3c10b025a03b403080d3026204ac068893d015e25dc1eb81bf0cd21ffc09789510ffa093c090858b02ce25ec25c82770c661e6c3a5846508be11ac4b8897312f2169c324896512fa08a48a24167821604b4076806101a604c409580d1127a02bc4bb83d7037e19a43ff812f12a21ff409082e90c8216040b385a50b5a16ac4bc89710a1208c423584b50c2a1d2c4be82a305b6093454b416785d21904085812d01da018406981310256034449e80af12ee06fc334812f12a2093c09084f505de0b8c4b282710452059c4be920d0546150416d86d50d0e1eac328854712c6069c022900b004e0e240c2896d005a25820b3c12d0256259417486410ffe04bc4a887fd0c2a16744b8809b011229ca085c0ed00c2034c096812b01a21ffc09789510ffa0ba417184c9099a124424784cb12e625f44b7810b0cc2197c2e885cf0e3a259c2a085090c4e190c2d485ab12e2259404d808903ae29a2085c12d01da018406880d302561ffc3fe82e9021609dc138897b12ca190c2d5859e8217018407680d301a204ac09684cd12fa132c4b7855b12c60a7c2ab8543025e25443ff87fd099225cc3248979046204c449e80af12ee0f5c0df824f02423fac289896b06360622057c0ed00c20344069812b025a13d41778579015e1334265897d0aa225ba057c0ed00c2034c0688355015e04ac09687ff0ffa13d41778579205a042c4bd8277097219942888131127a04bc4a8824f09e60bb4090874b09de1d143cd86970e0a18cc2c5816712d6008419f82fb040a25e42fe8a510caa188a102c58b025604bc096895109e608c42c680c120c625c20b3c58b06aa04ac09687ff0ffa13d41778579205a042c4bd8131127a04bc4a882ed05d2059c4c1897912be08c42c7801f12ca0304041820486ab04ac097812d12a211a4235896b02ce25e2057c061025603b406980d1025a1ffc3fe84f505de15e4816810b12f609dc33285430262) (q (ReplayFast.packedGroup 6 0x1d32030c12f025602ac21980a9040e1e3417482e304ce01842418a8b002a3f5453b8257151113ce279812b025e44a23c6d199154d04b6095812d01be1e340704aa581c2099a545c12b025e02ac2298a8b002a2a92944c53b02d94a1e00a8a8aa4f7057c29549978b0a265a380c42305e1182e38086fd0dfe1b643ac84f903b6182c2cc50ad88ee42b2930c47707f946d6239847907f9456e0e78080a24f31cc63d839318e142ae12e82591ac541fe16f82dd03f9416615d80aca033135c33181bf0a8a40627afc5d70cb93d0630c865c9b4f186431141f5843e075c0fa479f89a61824327879f0c653696215907f08591a2623380230a321a2403644ed89da36948da8f5089db13b47af849b1b4d13b624b84951b590e8e1ad84b70e861cec250433d862a0cf216cc31507450b3627682d9059a13942a28569150b456c32847df8fce1f6e3ed87df0005056e0ad86c38d861e1252aca8502f629523efc7d902d21f723edc7db02d21f7a3f3c7e50fce000a79ec29302fd276615c89d89e730f941c34e15839605fa39ac7350c652ac61f8849e906320bc418800294bf2a3c0c88a5e953300d40814a71950629c40f48a98954741642f24a9f85fa359a53ac65f0ba529be1f5927a94d729ac54f8a6f081e2ac2535ca7514d610345514a758812102c53a4e0f851e42a26d1c2ab022926b611989ac9b3f040c04b4d9d8a1a0d2c2954ccb989e32e424d8cca9acf359c6ce849709323cf26cecf4109363ce26b3cda31b3e12546ce4d659c1e35ac6b384951ac9383e70a849b0932383a742d261077d39c674e8d75093639d26b7cd6f1d0a35c424d8e709adf42ac24c84951add42ae8558d789ccb0d942584e5da24e3974732840d1a09449e94391271a114a1e207840b1d014a1611e80a88f0f163c3c3528384e249fa940c3eb0af549fe11386eca4fb023c08046d18da21eaa93dc1d300f949e62c183fea4ef0ae40e3826ca4eb112406480a8a4e711b44cd49978a7a265a938c0b3015949be2d7829103f948ce919830ea4db08e4056526b846602b2933c4710bd2491a931d0ad0b690d861b88360a4b714b492cc52724af07440af52478bee11fc05680ab24830aec10d523d82c6217a91dc5b10b5e175c1478233012a07f291cc20304d20ad40705233a3e20c42911c233047a02b2910c4ff047608fc296521d9146229c18a88aaa42b0a440ff51e3a3ca0c3a880c4ff22013ae675c81971c69467e0c881951cfd30f62048c3c9d5b06440cb8eac963b096458e4ebd876628324a8c2a712a1261626c89848ecf04a43b342ef8cd20bba4a6c66312992ab65568ebc8e071504381467b8cca19ea849c50b23c5404e29c90928aaf14e48cf41518792155a0a6c151029a404a908c0f701bd483e11e81fea41b0a1c1335205801a2e1a900c4971f0d45ee12b917aa3df0bdc00151e38afe48e28f0c3291e4538ce00a8e32a3b70ca461151d5801e2d1a8e9c00d17192aa62a08aa8941b150450651d18a6a3da27e7c6e504c10fce21b83f31f9d471e23685d6a3870f8c8e0c1d10af146fe29c8ec2a373125c7694f59a3723d6429d8ec6a37314e429b8ebea36b12647ac5027839e01fa388c4970e4e1c4481346cb8c8e1b2a8d9c3e906ad46be11a821aa3430b0c33047578a6e1d5a071c53101c5465e0088c469d7b3af4765519386e230028c7c53116c53bf60f481d90db23bf28c1c42b0b6d3e6629c85351f31433e88e90cf1dc945168a285370a663e628a2cf810a623dea88ec5390a763e023bfc46b0efd446e12d8ee4a21b1cb421f4757892a46843ab436386c639ca5d1c00d174543060088cdaa173004462b50af801a2e5a855c4971cf542260e5828ca08f411c2f0498b931627da375c6eb087d41ce1d9904494db29b42e950638bce042429681d121c51dde081809a81c73f343bb80e2a0bb096459b50579fe2413e08b90498cfa1eaa81fc011187d330e7c183b7198540162f385d2a00700345ac4ff588660c8a7f7c42b0b693fa612c8d789fa70adc3304fb5847e47621d8c53f07613ec612b825b1bd5382e0f68e0a9f53114c1914fa58d763bf24b3c53b12cd1b8e37187849e4b0b042ad865e98d300446344efd8816273275ec5351ef532ee2f185b98b720cf261ec40f1a352aee1d682f0956f31ac1db8e40956b0b840c04aad8a6614ec7704363892e0d8c7fa9244955726e44ac4aa989520da2385c4ad0c4d0bfe17f843306424114192838f0e152a5e0d0856094f734440088c4094d348ec53449cd8e4e1c044e6496788161bec192896694e7096c7634a6d8bae0af432f4a69a42a0ecc9024a61895a18a2509ca130eb5294629d89a0947f0e3c03146fb88161bea51ec4d1091928ee247907d017d1cae3958410946319543144a2f83e23c92516c0151b95285e2058a169457102c2048d589453102c2048d548e6b1cd43cd4a27839a40b2511c1e917c12886335815b0d861db250ec14b1db128660f581e91a41285e2048d2094271aec4fb4a0d89520daa4fbc1e9026d27ce11981fc93e3120c7ec49ef9d7a368c12b8efc93db112c34f49eba0e63e6429c8ee093d30ca45b649e786522ea24f1c3291659277e6f981531b89277629889da8d6314d435849db84b63f1a4ecc1c504d9275e7b485351d852756236842a93a7040401d49d18dfe1c3c82e8300939f) (ReplayFast.packedGroup 6 0x4d1c121823f0472091410e933f15e60214043889f109e229c45088a310d622a40da829d08d20f1c2d188b30cca131c37b4af3a20e4be49ad884f1142228c0128af315f2095c57d5107800213fc883535ba6b64d6481b805301514d6e9ad813310da21bc438813b03ae009459d535b90a2212442981d702d234529acc84b026621a29abc851004a22e29a4c5eb0bee08e4122934926ab0c7c22a80aca6a721d418a8878a6a321c4044813325f14d3e4078817062a204a9a6c089010a20529a5c275019a48da9a4c5f7268f0fa417847178e2e1e629a2c057206d4d0e3eb813b0fb94d06434803310094cfe13a827f04f62812990c23526414cf60e8847304820bc42b68160a093044c824864ea67719a40de86eca673135426d8926a66f164411585e0a66b023c0fe5333816202ac1589146a663080c1599290a65f25542ae532d86b63f5a98bc505262d4cae282841907f94ca6190844915754c9e249907f03454c9628180ab229202c42b19323846e4c8615e821aa63f0dc4472531d8386068298dc44926294c6629d8b619c7e00345b0531788ea11bc1fe5315863e4c4e1d582f09d8b005476251498156452405853118042007c451884f261f14940b1468187a2130c03586350f261a02986c19103261692985c507000200f404880f720714c260a4930782c6213a982c08b01121f4a981c0010a060dfc1b3930187be00f2972d2e510d54bfe49b891d0b2222ca937c50509fe080411e926ea5fb000446b80cf10614bee27f83e107c6149a92cc16309fe11f41209258a5f3339c6768af519ea0cdc0a98854a5ef0d4497992f7164a2c9c19492f4a5ef4bcc0a98dc7066e4bd6478851511dd4bce43088630a262152978c7f70fd21f5c28c8b2d00461eb2977c0010a0a13fc1468181012e0b9414a815f0f9e23cc2d888b310ca008c93b52ed921e0c544785059a0b2047a975c28b04d142ae470854d1111380622886229bf707b46fa4d6ba15635aa6fcce011bf6386c2078cf29ad737e47d88d6a937326e407852e98aa2197a973c1f117b14b8e24d92e2a5cb21dc0458802a5c7097446b4eb59d5e07c468a4c3d987a3ad42068d169d7700bc6044a17942e3aea672cce503d2366a970c00109fe0c440218c17185a103c5ee52df850e05fa790c1c902bd355604180c89a5b34b40f481f11e4134b66aa81eb1a594b7623386f8954714440b146f984561be42c78aa29ab30b9c172815e9a970a5469cc1cd030128ae69c8a2b1a9528be6ac81e9145d356669781eb1ab134ce69981eb1ac14b6e0008287030600f40e58180a5b3060c42452d7807a060a96ac3c506b60e82969c1c103454b460bd8c00a59f141400084ff0b6e027c68852cd83d62282965c14915a54b2663c800b168d4b1e0088ae8a58b21943ae8800a58706440a4884aa373171c2b04ed7a3723b5a960cd81092a360a95fc9b90a1d4ace14292389def3bdc1b88f0c982b2f9c60a825717d52f9e12e825917cd2f8e9598be29dcb303c12b8c089c53233c482860918623b9471452bd89fe000418888cf256e3b2c61652bb819a0b6c35080f09e9b3d3475b82591ded30c66188c0f04b230226b4d2b31ad14ae600a84ec9b7336e46c152b791be23742c688d2a56b205417e8810a5672fa40bd8d84a56300a40158872a55f21943e7893309fe23cc29592ad8046145c5d452ab839a0a32395c4c907e211643958744a55307340bf52a784d21f9a952c4cb078a0e8a844c001007a42240214ecb9bfe05ec76583711d6d37fe6ff83711c214a8e55580f09dcb05ec77252a1856a44e292fc44924320c8423d847d02c6212494f91c5064211f43ec847b10fe08c4822921910ee115c278823301560aec10d85bb25421ed400f80bf0d2a1e0c92f87151102162c90a52a18002015408f807f00f60b9c4e581fca53f058c42487d910fe21dc282800109fe21ac2da809d0b22022493b8cfb02ae355294ecb45175e083c5b64a7d8a22291453e815314854a6e11785150bc54a660df806ca52f015403f5295801210748cc42ed815602c423c82eca5270464055529181c20a24134528f92ea4a3692882f0a5173df40f58e10a50f0a5c080527796e62c8c59981ed15e92dce93b8b7303e22bea93bc1eb03d22c2a518cbad165a07ac5b645858b0a14f4518527387b20d2c1865255861a0f6486b525389621002919c05507be47c608f82e100fd36e66dc82591b251f6e3ed87e70e9a23723edd1ed0fb605a43a6887ea3db1f743a68898a3cb42d41b480350131478e2a08a68a33301841fe512987b60f9c38e48e591c62394284406180c248ca4ecc06113b1435e03091e28e03018438050c980c249da85ac06124e5266e030899aa0ef01848f249ad80c226b2742c0611d092aee0308aba8e070184381495780c2255a1d8c0610761412e0309252a07b01848f8502f80c247b249ec061127929360308a4c954f018485a426580c2099254dc06120ed2a2e030903c951301848174a7780c2412a27bc06109ed0bc603082f084db018413649bb8cc60aa4843498b806e49523c6c1190f1e13ce05582ed846e0322171c537219101860308a9a825f009c0bf412b83d2262a030c06105da04ac171812f21ae02a4228821a825b10244dd406180c21e34943812b025e02a40558433040e04b2030c78d0626018427942e98a2a))) (q (ReplayFast.packedGroup 6 0x219c0938a7722ae19841ef83db07560f741ec884b0f662154430830d054a06c4234802113c619a494e8b6503d2078c40d41218bd617d42fb858b0a0a13fc121823f0472091410e82df0242137426f82f102aa0c1c427885909ae1344265886710ba217c32e85ab0c2e180c42985b710ca09c41fc863308aa1e5c87886910856020c05e43078bee048417884e509c613742f5858b0a0a13fc11f8239043a0b7c183889f114e135c26884cb116a22ac456865d0b56185c30188a10b6e22cc14e827707f218cc22a879d063e1b541f481bb0f710c1e16f821d048a08e411f82430b1617d42f5812102aa17dc17882e526aa0e5c26b8306872f4d4400088bd03ae4dcc468809704ce036c06b890b099e20da183c5f50472090c2f581210bee0bc416f821d048a08fc2c5815526aa4d4427084df0a060b9417584cb23660fa41f08e51060e0d9c0dd8083210a0304013869302fe19e40368045072e013481b9359165146ce09084cb09a208e412185f50bd617dc17882df043a091411f858b02aa4d5418f935f23664dca9afc50509fe230c46588c10cba115430b935d87f216da9aac025003e277c4f484d7099639441f4935711ea23b40eb85ab119939463dd87d10f92075c2d587bc93d3239c1f487c293bf277c0a481571ca1055627284e309ba00043f187e10fae1fb426b84cb0ff61fcc32e85ab0c2e180c3f387f903ae0a7413893510c66277c3ce81550da9048612282e505d604844f493549fff008c3f449e9848a04844f487ad26de1fac12187d7047e1f8411c87e30bd617d42fb850509fe04cc9b885b71ffe0c7c3f4802326ba4d7a9b8c243048a04843eb823f0fc227a43d6936f0fd608e43f185eb0bea17dc00085a3013a4dc49b9d36b26a14dc60118a9b0fd133d6673815319e94dbe12282430fae08fc3f087ad05ca0bac5b3935583021f625b3c36d000205cc099802d007e2fca090c9e90bd617dc121823905ca0bac5b3812110a21ecc9aa817f10922a6c42b802d1802303c1078c2ea6ab090c09089e916ce17dc9aa8a9b10ad4d5600082e505d60db49b1412182422d9c4f485f50bee000411f82e505d6007c9aa8a9b26c7060401f53558f7205fc3da81331c3e054c6e6412196ce27a42f585f50bee14140008503048608fc11c8245043a0b9417582df060e020c04e8097084e168c1ab83e106ce02a40c080b9007e1a346cf925d0e72032c06b86270cba04849a889891c524d5445e88a703ae2342714c8731c52240a9aac35b0cf5262646188ad03ae235a33dce73172a052c594412190b2219442b885f10a60d6c09043078bd617d42fb8243047e08e410e82e505d60c1c2d1867b10a2213c42d936b01122bea33dd3510cf64dac9b188bf01122c140a58af48cf74d443dc88a726da22a41e581bb15ee119404380bf100e1a4c854867913110c1e2c58505000213fc28185b7060e106c17883e106ce060401f90a9265a4d4433d936d168d19ee9b587bb11922024958867aa65b213c432885710922004765867a860f100c281842b060e0d9c9aa8851109e216442b936b16a22dac5b4853b26594dae9b1820f26d62cd29b1cb1f03d22bda9aac42b26a24d549b78b4d167e2c7c57b8b4308aa07a421b88aaa6ab43c41784b6793d217ac2fa85f7000213fc121823f04720c7c9aa830f084e441c5b388b910aa3c749b1929d26de052c5914b6796ce00945bac0210f652d9e18f936326de4d7c5ba8b6716d64cfc21b845510b94dbe9b6936f26d607a4428814b16094dbe00a8b26a6db227c427929d041e052c59a5363863e2cec59f8b1f15ee07a422a921ca6ab0c7c4f485eb0bea090c11f823926aa1cd49b1936710a21ecc01089e3253a2d940f4936b15ed2d965b2832916cd4dae0f4820f16194d8e44f884f1e3a3e4c4f1936926c62d129b4c14b167a0ca459f53679e3a3e4c4f181e9160a4d960a58af693c72c9c4f18b248e6b17d4121823f047222e442a88a31e3a1cd446681d726a34cfc5914735847e228c12188550bea17dc17282eb05be099c13487350b4623a40c093508e6b180c06588a30b16141427f85b711e610ac13e83ef094e23b425c8735093d4d562f585f7047e08e412291b2a693096c12b8b62a367000404e841f26a9417642c8855062a217278ec01f004a1efa4f4c5eb0bea17dc000823f047209144f4809d083e109c8d9935493d317ac2fa85f7048608e4122934713d21fa43f187d71e3a0bc27c9d35f1dea4cfa78ec3eb0fea145c7c98f1d041e3a1a4f4c2e505d606044f44af388ca11a4474467b810a19ea4f4d3490bee17d49a39107063e17ac2828503048608fc11c824505ca0b7c4f48af304ce129c8a585a30c3e0bc433083eb0152046481b856095e70b7c1728239047e090c2fa85eb0bee4d249a3831f220e27a4282850315e6129c8a585a30c4d27a613489e9113e213c45088a3004a417499f936102964d8e1078baea6c338fc12c8b4e93d34d6c428885510a6075c77a8b6513d22d9a77acef506620cdc778535f964637b41988df2a6b74d6c43788b7119a04cc0128b2326bb2cd41078b1ea6b74d6c9ab802503ae21c409989dea6b74174099886d03ae4cfe59d814b16d94176590905d16452bce2fb9347048608fc11c82e502022bcc4078807100220244058803004a075c0998b2295e7049c2fb85f52692) (q (ReplayFast.packedGroup 6 0x83c00a8e0ca02b45dc6eb4e5183ae00546f646738a060d9c71f8e5103ae371472681330ce539462818367202a007c4f487bd0f82394413380dd1c9a0d6c3e450158a060d9c00087ed0fce1fac13380dd202a1fca728c6450a060d9c4f487c11ca240561ad8e7296eb0fa4122823904860b5436684f10182000417282df0bf2277c89481d704d21ef400f87e690370064122823904860b5436684f101820b9416f8b330bf2277c0eb881a966713fc2b6852a9037206c0128f1d119a0fac38e8268903700043f487e7004609a43d683eb0e39053e00c82450472090c16a86cd09e20304000850305ca0b7c2be85610ac617e44ef83eb07ce19540eb8f1d254d0066122823904860b5436680c105d60b7c0d1814f0032277c0eb8797103626ec52387dd0fd2152401187f507d61eb2523c0251e3a222c1f5854911dd26ee3f6802511cd206e71f87970a6a277c1f4805f103626363ee801f0f6d206e0ca879d98b23f1c63e47979d12055c6e74019848a090c16a82eb05be068c11c86cd029e140c3ce83e907c20d1c02f83670f2e00643d64797803e1fb43cb87dc8f3b13fc281852b063e0fac1f18f1d00be0d9c3f687dd0f5a1e5e02691268d9b1f8c9ab801f07d21eea0a7d3430276009400f888b07d21eda05cc239048a02e4056410b8326221a05cc0c124ee053c36682d5018208e412282eb05be02e4085889d0b56068a366c23f048a000404e84f101821414281823905ca0b7c2e485f90cc21974885857d08aa40dc054811907f2099c36646c1918a459c3dd414f8182053c27882d505be062c09d86c10b9217e42be86608d8308e405c88ca8afb140c2b68560829f17ac59d410b91960b9416f93510bd6075c09d88e1113a099c81b8119015102e6060927701060b54282800109fe140c11c8245043a0b9417582df021628c49a885eb0296053c5218b331642079c05c85f50aba0fac1f183e70afa06041b3830d007e2ca44f18b25263e2b0205cc5430346064c3ee888713761a4405c45eb969607ac58f410b8cc6030493b808305aa08e4122821d05d60b7c28885ab034617d4085888f117a1fb415281af0276049c59d8b4b03ce1b02085c66305aa030411c824505ca15342a287dd110e225c15483eb0a3e1edc445864308d2226c13e810a8b57140c2b6855c85ab0304121823f0472091417582df109e0b542f581210bf21e5c42c81f70b56068c330884b10ce15342facb310bea2dc23cbc1210bd6090c06084ff05e217c627883db07ba14ac2fc45eb85aa08fc121884f048a1f5c060821d05ca0bac2f885eb05e20f7c1ed83dd07b20f0c3d9885510c2055493b8469037e05fc0418027210917ae2f585f10bde0b5411f8243109e030411c8245015a172417888671462216400084ff0a060fac1f283e910c21574186831f10aa15144f18b650beb07ac5da45eb848621642f885ef05aa08fc42780c1000213fc2818239048a0bac16f92771462027405685c90e6a0bc41f183e706ce215c186831f10aa10a44f18b6507f207ac42f835b17350b5612182450fae049c11f884f04722144060821d05ca0bac16f81f709c621642f585bb0bde17d41f483e107ce1ecc42b8861037e19a439a85c910ba117c3cb885303ae0a7413882d48f2f099c134861d0196180c952885e8e6b21843d988590a06219c2ae85450346212c02f804d131a319a2fac7d709c621640938851000213fc18f885508d200843d983eb07ca218442b830d0cd23bd40eb885304ce09a40658603254a217c06e80a88bd7090c12287d703ee138c42c8121047e213c11c8851018213fc17582df0bf216ac0d186611096219c2a685eb0a5621541f58b748bd7212c42c850307d20f841a387b300be0d9c0268c9918f6083c66f45ab8a221f5c09388510a060b9416f85430ada15844309101206e02a433483e902321ecc13381bf245e214c383855883ef0bc4090c245047211c405640c1848609142fb812101821f5c0fb82f109c70f7c1ed87b309bf008442a41f7824217dc17883df0182090c09082e505d60f640c0815590ae1ecc000803f109200b456940c18182191409085eb0bea17dc28280010a06090c11f8239048a087417282eb05be055417883c307be0f6c1ee83d903ee3c7405680a9025e4dcc04e80970b46107c22a8181157600fc08f925d01ae187c9ad412f9e3a4d443dd88b9118a06ec2348517165a04cc0f4886d025e42121cbc1e91659055644f87e105e20f7c1ed83dd1e3a228c1cb88ae818304842f585f50bee090c11f8239048a087416f815505e20f7c1ed83dd03ee030478e88a3115e0e5c44f40c185be08741228239047e090c2fb85f50bd604840aa83df07b60f740fb8f1d01824c5433088f5126a232c1cbc517253903062fa82df043a091411c823f048617dc2f5812102aa0f7c1ed81f71e3a4d4427f800107b20c3418381e3018223d4465936925390c1e59a8b1f13c6083c45c41f782420f641ef824526de1faa060c5eb05be19842a1812122ae13fc1ed800107b20c341ee83df0bea162c11c821d1e3a07dc060808326e64d9c45c41f789fe04841ed800107b20c341ef85eb0bee137c22f846915e623ac39a841f08a9030678e80c10d1e1a4c80a870703ee0c1c45c866b11890c1e78e929d26d2052c3df888b148e0a940854155800213fc42887d7109e) (ReplayFast.packedGroup 6 0x30f450b8ed48a13147417386430b3614242d0883f0ae914762cd85090a3a20fc2bd4d319a5634c42048d2499e70fc4608ccf31a9e07ac69546538552194a5fac2a91fe24e6421d4bed826649dc5f8815317d9288e0998df894032fd45118c108b3740b417386408a134f344ff85fb0b361424816857505ce46da4ffc2eb2059279633182a313ca4a0a4fec9fd096e12f450049fd93fe12d44fe53d1826607ca9e7c66309a6170c82053cd8b42147417585faa797186c32053c9855e193a95fd2bf01e54f1e097836693f740f4003838321ad17e61f182f08bbb14442ee814b0bf2058c4fd53c5875a0d0418e53c386fa0bc29e0cb5505f62c8471f8b5b02c60d440a5832910a911362c3844ca4f3106c93c518fa31e2d7a8dec0f7237904c60db813085ef0bdc00191df0a060f7c1b351df807a477c01f535d8b06186c9ae53bf892626b29dec01516a90cfe232833ea7770f6c1f4805ca73f0ea41b352738a1a0c8418f92730a1a435a4a5c94b273e3eb29dcc47905e140261909251238a0bc2361c3df201114f629e871d0ac6071c27a415d8a32119c9af86c302b94ede17b82f5170d4ed629d8b5c9f8314e47e04ec98932126c76453b389e20eea9d8c1c103014ebe0838433016111362268f1987fa494490c82f09df307a478c840b1df124fe13881d7127e1b9c12f53ad9cba05246fc53ab836a09e416d53a9844602f24f0c4c1005209fc4f05081819e03c24e6c1b7098e04c24d6c28513590f1633283c521011a76042827b101a1a7407846fd8c2e407a2cbc3d905e10c0e2048fdd03d60c0c4e686fd0db21d640ec85c10b2d471e23b91c6a74f15044d153a58b5243c238fc2dd05ce06822fbc5810bee109438f50d98c4a0d1486c53a38b0e0ff422182f092d710644b553a181ce03849cfc2892151402602b90089f9707ac0bd8fcaa06b070c81a815ea73b08cc10d82dd03fd4e6e0e78078a7331cc43d251238032085c2eb50d980120c3418783d90e010d5e19080ab018a0d5a6d4cda90652448a6d4d0d91b51270e4e1809ca72f0b9c17581fea72b08cc0544ba5965607ac5d2517fa2fe165a20ec41d22954e4e228844f1ead4e4620f914aa71f454c04c538da16a0ffa9c5c47301311dde4b78776a7130714781533789a64cda8cec4d323394e1e0e8823504d946ee04384c1237504c6850802902614e1632a853d0abd4e0e06680f0842b088409d821485b30f1c16c4685824e13040438684a70316449af415b8a2a056c94d537f89b601442a690568da33fc4368819aa6fb09040af40b982a2014415580b89fcf0f247f3537b899a0aa42df864f21d6178a079c4c7050603ca9bcc2a709b2045a5f5c021044611a405f4be7858219725f2cbe517ce2faa9bbc46f05e14dd6158902ea6e70f5423480210452021484253718056021455f5099a45e426476142d78d0619e4348874705ae02fa121c24304d94dbe2c1841f07f90f3e3318547079e41028b4c125098e45a44ac536783a2148c8fe501b88c20bf480d4671869a19c22dcc5130b72167a9afc22b0bc94d6e2d18600a6af06fc2898fea8a3b147481651bba37603c29aac2a102294cde2de864ea63f168c2fe4a37809226be0d8806c935328dc4d789a7096a26a24d7c4b7097a26ba51bc4c1098a12ec51b531188c64cda953c1230796012c4a1529987e21324246494389b21bba382c0cd09aa252227ec1df0bb6100c2c884fd05fa022c69e433b92861c1419d522987ca262a020c289008146ce23f82450bf946762e1864e85b3134416c515b862a10fa83ac5c921c13d0615b8f409d870f5c94c4e079c0e3b0c0bd8c1aa04b0f64812503b87aa08a48c5430b86da0bf41858c169d0b02440644c7587b240ea2f8c2e702bd0fee63a919f1c750b560cb8193192d08fe1c981930ee908e61ef915a8243493422783b107663a141fd40c18b86224a00cc019048608e412281210fc604bc9ab80c0825f11ec1ed82f0818308fc11c8121113e09143f1801905aa030400084ff0486087417282eb24ee42b417883c307be0f74295812e8243006416a80c1000213fc121823f0472091409082f107860f7c1ed83dd07b217c4295830d1e3e41d43dc88af233a145c451519d83762d140a791718276221283ac00124ee0274214845101593ffe3f087f50fd2145c5184f1f9e3a3ffc3d64e999d32052c7ca81eb1e3d3a6674c81eb1ca940560de81b510f93946447890d0a8e244a5bacc9903ae42aa4c4c50306d6242c4c48c988fbf00043ef481b917a04ec44741f7a6861f8a00cc01903ed19ce138827d11bd17be2a981a2817341d408b401985aa08fc12280b900321f8498880250f720fa445140b9848613c416a80c1000213fc281823f0172229c339831f114617bc1f583e5115e14ac1b3830d114a145c5be8b8b172a0bf490e835b115245c445645ef848a08fc05c87e10ce6228c2348239113e0f0c16a821d0f7217bc0dd9037008a48a2339c245047e02e411c889f09e20f0c16a80c10a060bac16f83e907ce1ee445781bb0bde068c0a7855d0a2217e42e480ac8bdf1ee4453888500be04ec0268adc829f0bac16f9037034601142a1919c80330b5428182430472091417282df0d9a00640a7818b206e206c19283e907c20f9c02e83670aba2dd42f7910b0ce6052472890151c26083c6f75015a02a))))) (q (q (q (ReplayFast.packedGroup 6 0x27c8e44a2390ce247c4418a2311693cce230845b122936a69c2871d0342354e1d782f0954313fc2b7852b03864e123a1c5030a0a18842ec82b1015616ec80287429363483406d92da8e87162c1928321000213fc18685030a0a187c31086030e864ce44fe89b11e660cb47a149fd920a240c15782550f461ea43c986ad0a1e044c40880cb136b0a2413349b1879a12f426189a9123a02444d94743800213fc192830d108a20ec423883508b6134c55087428c5f407c28285d90032140c31082b1015611fc300858b064a0c842dd80010c0618bc1368161204626b413782870086253c4d489ab079a209c3fe8e07005e476a1e6c3cd02464ce44a68743127526ae1928321064e116c70388789353130c2628820929f20d44828857114a21cc0919339055e089c0da8bb48c5f407c28285d90032140c31082b1015611fc300858b0c3e180c17382670196036c17883c30ae24e1496d81c503864724041862f0f82215c011941e8c5f0c9495793ef0eba4ce43d78817098619946a9862e880f008c3da43d191f220d49fb890486df16ec1b7865507a21a7c00c80b10642000427f83110c0618e44da89b1129e4e140e184070c3626a4a0c942511f220d43e0890511fa11841ea84b5129926a642b885b128a27f442e8867079a26aa203c69f129e4e140e181ab0caa16ec00084ff0622180c4d4840728320f3442d894510ba219c25e89ab88c226aa4d8c6550a0609b415c913d270926a632a869f0b76180c0d5894f270a50940e18406929f15c42fd4407906a23ec48288cf10ae229409184d513c90dbe2dd80b10642000427f83110b020ff42c586031e6a0dbc2e585b50b5e08cc37e86390c3207f40558083018a4cd417889a90786101c47487bf11d623c447681290cce1caa203c0e71b524ad41ced2fd01a2033441e436f86420f447ad8407122a20e447c894f123e116c26a93c9284a25343d3857507ba0dbc38d839d120d101e17e8461080e20d447d87c1120a048c4d84f5b9f120ca47ad542585fa24543e288391232247c26a93c928471e9c820c70702cd3cd679a80151cc50f4647188e90f7e20cc47588f5097a04a41e884d508b24102a10c02f0615507e4818873139a2042a0ec7cb0a261f32a0dc6690cce24c26a6c00109fe0c44a0c92b5098a0f3417e88771a9a1f12a0ccdd92832397e0ab81491cbd5066a088b7c93c3215442b885b104a1ecc42e8863100221241e684d50cce2782a0bd26705e15056328825509a620eaa09c2c105661882a08d36913c528d61ea83d7079628d2a07c2b501ba047aa06c1bd0ad5502e2a4804d2132502663d814918cd501e2a4804d187d501609d854918f5251609181291289500e158821aa8030094116866d0ed61a5405f53ff8586018a9fec2ab254d03ae56880eb162d354e3c98a389a172b745a4839b167d33d66a98d0b19e94fee40e934f101e201440985490a2e3d8a9fcc049199d4fde230894ca7eb230c45f93f3896a1caa9f8c823100a3a2c40953ef908a1d743fe53ed89b6413c32647438cca0f3426187430f2618ba51cc12908b628e26a6c0230261351e6ec936916892fd62e18bf49a83342468d8d4d1a8208fc6a353eb804a4fa65928b7d02962cf29f3c48f08d641f683e80bca7cb28040f681eb17a54f8e2e5920aa7c304bc19045878b0e1002501ca03230e0f6c3804a218a2e28829efc1c30572068a9eec0f7007549ce1a292729a1705240ab8d0a9c37386c0f68df0a7b7055c69653d98f4a1cc421f53d78e5a1a32329c5c30ca5287e5028a0b04e6287a502c28104fa09dc5024a3987aa1d0a1cec315078e0e724d8c3d5135525060948125128126ae2699040934f26c44d384bf098226aa4d3c9b1134e131c51c49b1897a130c26289b0929f0f341e8894ea6e300849b853d584c618829e9c053229d49b695c8d6ea48f04a43a545fb8bf60bc289bc5a3085117ee2fd913708e2491a2fdd13708fe11c493685faa26f17a489b53cda75a49da9ccca171bb141063319040a15b0a444da45098a12000451490ad05e14dfe4748ed510ed30f60918c3ca28722d4453882b1d1622127d5d3590266209c44188751d170aac9bf4a298a12006480d8d4b000213fc5148e8b05e211c423b847f08f61f843ec87d706420c3c76a87e89d173a2c1784ed582663762745c47100323a2c05984711457172c0564a298a12006480d8505000213fc76a8fab22860bc423b847b0bd20ff4190830f14564d9493b88a9114637e49b48b7d14522e829b2c00109fe0c3c01293ad11d128ae00084ff061e14141fe884f10b6022451551f79e3a354a8a1ced50b9a450a8dbc085010e22a27d5cfab08fe0bc27d5c5090032406c3f087d7205a074c7d5860124ee11ec78f5143803214147ca91f6a03707440b04fab9daa3e562f482f09dab00648ec85ff1d17491c2fd4dfd8a0648242ba4dd9964a278c19b832b1c0937460d7801f2285371e5938015163d2c965928dfd02a6371a6a9cb0526ca2bd26a7cac115a2052c5614c3d879a12f480d4bb58cc63eaa4adc46108d2256a4b9c5a312e52d2e23f82450bfd07be1e68461097a406c0f786f6961337445a581571d15285e4fc8797169127e60a4814b175520fe6ef8de7081237623a4cc991dea277c4fc45958e9216522d0cf951aa610347c4459b97022c242078bb48a3b) (ReplayFast.packedGroup 6 0x244c45a882310ce0a841388297044e3cd46a590c9110622740318fab00a205a462d4f359226048c38e893526761a9408b804500a2069444e44e1859a08fc80f80190a0a17643018f3511c2244c411829704da4e1c0e481c30e3a2534441889d00c601442704f35a67214142ec85bb055e4f243d486ad022e011427d93f1052e24ee0b1851f8bce190a166d01f047e42b400c85050bb216ec0008603106220ec42387fd106e20ac15184d3052e193c1369011059a20949c381c90386073c38e882700c6253441487b1009a13860b48c90859b06ac33182a3250604a453e82cd0f62074c420434f8a0a176480f80ab047e186c85685bb0002180c074812509c224ec3318f3509a60d3c7a188310546193c80891c90a3e027a7a1c5bb0c060abc9e480cd0f5223443568e8b022e2224022853d0349147e23f80190b464d6c04986150a3e20ac4128841037a4a0a1a7c6030b763cd426984e10156411480f8001079a20c413a82a30c9e1e8c7f691c9010603c426284c1106a0d3c41c493b847e186c80f80ab124e211c470891309aa0a8413a80cd1276139c91b8083239124ee30d88e1019a0a8449384d502261aa439885bb062e10fa270c4e1124e211c470891311ea135415080cd062a116c089862f887e1cc435444e189c23cd431788cd127620ca79ac83b11aa24ee06683cc8c5f000422d862f106220dc151831527b2193a317c45b079a4f2406687a511a21cc48ad423fa03e14142ec85bb0a06180c310861f056202ac23f823f0b2e24ec76a8a9b09c23cd431788f3124a2114488845b062a4f649e44f358ffa205c270934f101e4f2422d93d89dab036c4da44e189ba1382317c93b203e02ac23f823f0b2e16ec30184c715363b54270c4e109a6135c31788ea9dab407c28185050c4217641588019015611fc11f85971536131c092893b0cc616ec3018e51079a0abc9e487a30f521e4c356850f022e162c02286010a7a032c13382e709fe43ec93d4e51907620dc6fd88329277140c282861f203e176431082b1015611fc11f85970b76249c423893b1226135409186651daa099c1448e509bf7116c18a83c71bf53b5633285971226036c728ca9b05e2208c47a83c3098e116c18a8dfba21a1bd211fc5050bb2140c31082b10c3e16ec30189b1047e0b9c13380cb01b61d0c8ed83cd1106208c3ff893a8e8720d448283cda6720abc824423f879a150c27f8503203e006428286210c3e176415889b1015611fc2dd80010c06408c4d681a3008608fc7ad894d05e204bc1e1925107be0c343a185e70852269c51783d111c928be000809f13fa22a440388a3284221aa4feca2f19ee37ec7134743800213fc1868161094626ac2a389050e8622d24d5cf351119128e43088ef10fa3b54457423f8a0a1764281862105620f342a181a3135a407c00c90230c3e26c4055847f0906092430184a3047e0bc24a6ce5122da15342a489348c5f242441b894d122508fe0008043003216ec0af823f07be018c03c423fa4a20f0c2a1805b0782450c31789a91e6a08fc3a1854d121220dc4a6c45b12991d0e433888316ce1f42317c835120a223474588f6847f150c02d83c11e6a26ac6598cbd18f208fc64743cd8a06407c00c85050c42187c2ec82b1136202ac23f85bb0c060f3431787430946129c178826724a20b9c14289fd0c02057c6d481a3129e016c79a83c1135633526d4c56d1b513cd6425888510d22d9c3db49fda03e02ac9b791c8935726ac024804d106d26ae3d887d11d1627a24a7c06507be0fa44f4883311ea3a2c4454743a03e140c28286210bb20ac400c861f079a02ac23f894f0e86162c80289ab13fa099c1738da9205a0f741f5805d0a7927f600084ff0196036c178912924a20c344fe8da49357162c15880ab0a0a000427f83110b6e0a149df933504ce032c8c689fc8e87006428185050c42187c23f860113561d0c1738f4293570064300800109fe10a42168f350619253e27f901f003202ac23f8001129e0c3418889ab0c0210b479ac34b0e0126ae00084ff0622407c05584272391253e301901f0a06141431085d90562187c4d883cd0c5e02ac23f84ff129e162c80289ab04ce032c06d82f124a227f49df918293fb020c1a888f30eba203a4d5c0010512010c8c6835110e2203c0178c2a929f407c28185050c421764158861f015611fc00084290e860a141448f348e87006400081ff227918be00c850509fe140c472883510e6240c99c828113fa162c30a89bd129d0f3680f85050bb2006428186210562187c2dd86030c5e3d242c590050e860f3441a933913f90f362c589b100023e2413380cb01b6010c4d489ab079a476e41388450ffe1ff27c4c58b064a0c8400084ff061a0b9c1448161008626a44d583cd273220927a4c62f064a0c8400084ff061a140c80f80190a0a188430f85d9056202ac23f85bb0c023e242148431094e0bc4049826705ce068c0af852b07ba450c2fa8f4906563da27c4d01f0a0a176400c85030c420ac4055847f0c0218bc27f83250c3e0ff47c4852b02be00041739397227b099c8e480db013d3e267ad857305e13d6e281826521c62a861b384ac8c5f0c94281901f0a0a18842ec82b1015611fc7ad8aa10c5d3d6e192901f0032140c28286210bb20ac4055847f0e861804550caa11e8736a42b682f09e6b)) (q (ReplayFast.packedGroup 6 0x3dc0b69263251a00547b5416d82462ae461a817b02da00440c690ed1b450fd639283f707ea004400a84590c5e0442393c23f1d291a9e28283fd1eea4c6428283fd1d06120c00a8fb91eb90f3628185050c5212a42c382a3047e180c30d8d770d4e06441e6914911391a9e28185050c5212a411f8d770b0e0a8c99c860318aa1a9c9aa86ad0f524f248a48063113a0ed40c98dbe8d4f0f34470461ba672095c47082af279245243d488890d5a013c08b4587847e2d8224fc0b10a06141424f8629090618841b78403054608fc3019149015608dc23c821b263e4a3414d85871d2a3b1412b88e11112064c0c893ec8b0f4ce409183cd0226249c44e88e112721a9c35486a50cce117437386770e6210ec1fa87270db20764138822b0dda09842f0818d03d6374a24fc23f2665104e04880e086e707840f18bb486df081c0584319812a0802166c2b30e3e099a151c2a31072211c331883b09a608fc28280010a06180c8a480b1015620a4103823708f20ab4a0186210c5220c498f8483108616f422e93370f4a1eac33b873108760b3472c8eb1032605a479588271a96157a166c3f50e4e1b640ec822b04e2178454381eb0daa374c0c68de8854708fc2828503059a0a8c9998628859b08fc282850326661882151c83b08b2211c33184d30002180c30d883105460b3442185bd266e1e8c3d287a91fda1ca433b9311105602ac148840324de08f4041808f03fe1ff42c5812504ea13043a580f508260f0c013837305f60e3441a42cd908e000430d88310546198c41d823f003242b44158271059a170c416821b229202ac16e82e1105246cc2c58181104e05a454a8e3f0032057c8e48825010604cc0a6c14d16410b360588603108e20ec26980010c3620c4151864f0f4e1c1c3d490ad1056006422c8663047e086c8a480ab05ba0b84414847f093e06049928837104e3a2c2a68169104a3eac6f2423f8a0a000430185bb0bb2407c11f82cd06de20ec42384d30cc6161c41c84590632186c41882a30c9e1ea47a4849f8b2e0bc441a83c307be12f492387b08633116442384d30a0a140c3018629107a0a2c1588267096a0fc4065849f06321cf22c3c36f108e20ec26982cd047e407c28285d90b76140c2d184770e8618a42c3828b0562099c21680e1012202aa3a1c4770b46198c856882b000213fc301861b0b2e20c409782f1106a0c34151827107ba0f7c4cc864f10821ec404187a30f5606fc0948fed0daa428c11487fd01221f521b7c2cd047e407c2dd85070c060dbc055847f1ab21d0c531812f05e20f741e79023123e40e406583cca04702ac23f801909fe4d6c2958f358386057a531c5bb0a0a176480f823f06de0ae4055847f1ab21d0c28186030c52161c1458267019603841e68a629ab30f0c17847438a0a176480f801906de0ae4091823f0b76140c30187430c520a2c13390c901960f34493892f126a24ee22c84b50cd24a623a1c50508060ff480f836f015611fc99c8123059a08fc2dd86030c36165c17883dd079e12b406583cd0e86249c4708935097a1164150866923010f3e1d383a903490dbe166901f047e13fc1b78639015611fc302812f05e20f746ac852a86df4ce4166823f203e006428285d90b76180c270836f079e186c158826704da032c07080ab03563cd41e6892f113a219c1559387039e044c49a805b0fa21a9c35583c100920f5c39d867906b201ac2508027096a2a7448f43cf86de407c11f82cd09c216ec00084ff025e0c847a482f10b2e0f741ef830d00b60f048f9913712760f3a7cac4591e6623aa7c4c4c1097a20421e7d3390246214c433885d1096215442d886110ae0a8422d84bd079d0dbe80f823f059a138479a836f00b60f7c7ca8643047d3d2623f80aa89c313849c24f35859a4f8480f4a63923e168c2fdc09108590dbe80f823f059a13840a29339024642b400c85bb09fe140c30183c10bf60da41df861b278e13c41ef852b0c024d6c5318663055e4f241b787a920221ab41a792250a8e1f2a531c00109fe0c3448288f5123e253e17e94188bf74ce409182cd203e08fc85685050bb216ec281860306ca18a41588267019603841e688b5113a24d411382ab0cd2044c35693ab1106147e01c818289c30f7428f85fa859b407c11f90ad003214142ec85bb0a06180c82282cd0c520dac14582b104ce032c055847f05e23d242b18063129e450c0919339079a244c44e8c990556014408986a50d5a1384433822714c6352c4418fab14b24eaa531c2271226227402882ab0a06158c4a68f3503c6319a270c5030ac60ac413681ab26ea4e1c441894d04f2298c2708c66929f018c2818563056209b41b59045107a20ec423883710561324414894f19320ab42a6882526ea4e1c0e7882710821ec413c8129009a40640f08c669e932764864805d0e3a06924a7c837108e0f0c0d585030ac6018c41482ad0a9a193c3d386790e0e253c3d8804d281201b27a1c14918f5253e0e9894f0cd62102166c5050bb208641664e8b80320584288852102a22102270c1e10dd90d3e442884b1e9206f40da88971a9621a2166c23f0c36407c85680190a0a17642dd8603069e0b34091933909c23d0c33182af27921ea480886ad022e011429e81a527e2450c14b826d03563d2474588d1250621627a4c8892506212a7a1c5bb11c2) (q (ReplayFast.packedGroup 6 0x86c05585cb05e2031423e91b508f20c842f7d26f061e49642da852d079a218c427885b10aa49dc6fc85911a5a3be419b8d3c879b13fc28285b500020c3c1e68df91bb223a21e6ccf509fe14142da8001061e0f3445193db24ed0f3627f85050b6a3e4ca0c81e9115222c4207840b0a323e2a1b9c00109fe0c3c28e88e91152216c6ec8a191f250d3e28280ab069e0bc48da83cc869f013c05882bd015608dc10d85cb124619542dd834f06e61e5c53f85ef02bd1e5e71f816310ba0fde50e8b2102a637821b9c83b057a086c2dd85cb12460d3c44982ab0786199c09183f704da057c137885d045e05b437986d50cf21e1453f8a3712420dcc2cf8797277623aa51bd28123fa1f1c4758023146d29fe27f852d07ce44621fbc89307ee17bc42e8a7f0f2e15cc88c47978d4e06440ca87968d4f1a9c0a9815718b129fe03a805a8e4f06440ca8e888d4f318c0a48c768bdf224c41d8001039e07240b187c700b621e497d804911f600fc0168bca87ef224c928883b07ee073c3e3805b00922b7400a8ae487ef224c928883b000213fc42e83730ae6479c1ee83e311d62424031830d28220144573437390ba248c27f89210a5214545d5819316890d3e1e181a527be068c0e281c7008a4eec42e81ab0f8e2484475822f0d12119c011801502b508fe1a7823f18d90d3e0c881951ca90a8e71f8ead190508fe0c98ca283c3141427f828f03fa41ac0ff416d835e06f444985ef1241053614293351549013e0b682a3029a249c157804f267208fc28285030c06452405880ab112608dca01862111aa095c0b4811310f21ab46a587a91242151c328416d8546053449382af02da013c99c823f0a0a140c71f820f118202ac11b94030c420fdc1a788ab03c200546ed434f846e086c16e940311aa4e7499a81fd0b5a205c041891509824d2a0f0c23f029a013c0b68e3f041e2304055823704360b8416e914911260a8c49382af2672180c0c081e0829b05b402782a3267208fc28285030c060d3c0589149015608dca01821b0c420a6c16e82e107ee1a9c39391b3215a162c0c0814d14fe0dcc442815f26b10dce71f81e102be04f442741e19c7e078409e815f109107860f08663024609e40d683730dda065c8b54a7f9bb610dc6ef414d9c7e4ce409188e1110622d413c8a870196033441181010106057c433813314fe0532393c0ab07ee4ce428284ff14c61c9c99a89e504e22a1c065810101222dae2da8642957322742de8898950f044c87482608e4f298c06f8727019a208c2de881e94c723842de88dc8e4f35fc21b8d828d4f08fc05880ab046e086c17082dd0536140c28294030c4245241a7816d0546048c301913f07fa46d498f86a70cce16f4470889d0e4e16b49b789e503020404138822b1106208c0d680cd0f473f3c3764727847e02c48a4816d0d4e16f444e80ab046e500c47086670a0a0ff42818621236a4c7c10d82e105360d3c15181230c064e7439389e502be024413888670f46208a353c23f0a0a0ff405880ab046e140ca018621236a4c7c10d82e105ba0a6c8a4816d069e0a8c091860311ba24e444c86630d4e4e7439389e502be02441388863103e1e8e0d79283019a3f3a353d13f26de040440f80cd1b090d3e027816d05464ce411f85050a06180c8a480b1015608dca01821b0c420a6c16e82e103021a9c3a187a3215a0d3c45047a38e86048c0ef834f111221bc0d682790f462ed4113891f82be214a3d1c8890a8642ac2a388d121c6236a1a7c6630246095c08986a50d5a1ea432887a302be0d3a3d1c54302d215342a3887521c621f23a1c8e1113a05a444146a78d4e1b5c2de88e102d2227236bc8dd02d22262317c62f03d207ac6a2462f9c1633ba24fcc111c3607a4608404f82da0a8c99c8123047e180c027849f086e452405880ab046e500c10d82e10c5e1b5c9ce8743123e1e8a4f2c8b50b7a22c23d1ce4f1be2057c5b587a30292219a48fc743047e0a8c0b6804f093e02c436b939d015608dc10d85052806048c99c914905c218bc27f8603227e47cc1fe84030e4e4a54048815f123e37146b187a311c20334411491f923e393459d8e490a7613e41959188923f048c3d188e11046219c066814916251e8e2de88dd1132218c4588193031a27923a1c23f02da013c24f80b1015608dc10d940305c218bc71f8dd702be2d440a488670b7a218a393c50505da0ff236bc16d009e127c21b85051e2a0ff49b782ec8d4f220c2de887e8c5f140c2828621086e11fc98f83fd002a393a30dc5bd0b82232a2c3c9390b86231a24fc0ab07ee44bc72543cd8a0a000427f80ab018a0f32027c505000213fc02780ab018a46d41e6c47908fa11fc9378915061e496445585b5279a2172027c3cd093e249c15193390c06224c02782af190631b40c9904f04a9013e151804f1125127e1e683f580c6016c1ef82f0879b08fc8a4436f847626f20ecc3eb0ab905b611f816d01560fdc78380151cb105b611f933306de0f3411f8f7f047e127c28185050c52161c1e686a709060a8c99c850709fe180c30d87272072037c1fa86d703b2077c0b6862f19fa42cc71785b5002a383439ec321025e4112317c1df0002027400a8e0d07ef0c8423e928c82db4ce428185050c52120c1fa86d703ba0a840ec827103be1b2498c800109fe07840f481eb1ab6) (ReplayFast.packedGroup 6 0xf0c0d383e1091a22e438b88ee891b06ec18a8688834f140c1b381a711761c5c47f41a78252134422e83c30c061bbc3a28617095a0fbc24685c1118a069c464448d88ba123421d84c30e5a24cc3bc929a8e8b230c49487178b821c2628a87059d1a389437cc14921311a8ea0d83c30c062144431885910c21ecc22e85c109a204a435183e110ae069c43286ef0c2e217a377d2d5096e439a351c85525e60c547b345fb8232013a277c3af0a06017c1f58560869f0ebc0ce807500bd0bde49087c7124a48bc40b87630f26143a169c56d09fe1c22164c50f098e26e2163c1c30345069e2618669034d08ae1158829009a1ec2115c05100961eda0a6c0190a42406a074c54905b102e602d83df00c5013e641883b24a213c41e1834f009e141427f85030c0602c405582bd046e086c32a85cb01721004163862701d2053433285b1059220f449588ad0246135422e91cf0456163c3c187950e96206425f85fb122d0b2627883c3099212e416482f708ba11641bc82d327760fa434d81a50f9a1a94912889885ef048c25c84c90cca13bc3a292990d4619dc16991cf115210b40418091100e0a0c84042d38972246c458842d04fa020c0489081103d0b26421882b08ba09f48e7858f20e10b1e281924d057a0f0c00084ff0c06186407382f7058e0f741ed83df0782506c2938379008a016c9ef92d3034600fc17386430206162c16984c90b520b2441a88330f62209c412867d805a008c6a745a9897612dc40842c982461d14377867705920a842f088dc85a720f446b88fd10f61c1440c42c785ee039c281924d0786000451b8063058e0fac1f38d4b007e0b4c41e890b11da1f2447e887b062a012c0168bc685a7018c33e82d3108620d441988370f62199c25b81291bf50b4e1bc82d30cce237497680d314f10b1e33e80e70a0649341e182c707d216a422e892b1086237444c890f120224c4069835b0a9236c22d4d41b00c6039c2d4883d11ae242c49487c9112a23f4150854900964a9c663899d097a3f5a2d4c06305a620d441b88410f6220a41ad84878a92013465f42c7a836018c33e80e706f2121c16382d3106a20cc41b8841105212dc1ad8549155e37ea169c12305a6234447b80d3054212dc8c042d382460b4c444888d01a60e8a243c0631256210c44c82d3121d0bde281924d07860f641f083e307ca4bec51b82f706f3117422d88f085ef506c031867d01ce0de4495884305ee243a1bcc0630cfa039c1638379106620dc42087b11052144c18a804d19610de617b88d10f86223c48688e701a601242898c5085ef0b4c44487b701a6012c4ca42d382460aac02886ef132a122c2438cb8858f20f448588ed12520b4c44a4275a7f62002074c4f10786141427f85030c4e24b449b814d0992199c22e85b101d20f641f083e3146e0bda074c845024613fc48184b725322474214842d140628dc4888985113502e602780b1057a02ac11b821b0b961954641883b07860d3c28186030c2e187413a85a919de02e416380e901be12b41b3930307ba0f6c1ef818328360de442288df12061c144404379800245a426a8839106a20cc3d8802b061502e667784f107862a6c1ec83e307ca28dc33e941b05ee1c5c09186f90172246c1bc890e8e2f20e43d884bf0252394205cc1230df202e448c837912191be6474888b11ce1efc25f93fc8173048c28980b91122223c1bcc4bf1bf502e609182ab0172241c3e184bf00921bba17bc845126e23cc488893311360b4e28980b8858f33bc05880ab046e0f0c1638845123a208449b89030246135425e81e10cce1d14459867726210b1e67780b1015608dc39882c709aa19f442187fd07ba0f6c0f08841106620ac28986f8858f1cc4332850509fe16bc05880ab046e49441e18503058e032c256835906ce0f3c1ee83db07be0ea429382d313c20bdc041816306f220d4480888d11fe233c4528123055608ac0d9919a86f31cc433287170ce60de4013863503061e6c4d5874b14be2a5238bc665116222a441588a30b1a30f21bcc6730c6a1c5c1bc42f780020bdc07f49e18002027c4fe880685a7141427f85af016202ac11b926f03c24e5c80080831022203c9be8d4d13c10b1e28284ff0b5e000416381e12002037c0218d6910050b1e39882c702460b4c42188391056473c2c6907099df117422c891a8cfb13542688836858f199439884ef0e8a1d2c33e86770f360b1c42191cf10550b1e08982c705424adc3194731897e130c47c45a989e2141427f85a9095a037c048923b085916a6278850509fe140c27380930b6210a41be8a0306cd139e27880010a0610ac2d4837d06cd09d6027861d0c2e02c415e80ab046e086c2e58655190620ec1a783ef227e47cc8eb827509ce1cc43fe882109aa207c21d872d0ef2473c54688068e6302ac04882ec89cf000422e845b103e23c404883e907c2477c07f4275a4a20f0c677827519fa135406682a102261aa4398843b09ce48dc04182ec99fb04941e18843108a199c22e84c7091a134441b83d907ba0f6c1ef83c1106a210441987b1008a144c015916699df049441788dd11be1354333845d098e1232641c04f0b7602c499180aa98db07140d0483b907602c2552c32b10a92a1e2c6810c946f068c0d281c500b920ee86d883a943b064c50e483b809e0af4282800109fe)))) (q (q (ReplayFast.packedGroup 6 0x90411d834b13c23fbc04189951242235446089491155265622e85e50f021e0c3838695245e23149d487f49253041c02791a10586488c2a182e505d6060449481290032506c10e9251132a278422e89b91442231446d887d115e1704138829d036e411a510c929043a00644f0845d144217042f090410f0128864288a03848202b24f0d41b118e24c446e8949116126e64c288c511b621f445781d70b8204cc6fb499585ca0bac0c08235046e2654430887d115e1fd4099801f165d265611b823505ca0bac0c08019043a150c0df89b9130a22c443f81331329261622e8515130a17924dcc01905d60f0c281886310be1f5c22e84c91372055491583d9008a2a5a4dcc1290032506c2a183c30a0626e24cac235046e04a428180192836150c1e1899510c6217c3eb845d09922cbc4dcc4e30042158442c8855206e0f8402286ef10ad26564ca87f7003e371a4cac45d0a2a4d7c4c2d1a3245d24a6094801928360f0c491892111aa21e40df8273125222ac4a488c1046a08dc42e87f10a2a04cc00f8b2c929306fc09490410ab124a600c8923043a08cc11d88c110ba0a7417bc5151fd505de08380190a0a13fc91185b0820f013c8d0854305864944282800109fe180c10d81070a2215b43a283550b1605dc90980ad075e0d3c13682d304de18e44948f0f07da14948e481fb26de16dc256809111b200f417b920d0db625243e087af0f861f243da835b005e307a4a4c949245e1d8c3c98630929323fc430887d16ce22ba494c4ff07c249ea41dc7af257e1f3a0bbc04f2342041c161856d09fe140c0bb83d907c2158429581c3023206820bbc04f2342041c161856d0e8a00040bb87b104da205e14992d68f6307040e4857d07b62cca0bbc0cb009e46840838355058615b43a280010c0600fc0bb80d901ae2a9c8d0856d06aa162c1618745043649441e181ab05ce0d3c05693352152020c04887fd0252069c3d88e07005a004c5e547fd8f761ee43de81f584e207d23d8c7b110f1069e45d88ff119e069c45247b190fa21ec43988770cd212dc3954177809e468408383550b160b0c38b817689d715b427f85290a4e070c1ed857c86ab15b427884ff0a0617f4880852905a60f6c0e1856082ef0004021856d227e032c02787450a22150c92883c30c060bdc36d817705a220443d7835510050b4695f850f25621e6485b87ca82ef032c2b685110a8613c430181ab05960b44136826505a60a6427585fd0b4e269c31987910f321e6c37287070d4209843d880f3256205dc3da47b1903a48bc3d747458a060f7c0e280530ac11c5e6d3861701c91c262b684f109fe140c8d991010a520f6c81a85608db71f3c481835511010846016821083eb0a740fa81d70db61b9412f44eb91be233c40587ff10dd13a627484eb02d91c1645988a510d61ffc40346a3917a243446888a7034f19a40b6c29d127d041e02782c30436468427880010bfe041c90980cb015a05b41ee83e307d60f9c2b8901b04da099406480f901ca020c01e861703060a6454689a7034e248c3e6890f1202207c49b837902520f1626883c4834f49441e186670d46119c0d387051a9a1f020d3c85d10b2215c40081a710911a8e47583790d451c160118d4d283d1a8e47388e3101e21c40d3c4d1129105b602782c30436041c909913f019613c42ff91a124a20f0c301941b02da07140d388c512621f2c11285c108ba04a435191570342159c48681c310fa1344430870511de0f8447f92a5129224a406c881c8e0b117418a80230a3232ea351c4f10bfe24c42818561112e0f6c477816310c204ec28c8e8c834f071427885ff0436150c28181a7118e1f34351856111320f641ed843911e205c443181c902c105c60df813b044205c2351c7cd22ae06842b381c310c610e41f088f125da145c0118b8a887321fc3e68001120200fc1aac02d1c0e084661784371841071628183df18da15820d3c4f10bfe086c0d3851506aa17040e2816325e50716000850307b60f842b081a10ace070c424803f0f66215c0168c2e834f13c42ff941b0436150c1e1800109fe140c0d387bb025248bc3b287070cee07142b083d907b60c3445d88b9042208bc1aac16310a1084622e85e50bc6162c21488bf097a0bf43a384391e61071622e81a10e3e159c0e1886d10a208bc94d85e50b1607fc44f81331c2e10dc70241a788ba08942e08cd31d1a3b7c2f181910f021c1c91785690f6e06ac0d0416da8362304491816d02c621720b6c2251242150c1e185030a2a06f42b4816d0ac2224c1ed83df027623ac3e38171804628820b6c7630f261db40279213058606842b381c510f21f1c0b688d5053a0d520b6c04f0c06186406b892512b2205a083c4f10bfe013c161821b2342150c92883c3020e01141d7834f02c209b413784ef031648b402985fb02e22304491885d12421f1c112816d0a2a1c24094870482e3506c1e186a3034e231c49887cd044206f4094817104221c167f59099041a277a108c129037a0884281851711e20f841b390410de60a7410682111c7e45dc7264171921e140c382851711e20f841b389010e2e38fc72c8e791aee14ec1ad825702e23fdc06a4717825206f4110814b02a637dc761848d841649a20d3c3c3091a069c45e87171219123611787bb0f96170428a81bd15663a348338f22834f) (q (ReplayFast.packedGroup 6 0x69490980cb0ffe21d402688689907000401e81830f8223dc408924925622f1e7038aaf983e0e4c61549598a0a140c3138319020e1954928804f0002180c4ac83d907be00f40c18aaf008a01645e389810f82233c408888d24924ac40b48c089303000401e8183187a320c4018981104200b46284c8383064ac45b3888111be3b946b44b6783064ac44d4828318a221bc7728b6698a306dc3404c3d83061edc3de87af0f6a05a475d4bc7809e256492881070caa1414281862702322aba5b3c87d10064ac48d44ab38f6a00843ec4aafa42612a41e049598a0a041c2eb8019063216ec4ac83e5154e218442e885710b22154400866909a226a40928dfa954f073c0af4a79a4a201d4039815f030618d24acd251009e0b0c08386550e42017c90980cb009e494416181070caa1c844ac4a3980de06fc0d88896940b21c42688a389407200c9a78e068e4300040d181a525a6070c390863492b3141408385d700320c6402782c324a213c4000860300be484c05680c90106280c13681ab078a058c0e485e727ba4e5c4ca81290d462a5c5028a7912b2200a54bc925110225244794a79898e4a8a1e2c01909fe14ac40088650c020a0c1e24a03803213fc173826f02be14ac40088650c020f162c582c88633041c32a804f058613c428283dd07c60fac1f3817700be484c06589b9144209b413283190bae02b40a680c901f2039430b8a0310ba1ecc42b885910aa2004432845b025226a41e24a03809e0fac1ee82c3020e19540bb805f242626e4510826d063213c405680c901f200041f1803d0306280a18cc6550b960c62510c5052245280e00083e307d600fc0a281070caa013c161817713720f7402f9213227e032c27f83e7061a494427883c30c0615dc4ca8a7f025200642e585e704da099405684290192020c07c80e50c2e269c4f080231e66507c501887910ea22041e2880294070f9c1ee92510786381c098934e93c3141427f850310e2239440787ff11e526e61f583dd00be00041f184ff07ce0c3428192510a0a27240e681d10ae6265431a876510e2239447389b911151d9601187639bb24da45d446898a322ea231ac85d109221644a488548633057c53f857682ef071c0d14107809e0b0c92880012342041c17280190e8a05dc1ee83e307ce15b49168d3902c6017c01f9213132a44fc108892311f623ac42e8879144214640168ad082ef013c16191a10e8a05dc083801905d64944278800109fe140c3448319008a484c0d0913f0ac20f641ed8527061a058c214886314be08041e64319820e006434482e505d60c640c0887e8633041c00c868912620c6402791a10a861b6c480863507c24bec91788f102c619ac97946db805a1692344c3190252041c00c941b009e0b0c8d0874505ca0bac1e180010d121dac38386870ec60db43b28045075e29e436d845d227e3ecc30b8181007e040c4d48a968db7041c18c86890ed61a1c3b18765008a29e402791a1075e0db4383801928360b0c3a2817705ca0bac92884f10786000450186db004e00fc805817313c11b6e1b6812902fe190c36d84c3152f1d1c2688875121a00b48054a7985ca0bac490900b004e00b40bf887894071174235846312421fc448a900b085a009c015802d012205fc40147658ec60db434487650cee013c16191a10e8a05dc083801905d64944278800109fe140c90981a1227e15841ed8527061a058c2148a5f0402280c1e6845d10b9297e00080c3015a08cc04e4a0389fe149c10083cd109e4bcc9c0885a8ec71a2418c8107009e468417282eb0c6a1d8c0c088728ec71dac34387610e3200642a183c30a060f641f092fb0ac240dc022876302c6280c42e476385ca0bac0dd806b00da009c011817f10e118d63b187930ed61a1c18c804f058646843a28177020e006417283c30a06180c0db863507b20f8497d8561206e0114035806d004e00a40b1811902062004011880e944323ac011885c9407216416c885492b3013c28285030c86381c9a7810324ba242606b86268c6b05cc000803f0c86240c14089590c6a204425c925d11f91a2618c804f2342150c344816712411a2618c804f2342041c17282eb0a862424344818110fa21cc91783e10a2621c2344c543078606dc8e680190786140c47f83d907c24bec2b0890d11de40dc18a80450d12058c43049098632041c02782c323421d140bb82e505d6150c1e180010c060db45018173036e00b4484803f0f3219e403581671812300402281910342225a501c16713c30b94175818110f924261b6800102e600b401f864302ce30245f9893302f2130c31a4319820e013c16191a10e8a05dc17282eb0c060c640c087b4863300643e687cb05ca150c1e183190c861f3a18cc281239a1d8c3c9863112b2163c2c687af0f720c643e2474587d61d120bbc10705ca013c928800102ee0f741f183e7245a34e401f805f242644fc4ca821110f223ec4848893137300b40268bca84230844438887510d24d4c0268cb2842313fc28185051c0e0844472831511ed26563e387b50f861efc4a4c3151c0d05de2c581070032087417282eb009e46842a183c3030205dc3e387cb0f9a1ed422e81b9125214543d98235140524a68d285e482ef041c0bb85050c2e10040278da70032506c2c5821d2342150c27884ff125214442948527046a) (ReplayFast.packedGroup 6 0x58431c8295052210a44e181ef879a18d207ac10709e2141400084ff0bae006407a8617215a10040f780ad042a0fa41f2830d019244dc04f421581ea185c30c81ef015a141420081070bae42b400c831909e2000430186f1127e0a5410a493f8a0649343ff879b07b2204c3e1890d11a222f448588a7024a06dc33480d102d91ffe43e886d100621bc3da886b10f619a40df829d024a034449f479b800200ec0728d690d46307c5e387479dca235a378c04f058603d430b861903de039405692130a0a041c2eb90ad003219542788001071e017c0d182e7042b085404f80c88d471a8c014879a8d471ebc0168810890f33dc0bd8bdc859f295454a41ef8a0603d430b924d0a0a041c2eb90ad0c32006418c8655009e0b0c9288603052e09b40d581ef034a484c1e080cb131215ac33482cf0396085433e8c990a3e1a8c36f8129034e4a941ad84871126116444846df8f76075c3de46a391561ee445288a908b2139609492a4859f180c18c80f50c32141408385d7215a006402782c3052e09b40d585030c2e4934928865503de0f0490980cb080206940568989059e073c10a930f0ad60f0c55184e48cfb1f0c09486a28ad70f0448688c511b622bc0eb8c9889cb19a42b587610e0e1ce4272867d1151139625a8f950dbe04a42728ab10f8d1b7e35184cb0e8d19f63e288d3117e04a42ac42cf80320b0c14b826d215a494427883c3000213fc0ea83e907ca01dc295830d0ffe42a454e860109463144041858b0cd20b3c9bf88a8859f4fcc1f88a45150107be083804f01ea185c30c83190caa04640f742158b46190a0f7c5050bae0064161829704da01d402281ab215a16ec92883c3020602b494380270106024433e92d30de2072402f864307b6162c2f381ef18a2253c094806b0cfe19e436f8c210cd20b3c44b82151189253e00084ff06221f043df894f0f89314600084ff062223ec475894f1229308600084ff06224fd461093f311fa253c4764c2191a6156445441ef90961ecc430885d10a2214c42a884f10ae216c42f82a5025219a426481f3043e07ba33ec075035614142eb90ad24a20f0c000803f07b20f841c1805f0c86070c2c585e7094619a433e87b310ba216c42f812927e519f6334867d155750646ec8517136a281619581491cd126d65a28959802a2e2a33ec7bf117221c446688a302524f4207ac505020e175c00c8655009e0b0c28180f50cda484c056867d12b226d431349598a0e140c4ac83e507be01cc1b3882101fd25662838001121200fc08180ff05ce02440d190390752017a484c50707b2017c0d182e7020604041bf8821812240e233ec04f0cda484c08386550586141428192d3052609b40e5920d0202017c1d486270de24c2c0c1466d8a0a140c06c8908878b13fc1b68001061a14ac1e288b9111604ec7438b4702ae37321e2d419078a1f2c44b88c5004604ec6a343c58a2e05c67b0832b175103d628281070bae006418c86550b76013c161925109e2000427f8603078a05140b8866d25a6060c013803d07d20f7c29593fb0c0204942c580f5124a24cc481891111e619a44d48aaa8cdb180c02781070caa0c6428285d7078a05c40a2800109fe010c33683db07be14ac33e879925621e6e3c887c08f3330049658bf28cfb000402187af1006204433e880e8cdb0004301804f020e195418c85050bae0f140b8804324a2140c1b3866d07d2320c3cc87af1006204c4108e07005a0a0460f839518a11e66281836719061e4400080430f32381c00a8c008f33140c1b38c830002010c30187b510ea2d9c30e8c1f06b621ea3c8d2b1005e1ed2336c603009e141408385d70032195418c83c502e249440008043152e280c278814509fe14ac300858b01ea2564074c4c70b160a0c31987990e0e1e4438c814509fe14ac000830d07da0b0c92880830592032c909804500ea014c13681fb094619b443c887510e203a4434466d805e19b447140f5898e0a0c319879b0d4213c407a808312b303240564171828a006492884f10786000427f83d907c20f9429586010b1605c480a803b132a280c54b8665098e143c3cc879b0f2619e4350843500524284037808301923c7a21ac879140a21d20b8c14509fe14ac16192d30306017c9fd80272426032c95f883b1266244447988c9113615240b843c592b2187428281070bae006418c86550b76013c161925109e20004301843507b20f841f2872100be484c05680cb04ca1f3c01d81c91aaa0f123e7d2510306280c4ca8125152e199426387cf10f221d44388aab89a237ea54bc183152e24423e7c029155603ca21ac5050802006492883c300024b6c02187ff0f9e1f0447f88fb1206204447e92490cd24ac42648e07184210d48b447cf8032000402187ff0a064934282840124a21f3c65c83c1008a01646778803104206dc01682810d0133be9588cef10fa22040df82830d0133be0db827f1856302460086810326226a65cc0190002010c3ff8503249a0fb498788591002217c1ad92b1183d1ffe92883e907be29e49cd86348f9f1f3c3d787c90f6a00bc60f87ff178f125c61049598a0a041c2eb83190caa013c16192510002140c301895907d20f6c1f093c7007a320c5b387b3058e30f25b3c18316ce200c4098e07005a2aba5b3c18325622d9c4408bc712212d9e0c18b67008a))) (q (ReplayFast.packedGroup 6 0x416181070b76195418c80f50b9603a41d1921301422884341911902b60e3c4a4805f03464b4c1738103020200fc04183e106fe287443187d725e629c611893e6943b3c7c4fc867b07262cfc5c5814b164d27e659889f9169125261c7911924a20f0c282800109fe140c1f483e500e601d4029830d06ce040c79e828f052e128c2d88a7909ca06f44a4838f171a48745cb83930be91a0e27f93df0d060fa40e7906e8d0713fc02f83db09c7149c0b1415b82b601141e1911900ca287402f868310c61ecc43084e3037e48aa50ec1a300b20b9c51e808302011a0e02292510786000427f805f07b20f6c1868f1d06f21f343e587bf283a06f46ec91a7008a0f0c02f83db1e3a0de43df87b7283a28745a24379845a06ec036922b0d06248c3488379017d056e27f87f10fee1fd43f6845d07b60f7c02c85270f5a1f740b181bf0fae4bc478f822f142e28740ad43a3809e04641d14a5587b228e6271815480cb446403283df13d2243c42c8689804a1a224a4c025148e23c43e7c515234d13963f887e912921f621d1c0e9009e19b414b850301b2493406b913f01960c6408380f50b96506c32a85bb0586494427883c3000213fc30181a501420f04510826d0f9e072c28f81c907da44641a88311147210b40418a3d139a0e8c3f887f70f5a1fcc3f5845d09c90e8ea0d812714aa248c480892b08be13441d14a55845a11ac9f380bd0a2a1a4c3e588970cf2374251ec90f0fda243442c822f0a2a4f9a51cc00109fe0c4428186030b16109c8998183004e28f43f687c31472216251ed1192836273451e87cd0f821f1c3e587c90f721eb423584d10a2a29c41d14a3d94721fc43fb87f50fba08bc2a48984947308b400f8a390d0619dc3488715017e117c49149cd90c61ecc3eb885710be11ac2724991834a33d43d988611096501c42c47cf81d2013c33682970586041c510826d227e03d42e584f10a0a000427f87cf00ee00fc07b83830c8607f47f747cf81d2013c33682970586041c510826d01ea028406b80d90196172c18c86550b76180c85480830a06493492883c1034a506c00084ff0c86162c4c087db127e14440ea83e9061a4bcc97b8a7d0296055c3e78d0b0fd926061f08165071524fe55187da8f9f1dfc491890f0f9e24023edc1ef152a1f6c480874d0fd51f6e3ed87f10fee1fb43f9845d25491f6e3a68923121e1f3e495845f2549085646e874d0fc907be00087da81d3041c07a85cb0632195492884ff0a0603a40f7821525f629fc293823527be0f6c1a58f2106ce017c64182c905321e460088c00842b07bc0c1821503de03a407a82070632041c02792510f220f641f0837d0142058c31a8f1f26a21f3c909805f031624fc5ae917b172d24fe6b48b1526a621c23e7c10701d207bc2dd860301961f3c3cac6170c3203923c8c5cb0caa0b0c1e1800109fe180c18683db042e1e440d1805f24260994072861705051e46050816303560b9c0ea81a5008a04647fc86f112021f0442b87eb0e43007c91546f182c60b2427e450f900621ac04287d889fb2fa43cc8ee510a510d6281836719060b245b387990f650856928835104290b26351879110050a6665e8cab06e22f2a141c50306ce320c5b38c3c842b07bc074810701ea172c18c86550b76013c161850509fe180c10a913f23e63ecc90980a10c2e187402281630506162c9b785b1264e0e2c4c0890110ae20444718903045e119c3ca42838002058c92884f10a0a264404b939703460e2c4c087c110ae1d94471421581d2041c07a85cb009e49442788001042a10a41418233040202844e142838002027c0508163079a1ecc42a884f0fae008493b4215820e03d42e5804f09e2141400084ff042a3fbc0508096842b162c0f780e90632041c07a85cb2836195402782c324a213c41e180010c0608cc0508163042a0a0c13681fd03aa020c04c81a500b216b4390899514062a5c78f89cd098e143c3c984348507141427f863903f6430a10ac18303df03a408380f50b960c6432a804f0586494427880010c06009c01d803d25a60f641f092fb0706017c10b92130142032c89f816304ea07bc2c592bf042a493c04c85ad107624cc49b89111136219428a940a842b141427f91bd1fdd07be0b180cb004e40048488429237a0f344318865109e163c95f40e9820e03d42e583190caa16ec02782c324a213c4282800109fe180c1f483e507be0c3429382150c2e03a42d881ef008601cc96992130142058c13a913f237a10a41e6886310aa213c42d84fd10ad07be28284ff020e03d42e582150c2e180c02785bb0caa0c6407485b107ca18741f4852700020c341ef84f103060a640f7913f132202846cf40e98a060f941ef836709fe2ab4928800107d20c34293941b040e0f0c0ef823321122a5c0c18a03024a131c0b1863501d212b41f7828311d623c4473845d14790a0e7e28f9281d30f7c1f283e90196046403c93970926162c07492be842b0c6427f810701ea172c1f4852700020f9418683df009e0b0c92885050a06180c20082150c4e4b6c0218a03152e0a0c0f793bf135a4e5c14280830b16099c06582c883df49442788505000213fc2d88429013e058c0f742158a0a100418c84ff020e03d42e583e90a4e00041f2830d07be013c161925109e21864072921301422884039807504da) (q (ReplayFast.packedGroup 6 0x2084856935b0c720c3c04e826d13a6070428f805f04ea26448db87e90f5a1f5c011941093a7000404e84ff061e14440b184a303aa069408c89d3250e18d45018cf50a2e46dc3f448218a0a140c310861f01ba503c8a0805f029f0b9c0d1410b82160f841ec836d009e03a408384390032494400084ff029e0dfc410803b02e6250453092d30a56253402f8a5494c31414281902f0392188414a826c94ab333c7bb8edb1ec60e5439390f292830b7455a482187c20f64074804f0a0e141428187351282017c08f905905ba0ad408088210c51250602780e90e6a041c21c801909e2141427f8503057e068c0ad82e70a5604048a0860126de29820a7c10b07c20f6402780e9020e10e400c925109e2141427f8183132a053c4a0815b0a5618d42ff86010bb2260c50180a100523c7c441887d10ea15145d54941809e494407481070872042c1ec83e1029e060c4ca805f128200a4501873502060b7408f4941929a220c43c887d10ea21c443484d3037e4d4c0268fe6829f053c0ad86a3929a30aa0a7c18309fe14ac31a8bf115a205245ff410b809e03a40838439003213c4282814f0bb217fc2fe89410306260c1648c2b24a2060c16486a31c0e14142ec8a23185e30046048c0f041e042a511c503034a2ac40228367183e0e4c3e1916712191a8e28285d9110621e443e886d0b8630cc53e8545156221d2164c6a3059221ca4f4c48717ad260e28285030e6a040c31c82890c41250600084ff007e00f4149873503020b840e481c1023e14ac1ed805e829f041c00c80e909e2013c282800109fe140c15d814f12820f6c790852b0c02060c01e82930e6a3fe4080811f0c524dbc1d484ac9283013c074810708720aec0a792d30002017c08f92d70e6b141428180d901ae18a20a7c107009e0aec07484390a0e1414281898306ce053c02f811903460b9c7fc86210c52190c2d19038829f260c1f6804f0576047c89f80e9020e10e40d2894d0032028410d85bb09e20f0c28280010a06180c98781d504da09941378621215a0a5c31c80970c0210b46ce8a230e6a40540a79277044e26349d682ad12821f1448c9019120d053e45588af09a6053a39ac735109d260e02782bb01d2041c21c925113060f04554811e9307013c0838019057602841ed84ff0a06086c074850502322424802852b02be0b9c4c1490987b6058c4608f1f175110e600c925109e2141427f85030a86157c2ae83af057e0f641ed83df0342159c0e1852b0bfe176405088c11e3e2ea478f84ff00020c3421c941111dd23061ef8a550fad10e6000803f0a0a13fc28185170f7e23944388e0700261b6a083c0e924a2013c282800109fe140c2e981070b0e0b1c460855f0aba0ebc1d382bf07b20f6c1ef81a10ace453c1868527038644fc48492f3063210e44914909800200fc76f8e25175e30a47bc8cd30eaa3d1a460c0e9009e14142e981070b0e0b1c281860313d22a044a682bf034606940ad82e705d6446446083e106ce242249cc90f0a2a2432484c0e924a213c428284ff0a0603241a8878f252a099c53048c1809e03a428285d3020e161c16388c113d2180c540894d02b6446415f81a305ce4b4c0d292510a060fb43c782670c52242458a8b2725e60c6449c854512612c9e7b380151d192c56000803b10261f0c473890f121a21d4014851318512a0628285d30b0e0b1c46089e924a20f641ed8a81156301640d24a8189fe149c000830d058e14142e98a811d1a399c7378329155b23d44778a9d8a8e222a540c00109fe0c3416385050ba62a745408e031c1a37a4194819311152a7627f8527058e14142e98f231dbe064c44e88931132225c443888b09a6089410591850b3d2a0627f85270002052c979824102c2072401f8a7d002a381a53ec88310fa151c43449e9a4a23dbc00a8e9a8b0f0aec8a342c7858e161c49149499246243c45892ed0c5e3262460c3df0c9625344608241154d23061f2800107d213fc186852724a21f1e30d83a28d073ddc76d8f451ec6333c612853b072a3e8a1d1c4ff0a4e14142e98682820f141407485d324a2013c00084ff0a06041c1f483e507be149c186855d0746192c4a6861b0d07219c431885d25e616f47cb464b857e43d230dca1725ee3882083c50501d2174c0278107074706f405642c78c36249c2df88c0837b0aec8d7415b857e0b1a0a7d1b10c95041e0748603029e0f6c1d1810710ce1ecc430885d10b2134c2de85452846192a083c0e9029e0f6c1d191190a0a174c0ad893512421f2c3fa85bd0376007c0838b3502962d320adc0e9029e0f6c1d185030aba0c9488c85050ba606f428a87c7020e1fec0ad86830fd9041e00f81068f8f1f443e389e90b7a1a0e2a28f968747140c2ae9119127224c43e687f710c6243c00f854513f1053e07480f5029e0de618c89310a2e23c218cc5150a3223ba0a7c0e901ea3c7c88c85050ba62ebc0a7815b8fe21fec2de87f6829f2cb45a2814716b6141407485d3175e4a741e1804f020e24c449187cd118e0aec10d8379029e064455c4107975e03a408387d10b7a1f1a083cb5b168a2ebc94e83c3009e041c49088c10576086c0a7922b0322224a083d251171603a41e1804f0c3610dc15d922b1742011489f811e81eb446428285d310ce218c3d9885d0fae4bcc42a85bd00422eba074d251009e) (ReplayFast.packedGroup 6 0x16d20aec2e514be0402083c0f505ca0bac0c0801905be03a402785050a06057432188210cda45040808103023e0bc4056862701064cac0138a2114be115c90c847508464c8411984ad0cc23c3c01a81070f661f5c424884f10aa06dc81d415d8a4249ac00c91190b160b9417581810a0a13fc2da821113721f1c1bc90150032087451c8a8102ba179449088ef121a1fd43c08025078e16cc19e4a8188ba119c4754a39a08a248c47887f725da00945c5415d9472239c4538875137604cc0ae4a39843a17943c087070b660bac16f83c902a224a42a181a31116224c3ee802506791f1e00c821d0fae2164424886310c24bcc1e481b908d61f1c49449b981d2261623a82f08f8f0bac16f85430a92068c425421189fe141400c85b5223203d417282eb030203a402782f12096115c2fb921908ea42a494b80270946041c3eb8849109e4bcc42a87b30372008481d89e303d22db2083d1191e3e2ea488c92f726d24bd207ac2e505d6060400c80e9009e141400084ff0a4202b4119810705e2084441086430b6a412c90c84750a5a4a5c816803b01ea3c7c1c682c9159600545614211820e02b4119852105d603a4027860304221f1c2a890e28f8f0bc43e3847505ca190c22b8001012e0bac0c08019043a27f443588b1100e213c45988a9115e09fc28a8a388f8f0b9432182f108ae000404b82eb0302006427f852d205a1e1c94b87691e3e49da3c3c019043a218c427880110ca4bcc3c3421181d2013c08380ad0466148417282eb0302006416f8505000213fc2d887950c32047c51080550076084431ac2c909f9041e00080ad0466148417282eb0302006410e82df01d2013c28284ff0a06411408391411372162c2d885b505e2047c8258475144214b481684a30f8e185c330836b0a8615841c28053007e1bc44ca86351202261447d47c785d6006427f852d205a411416f85032412068c4a687c69373013c1728107228200040568233012e1484175818100320874074850509fe140c30186431042484c1788a2108ae44544dc902d0a2214b423a89fd143f22c440388b3143e22a451cc4c1150d27e600c821d102a247448d84c70b1e04324dcc001012e140c2b0805313fa1da24d8d305269a1fba3b4c001007621ac403884f0f7200a43cc4107815a085c08343a3914e221442788af0a92285a083c0e9009e006405682f1141a032c0008233012e148417282eb03020b7c28284ff0a06180c08c81a10746198438b85610b6240b4296834d00fe27141c282c9020e1c121d1c0e9009e006405682f1208a08cc29082e505d6141427f85031042158c32185790b6a44644a684751472285c1d14521846a02b2108c01905be141427f9025071a0e240c486612226412c2da4107a7ca28049738bee81d3013c00080e9020e0f741f183eb07ce084429082df05ca00644108d390c8600fc4c182c90ed24e1c0564769a4a229fc31a8f1f1a9d148608383eb00020f9c2bb83e307ba03a4928804f02be14844d88d4b007e260c3b449b1820e15dc1f5800107ce057c1f1850307ba03a4928804f0a0a188430f82b51daa26c401e876985921e6431a4521820e15dc00083e70422057c1f184ff061a140c1ee836701d213c402785070a0a1484310861f056a09944de8ed52072025c218452187d600041f383e309fe0c341ee92511a96190c887803f04de0a5c2728635012e0b24501822d1e3a1da44cc927711510846083857700020f8c27f83e7061a0fac1ee80e924a213c40278505150214844dc8d4b0c8600fc16e8297132a0b244fc856d0346017c050811f0bb244fc2fe842904220b1c47588fb122a0bf460c49f980020f8c1f5803f07ce0f7492885052036181431a85d30b0e0b1c4fc49b98a422a0408383e707d60f8c1ee80e924a2013c28280010a06188430f810b056a26f476a89b10b5600f416480a10c0a306c2ec82c7243a304c5fb81eb1869148654081070aee140c1f183dd06ce03a428385050a42188430f8265207212b49b78a4a8a432a04083857707d60f8c074804f0002352c31c8521007e260a2bbc1c7137114861f183eb1a720b24000803f0a060f74282826d05760afc2ec856300be15dc55a8521058e300c0088bd0956b13c40008a7f019242b42d1809e9503041c1f383eb07c60f740749251009e141400082eb05ca006411b82410302174c1638a7f007e18d4410864313060b244fccbf71806052c614482185ca0b7c28285030c42187c06e8266821714142818621056a2082083c4ff020e006408583e913f229e6553852a89cb13943f64a399c12373a4fcc9f901d2013c08384390216192c1ef894d07d2006492884f10a0a17fc30085d90c720aec13681cb00ee073c4c8863493f303a402781070872042c32583df129a0fa400c850509fe140c310861f281e29e40a289d38a56264650b89f91b9e054c710410b809e03a40838439003213c428280010a06042c28885ff0bb20aec050899113a6188430f88211daa26c401e82c90f32058c51c87d693a7264402780e909e2041c00c810b0a22180428285ff0bb20aec21c925126b618e4540811915520f044e94a8181d2013c28385050a06047c8a08629273e40e24e9c00109fe0c441a883ec9323013c07484f1020e006408585110c0214142ff85d90576028421c9251000213fc1ec83e102c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17a4856850909f6276418784a30fb619a419e88ab114622a445687b907aa14f219ec001013226c493b8cf5122a2004260833c8dd3013c08c811b04be03cc89f80cb01d20bc40638505000213fc190921912ea40241a1847d08f602640b1821b0dce1a7c2da875f102a0ef2373c50509fe08040fe86390b5d04c6404886d117222fc3dd83d5010e130401081308b0b1f4c3ec80290f59097e07482f1018e013c28284ff0cda177c12f847f08f24cd45b5425f809e1cd416180c70bbe09b40d580d701b203cc89f80cb01d20bc422b8603127e11ec23a85fb0b0a02b418989750686497c10d81630b76195455883bd06b2252439d86e704e605a414f825f04c21e5c49586e909921baa373c8d511a61b9c46b425f84e60a7c12f473b9126225444886e7899212d421f84a10e761cba12fc2310cce049c0d5845705b640a436a86950dce1e1405e825f0bc2020c2c581ed0926166a4a4c7f70fba1f943eb87df0cce0a7c139822f152a1e8a3edc1290fb524fe02780d701b203cc19081190b091f6e09387ac8b0b031c074804f077e16143a4d241015903ce027811901e5177e14b866c8a43072c0e0805e84231414281863927a906a6281819d223d03ce822913f019603a417880c7009e141400084ff0c06148416180f308fe11f423c80c501420c3c92c926f16ce14b42da80d70cda0f3414b885110c6213c42d885304da199c53581ab02d903ce0278521058603a406380ad043619540798211074614440d48083092615e221ac937257e207a1d1c0e90ae906a607480c70a42013c16180ad043616ec32a85cb01e6084421a81a5208a0bc41d185df12461d2424092ed084a350c0d48c388e93013c29080ad018e0b0c10d85cb0c0603a450685bb0caa03cc10884350bbe243c49181a50746162c89f80cb05e2141427f84750b5e246c8f38579224a1bf430c834d03a624ac1c287cd07e21f6c0268a5c8bbf162c2dd80e905e2115c28284ff0bbe29c43bc87f10fda1cb4268843b087e0c543f484750b5e1fbc37e83f10fe510d69cb85788747226453887dc8713065c0ca8e3e842303cc29080c7009e0b0c056821b0caa0694506904501d200043018211272e07fc4de8201051e0a444e18701070a422404082828423013c29080ad018e0b0c10d85cb283603cc32a81a5141a411406580e905e2141400084ff0c06162c10884810b5e1e5437e8619052e07f404190430712060c188893f0a520d42108c2c30436172c178800109fe11d42d6904b084a149c0f08493277e493c0b0807f138a0e1c21a40f38a42031c02782c3015a086c32a81a50b96283482280e905e2141400084ff01e6162c2da904b084a16c431c8475070a1e54853826d1392149c0b1821112921d240f483a28e93058c64c8749267e21624a4c16325ee43f4596421189fe149c0b18cf50fae218c979874c81e71484063804f058602b410d8655034a172c2dd8a0d208a44fc07482f108ae00040798475013a08444a4849f120e224448c8c990a9226e40f581ed19f1127e0d2849f121e1fb44478591011226e469081951881127e64c849f0c5e254c4dc840d03d633e24a9c39b072625fc6304949a83622ac45887e11152229c4578231024e13441e48685100e0364456853d896a4a6213ac475034a20842cd4211a6ce000423a809d034a0d4c8f3834d12a503ce027800101e6025c33680f90c8503ce0278521015a031c161821b0b961954506904509fe252429e852702c603cc0ae8f1f06320842079c04f0a4202b406382c30436172c27f853d0a4e058c000913f01d20bc4240842f061a41145068655129206942dd80cb08ae01ec01a80270f2a09d4514822f0632178c108877b0f0226ec7f6870701e624cc0a8889a945327f4427453d818e495c27f804f0a4202b406382c30436172c07486550a5a15d2290d045227e03a4178804f0a0e1414000873517d2176480f85e90a7a11fc2f6847b08ee02640b1820106e614845148353021514860b1800101320694822894d04ea2fdc67a8d0f0a4230fa5fbc9b1236e1f825f4c04f0e6a44fc07482f1018e49045b34bc7861a10ba5b3d0450a0a000427f80ad238a11fc23c80c5061e4964937852d0b6a0f3442e884f10aa2164400885b062a022c3178d30967f16ec23f8587058d03d6281855d034a253481f8d0e818f03d407480c705e12c5654384df9e3e1ecc26f87d6956b00946ec93db0fc12a1e27f852d24ee22c442788a311424d4428c8b5b04ae2c5a540cef513be21524a9c59b12a6245493b472b896a0f5c39549158fde216c00f87c4902b44fc23a89b11822032c254881510ba216c1f8885e902b11d49e689150fde205448b84bb0d391d7e000809d11621f84427886b1152201c9d6827f0ebd28e64d88cf510c6216c3d988010b2200a45f049b99aba3ca40f48e2a92a7147472e93cd0fae218c42580890b22064c6ae459b88ea213c44288a9275a147472e81930b3524860c889531951208688c85b310b6246c44889190a2a34b46e58de10322318a2d9cdf90a3a3974696897f029614860c8884a867b1f5c42e884f0d3a2002108c321171628c490e415d89fe14b43eb884f10aa4bcc3d98021146103d629080f4820f231c46188bb0cce4a9445e40f581d2006427f82eb020e40b429680f505ca013c28282f108ea0574336864324d6) (ReplayFast.packedGroup 6 0x7b638a87790ef61cb43c9843d0876487426e84d10ce618cc488412584021fc43fb87e10fd21fe43f6858f062a18bc78240f38c06013c06380e905e209d4079850500020494190904524320d2423e847b20b2174c8f18055095a1f6c0f686670632020c4e183810b160e8c3f887ef0f5a1fcc39587f486331414301804f018e03a41788275024a0c8423d85d301e611f482c834902c641145589009068648642dd84ff0dce16d42cd85fb0dd507b62828603009e031c07482f104ea0494190847b0ba611f490c87f707021b9c2fd88b0824b180c02780c701d20bc413a85bb01e6115c282851f0586484c2d985d7014207b40418125070211d4212839f063212d4478431994e214440b1857506324bca1cfc0f3009e147c16185050c06031c07482f104ea16cc2eb80a103da1c2c0928381084a11d404192130b76115c2818627095a0d641cf823114e202f4288869502c61e0c34688f310aa473c18c88a3272e15ea346c5110a26146443088650af6473c9cb884e873f020c022892311e21ca405e868d0d261c6433c839f1562015444c87cd07aa00844d7439f91e2243c97683c709a20e7a394c22d0c62218a385c00104ce0a241428096896b00042409215012d12060418297012a09b408188b1035601c4013903b0f990e06041804f0a0a180c06380e905e209d42d985d7014216ec22b800109fe270c2c585af0c2e1044495891b096a248c26483f107011046118907d0e290496041804f0a0a180c06380e905e209d42d985d7014216ec22b800109fe1fc4092847513861fbc2c585af0c2e1fcc26483f1096a0e0621d84110e521cba092c2c301420bc42408701084a18c43f487f709fe14b43eb85191f2650646ec83810fc207fc4de8095272e09bc0d1857b02490e0651881eb06563d920f6c04f0a3e03cc2828603018e03a417882750b66175c05092130b7613fc1c085fb0fee1bac24087e90c6214b43eb8cf50a320e5c4ef81e903da37648258e22872f0e5c9a846eb8fee077c0228505000213fc23a87ef0b6a4c442c88781137219e437593df26ce1f743fa85490fda01543d6900b004e3c848a985848dd71fdc23a87ef0b22077c27f85050b6a1f5c9e6876f24ee2c249ed81531c4517ee06380e905e203cc301804f04ea16ec90985b30a0a175c05085fb0dd6077c27f85b50a0649dc38589b10112040407f92870512245401a862700aa2a82385c22908ae02f434a87830e164c442f1885b0a2233d2385c1df09fe14142da891b10c64f343b78cf48dd708a422b815f02c63c8417381cf0a2204044d880bd14e21a3c7f686979236207c3e6887f098242822fdc50505e209d42d985d70142484c22b84750bf618c627f815f02c6074429345fb8b76141400084ff0a5a18c447888550bf633d478f8085101e0404943909f24762f1a318c1df0a0a13fc318802519ea49dc2fd80850b624a1c40f463190c621742fd80210f66015442c831509a210fc39b872d0d2e1de440691cf10024a1c43245fb845249dc05f858b0d2a1e0c38a4381809e147c2828603018e03a417882750b66175c05085bb08ae0e042fd84750c6222c43f088a304621ba405f86950f06178c2888519260d1ba60128021109e2a9c3dc463181d20bc423a804f0a0a180c06382750b66175c05085bb08ae13fc0fe93bf0402124c993826f051e0a442c5815f0a5a0e8c092863111e2218ca0089308c631c543bd87930c6223cc499940110c904963fb87dd0fd21f4c3eb87f50fca04941e9829f128d17ee37388a88703013c28f80f30a0a180c06380e905e209d42d985d7014216ec20186e711621f841c081630a2229c40af91b705ce04044034381818e013c07482f10c0609d428f85b30dce0b0c28285d701421f8424084ff0b6a213c1c0876f223205dc2cd438181e6141400084ff0a060d4467a8311236e201c08080ff250e0a241c0870a8b6711fc515451f8c06013c06380e905e209d4282800109fe176480f80a108f611dc2f685e9061e14264e1820102c6138445188a9109e1f8472e8df919ea4fac0a5840b081e3e2a270c1630402000427f830f24ee2a0431784e111d22ad442d44e19bf24eb4696833110a909d628284ff2482468405691c5201211fc8da8479018a49bc59f92590a5a0f3442d886310a22174427886726220aa4875919c84bf22f4443854d119503ce0278119009e09d412f851f15521cd416180f301d20bc406393b3077a402419ec655043509d607482f1018e013c19e84e108f609d4283c69f0e9109d62fd80e905e2138423a84ff0a0a11ec063825f00020cf404c924f0b6a03cc89f83bf06920d0c0b1912504e9138619e80e905e20c84270847701e6031c074804f0236046405683bf0d3e086a270c321067a03cc07482f1018e013c28284810236046405683bf0776086c25486550bd2444a19ec25f01d20bc4063833d018a493a19ec0e905e211f4190847904be44fc0278001013e11e427f850508fe16d4000847d061e046c08c856724b214b41e6885b0b66213a12fc0f3227e03a4178804f0a0a13fc12f81190dd20eec254833d08fe11f423c80c524b249bc29685b5079a216c42e8801109e217c0458cf2867b097c027811901d203cc37483bb0952039413183bf0236032c1788457018e141c00084ff015a086c2dd869f132e138423d84770bda)) (q (ReplayFast.packedGroup 6 0xd9c13a85050c0603448a086270c52484c022805f20660b243ff8d69183e1e6c3a384512342150c2d240d18002025c23782f107c2141427f82e705ca057c53f81830592141c28780d1051616c43b48bed145103466b4818305921bc43a3881101a2233a0d3c10b06ee141428181a70206454487c41a7809e028c00b8377021611bc17883e70a4a506c3ed850315160f8413a86030196046c08c85df0e6a035c33690a90106060c321858b0ffa0dec2b081a1038606ac1d1868d034e10f4375437ba8361f6c28183670cc20694229837b131215ac25081a70cfa4a9423587e30fc213a43f243418002454c04e85df2151042e1bb8525002e013c0518503151611bc17883e106ce141400084ff0216185c2d8834101b246b48a94341830600041648097068214245ee434187f240c2085c3770a4a005c02780a308de0bc41f38a8b04ea141400084ff0a0617542ae810b0bf60b9c321925d0b6a025c1fc8fef068211522d2c62f0b4a1f0c1ad87c08c5f24341ad88fe894306cc0df87b686ef0004027846f05e20f8401f803d0526009c292801701461f6c1f38a8b04ea141427f85030c0625040c081ab0a42070408f8561019603dc39a80d901ae19b433081a70cfa424422884531fde262417d84cb06b612dc1bb84a10e721c4a292c503009e2a2c23782f107c20f9c0008525007a00fc1498941030214840e0811f0ac212d439a45258032013c2818a8b08de0bc41f0836707ce14140c1862f05ce14942ae810b0c86260c1648c2b129a069408c91410c5212b422886c50bfe14443198a231c0d18ce43a887d0a8a220a292c62f05ce0b840c18019002e013c0518503151611bc17883e106ce0f9c30185c920ea12d42ff858b0ac20d3c1a5910b0a4a453c34692270196452c9c8931f21520b249968ad3003e20ea317c1830032005c02780a30a062a2c23782f107c20d9c1f3850509fe057c2fd85c9058641d425a85ff04da162c2b0834b221618e438f868d244e16dc08c841f01fe0b243cc932c8bf7060c027846f05e20f841f38a8b0a0615741c0810b129a30ac1648735052e040a00bc04f0a062a2c23782f107c20f9c2828001002e006485685fb007e18bc2498e0f03fa0b2416e82850c4212d42b0815f0e3e046427e462f8002013c23782f107c22a2c00b801907ce140c2fd803f01460d9c28f862f0c66195c2ae451fa15a006402791ab0a3e41d22fdc94103060a3492785210bf6047a00bc017009e11bc17883e11516000434f803f12820a34290811e8d3f005c02780a30a062a2c23782f107c20d9c1f3850509fe18bc2ae82c30c66080434f85af235a44e4899469f8306013c23782f107c2005c2818a8b06ce028c1f3862f0aba0b0c31980ff0592080438e85ad1e821b9c11d84fc8c67013c28280010a064e3c38591ad2266443c313462f809e028c2818a8b08de0bc41f083670a0a0004317805f023a0e049939397271e1c2c8d691308c5f013c0518a8b0002047c90982dd05be042c0ff810303fa0a0e2d68098802f005c141437b8a061584319889885d31e445e542838232046c065804f0146140c545846f05e20f841b383e70786141400084ff0c060804249858b03420a342b0803f1c1e0b2414191ab0b5e10d41cf8661046211ac2dd845108a617844ea8c830ef60bec4d4837a8507140c2b087950d45005e027846f05e20f9c54585030232046c00b939703421584065941b01460f840008603051a17ec887866d23560b2404c866108a2114c2148283069603740b187990745005e041811b009e028c23782f107c20f9c2c581f903f64e4413685fb030618bc913834702c61a3434f86eb002e1f343d982e90f951bae43f884905d221f234fc90111fe0ba442b401782c6060c21e801702a91a360c187d90fae1fac21e87ac8c5f060c08c804f0146140c545846f05e20f841b383e704ea14142dd91290baa06940ea81630a2247b431780d90c6629c43f687d90fe61fac3d6802d06b6307a319c183121e21fc49889010f9a00b42a48c2a8c5f032c30182c90f2a10d4538839e8bf703dc844459b8fb6000401f83a30bf6166c21e87cd0f5a1f243e1846b2549166e43f87d90b361ed22fdc9010fd61f042cdc01f0efd147e00085a7215a19b404c450993622fdc403450799ea27a442444b58b92198221ec02d0f310e8e4e68858873f1fe495f87d287030afc0d14275814e013a0f6c00107ca00ec1c540f3875a0c7a074c5b5018f0f34270884e809f000427f804f01d2031c17881ed01e611fc23d8477015a0c8418782bb043617b42f4850881e703cc07482f1018e013c34f924104ea03140564275809e031c079869f248203a41788275238a0e0213ac04f018e03cc34f924101d20bc428284ff073e18e40fe82750b690e7e28284ff04ea16ba1c0c2010642013c06380f30d3e49040f680e905e213fc056847924b214b41e68a2884eb11e405641ed81e603a417880c7009e14141fe91b508ee141a079c0e905e2115c063804f0a0a180c13a85bb01e60fbc8f98fb307fa46d498b84172656105423b92190402174c37e83b90c3a04940f6892311624bb418cc62f06323c120f6c20103da249445588d5239e09dc2c7877b0f2618cc261838511f507b6118820103da0e0445186e9243a02fc9eb843c8703163c4798911062a18bc18ccd271bd9) (q (ReplayFast.packedGroup 6 0x5c0278505000213fc28180ef01d24a840758201271e11b4178827b0c4e0e2e1fc91ad08520df4186427b81d2443c075c0ef01d24a8400b800104f603ac0b984ff071642b42d681a70a5a0264249912b0c690e2e02780ef01d24a8400b827b0a0a13fc28186210c4e0b0c909838b090e16bc83b91ad093f0f741f18366890f11c425a82f10aa613ba1c5c4ff0a56069c2e48fb481d303ac000809701d214242438d1c86f713fc096852705de058c123412d89fe0064238838a81d304b40748017009e13fc236837b034e00641c5d27b0c010dee027846d05e204b40748001012e03bc00b850509fe140c0d380190b46057c29591d90b92188430f935d09ce46b2096c001012e03bc00b804f0a0a13fc281812d08da0bc41ee83e306ce0c346d291ad08620dec2d88639228218a49098451245a017a1bdc04f0a0611b417883e307ba0d9c8d685050b46189c30f82b5243612d40c2c55300bd04b6000809701d605cc027850509fe142409685b513d211c42fc82c88263190c310412d8a12000404b80eb02e604b417883e3059227a2096c04f01d605cc0c28275002e04c42848001012e13fc2388445089204b40a2852d23ed04b6284822315e602f43478fed02e61a5c00080970de213fc187837b02c61444351874d15ee339c6838d051a1207ac096437b8002025c27f852d038f28e442740e98002025c0778017009e141427f82e1023e0dec0e881c700be0f7499482f108da11c4222852d01d10dee07782e72282013c170811f0002025c07580170a0a140c0d3847105e203cc1a78e07096a188432185a30a12005468642ef89fe18c42968cf502b903ae0c1818501de005c0008275009e13fc43688710f6a200c559822308d20f54177827b109206ec0758083271e421423682c905e20f8c0d3852b0c9103ae424887109fe0804583808710ee169c296887f0a3203aa177c001012e143c583418581de005c13a87e307161fa43d683d50fa61f6c014818504f61f5c78f822106f509ee000823b0c62057c9cb84930b4e4e3a0c2c7ad0fa600a40db81730fd20f5400087db012e1f8424f8f1f0fae06140af82df05ca006408f91410fee01143f2866700d619e42ac418585ce070c8a087df0fca075c60340ef802e000413a8185003212ec04b80ef0fc61eb43e987e1043e09ec2658029093e3c7c3eb814d02be058c0e187f50a221f7415282ee899703bc1c5c1830fb103be0008017030a12ec04b804f08e209d4077838b2356132c28f85a30a1213a228fc01909fe180428f8d4b1e4214aa28fc87110d62acc93b44e98bce060c0b191f71091132e02784710032032c13a931f15e6060c436886b100621dc111827b23750e2e027847105e20f0c00c80cb002e141427f86030b920b0c83a84b50f2a17fc2c58543262a16dc2888b330ada1154790815f0e06106c401888103560e2c16844bb809e11c400c851f040242b40fe85a723560b748a5848d8b9212d498a845481df11c417883c300321f6c07788a3113e201c3dc86e9044600a41bdca41091903be00c80cb01de0dec40780290f7d0dee23882f102e60b241ec83e304f208a4000809707861f6c34f846906f6008401485fb0c5e4dac409881d0416083c2e4901910450dee13c80cb0f5e1f2c3e180850cd21bc436f80dd0f9212ec2658ffd01e103be13c82290002025c1bd869f093e009401087b30f5e057c04281ab01dd127e2fd8ac103d22afa1bdc279045222e440787bf010a06dc077ca530de22f5410580ee830b005c000827506f6127c292863102c60744172823b0a22061404b856b09d223c43f488b9101e1efc4518029010a1bc43518bd489d309d400b837b093e1494318823b02c614440e882e5030a15ac2c287f70f9a207c27488b1036e4dca2c2c275002e000430180cb06f6127c2928631043a08ec0b1851103a20b940c2856b0d3e025c3ed866708ce1a3437e87ad0b0a1f840db816d0fca03743f9937b0ff61e541cf858f0ff11bf601087af0f72021437886a31c7e2f540bd8ce68de32f64675817b1a291a8e1078a708d3f1f8c3dd8809113e02143d0468d8c5e17ec23386670fb616943d687d307aa1232317ce3f163e05ec56145fb96462d440bd8ac68b4b083c51d456b8002025c43f88710a1e21ac3ec8ab315ea2bec0f5874c8a4b1f6c431885110aa1f5c3d988010cce08c401083d525b2123613f81b7005201bc561848d158d127e00b84ff028a3c7c2968d4f093e13a428c880f0f7e00a40c1887089d31f3440f8029030621fa24fc01709fe05142968f1f1a9e09d45ad8b2d02f6127c0c1886c893f005c27f81450a5a3c7c09f8b4486f7005c0d3437789fe149c0b1885110aa1f5c3d992f310c23e843b5869517d5069e27f852702c6060c0d388550fae21243d992f3100200840148ad0834f13fc293810b9e3e03461bc8ba8802f034408c811b0196000400b804f0146069c04b83770a4a140c545846f05e20f841b383e70a0a13fc30181830592042c2b08c2b129a1e5433085b10e0a1144229849f27ca10b464c89068217069c027846f05e20f841bb81830592034408c811b0196000400b80a3012e042c1f3852528362a2c28284ff0a06180c0d281a10e3a157427581c30e2e141c1d185b10ed22fb428740d1834e042c1bb804f08de0bc41f38525002e028c2818a8b07c2) (ReplayFast.packedGroup 6 0x14c22591b90cc106163788d3110ed05c600b80550a06014c2b1804f00ea11bc00084ff09e2435c2388275020a074c2bc41058a0a17542818563063e13fc293894d02e101d600b805300aa09d4027800109fe140c17883e907ca0fac03a80f309de0c341b38105129a061400c812d042204741364211809e141427f85030c720844310861f050a4d7425641858a0a13fc29385d502e3058c30d886710a2218c97985bf164d0416281801700aa013c17883e506ce00041f484ff061a014c27780f300e601d41f582750a0a0b0c25a91a10a4e058c0518451023212b4082810b2542189c148826d1c2a190c2c587c7072e186c4dd86cd148e4d0c0b6c7df1c7d042e0b1800109fe0c3428280971fde369406341058002005c17883e909fe0f94186850502060a3c1a082970b6210a2017c4ff07d60f941f4852702c6000418680e901d6200442b802f109103ae27f852706f205c4a0c40e989fe149c0b1879925e6308a068c26d04ca177c0724017809e028c00b406997e6303c0f58c2c802f005c02785050a0603a4075828f01a201a400c8471097642b417892a10c420b0c25a9213069e09b2068c28f012a040410085ad0cd901a600b800101d6041c0b184df01d20a3c13a850500d20b7c17082c303fe17544c18941007e44ac068885125e64a72034c001002e03ac083816301d20a3c13a804f0a0a140c08287352542040c080811f0c4218a40138083008a05b41788457088a01a40858d4b1bfa387401f406989be1f5c42a87b301760f54841806882db000427f830f02c6137c0c2816d021621544ad828c82db00041f18d4b007d041600b80eb020e03a41478275009e0414222914b05e2040c08f802723ae011433084ef0aa605b2082c00109fe005c18780eb020e058c26f804f0a060414178830706f6115432a839707c60f741bb8367143a239a1cbc37913690dee98a845323410dde02782f1002e058c26f82750a060f8c1ee8367063e1154a088655168a28740bb881a860f000427f830f009e0bc40c2816304ea140c42a885b12b60a341f183dd06ce215c18f885905fa11545bd8b790caa0e4c5c0418582c64d445b6885525e6405c5b24105800213fc00b830f01d6041c0b184df0a0a06142d78617020a2dba083c4ff2442496a082c18508ae13c407480eb051e005c3ed82750a06180c0b1810504da2ea41bd85750caa154418f81a906d60c1c08f83850196041c1bb8b4686f70de4146c1630fae214443192f304620e5a082c00102c6115c278804f086613fc175821d0bee0a348168105007e0db41bd87d710a2218c97983978b4a2d121bdccf506f22df47ef8ba0830b03a4075828f002e09d40278201221e07fc3369221030a040a1bbc20f0296293c1d1428397822f141078bd0830b009c07b811f08960114330816d0aa206120b6c3771e3e0de494e86c081d703a400b804f0a0a13fc075829705061cd40b6914b16d608561618471091905b607480eb052e190c027850301d20a0c06c90b501d641dc23687350586035c0658297002e09d4301858b0b4605b4854818301064e440b289810ffa0e2c1ee831f08aa04642dd8655034a0e5c0b1851123da07bc10a82a3073e1d341bd87e2873f231c0eb88b0872f0c7c0c184ff0a5a166c0e687650cce23c21c5c4ff0a4e0fb40b188c106f224220b6c0cb052e00043ed860301ee0e2c01f83e307b24beca0d831f02c6091c13681ab0cfa05b478f8cf526a228741bc8655072e4db45a2438b8fb613fc6a581810382506c29381ab039205b478f8cf506f20e5c5a29171113d05b6428884f02da214a141c0e901d60a5c02785050002140c943827b020625bc83b8283058618a48d6837f128200fa141c0eb01d20a5c321804f01d603a414b8103250e25bc83b8017023e03cc236827b04ea141427f858b083e168c22a85bb0baa1954141816302b6418c02f4283852e040c943896f010613fc123852d039a3c7c9a882830fc61f941bdc1d70fc10a0e94380830efe23c42348480839b1f5c243886281d703a400b804f0a0a13fc281866d01d611b417881cd0b62006413d86210586484c25a85c9069e17fc0af8b3284f70ad438589a4839b013c23682f10cda141400084ff0a06073413d861f0c4e0b0c385427b88da0e2a0e6c04f08da000427f80ff086227ec18640eb8002013c28284ff0a0602742db8101134a0b9c172862102be41d458a40e9802e000413a804f0a0a13fc0748027007a00ec075809705060e7c2db827b039a0f8c0c0912b05e20b942388f210a5909ee2848001012e0dec0d581c904f50e7e027850509fe140c23682f107060f8c4cc89d50b620fe400c861f1e42172429585fe850703ac00080e9007605cc01e836d004e005c13a804f09fe140c6a58295128242440c081ab03920704295827b08da41dc2d1895707060f6418f85210ac2047c3ca894d0c364bcc52a427b89fe14ac00080970a1233d43eb885110c221543d9895b04460f4c8c540eb800203a401d803d002e03ac31590ad25de4244141849281d74aac013804f0a06180c13d80cb097646ac16180ef08da0bc41ec80eb051a159c9cb84930ac2162c04191a1073e10d42dd848788d61042077c505000213fc077427b809e141400084ff0a064a84310921301d60bc483b847101df02642d7820081d70f64290828c81d3)))) (q (q (ReplayFast.packedGroup 6 0x1ac33f90110d4a0ad430c861710a6217c26780d31b450ad68b7825510cd09f663b8ccf0326323207acae9199a0cdc655403983060004178803907c6272488440d180ba06944c880f50d4e01c456d814b15b900e61788183004e005c027850509fe140c301894101a200e413a83d900ba159c2b0827d003212d43108a61129a483429580cb1322180443288010b164afa13ec3d90a06158497d8163048d03460c1894105e20f0c0138017009e0004301803d052606040d582eb0392070415a827b096a0784068427b8a0a140c30f8ed50c410346146805b0a0a13fc88c85b101a20d0413e827b1202229428a837684fb506c42089310f9622bc4998123055608bc035827d24d109ee28284ff0b6209ec4588515199909ee1bb85150f9a09ec49b4377993e318c0f58cd08683221444d87b704f62232068c50509fe16c411580d101ea0e2454588851136223444c888b06f2130c96e40d1a232019454580d0856b005c0c18001007a0a4c0c081c100b6072417581ab12820bc4013804f0a06180c3d88561270a2a2c1d5821b23b2078405480c901220a344a781f9078a20d4024888c851b20943d9884b10ca215c427804904f709f43404275a07a013a123c21100c9085622382f08423446402d80f503f2212c430854910b107e61bc807082bb13fc293816302ba137c9a883791ffe49dc6a78b5b175a2cb45a2822d114622c47e584690b4907de11588370f86012444741cd938642a20b8c82f0f7a0124444416d95c22b7c57682572599042e6228ad90292310a07ec8250f66212c42b8861109e214c400804904e20334262802b235103d61158389111d034645389391d32388203bcf4315d501d602d84ff0a561804032916f06f201c41c4888511161edc0118a3080e31a9c573406589fe14ac0328379142e3882032c4ff0a56016c41287b310964bcc9fc402f802e186430b80e6802f01dc0c18075002e013c038807700f60f941f4831f00ca180c06880cb094e036407a8795042a00ba07ac01700e2013c032807500ee0344000807b09e20fa418f84a7023631b453784550e3a028c06c83e509fe0c3413a8505235625342ea90ad226e07da068c503000201ec1f2836714de047c90991ad01460b7416f9153271e07f428480f480ef01d40388065281e005c13a804f0a0a000427f850301a20bc41f483e507d60c341b38077008603649e9811f242646b405182dd0c42041408090ad12dd01de03880771282047a03bc017006601d402780d105e20fa418f807700ca09d428284a708aa046c07e8617052a175400c826c81fb013c0688075002e0bc41f4831f00ca129c05183eb07ca13fc8d582152112149c08540d180ca01c400084f101a2036486a80d1009e000427f846f08da0c3c03a8a0d01f90346278807123e2005a03ac0172466013c00b807107be0bc403284a901a101960388017009e141400084ff00ea032c03283df15160bc486b846d08e211cc1ff807b02da0264224807f06a6435491481cf0926149c2da84e10ebd05b6027801700e201941ef807b05e2140c01a836901a311249d9406580ea032c00b804f0a0a0004281860300ca19b48d586270586034417883e907ca1d1418f84b525b6010c017c02f13c1034600b807100ea01948d582c318da013c281844b0cc20d4c2b040658a060dac03a8017009e000427f81710f2a01941f2803505e241dc79c846f061d0196038801706a601d40b887950bbe01c400b82c318da013c05186190a0609d400084ff0ac2468425a85bb0896114c17883e9061a149c032828d2152020c321858b01a2073c0b68a3d039a0de430d8a4703de2d6a068c07100f2005a032c04f02e20b0c00b807118da140c2b084b509fe468422582f107d2149c22980750f2a177c051861904ea01dc01980d102c6190c0b6858b00ca1f1c1cb8a470c3505c628180750a0a18a40b882f1002e01c415a8c6d009e028c145873504ea190c27f83eb07ca140c4a6800107d20c342b18105215a168c0fbc09d0a12355a0b8c01700e213c403d80750e6a0004038804f0a0611bc27f84f121ae0dac86a80fd89e20e1203ac0710a0a140c08f9213056a18a2038c017009e000427f850300aa01d4278846f21ae05c4123861706d60e14027801700ea05c4108846f00e2091c07e800109fe11c40fc85270a5a352c318804305ca07da0fcc01700aa140c0b882470c2e0dac30c804f00ea11cc237800109fe13c486b847108da115c301816303f2218c42a88590fae216c429885710be199c09382fd06b64a9477982571d6507e6027807508de084400b805502e201c412380fd088a0c7c238846d079a0a4484481f78232040207ec2c308e611b40008099013a03f413681f9221d05b60fb816c848f08440278075088a11cc236801700aa14140008503048e0264336827b006a2a843134247809e01d4236850508e213fc2d7847308de111400b8055063e080412386310a5a031a123c04f00ea11b4282847109fe16bc100834108e611bc0b882c3088a000427890d708ae005c02982750c060b9410e824702c6144408c810104ce142450f867313f237e428e8d3103d607ba1a0c017042201c40c0804f00ea005c281805509e2262c1b384450a0a0a1c313811909590c1e674851d143222a2146c2951c29084600b80550a0605c402780750586) (q (ReplayFast.packedGroup 6 0x33440244b591b622242a488d0858b005c031804f0a0a140c2ed801920ea18844a6862b18a6328c6488c6719ba095c27342118072005c02784ff03ee054c25a8211003211c483a8601058a14ac0e7826c842312d40278039002e07dc0a9801b09fe149c0b184ff0a4e03b41bc821104ea147e90780a8896b013c01c801703ee054c18f80630036141427f850305ba0b9c172851f05220a3c31084b50a4e05841bc90b10002010c7c7838910d2223c1cd8e068a3f0b9c0278039002e07dc0a980ed003609d409682e505ce13fc293816106f2084610883890e4e3b6a108c88926b2075c6f94039802e018c00d804f000213fc01c851f042214944a682b7096a099c17382e5050a0a240218559203a149c0b0837906ee09d41c493591c3d0dde1bb827d11091566000804300c607dc1648bca8a4b018c0008525008629bc0fb82c9178a2f3c5df8bc3177a29445e4452580020a244d2826702060b7c01f89bd07d60bc4236896c8a43018c000804314de07dc1648282842300e400b804f0a320f941f083e3129a0adc25a826725f6084417382e502c1147e00b804f0a060d9c1b5861d0a1e17e44a64039802e018c02780390a1e0bc41f281f719a91466178850f88e602a213ac885114e01444154039802e018c13a86430071139e7e181eb0b2a1b4a01cc01700c600e42818367063e09d413382df137a0adc170800109fe0c3400d804f0a0a187c25691ad09ce2694081809d007e11cc17883eb025a0412273c00109fe0c340218c2b08a20b2455390e114de14ac1bc868284eb006c00082e70512010c6158079059100e600d801709ce0b9c14482750071139e027846f002e006c13382df05c226f4273850f1536005c00d8039012202a2287c01700c6006c000809f020609d4781803e89cf11bc0808a9b0073018c0008043203a07dc1648bcc8037013c01c801b02a711bc9a340ed905a22f40288886806f326411f888e8037006c79080ed0989006e0c1803900361b0c0a98073009e13fc01b84358a5a0e8e23882f0806f060c01c801b0d86054c0398001006e13fc1868033009e0e8c400885510ae10d4178846d08e211cc04c885b06f21f5c04382fd1a6d10d60c1803900361b0c0a98073039640b21d1c0390d86054c0c1803900e600cc01b804f00020bc423684730132139a0a9c3a30349006e0008183007200dc27f830d0396005c281801b06a601fc0a984c50a560f7c18f856109d2222c44b884b1bb2145ca0c8a05086913a61c489910997216402888248037060c01c8033006e005c027800109fe02e403182f108da11c4239809900360a5429684cb09cf33d484485088997000404c84ff061a200442d87d710aa215c04382fd1a6e2bf42658331076e34d2265cd051a76064c68b401b8066000404c803709fe0c340b99341111a222c44887dd05fa021c00d8afc82a7000401b84ff061a00cc0e5850306a601fc1ef9303063e15844bb84871116223c89384c5109614ac03881532821131627f81631e4200642934487863e0704243848d065631bc261c193190912366388193190d121e477854911cd08ae11a80a883832b7c0c98adc8073005c0e0818b00b6013c01c846f08e613fc2788471052a14b426f822b056a289c1bc42b596b60644573422b809e00e4239846f052a137c27f84710a5a2d141bc804f007211bc27f8471052a14b42788a268383013c01c846f08e611c4278801709fe121c0e08295045614b426f82b51689070627f848d0a5a137c0e08b44891b13fc2614487809e00e4237847309fe13c42388017091a121c261c1c902c615e429344878382121c25dc94125a5070627f852d073e07042bd837986f24bca246c04f007211bc2388017052a08ac24682b5856a0e7c1bc855500ba0e8a246c04f007211cc237829509be13fc238852d002e121c246805d076e2562246c1c1009e00e4239801709ea02a2243c4ff0a5a137c02d846180222b9a115c04f007211bc27f8471052a14b400b838f00ba0e8c425822b073e01c21d1c5050a06159ca0986571a9615721cfc88b1132146442542b590b2212c2aa92f2852b11bc23884ff02c63c8429380ed85ca34e201cc0391a960a5415a80ed2762140c2af8a770f62060219dcc5b03263162151cc93032631f211fc23f054503b602780391a9613fc15a80ed15160c4e293852b00323c82076c2b50a2200e414a8d4b002e01740d281f7062625346338c7b194625040c0909105d60724076821b19be083c3dd88c50df22142189c039056a0a546a58313009e3c8488c894109690c4e1758180856b005c15a81c902c208d48fa42b592820e7c15a80391a96005c96980d1002e016c0278a8b05e226441ec83a306261a9c1c487b70046222a189c00109fe0c3402d843506f200649ad848110821f2c47f88ef126a246426d94110cc61184189833a8903145c54e88f4886b0e5c03843a3809e0bc41e189911516005c02d85030c2e198425a899b0b7607e41e083890626225c3db888b1132008c11784670b710e7e15a8039052a352c0c18017009e1414000850312820dec2b385610abe4e145458617005e29dc98a83d908aa00f41ff810112e602441bc81f909be0e5e0088b4486f7354c02e434184aa193442185bf10590ad601c82951a96060c01387b3276221841eb81bf002e2094301884b0092) (ReplayFast.packedGroup 6 0x12b4284806b029f0f941f083e305dd01ae014821b009e112c1788451014a00e42e7850306ce3d6c54583df05dd00e602785050a064e5c119939d135a07fc2e882910c4100a601c804f0052000400d806b007e0f7c178847300cb005c0544039834e01949cb803880cb180c027801b005201ac03281a702ea000454584ff061a005c2828503012e027c239842907f226fc0ea86270c52190c160814e83ab0acc0a78266819f20ac4358807115a033c5f14175834a011434582c900022a2c27f830d040205d44e081d525c222a20ead3e5140207c45f7417584020b2400084ff061a2f5c5ec8be117be2f4c5ed853527ca3f3443587b91146201c452875904fe05d417e86810b31074e1c48bc103262f0a0d3c06500d6013c014801b002e074c0d3850f05e20f7c1ee81d4834f2a2c27f81a707ba10d492541a7951604b40d383df059203a20d3c2f1010211cc0d341d3802e074c9be80a883a7005c014806b00ca006c000804f151613fc18685050a06180c17082e705d64e5c31884710bfa41d432182f10b7618841e18267019626fc4f08429134e28bc1e8406580d6013c0148a8b002e019411c81630372016c0e9863102be41d417082e70c8609ea0e9c04f151613fc17280190206149c55483dd077906e60e1815f05be068a0cccde50322373a0b5c17b1dc103b641380490f6901960278029151613fc0b5806508e2180417883dd0a550196000804f005205ac0cc806b1516006c00b84ff0a5a06e401c805b01da0a3c4d590e306f201941c4837681db01ac02780291516006c00b8103155203b201cc5050a0600e40d141b9809e00a454584ff0a5a00040b5819900d60c3400d801705c20b9c08190a9155203b40d291e906f2190c13d9157037203cc4848091039a1e644a7876511c600b443841cd80022154424885b0f66215c016830a83730bc422383b883330f7c178808108da11cc17381cc82d701ac02780291516006c00b82df05d60b9400c81a302062aa464d80ed89fe14b402d83bd07ba0e2c1bc806503720ddc1c489aa80d7005c027802907b21462014c0170a0a140c0148a3700730b7432194128053006c00b80630072032c076816b033221a4414888f110e1edc09182a709b20f2c0db81150d561a9433c806b0052201405481b9110a09e410f86ed14ca296c0f58a58833303b401c8a0d002e006c30181990492018c10882a28333018c15181d30196037c0cc81b90151066645088a71056066443541b9851e483a0b5c0ed00722834065801700c6006c027860302d6039c06f848302a60c7c01b82c503720a8a162c153110e22240eb8885272e0a3c0ff823b24420064425928103f106e60a9831f133a074c0dc82c5224e3eec63942c5933a12d213ac4c3195906e6416886d117a22dc0ccc4d904e605a491f416b802e00e407680cb04c605ac10e80190372147c0cc421184ea018c11f899d1f8d06e6124801700c600e450680ed133a06e462d82a31f5d06e60b5801901da005c031801b03a621a4414888f110e06e444c935904f21364333824112a21f720e9c23f03d609d20ccc01700c6006c44288a71056227c43588b10546048c15384d9035a199c6d186ab0d4a1b3c376828102f222cc0cc86190a9a22d20b5c0ed0072032c00b8063003626f413281cf03a605ac1088275054607ac45788a7113e501442742a38676319a13ac2a319b908464348829111e221c442884b112e048c15384d9043e09e499d86a5022905ae62e823f26b22212076c039141a005c031804f03ee03b41a0803681db005c07681f70072018c0b5824903ae037c13a8201272e03dc03c416b802e03b40fb803900c6006c0b58829111e222415384e703720b14108821d043e26f413a41b9803621a40dc8353112d139e00b888f03ee2834027839b0732054c18f8fe31d7d0b16434828104f2226c88782748423005c41484d90246013c3018bb5113a3f4c30c861d0b92054c44d88951132222c33284b9078e119c37b416b802e03b40fb8039141a006c0278389054a05ac1088837104e06b41628825027639d41ca8e6d0683054c18f42c58036005c41381f70c06073c132821d0032090411d88430faa09d4333812708d609e43769087202219dc1a088471fa618642dd91cf108908461c4801701da07dc01c8063003613fc028887506a608441328019058a01fc0b183e90a4d0b1627f88590a5204ec49c8e8884230e240fb81cf272e216413a813b0266373a0b5c16b105d00e600b8063042200e41a981f682d701444684039802e018c6508039002e018c00d816b058a139c4348829111e221c26c81d7110a149462380cd100a02a42a5c28f24f91496153812304e6095c6228c4314ae0454104817521d9139e64782570326311225ac75102764652162c88911a2152c3ce819319263f1c62d42118072005c031801b04220b142b58525096a05ae6298c9118ce337412b81eb03b621bc4448fbd02d63f3225ac4b509ce21d444788bd02d2075c71f88a7027608ec42c456b802e018c650452580720844162801700c6006c66a84b509ce21d44478837117a05a40eb8c47114e03340ff828f1025139ea0d84e7108224c443e88c5112e048c26c82a7044a09cc0d6926489cf152443488291132221c13981b902461364153822503ae0b6c4a888850d5a1f741008115011e))) (q (ReplayFast.packedGroup 6 0x1374022816927060684402414f824621b44638851116e202445f81b50cce08bc15084c1257504460328039002e4a1207ec61910a501ae23580bc80cb013c032846f151600a42a1801b002e000428182f102a60f0c1f093bb07ce44a41b3803f0aba158432b90370436438403580fd021620d443988bb120223fc42b8123054e09e44a3410b8a0a13fc4fe929500d23bdc6ff928b03d60dc47a540fd905621ac3dc88af114e229402586da80d7000400d804f00ca054c23782f107c200fc035886b109e1ee421e88a480d7006c027806502a611bc17883e10a062a2c1b383e7005244a491391170852042c00b93bb0ac240dc2ae8657043649d404190e128360d540d081ab0e3e190c0c58001007e01ac06780fd185a3df466b8f4b0eaa3b8a085c001007e21dc42d87c5087a23e207ece27019f164c97f406b8002006c01f8a3115a62dfc0aa93510cf617ac5d293b506e2052c17f88bb107e290c0f98fae80cb005c027806b0a32019417582e100d600a42a1801b002e013c28284ff078613c45998571069e4c543008379038a02a408880c908aa4a5406780fd0216227c45187b900464a72085c2791462101c43840fd909e09e442440cf894605b4428884f10aa209443187b3128a087c153935680cb01ac01485430036005c027850509fe140c0328473262a053c16e826f05ca0bc41e18b330c0a044422a80c901064a540d3810b06f2033c1ef855d01fa185c0b68851109e2154431886510a6075c23386dc82db0de40ea40fd87ca13fc282929507fe024410640cf86f22ccc0278473262a006c00b85050002140c301837b034215841ec803f02da0ffc0738091059203f43ff80cf02662fc20b6c001003600fc00b804f07f207344d581f9129e0f1402488348217069c032814f05ca013c239802905ba0bc4064931500d62ccc302811108aa006c00b850307d60f8c1ee837b0342158c0fb823907f2129c30b89ab0492042c353816d15b509264288855104a218c42c88650f660a9423386670e624a9a11cc50507fe02442ac41a789fe1414014804f00ca11cc98a814f00d60bc459986050222115417282dd01924a54381826f0036005c00085030c060a2c1328289013e0fe430f82390aa2069a11ccb33262a000425181ed008608341bd82c9059a1e64250828c841b0de4a0d8b330786150c1ef81c5008a08340eac1d5044208bc463420d90a22154412886310be21642338123054e16a44a141d5894640540ea8feb049208e494e8a8104160834746423990da04cc44f41d5948a2a0a0a7c04f00ca11cc0a7826d05e200a432b850302620acc0aec55f07ba158a0a7c06b00ca00a40278473262a005c282800109fe140c16f821d0032030c08882f108aa053c218864307f20c3431383832742099a0a7c7030052150c00d80170a0a0ffc8a5810104ce04c430b814f02ba069e1f583e30aa615620aec00109fe0c3c2968a8715020f0ca0d8379094607b4514804319ea40549728569059e4af46b4876d04e6094c36a414f89fe14b400083dd07b20f7c1bc87690592010c6968bf0822314144be406580d60192074c29704f501ae0148543002e013c00084ff0a06180c2e7852d263603a416e82df0cae0ae42af856307ba069c83b80a500d604048a580c681d3013c000814f014a0274027846d029e173c014801b002e000428180a5012e0574214870307f2075410d82e505e20844088856101d240dc1f2805c8223006c02785cf014a0844014931b09fe14b400b83eb09be0dec5bf903703ee2b9c56d8add15da2b9457783290bb903a600d804f0b9e08441e1814f010600a498d84ff0a5a150c00b85050a060e2c1bc84a30c860714313804500e6099c06581111092215c76580e8822340542b487610d4a092411c88a7105613640884239946208e44ef4249945a381211cc13303d61bac3ec421187be0f641ee838a83ab00a40ea899682bb013c014931b0a0a13fc94a815d0ba209ec0eac2970c85057622a804e829f013c2e7800109fe02940a7846d08620c3417883e507c60e0c0ae414f809e0294014931b09fe173c296814f109e218c3eb885b011216440e3cd11034700546a2414f809e029498d8cf5079a14248a59287020209ec172833c80d7000427f830f0a5a142467a92f9109e215441288670efa216c4008b731a5a0ce44ad812309b60954260907a8053013c00084ff0052173c01c921700d60b7c1758235046e053c0d1827b05e2025c83b845708de14242968cf50af61e1a0d1c06b05ca190a0c2c8a70a9a22120a7c06b05ca190c00b806b05d60b7c0d180b9009e00a42e7823514fe08dc27882e5242e00e400d85050002140c13d8621012e27141338079137e10b4284929f19ea071a035c04f0052485c01c85cf040e006c2198505000213fc281806b05c20b9c10d80a50896114422982f103aa0924133864304f6187c04b8483095210b4284814f1a82010c1888fd503090756014804f242e01ac17381318a0a140c098406b80521414281806b04da0ac409841a785e241dc23989c282eb136c08b406b805200e402785cf002e1414000850305ba086c052844b08a20bc4035828b052e18a406f8097095a10b4284814f06ce2a2c1ef83dd05dd01ae01482dd0436013c22582f108a2029401c85cf0a0a0004281827b0c3e188404b8263085a) (q (ReplayFast.packedGroup 6 0x14ac000803f1c0e076443088550f66215c0aa8331005a459a0ecc00109fe0c343cc8ecb000213fc18685050a0623943b287c0805f00bc0ec80e981da011c00d8017009e13fc17880e907c20f94295805d01a2069442540e989fe03a4031805d277603cc51b80730a560b0410688490c662642106c00109fe0c342818367041a216447b8ecb0f31083627f852b00020c34106885711fe24142a28990841b381c7658aae81d3140c1b381a5111e03a418f815302d9076601780ed008e006c00b82f107d60f8c02e81a502d907560ec8c8e805f00bc2fc802f008e005c02784ff0e3a0bc41f083e5063e14ac1bd823906f22b9c0078cb0805f150c023801b002e013c00084ff0a060d9c0ea81a906f6083438e855d05e2054c1e180f300e60c342958455045608e411e8617005e08bc439883511fa233c0698d68847b00a4027850509fe140c8288626847300648ec422f89fe14ac2a180290036005c28288d907fe427400c8403283608bc413887510e221ec43f812309b2119c377422b89fe14ac000830d0052006c2818367002e141430c861d07fe4274201822b045e21244388aab10f908be00d8e071d962b4c607850717e6305c60081e912b908ae27f852b00020c34282850310e6215c47b88ff106a239447e89031c0e0b3c334866b09b2506425c876b064e1d2a106c01703aa0dec1f582f083ab011c0ea82f083e70acc4aa41d58036140c2a180170002075438e855d0ac2195c81b871f18da086c01f8c8f03b2209c43a87b510fa21b426c904105060a9c35582c9022a032c08141d998ca05ec5e541d5800213fc1f383eb0ada0c7c186803f00cb31940ea806517950756424887100e21a9ca08416d800200fc07ac84b10d2223421e87b681db006c00b8505000213fc281818b01da0754031816d0ac20bc41f383eb07c615b4186803f06ce03d20b6c0170316075403180ed02d90756076818b008e006c00b804f000213fc54582f101720f7c1ee83d9007e14ac18681d504fa043c1bc8703019a0e9422a85c919aa12048b741d58002013c54584ff07b20c341ee852b07be006c01f80170172141428183a701eb0a6407a88e481db062c00b80ed05e2069c1d5873e839b4f045a941a78a0615841f581f681db03b40c883891d2103b60cc8389008e006c00b800105e2069c1ef83d9007e03b40b58c2a834f38fc0cc8389031613fc0fb84cb07d20fac0a5852b1db506661c48198821f0a8c66a81d3021e01960bd8c8e808f019402381a7071206d677081911d21069e00b8065008e0bc40c580b902db31e4647819319a9057619583292131043e14c8872819b062c05c80010a060d9c1ef83dd007e210443e87cb11fe012401681d319a9011e014801b002e013c28180cd008e1c0c178810f093e225a087c2f1017221a4000810f111e165c1ef888d0f6e00fc01682e8821f15941788503071e0d9c1f0831f08aa04240b1404780360334032801705e202e402383e907be223c18f80e981d2043c7b483991ea9043e1cd83951ef5011e05c8829008e47e41f0888f03ee0c7c074ccb3131e3352023c7b710d2000401f888d005a011c5e540cd8372019600b850300ca0334178814f07ba40d42af40cd80ca005c17885030aba158c0a785ab206e406a032c0170caa4c8403291f51e69019617880650afa058a032c017009e0bc432a93210cae150c545855107be0f641d5845501524df4000801b007e00a41738065012742a49c8810280cb0b9c0d58017264202a4000801b007e0bc41e180290b16180c16489bf04ce453420f909d0c2e058c2888065104e200c4378881019a0b42032cbe31dca000446688d30616233a01dc86b0fb2022443b40398246049c3ea40298076043c07480390052005c0ae809300c903a616e80e882bb190c027847308da043c01d80390a0a140c30f862101b626cc1b78776819f033c97f858d1161044600c90e0807700e401480170076044432a93210151044600b8039007608ac014804f002e00e4088803b012611c405489ed2805024e28182f1029e024c0ae414f875e07641bd403b807600e402784732299024e159931c807700e4088836f009e00040898097007600e401480170cae195404982f08077000400d803904822a9c01d8029009e044c09884ff029e05b41fc9077267a10a4894871d204a0c320b6c5050a0644420a7c01700520004027811300720904553837b026241dc38481628263000404c809f047a26f2089c46d27150446027810f00ca11cc28185050c42005c01c8111015246bc16e86428223013c23889ed0051019601c8029002e0bc409882dd05ce0b940328da902c1043e00b80390052013c32b8655235e024c28c410d84020c1c68a409380ca0bac1aa816280cb46bc8fa835502c100e6014801b002e013c28285030c06019410093970072020c08881ff137a0b74137828f0522188432a9075015211cc04982f1021e20e44128843105a211423184bf0b1a08840d3810d0a2a2102087c3c301be150c0a781a7021e218c429880110ca216c066858d1b75043e1538123022608840b6810f202a0bdc43e410f824606d437986ed05b61c1c35286e50d42043c28a8568821f207408788da834f15442a983e30a4105b60918113103e21fc48d88dd126e06d425f92ba822719943338936821f0334089810f04c2) (ReplayFast.packedGroup 6 0x60640b8180886b0bc423884770ee1105620a82f0886310c47518a731afd10c621a843104ba3c2221acd8f04b236b2218c25b04ae3b1a217c42f08820e94178442fa1e21104178442d800e47ba203c01714650f460a582cc878b472c31180a8875f18944ba8aba871b4fa472f8b24871719740d08562870b27bc1bbc37704ba09646c64377a01a35f21b7c7730e9e146a1aac1f11c350b5e0bd82d686972d4457081911675091654d831e841b0d1484a40ed89e2091410685a301da0d2c216850d230d090e11880be83930724121434f83120ed485f84ae86870d0c8778bfc86830d046004343802a306a1a0c00d15a50cfe0088bca867b10cc3c7422b872a08aa19dcfa513ed0ce623982f0866311c4193c3e505e10c1e22d93ce85ff2134425800285ef323c12c8ca085e7336c7b683951f010bbe11a8f3485d30d0c4bd42db801a2c8216bc2d705b6283c2c98a1485b716442c78a1085af282c504858d140d0b461688cc885a745f484d90f685a3004474042cf859e3c6c24d8f0a859f125c24c8f12859b083c09542c588920bc215fc00d17050a8629d90130cea1c4214cc52d2386149a13ac29904ea31ba14cceb903220654731428d83d609e2141c56f0a5109fe60a8be5180e096c606427b87f236920b3ca8502cd09e60ab813684ef0ab4368426788ca1a12132c12705ad098e22c853c84c3088c248425584ee1e7a086c42f021908461ed8210806f0f0401b425389a62fd2113c2272755092623291ba819f100c067423d89d60b4a117c3cb1ba108ae29b90ca82eb0abc0ba420d88ee44da0f6c00527b907662bf9004836f143486c40fd88ee4c7a076c47726b503ae14593ca81d311d454d404f83060724884402f87d2409a014c2f31fb5006e15f82b90151005e27f8505009e00a4017846d08e211cc23785b501da005c00d9327092641fc3738555034208ec9a2922106f20edc26f89b48037005c07680290a0a013c017847109fe11b42da846f09e211cc2fb86c30c62137c083863101d1005e07680290a0a013c017847109fe11b42d786390b6a006c237800109e2435c23984570a06005c43488990fba222c11880eb111a0e141c68365004e03f40fe808323ca1edc1ea81b7231503f644587dd04764884425839f004a2ea2075c04f005e11bc00b888b08e61f74236889108e213fc28280290b6a000427890d705fa03ac373823b24424fac42540eb809e00bc2368017112212f4237888b05fa11cc3ee8471113208c4014858b09fe020c2fb833f004a18c4425401780521414027802f08e213fc23685b508de005c11d86308073088c11888c6802f013c0178449009e00bc23884ff08de14b423984f1002e00e4075902d01520bac170804f005e11c44f6821a81d7013c017847109fe1414014846d0b6a11cc00b85030abe4e1432b80a90466086a01cc04f005e11c427f846f0a5a005c23980390052141423685af0036115c278858b0aea506c1bc80eb104a212442a88630fae218415581ad046217941e9878512521b548b7827301f903ae01784f1009e11c423784ff0a5a006c2ba800108e6435c00b861b01d629f490b80a881d706bc027802f08e211bc1bc800109fe13c486b80eb009e00bc238941b002e11cc01c80290a0a13fc23685af08de115c2c5883311de23c43f482ab0a8e08c42f288f50f0a186436a827311990716a0c8a051bb103b60148505009e00bc23884ff08da16d42378473002e140c07681c5008a07640f6852d06a608342b084e8841b13fc29688990fba222c344884a83db07640278017005e00a423884ff0a0a11b42da85af0c7203b423784f10a0608ec0e7816104da149c7fd91c083b3013c0178017005211c427f850508da16d42d7863901da0714022903713b2143a0e2c04f002e00bc014847109fe141423685b50b5e18e4076846f09e2140c0e285270a5a48840e891c104da195c2b190c90a1d071618f8163038a018c90383791ec2005474341c582c60d4c1bc8ccc81db11bc239847100ba041c0b184df01da07dc57440ed88de11c4083816309e203a6903804786f22ea2017c01b002e000401780ed008e03a417883eb07ce00fc18f807180e2069e413887500961ed207ac39511ed03a62fc8047808e0bc2049c5111321011e000801b01da03a401780450a06157432b81c503b20f8401f871d002e069c38f8047009e03d4885922701260b244df820c81eb07641f080ed01d21c740178045002e069c81b85030aba195c10d871f0052013c282800109fe403c0f69275015203d407680e903b20f8401780450a06157432b81c5002e069c38f801b008e08ac06f861d01c108ae1648001007e083613384fc8127024c01441ed86a2440c91341d981da03a438e802f008a005c0d390370a06157432b821b038a1c7c014801b008e013c28284ff063e14ac1f6845504721c0c88380a903da032407ad335012216d2076c02f008a03b4023801b009e000454582f107be0f6401f81d9034a03d20ecc4ff07b20f7429583df0756076442488710f6a4ab443e41d9800200fc038c0131c0d00be07680470036013c00084ff005e2a2c17883df07ba0f6401f852b061a01c41d583af00c901c627f83dd0a5607640d2884b112e222c28b807083b3000427f83d9061a0f7429583df07522aec0ec884910e21d943da41d989fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2aa074c25d0a0a03cc00b8301031612bc1fe806b0a0629a4101836700be07c407483e5119a234446a82f1062a4cac20b84c284bb0c040c580f300d6005c257825d06ca0c1402f8445064d0c1603580f304ba0d941808017095e0c141fc818b0a0a000427f8503047e15842b183e306720bc49d1865d05ba0b7c19881ff03fa16bc82f811286630c04000809d02021424198403b8076062c0b487df082b234c04488a0866334546818191186d097603580f3002e12bc180833104b90dde27f852702c60de426f8b6c8663140c1b3939f074e08fa182c50308e20bc41828459273e08fa182c47105e2062c281836506620f8c02f8561047d0c0603580170406140c0f8830106ee0d9c182847112ae1052182c1f1002e080c180806b0a060ddc1b3903d119a237421082f112ae0f8c97d818311b621bc28983051be510860798301002e11142574377802e080c0f880f3060212bc1fc88d30a0a13fc0009199111201ac7328a8b079e233c46682f105fa110489d8e488603005c10181f1111203cc035850506ee0c041e784af083749841784301802e080c0f888d511a20c5c1804415830621bc6fa83059d5605ec607430188360c94035850306ce0db41bb873d03e212a400b820309fe363c75185570d921bfc18083051de23f8420a441b83e2005c10188d100d6140c1b388d501e60ddc39e84a90a0a233418a8d8f1d46155c36486ff060a0ff4257430586da100c23b830527863bc220ace070723060c4374377802e080c0f888d5111203cc035850509fe140c46e83771e4a261c2a984af06ce411446888db07fa03a44668527062a144c7804377802e080c0f888d5111203cc03585050ba6298c1bb83cf095e0bc41fe8415262e486477d88cd053a4784783437791aa411446883171e0d0d762e99148859f249c18a88f4853b13fc293852d0aaa06e214cc4ff0531097622282f0843f223444882fd1115084e1ed8984840b223c4498315111503ce00b820301e607c446b40f3895201ac04280f3040a062c85e8d96840b07c4035808501e6140c1b584a9002e080c44482050932393c0c981911e2e0ed464e420583e2005c101888900d602140798d6d0322064c624834f1b3107c600b84a081e712a46bd84991d4d02de23f80a8810b1414281938d080101ae254801704061414035821f010a137405b925301e6363c9718ea281e714141ff846d002e081455d93130cb608fc0d2889d112a183c44440b780d61374042821f0952005c10184fd11ae10c405b8a8b03e203cc1d5821283e312a404284fd00d6137405b8a8b11da005c10188d7071e07c400084ff21ae0bc41bb846d122e0bf41ae40b7843e005c10184dd11ae10c4042839109824a3c05b814b2479084e11f81a51129021610f8017042612c412e406b802e01ac2598213072200540424213802e12cc1018d9104260b3c46b40858952005c10184fd11ae10c418f904508de0bc41a38163010a4d4442f406b80d612a40f880170406141426e83ff043e097414e88d111ae126c1ad8d8f119e03a418f43918952005c1018d6d25c638fa14ec50507fe100c00b843112d20c7a12ec50522ea3bfa10fc4dd0952005c101821f1c664b8c00a8e4c843f00546b642138952364412e8ea483e314e429b8ea4816f12a4754825d1b29022e00b863a80d701ac25480170406363477985071d4101ae00b806b1bde12c4265406b8a1a12a400b820303e212cc27e84c111ae01ac822800f086102160b189df10bd01ae25484fd010a022c05b88ad016a108c04184a909fa242c00b820311ae1c04878843108aa0e441ca806b125e182431d892c80d716ec00b91cb0b92230c495821f053a084c37086950d5a045c41e80a300d61fca05bc0831216005c10188d70b3a24b4304892f016a108c3808a8d012a0f0c87887f3103210c422a84c7072217243c4892a816b000427f80608117000427f8427016e0592042c4a909fa13ac25e80b5115a022c042881902020b9c172829302be21ec099885e810b005c10180850fe6028c525839d048235b40a4885e811722b428284ff122e16d42db80890116472494387d2816b005c10188d70952000427f80b500c102de81e8310816b162c00b800108422a342d3863f0fe624ac49680b7016a182449791cb11860bc414e93a508aa16ec2f086e3042507c625480170a0a000427f92952332106c10084dd098212f40f884e7115a183431d88b289bb005c258426b8a3212a475a825d09ba09aa28cc0171ad6375a286c4a9002e080c5898b5116d2141e25892e289fb125424d8d9289e7005421844eb897a12a400b820103e2139c4568495093636e20f8c4bd0952005c10181f11d5e4b8c67244e78952005c10188d71142126c26ec1f11b35132e25480170406141427f8d911d4a097446b82cf252a49e469482011e2207c445044c38402005c101843106322282260c4a9002e080c6b18dd725c637ba25ec4a9002e080c67192e31a2912e62818563006d12d628291b5088a12b682c80aa8953005c72d800d16ed128625084a922363612254c25904ae36f2250ceab1e4e09746cb449f96862e840a58b2a892f0f9c1784491856e197a240c25b03b5118e1d482f0832b118c0cb81951c71118e639819319110fee2a183fb032e25e222cc53f06ce0e9c1784447a33e331a21ec4f30161) (q (ReplayFast.packedGroup 6 0x12c26e88d704d60f7c1ee88db07b613fc00083d9061a233c12382530a8620c4267839d101612dc3de81bf0cd204a41e185050db621bc14981010206024401383ff11a641e46b384051995094e3de8017034a22240b88275032a0dc424d930d1901091e02580d304d60f742819213229e02842af80a320120f02069c06b0056095c02580170406141400084ff01a60fbc8da808505e239941ee83db079e0e9c18688cf11b62334444827505fa234c1fc88d508b6094c90982470a8e2382129c06b0056095c00b82030096141406991b505e20f6c46680851cca233c1d384ff00020c341e7888904ea0bf446983f911aa116c1ee88db07be1ef41d2883102e21354129827d0a22459c1ba876684fb0a8c035801704061814324827d26de228419481e91871094e46688db09fe2374293851304f9034e035802b04ae012c00b82030a0a13fc25781d311ae0bc422b847308f211f423f88d511a60c8446e83f1077e150c123839d1016152c06985b50b220b42123c06b0056095c00b82032426028412988e084270fec223402b80d6005c1018e3f0056091c26e821311ae096c0088c9684d70bc41dd847308fa0c82123c02b00d6005c0e9824705e211cc23e83210862003c9a442478056074c18080170406235c178802b002e080c239847908fa0c8446a88d307e2322c0098ec083a7005c28184af249900ae025806b002e080c282800109fe46d417883dd07b60f64186826b090612c41e783a7074a0b3c46d88cd119e2224015827505fa234c0e9819918b5074e0f481eb048e074c68f841f1dcd074e29885470c2500ae02583a7079e0f641ef801704061ef446788a11112152c40593030056074c60542cf9c7e005c279426b8a0a46d417880170406140c926826b073a0d6c16780d30a96128440540d3914220ac06988ac86b701ac00b82031f6237ac6ee849b11ad0b3e28283ff00d6005c10181e903d6091c12d88d71016126c0488d18848f005c691841f1ddd07c638f903703f903f6035825918ae00446bc40e984b242e2025c1f100950146167854d0409012e07480170406140c468805106ce0dac0258889048e0c041bf80fd07210c0600b8505095e46d417840fd82e64114281836706fe0f941f080fd1329091e19c837f07ca060c3de886f01fb01340ea404b8a0601441b58367002e080c46880e9034a1c7c9d8886f0096157407e83e30671012e00b82030002453c4188505058212bc63691b50f7a255c02581d481fb453c07e4051802e12c402840fd860a02c2028c01704060004210883111a203a446b845908e603f417883011112014424b865b0cbe172416f82e1032a0d6c46792fb07c60f941f08161048d06560ca8cbe892f11cc178800109fe140c2b0933d0afa0f8c1f388530d4e0c3418f88cd28222b9a180c0011062234400b81a5206e154c5f382c10a86236c2e48c6d1e6a237453f84a90f7903f600b820311a20004210883109b2140c4708301055e069481b83050a86157445b80fd0f521ab424b40fd802e080c46b806b0a0a19447f886070b76083c2df88df1ade237407e83fe892f005c101817500960d4c3de4459802e080c0008421106202c422c83050601116622c80170406234446a85050802235c82284ed062a23340748421016208dc000883109fe172c46e8497034a1c7c9c484f5219213ec2a187bd0506236c254c85300961a9c28a9098892f03a400b820311a22354282840111ae41142768315119a11f412e80ff0a0622240c98385092e158222cc0e9084202c411b801704060004418914904360af41804421802e080c26e88d701d209ac12e921311c2234428280a30142411446a85d9116e13b42e18459084248047c6445998aa0e546d94421a5c612647ba426b8a0a028c20040e9802e080c28180e906ca0c9c2b1826b11a2222485584dd11ae39c41c28eeb1d9a126c6c34385802e080c0c88c53197e4b8c67043278a06069400d932e84d70d940748503064e158c1354365802e484c198c0ab239602a2193c06b002e0cc471f836504b63b4c64b82d5064d0d966c08c4707120c9a198c06b002e095c12c8db51af2315c0c983278732223a135c06b002e09ac12b82591b810c1628181a50e3e40dc864855c8603005c10188d10a0622242b190ab00a2314c65f8ce125c63242129c253116d09fe1c48d8684d701ac00b8d8704b63baa12ec01704264b046c542139d92005c76b40ff802e12cc03582031ade38fc46b82571fd103a600b850306d603a425740f3929a07dc57540e98a060dac1b38017040613fc25a82f127862a6c4ab83e307ca0c7c07480ff095a0fe4079852b09be084c12e8385071a214a12ec9e71719084e00b820303e22332079c01709fe058c81a85270afa00640af82e10926047c32f850903ee253461f40e98a060dac1b384b50002255c9c783f90959021e043880a80d7005c281806b01e60c040c580e9047e084c1b3856107c60bc425a84ae84270c04074823f01e601ac00b8e65095e12d422c40e981e601ac00b8505095e03a423191b504ba03cc00b84af00d603a4231932b0a0a0ff420b8201042639941018001060a01548ef80ff04d6233c46687e70f7a22849b8880a84d709740798017095e01ac07484632656399400091df01fe14141fe8417040209ac13f88a5100e00ac3dc430584ba) (ReplayFast.packedGroup 6 0x6c0358001017a016402a82bb11121ef432f80a1036223843f38663055a01b410d91af003208cc42988dd14c6228400f831b03c62cd2036c0170406012c46a8001017a02843f3845f0036016444482bb0cbe238415684d300aa1ef40d880450a0a16ec536812f119a0f54010806d0cfe0994808872d0c9e10ec1f78485095e235a05ec0170406012c00d8505017a437453680ab08fe118c55d84dd24a6034e07f92b911ad02f600b820300962354000883109aa006c022850509fe0a6c16e82df05c20af415c811711c2222405c805b0d4a1ab43d480bd01560c04553840111ae214c069847908fa11fc06283210a5a49bc1e640d38036005c2318abb01fe097427680fd032610dca0a8db709363dca05ec8e10cc6235426a8123002e14142dd8a6d1fe2151c46d924b029a076442981ff0c7a06bc450867324fd021e03182b9146d012e00b82030096222427f898711c2021c17880bd11a2034c1f583e911b606e42a289d310a5034e00b8203017a23440258889130e238400d8045000201743de811d02b6028c0bb88530fce024e46d801f0a8a024c84c40bd810e0bc400b8203009622244c388e10036011400083df07ba0f6455887bd11b620c4059900b0cfe1a940ba40b3919e00b425d886e810f005c101804b1112261c470800108e61f9c04388b7055203a2043c0170406012c44482b9014e02cc51b404b8036011400b82030002140c0c5804b2396029c47080630172016c41883f51516115c239846d08e21f9c46988dd046202cc16e9329088a05d41dc84af0d520da43488a99010e02f2059c47108da11cc545801b002e080c00084ff2652112c222821b235e08cc429852d013a0f32025c18b0036005c101804b0fca11cc05183f48097005c10188b7054a062c00d806b0a0a02cc09382230152047432f88e10cc603a4178804b01a612c4107813b11ae214c26680fd08a2175412e8d65032606347f887ab0daa09bc0bc81c910dd03f600b80fd16c2064c7ce849b1b7d03f676881931f0503a603580170406115c224844b088a11b4238846f095e02d446e88cd11ae16fc074810101fa36847a784991e7d04066d58f7109323d7207ec22306560ca42d240e984c2399c1958e6e81a7005c10188e10316006c02584b111ae39c4855854711a20f7446d404b8a064e7c1d483e500bd012617e88d280570f4c28991a6803700ac25680490096006c1d282c4803700ac02581011516012427f801b07be0f740e984df0a56114411c80fc8037012c01580e90152047c17082df1516006c1b2850305e20efc23880d30abd040601580e90152047c17082df02bd03a60258a8b009200ac07484f107be0f741d281d308a2040411a815f05c246ba080c4ff0a56137c8aa80fd86f226d2074c04b1516006c0158365002e080c282800109fe140c1788449089611b423883bf0abe03a41758233046a02742da807f162903a602582f108e22a2c10d82e101a713fc0af852d2059006e024802b009640dc1e7801b023e0bc405580a9010b112c10d40498056012c0248085229e02ac81b801b0152159c10d85cd0421021602580d3002e012c0248f250056021482c9148809300ac0258049095a034e16283ba810b14141dd821527c2174a024c02b06ca012c1ee84dd0a0a140c2af83c122ea0214015804b07be0f6c26e806b002e080c069825d0092235c3f988ed0f9200849a440d381fe021402583db09fe00041ec830d07ba0f7c26e80170406034c074888903260e12069c4dd00d6005c101825711b6235c12988ce810b00ac02583df07b60f7427884dd002e141427f85032426047c2af82df05c20aec1e0815f23f645d429584df0bfe08441bc8173172a2e845d88b5b05422c5a015c04b0a060214909914f0142028c804802b04d60f041ee855e8057021490985050096028c05085d92012453c01580d3020203f41788b3f1b56003c58d40fd802e140c92683a7090600446ba8d7902ce35dc1c486ca81a7021490985050096028c05085d9229e00ac0358e3f188e3624081820f074e09fc44340858056012c06980fd010a311c08183a5002635fa081c2f11c7e11cc23e8321002a35fa07ec0d30096005c2828f25079e0bc4239847f06b90216069802b00960404042801102cd021600b8203111205c40c883df0602021446b82f11ae211cc23c80fc820300ac025806b002e080c62b8c4504b222240c98c53074e0c04178808511ae11cc23c8c4f01fb23541f888d281a700ac02580170406141400084dd01a603f441888d71112048c26782ab048e04046268c57022a311452b849509121a940c98ccb18a6494c081826b1516312c1e183df07ba233437a87bd11b60cbc19690988203034c00b820301fa04040254247802e080c02580fd01a600ac6238101820205c207ec02b02ce465c00b802b01f903a600b816700d603a4024c4dd188e097441e889500921f22069c02b0096005c0d280d3020610c400a816780d6005c7f48e3e82070eac13540d3834a150c0258555002e3c9438f84dd0406000441888d711c2236c26782af02021ef40b3860701a504061ef826a81a7190446f402b809601ac00b82030a0a000427f802b04ae034c26e826b11ae0f7c1ed83d9119a0c344678247073a202c08181710e3e040404883ff153e234a081c017040600ac035825701a6))) (q (ReplayFast.packedGroup 6 0x3fcc0a688530fb6088c3d581bb0da9024e00b820311c201b4444802b0a0a00cc2ea85d908e222dc15485bb0096150c00d8045000220c41bd84db00ae3fc446887a90d5a4de2015c0330b76012c2a1801b008a005c101800100560b2c04988dd01d2472c05388e11062136c82b40938066005c10185cb01262382074c02b0066012c00b82030a0a176c2e980e91e4a154444481b311b503a600b820311a200cc02585050bb6174c46a845d005616ec2a1801b008a085c07e88cd01d202f405593bb020311f417840e98356140c4448561035e214c2918160817b012c00d80170406154c02988db037e1ef2015c0330b76012c2a180170406000405e88e12396172c46a88dd01d202843f382170056156c2a988d111b60f248d385110a2a487c429402b8462049c333845d0066012c32c85bb0a86006c02280170406222427782f1005623440d484d104da09bc07e88cd262e11d4257834f11a6235c07f83f104ba10ec0c786d50e6d03f6268831505b21ccc21f402b824e199c01985bb0096150c00d801704060ed42a8805509ba236c3de88d707ae00ac13188cd08ea234a074c017040600cc05e88e10b9623748e588d508ba006c02583230a0a03a405580fd09de018c02d82f10aa22a9c8da847908fa031408f885322320f3207ec0330b76012c2a1801b002e080c2ad855311a2017446d8aa70792214c94d8515234903a600b8203000220c401980bd11c2172c46e8667239623542dd804b0a86006c022806b043a08dc11982350fce228442980e9055622242ad855311a2236c1e487ce81d3135409181170d521a9434886ed03ca1d0205ec0330b76012c2a1801b008a005c10185050002191404985d3014e20c426d80bc812700cc2e68092817b0abc82b40938c8a012c00d80170a0a140c049840107fa12c423b846306ce0bc41f1855c8127006c0258323002e080c25788d7031249b2036c645006616ec02585430036005c10180010a06062c15684ef0ac6157c1da84dd05e2235c2668ff10f4a19dc0368471003204bc0a6843508fe11dc2f685e911aa214c3f388d313864d941f8849e80db005c101804b00360ed426e88d705e20edc01985bb0a0a000427f88dd0ba62a2c23990d7088623343f38d6709da0ca424740338096006c03580170406141428180330c462384036888909de158c15682f1076a015422b84dd0f7a235c09481b1012622dc053924111aa494c10e80190466359446e8a6302022282049c017040600cc31188e10096140c036856300360ed426e88d7099a222402a87bd036204a427782f108ae0ab42af86630a8601ac049820f041204ec7f888530f4a1eac0a681d10cee1b5446e85e30bc214440f3816104762282049c017040600cc31188e10096140c036856300360ed426e88d7099a222402a87bd036213bc2a1804504ee03fc2df843511b901b600b82030066006c02c88d100a61ef41e58045000201b42c39241037a1f9c00c885311ba06ec390406d802e080c019801b00b2234431188e10096150c02288b700da0bc48e288cd01262354329915905b1024e00b82030066188c47082a90002028c07487e680db005c10180330c462384154801b00b2234402987bd079604a426b804b0a0615743318543008a0f9c1f188cd06ce233c26e88d7096e1bbc183846911aa028c3f24033802e080c01988e117ce005c101803311c20004418804b0036222403183b50aa21374905865d11b6235c16f82e10366133c00b8203116e2224155804b0a86006c02281170d561b3c0cd813b123d00ce00b8203000220c4025854300360114281864509b60abc03681750d561ab436787a90ca200cc44480630172157c1da84dd05e2235c30388df1a9621bc0d6819b01262354055847f14c5024e025801b05e2005c10183b509ba235c1db8445257100ce00b8203000220c400d804500da024c45b81750d521a4435682af0cc6048c02582b92292067410d91af014a0b9400c823310a61f9c46e88a108d6090c113908b003e21bc40587bd006605fa049c01704061914025801b0a06170c2df88d511ba11c40a782f080db005c101800110620abc26d804b0a86006c02290568097006c025806d0126021c0584093802e080c049865b11c2012c46a80bd14c6170c00c9241116d02f604980170cb6012c03690450406234446a801b023a02f418b8f6e817b2384855854502ee236a049c5bb002e080c03688d10096006c0228505000202cc47085d90ba6021c15d80a10fce02f49e993df02ee1ef40498852817b005c101801b00da02cc470804b11aa234426880451112017c85582ad1fe21e9c38d82d9119a0fa405bc47b05e102ce00b865f130e4ffa036c04b0036005c282806d016629b42ec8f250cbe0b0c05c80b705e102ce00b82030096235403688b70cb623842e184d30cc6040c05e801b008a04bc466845b02b6118c17884dd01fa0f0c1ef83dd07b2235c44487bd11b6233c0598129037e12dc83c415b809611fc0564103802e0a6c154865f11c102f600b820300da237405e87e50096235445b85c1044a117400d806b0162016402a88890f7a04a408180fd03620404231811f114103f602580170406141426e925301fe03f446b411f88f2031493741039ba638b40c98de88203199c0f581e3208d02f6025927080db005c101804b11aa) (q (ReplayFast.packedGroup 6 0xda406c804281c713fc2938505000246d423c80c5023e0c3c2da83cd1042213a061c01b002e141402a9293076a46d4255929101cd015e020850500ae112c2e94057805e01a41bc84ff0a4e010400d80170002140c061805523ba015c99480ef252602a42199255040e03f48b78aad038a2ec40718bae81fb26445d58f45154a3d8a077c37909fe149c28291b508f2031408f83cd0b6a216c8b785a081870104278802f0a06030c23983210d86157c1df40c3808202bc278850300fe1b0c170855f04360efc22480ac815f13c4175807e80d313fc01784e2808300bc00d80170a0a000427f80410236046417883dd07b20f7c1868075014602841908f5f0bae0b1c057824109fe00bc00d804105e20f7408c83df00ea00041ec830d01460c8428280a10bae046c00b8f5f058e01a4057c4ff0a4e0de47128e8d1e8e3d9c5d78149154901d627f852702c60de426f804988c22d12020c02f0036000402082eb05ca00ac06f82f118ea0f741ef80ef0092030c9b190a8808300bc00d804101be0bc463a83dd07be01a402480c901f201d2024c00106f213fc293830d0036039c2418017015602a41bb84df0866081c5d88b5b16fa413412c8ba1119a233c1fc804880eb00bc02082f10036037c27f83dd0a4e01a41bc80170a0a032499a9211012216d431e81831f22308c70f82d71db101a60178630808300bc00b84ff00d20bc41ee83d907be149c02080a900ea0584044c2e105ce09a203ac4ff0a4e006c00b85050a060de406480890512023c06d809104d24cc42da82b70abe01d2044c017000200f4044828725be0b841344089800200f41648c22808313fc2938017014a0ac4134816305120a1c020837909be0b245684069802e141400084ff01620ac4a018269024e174c53682e705120a1c1458a770b620f641ef823d007a0b240b0879900d2213a017c3db05e22a2c00d80cb002e1414000845708fa11d498b91c5252602ac08d8117011208d48d7802f0b76174c3ed92e9027602bc49187f71236053c8b080dd01b200f47c48159103e401c34e88b0815f006c545847d252602240a993b308ae11d405591c5046a00bc08d91af0b76005c28285d325d204ec08b80af01fa037423a847d02c6057c79081590a22124c3f7850914e102bea0d847508fa006c28180d701b20da433781591232234c44887ef10ee06cc14f8273154602ba0acd31708ea11f400b850509fe058c0af8511069a0b9c24985b50c7a147406780bd03dd054e94781628277506c3ed801b0002020c04c89c301b2162c0a784110fe21fd43f987ef02761eb20a7d41b1246246c498892b0f9a04ee1eb82628113006c545847d0156046c8e28475002e141400084ff011208cc10d804b03fa07fc04c905f2475049e00b828504d1022654591c5003611f494980ab0236045c23a80170a0a000427f809d0b6a022401580d7280614242e992e90a5233d45144117802e141479290370ba6086a044c4ff08ea14142da801b151611f4055811b238a081c949801701124ba42e9924105ca18f4081c103022e048e06792ff0b1e246a08bc5050ba613fc2da8001013a04740918115022e2ae444941238a0a174c27f85b50002027446a8a630fca10546af411d9a423abc0f48de6822f05a408b8e570322329208bc01704b238c48468d60822b005c7968f9f04b23bb2081c8ab114222a444289e5116a22cc067829f097e0952044c4ff08ea14142da800108fa027400d8a8b25264c5c22b941b0a5202240818821110a22a46fc8e5d0a3a052c490410388ea000423e809d00362a2c94984ff15120c440728cf501fe19bc05e408990a6216c43087d71096213c0d9812704520a7c1388089246903fe1fb8e3e81fb006c00b80e5247200ac2f840ef803213fc1ee84e281d3141420d40d39d96042c43540bd80761f7c44880891109008644587dd00421eda049c6d710fd01b62a8865a80d7058c0e1829d00b300640af405388822aea015c01705be0b94134401b8056003400d806b002e4d2458e8b1080970a4414780ee8067061445a402b803601ac71f825702cd006e00d80170a0a012c019802b00b2196402984ef05e2112c2d98f5e80a700cc02580590cb2005c101802b116e006c03585050a06156c2a9819d11b619a40368f5f003209b413780930b6602f402982f10f7a04a4069815f10a60884379820b01d2145c46683e106ce137420080fe81d301ac00b8203005622dc025801b033a00cc02c86590a0a01b47af801904da09bc069855311b619a404980bd00a61ef409480450a86057c42982210de6082c71f922f0ed61db434381592016009c0bd839081a7005c101801b0126014c3de804b00b2154c46d85432081024e00b8203009601642ad88d100da235426880330a0a00ac32c8f5f116e150c00d8045000220c415381170d561c6c16c88cd08f64eec178406d802e080c02580590ab623442a988db079219a4019802b116e16ec2a1801b008a00042e488dd044a01b4418805d024613641538153119a167c23387790f061c64352874b074204541ac848b0962235a036c017040600cc02c804b0ab6006c2818e011f5212bc4e380d280b3005c101802b116e00cc2dd804b0a86006c28280010a0623842ec85d50cc601b41548019111206740cf826d04de024c02980a300b21ef43f388d10aba) (ReplayFast.packedGroup 6 0x14142e990dd0161025600b92ea8117009412f886d179a05ec648406d913a22642df888680d7005c16e86408083046c00d403da24231ea01ac087015100bea0b808a804b005c012803505e200bc31d4035806a01aa017d267005d00960128035807a00d401780190036140c0c1894100820bc42388321252602ac05683bf0ace49042e585ed144e157a020c04100020f64980402580d6010401e8035005e006400d80cb00020bc422b847108ee0c8405580ad01d2026492085ed0bd2058c270820111461f8443588b3100e22a44278509045a009414084bf211d01ae020803d006a00bc00c801b00020f641ef803f05921e6460088c1018e057c05580a905c217348d74041807a00d401780190036005c00084ff0082495423882f107ba0f641ef80cd0172025407b83a5157645741d591d90cb60694295815f1e420b84134905f1c52033c010806b00da010a067cad316fe0dc45cb40cd807a0104017847105e20f7400c84ff05ce0a4c0af852b01990256020802f08e20bc427f803d0002495400d8017017203dc067809520be060c06680e30222114421440e3883e424c22a40cf803602e407b803d006a0004020802f08e20bc41ee80190a0a13fc4e18183019a14ac084815f08aa0b841ff821b01b202a2066c03d006a0f7c0b184df1182030e5a38b2f02962ea205cc03d00020104017847105e20f7c1ec83dd09fe495400c80170a0a42a40fe803f098a14ac2ff860108a210ac0614041807a00d401780190036005c282800109fe140c19080ab015a035c06c92410b9610042dd804106b2493417885ed08ee17a418780b9138613840ff863d02c622ac45188a1116622b4454884f116a0dcc7c9825107e2127205cc001007a13fc017801b006a02ac06c8503008249341788477061e006405692410bd217b4282840101ae4a4c19080f905260a3c38f84e100dd01060178019007a00d400d80ab015a49042e5929306420eec1e083dd087100f6097802e806b00d4051801b0082038406f8001005e11fc17883d907be00f400c92db01d60b243cc80b901c6020c00d80cb0002027c09881270b160b840af92c48173000417883d907be00f427f802f0a0a09ec06783430b6e45740884041805e11fc01a82f107be0f64051801b0a0a000427f811701ce010407d80f905260a5c147827b0b6e03bc4fe802c808300bc23f80190036048c00b905f005e006499a801b006a028c08b80e708fe0bc41ec83dd09fe141428190a9030602442db8605025a044483a852b038611442af8041017212ac066806b0e8601b42a38e908277140c2af833706563d8c0e2916e8257140c2af84ff0a5621545568990824703dc0644117805e11fc01a82f107ba028c27f80190036005c281828901b609a44cd933105c20adc2af80b9078245748ec937d0a5503f6436886f10e6075c77b402d8f7221ac01688a481df005c5f98c0f18622f740f488a0819f00041ec83df007a00bc00c801b03fa493c14282c901be031c6004035805e11fc8e480e3006a023c17883d907be422406740e3805e472423f809105e200041ec83df007a033e0c182c90681031e08c833e806b00bc8e4801b002e141400084ff013e03e401a80c38c8216da03fc85f10b61ecc430885d025224ea01ac02f2392006c000809f01f214141fe84ff061e11fc00b91b3006a02c410c826901ce0bc4241916109560ea41e783a7008209d40358f99042601b47f28e9280db064c0c88cd480d738fc64781971dc100d6017801b002e46cc282847f0232028417885d907b23c9401a800d0087002c63c4041800213fc18780171112087c7a64035800213fc1878b7f16ba2d1c5748191043d00be0178041006a11cc190804280ab033c09188a88077141405385d3037900d601d8035008200bc00d800106a6171c02a9329252602a42368445139601a403a804b13e501a611a86308077010401780170a0a000427f806924aa11cc236844500da058c03586310a224884172802b0b6a027431e829500de49dc0918021023a00ec0f7406f91522284442886b02d21472036c04100d2112c00b8445006a01b4017800108e6112423684ff24aa115c29684df23d201d4025806f136a0e7c03f813d163d01fe9a880ff002e50440a588f111ea2d3c5a685bf22c901be26f84ff0a5a215443187d70f66212c433877d13c6090c1ea81b1055a1a4c18d867900de009c0be92a9109101d627f852d0a0a00042da809d018d01a601a804109e200bc00d850509fe0c840219293015602b41df85510ba606f4920852d13fd015e27f852d0a0a174c190801700ae2d145d88b6d17162ebc5ad8ba104b20fca02bc39f0696015c56d8b1f03222c8202bc4ff0a5a0c8400b80572822052c9b088cc80af217443187d7109e219c09581eb0b7a1042021c041005e141400084ff236a11e406285ee806b01040178505000213fc293806906f2010c1908035236a11e4062811f061e16d41e6885b109e34b46fc4035808600d4017801b252601d2021c02f00d200d41bc84ff0a4e010400b847308960ddc26f8bb116b64a748b240358082005c02b803508e6112c1e2403580ae005c01a920b0c4602c201ac02f0642005c02b8f2500d20104278801b0a0a175c536821901864ecc071807f015601ec17381cb04d2010c815803501c9010e00d80010a06)))) (q (q (ReplayFast.packedGroup 6 0x9445380190b9e500c45585bb09a210ea036c01b002e035c03a406b9a5e162c100806b1152102403d806d1a3901ee1008017000213fc69f8d13061e18544278149161d01b64af806b802e33a467f8fc119d501a601c80610032162c00089c300ae00bc27f806900da01ac676406d800213fc0f58d2500d702dc18740698b16005c60880250a060bec204810d123a01a40f58d330a7241941b6836700d634a424a891680d7120c2c58fd9182101a600b8cff0a7227c400b8cff004a140c1b58917092a33c202bc58b0072020c100803b00ae27f445440578072162c041803b00c20804207840d06aa00e402b80618a0a0e8c1fe405780720bc4012800109fe11ec238831f061e48747974047913e23242c988be807711dc178403980da018401d802f004a006c28284ff0a060464053904500f6085c03485af0072015453d850901b2035c1b5804700d6005c02b8e9e80d729ec012806b18d207a400688a715da2e441ca8b9a80d73c140098ca480d3005c030806d0576006c28280a700f6174c32f821705e200948228119007600bc281840308ea01f41008493135a07c40f0924f2096105c2b080e509560d9c1b689ad03be005c0008069020e0d4c4e284df008201ac0e6839f06960644317936110dd01f6036807b042e16ec00d806105e2115c01280a7208a046415d803b005e141427f85b1024a021438f8c6d219213ec26f837924ee01f2042c02500da01840539045007600bc27f85050b62049400b82bb003601ec2e9865f05e2115c08c85030ac202140228353045a3c7c05f92770d26229c44287b90cf208ba042c06900d901f6012921d114e22c44518231078e32ea03dc01b00c20bc403680a70232081c01d802f004a005c28284ff0a06188c0de9241064e0bac01582330ac616c408184750a5a01142bd894d132101b6030803b005e009400d80170a0a13fc2818119015a0bc4236844b089216bc3118201064e01542b1807d01b2035c1b584b914f6011c08a806d00f63a7c16a8f9a80fb13fc28285af0402015428481a3259d018600d801700c20384073807585120252030c03b005e009400d80170a0a000427f8503015641dc030937705e216bc18f820100aa02a403e850901b6112c22284ab06ce19bc03782b9235e01d2037c20100de02f408e407d804a0c7c0e3407b80ae08041078259023a227a02bce3f04b2395a023c4150fc901161008025208a213c82e8318807700bc00d8505000213fc049803b01b201142d7809d272a270a022c01b012600ec06c90770155010600b8adf157a2b8456d8af115ba2b9c0bd814b0a72096435a403b812e006c049802f002e141400084ff01ce00ec31182f1089648ec0568a21138611d403480250036025c07380170076188c161804122be0bc42258505005e024c27f923b000228844e1847501ee03e4281836b0e020e1c0c184e5219e100c13681e108ae197c2dd8083050601ec4ca84df039a02ec3498707008a481c0428b7f12c62e32022c02502aa0de42518a352819010600b803b0036025c07382c30cbe0bc43118025012603dc07c8505000206a413680410bae471c237809d244208ec04084df205a011a020c01b012603dc07c8025002e00ec04b80e70586197c0d4817f04da01142a182f1000213fc8e582350466411404e870108ea14b404084df205a26541bc9099094500ee00d809701ce010404980f7004a14147d682f1064e115c4b580af040e033401d80a705d6297c119807d08061c0423a8056815f009428183270ac60bc40178505000213fc05691c508da435c2d7809d138648849cb857b0209025e00d809301f2005c06b809584d20ac4054409385e2000404c80970106009408984250832108c049939d16cd024e9cb84750806077c012801b002e141427f85030b76174c8e382bd135a08cc32f80df01ca07fc80084ab02321c7c1b3856106da40b4288852d028a02146f190691d6d02163ef8a71012501ae5688b2d16b62df40bd9054809746fc7634039809607f2017c06b010a006c08c809505220b9c00b80250a0601ac01c865f005e0bc432e850509fe068422585610bae18ec81685b5130a01a42964095802e1902042c0950036005c82f80de807301ac04a802f004a006c2828085015e175405c80cf016a0bc42378473063e04641938039018e32bc0098f36818f141401780af0baa009428180cf010a0bc4239801b00d602e42378119064e158c18f80950072031c071801119bd038e282802f015e1754067808501720094178846f063e006c035847302320c9c04a8039018e2534071821f03262d82071c0250a06033c04282f108e6006c017846f02320c9c2b182991bf9031e737801318fd00e601285030ac6005c036823f0072031c1078e3f04b23a741c48c808073009400b88bd0fc6231c46588bf11720f1c01c866709ae099c82f8808819f02e428283fd015e00bc012801709fe02b4178811f16ce16d414b863c817302bc83b93b9015902be042806b012a00bc012801b002e081c06682e5046a08dc11980b90c7a100c83b8119064e0bc4825845708ea105c057805789be015a066c5050436029c2e940b9802e141427f82e5046616d431e408580d60254017801b002e141427f80df052e18f417880b920ee16d406682330109033628780b8818f23742df88e08173) (q (ReplayFast.packedGroup 6 0x9418f819500da07040378274808b005c8bc802f09e2006c07380e100563a1201dc039005e006c00084ff00aa0f8401d830f06fa0e0c0238413274100ee01d8045034a00e4012802f00aa0f940fb84f1048a0f8400d805701ce011c4ab818303aa21a443887b510fa121c036815d04e9015e0d28025002e13fc02f849126fa2534295812b15d604ec6564055807601140d28039005e13c4012801b000213fc2818367008e039c070802b00be03249be80f7012201e479e831103ee0146087816c808f00ec02281a50046029401c8025002e141400084ff09561b141fc84512332196c4a6804703ee25da023c02f004a13fc1f48105003229e45a54045807200bc012801b002e141400084ff0a0642fc86893bb016628dc02283e500e60b740c380e701be0d9c18681830c82023c04884ab0b6e38a408580d311460c2c454403b804600e401780250036005c281855d0ac20b0432e8451007643441f283670956015a01dc0250a06157400b8561058200bc32e85c909e2006c28284ff18da40dc0d090350ace032411e805f03da039c06f84ab011e02441b385b507c2417c1bc8055184e33447118edd02f6069a011c039005e13c4012801b002e141427f8503208a02c421e823700464eec1f083e706ce00ec2ae856127c613d411e805f06a2039c94a84aa807700bc1f383e107d24eec11b80170a0a00ec9be930f05c229d410d403b804a41142818367034a07dc02380170076034403b911927c6253201dc02503ee006c065800105fe1ecc4308859104a21742a484d120821aac6d14023807202c411b8025208a005c011803b0b7643748a4806924160b84031894d26fa01446338cb500ee4172011c237004a4114017800109fe140c2bb83eb07c64df402e8367061a13d40fb806b008e01d442587b7040a222c0118ae480eb00948228275032a01b482e8077038201be1c9832b11cd01b62468cb480d713d427f8001005e0f8c18683eb004a140c2be8563057a09b44c9818300c900ee01c80b1046e00bc01280170a0600ec2ae856127c60bbc11e837917520034743406186f2009482281f920ba32c201dc039016208dc01784f1087a00948228017010e069401d82190cbe25344bb8051804a13fc0fb8aa70a5613a44c8884a8077009404381a50036005ca0190dd24164844170894d00f207dc66f4039805e13c4012801b002e0464050811b0146411402882e705d6017c2bb80c900c2188c03481a5129a00e401d8e9b19be3ba47b78191040900ee01281a5129a00bc27880c9003613fc163806d169608fc2958aa71e4207b401d8c7b18ce083c0454039834a0094822802f002e140c1f0836700d60b1c8d9930f26de00e463d8e6d1d3a39d41158e7e80d7337c0098f6e80c300bc012801b002e141428185bb0bb2175c32f87450ac2062c81a856703da01841f0806b19b6075417b886e80d7140c0128367003607b4822801700d603941648483183e306c6188c09072a1dd2035c50309fe00941b3801b03da411401783c30002023c04880d9062201fc3cc802d01fa04cc7038ecb01ea3842030c01b03da020c0129045005e0f0c27f852b0c0a162c0b28061011e024406c84a300fe19a4037812900d621ec43b93f310f101be07f801b01961efc3de87bb0f723e4c12c81f480d703fc0129045025201ac0118dd902f6353a035c02f078623ac476826311d1018601290450036032c00b864100c2280a028c0250146411400d811b0142046401780cb002e14140008503034201442ec85d71442197c8e4826d0e8a15842be808301f20f9c1f186051326162c9b781fb0306027c50180ed00c31d7454b40518036046c08c81a126fa00940519045014200bc00b862300d600e40308c7f18f632046388647129a244c1f3805080c3028c01dc025208a1cfa01cc039007601840368ead032206641078b5f02922142036c89d0182221a030cbb71dd24b0c716403b804a41140178503129a097c1c483e707c622744478893040a0d9c1cc85c31ead00e60129045005e140c01c894d04be0f9c1f183670972083c65b8c950326081201ccaeb19be319c6518149041e2142017c039277200e408080610a0a0ff40129045007200bc27f82f108fe047c06292590a5a16bc01d406b804a006c00b850302360e2a034c025002e140c2b0855d0c464522030c3390071015e99880e6808b017c01282b3070228da01dc3cd008900e602b805f007200640af803a80bf005c044403b80ae00ec01c802f00be0bc423884770156006c00b80d701ba4acc034405f816e00e202bc057004a00ec01c80190a0a0004030815f02c63c840e181cf00be0bc423884770be619c420089c300de29ea030c2f100ae00e428284710802009423d831f08ee006c0738019002e00042818fad015a4f8c92083050bd217b42b189c30402011427080331321015e01d8039003200bc012801b00020e8c02b80d905e211ec23b806101322d9c92085e90bda08040b180698002026428284ff0b6e142403480451a22052467d40698002026428284ff0b6e1424585405780720e8c0554047804a319c1518c6118be0e4c447403b807200ec02b858b00720064017801b0196005c00089c300c2080403488b30fc222a423284bf00d6354468d8d2b0c5a0964450806d100e03c434d872d00ea011c111824880eb) (ReplayFast.packedGroup 6 0x19a01fd003006e00fc00a80390092019e033800d005a0ebc02e8aca80cf00341d78b86807f005401b8a9500ce00e403980cb0092180c03b8047041a003457c8a4916be14cc01f40779a322d5c75f814921ca10cc03b82d31d9d019e01b806700fa00b4006805d158d01f60248064806f00e4024807d001a00dc5a98b7b010600f402e8ac8806f00dc00a8b5d00ba01fa01bcb9316ae00545c393b7007a2b340bd824d17320c8c84a803708660c947ee8b9a810700545bc407f971a00f4569407d80d601a429d90d300be0034583403f83d21d447e68fc51f923ef4105820913ee04e40ed8147007d01ee0f4853b00b101ce00a91d3149a01cc5d140798d7619d409a407785ea101c297805f1a31004e2c0801280e701cc0344075801a2dea039c049004642bc00a800d0a761c345c64071807a2b52037c00d160101b60068afe80d700340248b9680d300345ae4067801a2d42032c00d16d101860068af880b31d6c02c8fc480bf07a4509813f1f8901760bd853b0eb62a4c33a813d2511016635d813f026d015e5268b8680ab081c9d74053801a2d4a028c3452149013e0068ac4809b00345974049802a474c2a08a69007300349634005800a00e2023c00d16a901160068b8a808300345d0403f84e61e8a00cc2f1068e006201ec005005d0006000842c807700049d34029800200a201cc00123dd00de00090fe806b00044d1403380024182017c001204100b60008fb680070004001401b889e006a00cc019064100ae2c48016804b05a40a14023963200346b94021881207ac4e786b8803f0d148ae40138002004a00dc5831e310066029831e802f113c78c40138a16425a000c02f004a006c00084ff0046004c1f383eb07c60c7c18690d1002e15b40b184df003e0064010802b10aa1ecc42c804d15ca0ca4571402b804200bc00983eb004600041f38025003643441f180170ada058c26f801f003213fc186831f2822239c3df804d15d1008600f8019005e004c1f5802307ce005c2b6816309be009400d90d1056a2d1200fc017004a006c017801307d643440118553064d0066017801307d6008c1f38001002e15b40b184df004a0f8c27f830d063e212c3b1888a802f0094281802f00260f8c1b3801b07d64344011800107ce0c7c0d280170032137c00f888f109628742b9818102d9007e1c481c08033005c012801b005e004c1f590d10a060f8c1b383e7063e069401b803b03a2057c11a823b0056097c01981d716ea234200bc025003600bc00983eb21a2140c1f1836707ce0c7c0d28037000213fc00b8505003200fc00f814d03a2057c11a823b05ca00ac6158641005a16c466a86df00ce17d200fc025003600bc00983eb21a2069428183e306ce008c1f3831f09be2bac5c78b99003e0e543e14019805e004c1f583e30002205c69c8013804a010401d8021129a006c85f80130032140c01783e506ce0fa40b18039036a3352010c0130082008c01281a50c9600d200cc02f07d213fc2958527039e0162009c0410076008c01783c3004a006c00b85030fb643440d2894d00260064288802107c20d1c1b38037008a00f40fb801f02361f0c3d987b70fa21eb43e58151035e135c156822d0ec23fac808826f0ca209a412587bc803f009400f888f109626345c783951731007e012804d0fda216400f8b4903222d7a022c041004a006c868802f034a00ec4a68013003200841f08001009d008627f831280330694012800102c626443d9885905fe013401e4013804a010400d90d1034a00ec4a680450042058c0d2801709fe004c2938aeb16922dc45af8bb90032064412c815f00be2222009c02f068e2e3c0098aea8077005c32f82c3007500860208025003643440d2894d19aa0094020801b21a206944a68023036a0694017800100421edc1f08067007e30aa022c041004a006c86881a5004600bc00b8001008a137c02483e1007e07540fb811b0cbe2534615816b00ce06643db40458082009400d90d1034a011408d803b01e501160d28025002e197c4a68aeb16922cc45b88b5f177209640c8888926b2049c4424041804600bc012801b002e0004281855d0ac22f9c16085bb22be00ec02281190e8a0d9c81b871f0342159c1f68269038600fc3208047015a17242288a7f09560d4407280b5215207840418427147a0bcc020805101860552028c0491c0e0e547398f0d1c224a2c98440498fb21ed400f8848808301040ea82f70d4e27d2023c02f002e4f8c53f873f008207543538848808b009400b802f0a0615742b08023003613fc1f083e521a240d429584df008a02b49f18379072e0182022c02f07ca008c1f08025003643442818561206a137c27f852b0aba005c5f385c906f2012201dc023002e0cc201cc1a509fe14ac012831f111e225c445884b0a2e153c01c8f77072a3d8a01cc39b07323d4a011c039005e13c4012801b002e000427f8503004600ec1f383eb07c60c3402e8367008a011c22884ab01ce0384015805f03e60a2499a80c926fa07dc1349191056e4b7c2b18050808f0094281802f07c60d9c02283eb00ba13fc00083e7061a0c7c0528017008e15b42b8933d0716250401f8071004a0c7c0324047804a017418f8017034a196c0fb8977004a140c1b3831f034a00dc27f8001061a097c023888f043e449c1078cae808f))) (q (ReplayFast.packedGroup 6 0x2634c8fbd0e46096c24c92310012077200dc53519a9004600f80528013015406a4003800600640048537001a2eca004c00900360c2400180110a6e14ec006801916c5004600880030012003400c875717750046001800d0012006c0018011004e083c0158029005a019c02b906d1fea2eaa016cb5b07a22be2015c0191762015c5b1402780321d5c57840039d2a006c00190e50c4a0e3c2198027168e002402082e3001206dc87284330c4a0e3c939800700a2002c86380231902120c4a54003804e2d1c0048003001601040f484f90eb6013c5098fc50e4a1aec0118157040e011c63b833d22c5009e00181e9168e006c004802d081a009c29d8a2520b617048bf402780121034005802721ca1894219905b0a662ada013c00b005614bc2998026805b000c5a3801b001200c4016853b1426055c7434031868a43943128433071e433429780131d2500b6015852f006a390a015ca1302ae38f2013cc6b1c7a390455b828d212a00fc191400380360bd40018d0c804314ec29b8b628037006c0048021004e003400c8bbb0a6e125402f84f9161a1c3c1b08070804f003410780091dfa1d5c00c8b0f007a2b5c02e8b628043006c15f801b041e00640068b8522ca2d4a00ec3490f19006e730800905ea0074020870d09f2008c4e7840b0036002c01089d106e22fe45e08c050232096424a8038804301047e6878b0eb61b6433a8027006601ac5338d1304b212548b28a1b02de076c31b861080370bd459c8af7003600cc561401d9cc200ac0048b47005a14bc29d80131c8a390c010801d060500b67308b4700120bd427c8031005a464c4e8402d80663432015c02b005a011471f853b09f21bfc02d8bff15260074901405b8a7613e437f919323fd011671a838d00da2fea016c2f5005600b40048e3f0a7600f427c8d0d006307a4205808c805b38d41c6853b142600cc682402b80562ce459e801b158500ae00482f500662ce459e896715ed002600b8e19001200ac00b800d1cf900ae29d801705ea2d0c02e8acf0066017c5814009802e38ec00b900280070024001401b86e214ec27c90bb0dfe0e3c2e29202802f113c00b9073006201146d78045005a019400b844d089e0c8c02280610056016c7098f831f0a277400d405b80b600345cc8531173d016e7e8800d04b62e7a016c0451c9a0184022802b002e113c1918e7b005a37244ed8e768063005c226844f05ea046400192930f1e08dc10d82e105720ac4031805b00620eb4040406783261b1a030c02b089e005c2c186af26de0ff4258811905d9013e3a88fcd1f923ef424080479baa3a3c13c8b4e808b005c022897515761b12022c359008a005c227904505d22aea022c44f002e0c848c6921908fa4a4c3b840399f5e3eec0c58a3e806f44741d88f98805b00b473a85311cf5006e2268f86802f005c00d804f002d006e217893d0641005e023801707623c3400b83b1008e00dc6538c61008a0184662844f0642006c01c8325198230ec4bf8066808b011c00b83b1006e150c011806118e6331412d86c5089a330c4b08fd08073113c226801b06421b14989928f238a486423e924300724e7406c809a806f005c1d880470022002c5a04017802e113c0374017889e005c92891050a0200dc252804505e101be92883bd0d8901ae5fc80331a01019e8f5840f0c150186639801918c1011e015801b089a4b241ac804712c233646328ca11f9a3ef410790df19ad013e36284f72209011e00892c8808b11f425640418a7614dc7234039a4a20d5a01bc1210d8900b629b85331d39006600c802d006e0054006804100562e2a01bc015006e162417c804f0296011c01c8049008a25ac178800d170e45d42278abb094e40e49b793c5063a100c1928b7b12e22e6a022c04f008a01240374037805a012401b804f802a013c01591d280af052c02b404f805a00345ac800d002a01140a58047005a006401c853b009e015e7e887530eb61af403c81692259013e0278023174e2e24029c45322ba4a4c928847d136e00a43c6404f8a76095c35a817b16062e2401e8ace808b01140278057008a00b40248036809f011c0a589f70d6e3ef41e881e9005a00e402486b100a600549c9913f009d014e7ba8f73002a3ea47a84045808a014c02bc015001a00ac5aa405380f6011a027c99f0045011e00a8045005644ba022cba3005b0114035806900ba00340168ad2808b434c03b8067008a052c023804f0a7600540068a1315922de401e8afc809f014c023c01500ce01dc86980470a76017c0068ad323a600f45834047808a052c03b90d3008e0cec027803d00c1011600a90d300ce006403b80570a76017c0228073007a00345824073803244d2033c077009201cc03a801521a6052c024920500ce00f40068b0103d2102c166905322e62e72039c07721a600640248f3b00e6307401e8b951a9205240f4840b059a414c8b98f7880ef01ac02e806880e700547a9406d8a762a4a033c00d1599015e0068b5a807f10cc192836f0d6500de0068b92803301cc01c8049006e01b401f8057002a0be48a5913f08da00649c8841d0806011c0068b79172207ac0338033159501b600a805700d2012401b803f0a76017c526806c80cf05ec1b8905480af00dc00a8a4d225d00fe00a800d00ad00de01b8029007200dc024803f002a) (q (ReplayFast.packedGroup 4 0x6c922803100560ccc19a84b70992093a002c0051801004e009804900523a1c5a38e61066e001400d8d0c8053005c0248e7c802f00a400b403980720052020d1931cc100fe73e8017802e00b2010c0030e1e2594010400b80163ea463c400d801a3e9a01ec00d218900e60068078806f003402c4035801a3eba019c00d0e1900c60069064805f00347e3402b801a416a013c00d1f990086006835e803f00347df401da5a238fa00dc00d0df5006600689a0802b00343ad400f89f2003600a800f0032003400a852f003a006c8e8401d803200341d8802b009239aa00cc00d002a14bc00c801d13ae006e534800b003500760068019003a01241d88e36803b00344f583b100950036006801d0a7638fa00ece73001b003400a4019801e00565a38015009200649da8b28802b008400a8b47003e0ec49de40158a722d1c0139145002a00747ac40278a722d1c00f83b1004d007e8c78535003d00760068b37218200341d88b9f16ee3ea400140079c7e00b4748801d000e00ba00ecb4722be0bd473080311ae600cc00e8042806314d400b8e7d071e0bd40058c7900660ecc1b18d0c805b4754735402b806e14e47b6401d88a6457400e80528053005400b91d2802715040094027802a3db2010c021173e14e45ab401b8036323a00fc5391771) (ReplayFast.packedGroup 3 0x280070002000c00a86bf001200dc0058133004a007a005c0050002001c00180370282075c01a40098002001401c8002800f434c000c001000b01346e6400380060b6c6e1400380d2000671f92c9005a00240008e731ca62d1c001800f0042002c003801100810006729802d0012000412c8e971d7a4b22000c03f002a19d401e8c01000a0002004c0171cfa00347298d730012009a006ce97003639cc00c8e3f1ca635cc0168257005e003474980130039006600d8e731ae600ec7498e3f0032394a00dc023006600b2000cd0d168e2a445478359004e1c8c0008e610816)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42766 : (runProg 6 (evenMask 217) (s42766,get4 s42766 0) p42766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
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
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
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
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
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
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h69 h73 h75 h82 h83 h85 h89 h110 h111 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s42766 := ⟨⟨⟨⟨⟨⟨(R u65 Z22 65),Z4126,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1357 u82 82) u89 89),Z5398,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R Z2135 u73 73),(R (R (R Z6966 u54 54) u83 83) u118 118),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3104,(R Z7528 u82 82),Z3104,Z3104⟩⟩,⟨⟨(R Z405 u68 68),Z4362,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1534 32),(R Z6373 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2292,(R Z7106 u83 83),Z2292,Z2292⟩,⟨Z3393,(R Z7615 u83 83),Z3393,Z3393⟩⟩,⟨⟨(R Z720 u110 110),Z4610,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6756 u68 68),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2515 113),(R (R Z7215 u83 83) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3641,(R Z7699 u89 89),Z3641,Z3641⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5091,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1957,(R Z6844 u68 68),Z1957,Z1957⟩,⟨(R u113 Z2924 113),(R Z7426 u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3862,(R (R Z7811 u54 54) u118 118),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z159,Z4182,Z159,Z159⟩,⟨(R u32 Z1418 32),Z5658,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2176,(R (R Z7017 u54 54) u118 118),Z2176,Z2176⟩,⟨Z3153,(R Z7553 u82 82),Z3153,Z3153⟩⟩,⟨⟨(R u75 Z544 75),Z4426,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1575 32),(R (R Z6549 u54 54) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2319,(R (R (R Z7123 u54 54) u89 89) u118 118),Z2319,Z2319⟩,⟨Z3456,(R (R Z7633 u85 85) u89 89),Z3456,Z3456⟩⟩,⟨⟨Z777,Z4678,Z777,Z777⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R (R Z6794 u68 68) u82 82) u85 85),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2672,(R Z7235 u85 85),Z2672,Z2672⟩,⟨Z3701,(R Z7720 u89 89),Z3701,Z3701⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5146,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2001,(R Z6863 u68 68),Z2001,Z2001⟩,⟨Z2983,Z7451,Z2983,Z2983⟩,Z3881⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4238,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1456 96),(R Z5955 u68 68),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2217,Z7050,Z2217,Z2217⟩,⟨(R (R Z3208 u110 110) u118 118),(R (R Z7574 u83 83) u85 85),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z591,Z4490,Z591,Z591⟩,⟨(R u96 Z1607 96),(R (R Z6717 u68 68) u82 82),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2361 48),Z7149,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3510,(R Z7653 u85 85),Z3510,Z3510⟩⟩,⟨⟨(R u3 Z953 3),Z4761,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1845,(R (R Z6810 u68 68) u83 83),Z1845,Z1845⟩,⟨(R u113 Z2724 113),Z7258,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3756,Z7753,Z3756,Z3756⟩⟩,⟨⟨(R u96 Z1229 96),Z5217,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2029 u111 111),(R Z6888 u83 83),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3009,Z7485,Z3009,Z3009⟩,Z4014⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4298,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1490,(R (R Z6150 u54 54) u118 118),Z1490,Z1490⟩,⟨(R u48 Z2253 48),(R Z7087 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3262 u111 111),(R (R (R Z7592 u54 54) u83 83) u118 118),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4550,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1645 96),(R (R Z6737 u68 68) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2458 48),Z7169,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3578,(R (R (R Z7678 u54 54) u85 85) u118 118),Z3578,Z3578⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5058,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6827 u68 68) u85 85),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2836 u115 115),Z7291,(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3826,(R (R Z7782 u54 54) u118 118),Z3826,Z3826⟩⟩,⟨⟨Z1309,Z5267,Z1309,Z1309⟩,⟨(R u112 Z2067 112),Z6914,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3075,(R (R Z7506 u82 82) u85 85),Z3075,Z3075⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4142,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1362,Z5440,Z1362,Z1362⟩,⟨Z2144,(R (R (R Z6977 u54 54) u85 85) u118 118),Z2144,Z2144⟩,⟨Z3109,(R Z7535 u82 82),Z3109,Z3109⟩⟩,⟨⟨Z475,Z4378,Z475,Z475⟩,⟨(R u96 Z1548 96),(R (R Z6402 u83 83) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2303,(R Z7110 u85 85),Z2303,Z2303⟩,⟨Z3399,(R Z7619 u83 83),Z3399,Z3399⟩⟩,⟨⟨Z738,Z4626,Z738,Z738⟩,⟨Z1759,(R Z6760 u68 68),Z1759,Z1759⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z7220 u83 83),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3660,(R Z7704 u89 89),Z3660,Z3660⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5110,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6849 u68 68),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u113 Z2936 113),(R Z7432 u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3868,Z7819,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z261,Z4198,Z261,Z261⟩,⟨(R u32 Z1425 32),Z5733,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2183 u110 110),Z7025,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3157,(R (R (R Z7560 u54 54) u82 82) u118 118),Z3157,Z3157⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4442,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1579 32),Z6602,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2341,Z7131,Z2341,Z2341⟩,⟨Z3463,(R (R Z7637 u85 85) u89 89),Z3463,Z3463⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4694,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1821,(R (R Z6798 u68 68) u82 82),Z1821,Z1821⟩,⟨(R Z2676 u115 115),(R Z7240 u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3708,(R Z7727 u89 89),Z3708,Z3708⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z5160,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2007,(R (R (R Z6869 u54 54) u68 68) u118 118),Z2007,Z2007⟩,⟨Z2989,Z7455,Z2989,Z2989⟩,Z3885⟩⟩,⟨⟨⟨Z308,Z4254,Z308,Z308⟩,⟨Z1466,(R (R Z5983 u68 68) u85 85),Z1466,Z1466⟩,⟨(R u75 Z2224 75),(R Z7071 u89 89),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3228,(R (R Z7578 u83 83) u89 89),Z3228,Z3228⟩⟩,⟨⟨(R Z617 u68 68),Z4506,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u32 Z1628 32),(R Z6721 u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2402 48),Z7155,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3524,(R Z7660 u85 85),Z3524,Z3524⟩⟩,⟨⟨Z992,Z4779,Z992,Z992⟩,⟨Z1852,(R (R Z6814 u68 68) u83 83),Z1852,Z1852⟩,⟨Z2797,Z7266,Z2797,Z2797⟩,⟨Z3761,(R (R Z7759 u54 54) u118 118),Z3761,Z3761⟩⟩,⟨⟨(R u96 Z1238 96),Z5242,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),Z6893,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3031,(R (R Z7493 u82 82) u83 83),Z3031,Z3031⟩,Z4030⟩⟩,⟨⟨⟨Z375,Z4314,Z375,Z375⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6190 u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),(R Z7092 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7599 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z671,Z4562,Z671,Z671⟩,⟨(R u96 Z1650 96),(R (R (R Z6743 u54 54) u68 68) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2466 48),(R (R Z7203 u82 82) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3595,(R Z7683 u85 85),Z3595,Z3595⟩⟩,⟨⟨Z1044,Z5062,Z1044,Z1044⟩,⟨(R Z1922 u69 69),(R (R Z6831 u68 68) u89 89),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2865,(R (R (R Z7406 u54 54) u82 82) u118 118),Z2865,Z2865⟩,⟨Z3830,(R (R Z7787 u54 54) u118 118),Z3830,Z3830⟩⟩,⟨⟨Z1315,Z5293,Z1315,Z1315⟩,⟨(R u112 Z2074 112),(R (R Z6941 u54 54) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3081,(R (R Z7510 u82 82) u85 85),Z3081,Z3081⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4154,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1378,Z5492,Z1378,Z1378⟩,⟨Z2159,(R Z6989 u89 89),Z2159,Z2159⟩,⟨(R Z3130 u57 57),(R (R (R Z7541 u54 54) u82 82) u118 118),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z498,Z4394,Z498,Z498⟩,⟨(R u96 Z1558 96),(R (R (R Z6431 u54 54) u83 83) u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2310,(R Z7114 u85 85),Z2310,Z2310⟩,⟨Z3434,(R (R (R Z7623 u54 54) u83 83) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R Z746 u11 11),Z4642,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1763,(R (R Z6781 u68 68) u85 85),Z1763,Z1763⟩,⟨Z2628,(R Z7224 u83 83),Z2628,Z2628⟩,⟨Z3670,(R Z7709 u89 89),Z3670,Z3670⟩⟩,⟨⟨Z1160,Z5138,Z1160,Z1160⟩,⟨Z1988,(R Z6853 u68 68),Z1988,Z1988⟩,⟨Z2962,(R Z7436 u89 89),Z2962,Z2962⟩,⟨Z3873,(R (R Z7834 u54 54) u118 118),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z284,Z4212,Z284,Z284⟩,⟨(R u32 Z1432 32),Z5745,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2188 u110 110),(R (R Z7030 u54 54) u118 118),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3180 u54 54),(R Z7565 u82 82),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4458,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1599 96),Z6641,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2345 u110 110) u111 111),Z7139,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3488,(R (R Z7641 u85 85) u89 89),Z3488,Z3488⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4710,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1828,(R (R Z6802 u68 68) u82 82),Z1828,Z1828⟩,⟨(R u49 Z2692 49),(R Z7245 u89 89),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3719,Z7735,Z3719,Z3719⟩⟩,⟨⟨(R u32 Z1209 32),Z5176,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2015,(R Z6873 u68 68),Z2015,Z2015⟩,⟨Z2994,Z7464,Z2994,Z2994⟩,Z3982⟩⟩,⟨⟨⟨Z320,Z4266,Z320,Z320⟩,⟨Z1477,(R Z6026 u68 68),Z1477,Z1477⟩,⟨(R u75 Z2231 75),Z7076,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3235,(R (R Z7582 u83 83) u89 89),Z3235,Z3235⟩⟩,⟨⟨Z628,Z4522,Z628,Z628⟩,⟨(R u32 Z1633 32),(R Z6725 u68 68),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2406 48),Z7160,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3543,(R Z7665 u85 85),Z3543,Z3543⟩⟩,⟨⟨Z997,Z4904,Z997,Z997⟩,⟨(R Z1867 u68 68),(R (R (R Z6818 u68 68) u85 85) u89 89),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2821,Z7277,Z2821,Z2821⟩,⟨Z3765,Z7769,Z3765,Z3765⟩⟩,⟨⟨(R u96 Z1245 96),Z5259,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),Z6899,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3044,(R (R Z7498 u82 82) u83 83),Z3044,Z3044⟩,Z4046⟩⟩,⟨⟨⟨Z382,Z4330,Z382,Z382⟩,⟨(R u32 Z1520 32),Z6209,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2274 112),(R Z7098 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7605 u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z694,Z4578,Z694,Z694⟩,⟨(R u96 Z1658 96),(R Z6747 u68 68),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2481 112),(R Z7207 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3616,(R Z7688 u89 89),Z3616,Z3616⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5066,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1931,(R (R Z6835 u68 68) u89 89),Z1931,Z1931⟩,⟨Z2876,(R Z7416 u83 83),Z2876,Z2876⟩,⟨Z3847,Z7796,Z3847,Z3847⟩⟩,⟨⟨Z1327,Z5305,Z1327,Z1327⟩,⟨Z2084,(R Z6953 u82 82),Z2084,Z2084⟩,⟨Z3088,(R (R Z7515 u82 82) u89 89),Z3088,Z3088⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u3 Z149 3),Z4170,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨(R u75 Z1405 75),Z5540,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2166,Z6999,Z2166,Z2166⟩,⟨Z3135,(R (R (R Z7547 u54 54) u82 82) u118 118),Z3135,Z3135⟩⟩,⟨⟨(R Z507 u73 73),Z4410,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1570,(R Z6509 u89 89),Z1570,Z1570⟩,⟨Z2314,(R Z7119 u89 89),Z2314,Z2314⟩,⟨Z3446,(R Z7627 u83 83),Z3446,Z3446⟩⟩,⟨⟨(R u75 Z761 75),Z4658,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R (R Z6788 u54 54) u68 68) u118 118),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2648,(R Z7230 u85 85),Z2648,Z2648⟩,⟨Z3680,(R Z7715 u89 89),Z3680,Z3680⟩⟩,⟨⟨Z1172,Z5142,Z1172,Z1172⟩,⟨Z1993,(R Z6859 u68 68),Z1993,Z1993⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7440 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3877,(R (R Z7845 u54 54) u118 118),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z293,Z4226,Z293,Z293⟩,⟨(R u96 Z1446 96),Z5800,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2206,Z7044,Z2206,Z2206⟩,⟨Z3191,(R (R Z7570 u83 83) u85 85),Z3191,Z3191⟩⟩,⟨⟨(R Z586 u11 11),Z4474,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u96 Z1603 96),Z6703,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2351 48),Z7145,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3495,(R Z7648 u85 85),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4726,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1837,(R (R (R Z6806 u68 68) u83 83) u85 85),Z1837,Z1837⟩,⟨(R u49 Z2699 49),(R (R Z7252 u54 54) u118 118),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3733,Z7741,Z3733,Z3733⟩⟩,⟨⟨(R u32 Z1216 32),Z5186,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2024 u111 111),(R Z6880 u68 68),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2998,Z7473,Z2998,Z2998⟩,Z3998⟩⟩,⟨⟨⟨Z346,Z4282,Z346,Z346⟩,⟨Z1484,(R Z6115 u82 82),Z1484,Z1484⟩,⟨(R u48 Z2243 48),(R (R Z7082 u82 82) u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3255,(R (R Z7586 u83 83) u89 89),Z3255,Z3255⟩⟩,⟨⟨Z648,Z4536,Z648,Z648⟩,⟨(R u32 Z1639 32),(R Z6733 u68 68),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2410 48),(R (R Z7165 u54 54) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3561,(R (R (R Z7673 u54 54) u85 85) u118 118),Z3561,Z3561⟩⟩,⟨⟨Z1011,Z4932,Z1011,Z1011⟩,⟨Z1871,(R (R Z6822 u68 68) u85 85),Z1871,Z1871⟩,⟨Z2828,(R (R Z7284 u54 54) u118 118),Z2828,Z2828⟩,⟨Z3773,Z7775,Z3773,Z3773⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5263,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),(R Z6906 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3051 u115 115),(R (R Z7502 u82 82) u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4062⟩⟩,⟨⟨⟨(R Z400 u68 68),Z4346,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u32 Z1530 32),Z6315,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2281 112),(R (R (R Z7102 u54 54) u83 83) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3335,(R Z7610 u83 83),Z3335,Z3335⟩⟩,⟨⟨Z703,Z4594,Z703,Z703⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6752 u68 68) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7211 u82 82),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3620,(R Z7694 u89 89),Z3620,Z3620⟩⟩,⟨⟨Z1100,Z5070,Z1100,Z1100⟩,⟨(R Z1948 u54 54),(R Z6839 u68 68),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2890 u118 118),(R Z7422 u83 83),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3858,Z7806,Z3858,Z3858⟩⟩,⟨⟨Z1349,Z5374,Z1349,Z1349⟩,⟨Z2110,(R (R Z6959 u83 83) u85 85),Z2110,Z2110⟩,⟨Z3099,(R (R Z7521 u82 82) u89 89),Z3099,Z3099⟩,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4130,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,⟨(R (R Z1358 u82 82) u89 89),Z5416,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2136,(R Z6969 u83 83),Z2136,Z2136⟩,⟨Z3105,(R Z7529 u82 82),Z3105,Z3105⟩⟩,⟨⟨Z459,Z4366,Z459,Z459⟩,⟨(R u32 Z1535 32),(R Z6377 u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2295,(R (R Z7107 u85 85) u89 89),Z2295,Z2295⟩,⟨Z3394,(R Z7616 u83 83),Z3394,Z3394⟩⟩,⟨⟨(R Z721 u110 110),Z4614,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6757 u68 68),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2517 113),(R (R Z7216 u83 83) u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3644,(R Z7701 u89 89),Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5097,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1963,(R Z6846 u68 68),Z1963,Z1963⟩,⟨(R u113 Z2927 113),(R Z7427 u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3863,Z7813,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z160,Z4186,Z160,Z160⟩,⟨(R u32 Z1419 32),Z5712,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2177,(R (R Z7022 u54 54) u118 118),Z2177,Z2177⟩,⟨Z3154,(R Z7554 u82 82),Z3154,Z3154⟩⟩,⟨⟨(R u75 Z545 75),Z4430,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1576 32),Z6557,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2338,(R Z7124 u89 89),Z2338,Z2338⟩,⟨Z3458,(R (R Z7634 u85 85) u89 89),Z3458,Z3458⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4682,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R (R Z6795 u68 68) u82 82) u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2673,(R Z7237 u85 85),Z2673,Z2673⟩,⟨Z3703,(R Z7721 u89 89),Z3703,Z3703⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5147,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2002,(R (R (R Z6864 u54 54) u68 68) u118 118),Z2002,Z2002⟩,⟨Z2984,Z7452,Z2984,Z2984⟩,Z3882⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4242,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1457 96),(R (R Z5973 u68 68) u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2218,(R Z7068 u82 82),Z2218,Z2218⟩,⟨(R (R Z3210 u110 110) u118 118),(R (R Z7575 u83 83) u85 85),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨(R u75 Z594 75),Z4494,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u96 Z1608 96),(R (R Z6718 u68 68) u83 83),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2362 48),Z7150,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3515,(R (R (R Z7655 u54 54) u85 85) u118 118),Z3515,Z3515⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4763,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1846,(R (R Z6811 u68 68) u83 83),Z1846,Z1846⟩,⟨Z2787,Z7261,Z2787,Z2787⟩,⟨Z3758,(R (R Z7754 u54 54) u118 118),Z3758,Z3758⟩⟩,⟨⟨(R u96 Z1232 96),Z5224,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2030,(R Z6889 u85 85),Z2030,Z2030⟩,⟨Z3018,(R (R (R Z7489 u82 82) u83 83) u85 85),Z3018,Z3018⟩,Z4018⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4302,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1502,Z6155,Z1502,Z1502⟩,⟨(R u48 Z2254 48),(R Z7089 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7593 u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z667 u73 73),Z4554,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1646 96),(R Z6738 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2459 48),(R Z7191 u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3579,(R (R (R Z7679 u54 54) u85 85) u118 118),Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u83 83),Z5059,(R (R (R Z1038 u68 68) u82 82) u83 83),(R (R (R Z1038 u68 68) u82 82) u83 83)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6828 u68 68) u85 85),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2839 u115 115),(R (R Z7400 u82 82) u89 89),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3827,Z7783,Z3827,Z3827⟩⟩,⟨⟨Z1312,Z5272,Z1312,Z1312⟩,⟨(R u112 Z2070 112),(R Z6932 u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3077,(R (R (R (R Z7507 u54 54) u82 82) u85 85) u118 118),Z3077,Z3077⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4146,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1371,Z5441,Z1371,Z1371⟩,⟨Z2145,(R Z6978 u85 85),Z2145,Z2145⟩,⟨Z3114,(R Z7536 u82 82),Z3114,Z3114⟩⟩,⟨⟨Z478,Z4382,Z478,Z478⟩,⟨(R u96 Z1549 96),(R Z6422 u83 83),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2304,(R Z7111 u85 85),Z2304,Z2304⟩,⟨Z3418,(R Z7620 u83 83),Z3418,Z3418⟩⟩,⟨⟨Z739,Z4630,Z739,Z739⟩,⟨Z1760,(R Z6761 u68 68),Z1760,Z1760⟩,⟨(R u113 Z2550 113),(R Z7221 u83 83),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3661,(R Z7705 u89 89),Z3661,Z3661⟩⟩,⟨⟨Z1148,Z5116,Z1148,Z1148⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6850 u68 68),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2946,(R Z7433 u85 85),Z2946,Z2946⟩,⟨Z3869,Z7820,Z3869,Z3869⟩⟩⟩,⟨⟨⟨Z262,Z4202,Z262,Z262⟩,⟨(R u32 Z1426 32),Z5738,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2184 u110 110),(R (R Z7027 u54 54) u118 118),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3158,(R Z7561 u82 82),Z3158,Z3158⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4446,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1580 32),Z6606,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z7132 u54 54) u118 118),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3464,(R (R (R (R Z7638 u54 54) u85 85) u89 89) u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4698,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1822,(R (R Z6799 u68 68) u82 82),Z1822,Z1822⟩,⟨(R Z2677 u115 115),(R Z7241 u89 89),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3710,(R Z7728 u89 89),Z3710,Z3710⟩⟩,⟨⟨Z1201,Z5163,Z1201,Z1201⟩,⟨Z2009,(R Z6870 u68 68),Z2009,Z2009⟩,⟨Z2990,Z7459,Z2990,Z2990⟩,Z3886⟩⟩,⟨⟨⟨Z309,Z4258,Z309,Z309⟩,⟨Z1473,(R Z6005 u68 68),Z1473,Z1473⟩,⟨(R u75 Z2225 75),Z7073,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3232,(R (R Z7579 u83 83) u89 89),Z3232,Z3232⟩⟩,⟨⟨Z618,Z4510,Z618,Z618⟩,⟨(R u32 Z1629 32),(R Z6722 u68 68),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2403 48),Z7157,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3525,(R (R (R Z7662 u54 54) u85 85) u118 118),Z3525,Z3525⟩⟩,⟨⟨Z993,Z4804,Z993,Z993⟩,⟨Z1856,(R (R Z6815 u68 68) u83 83),Z1856,Z1856⟩,⟨Z2803,(R (R Z7273 u54 54) u118 118),Z2803,Z2803⟩,⟨Z3762,(R (R Z7760 u54 54) u118 118),Z3762,Z3762⟩⟩,⟨⟨(R u96 Z1241 96),Z5247,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),(R (R Z6896 u54 54) u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3032,(R (R Z7495 u82 82) u83 83),Z3032,Z3032⟩,Z4034⟩⟩,⟨⟨⟨Z377,Z4318,Z377,Z377⟩,⟨(R (R Z1517 u85 85) u89 89),Z6193,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2261 48),(R (R Z7095 u83 83) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7600 u54 54) u83 83) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z676,Z4566,Z676,Z676⟩,⟨(R u96 Z1652 96),(R Z6744 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2467 48),(R (R Z7204 u82 82) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3613,(R Z7684 u85 85),Z3613,Z3613⟩⟩,⟨⟨Z1046,Z5063,Z1046,Z1046⟩,⟨(R Z1923 u69 69),(R (R Z6832 u68 68) u89 89),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2866 u54 54),(R Z7410 u82 82),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3831,(R (R Z7789 u54 54) u118 118),Z3831,Z3831⟩⟩,⟨⟨Z1316,Z5298,Z1316,Z1316⟩,⟨(R u112 Z2076 112),Z6945,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3082,(R (R Z7511 u82 82) u85 85),Z3082,Z3082⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4158,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R Z1383 u11 11),Z5501,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2162,(R Z6990 u89 89),Z2162,Z2162⟩,⟨(R Z3131 u57 57),(R Z7544 u82 82),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z501,Z4398,Z501,Z501⟩,⟨(R u96 Z1559 96),(R (R (R Z6432 u54 54) u83 83) u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2311,(R Z7115 u85 85),Z2311,Z2311⟩,⟨Z3436,(R (R (R Z7624 u54 54) u83 83) u118 118),Z3436,Z3436⟩⟩,⟨⟨(R Z747 u11 11),Z4646,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1765,(R (R Z6782 u68 68) u89 89),Z1765,Z1765⟩,⟨Z2645,(R Z7226 u83 83),Z2645,Z2645⟩,⟨Z3671,(R Z7711 u89 89),Z3671,Z3671⟩⟩,⟨⟨Z1161,Z5139,Z1161,Z1161⟩,⟨Z1989,(R Z6856 u68 68),Z1989,Z1989⟩,⟨Z2965,(R Z7437 u89 89),Z2965,Z2965⟩,⟨Z3874,(R (R Z7835 u54 54) u118 118),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z287,Z4214,Z287,Z287⟩,⟨(R u96 Z1440 96),Z5746,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2189,Z7032,Z2189,Z2189⟩,⟨Z3181,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3181,Z3181⟩⟩,⟨⟨Z565,Z4462,Z565,Z565⟩,⟨(R u96 Z1600 96),Z6665,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2346 u110 110),(R (R Z7140 u54 54) u118 118),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3489,(R Z7644 u85 85),Z3489,Z3489⟩⟩,⟨⟨Z894,Z4714,Z894,Z894⟩,⟨Z1831,(R (R Z6803 u68 68) u82 82),Z1831,Z1831⟩,⟨(R u49 Z2693 49),(R Z7247 u89 89),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3721,(R (R Z7736 u54 54) u118 118),Z3721,Z3721⟩⟩,⟨⟨(R u32 Z1210 32),Z5183,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2016,(R (R (R Z6877 u54 54) u68 68) u118 118),Z2016,Z2016⟩,⟨Z2995,Z7466,Z2995,Z2995⟩,Z3986⟩⟩,⟨⟨⟨Z334,Z4270,Z334,Z334⟩,⟨Z1478,Z6035,Z1478,Z1478⟩,⟨(R u75 Z2235 75),Z7078,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3236,(R (R (R (R Z7583 u54 54) u83 83) u89 89) u118 118),Z3236,Z3236⟩⟩,⟨⟨Z634,Z4526,Z634,Z634⟩,⟨(R u32 Z1634 32),(R (R (R Z6726 u54 54) u68 68) u118 118),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2407 48),Z7161,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3553,(R Z7666 u85 85),Z3553,Z3553⟩⟩,⟨⟨Z999,Z4910,Z999,Z999⟩,⟨(R Z1868 u68 68),(R (R Z6819 u68 68) u85 85),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2822,Z7279,Z2822,Z2822⟩,⟨Z3767,Z7770,Z3767,Z3767⟩⟩,⟨⟨(R u96 Z1247 96),Z5260,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),(R Z6903 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3046 u115 115),(R (R Z7499 u82 82) u83 83),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4050⟩⟩,⟨⟨⟨Z383,Z4334,Z383,Z383⟩,⟨(R u32 Z1521 32),(R (R Z6214 u54 54) u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2275 112),(R Z7099 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3322,(R (R (R Z7607 u54 54) u83 83) u118 118),Z3322,Z3322⟩⟩,⟨⟨Z695,Z4582,Z695,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6749 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2483 112),(R Z7208 u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3617,(R Z7689 u89 89),Z3617,Z3617⟩⟩,⟨⟨Z1095,Z5067,Z1095,Z1095⟩,⟨Z1937,(R (R Z6836 u68 68) u89 89),Z1937,Z1937⟩,⟨Z2885,(R (R (R Z7418 u54 54) u83 83) u118 118),Z2885,Z2885⟩,⟨Z3852,Z7799,Z3852,Z3852⟩⟩,⟨⟨Z1328,Z5306,Z1328,Z1328⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z6954 u54 54) u82 82) u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3092,(R (R Z7516 u82 82) u89 89),Z3092,Z3092⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),Z4172,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5541,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2170,(R (R Z7004 u54 54) u118 118),Z2170,Z2170⟩,⟨Z3141,(R Z7549 u82 82),Z3141,Z3141⟩⟩,⟨⟨(R Z508 u73 73),Z4414,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1572,(R (R (R Z6514 u54 54) u89 89) u118 118),Z1572,Z1572⟩,⟨Z2315,(R Z7120 u89 89),Z2315,Z2315⟩,⟨Z3451,(R Z7628 u83 83),Z3451,Z3451⟩⟩,⟨⟨(R u75 Z762 75),Z4662,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1796,(R Z6791 u68 68),Z1796,Z1796⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7231 u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3684,(R Z7717 u89 89),Z3684,Z3684⟩⟩,⟨⟨Z1173,Z5143,Z1173,Z1173⟩,⟨Z1996,(R Z6860 u68 68),Z1996,Z1996⟩,⟨Z2973,(R Z7441 u89 89),Z2973,Z2973⟩,⟨Z3878,Z7850,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4230,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1450 96),Z5883,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2212 u11 11),Z7045,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R (R Z3205 u110 110) u118 118),(R (R Z7571 u83 83) u85 85),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨(R Z587 u11 11),Z4478,(R Z587 u11 11),(R Z587 u11 11)⟩,⟨(R u96 Z1604 96),Z6710,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2352 48),Z7146,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3496,(R Z7649 u85 85),Z3496,Z3496⟩⟩,⟨⟨Z941,Z4730,Z941,Z941⟩,⟨Z1840,(R (R (R Z6807 u68 68) u83 83) u89 89),Z1840,Z1840⟩,⟨(R u49 Z2700 49),Z7253,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3735,Z7742,Z3735,Z3735⟩⟩,⟨⟨(R u32 Z1218 32),Z5197,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2025 u111 111),(R Z6883 u68 68),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2999,(R (R Z7480 u54 54) u118 118),Z2999,Z2999⟩,Z4002⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4286,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1485,(R Z6127 u89 89),Z1485,Z1485⟩,⟨(R u48 Z2247 48),(R (R Z7083 u82 82) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3258 u111 111),(R (R Z7587 u83 83) u89 89),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z654,Z4538,Z654,Z654⟩,⟨(R u32 Z1642 32),(R (R Z6734 u68 68) u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),(R (R Z7166 u54 54) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3563,(R Z7674 u85 85),Z3563,Z3563⟩⟩,⟨⟨Z1014,Z4945,Z1014,Z1014⟩,⟨Z1873,(R (R Z6823 u68 68) u85 85),Z1873,Z1873⟩,⟨Z2833,(R (R Z7285 u54 54) u118 118),Z2833,Z2833⟩,⟨Z3774,Z7778,Z3774,Z3774⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5264,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),Z6907,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3052,(R (R Z7503 u82 82) u85 85),Z3052,Z3052⟩,Z4064⟩⟩,⟨⟨⟨(R Z401 u68 68),Z4350,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u32 Z1531 32),(R (R Z6330 u54 54) u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2285 112),(R Z7103 u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3337,(R Z7611 u83 83),Z3337,Z3337⟩⟩,⟨⟨Z705,Z4598,Z705,Z705⟩,⟨Z1712,(R (R Z6753 u68 68) u89 89),Z1712,Z1712⟩,⟨(R u113 Z2507 113),(R Z7212 u82 82),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3632,(R Z7695 u89 89),Z3632,Z3632⟩⟩,⟨⟨Z1101,Z5071,Z1101,Z1101⟩,⟨(R Z1950 u54 54),(R Z6840 u68 68),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2891,(R (R Z7423 u85 85) u89 89),Z2891,Z2891⟩,⟨Z3859,(R (R Z7808 u54 54) u118 118),Z3859,Z3859⟩⟩,⟨⟨Z1352,Z5379,Z1352,Z1352⟩,⟨(R Z2131 u73 73),(R Z6961 u83 83),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3100,(R Z7524 u82 82),Z3100,Z3100⟩,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z66 65),Z4134,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1359 u82 82),Z5432,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2138,(R Z6970 u83 83),Z2138,Z2138⟩,⟨Z3107,(R Z7533 u82 82),Z3107,Z3107⟩⟩,⟨⟨Z471,Z4370,Z471,Z471⟩,⟨(R u96 Z1546 96),(R (R (R Z6381 u54 54) u82 82) u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2301,(R Z7108 u85 85),Z2301,Z2301⟩,⟨Z3395,(R Z7617 u83 83),Z3395,Z3395⟩⟩,⟨⟨(R Z723 u110 110),Z4618,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6758 u68 68),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2519 113),(R Z7217 u83 83),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3654,(R Z7702 u89 89),Z3654,Z3654⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5100,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6847 u68 68),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u113 Z2930 113),(R (R (R Z7429 u54 54) u85 85) u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3864,Z7815,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z161,Z4190,Z161,Z161⟩,⟨(R u32 Z1420 32),Z5720,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2178,Z7023,Z2178,Z2178⟩,⟨Z3155,(R Z7555 u82 82),Z3155,Z3155⟩⟩,⟨⟨(R u75 Z548 75),Z4434,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1577 32),Z6574,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2339,(R Z7125 u89 89),Z2339,Z2339⟩,⟨Z3460,(R (R Z7635 u85 85) u89 89),Z3460,Z3460⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4686,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,(R (R Z6796 u68 68) u82 82),Z1818,Z1818⟩,⟨Z2674,(R Z7238 u89 89),Z2674,Z2674⟩,⟨Z3704,(R (R (R Z7724 u54 54) u89 89) u118 118),Z3704,Z3704⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z5152,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2004,(R Z6866 u68 68),Z2004,Z2004⟩,⟨Z2985,Z7453,Z2985,Z2985⟩,Z3883⟩⟩,⟨⟨⟨Z300,Z4246,Z300,Z300⟩,⟨(R u96 Z1458 96),(R (R Z5977 u68 68) u83 83),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2219 75),(R Z7069 u83 83),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3211,(R (R Z7576 u83 83) u85 85),Z3211,Z3211⟩⟩,⟨⟨(R u75 Z595 75),Z4498,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨Z1624,(R (R Z6719 u68 68) u85 85),Z1624,Z1624⟩,⟨(R u48 Z2363 48),Z7151,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3521,(R Z7658 u85 85),Z3521,Z3521⟩⟩,⟨⟨Z989,Z4768,Z989,Z989⟩,⟨Z1847,(R (R Z6812 u68 68) u83 83),Z1847,Z1847⟩,⟨Z2795,Z7262,Z2795,Z2795⟩,⟨Z3759,Z7755,Z3759,Z3759⟩⟩,⟨⟨(R u96 Z1235 96),Z5230,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),(R Z6890 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z7490 u82 82) u83 83) u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4022⟩⟩,⟨⟨⟨Z353,Z4306,Z353,Z353⟩,⟨Z1508,Z6159,Z1508,Z1508⟩,⟨(R u48 Z2255 48),(R (R (R Z7090 u54 54) u82 82) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7594 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4556,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1648 96),(R Z6739 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2460 48),Z7199,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3589,(R (R (R Z7681 u54 54) u85 85) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u83 83),Z5060,(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R (R Z1039 u68 68) u82 82) u83 83)⟩,⟨Z1899,(R (R Z6829 u68 68) u89 89),Z1899,Z1899⟩,⟨Z2840,(R Z7403 u82 82),Z2840,Z2840⟩,⟨Z3828,Z7784,Z3828,Z3828⟩⟩,⟨⟨Z1313,Z5280,Z1313,Z1313⟩,⟨(R u112 Z2071 112),(R Z6934 u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3078,(R (R Z7508 u82 82) u85 85),Z3078,Z3078⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4148,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1373,Z5459,Z1373,Z1373⟩,⟨Z2146,(R Z6981 u85 85),Z2146,Z2146⟩,⟨Z3115,(R Z7537 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4386,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1556 96),(R Z6425 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2305,(R Z7112 u85 85),Z2305,Z2305⟩,⟨Z3432,(R Z7621 u83 83),Z3432,Z3432⟩⟩,⟨⟨Z740,Z4634,Z740,Z740⟩,⟨Z1761,(R Z6762 u68 68),Z1761,Z1761⟩,⟨(R u113 Z2551 113),(R (R (R Z7222 u54 54) u83 83) u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3665,(R (R (R Z7707 u54 54) u89 89) u118 118),Z3665,Z3665⟩⟩,⟨⟨Z1149,Z5122,Z1149,Z1149⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R (R Z6851 u54 54) u68 68) u118 118),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2958,(R Z7434 u89 89),Z2958,Z2958⟩,⟨Z3870,Z7832,Z3870,Z3870⟩⟩⟩,⟨⟨⟨Z263,Z4206,Z263,Z263⟩,⟨(R u32 Z1430 32),Z5743,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2185 u110 110),(R (R Z7028 u54 54) u118 118),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3165,(R Z7562 u82 82),Z3165,Z3165⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4450,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1581 32),(R (R Z6610 u54 54) u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2343 u110 110) u111 111),Z7133,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3465,(R (R Z7639 u85 85) u89 89),Z3465,Z3465⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4702,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1826,(R (R Z6800 u68 68) u82 82),Z1826,Z1826⟩,⟨(R Z2678 u115 115),(R Z7242 u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3716,(R Z7730 u89 89),Z3716,Z3716⟩⟩,⟨⟨(R u32 Z1203 32),Z5167,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2010,(R Z6871 u68 68),Z2010,Z2010⟩,⟨Z2991,Z7460,Z2991,Z2991⟩,Z3974⟩⟩,⟨⟨⟨Z310,Z4260,Z310,Z310⟩,⟨Z1474,(R (R (R Z6012 u54 54) u68 68) u118 118),Z1474,Z1474⟩,⟨Z2229,Z7074,Z2229,Z2229⟩,⟨Z3233,(R (R Z7580 u83 83) u89 89),Z3233,Z3233⟩⟩,⟨⟨Z621,Z4514,Z621,Z621⟩,⟨(R u32 Z1630 32),(R Z6723 u68 68),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2404 48),(R (R Z7158 u54 54) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3536,(R Z7663 u85 85),Z3536,Z3536⟩⟩,⟨⟨Z995,Z4854,Z995,Z995⟩,⟨Z1858,(R (R Z6816 u68 68) u83 83),Z1858,Z1858⟩,⟨Z2807,Z7274,Z2807,Z2807⟩,⟨Z3763,(R (R Z7762 u54 54) u118 118),Z3763,Z3763⟩⟩,⟨⟨(R u96 Z1242 96),Z5253,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),Z6897,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3035,(R (R (R (R Z7496 u54 54) u82 82) u83 83) u118 118),Z3035,Z3035⟩,Z4038⟩⟩,⟨⟨⟨Z378,Z4322,Z378,Z378⟩,⟨(R (R Z1518 u85 85) u89 89),Z6202,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z7096 u83 83) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7601 u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z678,Z4570,Z678,Z678⟩,⟨(R u96 Z1653 96),(R Z6745 u68 68),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2469 48),(R Z7205 u82 82),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3614,(R Z7685 u85 85),Z3614,Z3614⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5064,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1924,(R (R Z6833 u68 68) u89 89),Z1924,Z1924⟩,⟨Z2872,(R (R Z7412 u83 83) u89 89),Z2872,Z2872⟩,⟨Z3832,(R (R Z7790 u54 54) u118 118),Z3832,Z3832⟩⟩,⟨⟨Z1317,Z5303,Z1317,Z1317⟩,⟨Z2079,(R (R Z6946 u82 82) u83 83),Z2079,Z2079⟩,⟨Z3086,(R (R Z7513 u82 82) u89 89),Z3086,Z3086⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4162,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R Z1385 u11 11),Z5506,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2164,(R Z6991 u89 89),Z2164,Z2164⟩,⟨Z3133,(R Z7545 u82 82),Z3133,Z3133⟩⟩,⟨⟨Z504,Z4402,Z504,Z504⟩,⟨(R u96 Z1560 96),(R (R (R Z6473 u54 54) u85 85) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2312,(R Z7116 u85 85),Z2312,Z2312⟩,⟨Z3437,(R (R (R Z7625 u54 54) u83 83) u118 118),Z3437,Z3437⟩⟩,⟨⟨Z748,Z4650,Z748,Z748⟩,⟨Z1770,(R Z6784 u68 68),Z1770,Z1770⟩,⟨Z2646,(R (R Z7227 u85 85) u89 89),Z2646,Z2646⟩,⟨Z3672,(R (R (R Z7713 u54 54) u89 89) u118 118),Z3672,Z3672⟩⟩,⟨⟨Z1164,Z5140,Z1164,Z1164⟩,⟨Z1990,(R Z6857 u68 68),Z1990,Z1990⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7438 u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3875,Z7837,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z288,Z4218,Z288,Z288⟩,⟨(R u96 Z1444 96),Z5764,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2191,Z7034,Z2191,Z2191⟩,⟨(R Z3182 u54 54),(R (R Z7568 u83 83) u85 85),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z579,Z4466,Z579,Z579⟩,⟨(R u96 Z1601 96),(R (R Z6682 u54 54) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2349 48),Z7141,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3491,(R Z7645 u85 85),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4718,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1833,(R (R Z6804 u68 68) u82 82),Z1833,Z1833⟩,⟨(R u49 Z2694 49),Z7248,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3722,Z7737,Z3722,Z3722⟩⟩,⟨⟨(R u32 Z1212 32),Z5184,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2019,(R Z6878 u68 68),Z2019,Z2019⟩,⟨Z2996,Z7467,Z2996,Z2996⟩,Z3990⟩⟩,⟨⟨⟨Z335,Z4274,Z335,Z335⟩,⟨Z1482,(R (R Z6081 u54 54) u118 118),Z1482,Z1482⟩,⟨(R Z2236 u111 111),Z7080,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3248,(R (R Z7584 u83 83) u89 89),Z3248,Z3248⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4530,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1636 32),(R Z6729 u68 68),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2408 48),(R (R Z7163 u54 54) u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3559,(R Z7670 u85 85),Z3559,Z3559⟩⟩,⟨⟨Z1001,Z4916,Z1001,Z1001⟩,⟨(R Z1869 u68 68),(R (R Z6820 u68 68) u85 85),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2823,Z7280,Z2823,Z2823⟩,⟨Z3769,(R (R Z7771 u54 54) u118 118),Z3769,Z3769⟩⟩,⟨⟨Z1250,Z5261,Z1250,Z1250⟩,⟨(R u48 Z2048 48),(R Z6904 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3047 u115 115),(R (R Z7500 u82 82) u83 83),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4054⟩⟩,⟨⟨⟨Z389,Z4338,Z389,Z389⟩,⟨(R u32 Z1522 32),Z6221,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),(R Z7100 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3328,(R Z7608 u83 83),Z3328,Z3328⟩⟩,⟨⟨Z697,Z4586,Z697,Z697⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6750 u68 68) u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2485 112),(R Z7209 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3618,(R Z7691 u89 89),Z3618,Z3618⟩⟩,⟨⟨Z1096,Z5068,Z1096,Z1096⟩,⟨Z1942,(R (R Z6837 u68 68) u89 89),Z1942,Z1942⟩,⟨(R Z2887 u118 118),(R Z7419 u83 83),(R Z2887 u118 118),(R Z2887 u118 118)⟩,⟨Z3854,Z7801,Z3854,Z3854⟩⟩,⟨⟨Z1330,Z5316,Z1330,Z1330⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6956 u82 82),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3093,(R (R (R (R Z7517 u54 54) u82 82) u89 89) u118 118),Z3093,Z3093⟩,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u3 Z151 3),Z4174,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨Z1413,Z5603,Z1413,Z1413⟩,⟨Z2171,Z7010,Z2171,Z2171⟩,⟨Z3147,(R Z7551 u82 82),Z3147,Z3147⟩⟩,⟨⟨(R Z509 u73 73),Z4418,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u32 Z1573 32),(R Z6525 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2316,(R Z7121 u89 89),Z2316,Z2316⟩,⟨Z3452,(R Z7629 u83 83),Z3452,Z3452⟩⟩,⟨⟨(R u75 Z767 75),Z4666,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R Z1812 u115 115),(R Z6792 u68 68),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2665,(R (R (R Z7233 u54 54) u85 85) u118 118),Z2665,Z2665⟩,⟨Z3688,(R (R (R Z7718 u54 54) u89 89) u118 118),Z3688,Z3688⟩⟩,⟨⟨Z1184,Z5144,Z1184,Z1184⟩,⟨Z1998,(R Z6861 u68 68),Z1998,Z1998⟩,⟨Z2978,Z7445,Z2978,Z2978⟩,⟨Z3879,Z7851,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4234,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1451 96),Z5887,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2213 u11 11),Z7046,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R Z3206 u118 118),(R (R Z7572 u83 83) u85 85),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z588 u11 11),Z4482,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1605 96),(R Z6713 u68 68),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2359 48),(R (R Z7147 u54 54) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3500,(R Z7651 u85 85),Z3500,Z3500⟩⟩,⟨⟨(R u3 Z942 3),Z4751,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1843,(R (R Z6808 u68 68) u83 83),Z1843,Z1843⟩,⟨(R u113 Z2718 113),Z7254,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3737,Z7747,Z3737,Z3737⟩⟩,⟨⟨(R u32 Z1219 32),Z5203,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2027 u111 111),Z6886,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z3005,(R (R Z7482 u54 54) u118 118),Z3005,Z3005⟩,Z4006⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4290,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1486,Z6143,Z1486,Z1486⟩,⟨(R u48 Z2248 48),(R (R Z7084 u82 82) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3260 u111 111),(R Z7590 u83 83),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z660,Z4542,Z660,Z660⟩,⟨(R u96 Z1643 96),(R (R Z6735 u68 68) u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2456 48),Z7167,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3564,(R Z7675 u85 85),Z3564,Z3564⟩⟩,⟨⟨Z1015,Z5007,Z1015,Z1015⟩,⟨(R Z1892 u33 33),(R (R (R (R Z6824 u54 54) u68 68) u85 85) u118 118),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R Z2834 u115 115),Z7287,(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3794,Z7780,Z3794,Z3794⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5265,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),(R (R Z6912 u54 54) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3054,(R (R Z7504 u82 82) u85 85),Z3054,Z3054⟩,Z4066⟩⟩,⟨⟨⟨Z403,Z4354,Z403,Z403⟩,⟨(R u32 Z1532 32),(R (R Z6349 u82 82) u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2286 112),(R Z7104 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3339,(R (R (R Z7613 u54 54) u83 83) u118 118),Z3339,Z3339⟩⟩,⟨⟨Z714,Z4602,Z714,Z714⟩,⟨Z1723,(R Z6754 u68 68),Z1723,Z1723⟩,⟨(R u113 Z2508 113),(R Z7213 u82 82),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3637,(R Z7696 u89 89),Z3637,Z3637⟩⟩,⟨⟨Z1112,Z5072,Z1112,Z1112⟩,⟨Z1951,(R Z6842 u68 68),Z1951,Z1951⟩,⟨(R Z2892 u118 118),(R Z7424 u85 85),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3860,(R (R Z7809 u54 54) u118 118),Z3860,Z3860⟩⟩,⟨⟨(R (R Z1354 u82 82) u89 89),Z5383,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R Z2133 u73 73),(R Z6962 u83 83),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3101,(R Z7525 u82 82),Z3101,Z3101⟩,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z68 65),Z4138,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1360,Z5436,Z1360,Z1360⟩,⟨Z2141,(R (R Z6971 u85 85) u89 89),Z2141,Z2141⟩,⟨Z3108,(R (R (R Z7534 u54 54) u82 82) u118 118),Z3108,Z3108⟩⟩,⟨⟨Z472,Z4374,Z472,Z472⟩,⟨(R u96 Z1547 96),(R Z6393 u82 82),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2302,(R Z7109 u85 85),Z2302,Z2302⟩,⟨Z3397,(R (R (R Z7618 u54 54) u83 83) u118 118),Z3397,Z3397⟩⟩,⟨⟨Z724,Z4622,Z724,Z724⟩,⟨Z1749,(R (R (R Z6759 u54 54) u68 68) u118 118),Z1749,Z1749⟩,⟨(R u113 Z2520 113),(R Z7218 u83 83),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3656,(R Z7703 u89 89),Z3656,Z3656⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5104,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R Z1972 u110 110),(R Z6848 u68 68),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u113 Z2933 113),(R Z7430 u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3866,Z7817,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z247,Z4194,Z247,Z247⟩,⟨(R u32 Z1424 32),Z5727,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2182,Z7024,Z2182,Z2182⟩,⟨Z3156,(R (R (R Z7558 u54 54) u82 82) u118 118),Z3156,Z3156⟩⟩,⟨⟨(R u75 Z557 75),Z4438,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1578 32),(R (R Z6582 u54 54) u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2340,Z7129,Z2340,Z2340⟩,⟨Z3462,(R (R Z7636 u85 85) u89 89),Z3462,Z3462⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4690,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1820,(R (R Z6797 u68 68) u82 82),Z1820,Z1820⟩,⟨(R Z2675 u115 115),(R Z7239 u89 89),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3706,(R (R (R Z7726 u54 54) u89 89) u118 118),Z3706,Z3706⟩⟩,⟨⟨(R Z1198 u85 85),Z5158,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2006,(R Z6867 u68 68),Z2006,Z2006⟩,⟨Z2988,Z7454,Z2988,Z2988⟩,Z3884⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4250,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1463,(R (R Z5979 u68 68) u83 83),Z1463,Z1463⟩,⟨Z2223,(R Z7070 u85 85),Z2223,Z2223⟩,⟨Z3222,(R (R Z7577 u83 83) u85 85),Z3222,Z3222⟩⟩,⟨⟨(R u75 Z601 75),Z4502,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1627 32),(R (R Z6720 u68 68) u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2364 48),Z7154,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3522,(R Z7659 u85 85),Z3522,Z3522⟩⟩,⟨⟨Z990,Z4773,Z990,Z990⟩,⟨Z1850,(R (R (R (R Z6813 u54 54) u68 68) u83 83) u118 118),Z1850,Z1850⟩,⟨Z2796,Z7265,Z2796,Z2796⟩,⟨Z3760,Z7757,Z3760,Z3760⟩⟩,⟨⟨(R u96 Z1236 96),Z5236,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),Z6892,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7491 u82 82) u83 83),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4026⟩⟩,⟨⟨⟨Z354,Z4310,Z354,Z354⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6181 u83 83),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2259 48),(R Z7091 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7595 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4558,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1649 96),(R Z6742 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2461 48),(R (R Z7202 u82 82) u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3591,(R Z7682 u85 85),Z3591,Z3591⟩⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z5061,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R Z1920 u69 69),(R (R Z6830 u68 68) u89 89),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2864 u54 54),(R Z7404 u82 82),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3829,Z7785,Z3829,Z3829⟩⟩,⟨⟨Z1314,Z5287,Z1314,Z1314⟩,⟨(R u112 Z2073 112),(R Z6935 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3080,(R (R Z7509 u82 82) u85 85),Z3080,Z3080⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4150,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1375,Z5491,Z1375,Z1375⟩,⟨Z2156,(R (R (R Z6987 u54 54) u89 89) u118 118),Z2156,Z2156⟩,⟨Z3121,(R Z7539 u82 82),Z3121,Z3121⟩⟩,⟨⟨Z497,Z4390,Z497,Z497⟩,⟨(R u96 Z1557 96),(R (R (R Z6429 u54 54) u83 83) u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2308,(R (R (R Z7113 u54 54) u85 85) u118 118),Z2308,Z2308⟩,⟨Z3433,(R Z7622 u83 83),Z3433,Z3433⟩⟩,⟨⟨(R Z745 u11 11),Z4638,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1762,(R Z6763 u68 68),Z1762,Z1762⟩,⟨(R u113 Z2556 113),(R Z7223 u83 83),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3668,(R Z7708 u89 89),Z3668,Z3668⟩⟩,⟨⟨Z1159,Z5127,Z1159,Z1159⟩,⟨Z1977,(R Z6852 u68 68),Z1977,Z1977⟩,⟨Z2959,(R Z7435 u89 89),Z2959,Z2959⟩,⟨Z3872,(R (R Z7833 u54 54) u118 118),Z3872,Z3872⟩⟩⟩,⟨⟨⟨Z267,Z4210,Z267,Z267⟩,⟨(R u32 Z1431 32),Z5744,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2187 u110 110),(R (R Z7029 u54 54) u118 118),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3179 u54 54),(R Z7564 u82 82),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4454,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1582 32),Z6613,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2344 u110 110) u111 111),Z7135,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3467,(R (R Z7640 u85 85) u89 89),Z3467,Z3467⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4706,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1827,(R (R (R (R Z6801 u54 54) u68 68) u82 82) u118 118),Z1827,Z1827⟩,⟨Z2681,(R (R (R Z7243 u54 54) u89 89) u118 118),Z2681,Z2681⟩,⟨Z3718,Z7734,Z3718,Z3718⟩⟩,⟨⟨(R u32 Z1206 32),Z5173,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2013,(R Z6872 u68 68),Z2013,Z2013⟩,⟨Z2993,(R (R Z7463 u54 54) u118 118),Z2993,Z2993⟩,Z3978⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4262,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨Z1476,(R Z6023 u68 68),Z1476,Z1476⟩,⟨(R u75 Z2230 75),Z7075,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3234,(R (R Z7581 u83 83) u89 89),Z3234,Z3234⟩⟩,⟨⟨Z622,Z4518,Z622,Z622⟩,⟨(R u32 Z1631 32),(R Z6724 u68 68),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2405 48),Z7159,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3540,(R Z7664 u85 85),Z3540,Z3540⟩⟩,⟨⟨Z996,Z4861,Z996,Z996⟩,⟨(R Z1866 u68 68),(R (R Z6817 u68 68) u83 83),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2817,Z7275,Z2817,Z2817⟩,⟨Z3764,Z7768,Z3764,Z3764⟩⟩,⟨⟨(R u96 Z1244 96),Z5258,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),Z6898,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3037,(R (R Z7497 u82 82) u83 83),Z3037,Z3037⟩,Z4042⟩⟩,⟨⟨⟨Z379,Z4326,Z379,Z379⟩,⟨Z1519,Z6205,Z1519,Z1519⟩,⟨(R u112 Z2273 112),(R Z7097 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7603 u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z692,Z4574,Z692,Z692⟩,⟨(R u96 Z1655 96),(R Z6746 u68 68),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2471 48),(R Z7206 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3615,(R Z7686 u85 85),Z3615,Z3615⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5065,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1929,(R (R (R (R Z6834 u54 54) u68 68) u89 89) u118 118),Z1929,Z1929⟩,⟨Z2873,(R Z7415 u83 83),Z2873,Z2873⟩,⟨Z3842,Z7792,Z3842,Z3842⟩⟩,⟨⟨Z1324,Z5304,Z1324,Z1324⟩,⟨Z2083,(R (R Z6948 u82 82) u89 89),Z2083,Z2083⟩,⟨Z3087,(R (R Z7514 u82 82) u89 89),Z3087,Z3087⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z4166,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u75 Z1396 75),Z5537,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2165,(R (R Z6996 u54 54) u118 118),Z2165,Z2165⟩,⟨Z3134,(R Z7546 u82 82),Z3134,Z3134⟩⟩,⟨⟨(R Z506 u73 73),Z4406,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1561 96),(R (R (R Z6474 u54 54) u85 85) u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2313,(R Z7117 u85 85),Z2313,Z2313⟩,⟨Z3439,(R (R (R Z7626 u54 54) u83 83) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R Z749 u11 11),Z4654,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u3 Z1783 3),(R Z6787 u68 68),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2647,(R Z7228 u85 85),Z2647,Z2647⟩,⟨Z3675,(R Z7714 u89 89),Z3675,Z3675⟩⟩,⟨⟨Z1167,Z5141,Z1167,Z1167⟩,⟨Z1992,(R (R (R Z6858 u54 54) u68 68) u118 118),Z1992,Z1992⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7439 u54 54) u89 89) u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3876,Z7838,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z289,Z4222,Z289,Z289⟩,⟨(R u96 Z1445 96),Z5797,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2203,(R Z7042 u89 89),Z2203,Z2203⟩,⟨(R Z3184 u54 54),(R (R Z7569 u83 83) u85 85),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z580,Z4470,Z580,Z580⟩,⟨(R u96 Z1602 96),(R (R Z6686 u54 54) u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2350 48),Z7143,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3493,(R (R (R Z7647 u54 54) u85 85) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4722,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1834,(R (R Z6805 u68 68) u82 82),Z1834,Z1834⟩,⟨(R u49 Z2698 49),Z7251,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3724,Z7739,Z3724,Z3724⟩⟩,⟨⟨(R u32 Z1215 32),Z5185,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2022,(R Z6879 u68 68),Z2022,Z2022⟩,⟨Z2997,Z7470,Z2997,Z2997⟩,Z3994⟩⟩,⟨⟨⟨Z336,Z4278,Z336,Z336⟩,⟨Z1483,Z6111,Z1483,Z1483⟩,⟨Z2242,Z7081,Z2242,Z2242⟩,⟨Z3252,(R (R Z7585 u83 83) u89 89),Z3252,Z3252⟩⟩,⟨⟨Z647,Z4534,Z647,Z647⟩,⟨(R u32 Z1638 32),(R Z6730 u68 68),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2409 48),(R (R Z7164 u54 54) u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3560,(R Z7672 u85 85),Z3560,Z3560⟩⟩,⟨⟨Z1005,Z4926,Z1005,Z1005⟩,⟨(R Z1870 u68 68),(R (R Z6821 u68 68) u85 85),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2827,(R (R Z7283 u54 54) u118 118),Z2827,Z2827⟩,⟨Z3771,Z7774,Z3771,Z3771⟩⟩,⟨⟨Z1255,Z5262,Z1255,Z1255⟩,⟨(R u48 Z2050 48),(R Z6905 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3049 u115 115),(R (R (R Z7501 u82 82) u85 85) u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4058⟩⟩,⟨⟨⟨Z395,Z4342,Z395,Z395⟩,⟨(R u32 Z1523 32),(R Z6298 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),(R Z7101 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3333,(R Z7609 u83 83),Z3333,Z3333⟩⟩,⟨⟨Z702,Z4590,Z702,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6751 u68 68) u83 83),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R (R (R Z7210 u54 54) u82 82) u118 118),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3619,(R (R (R Z7692 u54 54) u89 89) u118 118),Z3619,Z3619⟩⟩,⟨⟨Z1098,Z5069,Z1098,Z1098⟩,⟨Z1946,(R (R Z6838 u68 68) u89 89),Z1946,Z1946⟩,⟨(R Z2888 u118 118),(R Z7421 u83 83),(R Z2888 u118 118),(R Z2888 u118 118)⟩,⟨Z3855,Z7804,Z3855,Z3855⟩⟩,⟨⟨Z1333,Z5368,Z1333,Z1333⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6957 u82 82),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3094,(R (R Z7520 u82 82) u89 89),Z3094,Z3094⟩,Z4110⟩⟩⟩,⟨⟨⟨⟨Z158,Z4178,Z158,Z158⟩,⟨(R u32 Z1414 32),Z5606,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2172,(R (R Z7011 u54 54) u118 118),Z2172,Z2172⟩,⟨Z3152,(R (R (R Z7552 u54 54) u82 82) u118 118),Z3152,Z3152⟩⟩,⟨⟨(R Z510 u73 73),Z4422,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u32 Z1574 32),Z6541,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2318,(R Z7122 u89 89),Z2318,Z2318⟩,⟨Z3455,(R Z7631 u83 83),Z3455,Z3455⟩⟩,⟨⟨(R Z774 u111 111),Z4670,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R (R Z6793 u68 68) u82 82) u83 83),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2671,(R Z7234 u85 85),Z2671,Z2671⟩,⟨Z3697,(R Z7719 u89 89),Z3697,Z3697⟩⟩,⟨⟨Z1194,Z5145,Z1194,Z1194⟩,⟨Z1999,(R Z6862 u68 68),Z1999,Z1999⟩,⟨Z2979,Z7446,Z2979,Z2979⟩,⟨Z3880,Z7852,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4236,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1452 96),Z5951,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2214 u11 11),Z7049,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R Z3207 u110 110),(R (R (R (R Z7573 u54 54) u83 83) u85 85) u118 118),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z590 u11 11),Z4486,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1606 96),(R Z6714 u68 68),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2360 48),Z7148,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3506,(R Z7652 u85 85),Z3506,Z3506⟩⟩,⟨⟨(R u3 Z944 3),Z4757,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1844,(R (R Z6809 u68 68) u83 83),Z1844,Z1844⟩,⟨(R u113 Z2719 113),Z7256,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3739,Z7752,Z3739,Z3739⟩⟩,⟨⟨(R u32 Z1221 32),Z5211,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2028 u111 111),(R Z6887 u82 82),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3006,Z7484,Z3006,Z3006⟩,Z4010⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4294,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1489,(R (R Z6149 u54 54) u118 118),Z1489,Z1489⟩,⟨(R u48 Z2249 48),(R Z7086 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3261 u111 111),(R Z7591 u83 83),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4546,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1644 96),(R (R Z6736 u68 68) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2457 48),Z7168,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3572,(R Z7676 u85 85),Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),Z5057,(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6825 u68 68) u85 85),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2835 u115 115),Z7290,(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3823,Z7781,Z3823,Z3823⟩⟩,⟨⟨Z1307,Z5266,Z1307,Z1307⟩,⟨(R u112 Z2065 112),Z6913,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3073,(R (R Z7505 u82 82) u85 85),Z3073,Z3073⟩,Z4068⟩⟩,⟨⟨⟨(R Z404 u68 68),Z4358,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1533 32),(R (R Z6355 u82 82) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2287 112),(R Z7105 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3392,(R Z7614 u83 83),Z3392,Z3392⟩⟩,⟨⟨(R Z719 u110 110),Z4606,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6755 u68 68),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2510 113),(R Z7214 u82 82),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3639,(R Z7697 u89 89),Z3639,Z3639⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5083,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1954,(R (R (R Z6843 u54 54) u68 68) u118 118),Z1954,Z1954⟩,⟨(R u113 Z2921 113),(R Z7425 u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3861,(R (R Z7810 u54 54) u118 118),Z3861,Z3861⟩⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z5385,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R Z2134 u73 73),(R Z6965 u83 83),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3103,(R (R (R Z7526 u54 54) u82 82) u118 118),Z3103,Z3103⟩,Z4124⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42766 ok42766)
