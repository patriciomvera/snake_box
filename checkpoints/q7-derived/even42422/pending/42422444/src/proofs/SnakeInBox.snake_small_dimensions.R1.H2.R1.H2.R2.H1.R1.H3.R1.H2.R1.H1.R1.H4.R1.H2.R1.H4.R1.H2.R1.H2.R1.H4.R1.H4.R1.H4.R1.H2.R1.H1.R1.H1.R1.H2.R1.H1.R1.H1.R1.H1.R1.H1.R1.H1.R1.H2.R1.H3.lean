import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s28467 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 61026184060967) (lf 7379517376979811090472) (lf 61026184060967) (lf 61026184060967)) (node (lf 130855776862350) (lf 9076491721079005593622) (lf 130855776862350) (lf 130855776862350)) (lf 1675407239156768820)) (node (node (lf 774704907479523466) (lf 9150269686876188377104) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3825639449) (lf 891801246301208588) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151174) (lf 945863679390810150) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 114852675792889672658419772)) (node (node (lf 118209782161559) (lf 9150341748868272947224) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226783) (lf 1108000967859552338) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 1071964470836232242) (lf 8389369885) (lf 8389369885)) (lf 3473689)) (node (node (lf 34636696870927) (lf 8043744272225569259548) (lf 34636696870927) (lf 34636696870927)) (node (lf 110514274869385) (lf 1044912086343532556) (lf 110514274869385) (lf 110514274869385)) (lf 1941613) (lf 3162443))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288670225) (lf 8043681231726390607918) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 1062931982679687190) (lf 16174948553) (lf 16174948553)) (lf 205616728432726)) (node (node (lf 113809185431691) (lf 7600833256674315042832) (lf 113809185431691) (lf 113809185431691)) (node (lf 33539064487963) (lf 1062938032812687382) (lf 33539064487963) (lf 33539064487963)) (node (lf 1108003719927611542) (lf 1099009158747635750) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16779231422)) (node (node (lf 119307280507017) (lf 9150539907251877609496) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564833) (lf 639585917232857096) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 9224434995226674561094) (lf 6375989279) (lf 6375989279)) (lf 3211559)) (node (node (lf 270367) (lf 6862963501421172195358) (lf 270367) (lf 270367)) (node (lf 6107553869) (lf 1107962482066341900) (lf 6107553869) (lf 6107553869)) (lf 132507057627309) (lf 3391829))) (node (node (node (lf 900812294652559497) (lf 963877533110681628) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1378133375436873762) (lf 8043699252721969889338) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1744981) (lf 1062934181702844442) (lf 1744981) (lf 1744981)) (lf 113643749955258445950812216)) (node (node (lf 82209907429036952849072136) (lf 7600761203478323494936) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124077) (lf 137449758998566) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 134153572876356) (lf 16711885013) (lf 16711885013)) (lf 3326211)) (node (node (lf 87421711769739) (lf 9150296715071022415900) (lf 87421711769739) (lf 87421711769739)) (node (lf 1459212463857270853) (lf 108860778528776) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 876579) (lf 3506479)) (node (node (lf 10846928735012546469922) (lf 8043600158137004769310) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 6241755205) (lf 78068681326606) (lf 6241755205) (lf 6241755205)) (lf 16175194287) (lf 3195235))) (node (node (node (lf 42334217707533) (lf 981891933633462330) (lf 42334217707533) (lf 42334217707533)) (node (lf 65425170161687) (lf 9127075848) (lf 65425170161687) (lf 65425170161687)) (node (lf 14564368581) (lf 409638) (lf 14564368581) (lf 14564368581)) (lf 13946297033705294348346)) (node (node (lf 12080873624) (lf 8043492068447412797464) (lf 12080873624) (lf 12080873624)) (node (lf 16980091053) (lf 15973228654) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439131) (lf 129757942218856) (lf 121510733439131) (lf 121510733439131)) (lf 3211535)) (node (node (lf 10478020867438799962124) (lf 7896026204447548293148) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 963883583378350274) (lf 639588116256112652) (lf 963883583378350274) (lf 963883583378350274)) (lf 132506789159081) (lf 3506497)) (node (node (lf 15637881001) (lf 9150485867354883948574) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898083468) (lf 882783596854001678) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1085498367919390896) (lf 3457393)))) (node (node (node (node (lf 1589386) (lf 3187075) (lf 1589386) (lf 1589386)) (node (lf 91277957943850287122137102) (lf 7896107275837910876200) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436448841) (lf 1107967979624382486) (lf 5436448841) (lf 5436448841)) (lf 134706483601589)) (node (node (lf 918828892453732493) (lf 7600761199080276983824) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639513) (lf 10805690382) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748119) (lf 1062958370958917670) (lf 119311441748119) (lf 119311441748119)) (lf 139105067245805)) (node (node (lf 117659959230615) (lf 6715398552731947221016) (lf 117659959230615) (lf 117659959230615)) (node (lf 516153) (lf 5534653800828964536328) (lf 516153) (lf 516153)) (node (lf 14832853149) (lf 1062964968028782642) (lf 14832853149) (lf 14832853149)) (lf 3244315)) (node (node (lf 52228882882575) (lf 6346436652957855711262) (lf 52228882882575) (lf 52228882882575)) (node (lf 119310502125705) (lf 9395650572) (lf 119310502125705) (lf 119310502125705)) (lf 62129722466349) (lf 3293515))) (node (node (node (lf 9740205152083120300036) (lf 878287699444989976) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11879702673) (lf 8043618184630142189620) (lf 11879702673) (lf 11879702673)) (node (lf 50033618231379) (lf 8781532967083465801750) (lf 50033618231379) (lf 50033618231379)) (lf 16712130803)) (node (node (lf 783713206245908618) (lf 7896026197850478526480) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 67624193450011) (lf 10335035418) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901719) (lf 14093533234) (lf 8120901719) (lf 8120901719)) (lf 1056889)) (node (node (lf 50029859676187) (lf 6346391615862070296604) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515697) (lf 7231799291609604079624) (lf 1515697) (lf 1515697)) (node (lf 761937) (lf 9224480053213180903534) (lf 761937) (lf 761937)) (lf 3326247)) (node (node (lf 1319071) (lf 6715398556030482104350) (lf 1319071) (lf 1319071)) (node (lf 7181279243) (lf 9224263826554996965388) (lf 7181279243) (lf 7181279243)) (lf 1080994218401956012) (lf 3424599))) (node (node (node (lf 106507) (lf 878304192522305566) (lf 106507) (lf 106507)) (node (lf 1515701) (lf 8855419042361449857082) (lf 1515701) (lf 1515701)) (node (lf 64327135158341) (lf 10335174682) (lf 64327135158341) (lf 64327135158341)) (lf 136905775554777)) (node (node (lf 114908697059469) (lf 9297861658262689251352) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094074909) (lf 13153894433) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 127556637229126) (lf 16711884953) (lf 16711884953)) (lf 3482023)) (node (node (lf 120407060603019) (lf 7379454319987958022172) (lf 120407060603019) (lf 120407060603019)) (node (lf 117111747322053) (lf 130851011411976) (lf 117111747322053) (lf 117111747322053)) (lf 1990851) (lf 3277107)) (node (node (lf 1324087980348203042) (lf 7600896314765679738910) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 59928551661581) (lf 1107963581577871374) (lf 59928551661581) (lf 59928551661581)) (lf 131407411798191) (lf 3342691))) (node (node (node (lf 81000834017446539126980612) (lf 963883583041880142) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802505322647) (lf 945844441561317384) (lf 135802505322647) (lf 135802505322647)) (node (lf 16443416773) (lf 15570108454) (lf 16443416773) (lf 16443416773)) (lf 139105067229403)) (node (node (lf 14228553884) (lf 6346436649659320827928) (lf 14228553884) (lf 14228553884)) (node (lf 4228341807) (lf 16509747233) (lf 4228341807) (lf 4228341807)) (node (lf 120960977617050) (lf 137454523727976) (lf 120960977617050) (lf 120960977617050)) (lf 3375377)) (node (node (lf 10478164998020239958028) (lf 7600896313666168111132) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1646665) (lf 82472767504396) (lf 1646665) (lf 1646665)) (lf 131957033337000) (lf 3195205)) (node (node (lf 1417261) (lf 8043708244528061857822) (lf 1417261) (lf 1417261)) (node (lf 6375989263) (lf 1107963581577969678) (lf 6375989263) (lf 6375989263)) (lf 16846332147) (lf 3178869)))) (node (node (node (node (lf 1122313) (lf 3309947) (lf 1122313) (lf 1122313)) (node (lf 130854635831471) (lf 7600977387255553949740) (lf 130854635831471) (lf 130854635831471)) (node (lf 7583965201) (lf 115458787917846) (lf 7583965201) (lf 7583965201)) (lf 139104664330421)) (node (node (lf 43433863553039) (lf 6715326490739862650896) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622839) (lf 1107974028549603342) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 1126008766681628710) (lf 135804116164807) (lf 135804116164807)) (lf 1139548161054572732)) (node (node (lf 10330428900450345598984) (lf 7822203197156533583896) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 499761) (lf 630578717978099720) (lf 499761) (lf 499761)) (node (lf 16980353229) (lf 1126029657402867762) (lf 16980353229) (lf 16980353229)) (lf 3375389)) (node (node (lf 105014032031887) (lf 6862945487022662680606) (lf 105014032031887) (lf 105014032031887)) (node (lf 128107668906181) (lf 127552744914956) (lf 128107668906181) (lf 128107668906181)) (lf 13429788191944845393964) (lf 3359055))) (node (node (node (lf 110511187435657) (lf 963877532842246168) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686381) (lf 8043618185729653817398) (lf 16174686381) (lf 16174686381)) (node (lf 185823505596499) (lf 8781713111068560949270) (lf 185823505596499) (lf 185823505596499)) (lf 136905775308983)) (node (node (lf 927837191354310794) (lf 9298275985030361579536) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 138001528610971) (lf 311329) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385241) (lf 16375513138) (lf 5973385241) (lf 5973385241)) (lf 3195139)) (node (node (lf 32437673615371) (lf 6862900449926877265948) (lf 32437673615371) (lf 32437673615371)) (node (lf 1614019) (lf 9127116808) (lf 1614019) (lf 1614019)) (lf 106390194915959185433296928) (lf 3506473)) (node (node (lf 319523) (lf 8043564129339985739806) (lf 319523) (lf 319523)) (node (lf 7181393931) (lf 7231799294908138962958) (lf 7181393931) (lf 7181393931)) (lf 62129856929871) (lf 3375457))) (node (node (node (lf 9597722763) (lf 878297596123529256) (lf 9597722763) (lf 9597722763)) (node (lf 2007221) (lf 9150548940839411433544) (lf 2007221) (lf 2007221)) (node (lf 12544308438262711230532) (lf 127553684439066) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1121531563521933496)) (node (node (lf 7674566190327676371080) (lf 6641539518842936737816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8389107741) (lf 13288611910) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978075) (lf 135253218738246) (lf 67626206978075) (lf 67626206978075)) (lf 3178761)) (node (node (lf 837756402579759242) (lf 8043555121041219354652) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 116561924366530) (lf 1125974681821003784) (lf 116561924366530) (lf 116561924366530)) (lf 66528037642281) (lf 3424565)) (node (node (lf 31338833174537) (lf 8855274911780210950174) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306155323533) (lf 108861181181966) (lf 130306155323533) (lf 130306155323533)) (lf 62129856946281) (lf 3342697))) (node (node (node (lf 95117487743115) (lf 1135024766928781398) (lf 95117487743115) (lf 95117487743115)) (node (lf 135252279746710) (lf 1107974028146950152) (lf 135252279746710) (lf 135252279746710)) (node (lf 48934106587159) (lf 16509747238) (lf 48934106587159) (lf 48934106587159)) (lf 9298289549712696230074)) (node (node (lf 47832447000599) (lf 6862945483724127797272) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243487) (lf 108862456250418) (lf 4228243487) (lf 4228243487)) (node (lf 6241869901) (lf 137454792163436) (lf 6241869901) (lf 6241869901)) (lf 3522833)) (node (node (lf 103914386186381) (lf 8855274910680699322396) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259986953) (lf 84671790792716) (lf 57729259986953) (lf 57729259986953)) (lf 8255283307) (lf 3342661)) (node (node (lf 11879686285) (lf 9150566932148176764958) (lf 11879686285) (lf 11879686285)) (node (lf 100949364644900102929432590) (lf 8781532962685419290638) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16846315731) (lf 3211639)))) (node (node (node (node (lf 22541666164741) (lf 3441021) (lf 22541666164741) (lf 22541666164741)) (node (lf 130854635823246) (lf 7527172397661583638574) (lf 130854635823246) (lf 130854635823246)) (node (lf 14027448465) (lf 134150485868566) (lf 14027448465) (lf 14027448465)) (lf 1135041812513849524)) (node (node (lf 9961593097067841052682) (lf 7600770206279531741200) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12416524441) (lf 10805755926) (lf 12416524441) (lf 12416524441)) (node (lf 1108004270019068102) (lf 1099005860212703270) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 16846348479)) (node (node (lf 10268893321) (lf 9297942723055982067736) (lf 10268893321) (lf 10268893321)) (node (lf 96718788214909369626001440) (lf 9224002615577585745928) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 1126035154961088562) (lf 6376087631) (lf 6376087631)) (lf 3490077)) (node (node (lf 855771900802187414) (lf 7822176178857304195102) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8560262142083443769540) (lf 135249326424076) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104127639725) (lf 3227987))) (node (node (node (lf 109961364504713) (lf 878304192388087836) (lf 109961364504713) (lf 109961364504713)) (node (lf 32439284441139) (lf 9150548930943806783542) (lf 32439284441139) (lf 32439284441139)) (node (lf 981902380739748034) (lf 882790193923670042) (lf 981902380739748034) (lf 981902380739748034)) (lf 2039929)) (node (node (lf 44531361898505) (lf 6715317487938654404632) (lf 44531361898505) (lf 44531361898505)) (node (lf 137451571470490) (lf 115459526115366) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564384969) (lf 115461874925636) (lf 14564384969) (lf 14564384969)) (lf 3260675)) (node (node (lf 10404224882845128286218) (lf 7822131141761518780444) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 46734412161093) (lf 1098953083654029320) (lf 46734412161093) (lf 46734412161093)) (lf 1777873) (lf 3506477)) (node (node (lf 1409192) (lf 6863008537417445982238) (lf 1409192) (lf 1409192)) (node (lf 1486246157188956170) (lf 9076473702282449567758) (lf 1486246157188956170) (lf 1486246157188956170)) (lf 13503521126143666798638) (lf 3490145))) (node (node (node (lf 1155085) (lf 900827139535339566) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 134151224172660) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832804051) (lf 135250265948186) (lf 14832804051) (lf 14832804051)) (lf 2056315)) (node (node (lf 12147990681) (lf 7526983234382605828120) (lf 12147990681) (lf 12147990681)) (node (lf 12685058221) (lf 15570575464) (lf 12685058221) (lf 12685058221)) (node (lf 6107586587) (lf 130855977467986) (lf 6107586587) (lf 6107586587)) (lf 3293449)) (node (node (lf 981886983952621706) (lf 7600842270470639566876) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 179225630408775) (lf 9224263824355973709832) (lf 179225630408775) (lf 179225630408775)) (lf 1621357445551554600) (lf 3375425)) (node (node (lf 10920940896786848227336) (lf 7600959365160463040542) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 130306960629901) (lf 130851414065166) (lf 130306960629901) (lf 130306960629901)) (lf 132507192107241) (lf 3244399))) (node (node (node (lf 95118293082253) (lf 6715299469142098378768) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655861) (lf 9395511308) (lf 3825655861) (lf 3825655861)) (node (lf 47834326425623) (lf 129749620244518) (lf 47834326425623) (lf 47834326425623)) (lf 68727732019293)) (node (node (lf 1252047979033067543) (lf 7822176175558769311768) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1564859) (lf 945863684692525124) (lf 1564859) (lf 1564859)) (node (lf 8389369941) (lf 135256305746036) (lf 8389369941) (lf 8389369941)) (lf 3277079)) (node (node (lf 1302559) (lf 7600977378459460927516) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485861384) (lf 9395552268) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1007723) (lf 3260743)) (node (node (lf 15906218125) (lf 7379481348182792060968) (lf 15906218125) (lf 15906218125)) (node (lf 130855844044998) (lf 8781713106670514438158) (lf 130855844044998) (lf 130855844044998)) (lf 68727597867061) (lf 3342711))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 286725) (lf 286725)) (node (lf 34637770711055) (lf 7379535391378320605224) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 10066640918) (lf 1712209) (lf 1712209)) (lf 1675405039931916340)) (node (node (lf 918820095555379338) (lf 5829873768000938803216) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8120639541) (lf 945844441829752844) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215151126) (lf 1107993268392067110) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 114852675792889672658288700)) (node (node (lf 118209782210711) (lf 9297915701458217795608) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564847) (lf 1108013062487457896) (lf 1564847) (lf 1564847)) (node (lf 14832853205) (lf 1107993268392067122) (lf 14832853205) (lf 14832853205)) (lf 3490073)) (node (node (lf 52228882915343) (lf 8855419025868775440412) (lf 52228882915343) (lf 52228882915343)) (node (lf 128107132035271) (lf 1062926485121449996) (lf 128107132035271) (lf 128107132035271)) (lf 68727060930667) (lf 3195211))) (node (node (node (lf 40134926082057) (lf 878287698908119056) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703057) (lf 9150485876150976970798) (lf 7583703057) (lf 7583703057)) (node (lf 14027399313) (lf 1071939182068645910) (lf 14027399313) (lf 14027399313)) (lf 205616728432694)) (node (node (lf 113810124972175) (lf 7895981161854204739600) (lf 113810124972175) (lf 113810124972175)) (node (lf 67624059232307) (lf 1071945232067444758) (lf 67624059232307) (lf 67624059232307)) (node (lf 1777753) (lf 1108019656671526950) (lf 1777753) (lf 1777753)) (lf 16779165886)) (node (node (lf 7969822190145161576584) (lf 9150548914451132366872) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548473) (lf 7231763262812585050120) (lf 1548473) (lf 1548473)) (node (lf 778333) (lf 9224471024023693590598) (lf 778333) (lf 778333)) (lf 3227943)) (node (node (lf 270365) (lf 7379472335485979164702) (lf 270365) (lf 270365)) (node (lf 7181295693) (lf 1125976880844259340) (lf 7181295693) (lf 7181295693)) (lf 139104127393965) (lf 3424597))) (node (node (node (lf 1138699) (lf 981891931620196380) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 8043708259921224646714) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 1098962979258679322) (lf 48933972369477) (lf 48933972369477)) (lf 113643749955258445145505848)) (node (node (lf 82209907429036952849055752) (lf 7895909108658213191704) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124061) (lf 409633) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 135253084520516) (lf 14564368537) (lf 14564368537)) (lf 3350935)) (node (node (lf 102815008792731) (lf 9297870667660967264284) (lf 102815008792731) (lf 102815008792731)) (node (lf 1459208065542299652) (lf 115457848393736) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 23757406242) (lf 3162419)) (node (node (lf 10846928735012546469922) (lf 9150404802561591132190) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 7315497029) (lf 882783596853903374) (lf 7315497029) (lf 7315497029)) (lf 132507191861423) (lf 3228003))) (node (node (node (lf 42333143932933) (lf 963880284506996808) (lf 42333143932933) (lf 42333143932933)) (node (lf 65424633159703) (lf 10805641224) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443449557) (lf 13153894438) (lf 16443449557) (lf 16443449557)) (lf 1702428286225432634)) (node (node (lf 14228357272) (lf 8855148807692109463576) (lf 14228357272) (lf 14228357272)) (node (lf 16980091037) (lf 16375513121) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139035) (lf 130857453863016) (lf 138003542139035) (lf 138003542139035)) (lf 3244303)) (node (node (lf 10478164982626875817996) (lf 8043600157037493141532) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 113263121064130) (lf 7231763265011608305676) (lf 113263121064130) (lf 113263121064130)) (lf 136904835670185) (lf 3522881)) (node (node (lf 15637749897) (lf 9298059819944828796958) (lf 15637749897) (lf 15637749897)) (node (lf 1695823) (lf 945833992576712718) (lf 1695823) (lf 1695823)) (lf 1085498367650955440) (lf 3482023)))) (node (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 131403519221903) (lf 9150485872852442087464) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965261) (lf 10066739222) (lf 7583965261) (lf 7583965261)) (lf 139104933028053)) (node (node (lf 1171471) (lf 7895909104260166680592) (lf 1171471) (lf 1171471)) (node (lf 12416639157) (lf 891801246435426318) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415303) (lf 1071965570347876390) (lf 135804250415303) (lf 135804250415303)) (lf 139105067245789)) (node (node (lf 963870386419859607) (lf 7379481339386699038744) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 516145) (lf 5682227753418909384712) (lf 516145) (lf 516145)) (node (lf 14832804045) (lf 1108013059601662002) (lf 14832804045) (lf 14832804045)) (lf 3277083)) (node (node (lf 86441664369572614550765582) (lf 6420223629252828135454) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 128106595147913) (lf 107761535320076) (lf 128106595147913) (lf 128106595147913)) (lf 68726792233005) (lf 3342667))) (node (node (node (lf 9740205152083657170948) (lf 878288798956634136) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16174686383) (lf 7822320306140008218676) (lf 16174686383) (lf 16174686383)) (node (lf 1522266157846528083) (lf 9076680872263355498518) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 136905775538359)) (node (node (lf 927828394321764490) (lf 8043618164838932889616) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 67623924949019) (lf 10805788698) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401625) (lf 15570108466) (lf 5973401625) (lf 5973401625)) (lf 1056881)) (node (node (lf 32437539397643) (lf 6420178592157042720796) (lf 32437539397643) (lf 32437539397643)) (node (lf 1515681) (lf 84671522357256) (lf 1515681) (lf 1515681)) (lf 1056861) (lf 3408169)) (node (node (lf 1319069) (lf 6862972508620426952734) (lf 1319069) (lf 1319069)) (node (lf 7181393999) (lf 8707809035685718540300) (lf 7181393999) (lf 7181393999)) (lf 1135037413930401964) (lf 3473751))) (node (node (node (lf 1812062219) (lf 900827138461597726) (lf 1812062219) (lf 1812062219)) (node (lf 16443187381) (lf 9150566947541339553850) (lf 16443187381) (lf 16443187381)) (node (lf 12544200349672429731908) (lf 107762474844186) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 136905775456473)) (node (node (lf 97316511015049) (lf 6198817661073102192664) (lf 97316511015049) (lf 97316511015049)) (node (lf 8389107765) (lf 13154656324) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 129755660517446) (lf 1794139) (lf 1794139)) (lf 3514795)) (node (node (lf 120409073885339) (lf 8043537106642709839900) (lf 120409073885339) (lf 120409073885339)) (node (lf 954875284611965122) (lf 135249057988616) (lf 954875284611965122) (lf 954875284611965122)) (lf 16242262210) (lf 3309875)) (node (node (lf 1384489) (lf 7822257243650597011486) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114897932) (lf 1125977980355788814) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040714415) (lf 3178857))) (node (node (node (lf 81000834017453136196747268) (lf 1135020368882270286) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 104465954168982) (lf 1044923633363648520) (lf 104465954168982) (lf 104465954168982)) (node (lf 9003002018649834406084) (lf 15838576678) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139105067163867)) (node (node (lf 1237015) (lf 6420223625954293252120) (lf 1237015) (lf 1237015)) (node (lf 4228341791) (lf 16510099574) (lf 4228341791) (lf 4228341791)) (node (lf 137453719216282) (lf 130857722298476) (lf 137453719216282) (lf 137453719216282)) (lf 3440913)) (node (node (lf 10537361549) (lf 7822257242551085383708) (lf 10537361549) (lf 10537361549)) (node (lf 48933166964805) (lf 675616913275142156) (lf 48933166964805) (lf 48933166964805)) (lf 136355079848104) (lf 3227973)) (node (node (lf 1351112876781576204) (lf 8043735266125826129950) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 7449731087) (lf 1125977980355887118) (lf 7449731087) (lf 7449731087)) (lf 16443662547) (lf 3277173)))) (node (node (node (node (lf 13745036271621) (lf 3342715) (lf 13745036271621) (lf 13745036271621)) (node (lf 130853696299150) (lf 7379508373079091216430) (lf 130853696299150) (lf 130853696299150)) (node (lf 14027448525) (lf 127553416003606) (lf 14027448525) (lf 14027448525)) (lf 1135043461982863572)) (node (node (lf 43433863536651) (lf 6862900443329807499280) (lf 43433863536651) (lf 43433863536651)) (node (lf 12416622761) (lf 1125988427059118094) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 1071972167417741350) (lf 118211661586583) (lf 118211661586583)) (lf 1139548160517701820)) (node (node (lf 10330573028833030774806) (lf 7895990173451506008088) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 466993) (lf 7305541231908302716936) (lf 466993) (lf 466993)) (node (lf 14832738461) (lf 1108016358136594482) (lf 14832738461) (lf 14832738461)) (lf 3391773)) (node (node (lf 105014031999119) (lf 7379454321087469649950) (lf 105014031999119) (lf 105014031999119)) (node (lf 119310502109321) (lf 129751768203276) (lf 119310502109321) (lf 119310502109321)) (lf 132507057873101) (lf 3457359))) (node (node (node (lf 110512261177481) (lf 1135014318682636312) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879653521) (lf 7822320307239519846454) (lf 11879653521) (lf 11879653521)) (node (lf 133605092925651) (lf 9224434968838395494422) (lf 133605092925651) (lf 133605092925651)) (lf 135805995245751)) (node (node (lf 1187857) (lf 5829873772398985314328) (lf 1187857) (lf 1187857)) (node (lf 104466222637210) (lf 1318950) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973286937) (lf 16509747250) (lf 5973286937) (lf 5973286937)) (lf 3219847)) (node (node (lf 50029859659787) (lf 7379409283991684235292) (lf 50029859659787) (lf 50029859659787)) (node (lf 1630403) (lf 74770146443272) (lf 1630403) (lf 1630403)) (lf 1810649) (lf 3391789)) (node (node (lf 417827) (lf 6862999530218191224862) (lf 417827) (lf 417827)) (node (lf 1486246157188972620) (lf 8559964868217642598414) (lf 1486246157188972620) (lf 1486246157188972620)) (lf 62129856700463) (lf 3408225))) (node (node (node (lf 10403029131) (lf 1135014319756378152) (lf 10403029131) (lf 10403029131)) (node (lf 1499191) (lf 88520082333708) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 129752707727386) (lf 119311307530437) (lf 119311307530437)) (lf 1121531563521802424)) (node (node (lf 7674638256168252850316) (lf 6715326495137909162008) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107381) (lf 14093533217) (lf 12685107381) (lf 12685107381)) (node (lf 6376087579) (lf 137452242026566) (lf 6376087579) (lf 6376087579)) (lf 3211529)) (node (node (lf 981871590655615114) (lf 9297933718055750565916) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1630279) (lf 9076680864566774104072) (lf 1630279) (lf 1630279)) (lf 66527500509225) (lf 3359031)) (node (node (lf 57728185999399) (lf 9150422816960100646942) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306960629957) (lf 115458251046926) (lf 130306960629957) (lf 130306960629957)) (lf 111225898279995991998988336) (lf 3178861))) (node (node (node (lf 95118293049483) (lf 5756068777307456864272) (lf 95118293049483) (lf 95118293049483)) (node (lf 1107989974287310998) (lf 1125988426656464904) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 52232641470535) (lf 16778215462) (lf 52232641470535) (lf 52232641470535)) (lf 2072701)) (node (node (lf 47832447049751) (lf 7379454317788934766616) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325111) (lf 115459526115378) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 134156391448686) (lf 8389369947) (lf 8389369947)) (lf 3162391)) (node (node (lf 121506572230797) (lf 9150422815860589019164) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729796874309) (lf 693631311784656908) (lf 57729796874309) (lf 57729796874309)) (lf 893035) (lf 3162439)) (node (node (lf 15906250925) (lf 9298140884738121613342) (lf 15906250925) (lf 15906250925)) (node (lf 131405666967751) (lf 9002893891570336563214) (lf 131405666967751) (lf 131405666967751)) (lf 1126035163149394130) (lf 3252619)))) (node (node (node (node (lf 40133852209157) (lf 3473789) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288719401) (lf 7600959373956556062766) (lf 3288719401) (lf 3288719401)) (node (lf 14027432137) (lf 135249997512726) (lf 14027432137) (lf 14027432137)) (lf 1135043461982617780)) (node (node (lf 9961593105863934074890) (lf 7895918111459421437968) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16711622825) (lf 88520752775190) (lf 16711622825) (lf 16711622825)) (node (lf 972895731106496662) (lf 1099008059235991590) (lf 972895731106496662) (lf 972895731106496662)) (lf 16846282943)) (node (node (lf 12416393367) (lf 7600878297068635340824) (lf 12416393367) (lf 12416393367)) (node (lf 1564861) (lf 5534662808028219293704) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 8781541999571487998020) (lf 6376087583) (lf 6376087583)) (lf 3359007)) (node (node (lf 855771900802187406) (lf 7895963155152276619294) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 7969930299079227113608) (lf 137448349712396) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 130307900154029) (lf 3277139))) (node (node (node (lf 109962438246537) (lf 900827138327379996) (lf 109962438246537) (lf 109962438246537)) (node (lf 11289668611578937106466) (lf 9150566945342316298294) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 1089988771796639938) (lf 891797393312628762) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 66528440393833)) (node (node (lf 44533509398537) (lf 6862891440528599253016) (lf 44533509398537) (lf 44533509398537)) (node (lf 137451705688218) (lf 127554154201126) (lf 137451705688218) (lf 137451705688218)) (node (lf 16711885015) (lf 127556503011396) (lf 16711885015) (lf 16711885015)) (lf 3285391)) (node (node (lf 10404368998033204142090) (lf 7895918118056491204636) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 42336097181701) (lf 1125974681820905480) (lf 42336097181701) (lf 42336097181701)) (lf 1777825) (lf 3522861)) (node (node (lf 1474728) (lf 7379517371482252951582) (lf 1474728) (lf 1474728)) (node (lf 1486246157188972554) (lf 84671925010446) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 1648378493627121710) (lf 3514795))) (node (node (node (lf 15944059559941) (lf 927848737299611694) (lf 15944059559941) (lf 15944059559941)) (node (lf 65424633258023) (lf 137449759055994) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319301) (lf 137449289236506) (lf 134704470319301) (lf 134704470319301)) (lf 68727731871803)) (node (node (lf 14295474329) (lf 7600770210677578252312) (lf 14295474329) (lf 14295474329)) (node (lf 12685058205) (lf 15838576673) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694811) (lf 134154512400466) (lf 67626072694811) (lf 67626072694811)) (lf 3326217)) (node (node (lf 1286173) (lf 8043564128240474112028) (lf 1286173) (lf 1286173)) (node (lf 179226167279687) (lf 5534662810227242549260) (lf 179226167279687) (lf 179226167279687)) (lf 1621361843598065704) (lf 3408193)) (node (node (lf 11879653513) (lf 7822320294045380313118) (lf 11879653513) (lf 11879653513)) (node (lf 1062970472298815684) (lf 134149948997646) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 132507192107185) (lf 3285391))) (node (node (node (lf 112710479126669) (lf 7526956208386795044880) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655833) (lf 10805673996) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003799) (lf 134148203626534) (lf 65426781003799) (lf 65426781003799)) (lf 68727732019261)) (node (node (lf 10256777044239291973655) (lf 7895963151853741735960) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12819292335) (lf 945864784204152902) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 137455329034356) (lf 6241820701) (lf 6241820701)) (lf 3293463)) (node (node (lf 17044242358287) (lf 8043699236229295472668) (lf 17044242358287) (lf 17044242358287)) (node (lf 114912455614661) (lf 76969169698828) (lf 114912455614661) (lf 114912455614661)) (lf 16040960235) (lf 3293511)) (node (node (lf 1062952877965025420) (lf 7600842277067709333544) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114363102445710) (lf 9224443971639603740686) (lf 114363102445710) (lf 114363102445710)) (lf 66528305913909) (lf 3375481))))) (node (node (node (node (node (lf 141839281766404) (lf 3506553) (lf 141839281766404) (lf 141839281766404)) (node (lf 61026049777679) (lf 8043618178033072422952) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465225) (lf 891795194289373206) (lf 5436465225) (lf 5436465225)) (lf 1675407238955171892)) (node (node (lf 918828891648401546) (lf 6862891436130552741904) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3825541145) (lf 1098966829160628236) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215052822) (lf 1126007667169984550) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 114852675792889672121417788)) (node (node (lf 100066162573463) (lf 7527046284777389129752) (lf 100066162573463) (lf 100066162573463)) (node (lf 1564831) (lf 1126029660020228204) (lf 1564831) (lf 1564831)) (node (lf 14832853197) (lf 1126007667169984562) (lf 14832853197) (lf 14832853197)) (lf 3522841)) (node (node (lf 52231030431771) (lf 9150566931048665137180) (lf 52231030431771) (lf 52231030431771)) (node (lf 114912455614601) (lf 1098955282677284876) (lf 114912455614601) (lf 114912455614601)) (lf 68727060930637) (lf 3244363))) (node (node (node (lf 9740061028098951421956) (lf 963877532305375248) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11879702701) (lf 7600977388355065577518) (lf 11879702701) (lf 11879702701)) (node (lf 16174948497) (lf 8560172038198548529174) (lf 16174948497) (lf 16174948497)) (lf 1684412239320891446)) (node (node (lf 113810124955787) (lf 7527055287578597376016) (lf 113810124955787) (lf 113810124955787)) (node (lf 67624059232283) (lf 1098966829831716886) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401685) (lf 13153894450) (lf 5973401685) (lf 5973401685)) (lf 16510730430)) (node (node (lf 1269787) (lf 9150566928849641881624) (lf 1269787) (lf 1269787)) (node (lf 1548465) (lf 675614713446580232) (lf 1548465) (lf 1548465)) (node (lf 778321) (lf 8781713144053909782610) (lf 778321) (lf 778321)) (lf 3260711)) (node (node (lf 270361) (lf 7527046288075924013086) (lf 270361) (lf 270361)) (node (lf 7181393997) (lf 9076680866765797359628) (lf 7181393997) (lf 7181393997)) (lf 1135039063399416012) (lf 3539285))) (node (node (node (lf 1006739467) (lf 1135014318951071772) (lf 1006739467) (lf 1006739467)) (node (lf 1387141674337476658) (lf 8043735281518988918842) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 51132995625029) (lf 1107970178647638042) (lf 51132995625029) (lf 51132995625029)) (lf 113643749955257345633878072)) (node (node (lf 79724190736521) (lf 8043483061248158040088) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107771) (lf 1318962) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 137452107808836) (lf 16711885001) (lf 16711885001)) (lf 3416479)) (node (node (lf 120407194837147) (lf 6420223628153316507676) (lf 120407194837147) (lf 120407194837147)) (node (lf 1459212463588810756) (lf 127552476479496) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 1990891) (lf 3195187)) (node (node (lf 1324083581899038754) (lf 7379535385880762466334) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 5167947789) (lf 1062927584633077774) (lf 5167947789) (lf 5167947789)) (lf 16040943823) (lf 3260771))) (node (node (node (lf 42334217805837) (lf 1135017070347386952) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855638) (lf 88519813251080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832804037) (lf 13288128550) (lf 14832804037) (lf 14832804037)) (lf 16980599027)) (node (node (lf 116560313417880) (lf 9150296712871999160344) (lf 116560313417880) (lf 116560313417880)) (node (lf 1564735) (lf 16375881844) (lf 1564735) (lf 1564735)) (node (lf 138003407855771) (lf 134155988795496) (lf 138003407855771) (lf 138003407855771)) (lf 3260687)) (node (node (lf 10478164998020239958042) (lf 7379535384781250838556) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 117661167575234) (lf 8781289767206029213708) (lf 117661167575234) (lf 117661167575234)) (lf 136355549880520) (lf 3547567)) (node (node (lf 128105521160329) (lf 7600977379558972555294) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449731143) (lf 1044913185855258638) (lf 7449731143) (lf 7449731143)) (lf 1085497268139327664) (lf 3506545)))) (node (node (node (node (lf 4630585349) (lf 3244411) (lf 4630585349) (lf 4630585349)) (node (lf 131404458745999) (lf 9298059825442386935848) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436448785) (lf 107762206408726) (lf 5436448785) (lf 5436448785)) (lf 139104933028021)) (node (node (lf 25840603766799) (lf 8043483056850111528976) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639145) (lf 1062938032275816462) (lf 12416639145) (lf 12416639145)) (node (lf 119311441649815) (lf 1098987168514752550) (lf 119311441649815) (lf 119311441649815)) (lf 139105067245757)) (node (node (lf 117659959279767) (lf 7527055291976643887128) (lf 117659959279767) (lf 117659959279767)) (node (lf 1056831) (lf 630578717172793352) (lf 1056831) (lf 1056831)) (node (lf 16980353237) (lf 1126027458379579442) (lf 16980353237) (lf 16980353237)) (lf 3293467)) (node (node (lf 87421577519247) (lf 6641584558137745408030) (lf 87421577519247) (lf 87421577519247)) (node (lf 128107132035269) (lf 108861046964236) (lf 128107132035269) (lf 128107132035269)) (lf 13429788193594314407980) (lf 3457357))) (node (node (node (lf 9740205152083657228297) (lf 878294296514854936) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 11879686313) (lf 7896107282434980642868) (lf 11879686313) (lf 11879686313)) (node (lf 185823237144659) (lf 8707754997987748134934) (lf 185823237144659) (lf 185823237144659)) (lf 16712130775)) (node (node (lf 927837190414786698) (lf 7600977371862391160848) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 11585104751533025091634) (lf 882794047985975322) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 5973385289) (lf 15838576690) (lf 5973385289) (lf 5973385289)) (lf 3162371)) (node (node (lf 50029725442059) (lf 6641539521041959993372) (lf 50029725442059) (lf 50029725442059)) (node (lf 1450145) (lf 7231817306008113594376) (lf 1450145) (lf 1450145)) (lf 1056857) (lf 3424553)) (node (node (lf 1319065) (lf 7379481342685233922078) (lf 1319065) (lf 1319065)) (node (lf 6107553803) (lf 82472901722126) (lf 6107553803) (lf 6107553803)) (lf 1135039063399170220) (lf 3539287))) (node (node (node (lf 122891) (lf 963877533244899358) (lf 122891) (lf 122891)) (node (lf 1548469) (lf 9298140900131284402234) (lf 1548469) (lf 1548469)) (node (lf 12544308438262711230546) (lf 108861986488346) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 136905641238745)) (node (node (lf 114908697059465) (lf 6346391613663047041048) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094009373) (lf 13288128545) (lf 4094009373) (lf 4094009373)) (node (lf 6241869907) (lf 130855172161606) (lf 6241869907) (lf 6241869907)) (lf 3547567)) (node (node (lf 102815008776331) (lf 6862963500321660567580) (lf 102815008776331) (lf 102815008776331)) (node (lf 112163609419970) (lf 137448081276936) (lf 112163609419970) (lf 112163609419970)) (lf 1908841) (lf 3326259)) (node (node (lf 26940786663433) (lf 7896044219945569435678) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323589) (lf 9529868302) (lf 130306155323589) (lf 130306155323589)) (lf 1080995317913600174) (lf 3211625))) (node (node (node (lf 81000834017453136398098436) (lf 963886881576763476) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 135252682408119) (lf 1071945231127920648) (lf 135252682408119) (lf 135252682408119)) (node (lf 1761367) (lf 15972810790) (lf 1761367) (lf 1761367)) (lf 16846119099)) (node (node (lf 30238650343447) (lf 6641584554839210524696) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309039) (lf 16778215457) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 134156257230956) (lf 1810525) (lf 1810525)) (lf 3457297)) (node (node (lf 12684861595) (lf 7896044218846057807900) (lf 12684861595) (lf 12684861595)) (node (lf 57729259987013) (lf 7231799293808627335180) (lf 57729259987013) (lf 57729259987013)) (lf 1925227) (lf 3260741)) (node (node (lf 11068532865974057410572) (lf 8043744273325080887326) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 61028197523471) (lf 8560172033800502018062) (lf 61028197523471) (lf 61028197523471)) (lf 16846348531) (lf 3309941)))) (node (node (node (node (lf 22541129293829) (lf 3391869) (lf 22541129293829) (lf 22541129293829)) (node (lf 1071961176731410574) (lf 7600878309163263246382) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448521) (lf 129752439291926) (lf 14027448521) (lf 14027448521)) (lf 1135043461982863540)) (node (node (lf 43433863667727) (lf 7379409277394614468624) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622745) (lf 88520752676886) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164759) (lf 1108000964973576230) (lf 135804116164759) (lf 135804116164759)) (lf 1139544861982818492)) (node (node (lf 84628054252200188107210760) (lf 8043564126041450856472) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1056825) (lf 7748263089678137262088) (lf 1056825) (lf 1056825)) (node (lf 16980353181) (lf 1126030756914511922) (lf 16980353181) (lf 16980353181)) (lf 3440925)) (node (node (lf 7010483411371519295630) (lf 7527028273677414498334) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 128106595131529) (lf 130851279847436) (lf 128106595131529) (lf 128106595131529)) (lf 132507057873069) (lf 3162451))) (node (node (node (lf 110512261243017) (lf 878288799225069596) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686377) (lf 9150485880549023481910) (lf 16174686377) (lf 16174686377)) (node (lf 133605361361107) (lf 9224480004834669281302) (lf 133605361361107) (lf 133605361361107)) (lf 16577650871)) (node (node (lf 9346855575561) (lf 6198808653873847435288) (lf 9346855575561) (lf 9346855575561)) (node (lf 137451705696443) (lf 10804936742) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901657) (lf 16778215474) (lf 8120901657) (lf 8120901657)) (lf 3227907)) (node (node (lf 50031738740763) (lf 7526983236581629083676) (lf 50031738740763) (lf 50031738740763)) (node (lf 1728707) (lf 882780298319020040) (lf 1728707) (lf 1728707)) (lf 1810641) (lf 3440941)) (node (node (lf 12148121769) (lf 7379508364282998194206) (lf 12148121769) (lf 12148121769)) (node (lf 1486237360290627594) (lf 8707538820807587446798) (lf 1486237360290627594) (lf 1486237360290627594)) (lf 1648379043718709326) (lf 3440993))) (node (node (node (lf 10403045515) (lf 963877534184423468) (lf 10403045515) (lf 10403045515)) (node (lf 31339772796951) (lf 88520216551438) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564368595) (lf 130852219371546) (lf 14564368595) (lf 14564368595)) (lf 1121531562716496056)) (node (node (lf 7674638256168252850312) (lf 6862900447727854010392) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107373) (lf 14094180434) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195803) (lf 127557442535506) (lf 67626341195803) (lf 67626341195803)) (lf 3227913)) (node (node (lf 981886983952629915) (lf 6715398554930970476572) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 47834058006599) (lf 9224254817156718952456) (lf 47834058006599) (lf 47834058006599)) (lf 1621361844068098120) (lf 3359035)) (node (node (lf 57727112241161) (lf 9297996769550045495326) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793800333) (lf 127552879132686) (lf 121509793800333) (lf 121509793800333)) (lf 111225898279995991730552880) (lf 3244397))) (node (node (node (lf 112710479093899) (lf 5829855753602429288464) (lf 112710479093899) (lf 112710479093899)) (node (lf 135252682399894) (lf 725164211797442572) (lf 135252682399894) (lf 135252682399894)) (node (lf 52232641470487) (lf 107756703334438) (lf 52232641470487) (lf 52232641470487)) (lf 68727732084845)) (node (node (lf 1252030385236410391) (lf 7527028270378879615000) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819325103) (lf 127554154201138) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 135255903092846) (lf 6241869853) (lf 6241869853)) (lf 3211543)) (node (node (lf 14832345229) (lf 9297996768450533867548) (lf 14832345229) (lf 14832345229)) (node (lf 57729259970569) (lf 7231817308207136849932) (lf 57729259970569) (lf 57729259970569)) (lf 8255299691) (lf 3211591)) (node (node (lf 12684992653) (lf 6641611585233067819048) (lf 12684992653) (lf 12684992653)) (node (lf 114912858267791) (lf 9076680867865308987406) (lf 114912858267791) (lf 114912858267791)) (lf 2007157) (lf 3277175)))) (node (node (node (node (lf 22541666230281) (lf 3506557) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719377) (lf 7822320302841473335342) (lf 3288719377) (lf 3288719377)) (node (lf 16174948557) (lf 137449020801046) (lf 16174948557) (lf 16174948557)) (lf 2023543)) (node (node (lf 9961593105864873598986) (lf 8043492064049366286352) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16711622809) (lf 945844442500841494) (lf 16711622809) (lf 16711622809)) (node (lf 1108004270019068054) (lf 1108015258624950310) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 16577847487)) (node (node (lf 14563877015) (lf 9150404799263056248856) (lf 14563877015) (lf 14563877015)) (node (lf 1564857) (lf 639585916427550728) (lf 1564857) (lf 1564857)) (node (lf 6376054863) (lf 9224434994127162933316) (lf 6376054863) (lf 6376054863)) (lf 3490079)) (node (node (lf 855771900802154638) (lf 8043537107742221467678) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8560262142083443769480) (lf 882782497342373900) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104396091597) (lf 3293523))) (node (node (node (lf 109962438312073) (lf 927848736091652124) (lf 109962438312073) (lf 109962438312073)) (node (lf 1378131176279400482) (lf 7896107285733515526202) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1089990970819895490) (lf 945840589646381082) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 66528440393817)) (node (node (lf 82208726765350394861289480) (lf 7379400274593406222360) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1548349) (lf 134151224066086) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 129755526299716) (lf 14564384921) (lf 14564384921)) (lf 3293443)) (node (node (lf 10404369013426501156891) (lf 8043492070646436053020) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 46734143692805) (lf 9127215112) (lf 46734143692805) (lf 46734143692805)) (lf 1712289) (lf 3359023)) (node (node (lf 1474732) (lf 7527091324072197799966) (lf 1474732) (lf 1474732)) (node (lf 1679437) (lf 693632411296284686) (lf 1679437) (lf 1679437)) (lf 16175194347) (lf 3539297))) (node (node (node (lf 24740957921293) (lf 963877534318641198) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258007) (lf 725156514947497992) (lf 65424633258007) (lf 65424633258007)) (node (lf 14295916741) (lf 1107970178647736346) (lf 14295916741) (lf 14295916741)) (lf 1702428837122228314)) (node (node (lf 14295670937) (lf 7822131139562495524888) (lf 14295670937) (lf 14295670937)) (node (lf 16980091061) (lf 15839010924) (lf 16980091061) (lf 16980091061)) (node (lf 8255135771) (lf 135254024044626) (lf 8255135771) (lf 8255135771)) (lf 3178765)) (node (node (lf 33537051025421) (lf 6862999529118679597084) (lf 33537051025421) (lf 33537051025421)) (node (lf 179226167328839) (lf 639588115450806284) (lf 179226167328839) (lf 179226167328839)) (lf 136905372803273) (lf 3440961)) (node (node (lf 15637815465) (lf 7896107270340352737310) (lf 15637815465) (lf 15637815465)) (node (lf 990906280989720716) (lf 135249460641806) (lf 990906280989720716) (lf 990906280989720716)) (lf 132507192074449) (lf 3309935))) (node (node (node (lf 112711552868493) (lf 7600743184681767469072) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639543) (lf 88520081686540) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907479) (lf 135247849472038) (lf 65427317907479) (lf 65427317907479)) (lf 68727329366077)) (node (node (lf 1252047979033116695) (lf 8043537104443686584344) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819292319) (lf 1044950573076250706) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 137455463252086) (lf 8389369933) (lf 8389369933)) (lf 3408153)) (node (node (lf 34636696870935) (lf 8043708243428550230044) (lf 34636696870935) (lf 34636696870935)) (node (lf 119310502125765) (lf 882782497342275596) (lf 119310502125765) (lf 119310502125765)) (lf 16846266603) (lf 3342663)) (node (node (lf 1433647) (lf 7895990182247599030312) (lf 1433647) (lf 1433647)) (node (lf 130855844044942) (lf 693636808537489430) (lf 130855844044942) (lf 130855844044942)) (lf 68727329169461) (lf 3408249))))) (node (node (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 11142328850567662002190) (lf 7822320299542938452008) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5436465169) (lf 945838390623125526) (lf 5436465169) (lf 5436465169)) (lf 139104664576213)) (node (node (lf 918828892453707914) (lf 7379400270195359711248) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8120639529) (lf 9529729038) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748167) (lf 945864778902454310) (lf 119311441748167) (lf 119311441748167)) (lf 114852675792886373586534460)) (node (node (lf 117658348617879) (lf 6641611576436974796824) (lf 117658348617879) (lf 117658348617879)) (node (lf 516157) (lf 5239505895649074839560) (lf 516157) (lf 516157)) (node (lf 16980353243) (lf 1062958370958917682) (lf 16980353243) (lf 16980353243)) (lf 3195163)) (node (node (lf 34636696838159) (lf 9298140883638609985564) (lf 34636696838159) (lf 34636696838159)) (node (lf 128107668906183) (lf 1125976880844161036) (lf 128107668906183) (lf 128107668906183)) (lf 68727060930605) (lf 3260747))) (node (node (node (lf 9740205143287027277828) (lf 1135014318145765392) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11879702697) (lf 7379517383576880857140) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 8707745990788493377558) (lf 1728595) (lf 1728595)) (lf 205616661053494)) (node (node (lf 113811198828687) (lf 7600842263873569800208) (lf 113811198828687) (lf 113811198828687)) (node (lf 34638576115739) (lf 1125988427595989014) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973401673) (lf 13288128562) (lf 5973401673) (lf 5973401673)) (lf 1056893)) (node (node (lf 32437673631771) (lf 6198817663272125448220) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548449) (lf 82472499068936) (lf 1548449) (lf 1548449)) (node (lf 761945) (lf 9224444009022999085138) (lf 761945) (lf 761945)) (lf 3309863)) (node (node (lf 270353) (lf 8043555122140730982430) (lf 270353) (lf 270353)) (node (lf 6107537419) (lf 9224254819355742208012) (lf 6107537419) (lf 6107537419)) (lf 1135039063399415980) (lf 3359063))) (node (node (node (lf 1812045835) (lf 878294296917508126) (lf 1812045835) (lf 1812045835)) (node (lf 1387172460931514421) (lf 8043744288718243676218) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 64327672045651) (lf 1125984577425555482) (lf 64327672045651) (lf 64327672045651)) (lf 136905775554793)) (node (node (lf 97316511015053) (lf 9150287705672744402968) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094074925) (lf 1056818) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 115462009143366) (lf 14564270233) (lf 14564270233)) (lf 3449251)) (node (node (lf 102814874558603) (lf 6862945485923151052828) (lf 102814874558603) (lf 102814874558603)) (node (lf 1459212463857246212) (lf 129751499767816) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 1925315) (lf 3227955)) (node (node (lf 1324087979945549858) (lf 7527109338470707314718) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 7315496973) (lf 1098956382188912654) (lf 7315496973) (lf 7315496973)) (lf 16040943791) (lf 3309923))) (node (node (node (lf 81000833945388945089052676) (lf 963882483530252364) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802102669463) (lf 891801246032773128) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443482325) (lf 14093533222) (lf 16443482325) (lf 16443482325)) (lf 16980599019)) (node (node (lf 14228553880) (lf 9297870665461944008728) (lf 14228553880) (lf 14228553880)) (node (lf 4228341815) (lf 16375619700) (lf 4228341815) (lf 4228341815)) (node (lf 137453719216338) (lf 135255500439656) (lf 137453719216338) (lf 137453719216338)) (lf 3293455)) (node (node (lf 85837127663781805736280076) (lf 7527109337371195686940) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117661570228418) (lf 675616912469835788) (lf 117661570228418) (lf 117661570228418)) (lf 136355549880488) (lf 3178821)) (node (node (lf 1044936280432255112) (lf 8043699237328807100446) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 5302181903) (lf 1062927584633176078) (lf 5302181903) (lf 5302181903)) (lf 16577896691) (lf 3539313)))) (node (node (node (node (lf 4630618117) (lf 3277179) (lf 4630618117) (lf 4630618117)) (node (lf 104465417232526) (lf 8043618180232095678508) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436416017) (lf 108861718052886) (lf 5436416017) (lf 5436416017)) (lf 136905641074869)) (node (node (lf 43432789811215) (lf 6346391609265000529936) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639129) (lf 1098966829294845966) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415255) (lf 1107994367903711270) (lf 135804250415255) (lf 135804250415255)) (lf 1139548161054703836)) (node (node (lf 1253401) (lf 7600842268271616311320) (lf 1253401) (lf 1253401)) (node (lf 499769) (lf 76974940848136) (lf 499769) (lf 499769)) (node (lf 14832803997) (lf 1108015258624950322) (lf 14832803997) (lf 14832803997)) (lf 3326235)) (node (node (lf 105014032031895) (lf 6715371534432717832222) (lf 105014032031895) (lf 105014032031895)) (node (lf 114912455598217) (lf 115458116829196) (lf 114912455598217) (lf 114912455598217)) (lf 13429734148749316948012) (lf 3490125))) (node (node (node (lf 92919001391241) (lf 878297595049787416) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686289) (lf 7379535399074901999670) (lf 11879686289) (lf 11879686289)) (node (lf 185823505580115) (lf 8781695096670051434518) (lf 185823505580115) (lf 185823505580115)) (lf 16712130743)) (node (node (lf 927837191354318991) (lf 7896125277042280857616) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 138001394393243) (lf 945844442769276954) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901717) (lf 15972810802) (lf 8120901717) (lf 8120901717)) (lf 3187075)) (node (node (lf 50031738724379) (lf 6715326497336932417564) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295642878112) (lf 9224065665972369047560) (lf 855787295642878112) (lf 855787295642878112)) (lf 1056849) (lf 3457321)) (node (node (lf 1319057) (lf 7600842271570151194654) (lf 1319057) (lf 1319057)) (node (lf 7181295627) (lf 675618012786769934) (lf 7181295627) (lf 7181295627)) (lf 1957999) (lf 3318163))) (node (node (node (lf 221195) (lf 981891931754414110) (lf 221195) (lf 221195)) (node (lf 16443220149) (lf 9150539933640156676168) (lf 16443220149) (lf 16443220149)) (node (lf 12544308438262509879364) (lf 115459056353306) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1121531563521933528)) (node (node (lf 114908697043081) (lf 6420178589958019465240) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107757) (lf 13288874054) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278171) (lf 134153707094086) (lf 51133398278171) (lf 51133398278171)) (lf 3383707)) (node (node (lf 120407194820747) (lf 7600833263271384809500) (lf 120407194820747) (lf 120407194820747)) (node (lf 116561655931074) (lf 882780298319118344) (lf 116561655931074) (lf 116561655931074)) (lf 66528037642313) (lf 3391797)) (node (node (lf 57727649128487) (lf 8043618172535514284062) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724033677) (lf 107761669537806) (lf 114912724033677) (lf 114912724033677)) (lf 1974385) (lf 3309929))) (node (node (node (lf 86321394720907) (lf 1135023667417153620) (lf 86321394720907) (lf 86321394720907)) (node (lf 1107989974287310998) (lf 1098966828892192776) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 48934106587207) (lf 16375513126) (lf 48934106587207) (lf 48934106587207)) (lf 138005018534075)) (node (node (lf 47830836387863) (lf 6715371531134182948888) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309023) (lf 16778535034) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 135255768875116) (lf 6241869909) (lf 6241869909)) (lf 3490065)) (node (node (lf 14832345243) (lf 8043618171436002656284) (lf 14832345243) (lf 14832345243)) (node (lf 40136939708425) (lf 693631310979350540) (lf 40136939708425) (lf 40136939708425)) (lf 7449976939) (lf 3293509)) (node (node (lf 11068532865974057410572) (lf 8855419026968287068190) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 61029271330831) (lf 8707745986390446866446) (lf 61029271330831) (lf 61029271330831)) (lf 16577880275) (lf 3342709)))) (node (node (node (node (lf 40133315338245) (lf 3416479) (lf 40133315338245) (lf 40133315338245)) (node (lf 1071961176731410574) (lf 8043618181331607306286) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948559) (lf 130851950936086) (lf 16174948559) (lf 16174948559)) (lf 1117027414004367540)) (node (node (lf 9961448981879765196810) (lf 7526983229984559317008) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16711622837) (lf 10066599958) (lf 16711622837) (lf 16711622837)) (node (lf 135804116066455) (lf 1126015363751493670) (lf 135804116066455) (lf 135804116066455)) (lf 16846348527)) (node (node (lf 10330573028833030774792) (lf 9150368770466037219352) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1056817) (lf 9076428662987640897544) (lf 1056817) (lf 1056817)) (node (lf 6376087639) (lf 1126034055449444402) (lf 6376087639) (lf 6376087639)) (lf 3473693)) (node (node (lf 720663361889681550) (lf 7600815249972386922526) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 128107132035209) (lf 134149814779916) (lf 128107132035209) (lf 128107132035209)) (lf 139104127639757) (lf 3195219))) (node (node (node (lf 92369178460297) (lf 878296495806578716) (lf 92369178460297) (lf 92369178460297)) (node (lf 16174686353) (lf 9150512902146787754038) (lf 16174686353) (lf 16174686353)) (node (lf 133605361377491) (lf 10335076378) (lf 133605361377491) (lf 133605361377491)) (lf 1117028513516011702)) (node (node (lf 26939175854089) (lf 6346382606463792283672) (lf 26939175854089) (lf 26939175854089)) (node (lf 1126004373065261210) (lf 108862456250406) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384981) (lf 108864805060676) (lf 14564384981) (lf 14564384981)) (lf 3252619)) (node (node (lf 50031738707979) (lf 7600770212876601507868) (lf 50031738707979) (lf 50031738707979)) (node (lf 1613893) (lf 891787497707978760) (lf 1613893) (lf 1613893)) (lf 1810593) (lf 3457325)) (node (node (lf 12081004712) (lf 8043591150937750011934) (lf 12081004712) (lf 12081004712)) (node (lf 1486246156383649802) (lf 8781325797102559870990) (lf 1486246156383649802) (lf 1486246156383649802)) (lf 1648379043718709294) (lf 3473761))) (node (node (node (lf 84671925944459) (lf 1135014320024813612) (lf 84671925944459) (lf 84671925944459)) (node (lf 31339772698647) (lf 88521021857818) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330785989) (lf 134150754304026) (lf 121510330785989) (lf 121510330785989)) (lf 1121530463204868280)) (node (node (lf 7674638256168252833928) (lf 7379409281792660979736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107357) (lf 15570108449) (lf 12685107357) (lf 12685107357)) (node (lf 8255135827) (lf 129756465823826) (lf 8255135827) (lf 8255135827)) (lf 3260681)) (node (node (lf 981886983818403978) (lf 6862972507520915324956) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1468220762757857351) (lf 8707754990291166740488) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1621361844068098088) (lf 3350935)) (node (node (lf 89464347826477860678582280) (lf 7527172388865490616350) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 130305886822541) (lf 129751902421006) (lf 130305886822541) (lf 130305886822541)) (lf 111225898279994892218925104) (lf 3211631))) (node (node (node (lf 112711552835723) (lf 6346364587667236257808) (lf 112711552835723) (lf 112711552835723)) (node (lf 1515577) (lf 88520081588236) (lf 1515577) (lf 1515577)) (node (lf 65426781003847) (lf 127550328553510) (lf 65426781003847) (lf 65426781003847)) (lf 68727732084797)) (node (node (lf 1252047977422454807) (lf 7600815246673852039192) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819325087) (lf 135250735710258) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 137454926381166) (lf 6241820749) (lf 6241820749)) (lf 3227927)) (node (node (lf 8117414157133615939724) (lf 8043681221830785957916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 99135754527527676485877768) (lf 9224065668171392303116) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 909419) (lf 3227975)) (node (node (lf 15906349229) (lf 6715398561528040243240) (lf 15906349229) (lf 15906349229)) (node (lf 131405532684431) (lf 9224317870850037137422) (lf 131405532684431) (lf 131405532684431)) (lf 68727597867093) (lf 3309943)))) (node (node (node (node (lf 40133852274697) (lf 3539325) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288702993) (lf 7896107279136445759534) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 882787994900512790) (lf 14027432081) (lf 14027432081)) (lf 66528440148023)) (node (node (lf 87420906365067) (lf 6715371526736136437776) (lf 87420906365067) (lf 87420906365067)) (node (lf 1531963) (lf 1044923634303172630) (lf 1531963) (lf 1531963)) (node (lf 1108004270018969750) (lf 1126029657402867750) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 16779231470)) (node (node (lf 101715094462601) (lf 8043618169236979400728) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564849) (lf 78074452492296) (lf 1564849) (lf 1564849)) (node (lf 6376054815) (lf 9224480030123436720196) (lf 6376054815) (lf 6376054815)) (lf 3162407)) (node (node (lf 1318945) (lf 9150341752166807830558) (lf 1318945) (lf 1318945)) (node (lf 8560262142083443753096) (lf 1071933684510507020) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104396091565) (lf 3342675))) (node (node (node (lf 900812294652559497) (lf 954870333855924252) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1378133375302656034) (lf 8043681238323460374586) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 1089990970954113218) (lf 1044919782924927002) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 66528440393785)) (node (node (lf 82209907429036952849072140) (lf 7526974227183351070744) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124085) (lf 135250735710246) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 130855037943876) (lf 14564368585) (lf 14564368585)) (lf 3318163)) (node (node (lf 10404369013426501148682) (lf 8855148809891132719132) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 46734412128261) (lf 107761266884616) (lf 46734412128261) (lf 46734412128261)) (lf 120960776274080) (lf 3457327)) (node (node (lf 30239724216359) (lf 7896026205547059920926) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436448837) (lf 9529769998) (lf 5436448837) (lf 5436448837)) (lf 16175194319) (lf 3162467))) (node (node (node (lf 42333143965709) (lf 963877534855512118) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638307581975) (lf 725162012505718792) (lf 34638307581975) (lf 34638307581975)) (node (lf 16443416787) (lf 9224443978236673507354) (lf 16443416787) (lf 16443416787)) (lf 1702428837122097210)) (node (node (lf 14295670941) (lf 7895918115857467949080) (lf 14295670941) (lf 14295670941)) (node (lf 12684992669) (lf 15972810785) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139091) (lf 137453047332946) (lf 138003542139091) (lf 138003542139091)) (lf 3244301)) (node (node (lf 51129237069837) (lf 6863008536317934354460) (lf 51129237069837) (lf 51129237069837)) (node (lf 118211393167559) (lf 78074720927756) (lf 118211393167559) (lf 118211393167559)) (lf 136905372803241) (lf 3473729)) (node (node (lf 12416524425) (lf 8043681222930297585694) (lf 12416524425) (lf 12416524425)) (node (lf 1062970472298815628) (lf 137448483930126) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 132507057856689) (lf 3408241))) (node (node (node (lf 112711552966797) (lf 7895891089861657165840) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639465) (lf 882794047046451212) (lf 3825639465) (lf 3825639465)) (node (lf 65426780905495) (lf 137447141163046) (lf 65426780905495) (lf 65426780905495)) (lf 114852675792889672658419804)) (node (node (lf 118208171548823) (lf 8855193843688383250456) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564855) (lf 1098993768604794962) (lf 1564855) (lf 1564855)) (node (lf 6241755165) (lf 891820483057057842) (lf 6241755165) (lf 6241755165)) (lf 3424537)) (node (node (lf 52228882915351) (lf 8043735265026314502172) (lf 52228882915351) (lf 52228882915351)) (node (lf 128106595147973) (lf 891789696731234316) (lf 128106595147973) (lf 128106595147973)) (lf 16846282987) (lf 3490121)) (node (node (lf 26941189316623) (lf 9150368779262130241576) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074416623758) (lf 84672461881366) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1675407239156768852) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p28467 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x56c6d585330a72130c263819701d2264c4ed834f09f606d404489a3059a369a219c15b024a03ac5068db91196235c07180e10c1212fc0da80890a160d2420d846b073e17bc2f884330ac609bc68f88df11ca187c4694db98a92056c6d587d30a6614e426184c70112268c4ed834f059a13ec6d3c3db02d2160438c81ef0d961ce26cac29301c132061618277052a0a64147898d131e280e11c82e71b2a09123e9c1ad1b56130c26380e913261abe16c822d065d095612b815b002e004c006801104aa1abc0ad80b30102001c044815b02f60494075808b1b5a280c09787d30eaa320406e8dab097a10ec29984c709d2277a3e9c125141a36b409287d31903038c46b834918c528360d48194940703ac6d6824d02f6049404586bb0eaa03ac6d6824d0fa6038c46a88d70a160ae420d834907b6240e2be854a8fa703746d584bd087614cc26384e9069e27744ed89df085232023aac3210116065a35dc2b30d76065446a812313891c464c8829911a91b3e38c83190d961d8235dc1a9035a235212ac1f504ae056c0bd801700260054045800d0022095400380770d5e03ac092815b140604bc6d681b518c60d4423280dd08ba13a447e425583e207d40ad817b01d6005c009801500221abc6d68255036a369c6dd46af84920384156c29903750956059815b01060ef4008808b002a004c00b80eb024a05ec0fa8a03025e0b0c0f881f903d202dc0d3800b1b5a09440da8dbb05ca1abc12a82ac8d5f144434a42559b7203ac35786bb04aa065c4c746af9206048c50642ad8586002c0008cad055a15cc3aa83b90d9e1e0438886af02d21f4c28085909b770cbc6dcc1a9035a232a6dbcab3065d369e17e8db69407369c501831d065609240ca80e1053226426d3c2b31b4e0c746d681b51b6f264c09188ca9b6b0bcc1594db386660022501cdad036a23c40918a029b5b03846d680e89b6326b409188ce8d6f0cc435b4d7b9af61bd26d7c2991b5b130c6d54123835a131c0914dab835a048a6d4c3310011369e0d482f703291b86370880b0f051206198854a84af05ec00980150016095c2408b88902319d440847219af61c826d2c7850f312046000813f0cc21c343d788109b471b8c3bb4481800612026cec2d10d75365e39186e38fe61b8a3d3c47508e214c237cc57f0a950d8619983608d771a9c280831902d21d6c32ec8170e2514ae35585d504bf0c643f087e30ebd095e0bd8013002a02dc001852b04be080c048825709030964240425782b6005c0098015034e02cc00680031b4a095c16182d10ae6197426584d9090200340598da50ae6000413186bb01060ef41db8d9d0f011aee0038ca5196632a42f786b788ba10f232ec001027e1c2c35d87870775095e006815b1b4a2b1c0018257090303d437c86bb0e4a071a12bc00b04c6095c3ac875b0d9e1b143aa87a70e2605a4291852709ea13ec27f850100021adc1ac8481055a04fc3838d970e1112062b8865d0902369a32ec42f0cba35163cc880d8fe6203235bc0010ee61dd435786b30fa61c1c09f8da30559097e0bd852b02b6004c00a80b3001a00040e08259158e097c16182d11a8a04fc35b8da59b4a022465283d7195936960fc8cac8d6f005400981c104b2000c0e280b30026000438f87230e4a1abc35b86bb0fa61b8c37c809d01ee0eac23683e307ce36946d480829a8b00540018d450e0d36a61de85909b4b001c1b38ca684bf0054009817b0382097c12c80b7034e002c00182570eb21d6c36786c50eaa1c4c0b484f509fe36940e24d978d661adc37a87991b2e03da6d3c59101ee1f4c40486f29b4b000439086b30e0e1e0c09f82ad0af20ee26d1c5710b2114ae0ad8013002a02dc0d380b3001600040f482cd011207ac1de87330e6e1b14364875b0e2e05a429584f504ae03d40e086f501221acc3c183b484af095c12f83189b4320843d3479190421e426cfc8090fa5367635787d30b21366e12881bc9b3335ac0e247c18f82150a6cbc42f090136563a787510d8a1b1c3ad8715063214ac0b441c18006070407a87251b271f6c37c477b8f5e1dea6a7cd4f07751ad635a80049b2311fc51c46bf800a1af635f86bc9b1f350c1ac46c38d861ca26c6c72906ba362e361877c9b131acc3ba835c9b0f202c3704d5f892604320e4c1b11abe07226c2c77b0f5e1c9a6c1c4771b030d746bfc4311afb1dd46bdc80b0f2d1e163f987849af30d1c6bbc7670d5e1ab635680049ab706c46ad4d759a7e1e526b2c1b11ac935ce12d84771ad135c66b3842e8f3b1ebc3ce47c58a8610bc3e28d6f8fb61e6a6b6c37f0ac935ae2a1872110161f026b4c4310482359e3ce87af0e95359610281c89ac7202c3a24d618362096c6a9c5431aa609026afc7210d661d141204d5d9a5e1d1211ec23d0e8a1acc39081c69ab7096c1204d598f8a150a36ec8090db9355e22e80e89aab15cc6a34d319a621e126a9c7c50e931f6c3a44d518772353e00287850fe61ad26a5c3351a95353606280510159352e22e83509a6b34d41dd47898f5e1e226a4c3c30771351e69a83b89a8b1acc39081c49a6b34d43c24d439a6e1e0a6a0c7811a7f20243b34d3d86920f6a69dc051001134e63e08d3790161dd269ac6b70f871f0c2a14d33892610fa698c7f30f8534be40587209a5b06c40e4423b836608ea695c1b30479) (q (ReplayFast.packedGroup 6 0x2cc5158c4a949f1abc0704a338ba216e2484c6af0d66005c009808b1212235c046890b1437089c10749098d5e1acc0ca8013001a002c008890901c11ffe20a87ff0a7d242607580b301c6286c53a824d065e2dcc1138b6f04d60964469c8d3011a242250dc1b514360222515c1b50692022250dc4bf08360d241cf8aad049a07741974a0d83ea0cba357c6b3032a005c006800b00221aba4d6c439087617c427546af81d636ac25e84c70a7202cc04589ad0d5e0be450689d902a128366d584bd098e14e44ec8dab098e130c6d68a0d036a0202357cdab097a131c29c86af13b236ac26180e902a6054433682d305691abe6d584bd098e130c29c81ad01d21abc506808113b3001c1b283fa935b03ac6d584c7098626b411383030a92093407449ad93b2024404789ac93b327640468a1a941b2dd44ebc331069d265620a89899b660fea471c33106a11ffe1be83fa8f1f014c040474f8d9a1ef2359c08b0d651bd66b186f48e671b1c3ff46cf82c61aee2988713102e1eca359c1a901d60c140ce4589949e28ac51986a90489095e2778256889f1b3c0b0444b902e1cca12bc517089506560d380b9016e0054009817b032a095c04580eb024a0c74506844f11960a6c472829311a20a3446986a90a2a1c4419182b28a2b0b9c122444f864609dc092800d00020a5414c828f053a249c4c7898d133e036c4cc85fb095e098416382bf131204e42528707132a1acc27b86f504aa03da130c6a9048e1d3c362875b0ffa0c64130864084af113c35d831f02f6004c008800b001a069c05c80b7002a005c09281950c12095c45988d71196037c46e81b5119a145446c89d709ee162447184210ac217942c0878e93af0044005800d0026005c0d380b9016e0054092817b032a182412b88cb0d76113c0da88cd058236fa28ac17b00260044005800d034e02e405b8015002e04940ca860904ae22cc35d831b035620ac64044a58356144c03f8176889f0044005800d034e02e405b80150026005c092817b032a182412b88d1037a1aec18d817b00260044005800d034e02e405b8015002e04940ca860904ae22cc0d589d711ba12940bb84ed0a12145447088e71b821a9c2fe8dbf0cb61a0c40c86c70f46136422744a582f6004c12b8011001600340d380b9016e005400b8125032a182446b80eb0d760c0c6d8809111b622cc0d581751b8636fa225c4a5085214c422587b30f43205c3d04dc3882a0b9417f88d30a7e091426286a911c91ee636587b90a61370635d82570022002c00681a7017202dc00a8013002e04940bd81950c120afc6dfc2f911a9275e35d831b02f6004c008800b001a069c05c80b7002a005c09281950c12095c45981ab1056143c0bb807300111aee0bd80130022002c00681a7017202dc00a8017024a065430482571166275c16d81ab119620ac04580df11ba06d4466832f046a238c35d858911b232062898c8102ed162627b85890f1d320603a80088d770044009801701d6005446588b305b606d4466812505821aea4ebc17b00260044005800d034e02e405b8015002e04940ca860904ae22cc4eb89e385be06f23c7c1ef07961ce43dd878e93af069c05b801302f60654008800b001a02e400a8017024a182412b88d1116606ac46b88cb01d60cbc1168235044e23344718db1058e1aac04888db13ae05dc276850f0a26145446e88d911ce17f42c581ef0d0e1cdc3f1881a93af06ac0ba84150a7e268e25f80e68ea3202c37a4257824a03ac04581978352065a122c2bf04f208e418c825704891cd640b874e8c1303ac04581ad1b56128c29984c3098e132425e8197132627744ed89e112661aa406c89b50bf60a0c0f5825509ee13e44eb89e305c60cbc0bb82e500fe268c163847d848e0c6412bc74f102e1d6a12ac6a908a21e8436287b30ffa14c423e864083d708b44d182c7048e1d44363873503d506560bd812501d6004c00a80b7034e022c00582550cb2065413b831d0646283412b88cb05260a3446888d30c120adc388425786460c7414c8c81056e26420cac257032a347a6ddc2ab11a9347e0058b788eab04fc3cc87098fe61c220cac011002603ac0ca817b002e002c00681a70172005412a875511ae232c6df8d1f06360c7c32c815b024a06d446682b9059a23540718dbb109536fe0088013032a005c00a815b0166022c00680e111ae232c0ad81b50112049412680e30d760d24425c2ab19491d560ad80eb1b5614cc26184c709921d5407489e10636276c425865904a20d3c34889e30bee33026dec31f063615f40fd4dbb88ca0d2423488d909fe05a438b86c90f1a0f2c2c0869511ce161447184211b7315842f242558016095c12a8b789b4f15f42d54d1f82b60382642c5630cad280e47385f911c91f4e2be85a88eab056c0758dab0fa6128c26184c7099212f44d189dd13b6278416684fb0d5205a438987150d8a1b1c3d987a30f4e112a304c2c9140515260d6832e886717b42a54195824a022c0d48755032909560bd812501d6004c00a80b7034e022c005825504ee0c741918a0d05661c441618c8111960a4c14688d11406234a12ac25504ae056c0bd812501d6005c0098015016e069c059808b001a002c0088433064215243aa88cb11ae038c0708609097e06d4044850b069211ac2f88c848eab04943aa45498a92) (ReplayFast.packedGroup 6 0x1acc05981ab02c209dc0ca814b119623cc046808f11d623dc39b8415038223e430484a30a6612e426288fb120203cc477828b11da17ec12a84f70b1223d20a5c14b0116113a0a3c1470011052e14681950116062446988db02960234079890b03de244a0a5c1950312236c14688d305360a4c1918277034e235c46888e50d52145438881eb11ba12bc2fd8261058e233412284b911be095c12a88e109ee052c1724245882a20ac13c847d11be095c47041eb8312236c0e0c4150356143c25f853e832b022c14c828f053a113c0ca8993011a27e20cac195034e131c06d81c1011a27dc42880f303d627f20e0c41508fa211c4cf8999133a07ac3548257133506560ca808d011e27ea0cac98b0122265a0b0c0b30d66005c00980150172069c006801102c20654465808d011e23ac47b88f301d60e6c0e08609097223ec079824511dd182647c8415105a11f40f588fd04ae23ea0e0c8f3097e07021cdc6a90c1224020f5c41503560d7c29f81eb0735182620a86ab11fe172c11586ce83830704479419581d636ac09184bd1326282404680f313f20914500416181661acc00b8013002a02dc05c808b001a002c0088161032a286a2a4c14900110656008800b001a02e405b80150026005c35980b302c206ac075819505b615243ff85330972131425f8609044e1e9a304c08d034e20bc489891712221aa412b860912291ffe3ff808d01d6069c0458a2b03de244c06f8911082a11f448a82570d4e1aa448c89170c1a32122a4c5490fff089c16d87fe8a9320ac0d3808b1456152429984b9098a12fc46f88e511ba1aa412b88e10c1300240a4816c8a9310540f788df0c12239435485488c131054642860f08fa183446e88e111ce1a9c12b454988fa238412b80df11b911f60d58608832b0044005800d017202dc00a8013002e1acc0598161032a11f42a447ff83561e9e181832e8c13142429f447d844e0c0c23e4549811a06ac07581a7011628ac48384150a92128c29984b9098a12fc489891712220a0c2fd825509ee24342c4c7ff07ba01d44c44549882a02340d3808b0a92245c35481ef122616240d5853e8b131424287891504ae24420f7c41503dd1526046882f0ac609e432a891301e618bc46941958022002c00680b9016e005400980170d6602cc0b0808b132a065223ec1ab069f278c197419581d6069c51589a303290b9625288d8832b20ac0ca8279882a06ac1af853f0736143c0f5c51306a1065646881ab032a2394141841511be12a40e088dd0bf60954276853e838310540d5850f0a7d065620a84c50ac632141cf818788d2039a0b0c0eb034e36ac09180d901b6128c2998539099212f40b0808d030e065411382e5048a07040f58279050628d2122c2fb04d507ae0e081eb048a1aa452880f314690b9616b82f50a9109161228589057e28d42fd847c83d728bc0798a3c8383289c0798a2c832b069c50e8a1f10b2284c51185fb05061aa412a825709ee288450c816d02d60d3c1ee416d935a13a20b0c0eb1b5612f426480db01b2048c0ad89dd13b618244da89e10bf605b414186a903d6095c2a489df05ca052c4e282bf08f902ce0598329063a1acc0ca8013002a02dc045800b02c20704465808d041e23aa39bc41506521aa4355890111fe172c367c55d0bc5070613b808b052a0a3c14e81c1089f0ca418e820e8383069c227808d030e27d44a281c113fd113e493898d133e263c4c582c90d520bb422741c185921aa422741898122023c467416181660a646ca40b38d66065407580170026005405c81a7001600440e080b311e6264c4a48dab0312128c26184c9140e282c27d86a90d9d02ce0e086b3032a03ac0098015016e02e40d380b30116003400580110246232c046808f11d6058447b41638bd2152a0b0c41501d6048c45a88cb02c203840718b6f11ea13fc0b187170d921e341e58581049a06e4362c22503f5058607581230d8a05840298a4f01c51b1620a82fb11de03cc47d81ef86be0fea0b0c0eb024622d40708a7f11e20b0c0b087130e2e1b1436487b30e6e03ac09188b501c229fc47882c3082a038c52787a711d202240f783490a1616041ed47a7882a089448d82d900ee0cbc22e88f507f62abc52b84ff06be1e9c47d4a7f85a60aca527c4bf082a36cc04186af86920e6a0e0c6b3002e004c04586af0382286e46b808d121626561818a1a9213014c00441c1949e0c8448486af0d6603ac00b8013001a002c00880e3097e26540298a7f05ea055428181c1082a14fa0e0c6af1212038c3598a4f0022002c0068013002e03ac4ca805314fe0bd40aa82fb03fa0c8418f8015155a2e740e08b7c955b140c25f853f071a079a53fc4bf064203ac515841514fe0554281853e94ff0c8404582f311a632045ce825916f92656045815105ea2654515ca2b11b5293e52789090d5e1acc00b8013011600340058011143602cc0718aad01d6022c51588db1ac6093453f4d63865a105425f808b03ba0e7c640c4650ffd29fe6408a7f065d320620a83fb16eb0dfc0f34b6f8692142c1ee4aad836a1e3a515c091011e36c24c4c41b1311236e46d808d121d1d6e3ad831892372dd45568a0c92131abc35980170026242451588d7011a0c0c48541c184b20704047891a94571abc5278195001a002c5158b7094eb022c02b4a2b81c6))) (q (q (ReplayFast.packedGroup 6 0x2ab61b6835a94ff046401e4a5786e20d6a528c1cb0371293e31d8602947b264c2a14a3587ce0edc6a1835c945f0d344718369088228b61ad8a2b9afa10b2513c00d0d7d288e35f8a218e9634aa50fc18d0151286e1578a1a943b107c06a4a1b85620cba50cc24d0379284e332854a8ffb1ff41728682941734ac30187b70e850f561ea88e28b130f0c2c44a0986d20d6a503c2430c2d28061b7835a932b26541b149ff8996236a4fec3e3029527e626c836306ca0f8c23689f78776369440449f585c21a524f0c42d1ace34aa345c5e90d1619c24eec1fd0b9e17324edc3bd08820d2a034c0b500161ad436f806893b3014c6d449b58662058a4d6c7c113471c4c312499f8afe0ccc0b1499b889210b24ccc11901c51cfe39f86c0932f05ac043499587c60eda4c9c79d0859263e6a183b693170edc1b483bd069923ce6d283b891e310b46ba834691b7014c4c548cd8666242242cc3c7076d202e3a6878a90131364218480187ce0d723f9c5d30fd718243d940b7834602da3f4c40f11e11dbe0d2876e8f7f068c3df43678d4e0d9a3f1c33513591f6e0d88d728fab12c442c4165834605923e6c05513b106260c488da8f77068c6ce47af896223ca1a8c33106a11dfe35388cc87371aa41cd4765851a09aa322c6a90c89190e354864282cf068c0b340bd834e02f2320c6a90c811a0635386808187069c06140bf834e02fa2ebc6ab0bad045e0d28116822706940894111834a044208ac1a502291a0e35386828d0f1a9c343467f8d4e19fa342c6a70d09174e35585d28e771d9439d47578f761dfa38ec7bb0e3900163ab80048e9b1d5c3a6470f8eae1c3a36dc7570db51c363d7870c8df71ebc37d46d98f5e1b623c6c7e30f191cfe3f1873e8f5320043d447cb8fb61faa385c7db0e151f1e3f987d48dbf1fcc36f47bd90161f32369c80b0da51ede40487e88f6b20243e545438f8e150a298c7bd0a611ece3db85308f631ed429847618f6614c23afc7b10a610c663b083188d831d7c18c40058d820012358c6b1000926361988d3a8183069c060423f836608fa0e3c1b1038d070e0d881c2838b06c40e2418b8342062a476c1af11d923760d788dc90a3069c428444f8d56113a05cc4bf017105260d5814891d3106c5b740d7835e035a068c1af01a103560d780d4869b0cc41a640d3835e034a0bbc1ab02ed06760d4819c833306a40cc443b866a10ea21cc33508710d2e198834a86cb0ccc1b2436386660d8a21ec335087910fe19a843e833706a40cd4763835e23a2367c3310d9d129616f84a48e5b2004396474f863214c43a78762931705ac0ab47598eb20c624c4c3190eca1d8a4a9c18d015525261fb814a928b01440628084923706340ac48f980aa23e210cc20518c9084e109831f043124660278821878635522ddc5750b751cf6410873c848b06c41224917836635a2319c1050c66041a48acd370e891b9e3d786e68f5718ec31247938f261f8c3d5491386ba244631287790feb1f6c3fa480f8fb6203a120c1b3048124366c68d2c8fb31fcc3ec490b89b2360a483c1b31aa51af600286bd0e4d1c460d987109203150c00286bd0f8d23fe0c6810c91fb0d743bac0050eea202c35848fb9ad6071a47cc18d01611f5e40587d68f931f242a148a5914a22b404a889691ef06c46cc48f5811e02444d848f383460a1408b48f1803e087c02e84f68c0f181c2a548ed845e034a475c5770b720edc3c487dc91d3109411b80d491bf106c282853e8bab1aac2ea48dd8846034a46cc61111a7143434848cf845e07ea466c2d10d091e9e29887a703150d462d1835082d3069c02f84ff02d1232e0d182cd00ba05a245ac5eb066a117c21e476f851212d4298876f0225032e06581db0075091612281c6895f069c14484b5095e0302143c28703b1216627d87288ddf1eec37748518446104405f47bf8a021efc4178686908f0ccc1c0834c82cb1404168868702ca20be40e87198f761c62416c5e70a95205e1a483e08f470ccc2f58d3284bf097c2eb46c7870200e2226c8190d8e1e8c226404181ba010240ac5010fff068c0b447f1834a14043df472f8fc61cba394c1a50e511bfe40086fe8ebb1d7418c44f7834a13da3f0c6ff10021baa3a9c8210ea51c0e3dd87028f7f0b440b4439b8bf20e6a365c6cb034a1c0c08b47a78e361ec23cdc5310edf1bfc40087b48ddb110407146c98d921bb238dc8210e351d9e07f80e28e6f363c1db4729822e187c0b4471f8c4e1d14389c80b0fe11c461558d528d731ae4002423d836208f2382c11902111b4619886d08de309440dd46d188d20d42367c39506991b3636686f08d7734e42a146b38f7e150a357c5431a620eda30fc713102e1bf2304c6c90fc11626006834289ef030c257c6eb0d8e1bfc08b407780ee002223ecd3f0ee5113e11184110bad0e6e165868686cf0b4428086450d0e1ff4172c81710290b1e3d7876e851f1b34382427d8a861d9c40487be84f301341db415980aa056213bc43104c300143cd87db0d71095e38f825590121b42122c7291b160d6a0f7c493029507ae02a8008829314240a481768383157c32b4195832a0b141608952832b2534167897482c312a4354827d05da187c18c86430e661d720a5c33306cd02e620d86ae816f1aec0b440b3802e004c00a80b70172069c045800d0022) (ReplayFast.packedGroup 6 0x3ad40834f5d88da041a7adc0011e353d6623c8259122d3d5e0d781a9015536166c283589eab0da401c4f53809a2a227a8c24301c13d3e0d481ab064e0c840218f4f15aa3bf64d38efc9e9f013c5554f4d8c8e18527a5c04914f5164633a85909e93044c37f875c8c3f0c1c184861f0ffd3d1e16886829c1b38341204f45888203927a1c1f903793d0626d84309e7f0e2c1b148ed806e00f421188ec90ff226c076887e9e7b0f9c47e4f3b851606ea731c5771cc53ce611184110ba9105e19985bf082e0fe23f0c289096a04543f080c09e6f12e424c4f35811a0bc40c54f33877e0f043d84f31851a089c0f34d7589b610ba25fc4bf096e0d92506c1f703e60cba46cc1f11419186e6ba834485bb0b7446c435186a2186a797c3c517113cb625d864e9e5709540144f2988f210b2751c16b02a11f7675187dc9e4f0e7c1b24f258882039a791c5070d253c8612481b69e3f06cc0d88c609e3b0db41a14f1b88923c0278cc2ff0d413c5e1e283429bab135c6ea4f158da61da41a24f13837a0a4c0dc4f1184923c3a75fc42f1d7e293a787c1df03753c361ba83429e1702d401444218842178a16cc1b905b206ea784c49702111b6e36d87709e0f0dbc1a14ef58c763bd42ad4f0586da0d1246fc4b911bd36961f583ba8dc33694218462b852218ac2a5409d87761b8404e42d5845a0b541974f0383662b12780c3471aea10ba77fc4791b013bf615a81509df706ac0d680e29df30b742ce88d911c53bde2d385a905ba14443484ef58ef61f3a2a0c54100161ac2779c57909ba0eea73ec1b104b239f2778ce030c56240a318c6311c053bbe25d86549ddb15fc0b14eeb892a17bc21d4c8585363212774c44b03d93b9e14185f90c813b9617085a30d253b8e11b80d69dc307542ad8e97038d3b7e2f08edd8d2615fc76dc1630d293b6624b814a8c3f187c0894ed78992195a76ac3d706993b4e1818ed18bb21732767c087010608bc06a4ecd88b23b2e07480e3052a36aa764c57b07b20aee2ec85a885730ae418d82ba9d8f3acc4f94ec5825225d2761c0450d7d3b06302842f1d7f1e743f64a518e9a08fa2c7c55914a2163a75ec1cb0375230e49d80ed118522e649780ef11713aee4bd89e7024e29024d3c4e502a5268649489a7025e268275cc6c90e2d23ee0d888fa9d6f07540e2495380aa254a75ac49704d93ace5268127130d3a460258e909d63124c21f4eaf9b0e026a756c4d9085d3aae02783ba9d531ccc3d84ea79ab21d24695499780a6265a752c16b01d13a8e373809c9d4327344dc80f111a93a7e22f843a9d3b15cc357467d8cfa1d3a6c7c3e71b1e09e274dc46913ad26b612e89ac9b3f010c00445919b3e164274cc25b121935c66b8823e9d2f1b0c3e84e35839638d274ac57b0a953a4e515835c8c4318ec3104e9182f60272747c77b06b13a3640786629d1708140e24e8985ca1d82743c1b30a853a16709855a9d07135c2184e8183621f0a034c04500d139fe6b88d2a9cfb1af40e34e7b8db61df273cc6eb1cef1bfc08b46cb8d960c6273ac57d02c539ce23e83589ce3172c352429185221952737c17705b6039a736c50309d539ae16f81fa9cd317c4272843c8eeb1dd41ac4e678c76155a732c3690ad1189631c86249cc70f941db4915922a34aa730c36906c9397e54f832e9cbb0f0c1a383b90882132c21e4e5b8ac6185a72cc25b038d395e13181c69cab11b4220843a8b1707a40de8243077a162c729c8e308821812728c4e51bc9393e1298d2c94a307a45284e4d84ba0902725c3351211392619a81ea9c8f0b64112832e9c8b2a0c1974e438c76156a720c4490c0938fe12d8d2a9c7b06e40e581c49c7710742f24e39878e0f0c5be4e378462178271ac243037538ce12d8e2f838e072c7174e3183c606ea717cddb037538b608c80e69c57072c12981c69c5319f4279874e9c4f046401c4dc588f63712712c47706b5388e1ba85889c431e141dc4e1f8526079a70ec2370159386e12481ba9c33107c4764e1783c60e2c2b44e15885a384e1b4846d06c93846236835c9c1f124c0f78365082a0d946f283871bd5265635a8ddf0f0a2652706c7490d71382e2f8843d0876121c6f54e0987e636fa703c2ff0d49381627783469c070a443294e0187e60e0c1b1498b8be210ea13ac3e7131509c613a831d04e1262e4c583589bff04d404e4dfd88da0d6a6fdc45b13ad37e60ea81c69bef0dfc1a64df588b210f26f9c5f108ba10ec21e834b090e0dec6f5499586d226526f8c4cb08da37926f7c45d13ad37b614d865283cb07943294deb89be14fa6cfcd9f0d6537a628686709bcf116c21d4de58be210fa6f1c0c7010137861b483629bbf35dc1a14ddd87ce1dec1ae417182e205426edc2431a55376600686b49baf105c2f04dd58776374e6d2842e9ba315fc4da4dcf8ba215626e6c29f11b505ce0a981ab02e614fa4fbc4d913ed372e32985669b930e544eb4dc7888210ba6e2c26301f935066a083429b870e044eb4dc185121d3a6dfc37b06c536c61bf83629b3b0f941ae4d9987ca0d5a6cac2631a59362e3a880fc9ae71c7418c4d439a860eea4c9c9930fed35a61bf83648d771aec1ad4d63877a11044714d5387861aba69cc9d7069a12dc285853e9a6712ec3294d31899610c2640c1d511ed2dbe1b4844113ad2abe3128553038d)) (q (ReplayFast.packedGroup 6 0x1a5c577467b89061a5233bc53d065a19da095c265024e06bc0d4889d0a7a0cb4095821d044626c44f786778b821782095c265024e19ec0d781a9113a0b0c7cc80bb0a76067c4c4875d103e1bfc34089df0cee26dc09589f1190a17d43068f9b0d0627ca095c265024e06a433b89b71f3206bc44e819f0cf60b0c3ae86ff06321a044ef86cb13de1c644c487a5103e04ac78183270a6e1d6434a85f50c2227ac27d84508cef067c13281270cf60b0c3ae86ff1f3219dc08b4451822e05a422880131bbd1d6613282c3024e02ec0d481ab1f3627cc3bf86830bf2161c4db81b513411b2e29e832d1b711a0600f81168cf706a435586a913de3e544f8467783520994093884f064e14f429b832d0cee1aac35389ef1dbe27ca33bc2650352049c7cc81af113a007c4ef82430586067c0d5853d0a6e0c6438c81691d7619dc69e89ea8cef06ac0d68f448a3f007411086ca84cb14dc19381ab04ca261c34986950cce06ac421816289a32b8456c85d115b9120e1908667105a3e22132c1a9035624f417581af111a3e6429e82c504ca2614268854d090612d414486a7035606bc44681a9127a067c19089890eb2201c3f3873d0c86187435285af1f3a14ac4c185bf0b8225f44ad808f040d134614484b50d4e06ac0d7888d033e14f419683210bca260c111841113120c64403870309a2190c295861d0b5e1a92268c81f03560cb429e85e5130602ec0d485370a9e25dc26886810d0a17dc27e897f1a7a3aea268c1ab065a14f42f289830a9e25dc0d7888d082212d414486a7035224f40cf85851d76134429884d582fe044a268c1ab0a7a14dc27c8d3d12fd120e10f821d044625444ad89830b8238da132c6730a760cac19082650d4a1a84329857f0bd219c2132c1a9035624f47cc81ad0c5e18b44b1810b01e303b454c40bb835206ac19081ad0cb21a84132862f0c5a042c05d84831f3203c4093898112c603cc54c40f1835206b408589c113da03c454c4483835206b40858537064e196434981af033e06ac29e832d139e22ac526896f123e291c51886a70a020b4407984ab0a3e09ec1778aa10cea2a9432385e51492088c208874e8177196419086a10c3a1a8c29b83270d2606a40cf81ad09a2136c26a82a5061a200c35380bb025219e475089cd09561ec43d4848281771a9c0d481ad021606bc0cf81ab126222144af896d01da09ec17784ab09062a843d68da10cf60a3c3ac875f01760452152c1a9035619da132c537064e196434981a9035609941528677826a04bc32d8942854b196419086a10c3a1a8c0d781ab12aa0a9433b867902522214208840712e216fc4b44677861a12d41448537064e196434988030d4e135426881af033e06ac29e832d1d521ee42a688050bca190433b874f0ea604a4442822312e11d4e0d781a91126088c4e842a58a6e0c9c32c869310060c3419086a30b5e1a8430e8753054925560d481ab13a604a44b94803835206ac7624753835e06ac33c812905e222144ab84110b8225c233cc1af0352224c208840713a216fc4e4430d835206ac0d688bb02522352152c30b06120c3426a84d10352067c0d5853d065a12d475487b90a9a20143f285e50c8219d42e989d1025225c2132c65906421a8c2d786a10c3a14dc1938693035e06a40cf853d065a06b413285e50ff60a944e788ab149a247c5258a490d4e0b4414484b50446104433c828f131205f408942a5835e06a40cf82a505523e6409389f113e622743a989ee8ff706bc0cf81ab035a25bc4c38985111a23144c182a505521d4e3538289096a088c20889890cf3201c3f386410cea174a132c65906421a8430e86a30a6e0c9c34981a9035615347cb82ab054a0aa433c82650c6b261409389f084cb3e6430e81af033e06ac3548289096a190c3fd8803100e1d4c30489891f3e3aa47d081270a42147c0bf888d12fa2604132821d0b9618d44aa4fa18b5e06bc0d4889d1e7208744f785c113613e7e2d781af03523e74093889d1e72101c4f785bf13d13e762d781af0356223479c8407130616fc4be46798a6e0c9c32c8693035206ac7cd89870cf22b727cdc1270a0227ca7ccc1a9035606b4470812711893aa63548289096a3aa43214f978b5e06bc0d4819f035606b44e788ab149a25bc48f8a4b0d4e140414484b50c86200c40286091e7229242df8a430a42101c3dc4f958a7a0cb42af85e49f270cb419082109f2303047c7c6c90d8135ce076827b1ae6062a762cec513a936667bf877d06b1263e1f289d711c60da41de898f1b311a2e282868a9e4f3dec7934f8d8e1204ea35dc36d0d753e2e28481769f131a8477686a49f0f040c0cc460f852e183c32b4f85845e035a7c1c4c308d53e0602580049eff06c400249f7809e27da7bec577009a0fac1dd8d4f0f0602cc757409d87d6081404e4f7b86ca10540a54f7982f603d27bbc57d0bd21a243384f758a0a0f7a77cc1f91e860f5c2d48ef90b553dce1c083649e0f00347834d4f87d6353a7b8c44101d13dbe2248a4e9edb0df44eb4f6b86860e8c1ac4f6988a6275a7b3c56f0d6535162178d450cc13d863e187d914653d3e29b8f4f084e13a47a98f4b1ec63d827b2c37f0ad13d8e19881ea9ec306bc0d580430102010c0fc8f5f8a7a14dc1ed8f5e9b1336243cb4f5f835e06ac0414eb5865606a419081ad020a) (ReplayFast.packedGroup 6 0xc340e18955096a0a2430581a903560604498812d09ea06bc44980bb1e06067c193853d0a6e0cb419085bd0f7214c4402881d07c2178435289d10c3a171c32080130bea1a54401877f0b0624021f0c60b02560c340e18955096a06a40d58181126213d40cf85bd0a620a3c36687b9100a0a240d78893109214f419683e1139217542f286770a9a1d744d586451006087404885f70d0202fc4e58483138917560d481810b5e182c095830d0386255425a81ab126213d40cf85bd0a621ee43f28289025a06bc4498f0313a21d4c2e985c7002615cc48043e18b5e182c095830d0386255425a81a90356060449884f5033e16f429887b90fca0a24195832d08a227443a983e10baa15444c885c70c7b00440f345c7851e045a2dec4d302550f862a6818103522744095830d0386255425a8289035624c427a81af1126212405d85af0eba3ce440187e50fbe0b4438c82e50ede1dfc2fb85f90b0a161c4e589b3138e0f844d044518a7a0cb42df85e08387182c0d48181109204ac22885c70386145c2de460b8352060442480bb064e14dc3538a5b0cf627522e3c1a903022124095830d095616f639789cc890706a40d78893035624c429e853700b2017c40b89c685df14f419682ee88a306a40d788930a7a0cb4208840f13a22714177c55d0bc9070e09581a90356060449884f5035e224c186819f0a7a0cb43dc87610a622074398865d0f420a3c0e189d10bca3e542ae8991138a0a1434041c3825606a40d58181126204b427a81af11260c3405d853b06560c9c29e85370b9e088c0e185f50d2a195c401854d0efe16142c389c713420bbc4e583e113660a043f8868100b2205c4e243e1835206ac49882d107c2016440a43e18a7a14dc1f081b5069215a2177c1a9035e224c2fe89b3036a264400e828503b1070e0d481af112606ac4988f03064e14dc7a389d50d2a182c30689cb13660a04164868108a106060c081af035604ac09488851072146c05d853b065606a40cf853d065a070c4b885e10cee16fc2de875d12ae25a405782ef100608740468407151a2a4c35386971dda2a443298a8f12aa18f431f867c838706040d5812b025220e418680bb0a760cac0d48321035a070c24185c712aa1d64397895f021603b455386970e01171e2d781af035604a44428957011a104411186ab0266146c1868f03033e12d42e387b90ebe14c43a087e50e361b3410485d51e6a03042a880ed038e004c35e45c783560c9c29b84f312ea1e943494483825604a40d581810642120a0e1c181025604a40d583210386120e35286a30c3a120c4aa85c709e625d43d2c66705dd171e095830d096a0a240d781ab0252221420882230d56060428d819f064e14dc754874f0f72154440289470c8217d434a8803032a0b2c26ac1b512b9120e19086a5035e06ac09488850822088c35588390a360c3419581a9033e0c9c29b832d035a1d64397895f021625b4076827b154212ac55185d11cbe191c34a8aa51c52200a0e1c1af035604a444284110d5620e428d830d033e16bc2e385cb12d2023c17781c312aa1d64397895f12da03b425587a6838712d40e142ef835620e4193853709e613bc4ba896b04cb181c34a41c3835e06ac442841104461aac29d819f0a7a1ee43af85310fca1e4436685d507e203042a6854f06a600441ce8964830306bc0d5812b0252221441c8133061a02ec781830b030205f417882ef12ae257c33b875912e2255420887e1003a004c35f872703863e4c56086970f4904ae0d4812b139e120c524826505e219dc50b4265835604ac4b781a9139e218429e832d090629242f0875d1d660b4428081ad123e099452584b50512135429e832d0bc206bc45581a9139e067c33b85bf142e290c10e8521080e1d3a3b7c7fd0c891d7619385371db9120e0d6812b123e099452584d5035625bc0d788ab0352273c0cf83270a6e0614759869309061a52396c01d036a2812241c8610905061611184b505120b44396818502fe3d22396c2d10a02104411184b505121d3c0be876e84cb13540958861035a247c132827b130d135609588610352273c05d81ab064e14dc3538a5b1d66199c76d4265825626dc3d48265035a247c0d5896f035e22ac0d489cf017614ec195819f06321d6c3ae870305ca1cb426a8a05003a1ebc52287ad0cae15340ec44d5825626dc3d48265035e22ac05d8f9509aa104452449b790c206a44e782ef130f1d6451847a9835604ac4b781a9139e0c9c29b82c905a228a43d48eb289ab06b448f81ab12de06bc45581a9139e14ec0cf83190eb61c0c1728985147e32143d68a4509f612c426a874e930b1c0c25986808f5b17d43058eb30a021a0a132c1af115608841118a051f2a2922095c1a91f320994093884f025612ac25a89ed13e21cbe29d832b064218b4380cf890ca50a1e0d4884f05ce1d644e0412b8352099409381af113a213c1618f99033e04ac4ce801d04420a143d689ef0d56147c17389c10eb227c42a882850442007408b87010e5e0a1a28fc2850a3d1eb60d781a9113a067c29e832d0bc216fc33b89e9015e26c420388f505d229547c8412b83520994093884f1f3204ac13d828913821d644f847a98c1a1a523acc53b064218bc7c48e028257099409381a9017604ac17482e7136227047c987590f4b0cac190826c8eb3)))) (q (q (q (ReplayFast.packedGroup 6 0x218427b811282bf1b043a786c902be02fa089c1ad123e14b42c886a9035e22ac0d489cf10c2134405d819f064e14dc0898a49030a29342c18690822706a44e7886101760c8408982f1142e17040b4c6a30d4a05762f68902822706b448f852d0b2212d435482c9022605740d788ab017616040cf81ab0a7a0cb41b3854d0bc6161c4c48169103e283c02e8a85011216742db85010d0d161e0d788ab043a170450b43678d5216041b38645149a201c2cf8989043e283a296c2c9022605740d788ab035a247c05d85810a760cac0cf89b70a5a296432b854d04be29240e0855d140a00fc00e8a6e8a5b2184293c0bb09ef3ddc2de42c9835a247c430827b0512161c0bfc7590b21044e0d6891f10c202ec29d83270a6e17d41648a4d0d22044c13d82890b0e3bc42c84113835e22ac0bf8a0f043e05740d6891f033e044c2968527096a232c2c88719136e0c62089c0bb064e14dc2fa82c9149a1a442be81af115605fc50781ad123e2184268853b035206ac3f48a3f022613fc27d8ebb148a0d2423584b18be2152a089c1af115606b448f817f141e1fa451f805d043e17d40ae81a9139e134429d819f11961ca438a8719003a1bfc5028113190a05f42c886a906310b260d788ab02fe283c02e821f035a247c0d489cf09a214041648591096a0a243dd817d0c3d0b262fa81af115605fc507821f09622924353815d035a247c29d832b033e195c4db81c10aba281451f8285130a0c620bfc5f502ba06bc45581ad123e06a44e784d1017614ec19582c90b6e1a9c2808169062608841118a05149207042d08591148212d4206805f0ffe02dc38a817f0dfe044a0b4c2c90b6e06bc45581a9139e02ec29e84b114921684520840d00be05a436480bf011602340478a171486170c1fe4169835e22ac05d82c90b6e12c452485a11482057438b816889631a9c0ae81af115606b448f81a9139e218426880bb0b0214ec195819f030a164432b89b70a9a113c3f38989059b09ec3ac8586859305740d788ab0176167c2d18a491482017c27f82c90e2e1ffa164c1af1156104411180bb0b0214f4364860910a2174c04583eb0b5e0ff4521415d89a202ec1878311059a057416482d1141e28a4526859f149218fc0d788ab082206b448f80bb0b0214ec06184f70dde12c425a87e5148a16442eb854d0c1d18fe5078a29035e22ac0d6872d123d097e111841104bd18d60d581af111a25bc26880bb043e088c4a8859f0bc9184620887eb089d18362fb80bb1eee06ac305c8390b7917de05d8f7709a206a40d5812f026a20d42de45e5835206ac4c1812713dd175629e832d0bce191c74a85e28b7b0c8435186a10af620b22c8c4d10b22292a2dbc4d1035206ac7634591835206ac31a458789a206a40d58a31137204a44af45838afa284a2a8c6710bda39c22a7c57d0bb2152c33285a489a306a40d581551555120e1f18d3488a3088c2e943e1844610443f942ef896a370205dc1a90356055405d8aaa85033ae4061426583c606e20c0c7d70b6d04b637083b8825715c42c840e588ee3a6205dc0e50b5e16f40d5812b025a04d40d781a9025e220c0c0893f08221aac41a819f064e14dc0e180bb1e721f943dc84f309de250c49c86930d2a199c30340bb825604b409a812f038603942de81ab035e06a44418181127e10443558137017614ec195819f064e14dc2a682650c3a1a5c3498b05128613cc16285870ec21ec44d082e50e661a0c2fa8657128215447738927036a24b2132c54d038606ac0d48835035a22cc29d832b064e14dc19086a10caa15fc4a082890a9e24cc14082ef09e613bc4a1826512710bbe0e181ab035e06a444184110d5606b4459819f1cee1ec2140c1ab035e06a444184110d5606b44598f030a76067c193853d0a6e0044009839f0d7e26d434a894309e60b142a187610b060b9434240e581ca06ac095812d026a06a40978281125a14dc193869512860b1427985bd035e220c0c0893f0822088c35581ad116602ec0cf853d03861d843d982e50d921a142c28587126a26841ef8059036a030c00e8926850304b40d4812b026a04bc0d58537064e1a544a182c509e616f40d78883030224fc20882230d5620d40d688b3033e0c8414086a50c3a070c3d8874f0e660b9c773892f0eb225020e1c1ab035220d40d681c3116503962de81ab025604b409a81af035204bc4418181127e10443558835035a22cc05d819f0bea03944a184f3058a1a0c40e87b9038712ac25a893b0e5e2502072c5f50b7a06ac095812d026a06bc0d4812f1106060449f84110d5606b4459819f01ca1834308894112720a2425a84ef0f621ccc322854d09a10396095812d026a04bc0d581a90a6e0c9c3498835035a199c30380e4830304ac096812f026a06a40d5853d065a17840c085190b7e24da0c0c12b025a04d409781c3030206a40d588350a7a0cb42f0875d12860b1427986a7035e220c0d688b3017614ec195819f0f7214c440e828f0d0617d41778933003e0f844a08f950ca600fc34b8a7287c306a40d681ab11660a2408b42ef838606a40d581af110606b445982ef0d9625044938289003a045a0e1c1a9035a06ac45984b3096a24cc1778940830304b40d4812b026a04bc0d581af1106101c2288936825b06bc0d48181112604b4208840713a211444e4412d8256) (ReplayFast.packedGroup 6 0x6a409488d5035e224c00e822113a6212405d85810a760cac0d586530cae044c0e180c300ba017c4d089c70b360aa20e1c1a9035e224c195853b0cae044c2a681ad11aa007411082850dd61bbc37f87e50bae27442ae81d71389044e208840f13a215744e241118172134405d85810a760cac0d781ab04be183410a86570226070c18688850222085c208840f12e215744b24217835e06ac4428947003a088410b80c0822306bc0d58885128e007414281a912620cac29d86570a9a1604045817b011e25a41438971089e1f943818110850f06bc29e81ad0aba176401f83ff14be09ee24b8364842f06bc0d58885128e00741108285065614ec32b854d0dd61bbc37f87e50bae25c42ae896503af12cc08b41c3865614ec05c860d0cae153426880bb035e06a40d581ad026a220c4598927050a088400e81c3127e15742ec803f126629b4259840f04f61cc40eb82171cf2030210bc1a903560cb4190808b040a085c495427b835606bc0d48883081e06b445984b30a7a1bbc3ab80c106ee022c1a983ed07fe24da0e1c1a9035a06ac26880b9026a22cc0d78883003a02ec2c0844f0fca070c3818285022d044e26880b904be0cac29d860d0cae153405d8581035206ac0898c85050e04d441a827a850f3c0c0d781a9033e06ac1868885126225c44b281330a361aac1118411089e12cc00f87e50dde1d5c3dc80c306f213c4277800f1af109ee195853b0172183432b854d09a202ec2c08f03035e06a40cf81ab035a04dc09a8883116624fc49986ab0446104422784b3003e1f9430486ef0eae030c1bc800f000a1dc413d87b309e2381213dc0b9035206ac28b872f1275097e0d481ab12aa04d44a04215817214ec195860d0ca5044e05c853b065606ac08989730c1a0702089c0b909a214ec19581a9035604d44a085f7038102e626880bb0a760cac0d781ab0226210c4b7888d01720884111894b0bca08542c881c10abe175432a4215822602e426881ab12de06bc44682230bca0854110894b062606a449e81ad118a0c8425a825f022a03ac076876512c5097e08980b90c6a16dc0d581af111a087c4a880bb09a225bc11185e50b4225ec27e840d06220c5c0d4893d0b02067c37e86ff05ca1ec4342852104be25f20c1c17b03061e6c08a4215835606bc4468221129606b4462832b065a004400f89770ac2079a0c5c32d0642172c10a40b98356044c05c88430176160c0d58113108602ec0bfc3270a6e02fe2de8690817306ac0d48113127a06bc44680bf12fa02e4046895b0b963e4a05cc113035602fc4be85b702fe13e44bf81a909a213f475d852312de0b143538287127a0bac0d688c5035e2234421819f1ae6258c3ac859105121b0418c86c90e3a03040c58011003e03bc4bb898106be02e205fc1ab022616dc0bf84f912fe06a426884fd1d76148c4b782c50d4e0a1c49e82eb035a23140d7888d1086067c0478d7312c61d642c882890d821b2406080bf003e0164474897682ff06ac089896f0b6e0b143538287035224f417581ad118a06bc4468843033e09ec12f897d011e14846b982ef02fd097e32c83210356134408986a10c3a1a8c2d7884304be17143fd82a98c52152a13dc1ab022625bc16286a7035224f417581ad118a210c05d8581033e1a1440f898904f60a240bfc17f12c50a1e0d5811312de06a449e82eb035a23140d7888d1086134405d85810a76067c2978529081a10442038ebb0bca25f42d085930b3a16dc0ca825f0d0a207c4c4828504f60a244a589630b22157c315425f8642057e32c85bf0d45044e26880bb0b0206a40898f99024e097c164815f06120aa41438591096a0b0c2db8f9b0efe206437f811709a2044c09381a9035e22747cc825f0592057c18480bb0b020aa41618f9b0b6e1dfc40e898513be206c30482e913620b9c4e08011003a2674798854d0ac2113c2f242c389a2044c7cc812704be0b240af82870b2212d40d481ab05d226c417389c1035e227416180bb0b02067c29e83670bca10441f789a10b46279c02f84ff09561f9437787b9017e0fa404589e90b960ff2255c1af03522274208832d06421144225c5af04210fbe208805d03da1ce422586ef0fbe030c2eb8011003a1534798899c86cf06a40d7889d035616742cf89e70112017c53d42c9835e06a42688113024e227405d81ab0d561a9c2f289f30b3a167c4f3808900be294a12fc1af035213440898127113a02ec0d58321043e087411189a1136217942ca859f0b821a8c35281858bda19c20afc1a909a2044c093884f1f32057c25584b513da1cbc2c8415f835213440898127109e3e640af827b051205fc4e0415f835e06a42688113024e22741618f990176160429d819f035614f4360875b06321824381898513be061428f815f05921d3c7cd84ff09f63aec08b89eb0b3a00441a485e5073e153412f42c989a2044c09381a9133a277c0d7889d0176160429e832d0592174c2f285610bc616fc2e088f513d10b2604581a909a2044c093853d0b5e0fbc1fe89e882bf067c08982c30eb606144c4881f0d82182436481af03521344093889d017616040d5832102be02fc291805d00be268475d85a30b4216dc2f2868508a219642d786a2830b06bc0d484d10226049c44e82c3017616040d5840d08223aec2f285a11342017477441138176)) (q (ReplayFast.packedGroup 6 0x21a25ec295097a36aa278c1ab035e0202277c57317ad135633a866082eb05d407144d39ace10b2268c77d06b5133e1c28038896b18ec16444b3835a06ac0704387890e0e1c1b244af89b20ee2255c38506c511f62bb8bd888a32f642ba8bde889f121c1b2444b88ee28f2208c387091a0d92207c3c307651036027800487ff35bc75643ef8912115421d43e9821e039a1f0ce7306890f2e1a2847d06b50e9e390842c86170c2c695439b87160d921bcc75101f10dde26c804f1aa10d9e1d3842e86bf374c1dc43198bf6156a18bcf7f0f910c4e2bc8bde86230e941d48260861b135c2bc87c48617094c31b43098556136c48b43078556136c6b842f197be15c45eb426184c210ba13ac04d04e90bbe2bb898e85d315dc6a742e783663a9a166c56f1ec10b260d989ac8587013c4fc42c1834e0f8213bc1b304ed02762bb809c8553013479e42a58ae6354a0b9c05302e50a3e0d98f808513013451a428785a21efa142c5eb1bcd097e1468f3a844b01142a042238afe10ca0b2c6a702c908862808f46842f0e447b442158af63b420f6c57b1da5075e0278ef283870bf47c341c18982183a0cac3050d41062e182819c830b13146424183853a3b5a0bfc4bb0c6105f62128ee282d31444772415f899611b421f412f801a0dd41a2412985c2143434941158bb2159a089c47f06b504463ec87228183141c34840bf844a083a05dc1f9037102e634a89030d2102460d481ab064202ec2c084d1017202440978135017e030429185250a3224dc0888943058a1a1440d860902261a8c352857d0309044e0d581af0352220c2d785bf08a224fa088c1a90356134405c8091026a04bc05d88350b0605fa05fc1a9035604bc09a8835064e14dc32c80bf054903060d481ab09a2044405c8091025e06b409a88b3096a06bc44186a9017616040cf832102260c1c174892b02be03044a18685103a1ee42068411080e24d449f89370b2617042a886a2818302ec08886a909a202e4048812f026a06a40d681ab116612d4089830705d224ac0af81290e760c2c0d788830b02067c196832101821ecc3048115126a05a44d0859f127e112c1f0416980c207b208ac0c10b0206a40d5859d022a24fa0afc1a9035620d4193853709e613c42778943126a24e42cb85830c0e1a4208ac32d0642112c2e94113835206ac26881110172024409781ad026a22cc25a81af110620d435480bb0b020c8408987e7022a2684160821f025214a427984f1128624d42ce893f0ba616bc2c186a28253207c2c081a9033e06ac29886850182250a08ac1ab035e06a4441819f022a14c42068411126a168449f4115835206ac09441138222134405c8091025e06a40d681ab026a22cc14481af11061aa405d819f022a2684089812989e613c44a185a31269044e26881ab035202e40488135033e0444354812f035e220c0d688b3051204544d084b5106a02ec2c083210226250c2cc859f127e0f842d78a130d450456160821f1311044e08884d10172024409781a9035a06ac09a88b3051212d40d788830d5202ec2c0819f058a1a144c4881d0446087c3dc893f134210342d08934818306ac0d781a91106103420889350b3a24fa048c0b909a202ec0d480911eee030409488490b7903060d580bb01223ddc3054091835602e42688091025204cc18680bb064e14dc06084f309e213bc267880312ce25ac348859702be134405c8091025206ac0d78885022625c4088830d022a022c046808f12ae062c4b4415f8356259c41c81af110a3c0c00f801312ca377c2a583490be22be208ac1af035622142088223095d03060d781ab017213440488129110a044c4b884110446146c088830d051212d435480bb0b02067c0e086110a62251c2a686cd022a060c060411586560cb431e4113835e06ac05c84d1012204a4442851b02220c3414484b50d5202ec2c0819f0642070c08a8947022614c43d987b90d9a1e3440e817d129a087c0b489670b3a057c0ca86590e9e0bc435185c112ad05f60e181ab0b02167c401839b09a905a60d781ab110a14ec29e821f00c2030c1e58011003e0cdc4b28561073d057e0e18581035616842ce81950d0a200a089c0b909a2024409481ab022a251c0d78885080e103c4b489650ac2044a08ac0bb09a202e409481c3035e06ac442851b02220c3414484b50d52067c19081c1080e25a40af8129035606bc442819f061a146c0e181c1081a259c2ce88030b42065400e82210b0205a4342817d10321bfc08a41c3835613cc27888030b3a259a0e0c01d0442060c29886cd018105a60d781ab110a16040cf8529081a259c2d0859d032a200c4c4881f0d09024605c81a9035624c427a8849035e224c08884d1061a0a2425a86a9017616040cf81c1012215340b4861113a105a619085d902d102460d48849035e224c29d819f0a7a0cb40e189d10bc6044c2d786790b8227243af853113561e4414785c701220fc4340801106a60e744e241c38b02067c19083e10b5e05a20e0c4d109a602e2089c53d065a16fc2f141118172134405d85810a760cac0d781a9035a0444094812f1126235442489d30226070c6428657038227142a689d1089e1f941668984838702e42688111025206a409788490a4d044e05c84d1022204a40d4812f109202ec4c884f709a202e4088812f035a) (ReplayFast.packedGroup 6 0xb0c2f387ad0cbf11041288754858733ec26c804f055615e428b879b16720e2c161447589b215e4001447189b2197c00684710a3e10262bc847508821022238c00f199e112430486070f3e1d3423882411a560aac1218d211e862ea2238c0eb04b21b2c2388c908cbf013c0d987fb0a52197a204c2ab08111fee2f384d9009e1eb4220875504861c5464882ab0af2102238ac1b30e29197e69187fb1919197612180e88a5f19cc76044758556136c6ba83070f32090c40688070ce6197a238c2ab036635d4183879f04861d347a1824104b2174c5bf44098bce1d5444682430ce608fc2978660827b11d423881b309b60aac6ba83071a8a1e643ca879f0d4e0b2c3848d3f0e9a090407985d30cba04f40008501068e0d1420480b6900f179c7a645b98b72201a4a2c6891b4d24fe2ec8564927b0db46554939821e042a499c7790efa1d24495c6c31c6508e623b8238900f34dc6978359100e0712493c4491459247e18f82b28fd7094430c43798bd21faa08bc11706f1246623c8919075e0ec477f4919836623f41d58276922f150c1b38900922315dc6454003800600043e2833f1a8d23d633e8cca8a83094471841359b2604d407e44d388f21504218423989a610b43cb879f1a5e1d3411c8e3e8e7709647174239848608e439d44d388ee134c6ad48f3896e18da475c1a1034a03d2474cb851e86326a2f0c56b046a1782455c4770859147e1288e3116b10cf63bd879d0a3e0cf4794489d809e136413b489399de3d0c5cc45d3801e174a446c5e70c8e184a26ac57109a91b2e3658c2c910b03cc7a0486183c602ea428c57919a5213e23c84d707ca36023eec4d9009e1f143ee8d4690931a242d246318c621afa41cc5770af2317a41ac5770af2345240fc4d91d55207611980d4903735ec21648198aee305a40bc577195d20562bc8c1c902717642b447e58c2a3c3c3f2480783963992402cf430176200e12181cb04791ffe2bb8cd88c6311ec31847fd860a1a92318c6fb0f3a18c23fdc2ab0a2d1fce2bc84828fe311ec12e81b30d7209dc6c9874901fa04d472647658aea1d922dcc5cf0b710b2623d825d03660b221b9c5770905074e0d98e7d0a2e35e46ef8277039e074c15382a106e6110e23a84428d7b1af46b2472f8e5e3dda3f5c6890c311fa612d8d648fcf003459847e5898219523f0c47b085a1d3e12c874e8fbf0f145c144838a861e7424147dd867e24023dfc4e90121120e40484d9009e120a3ddcc730aea31b23dcc57919bd1ece0bd813e8f630aac66f47af88921eb60d982608f5315e467d47a78af233c23d2c4d91ba612ba28bc1b30a2d1e861558cf08f3706cc6ec86b904ee19ee38487490cf51436026850c8f2311243224641889219023c6c1cb01751dfe6d08484890711b4241814a8ed707e44a2471f88921f12185c46d04860c2a30dc4490c36181a174c04d05d104be163812e8c7f097438f46318c623712164c63f05ce0b24220876a874f365423d83a68edf11ec12e81b31ab2241c6c98d6f1b8a04d4218474f8f2e1e7c697874d038e38d471f45bf801e16fa2c7c56f0b1d110e22284430e9d1dae31c8a068ecb35643fa86268ebb31bc638875b889219e23acc04d177d163e2e8858e8eaf179c3aac6470c2d1d4e1f18ed88e870f0c257474189ba0ee2094c647037a185c09486148e7b0fdc79f473b9d7a071a39cc1b30e5335ac394472f85f21a92396c04d17a51ca612c82e71c6a071a391c6190c260a5c777471f9802096462246258c4a185a38ec6390c291c6e3a187b7149d1c6614f82408e2f1ef42ac471584b2288a340c04f02f60fac340451784b238321e8c3d10a2d1c062bb87c88dff0fd429f45b78b6e09021b3c001058e1e741b383468dfb013c62945218a420d1a377c57707d634d2375c57719d51b862248cec8d9b15dc2a146cb84b23222364c727038d1b062248cb08d030814340469387d623aa340c56f0d011a1e06280828d031f74519467d89b2246233dc13f01e6090233cc47b04ba264c3d546778f3a1fda1c4c38906c9199e31d847b059119763aa842e8c8b1e7c3b886419c2a0d1231fc47b147918f612c8d648c6b0aac6694631826610c2304c5730c1118ae02784d90ae63522257c04f095d18a6206879f0c1d18261e186088c3f0f9c6a18800875b11e448085430ef61e7429383ad0861184660e8c170d2e306a2cbc5970481183e23c880884131cf4104460d889228f2305c36d0a3d182602784d911e6181e2248eac8bef244408945e587c638422ebc369007917562248f288ba7011c00245cb8a3e35f479445c788f21124515851e8b870f2478e45c188923c122dfc0470d7d16f66c380988b6f04fc386874a8b4718ec23f825d1225167e3a5823e8b3b15bc480427d84fa3c722aec36f0ab9166e62d857118a516662b887108aa3154465e45979b161d122cac0c50101077e0ef8f208b27072c72c459184b609122c3c4791afe147a2c1ccad0ade32ba2aece731e0d15462b78cbe8a831e5c48b8751026203f2298c25d0e3d14be3a688128a5b0dbc1ac45298892098626c804f04c1149e23c835c8a4b11e46c48f288a4735dc09745219c421daa28fc47906b5146e299849a8a330cbc29d849a8a2f0f6429f4511897a038a286c04f177513fe249836489ef05ac07144f58ae609f2279c081143a))) (q (q (ReplayFast.packedGroup 6 0x46407380e108ba116422f8ac915c600240a3814d05fa278c0bb8d3b0335053607080e7034a069c0d08875020e01bc0bf874305c617e20a3c16b1c92050453c8a87020e003c236849305522b3209cc24315860cd40d281a30342094c09c816d028e037c45981c3152e0024081814d029e394445d88c515da0b7432d88c8828f094c561813902da39a40718aed05b6038c734816b02de0cd40d281a10012051c0a0814911aa238445a865b0d22239a0e1c1a503421bd20b6c243034a068408c86f5152d04e61218ac3066a068c0d08253155204e406e80d902da132c0e1876f0275070e38487471a5505b65548ac30346068421e84390be2070c15c8aed055624c209ccac31552090c19a81a503460684129816d11661dbc0e18d2b0e961c3409c813b0556132c6f28aec82db2b0c19a80df05b636d43cd85091f161dd40e1816c8eeb06940d381a10ee91e6e55481a5034210f421c85f1038636ec576477590ea01bc00445f9834606843ba80db125a250c2fc89408eeb06940d08a0311a11dbe023804b14f234ec543475d85be1d0a3adc7131a5e34dc23b825b155e38923aac6d9058e00ac08b83448e9f046447646f59a561bd407a474381c2039c28781768b2311dc2c84735871a15a2398c25914151cae02587b28e531ca464b84dd18791ca626b84d9188d102620480fc8e07046408346ef846e034a375c5eb08791b2e69587451a6e044a35ec4c50c9d19ee1c581e314fd197e2ec86318b52169417088d28c570dc43ba462988320d8a27ac4f513ad187e47183988b8701241e283b88b2f0f0c6354529856a0bdc0a9451f8ae631aa27ac8e311be10f2269c2ab18e512be06f80868887094c38243e989ea16221b9ccbf040a318a1b5c1b1008a1af2185c205195d0c260b584f2860f013437742c9809a187a161c00f0b850b0635582c0813b013404e42878d4e0a1a123c5730dd5074e2b98e5c836703e41648d2a826b05ac0704117821e3c92001c003022e0db426c8586822f000c09a811718d104c61998d3a8007000c18382c303a60ccc0988001036634ec5df84d90dde31b433e87f318d631cc73a82230eb9000e161813704b2074c19981310366002402883090006136433e87f319e2267c3708246800706cc26c867d0dd6000a184c1b30cfa2f5a183c13518d20b0c0e983330012014412c81d30262000409a8bd509b205ec04e82470b6e338c22482ab19ca267c67442c38262003c09a8b9116f204940e983330012015c12c82c3129211b418481d3066604c40078b9b0afe058c5cb875b04462e62161c131001e2e5426c85770005091e0bd8001085e1e5c3cc879f0ea21c243a68f79027634ac087815b1ea107660de88030371074e63281310366073c09b88f4839f003c5c64131839e013c0e981d903a6091c15581b3026210341618cfd0e02267c67a41d3848e0aac0e98c7303660dcc34b8c6c83a7013c09e41cf826a06cc02784d9048e0a9c1508c6519922b4456687151cfa074c130889d04fe073c1df8442848f136402781b3113a1ad433d86b883b31fc4638413d8e2a38d473e413784b22012099c00d163d045e08b8132826b04f42a68135001a045c59881e3037609440078b7918de02ec3048c6a822f003423c8259067a1c9c3a58d2d038e0904695821b054209fc0ec87310e561c0c39a82470baa171c3cb836b022d04d609e81b30c5104ce23c8259026a134c09b81330b2d04d612c847903661ae413b81350a2d0b2612183e8858706cc2948cf8827b04f4183830b001a147c19984af08f6097418482c318e617a40b1856d059112be006800f095d147e0758271084e1284668847b04ba217c184851f18ca1dbc2b6816286170c1c09e830b08f62272098c47b036618c43f8874b1c9a04c409b84098ea21e5c218430b98e206cc3d6804f081a110438a85170f16090c155862b19fa0de46774307827a0c1c224830b0812003c00684af08f6097421687970e26189a257cb4b173211d61c581e31b6606e4038803a88131ebc183430b860e112409e8cd10fc23192098cdc502621fc2183c13d19f231bc161c47b0e9e202209ec13d0bda0b0c00683070c8e11d420484af078615cc3a187a50f0e11043a48d6f0eaa0c2c40444af866617b423844098bda096425784d904b2102434481b3133e1bac394447588ea09642a08b3688eb17b426c84090d1211d4257c3c30ae61d0c3d2878708821d246ed875488eb15045ab4409911a201c22082431cfd0c1e161813d060e102419985ed18de1824238c90318d5102612c800d0bda11c430486070f3e1d346958243081238c45a344718366102433e8cec88130ccc4814307858600340078307191a2dfc59b860903c602ec644430784b2003c66786090c0e1e7c3a68d2b04862e347a18cca858704f407582c30c8e17b40d9889d04c211b422086370eaa1a64145826a858704f40d982c30a520ccc2f681b3081a1e2c315890319d90b0e0d98529199d04f623882c3001a0c1c09e8409095e11d42a08b3a895f179c26c865f085d11d612c87970f3e34bc3a68e2e88131364204430788e20b0c006800f0c12181c3cb879f1a5e1d3423a873b170e327c4308b3a827b33ec00784d9009e0aac2bc813d067e12bc3c3870b0e9235bc09f8885048104f62bc813d060e1e9418482430786096447442c38f5e) (ReplayFast.packedGroup 6 0x13a419a84b080c706a40d5815115320adc14f84cb15aa3d64562402386b200143be401f803a14f41fd8321017e3d4c21a832b035e06a40d58327065a06b46db8acf15120f9c00f889910fa018c0fc808315ba0ef42b98d8f051209e41b4846d01de1e0c54c8d2f0216094c0e381cb004600fc5314063959e0f9c0d581af111206a4193832d03f629ec04688a5078a018c565834d06d23662046c57b0a9d007e37a83e7035206ac193832d035a06240468937003e07ec53d857b00be153c4f2401f835e06ac0d6801e8deb0f9c0d781ab035a243c45386f5003f07e40418add077a15cc6c78369003e00e453146f5835e229c0d58959064e0cb40fd8a7b0af6017c512854f8b42173221ac01d065606bc0d583270a7a0cb419081ad07f208447ab843503f22b846db8acf151229ec2bb88bb040a256445380b500be298c7aa8d8e886b0cb419381fb1b523d7a00ec43501e20ccc15985f10df2007457040f1864e14dc19080f0886b00745708321066606ac193832d035a153c15b805303f615ec2a585f1056a10d4048454f8666231411188c5133e1efc199853b064e14f429b832d1b6609cc75a81fb093a1bd42a78d6907b91bd629d8eb5093a0d9437a8369065a3ad419581af035606b436384250376090c07184410e622ad455f8ab9157a2a5433c8aba8e631cc43f08af71536299457a8a7d04c6002c0ea81468fc31f844648ae48fc32c0c3f08a9e91932bac3f0825b0c763b8452f473195fe2bf45808a9d15e618ec39848c5864e14dc19082b509ce02423dfc8c51b651a8e26588028cdf06bc0d483f701550ace193853706421efa00ec01d056619bc46282b68cdf1a8c193832d03f60acc00e83330cde231602a8a888cdf06a40d5853702a6139c33789028d47233415942b7835206ac19383211df90ace00e832d064216bc1088333035e06a419385370566024427584e90be2240c0fd8a8900a202a2078c2b709d6024200ec5af06421a8c29e85af01160ff40788333064e0cb42f6814b0922007413986ef920607ea139c53700a61bba00ec53d0b5e022c1fe80f1066617b41958363035e0c9c19681ad0a9615f40fd8f5f084a1b1c00e40f19d6a0c842d788c50a7a022c1fe832d04220cac0d481ad04e60fac48789af01e22852462c32b064e0cb419088c4803b14f42d7808b07fa0cb4190821106560c9c5318db707d6081400e48c5840a36da00ec1af035a243c453801d13f522ee1f283eb151522ce36485370be21bbe27486ee910b0f9c1ac46c98a6e13ac36447bf85661efa0a3cf1f028d220678f8ec28c573c7c31548219e3e20821f4cf1f07d1112e78f844a8c1b3c7c306482b9e3e245a2e9cf1f0ba51d9678f87648b7f3c7c2df43179e3e0c5a241cf1f09050c3678f830c8fbb3c7c3ee467d9e3e19f2380cf1f0e011c7e78f871e860f3c7c183459d9e3e1672366cf1f0d990eb678f83ac84fb3c7c13e45239e3e148a1bbcf1f06ed098678f8260881b3c7c20646bb9e3e1aea095cf1f02550c4678f831090533c7c7be480d9e3e2402154cf1f05510ba678f82e88f8b3c7c3e248059e3e3d9a166cf1f0599200e78f8d348ff73c7c74e47f39e3e28f23f8cf1f1a8d1f2678f89948d5f3c7c35742a59e3e0a92358cf1f0d611ab678f86ac8d6b3c7c35a46b99e3e1ae23e1cf1f0f911f0678f8d588d673c7c35947b39e3e1f0a2a1cf1f0a851ebe78f87c08d7f3c7c35f40059e3e00123d6cf1f11f91e9678f8d548f373c7c513479986de1dba034cf1f00d110d621a80e28eeb02440a982b28edf3c7c6ef46c9812214ec0d483270a7a0c8436447479e3e35e237ac53b035614dc0d684b301c60944235466f835206ac29b84e909ce19bc0a846ef8a7606a4193853d064202440b982b28d9305cc15b46958a6e14f419b83dd03f20f6a348c65b07aa3db429f465b88c2119429f45f9853610f611681e6884b0e045ba43cb86da0f2a1f8c4c302150b560dd82d503790d3e11980d685c706d430c42d785fa04240cb42b986aa0fc2145c5470662169c2d58513083a0f720e1c53501a506de20f807b0a260f7a0d8c4d90275067e21286ee829b076c0dc41479d861b2209cc18d1eb901be12f806f05fe09b2037c06f028e2a5c0cf826704d204641288d9b0376038450688d9020708b4735406f95c6051c54b813915a6067c0a6844108922b2408c80e701c60cc414582db1b922b5c0378ae904d20cbc0ed8037045e06e2037c119034a069c0d0861d0ca218ec472888102060024491806f029210a4492417f9f1a1e620a6cae3028e2a5c09c81a5034e068408c81b10486039c070850f0386041c415887502fe12dc00481b70bf211ac0a6805500de0b8c34a88dd01a60f341a641c3828e2a5c08c81b10486038412f819f05fa070c01b81db069d070e070819f069e06de1178233036d06c60a38a9704a62b0c09c8ad302322ac4695874b0f3a10b4217846d020e094c5618d2b0e8a361c0d281a3034e06840d8882910e6002404f8043150e02641f1814b07ce2b320d8c4cb04a62b0c69587490362070c15c891b02d605045438a79008a1ae40078da915910ae626c8aa88387050c16b8db482db2aa40018ac2828f094c47587510e8a051c1218d2b1585051e129816c8273094c09c8147152e05b60dd81cb156223ac6c98725038d051e09c8f1f066a)) (q (ReplayFast.packedGroup 6 0x17c4481438b871600ea259c32305261d0a258c4b70931127626b8802893715cc3d34435870a18a4267442b81c2038c121844113c110961f38e9287a30db41a040138876004c27a43cb8026196a1afc0130d210b5600982d48693004c1e8432f80261bfa196c01311b10cae0098a0c864f004c72342b3802637ca13bc0131c1d09ae0098d3883e7004c70541c1802637aa0d7c013143506b6009853e8357004c19741a99eb611241af412d8af2135c09640ef801e0f2a048c07d1f0901960dc834d0b4215a2030c1f3046a06e202fc347007f34fc359401b8aee200a00ac38109fd004e0d581af002600fc02980150101004e1598013114206ac0d680e3088200143cf801b1e5209da00dc01b00c200fc15980130d7e1d2c0d681ab01c2090c0d4826b0996055414f823f15e1006e009803f00be0acc2e4854f000a1e7c00d81ad0356038c1a484410a7a1f3423681c080c3172400d81ad0356038c1a4836280bf017c14f82b30026228456285171565017e01f81a90356054200ec3e704f1006e02f8a8900c2004c450801d1502006c541847905510076030805f0b9210d429d853d002a0fec441801d011e226c450888300ca03bc0d781ab0f4901862e481af035a1b1c030827714f6005444182b30026228453180b500ca03bc0768091158909de2e4854f15a901960d781ad10f6019437640619512017e01f8055035206ac0a982b300262284265826b00362b5423c8277158900760d588ad003a018402f894e84d709ac159cf4f007e06a40d588ba84d7004c002826b05661e7c2e481ab035a153c2588afa856711b4193801505650c9e6b485c8856706b42e481af0d8e0cac19681e7037109be445802484d70acc01f8013035e06a40d5826f04d601547a589a7000a1e2c193866f01560f8c21282770ffe0eea212c81707750c9e0098afb04ee2bc2137c01b1ea609ba190c74b1c990ace00d853b0a6e139c01f81a90a7a05cc7a5826f9df6110456a8013085509ae028801509e107062168ad481e71dd4293405b87ca075a01fc2b30037153c2e440138b92153c0d581af002600543c782b2802f091c1db4013802629ec00b85c90a9e228421a853b001629a402d803f06fe0704533849b096611e400d80f280b7002c5348a65114210d429d832b064209bc24e8a7108f60974079403f8b920d342a786c8802f17240d781ad072a078c01f4013802629ec2e488a1086a14ec19581af035206ac19081ad0a9e005c137849d00b5005e0e0801680b7006c07980ef1172016c43c41c1886a0cac190826a802f06b40d580e101c6070400b40f3835e06ac4b0805b1151006e45081af035206ac0d680f31186016c43f40178b92153c21a832b064e0cb419088c5112a22cc00a8519069a10940dc40139146004c2e489d708820d344508017003629ac2a7846914d22994537867914e21b2645988c48967228421a853b06a611e424d86c8803717242a781ad0b9206bc36384350a76126c36481ad0b9206bc363803f112e12ca00bc5c9035e06b452e854f0d8e1cc2009c1a9035a006c009801711ad1cc6190832b064e0cb472288a1086a14ec24d8a8108f21cc2459c5ed0b920cc429e853712060f7a44bc1b5114222cc23c8ab9112e2bca459c8a1156e225c57848a394f617240d581ad01c60d2400a88829137153c24d4731914210d419581a9064229f41358a7704b226fa364c1af035206ac44d805b1275049e09389608d2b0db43b745c98b922b2c34a85370a7a0f7445183db0e62014c45989030d9122ee0218152916f15bc2a148778ae2150a032c06510ed1bb60d781ab035a21ec45b806110e5172656586ed001e172244bc25903b1223e23c87ac8ddb17241e28049035606b437687469107220c447487b835606b445f81af035a241402e887a910706bc0d481ab110624d402e8896910706bc0d481ab00ca018444145c9835e06ac2e48a7a915f003c3a343b987721e2c00780048e3311ec38c488f835e06a40d589a51252017c44748ad835e06ac4568a1100ba25e2452cf8d0d69148600783c508821482451c00709e1019e03386df0d69228621a8a98912b17b431b401b835e06a40d68895003621d244fcd2f0f5d22661e187c890b301242b9885891170954356487d8f7e07123f0c577103d1efe69786b08f4b222c4518065115d1dd669b87ae886b10d4562442b84e610aa398c1af035613c434a80828e3309cc21846f58ff2189a377c6bf1441172600a8088886b06a421a81ad065604141908107092a09b22a7c1ab035a117407144d188da2822048c2770d7e132c3a58719012112c6376842e886b2b540d581ad01c612cc2208243035206b4082810704a611b44f042b786fe275a144c00b0d7d09ce002879e8313001426840f1878e1e9200ec1af03562284032888880331e1435a4015803200545594019803a001c19581a9064e0cb419081ad020a041c13684950c6609cc37788c4802b2a64259832b064209ac562801d036a090c12c81ad035e00dc021871514c606bc0d68015113e004c4774015835e06b400c801510f1023631d8ee080c71eac00fc7f50f8100760d781a9003e018c0548f5707c607f400e832b064e0cb419081ad020a041c129846d1b6e2434567406395660074567801f086a06bc0d481ab064e0c8405480ab0b921dd429b806301e2) (ReplayFast.packedGroup 6 0x9c0df8706886b036c5668093159206940d381c5039606ec1218ac31a561d143698027001624d436b41c5834a069c0e281c684d71c241b48ab1086a29840498ac9034a069c0d081bf04d6009c383c0010016025c36bca790bab2634543443594c20da406d8acd034a069c01682550ee606c61ac80db159a11e454b846d034606841f38a8711fe2aa402781b084d71b4c53080db159a11e454b846d01262b241988009021a010c18286b10f4e002c53c40db81262b240d281a101b62a5c135838114c205fc36b8d93128d09be23d881b1b89095e12b8f7284d7024c564836504af13c41b1417f834a069c1b4837f005a2b5c0ea8ab081b7024c56480db02fe35a40848ad704a601bc530836506d22ac40d281a703aa37e40e2c257005905fe06d8093159207140bf410182022aa20e2c43504d505fe06d8093159205fc554826f066206940d181a700121d9c0a083cb038a21ca137c331034a069c0d08875119a07ac06881c586f6107c1a6417f88da0406027817e81b7036c554811914c2024c56483310012010c080846d02ff068c0d084d902fe2022080c09315920cc40048043034606840808a7909b204ec38585008203010c0d181a70342014454384d902761c1c6c389fd0131036e08c8a6101b6024c5648d6915ae0cc40d281a7156207544ec800914f2010c0e240db8232024c5648ac30662068c0d381a1092e040407f8ae91562096c497889113b207ac06d80d106f6107c1a541c5801609ba0b6c57907ce1272049cab10baa29840b68a970f222b8c00681a5034e1bc40e580250da61ac402180931b662b32049c1a5001a069c01282550ee61b6439381c50a5a07f404983e3150e23e40278aa88f231754530800d034a069c2248791159a0dbc78a80268f231754530800d06660024021867b800a1e422eac16d152e04642ea84410892039c1288ae28bab05b454b806f0e0a046423685d5159a10b43cb8d370cf6282401e467b83c62ab456b460b80de1c122eac16d152e0ccc004806f0cf61c1408c848d092e04142ea82511b3603840a0853c8bab2ba456b8337084e06940d18ae30c9e112431d8921118e1506287846a82db22940078a790a822b34199890902d91506452800d14c206940d0847901ee364c3a887790f2e182c2ea8ad70a822b8a35cc3330012010c35c48a5914a29844758acd0666252c6cf86b0929706940d08751128f03d45618259156122960d181a100ee252c5668333128e2aa426c88a4929706940d084790d621d4407b48eb834a069c0d0847906de03dc01382550de5208e36b8d9311d501de0d181a7008601340278049150e2aa453c80c502d6020441180770105251e0d181a7121229e44a1c3c500cd2506224830c927706940d080f5126f0964561493587ce069c0d08931809a026248ac47712260d7474985fb122924b60d281a7001a009c73d852c85bf15cc5a3414985be0522039cd9b04a2117c03980e88593132c16449299bfa10e2492c7a506020542348c36d0d21248e12681aa8d97097436545f78c7611fc12e85f690ff0f0c43f491786da389219fc33f0f89243e3b180d5083e16a2486c0511bc5179647c85e511fd24160ee81b88df317c419a86f8920315b42a148fd9996331c6268ccf0c1232da47ac3e7009a19bc47142758ef61e2413a48f3809a15dc6d245bd808a02d42de86b091df05e4476c46d021905c6028818d11da06ac0d7817091db014410580c7015123a624888e7887e239621d8f7b0a0612fc0d648e1882606b246fc4c50ca523761cd8dc9108e3cfc25b850b0a2e06b20d9cd930e9206ca46cc4c111e5235e139842c91ab0f5c367452f837a16ac121852e864b0c6c192820e91a715c43e0880f09a923466b48db106fe13c2465c4bf13ad09e61f58577078a09e2464c57909ba1fc2462c25b1bf11d9e0a0876691870d8c45fc37d035922ee14c81e691730d344eb841307951b1e08c86c7083e0f2a459c10f004d22b608c88ac873f0d943818107023a0e7a456c2d70e0522a61ba88a0833b054c0ce81569147015427748a184b6023213ec573078609f244dc3e51d1e1b3244bc3e5054922560c18636871312341c448838192020a43fc3e70ff521ee30187b70d6521e622e8e68905f117c73447cd9cde038a280c04700161ae2168c53509cd066618281988503232c02e8280806300c409142b9880a0ae20b3c50105a2059a3d3c05300a2066a341c3030d4119a66b68f65053634cc6b4426b870209ac7b94655853606aa2b0c5eb1d3d108611a8561084118661c889d685ef0134401429d853a13246d5419d85ee0672048c41f0121158e264829d0ca50ae628e82b8889b332466585d11999061622686828183158c0c286550bce186205cc0b90cd2030232bc65703ce08b46cd47a585a60bd40d5466189ae1fc22fec7491ade203c11f842f0bfa19823aece01070e06b2298c5311c991cc674687c08dff063408246ed85562d32364cc05181211dc60346918eea0d62337c3bd0d5d196e20d81ac87e70fcc0d6462987260e3c0d645c987ae238a2d0c41301090b5e16b819a8a9f041408c80d6844320bc110453f88ba004a038c1190e9e01c401b453d82320384039875c8a77001c37c4537831a041a0c0c5d103021eba28ccb1f00a22c3a28bc41309eb0e341a644f1869a104c13544cf866a))))) (q (q (q (ReplayFast.packedGroup 6 0x15ec210418584ba320a0b3c0d90209059624581ac80df1474037414589fa1aac2c28e890d09050e3648143191e11e464a414388f611fc643413b84b630aa05bcbfd04b63002040c6bf1d0d01ee0e08de480df129c1aa84050efe1d7a02ec2f5064d00861bc8021036a1bc2010c5e90d12184c1bc82970afa16042fa8659128a169c20e8e75000e0ccc1988335049e01ec1438417060a0084338868b07ba06b42748059094613242628649024a14dc0a281090d4a02042ed890f0356004403782bd00ba059c432886f10d621c441987d509f614742028315016d017641f8845108220ec41e86a709f219fc28e84051d11008603d89451cea0cd4182857d0d12169c20b85e90c261074199824f0662001c1bc82970b0217d432c82d30cda06ac2ef85db046a08ac11b829d0ffa02b4324819b035a04940a184ed00ba0084421883f106e211441d8429095a0b3c0c2402182ca2194435885710a6209c20380210275017642a8871104a0174420428780f639d4003857d0d12169c2f4861306f20a5c20b819903160a1c0d7822b1c390a1e03d85e90d12184c4a2857d0b4e107434581990ce2051430f407b8bd21a24309857d0b4e39d41998335049e01ec086810709920bfc31782910bb21a92127c4bb0c5a126203dc3790bd21a243098297128a15f42d38e75049e01ec1434229800e08a203dc41d066214141ee8335000e105c33680ab09d201ec0a84287800e3ddc20b822985a60be405880ab045206aa127c9450afa1a242d3841d0bd2184c127888d0bb2193430b872e849f1a242f4861306f20a5c12785e90d12184c4a2857d0b4e107473a833306620a741458286849f25142be86890b4e107411a824f0bc61a6c0d5429d898a0e62145c03b007a067c2648348850f39d419a8331128a15f434485a7083a17a4309829d0ec60a1c28283dd068e13a2143ce75128a15f434485a7083a17a43098379052e3ddc16982f90356038c2ed828b02d6182a02ec05d050d187e0d684c901c5185e28281ac8c17247c2f145f9801e1a52020c3951b9238c40f180408a23144421d45f787d637fc47945d5858e1e7432043938bde10fa044c8e3069a10541e540339daa0f5c7a181f901760e3c1c9861f0066037c044449d86de0f9401141a9878606a2247c25101d110d61b68dce881b0f14357406583c60e54032434782d61e3a0adc3350bde3a52035c6dd1a7e01ac1a3815b1ee1028e19980a307f50a063ba8112844308145d641678442059a135c3c30fe1099e35e8f690c9d087e10282cc834f17bc47441a588ba10e20d1c45b0dd506861288d9b0de217e430b417f88ae06b209dc21f050103ee2f5853e81ef117c2f587ea81eb123c0d640db881a1e2a04cc07700de1c1454b8ab101322a1c561807700ce2b340d281a70342096407a86f70dc6052c1f189308133019c566807712922b7c2bb8937034a068407a8d930f81024e03b8067159a3dcc558807700ce2b340498a971ad22b5c0168ad3050a2b8c530845d005a2b4c03b8067159a3bac5618ae91cc22282049ca6100ee019c566802d15a6117421d85ef1586275c574825d104605fa03bc067159a00b456980771592024c53080990de609540bf8dee8133019c566802d15a6124c54b846d034a068407b409380ee2b240338acd005a2b4c2498a9709222ba423681a503420e0446e8ad71562098c07d86fb0fee1eac6fd8ae280ff17c429f407780ce2b340168ad309262a5c2368335034a068c0d381a100ee000400780f714f21bdc6c989090dc61c2469d8aa9150e04ec04c83ab0f8101de0338acd005a2b4c2498a9708da06940d080f71b261ae2033c1a500fe01dc5308001034e019c564836f004e1b642a183af125901de03b807f9562068406d8a79012629840168ad3066a34ec54381a707ce02643728d9300de01fc49d846d0e0a2a5a0e2c1cb10f906c619a8d3a8127019c56481a5034e00341b780928203046408240db80ce2b2400781a3034e250a049c88b004d019e0168ad3034a019c03780931b922b5c4eb8369072614fc2f785eb15d2193c5618ae3156218ec2fb825b152e046448e4093805a1174569406794c200b4569845d005a2b4c033846d087617c4576809314f2275c4718369077a15e46c785d4812706940d3800b13ae0da401386d300921ac2033c8e3005a2b4c1de806714f20f5c4eb801315b60da42f8835b15da1dec43b40678346069c005804900cd00b60498ac9066200240168101008600b406d8acd01262b2419881eb150e0f9c03fc1a7034202646d1835c80db15e424e402d81b62b3423c8a9708da182c01680931592275c1a683bd01b62b345588479152e11b4530806d00fe06e40de80dd0216037c0d281a3034e21cc45e841f04660d5406a80a3118101fe53080931592275c1a6850b01b62b3423c8a9708da06940d181a7012201fc439888706e20d5456b88890a2e130c0d6407f83d20ef4252807f11fe29e40348a8680db024c56480db159a11dc5748479152e0cc40d181a704a609a41338ac303b207a41968a79001601a40368a870dbe07ac35a8047155100b65588369005a094c0378a611586071421a81cb0dca06ec3a48dda805b036c5668479152e11b4382836901b62b3401686e50dc61c2c3bb81b0805b29841b48ab101262b240d281a7034210d413586d5005a) (q (ReplayFast.packedGroup 6 0x117426f42d78926046416b84930e05183e30787211cad206e40d87f0919715dc35744bb897632b2464c3330445231e25d8cbc9183333465f88dd169109d613a85428f4715cc3d148bf84a623ba2dcc3ed040a16e245ec3331d2922e602b8008915f17b43ea48ab878e22aa1ddc57707751506070854101cd00e601c8704915b09e42bb87851d0122ae2b98376914b0ccc73a4899801e2032315c00b0c55223600580b506e20754445cf2b0d59149e23c82590367149c0d985249113096c48a488786e218ba085c179021521fe12d86ee90fb21f45cb44758ef61e7423a88aa891b123409086b890fb00845c94047808e012c5af427384e610ba43ace5919a121ce1868c5a81e715dc07946618cc21eba438c4cb1d61116e22d8dc28b7708142dd486f965614b63ba852c90d701245b846a38d46129a432cddd0a850d3e1a7849090af17c42b14855800a1df43568d3f06da3dac40647a78af201b21ecc3d9108101b6036854307c61e743d3814a8f930f143e442e989ae0ba2429c5731131212e35f874a908f1eb46f88018908b1dd46ce4843809a203236ec04d0db921061f9861e907f268c3d7475d9c021d7422c81f2907b06b41c1836290370ef440d88e290770f94348483784a60b9a1ddc20511ed006600c83ba8b3f1afc2cf40f387ca03ca419c579101905b6026816c8a470014291482b8b721eba413c36d1135208e2bb8c548faf1104224802118ad03d607a87048b731f5c2dc481b88821f12230c9d7127e204c2308dec900311dc3ad87971d05141e12d84eb83aa23ea142c3311d29068e22d82850346141c27547eb86d237ba0f2c81303ca24fa26fc4df03e5124624882848fab0cc448147a788da3a0a3d2c3c500391e8e1e1801c8f430dbc1f447998af2316a242c493090917e61e280490bf11e4e224831086c70d8c1b2431190560c443a383b11e011e462b98c528eff11b43824763878a22ba3b0c0431b651d7e12d88fa836711040d94741888200820d9c1b30ef11cce1958ef703791c8e115857b1df10d461288d9b08d20d4232fc70509323cdc32f470987ae28ba383c44908951bde23b8a00806b094474d8035030d1bce0958675077a394a122c47904b20912363c8470d8e370a375cef51c49164e49985928dcb11dc1b88ef514ad164e11c847596de38921c5c46d0dc9067e12d86ef0d7e090c3938593037502860f18f3f08ea385c1c580a1033d132624b8f091e4e132431b43c9864636b202fc3c900bd077e382870305fa09b4124853d03bd142628484ea89231244243845b0a0e15ae26f81ac890b17ac47287a286c712141b1456389262394758403d807a158c2b544078882132c25340a5892e3b6420380a50e051b96382870305fa066c0a546df89261c1438182fd1e2209b2255c1ad07e612aa36ec3eb05491b662b987c0894f124c21c42b9894e0ae236bc45f100e1262242c487065d0ae628e835505721e4c24246d59b1a071a364cbad07ce303a35cc2d7020d1aae1b88d851d6d1a9e65687a118a51a862fe87c08d2b112443d4693848614f2346c1f905751a2e155823e8d0b319c1028bd2811b098c046467f86ca19de336841b117d19b6282850b087118d631a8ca687230e4445c46619a5e365231ac6351899197e25b89d68cb711746e145078bd61c8c28381a288af0f3c1a643d588ae0f5226fc37b0696104c6df448b86fe122a1a7c37f1bf505f62f884df1be9035e06b834f02fa0ca46e5438f879a0e3c1a646578ae62032291c78b0a4514fe45b83ed1d1d070e2f7853e807336cc08c810114fe266401c87671cde027c11981c28cab003c0068b088c9f003c0068b068c9b337c33a8cda8c933adc4ee862e8c87003c5b4463f998a212c62545cd8d061a842e6831f1c7518f601f83428c431c4c3104421801e1082317c1d50ab118b66608cc3114232ea30fc65b06c5185e1bf828687e312dc1f8414588160512309c5e90d1a1852305c22d0ca9180e23b88008aa71e5c2a989a28b5704642d545f58af21f0a2f1c44908f6235a2f0c99b0bbf19dc3d545bd809a1afa2d6c04d07ce008a2d5c0e701c212fc2a0458586d20a1a1dfc46d11fd0b2623682c8861f081431e82e59b2e3a42165c585077e3ccc3b0873305ca0b2c321830f05061a1430242cb8c0617fc16586848b0b1a9c35485fe8acb10a41da43418ae60f0c2a182c70681148e3b881d28a230a4c3d244fd80fa386215dc57b057513ee0298ea2889f0dd4785401f8c76007c311437d86fa113a0c0c56f030113e61558a5089db1b0c38044e9997e15dc24144bb8ae6120a256c5730f85061612c818482470374124812313ad128e0ea8e8a891717842b2437386e62f3a212c51101d110861e480450edd105e19985e91d29103e31d8e850f55101e24b88ac880b01341028692833702940cd43dd96e22e241558b9a80ef019c03b814a87330c7c49240eb8892109205cc507017102de07580b6806723540194381809e23221bcc04d10fd0c9e0068798862b002c2de42dd86fa232a167c29b0cad0af62bc8660853b15ec32f40eb81d618fa14bc5791ba9095e1c082568523013c3a0428b8ae6103a143c3f706c5093e28288e0805b00b4569409981322982033c0671599024e0498ac8846f0034291422b9daa0f5c0fc80bb1e8610843e981b911c60d3416e85ad0b56) (ReplayFast.packedGroup 6 0x2dec007865b18e9023613b80b9016634645a8800b001a2e8c682845d05ae0adc4eb81a318fe34341b4808d1a2d02ce13b80b304ce234465985f50d861c52133c277167a02e40068ca4836f00340078b10816709dc05c867f108e1c8c1ea88d1069e1a3c1338c7718fa2ccc63c8c7b016619d436c863b0f9622c4300845d1a9606dc32e484781722ccc0068c748cff02e4599800b16f5158e5a7800b173909de13b867f108e158a039c0731b65211e09b88d48ac7158c32d80b90e72255c0078b9a8293117c45a8251029203a233fc277017219fc42388ad0e46235624d8738915b2d3400681371a3a21c62b98738908f096435c81d9102311746a5856b094a355c09180e28d731ae45aa800f16311ae6005800d174d19fe2b18276897b12f42aa46578bd6117c0d04631965a003c58545dd8bba2d4c0078b168bbb002c0068ba48ac715e439c4555961e003c59f42778aaa196c63985550172158c46887230af209dc64e82d7188a068c0bd82ab09ba204465142778002097413b85a58af20b5c61f81a3003e310a2b1c0b916f2002c59845558aaa31ca27fc00d09fd155663880b90002097413b85551c9630da2aacc630a0f003c5bc44ff801e2c3225ec00d090b002c5c544718556358216bc45d1a963a9427b84bd0cfd09de0bd82ab09ba16da05cc761017217bc2b18506817311c405c8175892639442f886b9087609dc16b40b988e213fc0ba80b9099e2ed205cc175017213fc5db85770be2150c163878903a601fc5d8447189fe05d4238848509162ebc0cf8bb8890b141c0ba8485179d141e0ba84ff175912160ba80b908a2101a05cc4ff02ea0ccc05c85ef1d2a158c32b8bb4817313fc0ba8471090a22f437c85eb0172177412b848b17662c6c5d78bb90626141a05cc17509fe121437c88bd0bd615ec1898bad092607bc1b280b907c60da40ba86b3080e200c35787b517ea2fcc5f684cb077a18ec25385550b9e18c2242c6f909fe05d42d28485175916960ba82f109fe11c42d28bad080e2f3a2d2c5dd04ae122c5d78bb91766141c58d44ff88e205d42d285f109fe22f45e68871108d13fe456817509fe20344a38e4b0a1922b637c85a582ea0c4c2d24871826e251a1a2cbe504c613aa0bac175099e0d1216bc2d70236037421e409d983e02746804523915a0eec3c68b6a868b0d1446a409d90e2027221ec1bb087a06f21a2c6f902e9027610288f3013a1e0c0bc8d2f1c9e357a0bac175125d09fe3f48c16807f00fc1a24175834e05d413f804d1816122c4468407194905d613f833302ea17ac74a834f090a3034026852290871ebc6978c0d04ae177459388c5182505d613f847102ea210c40a848b12ad19a62ec866882eb01340028771129a15ec4218579102a02e467e8cfb19d222a40ba492f809a20ce4a8880c84ff069c13f41038376040c0de471584c632ac6fc8b3c84ff09fc49742bf995a17ac74a427f88e2013413f883319f909fe0268715048616f43938ebd1cad081e15f827f040d255e2bc8cc492ab15dc2bc8d2892a315dc2bc8cf6929f15e467e494d8936210a3b2c46d0ec916963b0880c825f04bc2a142e18e021f0c2bc8bfa817307bc2088493066617641f9866d05760a742d282e10172129a4a5c5730af230ca2eec669056e17740bf4947809201345af4945809a2f3a3aac923037915ae12b845d0eaa3db42b549438af231ca2e2c79b0a8513fe2b9857717f112ae2e283fc82eb15dc60e8b4d19ee13fc1c4836909560d0c1a283c508822e6c08c817492772234406493791262e64121823f1c960aac62c49318af233a2497c843111b15e465a4471977e24c402686570be20ccc23844078a860b1c27f81ef06d20f8c1a28407100521ae03881b88a7714ec6d9483d878a0a42050c33301420022227c00f089d0e7e7bd839e8253179c09447558a6624ba230c0451119017e007805e87333a6c230430980a60c2218ec31d073112ce14c84b282ff114c0bf4677809e21aa01ac0350de114460068f0c852315e41484227844e1442051c419014501ae007806a853700343aa40c1853603022fbc04d0bed1276006849c8ca7121c41e448b892619dc1b243298cd2122c6eb83290ca524d612e85989267137400c493198e601344194677892619dc6a5492f82de3b32496c4dd1005183e02784d90031161e12d801e8a4b0fac10f43f587ea36fa177c2ef088214922a9c4d908f2098c30788090aa6161a492ccc7014a2d0a324c7270f9e1922475c4d910351d06780874111d51cfe69d8b9086ef0ddc6b18260814b02946d942078e7e081a490c577197d20ae2bb83e5105521162bb8844875f10cc67c43a9875e0ea42ae491f866607aa343c05502d61a1a48ec1190a6d243e6538131171123e65c78131198d0e5e0be85f107de06b406683971c4d23be2368a00913b2524236889c91d7333467981311e360f145ca4645800a1912474cd3b16d123964108cec91bb091c24143c188da0da41e045ad84462e521d8c3b1075e360a2b2c07f19a90aa61f3804d062200142d682a90f160ce42b243c194fe38ac38242cb87820b2a075c47701d523561238842913f15dc44f8d6480370f9400d42e587d608141728e8a8fc30f943f0484788fa2032390c3e50aee211a159c45d05660f3c0f945238a463052187c3eb061d14ee2f8853a89bf))) (q (q (ReplayFast.packedGroup 6 0x342124133869e01cc1c383f506fe36c40bf834b06520d8a04cc0130d3e018e03985f106f6239a009c0990026302a00fc6210ed1004e0398e49013201cc00f894908da0ccc6308cab19663124131804f0a7632d4009888d09ba32940318821057e32c2009c0731292121c1fb8e0902fe06b400988e30a8a0f4c2e6409986c201cc00f894908da1be404c8133040e306460d8c13102a096c0314207803e01cc4a4846d04e21be404c8133050e1af41fb833304b2081c62c8cfd0556190a103c07708da16bc04580c31262096403b846d0b5e022c061849b0f5218ec51b8e95086e0eac51d413398de300c6348c71128612d204cc07307ee01dc4a4846d0b5e022c19985eb1d2a126c04c813317fe306c2388c1c826709640618c5919fa166467740c384b2358441f88fb0a860b9c3d786a90df634bc07e8d2d05d6086c103409998e6300c61b8c71126a31aa00fc0991816318465982631956030c40b8491003e32c204cc0c300e63d8c09980c3013233d462a807f19ee25442384099826602642bb82b305420f52159c32317fd0a862bb85f481330264061413398da300c09980c28133095c1598098826731c412e80fb09be0a82061c0c3195e0d84061807306a6329462486cd0b7e243a061c133182e0d840998c1b1806030c12d8bff181a304c60c832300e60ccc2f885770d9a018c3c4846d087e23a426585c2826704cc0398cbf18da33d4724873918aa0964123804f026e07645ca81e9001e0f1443f86ad048601aa099c3610186100c0998c7118b233f42ba83848267030c201825d02660a861508c728807100c0998c70880704cc201442582621552201cc6f18d2318c61b85f100e615dc02784b508da04c421f898b16f2132c29043d598b233f41c2c2590e21030e039813101850c863cd832086530f4c194437b82fa194a1b0ce4900e50c8e2bb8c0b183a0aac26e873085cb003c3e442e3878a35042e142a7878a0e02150c57518d231c400f8c6e85071164253427f8016220213bc04516e1099e005813c82eb0aac0ba41b782c6366c378845f116a19ac1714197801e22020c2c7f90f5505d64258d5a829308142ba88f681730aac11f87490f8102de2f7854a81670dec22b409d846613ca046c1b70ac501ce0d3808d09be01ca04cc5f102fa21e422e86b7131610943e684871f160c8c6d54073816e023405c853b0dbe01cc04c827704ce02cc131856b013a003c44f8b9e813b227c680409980e602e405b86df0142023429d85f11c962f3400080991806027461183eb0a460a946104099902e318418586611a16344c62e868105ca1e346874073817202dc36f808d0a7601cc04c81491762003c5ad4149817205240078b5d02662d920a4cbf1178604ce2bb87388133023405b86df00e60262061c1491b3502666d9853b00ae3944417846d0186028405c8099001e2e445ca8b970aee12d45cc409992421462039c0b70dbe09c4046853b00e611f45d68739177d01ce72581970a7602e4109813300e62ffc4118739186d01ce03980a10a760264061cc031836305c276827e813305ec29d80110132030c638830f19e9030e0be825d1352030c4c58455035a0e141b089bb08260cec4de40c384ba0164008846d090e3cb407e81ad13861d4420180cf0d521d144488e4d1a56087406182a1054e0a0c7c7413384260dcc6068c4b030a05ec4d440b7811a02e40ba845b016e02e41ea885702662ec409b887117dd05d6046885702ea32940ba84bd091516962b98cbc8a3332ec66084b5198512f625e8573181a318c09b8cbc897b303439c8c62891705d424280b882eb122c04680b902ea12f40068b3c897b00343f38b27001a2cac18786f91691122e05c8e4b0979068e0068554811b069c04686df011a122c0d18333017200245e783d500b2003428c41a3811a122c36f81a283bf0ccc00484930a0e23340ef41a38172169430088cd0c9e18fc65280011896330c662825b0345193e05c85a50c0223340068b3d001a2cac3768b4b169a096c321c579120d18062ee86b90af21804242c4850aa918060db85f584b616de47d8e3505cd169605c8b31001a318a1a2c4ff166a002c5be408d811a2eb42db82570b6e02342d2831311a217d45f48345164116962db86010e4623440468bcb17922f045e2825d0b321692300c08d01722c740058b5c8b6f023405c8001177e0c4c2db8e4b0bea2fa45f08beb177a098c26e882111f61e345f345f586261ce22dbc7390ad72d840078be0829305246d9445b97c2003459043d58c9e2d8c0058b22816f2c740068bc2811b023405b8c0a84ef2dac007865b183d02de04680b9016e09dc601856b066e1c8c22d894b07a915ae7258059000215ac61a8c2b180215e426e87c110421d2449b456b902a30742388bfe84ef02dc04680b90cb6190c60641a389ba356c0e485b70e9602543c481d6816f023405c80b7034609dc19b872312960d3c1eacc1b0f861b0c3f48843182d09de606800d164d068e0468c02816f023405c82770346352c2b58811077a076412d80b7070230d216bc25b03b109de32a8b6d00162ca20d1cb2500162d9a046c0b904ee02340d18c610cb632d46598ca51c96000413185790bea23ec624870f0396137439580bb10421a9a0d1c08d04ee02e432d81a284cf340c0078ba0834732940078b888167) (ReplayFast.packedGroup 6 0x10c4068307801e2dc2052c33300da1e440ae81f905ae3162036c7c30e722ffc05282e118b10056183833300120054021895700da3312183c30700ee0c8c0508cba8647005419989091716030c191822302ba154465e8739078e30343a986ae864736cc661825b00aa076417087f90fa21c0465f899f19821eac207847b039601c460643078006312a15fc3c7057904b65e38279194101de6318333057e04b4484813301fa2de403b891f177d01de1e28333003e31b4111894300ee31ca15fcc63025a0afc0508c68857f0afc09942eb878a0af215fc333121236cc0218c7116f2003c1e282bd18e60ccc009885318d639d463785d50bc61fb460182bf1edd04b60018c3680ef135c1e280771c2604b2171c04905c90a1e007831083af004c6274147828e38d4377406384a61dfa00fc3eb1195000e12b80030666007c0508063050e25241b4846d10121e5c3ca8d3f03ae04c424181df01321cfc4cf8223172e18845cc41df801e3c5a0ebc8090f2e0284199848312ae32ec4cf8223198218846614063803e1364001835300c604c42418577048e25445ca800f078a1d02031c4e9003f000c009833306a6077c05081d7050e25241b4846d002a018c3dc88f919aa057420b800f078a337466d801f0685018e143836900260d4c47c800f00c5075e001801500261ffc02782e503ad077e00181df002a004c09881ef050e0da402782e30786004c1a98543058e0d0c00788f885c722645d541df800600540098283009e335c1e18543054a0b1c1f181d7001e37841a141d780260d4c47c4003824a0ccc00181d705d60c1c00482e3064605740ef4323848602841288cb10892181c3ca87b71966293c655430780063292175c1d7000612ea103c5731959075e0e08003824a075c10382eb00060c1c241833302ba029440a4307824a081c19982eb00120b8c0eb80a1090615b4191830706520494199800900ae07e400184d9024a076412d8cf91836112424683d90a5d0ca609283330012094417143078aee090c26c825119ea33cc1838ce28647090c26c80a104a231bc6388c69060f112475f42eb840e0bac199815d12ae120c0eb42eb98c60ccc661812504b607640fc88b885c31d34495420783ae081c46e84831192126a103c1d7118e081c46e800309b2013c092867d0906126c4cf8cef0142338412d83330012239460a838b0bc1081e33e8c6a83e7174420241d78666004c00a8009024a0bac0f9815d05c6090c0eb8bf70af202e20ebc1250666004c00482e3048605740eb87b90026049400883530e72249417041d7824a004c64b872905561a2c3a5870d0f121cac0eb8753180d07ce0f98013026607bc00981251192081c12c80a505c3004c60842078f62241a0f9c33300260024092820702ba0b8c12181f317ee13e417041f380260c8c09281f3060d0c8e2bc85771a4d07ce2a187c10dce1e243a481f3047e08142fb430799261ca418342078026081c5e942eb824a0ccc009800906460bac09981d903f2015a175c2eb02650c8e00981ef002604cc190c5b705d7096c66e42e39e86015a15fc2430b550a0e2bb85731a49081e0098cd70dba33620f9c01319b107be2b98cd683bf223424141c1802632a20d3c579067e0af20a5c441133104ce0098c6680e7072c20740159972004e0e080730026124c4a48333002a0cdc0f78361026620d40a581a71a76077c5b941a7802a0cdc0f781330296070403980130926252441a81f2829701cc098808c826701cc00981c1002a0cdc0f78361092625241998133107234ec1038d9f080d04ce0398013066634ec02781a70382005419b81ef0926252409989550bba101a099c07300260ccc69d81c103de04cc1b084931292052a0f7c013034e1b7a0a5c95102963584376800b07b9052e0278832826701cc1998d3b002a052c27f81c100e6004c24989490f7604ca0efc049080d052e0398013092625240d38015026207043dd81df026703f42034015802a01cc00984931292069c0998411002607bc1f18073065e0704249894912a20ccc69d845901861a8a00ac01502960a0a159c25311fd052e03980130926052c1be832f0cda352a141c013092601cc1b28f270a6612fc26385370fc500560098493029601cc1c4832f07c6005409880c3038225244a8880309960a0a103c00d0c6107ce02784068383215c009417f9c721f7a009c1a7002505ce0248b9881fb01245bc40c380922e2a04cc579173501de00782e280c70f1431e401380ee32cc03b8c0b00ee004c039806301320fdc14386170e7a0da41508ca5167a0fa46564099802601dc0998caf00ee026402780491892392c5c4409980ee3294009809904c6018c65a80c302fe24ea061c76507350266630807780ee306c03b8207002601cc04c89490ca611b414383690e7a185c70083f7070e09643ae82a119862d2c677817f078616243b78769009e01243a88c59173203f4270817902e501de00980730132185c39e828706d201dc1fb875d05422c9c60683e9182901de10380730132004c1fb81c10542070424d8073129211b41fb85af011601dc06141c180e62524329846d1c020e1c2f8857f038214c40f9829f1bd1081e638820718050a863418214840f004c04c80730e7a185c1998c6316621be46398207043707ac61b4207809e0aac190417f80e6)) (q (ReplayFast.packedGroup 6 0x25440b2c949117a38240b285f283ff000c66f867703fd136e5cd8cb5183a251c1338b4c880702e4198849b0806136c0f586fd09da1ce460a44ed8f4e342226dc4db009a2f5a201cc330e7234420a4c00b028d02e619888d11b521b1c02184df02161c8c1f98403029207ac3918951017213865a182bb171d02e6263824309c202e4275cb7105762caa274c00b06ed13862418c4882932544021839b17a62d0c66a814919b1100e4a886c71b52010c20143f39c120b741f944df9b52010c24d8cf109b70e6c66b43918216085428b839103590fde1fb8e0911850bae2fe85008113022417544c7837612cc21e44bd80920a22175c4bd06620baa25ec5810936131c19884bc898f0cc45ef800903d6160424d8043098723ac62d44bd8012010c1cd4329897e32a2175cbd303d634ec66f8c4f171e0f1c1c041ff89062ddc15d8b2e811302240ff4187995232cc59e8cb105d6329a044c4bd0b02095c24d80890127366c3788187045a22ea044c04d097a02243d787c31a5e0ca425d8093073633744628b428127024c65444bb99ce0b84655432999fa32d467488c51699022604481fe84ff2d1413f8b90857b1c9c3a5873a83ff07fc2b9804d04ea0e6c66341ff8ae612ea044c04d0ae60ca42618ca9097e3b641f1866f0111024e65884d7066e024c0268573167a2b1c6558c8109d607fc35982bd11a61edc2c585150de50ca62b9835319be0ca4406881b001613645cd88cd18b50206022800b010113165a0827f171912f625e857111a209d42624361809a0d82262ccc7098701342b8839a897f1ce460840418d9e099427e8040897b15cc46884bb84ea334a078c04901e109de02482be82ff0cdc0bf4175809605d20d4c5730351011e13b8046880b002c202424f8a72093a25bc57d10910b5625a82d484ef012c13b418784a2061a25ac1e11c35129e28284e6876f12dc36b40c1898a0302194ccd304ae2d320dfc00d0621042e1e9846511c5025e3ba88848053096c48b83b70ef1009e23682530d5a095435a86e3016a0ca41aa8029004e06fc087810b012d0ca6129804500161ab412a80b506520c540df817912720092208c3cb0c3206b21d8c37111410dae007836a875b004c65b43ab875a0ec438c83ab111d005676484110029102e205852a892707bc13a449192a21f54123448d99de15bc67a448b87ce1a421b0c3e706c1121e2bb8b9488e30f9c485445b997a15c4662445997b220ec5ea43b78fea0eda22bc3e710b111561de8d4a808f011c5dd4453866222e2225c6c1195110fe3758cb2886f0f941a7415f87ce0134432815f10050b262b082c91169006e422815f003510b6035878086130c2411983468033135c2bc801880470e8c011442590ee341a09fc70b0e9204fa204c4c7073904fe6b782ab09b63d0412088bf027d1016022840487e70fcc46144079d4a130c09a4405816a222a166cc29184a0b3461340cd82fa06b40668e2688072d3415d8b9a87eb06340a843e987ca21621ecc47711ae2dbc0c443d5982a21645b443c988ee112c17385fb107d0ede23b8626875f013c475439b89ae206a1c9c3e512650e2e15d8b3c85a70ad416983c8806f031401b438985561cc2089c36f02250e1e23c8408870b0cac2d440db8fd2357471f405b81b6016a1bfc8b302090df602784dd00350dee3f5853e86cb0814415405f8892017a1b1c3e5116e1e241454361852e110447a434f8092002c00c4329808a0ca21a5c00b0b390cfe1f285770c1d0c1e006836f0f5e34dc1ad8e55007d04463f48111060d093e20f824f12a50cbe24a83928653002c05a8eaf0d610c8e26c880285df11e417741f3801607ca183c3ed0b750bae0ea86e480f7114c03d42e587da012c01142bb801620320a4c1d5029109e61f682050d5507ce1b88188838300143cf878b06fe35a46d8846d07c610b44ed83b6834f110475f40a588820d9a050c579169901de024889880e70124587401590820aea001c257002a0704199800900863294001890917120f1400782bd196a226440b899f0f2632c2001c01500063122036c04d00922d8200fc04d003d005612b801480730ccc0ae4015802a01dc199807300da242405280090086015405080990626003c1e2876f028e1d1c1b4825304b2110401c881482c71ad43c285c28143010c2a181630b7a003c0508b9a82c7010c02a8bdf05d62d7a052c33300260054036890900e600240218b8f0f720b92036c07300ee000c03640a189ae069a036c79900d901ce00a8003066601cc052890902c60284004804300aa2f545c8800f000a1e7c3c5877104f2338c4cf864119c9058e00980a119a902960508c5080e7005403b8333001202944848055060e07cc2b685770ae601cc5af847d001e267c1118bdb17ba175431d825b0fee188a039c33300122424021807306221104224887d028e096c0b183ae80e70ccc00480551212003c5ca899f04462e5c5cc84490cf2096c1708b6903b21f443fc807300e107ce1998009008607cc44c8b5e83e71f0c2a183330b7a003c1708b9902ba2e4c1e181f30b590c1e199801300120154484804317a62e3c00782e503de057466e81d784b6051a052c01500ee000c0eb80a506460c1c197832917750cbe5b888230f220f144a487d708da23c2194c33314ea0022191c00300ee005405283330012) (ReplayFast.packedGroup 6 0x6405c80c1179a006405c80c101fe0d4c04d83e7195632a46598cb1030e07fc23b863b040e244c1c78263181604640e281cb03b61bac0698f548137006405c80c1009a03fc1a9804107ce32a45c48b3d196602d430187770dc61e1404d845703fa0c2c656821502d20fea07fc3310032088c40b81fe817317a417480b88183030408380fe842f072c0e2c74f0371041e01981c50182099c00c826107ce085c788829119ba336c12d863b0b46244c608846d0232041c382818f04d90a462c982910a4e306a148c03306a60cc4004829104a61c1408084b10ecd0a4608c8f1103b20cac3a7818f0396041c23686d4838b0a44060c26705f2071419880190446251c5ea8b5f17b22f4c1f282ef175a18ac0608b1e838b0be419880190446099c4a381c506361ffc13a431b87ce0cc400c8223063603042938c16836711e40d9431b8aee09d20e2c3e704ea15dc0e240c19e22030412982690656076217cc3310032088c17c8289928e2d7c5ec8bd7078e0f943fd426784ce03fc07a829104cf006402083310bda088c48182670507251c58f8b5f17b20d2c5eb40b988d200d40d0403388a60d4c05c803305060a24103854306362f8c23a8be885070d4c2298019017200cc14180ff06a600cc148c13f04e90a0e1988223050502e605c8bcd052202e418dcca9189211c465942918032114c05c8331044608ac5e6858304e902e600c845305220c6c07f80b90afe09d409f83d703f202ec78985a9046a079a18dc331044608ac141c24705060be6123827485d311a474d86f104a2396a148c453051203fc05c82c10926164c62c813f05210b061eb868c85230f9c47a881f08820ffc3c340b9845602e413a428980320cc42f682230922099c141cbd304df2f645dd850d07ca0c8a133c3310032088c2f6849104e9098667385930ac9061e0c38caa83e707540f9800b05120dc4315851d08de098444587cf088e0b044434217842e164c66a8b4308c22e3a10bcb4b1732118467341c599c6121c3158b4881e3136407841a58396101209fc57303de164c67741238ffe15dc2c98cf481ff2f4c2c98bdc81c70c6c12682d481730a0c24685930b0501d627b81231d49006619880751a7600646a580750e460ef400989d901ae02e412180e2817300646a580750e46126c22e89d706d20ef428680b881af352c0de84a51aad01d600c845d13ae352c20d8013066201d413380d7073a04fc29982e881af035c00c8d4b08ba275c20d80751ec61044009851301d2090c08583bd01c731341378cd281af00646a5845d13ae070c20d807504ce085c07d80d71ec610443368013093e144c07180ff01d20934085849b08da19dc1b483bd06b61cdc3be83e30d8602bc0fe86c51c7902e63d787f11a6e132c49440758032117400989d704ce352c20d8075073a04fc25c81a50a661f3407183310a9101d600c845d1a96275c20d80b907be144c074824d038a01d407180ff1eea36a402b815505f20ad2137c29104de1e24212426f8522202c3454267803211744eb8d4b0836070c137826686530d8439c8c0e84cf1174009826703890ba60f587cc838b37bc6a5841b038909be085862884cf0f7c29985131332127a0e2cd4b1eea069209fc013081237ba03acdef071a11746e488e3042e36a4765851300ea0f7a05ccdef071a0d42044c26f012a0e9a00cc0890b0202e400c8723027e25440e28328827f02242c080b9003204fc3dc8328827f02242c080b901ea006439182e9038a24c442888150b2609644a781d90e4602642bd804904ce0284788813e838b0ba439c8b69038a3072174c88d17120124174437782160fca1b0c1ff194d0d460858410869f234466340898112137a0f6cb95040a2d7a09fc69d065503d6085816908210066391810b066200646cf81ed0ada21444a8888d0f7224c404c8593129e3a5409f81eb010209340bb80f50142099e1b8862b097a0f8c32441ed8e4600640f6833104ce337c65482750f822f4c3a481eb0102313c121868a8183042c060426783da0cc4133800903d6010c1cd84c285d30e6c65a4267928e0e6c13a8bde83ff09d45e641ed99a62e3466381c580920e6a07ac38f01e904fe198831308c202841c780090232015c319814101eb0f2c4cc40d183260402060c38f01e9007e666801f17a102060de8331001207ac29e84c68033030425a80190ada25440e28480803305a400c8065096a0304391833103da020400481eb0086034466f8b43171e3364627800b0725034606881ff09ae0ba41a78b2b169204fc133434f80160d3c1bb83e518a90ba626b8b9507ba2e5c5b885fd04cf1e1c3f041ff97362d342748c5a81a32e2459e84e91891020620080d1042602045e98b43171e33641f380b50d0a229a040c08106c2135c5af8bd9086e2c7a040ccb517be2e6c0408b4c83db0cc42bd8e95038b17642f9869d0e6505a61e684f48033019425a80c10e460cc46698b8d198e2d04428804900160ddc62681eb17a20ba400c8ccd07c615ec2ec81ed0e6503062348d9b1d361bc4368825106a205a406041658016071205cc0b911a2100c085872303fe000c04984db02ca254439181ff0006136c19881eb0cee13846088ca91686099c5c744e18cee0e6a26dc5790006251c270894707350e2e1c58b8883ff1c8c08583310006024c26d81eb03fe)))) (q (q (q (ReplayFast.packedGroup 6 0x11b44fb8d9d18961de40c68d6f020a34c406cc18d1236054c15880d905a9021e2f6857d0a96001c25a863711fe0424382864b0d32312c195833f037a121406c8349010d03ae1f284b5003207640fc832b018603ac0d98c0c81d7064c134810d020211b424287ac806f18740458019048e150c39c80e5006e33cc66c8ceb08920f0c3f9836706820ae435740378032091c07287b30f0a03ac66b801f01fe0f9442c81e3023200dc5c740eb80321ebc69b85430b6e094c0758547024633b4093cd9d112e0d8c214836682471acc3db85ed0892183438f846d099618dc31c869910f617fc121867305aa19c2075c0eb19da367c44b40eb8a8617b425a84490c1a11b431b86390d3221ec12181bd1c620cb46cf81a30d7d03963d987850e7232e465f8c0d108a1f842db846d0566312a059cbd1199a32dc668825b03b207e41b58b8c808333cc0788cf480671004019857d0082084c5e88ccd0aee08141f5809b10b610ca020c0190066019c059804117b62f4c23e8bcf0e0e2f72020c3e701ca01042bb87ff19e603ac67a40418f5e1ecc2a187850081039665c8cc306e60392059c5810cb21874091892108fa15dc3ff82a9001a003c0598b48824715343d787b30d66150c3c287b700822f6c5e98bcf17b21124306847308de0d9c1658e6281e3112411c40b390c2121a040cbdd19ea330c677804d112d00ce1238019006601b65e88ccd19961b7465b4033806633cc1b28bda80671ebc3d985430f0a00cc0208bcf17b22f5c2248367112d010669b804d0b72221400e86bf067632fa019ccb917a61e8c66b401f9972335c3d08b428033006403f801f00660104103881702160fcc65340418082007c19881eb027e32a2020c01f0032010400180810166042c030806d07e6205a036c00300d902ce0208003003e081c059806d80da0e2a040c8d10083007c0198ca6803f010405980410102234419881eb000619dc00f80f10246042c1fb84870aee338c0f98b488247096c123894908da03d617086f481e317d400fc04101020cc40f5801f19ba316409184828103010405980808173251c27782df029215cc5c94081803e02040208003128e03c4091825b1b52015c4a38019000602e417080f50fa21fe4093810b07e6121c23e81490aee2d22093c25b11460b7c0a481d5081e2e5a091c5730aee33bc1bb8cf481e317d407840f597aa2d140a48b9081e32d2c15d8b9881032344020c1690066020402881230081020607a816903fe007c00c80b9006603c40858cd104b63c443288cc7199e332431d8081094209c4607847b1471020619881eb0102049c126817683ff03d400f803319a233245c68b41009207ce462800b0f7d05a60b480f1003e03d400c80b90066334466381c184b63c446678cc905c207643fc832b0f5611b423d8c0f0e0a0bf4381416982d203c2030c3d703f202ec78987d300c2079a0d3c165013503d607a80f082d3007c0198168830f0b04115416999a22f445a0825b009a07640fc8149171903c6019816501e1010602081658ae6332a078c01f0066026e2fa8cd080830cc40208cc6803f0cc400c8223003e026c07880b381660d7a078c22b006626346658ccd17a21494664409b8032007c19882230456091c468803313b2331c1d78c4c803f0064019801f013600e4663409b86620064111801f0ffe00cc663800301e2335c66c84bf19aa2d0c40285d104f61ed404d40f180660d3c00fc3310032088c019801f007203c41988ccd0aee01061d7804081e30064198822300722f4466685770a860ca41dd82170989007e00f83310032088c1238033075e01040018db303d6010c275404183d6313200fc947066200641118247006601043d78543103634bc00f80030506203413f816501e22e520b2c3eb0946087c5a3401f99922f44665801f199a0e8410f4041928e0cc400c8223048e00cc19b8041050605940e082b71bee11941ef841d0e6a072c1dd8b95001623020b2cb4119962e341a58ccc81370da4317403380660cc469d809b195200cc0b481650136061c07a8f63195632cc60585531891061e01981690216059400c80b901360d4c19881eb03e60204121824d02ee32c46558cb3030e31244cc84d9034d07ce07a8169813632a404d8033040e0cc40f5813e82cb026c65483310032088c04d8033066207ac40b813f875e3122091c5c907ae07e42578f42813700cc4c6809a820f01441e788828137006405c809a81ff30443ff873881e3002c5a4409b866200cc0f5809a81a7305c1f283d4813703c4069810b013600cc1a98019024603fc66e8cdb04b607640fb8177020e098431d83b116863c443288127094209c46c88c10824f02044cc824308821c6c6954107896a0e44106832a81ff03c404d81230aee034c08585810cee00cc1a980190b2631645cc8cf909b203fc13081f31696041c12982590cbe306a083cf1118b20d4c0ec81f7065605dc08384a104e2306c23c8f59024e0e1a083c11903263d7421540ff896a01941c883990bb203fc5a540f1813603c207fc1fd11be05942b340f18cee0c842c988eb18b1034e04d813f01360c842c98c59173203c4677409b80320cc4111809b115e006204dc677048e150c3c4809b11d6335c5c783e919b1026e5b88c5307d23152019c03313b2026a060c1f1065a06bc0c784fa8137) (ReplayFast.packedGroup 6 0x8430a84630fca0b3a01bc7af0f861acc39c8d371a5e1ef43a684bb1a7e1edc55686910a3a00dc121805f03aa02040ed8cdc810311b423b8d2b1836110c5a5405f86da39642ad855919ba33e4254823f089239041e882c5028900de0dd81cb1cb2337467c8893001e1702014c0170066019c014803704860944124873900be072c0dc86990655017e3d787bd0c3a196447d88f70d2e094c02f869106da1aec2ac846d0b6618443828cf319b22d24224812e80bf1acc3db87c30e9a339466a8ce30892390434a823f04021fcc1628160806f00a40dd81cb0c3a196439c88fb11ee1a5c129808101ca3352014c019197600dc12487390b6e00a460682530396075405d81b9167e1d3c068832a806f06ec0e580298032017a00bc02902ca00a400b803301361bc40e58d9b03d209442f48cc919961ebc3d987bd0f8e00dc34b844c806f16342ab86730e3900a600c80170bd2094401980370b4a049c04481ef005215cc677408999aa022467340378de2072c12880370cb223ec3e185430e72094c12d80e90d2e12ec60d836d0d760a6c2368705169503a63d787bd0102336466b843519a9020647b81fd11f6094c0728ce3040a02045ea40e58f5e1ef42a1869106da1aec14d855908da16cc3088705169102063d78d3718261f742f28c50806f1bc40e580190f5e00dc02fc69701ca020200bc0e902ca03a401980170f5e1acc69787b7024600646648ccf198e017c66888c50cce3dbc5a08c0f0486046409a88fc8247006465b40e98066005c0cb81b303de048c01480e88367065c00c85a4832f00cc00b81970f5e34dc0d941f1868210a441041b38366337466a81db8b0e336a0d9c1b301d3339c67c8cef06da03a20d9c25b122e0f2467241a799ce122c5ee41978032060e3d78037998632e43ad8cba802f00dc0b28697006e187400c87b30f0a150c0338ccf1996331c5688cb7089206a41e187f306ce0d0426680170e7201ba01bc037024f1a5c1234037806e00cc34b801901ca049c66c883b19a9049e3598d3f024e338c6798ceb078611241e84127824e209c67041278f5e34dc093854282ef2e5441d8b9080bf2e346678ccb198e017c65b4169971a2f440cb8cb6806f1a5c01b801900d9048e2b98ce081d311241a040b388b20f9c3d1869119c102b665d8bcf1716118459f40378d2e03a401b81cb0376048c0dc4037806603a405685ed02d200dc0f8814c806f3c4405981bd049a00da0b4c247003223ec12987c30e9a007c0b4816b02ee0a7c11f8243037610f475280e1023636ba0bbc7c11ade236c26587c508621104236889509ed05a612387af1a5e09bc74587dd18a903a634b8033015a05dc0748f1102d105de12387b30f0a1ce42a181cb02ee07140694177848e0a0c245827e81d300cc00c82470d6634fc39c80ad11ee23ec129816902ee076c074803682ef07141108b69185e0b0c61841698506091c3d98785009a1e8c44c8b9281d317b4126843d020603a407088d908d6060c08c851b0c6d02b600c85a50f5e1ce46978081039606ec0dc80ad02470924059c699065902b60e580190d2e0dcc05681c518522ec41f682cc815b0a2465d8cbf09462cfa040c8f70d2e0dca019c4b5006617a46cd86f104a2078c04080b30d120084195861508c6119c181855f1cea12dc003809111c202b2059c0330246069c37881e3039609442f480190165059e1068193015104fe0f184b51b5e36b409a81028167007c0a38cc30113096c11c847705c211043fc8624810300cc3788d9b04a217a425a801901021a2401081f90656185440384410606157c25b83bd01d61cbc1db84cb1c0e0c1408680b30de2072c4a3813f1cc60ed45ec8cd919ea022460b413f8f061e1c69787491cb21cec60d40818066048c04081a682471bc40ee8251096a048a040c0330de2078c0e5801901021a5c00f813f028f051c2c882e106de0b7c3e1414799de1e845a5413f979e330c1f3825b08ee1b52040c0330de207740e58251096a006409182470ebe0202091c6470c2600de34c81aa806700cc01b80f5024501165e88cb719a22e3412d8045010d048e34b81a681ff0cac482820e81eb12d434d832b037206f40ee8922807b15fc34d86650656169a01bc033006e00f434b8cdd04b612d40ec85b703de1a6c19540eb8bb215fc10a869b07f6104c1c2403d807a1a5c67c825b08ee03d201ec44904721a5c188800d001e2d2c5cc826503c600f40fc8369068233ba043c00f028d017625a82f505aa089c02e81b8806f006465c8cc1010e03ac2d2803681d7006406c82150d2e0f8c4448cc281b312d4106820b06561d5201bc5b704b600da043c019179e33041f38889006f1a5c6614033806e00cc6638ccf199a006465b85770c1a1ce438f846d181e132c26c8c4d00aa036429b4037806e00ca020c05507ea06340b34037803200dc0208cdd04b61ffc2db4041810e01042bb85b70fba094c12c825b19f2316460d83bf0c19021e65c8cc3197e330412d83e5122900de01b808701d633643ff83e50f5e14b407f8d37168604641ac81e30bad03ae01b808701d633cc2248311001a003c5a48861172903ae2bb85ed0afa152c00385b704a609640918c190fba0f9462b88ff031a11b40828d8109960362043c5ed0afa152c0038019197232fc49083e501d6094c12c8c0d010e)) (q (ReplayFast.packedGroup 6 0x91c00a85f100260cd400c8543058e1e2400b8ca7199632dc0368739181e34ec6cf83970346074a00bc247002a1ebc69b84b5002e038c00d8e51035e11b40ee835b03720da41188568802f005400c8017049a006c73484e501be055c0aa805503160cbc3fe401b848e006400a87c30e9a150c3c482c70f5e34bc2f8833501e6006c13280ff1a760e5c0fd80d301961cec1b481df171103fe12380ff02be2f5a07fc115003203fc079411582be2f6207fc50d112d005e00b824702fa17c40dd81bd1c6227d400d8e6909ca04fc46d8671065e36f4352401b81e60c1c5a4801b165503ce6258cbf0037013c00d40178be20cd40db4015802e0054654406b811a2032020c06b0d65005e0208017002a03cc65688a50896000c0df8b3c81e719f4624891f179a000c59e85730a8600342de4041802a010465340eb835606bc06dc19109f501060208017002a036c655836d113632bc07585f9171103ae1b68f43017609440e58cb10d2e10fa06dc0db01ea205c65787dd07ca03cc4228c490a5a302c236891d1679036e25a8bcd009a02e440b80eb060603fa05cc3e7101a1abc19d8096808300546538015002e010465680331955010600b8015040e150c65687a1167a38c41288cb108960102043cbcd0f4632b201cc81311be045200bc0150032329200ac0170006005401c80db010e04c439680b91e86090c5a18cdd001a21fa05cc13103de1cb40018116810f005c01c801501b6021c19981eb025e229400180b90ec22d0c66e8cdb1152203466a80f50ffd04be5c78cd7189e174c2564087802e036c3b08039002a2e3c5e9808719b900e600b8003002a00e40f780db025e04c43968116825f005c06d8015007207bc00187610172203206dc01501b5045e2e28b4281b7006465c40b9801e003458a4015802e005405c81310006036c08b81f9114a0b5c5ee8b4b19f20034224804d0c89045e098811701b6000c091800d000a1f0c2568311048e11244cf8cec82470b7c5a38b4b1ac219f4410829f13fe2caa06dc13101b6045e466850c81b700e4001833301b6003408b856d0ae60c4441686e0822f000c2e280db80720b7c5a3826b09b2233459540b9802e005405c833303d61d8400180190346036c2c08005101a1dc42bb831108821124010887d19e616140ef40db8ec22034123889d0f2102e606d8017002a006400181a3017216043b0831108821124010887d19f2021c5ed40b980061d84091857319de096c05c40db802e005401c80db1192091c19981eb0ec2000c2e284831655036e00b8039002a1d84001833301b6045a091c89901e1045e11182470e7204ba06dc161002d005600b8333002a34ec00b80030032030c06d80e9803212140cf8cc281b7006400b8333002a07ac001803901b5005600b8019002a03a408b812303f204dc09d81d8824700642d287391819045e0018333044600641b98b3f179e32fc6068829061e09642658c4b1b9a0722074c019128a000c0748019128a000c01c816481b712145c58cbd1156312a00ac019002e000c19980090306233400a8123030a07e40a281d8802b233400c8117030a3d0c0fc8243002a036a0c2c0190b4a120c6254183802e000c0b08019128a03a20b2c5a5024d058676c827b082a1a5c1fe414584b6330a074c0e9171504be32a880c824f121440641238bda3b6424b84c9073e09a40cd411786663b6413d8433070612aa07cc32d0371036e5e78cbf01b6330a078c5c5161d03a62428cc303ae2f3a02fc3c50092017a068c2511c5a068202fc00f00d61ab2020c60d06820d9c1aa82a480670db42b9827d0d7600040f840298f5e34bc2a1877b10ca0f0444240178052331c01980170082017c0148019199232dc6688ccf115207045a040ad80160012020c5ed002e034400c8029196e331c00b8ccf089201046078137039e0c42020c019005200cc6648017008215dc34b8ccc808332dc6638ccf08921834097846d168201043828243106d00a600b80330052017c00c80ad19ba32e466a8cdb06da03a405d81cb01df396474b8e4281d332e45c785f919a902b602f8019011202b41b680e9048603bc07886cb0b8e33e2078cc1b01e23062077c019011202b41b680ef03f20764129825b19f21124493846d0e0a0c440068b4a81df006404480ad0bf203ba043c25b010d03be5cc80f1172d03a61b685810376072c2c88cf9112603962248286815b33940788ce68113330c65d8cc104b611dc17081848053005c2f680d1011200a400b8033015a039412180e901de0964695874b067a2462077c697103103a612480e9039602ec0dc832b04d21a5c2bb8cf319c62e5422481d501de1dfc5a440e9848608f412986970aee33cc671844906da28b42368705037e2d22056c029015a039634b87fe815b005c0dd81cb1e860224014803301ca02b46098c1916d20db434b8449001e0f8460b85c10b621c5c3b440e5837617b400c8041087a097c14c854111b2039a068cd9b0de2094434481f70c2a1a6430540ad84b2071c39386fb0f3a11e407c81171e51022601480190d2e2482040cf43037600646068041087a02b412f84b305321bfa020c1bd03ee3d0c7888119065603840738743031e09a428783f108d500de129829f008100a601980170052017c2c086590032019c01b818280bf17a437882510d12) (ReplayFast.packedGroup 6 0x114023806b009624c4050800d10a901ae58f845105e22f6c5ea88a902b62f72023cb2b0b36314462b88231152056c62c4045802a00b4022401b805a007c00a801b004f22d4284806c803700b4286801f00260054013801b008a17145a0401b803e00542b68579093601cc00d8cfc808b143402285c5163d01161f3886f012e0dbc4968b4c804f00b400f80130032009c0228169120201ca013c0190346011c00f801500d615b4039802717762d7c5ef8bdd0b7e0aac3a58d5a804f007c2b680730032068c00a806f004e2dc45cd8175173101be5958b4d02ea2d2a013c01f0ada01cc25a836f00de009c0d28038804f208c0a4818905ca09640138c1680e70cd405b406f8ada007c19a81490842152c12d85ef19dd01ae023880c805b007c19a89090059018e1f382f6805b251c00f8013002a018c428801f002600b2031c01500c60c4c05083e701320f142ae4063928e018c58f806b161d018e4a3800d062d017e19a88b50a9201b202ec251020601b2020c3e707d6346a01bc00f0d7d00ce12484b3037500b6406800f001a2c4a00fc033003232e40168d9b008207e466b83c31952005466f849b04a21ce41c08c11189e04d44668119003e331a019c015005a366c02081f90936094400c85430066329465a8cad09ae19f44108037189100ce00a802d1b3601040fc849b00ba1f046b786f1045a094439c805f00c60a640f38003023230546098033181d018e09a80e708823ab4439405f802a00b46cd81f909361f044078019198a022426b866280bb00b46cd804103f20944718801900ba32946568b3d0cfa1e8462488cd194d017600a802d1b3601040fc8251025238c424d86f1039601740a3809b0262017c0268bd717ba0b84256405f8b8a048a02ec0151b3607e412881290de2072c00c8cc51986135c12d81c705c21c943cf8749085e09042208ea50c7d010600a805d0f7200b46cd81e904a200645c78041197101760168d9b03d2094400c805f09ae15e402e8ca500c62e2202ec02d00ba017c2bc84d70de2366c11681e904a201bc186844101ce0a640f3811900e6018e024806280e71ce45b4406f805a017402f84d71b36005400c8cbb0102030c0378f1100060cac65b88011986179c039869d197d01ce42783e5181a0a5c22080d080df00645c58b3f01d202b42f3879f1b8e0682031c5c3078a10b202ec02d04a238c400c805f09ae15e402e8ca517120234024816280bb00b41288e3100be135c37881cb002a018c03780490cee1d844a38073171a0dbc122805d16d101be00c82511c62135c03181a30af203c42bc84d702c5018e1288e3100322e2c59f80c3015a03a43cf8dc70ead017e6cd81e904a2005400c8cc500be2e6a01bc0a51d4900b601b80cd002a018c01687b9195201bc0fc8f130176072c7a1824303f204dc3d985430f8630443c2877b0d861d343458c4f02d6014c4cb8347119a0ef41198cc70356071c00e831d04a617945e9406f816200b466d8ca900c600dc00a8cd70c9a0f0c66b80150f72006439c86b302560e0460887b703d2313c0de816b119a090c66386050296007a016c063016200dc01684d70af201bc38f8cb080df3d0c12180bb03f2135c2bc81370e3e30642a187c305ce1e743a682531d061a2c2368c570e0a23fc184402d89ae15e4016806f08961f12037c5790a861e743d987850d6634fc3e184d70f8a1ce438f8e83088a2b9c67683c310420a2c000834305c201ba031c037019a02c400a8cdf19f6112406c8cf10176072c7a1824303f2005465a8137183a06fc5a6800304ca334c674836d047a018c51640d9835218242658c5b01a705ac029852911b5033612681f5037902c600c8cb9002a331426b8cc112ae00dc3e080890bfa3292044c0191972005466284d712ae0a7c00c8cb9002a329431f87390f8a05ac02988db181a110425384e707ea266429a8ece810332f465c8b8b04ee3312020c3c50092010201bc037002a022400a80810f7201dc5c740898f5233ec66d8b97078a012426b83b8810300540728941173501ae1f3840c806f005400c80370102223467f80030ec201aa040c037003202046608015003232e465b8b8b198a255c26b8003123e2cfc31f82eb1895020601b8947002a006465b89570006049a01bc0191982006401b8ca480bb02040c6805501c6017415a80b101520c7c17984190a9d020607f891a806f033400a8019197233144ab84d702da2f3c07980d301121f0439c85b70bfa020401b8c0c81a7006465c8015198a135c4ab80d301b2303407f829f01c601742fe87db056a1de406f8cc281b3135c4278eff197e0f8c06c821481ff01541fa816f09cd03ce66284d712ae18fc35040d3802a006466280d3053e038c02e85fd0fb63d6415a87791986303406fc2690bc9034e48d8159181a05e412c8386819b00645c58019002a32e465e8cc501860afa065c375089e1b6c0ef4045808a329a059c019179d01b622f848e803707e416b40179a762e6200ac0170df2005200bc0150be20cd448180150be2004c00c8247002e1ebc2a187b30f7a0b1c3e3801b194e33246668ccb196e01b439c8e230786303c5a0858f07de0da4066401b848e00642a187890f5e34dc2f8801b1ca211b41ae80cb1c9202ca065c3e5197d006e00c8247066a03cc07f8d3b0cee05dc0078316802f))) (q (q (ReplayFast.packedGroup 6 0x1364005827280370cdc0258942800b00146d48015128601442678c67006a318c01081be800b015c0288015006a0044003804300aa014c4a18061099e057463380050216006c1f9804518c9006e01a8015177e01444a18c61099e319c008843d04862de400586ef04a6042c00d83d912220b74012805f037100960288035002215b40e581e7046a06d401284050b52043c1b4861f09e20422002c01500a2250c2678c670ada001c2a580350022015c030843d04a2090c0298043068a00143b887ef00ce06e40f382350b4e16a401e8673077a24847208511193100f601e805080cf010c01a801500aa2efc630801100ae018421e824300a60d14377825300bf07a402f4061802a250c00380511cea014400a8943000e057401a805500a6010c02b8067090e006c030800b00fe234463383d91221019e02880151286176401e8e9480c300d40088345090e248400d8035128600143be806118ce004c72888ef12210186002878b0efa00d437b89110cf604b2012c035090e11f400580b5004a1b4c112405780c2015a032c2950559017e02f8b7880c3097c124811b01c20504082405f806a02d400586b100d21b4c1de83c50746318c18a834d02f20da41bf4057802a014401a8e1b03960a4c14681e105323d0c37f8bbf16f231a40658da918c5014600a851e80470dbc0118326806b005401a40478be201ec21d403580ba2cc401a8c63128615cc635804718ce008402880fd0ec62de2028cb3100a2000c63240518ae631ac02e8b31008e319c028886118d101464a1857318d600d4631802106da172c6018057177e0144062805f0ed21db469b8d6f1d5a30dc50f8953041a0f8c0b88357023e04e202fc3d1077a1daa02bc36d110a1dcc3bc8d3f1ade10bc1d283d0808f017419a857318d6015c4a14035806a319c03f8942806b095c6328943084e374463783530ae631ac14285ed18e2318402f8c69008e00d45df404798e211dc1a98331008e202410d404798e2109c3cb8713008d017e6e48395127e13040f2405d8aee31b2010c4410892008463740578be23a52025c01912ad00d623b86030ef21fd401a8c6f008f1eac129825d0cbe300a022c0271a3e00ee1ec8c70806b00d4049403988d613da016c32d029a0842014c0510b29009e391818700c1007e17a801d83560cb40a6401780ca005a00dc57719e9005e0f18265072a0b64467803a802b005c00a8019075a007a00ac019002e329400c8015002e255c00d8f11003e1ce400e80b3181a0cd40138008803b006400a89570052303200bc017003e004c6538017002a007c00d801d111a0cd469d87af1a6e00b405d81e3179a24f4442402d802e005400f801d111a150c3c483351a76021a00ec01d002a005c0164027804e1ebc69b803904a609b447d819303961c0c2688a7e80731c14080846d013e0d6c1b48e26805b32d45c482a71891007600b801f0026329c00f8e49002e00544468bcd0a861e24797801c804f0cd4004832f092a012c0a78702802f006c00b8027003e0cd469d8013002a21443e187390d86303c004890910d6012c0e58874804f005c00d801f002a3c4401680270ada126c4a887a901763d0c0fc815b0072072c77b894f1262173c72c8e971ccd00b60668251116a03dc7a18f22804f0054016801b1e22007c19a80171a76004c2a187390f122eb436487a302be1a4460a85ef182600e4013402d8036007c19a80171a76002443581cb03c6011200bc01f0026005400b885100ee2e3200bc017003e0cd400a802d001239240218047002a150c39c8789183a2da441e8bfe805b005400b8947005a011e04c8815001e04f2016c0170a861ce43c48bad0f4a2da200bc01f066a367c00d8015008e392402580170132253c007825b003e0cd400481d90d2621fa00bc015003e392402587c30e9a1b0c00f8335005a38cc007801680970cbc7368eea808f006c00f83350012005402b81c500be072c0f180451262126c4a887a906da056c077894e808b23ec129825b0e0a12540d3403983c600e2013cbad183a305c0888c1a8037009c00d80151119009e00d8019004e329200dc045002a00644ab80450036007c009801510a2007c2b68073002a205415e877b0142044c4a7401b8036007c0098335002a34ec0f5849b014221444a8815b008e253c3d4825b076224c400f833503d634ec019815b002a3c6401c82a1032a072c1f1804a808b009c00d801f066a005400c81eb0089012e47686d4804f007c19a801b1a76009a023cd9b116a01b402e81f71f15009e01380190cee068c18b402d8f861d34361880d1c6605ca013c01b1c92007a00dc01b0032329400d801f002a0064013865700262f3c65d8cb7167e0dc413c862d197e17bc0ad845b02bd009e00a801f004e006c00c89570059009e02f8026808b312c31f80150032331400f87391ac23034661832f09960e22016c01900362cfc5e7801919820054662801f0026019c25a854d0f861ecc361874d0f8e00b4661825b0fd239646968cbf039607440e68203037606e401c824303d232f411d867502560a8c205858c805b004c65b85ef02bd006e00d8015167a22345e6801f0026329c1f3852c8037007c00d8657005a004c00a80451992313431a8bd1199e2d04025800d051e0dd40ea82370b3e1f4418c4045802a007c00d8657005a) (ReplayFast.packedGroup 6 0x31cc63681eb06fa30da007c01b006e2de2004c015002e31b40048b31093a03f40d88758801300e419a8009001e2de40d8804880130cd40118008802f00e419a8015007e00240208d3b002e318a020c26503c601c201fc01518c62cc4636804b002a0cd469d81eb16f230dc005804e807300e401dc013004100e600a8039007e00ec598801d177e01842f78c7108fe011a01fc01516f203f400680150072003c01f403b8072005401d803f98c6005422e81c313ae31c41b48040807700e400a836f008231c42f7803e806301fc639400587ce013402282a500a20f9c02685f100620014023803b18e60ef41e284cb08da137421c805b053a3104003817e80b72e040038c3e809f013c02d872118e5014e01b801a8093078c4358008806f012401b4039802a300a016c01518c5001e0b58053000e00b40a9819100720cb41248065026900e601688db02d6001c0298153032200740c682d3055e26347258997121a366c03681ab049201a2016c4cb000e007400a816b00d6265c0fc81f500c614cc271850309ee3a944718ecb052a090c12881eb0072063414f822907c631bc01687870e92203c037402d805a165c631406380d6265c0038067018e018c72584e7035a101c12481af01b60cb2035c00700ce031c00e8e4b0a0a024427380cd1e2603aa033c063000e00740b580530f1e020c0fc850500e60f6a031c007003a392c0b580530a6a14e408380c90106093c2098ecb00c611ac09a8daf0de1018e0b5878f000e014c124832d03220c7405740079c9605ac029806b000e1e3c04181f5094e034a003c06700d6018c282841f13b20f6c05d80071039019e0358e4b132e019c0fa80d3000e0b4406a406f847e01ba035c00713b205ac029806b0a6614e476783db03f202ec04e834680d701d403b80c1068e01ac40e81b880ef046c124813480eb2764725816b00a63b2c0ce850308d609443788135053236b2039c05302d601cc1e581ad09ee047403a4073879e020c211834c80df31e426a8c7e80db14cc2858eca8073019c0038e4b02d6014c27d83f5031e3b3c0d585350a72046c125803880d70d1c20f899680d33a947c1813480cf05ac0298083045e265a031c0cd01a5018600e8045177d017e639805f186e134c26e88d301f631ba02fc01318ca0cc40f5804a80bb0494345824301ad012e0258bbe800b00140314059800a0b8a02bc0050171015600283ae80a30014164404b800a09d2023c00510c90116002815e80830014140403f800a0c1a01ec005007d00ee0028690806b00142414033800a1fc2018c0050d5d00be00287b2805b00141d94029800a16d2003c0071211007e00287c2803b001c69d40118012001e788801d0022062c00a833500222efc199801d0052050c250805718060cc4003884d02f600b44348095011e2174412801f05f6217c0768831006200bc43181bb0372037403c807d10da05444338339187100b619a8015003a300c0088bbf066600a42508143109a05ec198800707f6033c2098085010607e40b58c4118720de461d401180ae0c0c0628057006a022c199801d066a0054014814309420164008885d00a216bc023402980ae00740038033018a00a40548191007500a61818056803b015c182801d066a0ccc02a401d800e00cc062802d02ce0cb400e8029037900b601980c5000e00b4054819300ad00b6019803d018a012c0168035020100f606280071a9a02ac1808056806700541998bbf007a01742008213008200cc42d804502da31ca02ec69d00af0cb450c801c807b1a5c0028015177e0ccc2008213007a010442d80450d2231a40f1869901f1007e192801e80ab0bfc02a810d0242126202ac30505fe0412028c335066612840a1882510be087405e82ed04121ba2025c333000e0c0405180a7017e16841fd4047818a0ccc0038d4d01520fe420986870331011610c8c8a80830f9c1f58c8a807b084c1998401177e0cc41b9804110b500ee00380c5033202a2014c2db005100d600382fb05fa02a2019c33518cd009e002804d0171009600285c48047010c006401b800a150a006c80d000b006c00a800500a2250c02e8c0318ca004c20b8c6718de003463188af0cd2008c6388c69186e318423d84d904ba177c218400d806a00343c94023802a0014601801b18ca004c63380511286017420b8c6f006a22bc3348c7118d2318423d867904ba11043d585c9123e1c4c5bc8225177d006e01a8023001a006a011c0151286318c011807f18cd008e00a80051806250c198805d00a2088c638847f006a0eac005870916f1006e00d83a90069008600a8c648037008c01a4005800a005402e4005804a005401080050cee006c01a8011068a00cc21e825118d2318c61b8b7918de0f141ba83270c3604cc6324025804a00544a1402581ea0142010c01500a23d0c0fc8d9b1e2601744a180bb003600146318c6f186e008407a8c688043013c01a800d002a017402880110ada15341ba8e1f0c360c7c2ed8c67070a004c1de832718c9006e00c805d004e00f400c80510042006c01283d706620014111867700763192013c01900a200841e983cd0036009c633403d806a002c00c805100420f5c5bc4027835a122402340258032014401083d307e60172010c8e3003601fc00c844100a200d4008802701fa001461b8c6716f2)) (q (ReplayFast.packedGroup 4 0x4598800706de002401e400b80120054000800300420014003800d00160dbc598400d802a31ba005c4490079002600a80010fce001a000c0150002010c00880fc80030034004801d002a001c00180210002015c5df4009802a141c0034003800e00540018b3100122efc0268024801304c448f8005000e016401a8b70800b00140044007800a001c004c01518cd001e01680070042005402580150662015410d4007801236a40218015000e000c5984007801a002c0038b788013005402a8c36800b005400b8c63002631940078bbf000a002200bc019002a31ac03f805f18c1003e00a81b1001e0cd40f58c3718c2007c3a6805d0061003e0078c628013005c004803a802f00ec00d8023002a005c5df4023802a00646358c6d005e1f641f685d10051006e0118cbb19c6009c00d8789131a006467083e91721009e0118cbb19c62f5400c837b19c1008e013803300460cd469d837917a900ce01380531721009e0118053004e2e545bc801703da0602013c023036200541b68bbf0a7e31b2011c019002a31aa00cc0130042006400a802318c606c400a800e804700545df802700590066009802300323192011c0190096133c6d4804318e6392461b84dd08aa00ca00bc3351a76005400d8789002e31b45bc83e918d5005e00a8335099e) (ReplayFast.packedGroup 1 0xe0014001802100020054004800b16620dbc37882510396003422080e7021e0194015843d04aa1d5c3b986f718e1003600a80030042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28467 : (runProg 6 (evenMask 217) (s28467,get4 s28467 0) p28467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h57 h66 h67 h73 h74 h82 h83 h85 h89 h101 h111 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s28467 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1155,Z5353,Z1155,Z1155⟩,⟨(R (R Z2029 u101 101) u111 111),Z7305,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨(R Z294 u66 66),Z4748,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1425 32),Z6066,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2210,(R Z7590 u83 83),Z2210,Z2210⟩,Z3180⟩,⟨⟨Z548,Z4949,Z548,Z548⟩,⟨(R u96 Z1606 96),Z6646,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),(R Z7693 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3436⟩,⟨⟨Z738,Z5178,Z738,Z738⟩,⟨Z1848,(R Z6965 u83 83),Z1848,Z1848⟩,Z2734,Z3661⟩⟩,⟨⟨⟨Z160,Z3881,Z160,Z160⟩,⟨(R u32 Z1218 32),Z5546,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),(R Z7348 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R (R Z3020 u51 51) u57 57) u63 63)⟩,⟨⟨Z330,Z4805,Z330,Z330⟩,⟨Z1472,Z6274,Z1472,Z1472⟩,⟨(R Z2241 u111 111),(R Z7627 u83 83),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨⟨Z600,Z5039,Z600,Z600⟩,⟨(R u96 Z1646 96),(R Z6737 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),Z7790,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3500⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5211,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u37 Z1873 37),(R Z6990 u89 89),(R u37 Z1873 37),(R u37 Z1873 37)⟩,Z2776,Z3708⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4168,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5720,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2136,(R Z7418 u83 83),Z2136,Z2136⟩,Z3075⟩,⟨⟨Z378,Z4913,Z378,Z378⟩,⟨(R u32 Z1521 32),(R Z6446 u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),(R (R Z7649 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3327⟩,⟨⟨Z646,Z5070,Z646,Z646⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6820 u21 21) u85 85),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u49 Z2501 49),Z3542⟩,⟨⟨(R Z957 u3 3),Z5253,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨(R u37 Z1929 37),(R (R Z7096 u83 83) u89 89),(R u37 Z1929 37),(R u37 Z1929 37)⟩,(R u127 Z2822 127),Z3767⟩⟩,⟨⟨⟨Z263,Z4536,Z263,Z263⟩,⟨Z1379,(R (R Z5981 u21 21) u85 85),Z1379,Z1379⟩,⟨(R u74 Z2177 74),(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R Z3130 u57 57)⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4932,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1560 96),(R (R Z6478 u21 21) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2328,(R (R Z7673 u21 21) u85 85),Z2328,Z2328⟩,Z3384⟩,⟨⟨(R Z692 u10 10),Z5132,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R Z1812 u115 115),(R Z6890 u89 89),(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z2673,Z3618⟩,⟨⟨(R u82 Z1030 82),Z5274,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1976,(R Z7118 u89 89),Z1976,Z1976⟩,(R Z2890 u128 128),Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3866,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨Z1173,Z5376,Z1173,Z1173⟩,⟨(R u48 Z2041 48),(R Z7330 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2982⟩,⟨⟨(R Z299 u66 66),Z4760,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1432 32),(R (R Z6122 u21 21) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2219,(R Z7600 u83 83),Z2219,Z2219⟩,Z3189⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4967,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1628 32),Z6715,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2378 112),(R Z7713 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3445⟩,⟨⟨Z742,Z5193,Z742,Z742⟩,⟨Z1853,(R (R (R Z6971 u21 21) u85 85) u89 89),Z1853,Z1853⟩,Z2750,Z3668⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4052,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1235 96),Z5603,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2084,Z7358,Z2084,Z2084⟩,(R u127 Z3026 127)⟩,⟨⟨(R Z347 u67 67),Z4843,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1482,(R (R Z6301 u21 21) u85 85),Z1482,Z1482⟩,⟨(R u48 Z2248 48),(R (R (R Z7636 u21 21) u85 85) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z622,Z5058,Z622,Z622⟩,⟨(R u96 Z1652 96),Z6769,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2462 48),Z7851,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3506⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5223,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u37 Z1881 37),Z7008,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R Z2783 u114 114),Z3719⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4212,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z5743,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2144,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2144,Z2144⟩,Z3081⟩,⟨⟨Z383,Z4919,Z383,Z383⟩,⟨(R u32 Z1531 32),(R (R Z6453 u21 21) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2287 112),(R (R Z7654 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3335⟩,⟨⟨Z653,Z5078,Z653,Z653⟩,⟨Z1749,(R (R Z6825 u21 21) u85 85),Z1749,Z1749⟩,(R u113 Z2518 113),Z3559⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5260,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1943,(R Z7105 u83 83),Z1943,Z1943⟩,Z2829,Z3774⟩⟩,⟨⟨⟨Z270,Z4628,Z270,Z270⟩,⟨Z1405,Z6002,Z1405,Z1405⟩,⟨(R u74 Z2182 74),(R (R (R Z7572 u21 21) u83 83) u85 85),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3137⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4937,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1574 32),(R (R Z6485 u21 21) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R Z2343 u101 101) u111 111),(R (R Z7677 u21 21) u85 85),(R (R Z2343 u101 101) u111 111),(R (R Z2343 u101 101) u111 111)⟩,Z3392⟩,⟨⟨(R Z697 u10 10),Z5140,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1818,(R (R Z6920 u21 21) u85 85),Z1818,Z1818⟩,(R (R Z2677 u114 114) u115 115),Z3633⟩,⟨⟨Z1095,Z5287,Z1095,Z1095⟩,⟨(R u37 Z1992 37),(R Z7126 u89 89),(R u37 Z1992 37),(R u37 Z1992 37)⟩,(R u113 Z2924 113),Z3842⟩⟩⟩,⟨⟨⟨⟨Z141,Z3871,Z141,Z141⟩,⟨(R (R Z1196 u83 83) u85 85),Z5473,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2050 48),(R (R Z7336 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2991⟩,⟨⟨Z310,Z4772,Z310,Z310⟩,⟨(R u96 Z1446 96),Z6162,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2229,(R Z7604 u83 83),Z2229,Z2229⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z586 u10 10),Z4972,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1633 32),(R Z6720 u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2388 112),(R Z7726 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3451⟩,⟨⟨Z764,Z5197,Z764,Z764⟩,⟨Z1858,(R (R Z6976 u21 21) u85 85),Z1858,Z1858⟩,(R Z2759 u50 50),Z3680⟩⟩,⟨⟨⟨Z185,Z4100,Z185,Z185⟩,⟨(R u96 Z1242 96),Z5658,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7388,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3035⟩,⟨⟨(R Z352 u67 67),Z4901,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1508,(R (R (R Z6401 u21 21) u83 83) u85 85),Z1508,Z1508⟩,⟨(R u48 Z2255 48),(R (R (R Z7640 u21 21) u85 85) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3319⟩,⟨⟨Z632,Z5062,Z632,Z632⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6806 u21 21) u83 83) u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u48 Z2471 48),Z3514⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5230,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u37 Z1891 37),Z7058,(R u37 Z1891 37),(R u37 Z1891 37)⟩,Z2790,Z3758⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4260,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z5776,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R Z2162 u10 10),(R (R Z7428 u21 21) u85 85),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R Z3100 u128 128)⟩,⟨⟨Z401,Z4924,Z401,Z401⟩,⟨(R u32 Z1535 32),(R (R Z6459 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2305,(R (R Z7658 u21 21) u85 85),Z2305,Z2305⟩,Z3351⟩,⟨⟨(R Z665 u73 73),Z5097,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z6838 u89 89),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,Z2646,Z3566⟩,⟨⟨Z997,Z5264,Z997,Z997⟩,⟨Z1966,(R (R Z7109 u21 21) u85 85),Z1966,Z1966⟩,Z2841,Z3800⟩⟩,⟨⟨⟨Z276,Z4688,Z276,Z276⟩,⟨(R (R Z1410 u83 83) u89 89),Z6022,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2193,(R (R (R Z7576 u21 21) u83 83) u85 85),Z2193,Z2193⟩,Z3156⟩,⟨⟨Z522,Z4941,Z522,Z522⟩,⟨(R u32 Z1580 32),(R Z6498 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2350 48),(R (R Z7681 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3399⟩,⟨⟨Z705,Z5144,Z705,Z705⟩,⟨Z1828,(R (R Z6934 u21 21) u85 85),Z1828,Z1828⟩,(R u49 Z2686 49),Z3641⟩,⟨⟨(R u82 Z1133 82),Z5304,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2002,Z7133,Z2002,Z2002⟩,(R u113 Z2936 113),Z3852⟩⟩⟩,⟨⟨⟨⟨Z155,Z3876,Z155,Z155⟩,⟨(R (R Z1200 u83 83) u85 85),Z5542,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u112 Z2065 112),(R (R Z7340 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z2997 u114 114)⟩,⟨⟨(R Z322 u3 3),Z4776,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1456 96),(R (R Z6246 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2236 u111 111),(R Z7620 u83 83),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u74 Z593 74),Z4977,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1642 32),Z6730,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),(R Z7732 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3456⟩,⟨⟨(R Z773 u111 111),Z5201,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1865,(R (R Z6980 u21 21) u85 85),Z1865,Z1865⟩,Z2769,Z3701⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4148,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1255,Z5695,Z1255,Z1255⟩,⟨(R Z2131 u73 73),(R Z7413 u83 83),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3052⟩,⟨⟨Z360,Z4909,Z360,Z360⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6422 u83 83),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),(R (R Z7645 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3323⟩,⟨⟨(R Z639 u9 9),Z5066,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1723,(R Z6815 u83 83),Z1723,Z1723⟩,(R u112 Z2481 112),Z3533⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5247,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R u37 (R Z1896 u33 33) 37),Z7066,(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,(R Z2810 u51 51),Z3762⟩⟩,⟨⟨⟨Z247,Z4384,Z247,Z247⟩,⟨Z1374,Z5943,Z1374,Z1374⟩,⟨(R u74 Z2169 74),(R (R Z7432 u21 21) u85 85),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3105⟩,⟨⟨(R u74 Z497 74),Z4928,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1556 96),(R (R Z6470 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u37 Z2313 37),(R (R Z7669 u21 21) u85 85),(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3357⟩,⟨⟨(R Z670 u73 73),Z5107,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6855,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R (R Z2651 u50 50) u51 51),Z3614⟩,⟨⟨(R Z1015 u18 18),Z5269,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1970,(R (R Z7114 u21 21) u85 85),Z1970,Z1970⟩,Z2867,Z3821⟩⟩,⟨⟨⟨Z287,Z4739,Z287,Z287⟩,⟨(R u32 Z1414 32),(R (R Z6053 u21 21) u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2204,(R (R Z7583 u83 83) u89 89),Z2204,Z2204⟩,Z3166⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4945,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u127 (R u96 Z1602 96) 127),Z6542,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u48 Z2360 48),(R (R Z7685 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3427⟩,⟨⟨Z724,Z5157,Z724,Z724⟩,⟨Z1844,(R (R (R Z6959 u21 21) u83 83) u85 85),Z1844,Z1844⟩,(R u49 (R u37 Z2698 37) 49),Z3647⟩,⟨⟨(R u82 Z1140 82),Z5330,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R (R Z2024 u101 101) u111 111),Z7163,(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,Z2959,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1165,Z5363,Z1165,Z1165⟩,⟨Z2030,(R (R (R Z7320 u21 21) u83 83) u85 85),Z2030,Z2030⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨(R Z295 u66 66),Z4751,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1426 32),Z6074,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2212,(R Z7595 u83 83),Z2212,Z2212⟩,Z3181⟩,⟨⟨Z557,Z4950,Z557,Z557⟩,⟨(R u127 (R u96 Z1607 96) 127),Z6666,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u112 Z2375 112),(R Z7695 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3437⟩,⟨⟨Z739,Z5183,Z739,Z739⟩,⟨Z1850,(R Z6966 u83 83),Z1850,Z1850⟩,Z2736,Z3663⟩⟩,⟨⟨⟨Z161,Z3980,Z161,Z161⟩,⟨(R u32 Z1221 32),Z5548,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2074 112),(R Z7349 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R (R Z3021 u51 51) u57 57) u63 63)⟩,⟨⟨Z335,Z4807,Z335,Z335⟩,⟨Z1473,Z6278,Z1473,Z1473⟩,⟨Z2242,(R Z7630 u83 83),Z2242,Z2242⟩,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨⟨Z616,Z5044,Z616,Z616⟩,⟨(R u96 Z1648 96),Z6738,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2456 48),Z7795,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3501⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5212,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u37 Z1874 37),(R Z6991 u89 89),(R u37 Z1874 37),(R u37 Z1874 37)⟩,Z2780,Z3710⟩⟩,⟨⟨⟨Z194,Z4172,Z194,Z194⟩,⟨Z1307,Z5727,Z1307,Z1307⟩,⟨Z2138,(R Z7420 u83 83),Z2138,Z2138⟩,Z3077⟩,⟨⟨Z379,Z4915,Z379,Z379⟩,⟨(R u32 Z1522 32),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),(R (R Z7650 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3328⟩,⟨⟨Z647,Z5071,Z647,Z647⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z6822 u21 21) u85 85),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z3553⟩,⟨⟨(R Z958 u51 51),Z5255,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u37 Z1930 37),(R Z7097 u83 83),(R u37 Z1930 37),(R u37 Z1930 37)⟩,Z2823,Z3769⟩⟩,⟨⟨⟨Z265,Z4568,Z265,Z265⟩,⟨Z1380,(R (R Z5982 u21 21) u85 85),Z1380,Z1380⟩,⟨(R u74 Z2178 74),(R (R (R Z7568 u21 21) u83 83) u85 85),(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R (R Z3131 u57 57) u63 63)⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4933,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1561 96),(R (R Z6481 u21 21) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2331,(R (R Z7674 u21 21) u85 85),Z2331,Z2331⟩,Z3385⟩,⟨⟨(R Z693 u10 10),Z5133,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6891,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z2674,Z3619⟩,⟨⟨(R u82 Z1031 82),Z5275,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1977,(R Z7121 u89 89),Z1977,Z1977⟩,(R Z2891 u128 128),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1184,Z5379,Z1184,Z1184⟩,⟨(R u48 Z2044 48),(R (R (R Z7332 u21 21) u85 85) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2984⟩,⟨⟨Z300,Z4762,Z300,Z300⟩,⟨(R u96 Z1440 96),Z6134,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2223,(R Z7601 u83 83),Z2223,Z2223⟩,Z3190⟩,⟨⟨(R Z563 u67 67),Z4969,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1629 32),Z6716,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2385 112),(R Z7721 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3446⟩,⟨⟨Z749,Z5194,Z749,Z749⟩,⟨Z1854,(R (R Z6972 u21 21) u85 85),Z1854,Z1854⟩,Z2754,Z3670⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4056,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1236 96),Z5610,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7360,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3029⟩,⟨⟨(R Z348 u67 67),Z4854,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1485,(R (R Z6302 u21 21) u85 85),Z1485,Z1485⟩,⟨(R u48 Z2249 48),(R (R (R Z7637 u21 21) u85 85) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z626,Z5059,Z626,Z626⟩,⟨(R u96 Z1653 96),(R (R Z6781 u21 21) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u48 Z2463 48),Z3509⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5224,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u37 Z1885 37),Z7017,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2785 u114 114),Z3721⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4216,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u74 Z1349 74),Z5744,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2158 u10 10),(R (R Z7424 u21 21) u85 85),(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3086⟩,⟨⟨Z385,Z4921,Z385,Z385⟩,⟨(R u32 Z1532 32),(R (R Z6454 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2295,(R (R Z7655 u21 21) u85 85),Z2295,Z2295⟩,Z3337⟩,⟨⟨Z654,Z5083,Z654,Z654⟩,⟨(R Z1759 u114 114),(R (R Z6827 u21 21) u85 85),(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z3560⟩,⟨⟨Z989,Z5261,Z989,Z989⟩,⟨Z1950,(R Z7106 u83 83),Z1950,Z1950⟩,(R u127 Z2833 127),Z3793⟩⟩,⟨⟨⟨Z272,Z4644,Z272,Z272⟩,⟨(R (R Z1407 u83 83) u89 89),Z6006,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2183,(R (R (R Z7573 u21 21) u83 83) u85 85),Z2183,Z2183⟩,Z3139⟩,⟨⟨Z512,Z4938,Z512,Z512⟩,⟨(R u32 Z1575 32),(R (R Z6486 u21 21) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2345 u101 101) u111 111),(R (R Z7678 u21 21) u85 85),(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,Z3394⟩,⟨⟨(R u74 Z702 74),Z5141,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1820,(R Z6921 u89 89),Z1820,Z1820⟩,(R (R Z2678 u114 114) u115 115),Z3635⟩,⟨⟨(R (R Z1116 u18 18) u21 21),Z5293,(R (R Z1116 u18 18) u21 21),(R (R Z1116 u18 18) u21 21)⟩,⟨(R u37 Z1993 37),(R Z7127 u89 89),(R u37 Z1993 37),(R u37 Z1993 37)⟩,(R u113 Z2927 113),Z3847⟩⟩⟩,⟨⟨⟨⟨Z152,Z3872,Z152,Z152⟩,⟨(R (R Z1197 u83 83) u85 85),Z5511,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u112 Z2058 112),(R (R Z7337 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z2993 u114 114)⟩,⟨⟨Z316,Z4773,Z316,Z316⟩,⟨(R u96 Z1450 96),Z6166,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2230,(R Z7614 u83 83),Z2230,Z2230⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z588 u10 10),Z4973,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1636 32),Z6722,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2389 112),(R Z7728 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3452⟩,⟨⟨Z767,Z5198,Z767,Z767⟩,⟨Z1859,(R (R Z6977 u21 21) u85 85),Z1859,Z1859⟩,Z2763,Z3684⟩⟩,⟨⟨⟨Z186,Z4116,Z186,Z186⟩,⟨(R u96 Z1244 96),Z5665,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2112,Z7391,Z2112,Z2112⟩,Z3041⟩,⟨⟨Z353,Z4904,Z353,Z353⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R (R Z6402 u21 21) u83 83) u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3320⟩,⟨⟨Z633,Z5063,Z633,Z633⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6807 u83 83) u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u112 Z2477 112),Z3528⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5236,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u37 (R Z1892 u33 33) 37),Z7062,(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,Z2797,Z3759⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4308,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1360,Z5879,Z1360,Z1360⟩,⟨Z2164,(R (R Z7429 u21 21) u85 85),Z2164,Z2164⟩,(R Z3101 u128 128)⟩,⟨⟨Z403,Z4925,Z403,Z403⟩,⟨(R u96 Z1546 96),(R (R Z6465 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u37 Z2310 37),(R (R Z7659 u21 21) u85 85),(R u37 Z2310 37),(R u37 Z2310 37)⟩,Z3352⟩,⟨⟨(R Z666 u73 73),Z5100,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1765,Z6846,Z1765,Z1765⟩,Z2648,Z3572⟩,⟨⟨Z998,Z5265,Z998,Z998⟩,⟨Z1967,(R (R Z7111 u21 21) u85 85),Z1967,Z1967⟩,Z2864,Z3810⟩⟩,⟨⟨⟨Z281,Z4733,Z281,Z281⟩,⟨(R Z1411 u83 83),Z6026,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2200,(R (R (R Z7577 u21 21) u83 83) u85 85),Z2200,Z2200⟩,Z3158⟩,⟨⟨Z531,Z4942,Z531,Z531⟩,⟨(R u96 Z1599 96),(R Z6506 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),(R (R Z7682 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3422⟩,⟨⟨Z706,Z5145,Z706,Z706⟩,⟨Z1830,(R Z6935 u89 89),Z1830,Z1830⟩,(R u49 (R u37 Z2687 37) 49),Z3642⟩,⟨⟨(R u82 Z1134 82),Z5305,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z2009,Z7134,Z2009,Z2009⟩,(R Z2942 u89 89),Z3854⟩⟩⟩,⟨⟨⟨⟨Z156,Z3877,Z156,Z156⟩,⟨(R u32 Z1206 32),Z5543,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2067 112),(R (R Z7341 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z2998 u114 114)⟩,⟨⟨(R Z323 u3 3),Z4778,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1457 96),(R Z6250 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2237 u111 111),(R Z7624 u83 83),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u74 Z594 74),Z4994,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1643 96),Z6732,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),Z7737,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3460⟩,⟨⟨(R Z774 u111 111),Z5202,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1866,(R (R Z6981 u21 21) u85 85),Z1866,Z1866⟩,Z2770,Z3703⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4152,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1275 u9 9),Z5699,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R Z2133 u73 73),(R Z7414 u83 83),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3054⟩,⟨⟨Z372,Z4910,Z372,Z372⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6426 u83 83),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2274 112),(R (R Z7646 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3324⟩,⟨⟨(R Z640 u9 9),Z5067,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1725,(R Z6817 u83 83),Z1725,Z1725⟩,(R u112 Z2483 112),Z3534⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5248,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R u37 (R Z1897 u33 33) 37),(R (R Z7070 u21 21) u85 85),(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,(R (R Z2813 u51 51) u63 63),Z3763⟩⟩,⟨⟨⟨Z258,Z4392,Z258,Z258⟩,⟨Z1375,Z5951,Z1375,Z1375⟩,⟨Z2170,(R (R Z7433 u21 21) u85 85),Z2170,Z2170⟩,Z3115⟩,⟨⟨(R u74 Z498 74),Z4929,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1557 96),(R (R Z6473 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2314,(R (R Z7670 u21 21) u85 85),Z2314,Z2314⟩,Z3359⟩,⟨⟨Z671,Z5110,Z671,Z671⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6885,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R (R Z2652 u50 50) u51 51),Z3615⟩,⟨⟨(R u82 Z1027 82),Z5270,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R Z1971 u101 101),(R (R Z7115 u21 21) u85 85),(R Z1971 u101 101),(R Z1971 u101 101)⟩,Z2870,Z3823⟩⟩,⟨⟨⟨Z288,Z4742,Z288,Z288⟩,⟨(R u32 Z1419 32),(R (R Z6054 u21 21) u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2205,(R (R Z7585 u83 83) u89 89),Z2205,Z2205⟩,Z3167⟩,⟨⟨(R Z537 u3 3),Z4946,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u96 Z1603 96),Z6574,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2361 48),(R (R Z7686 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3428⟩,⟨⟨Z735,Z5160,Z735,Z735⟩,⟨Z1845,(R (R Z6960 u83 83) u89 89),Z1845,Z1845⟩,(R u113 Z2708 113),Z3649⟩,⟨⟨(R Z1145 u85 85),Z5332,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2025 u101 101) u111 111),Z7169,(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,Z2962,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3863,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨Z1167,Z5368,Z1167,Z1167⟩,⟨(R u48 Z2035 48),(R Z7323 u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨(R Z296 u66 66),Z4757,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1430 32),Z6090,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2214,(R Z7596 u83 83),Z2214,Z2214⟩,Z3182⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4957,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u127 (R u96 Z1608 96) 127),Z6686,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u112 Z2376 112),(R Z7696 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3439⟩,⟨⟨Z740,Z5184,Z740,Z740⟩,⟨Z1851,(R Z6968 u83 83),Z1851,Z1851⟩,Z2748,Z3665⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4028,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u96 Z1229 96),Z5551,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2076 112),Z7356,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z341,Z4817,Z341,Z341⟩,⟨Z1476,Z6282,Z1476,Z1476⟩,⟨(R u48 Z2243 48),(R (R (R Z7633 u21 21) u85 85) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨Z618,Z5048,Z618,Z618⟩,⟨(R u96 Z1649 96),(R Z6766 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2458 48),Z7823,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3503⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5213,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u37 Z1879 37),Z6999,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2781 u114 114),Z3715⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4184,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1328 u10 10) u18 18),Z5733,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨Z2141,(R Z7421 u83 83),Z2141,Z2141⟩,Z3078⟩,⟨⟨Z380,Z4916,Z380,Z380⟩,⟨(R u32 Z1523 32),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),(R (R Z7651 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3331⟩,⟨⟨Z648,Z5074,Z648,Z648⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z6823 u21 21) u85 85),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R u113 Z2515 113),Z3555⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5258,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u37 Z1931 37),(R Z7102 u83 83),(R u37 Z1931 37),(R u37 Z1931 37)⟩,(R u127 Z2827 127),Z3771⟩⟩,⟨⟨⟨Z267,Z4584,Z267,Z267⟩,⟨Z1383,(R Z5986 u89 89),Z1383,Z1383⟩,⟨(R u74 Z2180 74),(R (R (R Z7569 u21 21) u83 83) u85 85),(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u127 Z3132 127)⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4934,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1572,(R (R Z6482 u21 21) u85 85),Z1572,Z1572⟩,⟨Z2340,(R (R Z7675 u21 21) u85 85),Z2340,Z2340⟩,Z3386⟩,⟨⟨(R Z694 u10 10),Z5138,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6897,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R (R Z2675 u114 114) u115 115),Z3620⟩,⟨⟨Z1035,Z5277,Z1035,Z1035⟩,⟨(R u37 Z1989 37),(R Z7122 u89 89),(R u37 Z1989 37),(R u37 Z1989 37)⟩,(R Z2892 u128 128),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3869,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1194,Z5380,Z1194,Z1194⟩,⟨(R u48 Z2045 48),(R (R Z7333 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2985⟩,⟨⟨Z308,Z4763,Z308,Z308⟩,⟨(R u96 Z1444 96),Z6150,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2224,(R Z7602 u83 83),Z2224,Z2224⟩,Z3191⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4970,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1631 32),(R Z6718 u83 83),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2386 112),(R Z7722 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3447⟩,⟨⟨Z761,Z5195,Z761,Z761⟩,⟨Z1856,(R (R Z6973 u21 21) u85 85),Z1856,Z1856⟩,(R Z2756 u50 50),Z3675⟩⟩,⟨⟨⟨(R Z166 u3 3),Z4060,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨(R u96 Z1238 96),Z5611,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7365,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u127 Z3031 127)⟩,⟨⟨(R Z349 u67 67),Z4868,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R Z1488 u21 21),Z6310,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2253 48),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3317⟩,⟨⟨Z627,Z5060,Z627,Z627⟩,⟨(R u96 Z1655 96),Z6783,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u48 Z2466 48),Z3510⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5225,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u37 Z1886 37),(R (R Z7056 u21 21) u85 85),(R u37 Z1886 37),(R u37 Z1886 37)⟩,(R Z2786 u114 114),Z3724⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4232,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u82 (R u74 Z1350 74) 82),Z5745,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R Z2159 u10 10),(R (R Z7425 u21 21) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3092⟩,⟨⟨Z386,Z4922,Z386,Z386⟩,⟨(R u32 Z1533 32),(R (R Z6457 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u37 Z2300 37),(R (R Z7656 u21 21) u85 85),(R u37 Z2300 37),(R u37 Z2300 37)⟩,Z3339⟩,⟨⟨Z658,Z5091,Z658,Z658⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z6828 u21 21) u85 85),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,Z2628,Z3561⟩,⟨⟨Z995,Z5262,Z995,Z995⟩,⟨Z1962,(R (R (R Z7107 u21 21) u85 85) u89 89),Z1962,Z1962⟩,(R Z2836 u115 115),Z3794⟩⟩,⟨⟨⟨Z273,Z4652,Z273,Z273⟩,⟨(R (R Z1408 u83 83) u89 89),Z6014,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2189,(R (R (R Z7574 u21 21) u83 83) u85 85),Z2189,Z2189⟩,(R u127 Z3147 127)⟩,⟨⟨Z518,Z4939,Z518,Z518⟩,⟨(R u32 Z1577 32),(R (R Z6489 u21 21) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2348,(R (R Z7679 u21 21) u85 85),Z2348,Z2348⟩,Z3395⟩,⟨⟨(R u74 Z703 74),Z5142,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1821,Z6922,Z1821,Z1821⟩,Z2681,Z3637⟩,⟨⟨(R Z1119 u21 21),Z5298,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1996,Z7131,Z1996,Z1996⟩,(R u113 Z2930 113),Z3848⟩⟩⟩,⟨⟨⟨⟨Z153,Z3874,Z153,Z153⟩,⟨(R Z1198 u85 85),Z5524,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2061 112),(R (R Z7338 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z2994 u114 114)⟩,⟨⟨Z320,Z4774,Z320,Z320⟩,⟨(R u96 Z1451 96),(R Z6242 u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2231,(R Z7616 u83 83),Z2231,Z2231⟩,(R Z3210 u128 128)⟩,⟨⟨Z590,Z4974,Z590,Z590⟩,⟨(R u32 Z1638 32),Z6724,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2390 112),(R Z7729 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3454⟩,⟨⟨Z771,Z5199,Z771,Z771⟩,⟨Z1860,(R (R Z6978 u21 21) u85 85),Z1860,Z1860⟩,Z2764,Z3697⟩⟩,⟨⟨⟨Z187,Z4124,Z187,Z187⟩,⟨(R u96 Z1245 96),Z5669,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2115,Z7397,Z2115,Z2115⟩,(R u127 Z3044 127)⟩,⟨⟨Z354,Z4905,Z354,Z354⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z6406 u83 83) u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2261 48),(R (R (R Z7642 u21 21) u85 85) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3321⟩,⟨⟨Z634,Z5064,Z634,Z634⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6808 u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u112 Z2478 112),Z3530⟩,⟨⟨(R u82 Z920 82),Z5237,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u37 (R Z1893 u33 33) 37),Z7063,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,(R (R Z2808 u51 51) u63 63),Z3760⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4348,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1363,Z5883,Z1363,Z1363⟩,⟨(R u74 Z2166 74),(R (R Z7430 u21 21) u85 85),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R Z3103 u128 128)⟩,⟨⟨Z404,Z4926,Z404,Z404⟩,⟨(R u96 Z1547 96),(R (R Z6466 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2311,(R (R Z7667 u21 21) u85 85),Z2311,Z2311⟩,Z3353⟩,⟨⟨(R Z667 u73 73),Z5103,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1770,Z6847,Z1770,Z1770⟩,(R (R Z2649 u50 50) u51 51),Z3589⟩,⟨⟨Z999,Z5266,Z999,Z999⟩,⟨Z1968,(R (R Z7112 u21 21) u85 85),Z1968,Z1968⟩,Z2865,Z3813⟩⟩,⟨⟨⟨Z282,Z4734,Z282,Z282⟩,⟨(R (R Z1412 u83 83) u89 89),Z6042,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2202,(R (R Z7578 u83 83) u89 89),Z2202,Z2202⟩,Z3163⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4943,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1600 96),(R Z6510 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),(R (R Z7683 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3424⟩,⟨⟨(R u74 Z715 74),Z5146,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1834,Z6936,Z1834,Z1834⟩,(R u49 Z2692 49),Z3644⟩,⟨⟨(R u82 Z1138 82),Z5327,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2010,Z7135,Z2010,Z2010⟩,Z2946,Z3855⟩⟩⟩,⟨⟨⟨⟨Z158,Z3878,Z158,Z158⟩,⟨(R u32 Z1209 32),Z5544,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2070 112),(R (R Z7342 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2999⟩,⟨⟨(R Z326 u3 3),Z4779,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1458 96),Z6266,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2238 u111 111),(R Z7625 u83 83),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u74 Z595 74),Z4999,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1644 96),(R Z6735 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2406 48),Z7762,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3465⟩,⟨⟨(R Z775 u111 111),Z5203,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1869,(R Z6982 u89 89),Z1869,Z1869⟩,Z2774,Z3704⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4160,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5711,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R Z2134 u73 73),(R Z7416 u83 83),(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3055⟩,⟨⟨Z374,Z4911,Z374,Z374⟩,⟨Z1519,(R Z6438 u83 83),Z1519,Z1519⟩,⟨(R u112 Z2275 112),(R (R Z7647 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3325⟩,⟨⟨(R Z641 u9 9),Z5068,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨Z1727,(R (R (R Z6818 u21 21) u85 85) u89 89),Z1727,Z1727⟩,(R u112 Z2485 112),Z3536⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5249,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1924,(R Z7071 u89 89),Z1924,Z1924⟩,(R u127 Z2815 127),Z3764⟩⟩,⟨⟨⟨Z261,Z4400,Z261,Z261⟩,⟨Z1376,Z5954,Z1376,Z1376⟩,⟨(R u74 Z2171 74),(R Z7442 u89 89),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R (R Z3126 u57 57) u63 63)⟩,⟨⟨(R u74 Z501 74),Z4930,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1558 96),(R (R Z6474 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u37 Z2315 37),(R (R Z7671 u21 21) u85 85),(R u37 Z2315 37),(R u37 Z2315 37)⟩,Z3372⟩,⟨⟨Z679,Z5116,Z679,Z679⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6888 u83 83),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2671,Z3616⟩,⟨⟨(R u82 Z1028 82),Z5271,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R Z1972 u101 101),(R (R Z7116 u21 21) u85 85),(R Z1972 u101 101),(R Z1972 u101 101)⟩,Z2872,Z3824⟩⟩,⟨⟨⟨Z289,Z4743,Z289,Z289⟩,⟨(R u32 Z1420 32),(R Z6058 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2208,(R (R Z7586 u83 83) u89 89),Z2208,Z2208⟩,Z3176⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4947,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1604 96),Z6630,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2362 48),(R (R Z7687 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3433⟩,⟨⟨Z736,Z5167,Z736,Z736⟩,⟨Z1846,(R Z6961 u83 83),Z1846,Z1846⟩,(R u113 Z2712 113),Z3651⟩,⟨⟨Z1148,Z5334,Z1148,Z1148⟩,⟨(R (R Z2027 u101 101) u111 111),(R Z7294 u83 83),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,Z2965,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1172 u21 21),Z5375,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u48 Z2039 48),(R Z7325 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2978⟩,⟨⟨(R Z298 u66 66),Z4758,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1431 32),(R (R Z6121 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2217,(R Z7598 u83 83),Z2217,Z2217⟩,Z3184⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4966,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1627 32),Z6713,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2377 112),(R Z7700 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3443⟩,⟨⟨Z741,Z5185,Z741,Z741⟩,⟨Z1852,(R Z6970 u83 83),Z1852,Z1852⟩,Z2749,Z3666⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4044,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u96 Z1232 96),Z5588,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2083,Z7357,Z2083,Z2083⟩,(R (R (R Z3025 u51 51) u57 57) u63 63)⟩,⟨⟨Z346,Z4818,Z346,Z346⟩,⟨Z1478,Z6290,Z1478,Z1478⟩,⟨(R u48 Z2247 48),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z621,Z5057,Z621,Z621⟩,⟨(R u96 Z1650 96),(R (R Z6767 u21 21) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2461 48),Z7829,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3505⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5217,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u37 Z1880 37),Z7000,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2782 u114 114),Z3716⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4192,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1333 u10 10) u18 18),Z5738,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨Z2142,(R Z7422 u83 83),Z2142,Z2142⟩,Z3080⟩,⟨⟨Z382,Z4918,Z382,Z382⟩,⟨(R u32 Z1530 32),(R (R (R Z6451 u21 21) u85 85) u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2286 112),(R (R Z7653 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3333⟩,⟨⟨Z652,Z5077,Z652,Z652⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6824 u21 21) u85 85),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R u113 Z2516 113),Z3557⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5259,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u37 Z1934 37),(R Z7104 u83 83),(R u37 Z1934 37),(R u37 Z1934 37)⟩,(R u127 Z2828 127),Z3773⟩⟩,⟨⟨⟨Z269,Z4600,Z269,Z269⟩,⟨Z1396,Z5994,Z1396,Z1396⟩,⟨(R u74 Z2181 74),(R (R (R Z7571 u21 21) u83 83) u85 85),(R u74 Z2181 74),(R u74 Z2181 74)⟩,(R u127 Z3133 127)⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4935,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1573 32),(R (R Z6483 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2342 u101 101) u111 111),(R (R Z7676 u21 21) u85 85),(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,Z3388⟩,⟨⟨Z695,Z5139,Z695,Z695⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6919 u83 83),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R (R Z2676 u114 114) u115 115),Z3632⟩,⟨⟨(R Z1040 u83 83),Z5280,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u37 Z1990 37),(R Z7123 u89 89),(R u37 Z1990 37),(R u37 Z1990 37)⟩,(R u113 Z2921 113),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3870,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1195 u83 83) u85 85),Z5459,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2048 48),(R (R Z7334 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2988⟩,⟨⟨Z309,Z4769,Z309,Z309⟩,⟨(R u96 Z1445 96),Z6158,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2225,(R Z7603 u83 83),Z2225,Z2225⟩,(R Z3205 u128 128)⟩,⟨⟨Z565,Z4971,Z565,Z565⟩,⟨(R u32 Z1632 32),(R (R Z6719 u21 21) u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2387 112),(R Z7725 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3449⟩,⟨⟨Z762,Z5196,Z762,Z762⟩,⟨Z1857,(R (R Z6975 u21 21) u85 85),Z1857,Z1857⟩,(R Z2757 u50 50),Z3677⟩⟩,⟨⟨⟨Z184,Z4068,Z184,Z184⟩,⟨(R u96 Z1241 96),Z5653,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7384,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u127 Z3032 127)⟩,⟨⟨(R Z351 u67 67),Z4870,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1502,Z6322,Z1502,Z1502⟩,⟨(R u48 Z2254 48),(R (R (R Z7639 u21 21) u85 85) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3318⟩,⟨⟨Z628,Z5061,Z628,Z628⟩,⟨(R (R u96 Z1658 96) u128 128),Z6792,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u48 Z2468 48),Z3512⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5227,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u37 Z1887 37),(R Z7057 u89 89),(R u37 Z1887 37),(R u37 Z1887 37)⟩,Z2787,Z3756⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4236,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u82 Z1351 82),Z5771,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2161 u10 10),(R (R Z7427 u21 21) u85 85),(R Z2161 u10 10),(R Z2161 u10 10)⟩,(R Z3099 u128 128)⟩,⟨⟨Z392,Z4923,Z392,Z392⟩,⟨(R u32 Z1534 32),(R (R Z6458 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2302,(R (R Z7657 u21 21) u85 85),Z2302,Z2302⟩,Z3341⟩,⟨⟨Z659,Z5094,Z659,Z659⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z6829 u89 89),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,Z2645,Z3564⟩,⟨⟨Z996,Z5263,Z996,Z996⟩,⟨Z1963,(R (R Z7108 u21 21) u85 85),Z1963,Z1963⟩,Z2840,Z3799⟩⟩,⟨⟨⟨Z275,Z4668,Z275,Z275⟩,⟨(R Z1409 u89 89),Z6018,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2191,(R (R (R Z7575 u21 21) u83 83) u85 85),Z2191,Z2191⟩,Z3150⟩,⟨⟨Z519,Z4940,Z519,Z519⟩,⟨(R u32 Z1578 32),(R (R Z6490 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),(R (R Z7680 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3397⟩,⟨⟨(R u74 Z704 74),Z5143,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1822,(R Z6933 u83 83),Z1822,Z1822⟩,(R u49 Z2682 49),Z3639⟩,⟨⟨(R Z1121 u18 18),Z5303,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1997,Z7132,Z1997,Z1997⟩,(R u113 Z2933 113),Z3849⟩⟩⟩,⟨⟨⟨⟨Z154,Z3875,Z154,Z154⟩,⟨(R Z1199 u83 83),Z5537,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u112 Z2064 112),(R (R Z7339 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z2996 u114 114)⟩,⟨⟨(R Z321 u3 3),Z4775,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1452 96),(R (R Z6245 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2235,(R Z7617 u83 83),Z2235,Z2235⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z591 u10 10),Z4976,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1640 32),Z6729,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2402 48),(R Z7731 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3455⟩,⟨⟨(R Z772 u111 111),Z5200,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1863,(R (R Z6979 u21 21) u85 85),Z1863,Z1863⟩,Z2768,Z3699⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4132,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1247 96),Z5684,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2121,(R (R (R Z7411 u21 21) u83 83) u85 85),Z2121,Z2121⟩,(R Z3049 u115 115)⟩,⟨⟨Z359,Z4906,Z359,Z359⟩,⟨(R Z1516 u85 85),(R Z6414 u83 83),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2269 112),(R (R Z7643 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3322⟩,⟨⟨Z638,Z5065,Z638,Z638⟩,⟨Z1712,(R Z6809 u83 83),Z1712,Z1712⟩,(R u112 Z2480 112),Z3531⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5242,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R u37 (R Z1894 u33 33) 37),Z7064,(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,(R (R Z2809 u51 51) u63 63),Z3761⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z4364,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨Z1368,Z5895,Z1368,Z1368⟩,⟨Z2167,(R (R Z7431 u21 21) u85 85),Z2167,Z2167⟩,(R Z3104 u128 128)⟩,⟨⟨Z405,Z4927,Z405,Z405⟩,⟨(R u96 Z1548 96),(R (R Z6469 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u37 Z2312 37),(R (R Z7668 u21 21) u85 85),(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3355⟩,⟨⟨(R Z669 u73 73),Z5104,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6851,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R (R Z2650 u50 50) u51 51),Z3613⟩,⟨⟨Z1014,Z5268,Z1014,Z1014⟩,⟨Z1969,(R (R Z7113 u21 21) u85 85),Z1969,Z1969⟩,Z2866,Z3820⟩⟩,⟨⟨⟨Z283,Z4736,Z283,Z283⟩,⟨Z1413,(R Z6050 u83 83),Z1413,Z1413⟩,⟨Z2203,(R (R Z7582 u83 83) u89 89),Z2203,Z2203⟩,Z3165⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4944,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1601 96),(R Z6526 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2359 48),(R (R Z7684 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3425⟩,⟨⟨Z721,Z5152,Z721,Z721⟩,⟨Z1843,Z6945,Z1843,Z1843⟩,(R u49 (R u37 Z2693 37) 49),Z3645⟩,⟨⟨(R u82 Z1139 82),Z5328,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2022,Z7157,Z2022,Z2022⟩,Z2958,Z3856⟩⟩⟩,⟨⟨⟨⟨Z159,Z3879,Z159,Z159⟩,⟨(R u32 Z1215 32),Z5545,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2071 112),(R Z7343 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3009⟩,⟨⟨Z328,Z4787,Z328,Z328⟩,⟨Z1466,Z6270,Z1466,Z1466⟩,⟨(R Z2240 u111 111),(R Z7626 u83 83),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨⟨Z599,Z5007,Z599,Z599⟩,⟨(R u96 Z1645 96),(R (R Z6736 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2408 48),Z7768,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3498⟩,⟨⟨Z777,Z5205,Z777,Z777⟩,⟨Z1870,(R Z6988 u89 89),Z1870,Z1870⟩,Z2775,Z3706⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4164,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5712,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R Z2135 u73 73),(R Z7417 u83 83),(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3056⟩,⟨⟨Z377,Z4912,Z377,Z377⟩,⟨(R u32 Z1520 32),(R Z6442 u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),(R (R Z7648 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3326⟩,⟨⟨(R Z644 u9 9),Z5069,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1730,(R (R Z6819 u21 21) u85 85),Z1730,Z1730⟩,(R (R u112 (R Z2487 u111 111) 112) u128 128),Z3540⟩,⟨⟨Z941,Z5252,Z941,Z941⟩,⟨(R u37 Z1925 37),(R (R (R Z7095 u21 21) u83 83) u85 85),(R u37 Z1925 37),(R u37 Z1925 37)⟩,(R u127 Z2821 127),Z3765⟩⟩,⟨⟨⟨Z262,Z4492,Z262,Z262⟩,⟨Z1377,Z5966,Z1377,Z1377⟩,⟨(R u74 Z2172 74),Z7485,(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R (R Z3128 u57 57) u63 63)⟩,⟨⟨(R u74 Z504 74),Z4931,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1559 96),(R (R Z6477 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2327,(R (R Z7672 u21 21) u85 85),Z2327,Z2327⟩,Z3375⟩,⟨⟨Z680,Z5127,Z680,Z680⟩,⟨Z1796,(R (R Z6889 u21 21) u85 85),Z1796,Z1796⟩,Z2672,Z3617⟩,⟨⟨(R u82 Z1029 82),Z5272,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z1974 u101 101),(R (R Z7117 u21 21) u85 85),(R Z1974 u101 101),(R Z1974 u101 101)⟩,Z2879,Z3827⟩⟩,⟨⟨⟨Z293,Z4745,Z293,Z293⟩,⟨(R u32 Z1424 32),Z6062,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2209,(R (R Z7587 u83 83) u89 89),Z2209,Z2209⟩,Z3179⟩,⟨⟨Z545,Z4948,Z545,Z545⟩,⟨(R u127 (R u96 Z1605 96) 127),Z6642,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u48 Z2363 48),(R Z7688 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3434⟩,⟨⟨Z737,Z5173,Z737,Z737⟩,⟨Z1847,(R Z6962 u83 83),Z1847,Z1847⟩,(R u113 Z2718 113),Z3658⟩,⟨⟨Z1154,Z5337,Z1154,Z1154⟩,⟨(R Z2028 u111 111),(R (R Z7295 u21 21) u85 85),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R (R Z2967 u50 50) u57 57),Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28467 ok28467)
