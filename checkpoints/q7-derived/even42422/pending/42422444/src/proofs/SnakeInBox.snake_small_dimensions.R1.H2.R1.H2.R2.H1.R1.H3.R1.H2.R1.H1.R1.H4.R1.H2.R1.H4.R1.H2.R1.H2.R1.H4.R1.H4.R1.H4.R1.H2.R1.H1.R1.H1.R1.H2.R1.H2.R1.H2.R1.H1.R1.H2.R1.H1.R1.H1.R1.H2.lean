import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s18579 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 725162012505718792) (lf 90117) (lf 90117)) (lf 135252682399894) (lf 6241869901) (lf 3547567)) (node (node (lf 9961593105864873598986) (lf 945864784204152902) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 516157) (lf 16980517069) (lf 3187075)) (node (node (lf 50031738740763) (lf 1071972169431007244) (lf 50031738740763) (lf 50031738740763)) (lf 110514274869385) (lf 1144050661371822294) (lf 6346391609265000529936)) (node (node (lf 12416524425) (lf 15570108466) (lf 12416524425) (lf 12416524425)) (lf 133605361361107) (lf 3350935) (lf 7600896313666168111132))) (node (node (node (lf 9740205152083120300036) (lf 1157540562351046668) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 16711622809) (lf 14832738461) (lf 3359055)) (node (node (lf 97316511015049) (lf 1044950573076250706) (lf 97316511015049) (lf 97316511015049)) (lf 1548473) (lf 139654017433774) (lf 878288798419763216)) (node (node (lf 33537051025421) (lf 1126035156303265806) (lf 33537051025421) (lf 33537051025421)) (lf 1679437) (lf 9445854496202495295672) (lf 7896125277042280857616)) (node (node (lf 1433647) (lf 127556637229126) (lf 1433647) (lf 1433647)) (lf 16443416773) (lf 3457297) (lf 9371927859933582409756))) (node (node (node (lf 122891) (lf 1044923634303172630) (lf 122891) (lf 122891)) (lf 4094124061) (lf 761889) (lf 3440993)) (node (node (lf 47830836387863) (lf 1107960283042988040) (lf 47830836387863) (lf 47830836387863)) (lf 1459208065542299652) (lf 16846315731) (lf 981891931620196380)) (node (node (lf 87421577519247) (lf 1099009161029386262) (lf 87421577519247) (lf 87421577519247)) (lf 12322848423588720590862) (lf 16980599029) (lf 8855148807692109463576)) (node (node (lf 11879702697) (lf 16510730358) (lf 11879702697) (lf 11879702697)) (lf 135804116066455) (lf 3440925) (lf 8043618172535514284062))) (node (node (node (lf 95118293049483) (lf 134151224066086) (lf 95118293049483) (lf 95118293049483)) (lf 4228341791) (lf 1982658) (lf 3539313)) (node (node (lf 1253401) (lf 84671790792716) (lf 1253401) (lf 1253401)) (lf 117661167575234) (lf 1135043461982617780) (lf 1135020368882270286)) (node (node (lf 12148121769) (lf 409638) (lf 12148121769) (lf 12148121769)) (lf 16174948559) (lf 1056889) (lf 9297870667660967264284)) (node (lf 1548469) (lf 14564368537) (lf 3260715) (lf 8043618181331607306286)))) (node (node (node (node (lf 872488965) (lf 945844441561317384) (lf 872488965) (lf 872488965)) (lf 3825541145) (lf 6241820701) (lf 3293509)) (node (node (lf 96217938927759) (lf 17248878696) (lf 96217938927759) (lf 96217938927759)) (lf 499769) (lf 16913400012) (lf 3416479)) (node (node (lf 102815008792731) (lf 9529868302) (lf 102815008792731) (lf 102815008792731)) (lf 128106595147913) (lf 2039929) (lf 7379409277394614468624)) (node (node (lf 1044936280432255112) (lf 2048050) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 1089990970954113218) (lf 3514795) (lf 9150422815860589019164))) (node (node (node (lf 110512261177481) (lf 693632410155433998) (lf 110512261177481) (lf 110512261177481)) (lf 4094124059) (lf 8523604059) (lf 3195219)) (node (node (lf 7674638256168252833928) (lf 130857453813793) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1515697) (lf 13577380161131920359472) (lf 878288798956634136)) (node (node (lf 10478164998020239958028) (lf 7305793441184017317910) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 12249052440094493409292) (lf 139105067229371) (lf 6715317487938654404632)) (node (node (lf 104465417232526) (lf 16778838086) (lf 104465417232526) (lf 104465417232526)) (lf 52232641470535) (lf 3227927) (lf 7527046288075924013086))) (node (node (node (lf 10403045515) (lf 10805788698) (lf 10403045515) (lf 10403045515)) (lf 4094009373) (lf 663585) (lf 3539297)) (node (node (lf 1252047979033067543) (lf 108860778528776) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 954875284611965122) (lf 1675407239156768852) (lf 981891931754414110)) (node (node (lf 855771900802187414) (lf 108861986488346) (lf 855771900802187414) (lf 855771900802187414)) (lf 114363102445710) (lf 2089087) (lf 6198817663272125448220)) (node (node (lf 11879686289) (lf 16779231350) (lf 11879686289) (lf 11879686289)) (lf 1108003719927611542) (lf 3522847) (lf 9371783745845017919518))) (node (node (node (lf 112711552868493) (lf 1318962) (lf 112711552868493) (lf 112711552868493)) (lf 8523341871) (lf 66527500509225) (lf 3342709)) (node (node (lf 10330573028833030774792) (lf 9395650572) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 57729259987013) (lf 1684415537923153974) (lf 5829855753602429288464)) (node (node (lf 1474732) (lf 1107994367903711270) (lf 1474732) (lf 1474732)) (lf 14027432081) (lf 2105593) (lf 6862963500321660567580)) (node (lf 31339772796967) (lf 9150562459341049888920) (lf 3277107) (lf 8043681238323460374586)))) (node (node (node (node (lf 13745036271621) (lf 1107974028146950152) (lf 13745036271621) (lf 13745036271621)) (lf 12416639145) (lf 14832853205) (lf 3260743)) (node (node (lf 927828394321764490) (lf 16509747233) (lf 927828394321764490) (lf 927828394321764490)) (lf 466977) (lf 140203907735759) (lf 3539325)) (node (node (lf 102815008776331) (lf 115458251046926) (lf 102815008776331) (lf 102815008776331)) (lf 119310502109321) (lf 136905775554793) (lf 8043492064049366286352)) (node (node (lf 483375) (lf 9076689904751377694788) (lf 483375) (lf 483375)) (lf 12544308438262711230532) (lf 3178765) (lf 7600977378459460927516))) (node (node (node (lf 109962438246537) (lf 10805690382) (lf 109962438246537) (lf 109962438246537)) (lf 138001528610971) (lf 6375989279) (lf 3391829)) (node (node (lf 14295670941) (lf 1125976881783472136) (lf 14295670941) (lf 14295670941)) (lf 9445588753034933305504) (lf 16175145169) (lf 1135014318682636312)) (node (node (lf 8117414157133615939724) (lf 115458787917846) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 13758931085) (lf 1144052860663316666) (lf 7600761203478323494936)) (node (node (lf 130854635823246) (lf 134154512400466) (lf 130854635823246) (lf 130854635823246)) (lf 65426781003799) (lf 3408153) (lf 6863008537417445982238))) (node (node (node (lf 24740957921293) (lf 108856349081633) (lf 24740957921293) (lf 24740957921293)) (lf 12685107373) (lf 2105565) (lf 3342697)) (node (node (lf 118208171548823) (lf 127552476479496) (lf 118208171548823) (lf 118208171548823)) (lf 1630279) (lf 139104933028053) (lf 927848737299611694)) (node (node (lf 270367) (lf 15973171226) (lf 270367) (lf 270367)) (lf 5436465225) (lf 140204578889919) (lf 6862900449926877265948)) (node (lf 32439284441139) (lf 5973385241) (lf 3309863) (lf 8043744273325080887326))) (node (node (node (lf 918828892453707914) (lf 135250735710258) (lf 918828892453707914) (lf 918828892453707914)) (lf 12819325087) (lf 136905372803273) (lf 3309943)) (node (node (lf 7969822190145161576584) (lf 9076689873965052117004) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 57729259970569) (lf 136905775538391) (lf 6862873421732043227152)) (node (node (lf 1384489) (lf 16375513126) (lf 1384489) (lf 1384489)) (lf 1728595) (lf 3195139) (lf 8043564128240474112028)) (node (lf 65424633258007) (lf 121510733439131) (lf 3424565) (lf 8855419042361449857082)))) (node (node (node (node (lf 40133852274697) (lf 891801246301208588) (lf 40133852274697) (lf 40133852274697)) (lf 12416622745) (lf 14832804045) (lf 3457353)) (node (node (lf 82209907429036952849072140) (lf 2048033) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1564857) (lf 139654084813006) (lf 3473791)) (node (node (lf 981871590655615114) (lf 135249460641806) (lf 981871590655615114) (lf 981871590655615114)) (lf 8560226109437932765320) (lf 9445854497302812360920) (lf 7896026197850478526480)) (node (node (lf 1417261) (lf 134153572876356) (lf 1417261) (lf 1417261)) (lf 14564368581) (lf 3293455) (lf 8043744272225569259548))) (node (node (node (lf 1006739467) (lf 88520752676886) (lf 1006739467) (lf 1006739467)) (lf 1126004373065261210) (lf 778321) (lf 3539291)) (node (node (lf 14228553880) (lf 84671522357256) (lf 14228553880) (lf 14228553880)) (lf 1613893) (lf 16846332147) (lf 900827138327379996)) (node (node (lf 52228882915343) (lf 135249997512726) (lf 52228882915343) (lf 52228882915343)) (lf 44535523106831) (lf 1711438235534524476) (lf 6420178589958019465240)) (node (node (lf 3288670225) (lf 134155988795496) (lf 3288670225) (lf 3288670225)) (lf 135804250415255) (lf 3522841) (lf 7527109338470707314718))) (node (node (node (lf 80999653353768227677749252) (lf 1056806) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 16980091061) (lf 2105553) (lf 3441009)) (node (node (lf 117658348617879) (lf 1126035155900612616) (lf 117658348617879) (lf 117658348617879)) (lf 179226167328839) (lf 1135043461982863572) (lf 954873085252239432)) (node (node (lf 1319071) (lf 1126027460527063066) (lf 1319071) (lf 1319071)) (lf 5436416017) (lf 1153061709118554302) (lf 7895918118056491204636)) (node (lf 1482805) (lf 14564384969) (lf 3424553) (lf 9371927861033094037534))) (node (node (node (lf 43432789811215) (lf 137452108128324) (lf 43432789811215) (lf 43432789811215)) (lf 17114325175) (lf 136355549880520) (lf 3449251)) (node (node (lf 50029725442059) (lf 134149814779916) (lf 50029725442059) (lf 50029725442059)) (lf 99135754527527676485861384) (lf 136905775308983) (lf 6862891436130552741904)) (node (node (lf 89464347826477860678582280) (lf 137455463219238) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 185823505580115) (lf 3285391) (lf 7896026204447548293148)) (node (lf 104465954168982) (lf 1126020867820241050) (lf 3440961) (lf 88520082333708))))) (node (node (node (node (node (lf 17314168836) (lf 88519813251080) (lf 17314168836) (lf 17314168836)) (lf 3825655833) (lf 8389369947) (lf 3178821)) (node (node (lf 87420906365067) (lf 14094180434) (lf 87420906365067) (lf 87420906365067)) (lf 516153) (lf 16980517037) (lf 3219847)) (node (node (lf 50031738707979) (lf 82472901722126) (lf 50031738707979) (lf 50031738707979)) (lf 128107132035271) (lf 1144050661371822262) (lf 6420178585559972954128)) (node (node (lf 15637881001) (lf 1949746) (lf 15637881001) (lf 15637881001)) (lf 981902380739748034) (lf 3416479) (lf 7822257242551085383708))) (node (node (node (lf 9740205152083657170948) (lf 1098966829160628236) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 1531963) (lf 16980353181) (lf 3440975)) (node (node (lf 97316510998665) (lf 1098993768604794962) (lf 97316510998665) (lf 97316510998665)) (lf 1548465) (lf 1974385) (lf 963877532305375248)) (node (node (lf 51129237069837) (lf 84672461881366) (lf 51129237069837) (lf 51129237069837)) (lf 44535388872717) (lf 140204713140467) (lf 5829873772398985314328)) (node (node (lf 3154436111) (lf 15973531718) (lf 3154436111) (lf 3154436111)) (lf 9003002018649834406084) (lf 3490065) (lf 6862945487022662680606))) (node (node (node (lf 221195) (lf 137449020071958) (lf 221195) (lf 221195)) (lf 8389107771) (lf 1056857) (lf 3473761)) (node (node (lf 47832447000599) (lf 9127215112) (lf 47832447000599) (lf 47832447000599)) (lf 1459212463588810756) (lf 2007157) (lf 1135014318951071772)) (node (node (lf 105014032031895) (lf 10335076378) (lf 105014032031895) (lf 105014032031895)) (lf 131405666967751) (lf 139105067245789) (lf 9150296712871999160344)) (node (node (lf 11879702673) (lf 2048238) (lf 11879702673) (lf 11879702673)) (lf 1108004270019068102) (lf 3473693) (lf 8855274911780210950174))) (node (node (node (lf 112711552835723) (lf 135250735710246) (lf 112711552835723) (lf 112711552835723)) (lf 8523341883) (lf 1908841) (lf 3178869)) (node (node (lf 10330428900450345598984) (lf 1125984578633416716) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 117661570228418) (lf 2023543) (lf 1135023667417153620)) (node (node (lf 12081004712) (lf 13153894438) (lf 12081004712) (lf 12081004712)) (lf 14027448465) (lf 1056881) (lf 9371657643955939688476)) (node (lf 16443220149) (lf 16711885001) (lf 3309867) (lf 8043618184630142189620)))) (node (node (node (node (lf 4630585349) (lf 1044923633363648520) (lf 4630585349) (lf 4630585349)) (lf 8120639529) (lf 8389369933) (lf 3342661)) (node (node (lf 96217938911371) (lf 1949857) (lf 96217938911371) (lf 96217938911371)) (lf 499761) (lf 16913399980) (lf 3441021)) (node (node (lf 120407194837147) (lf 107761669537806) (lf 120407194837147) (lf 120407194837147)) (lf 128107132035269) (lf 66528440393833) (lf 7526983229984559317008)) (node (node (lf 3959808045) (lf 108864805060676) (lf 3959808045) (lf 3959808045)) (lf 1744981) (lf 3547567) (lf 9297996768450533867548))) (node (node (node (lf 110512261243017) (lf 882783596853862414) (lf 110512261243017) (lf 110512261243017)) (lf 4228341787) (lf 6376087583) (lf 3277139)) (node (node (lf 12147990681) (lf 1108013062487457896) (lf 12147990681) (lf 12147990681)) (lf 1515681) (lf 16175194345) (lf 878296495538143256)) (node (node (lf 10537361549) (lf 107762206408726) (lf 10537361549) (lf 10537361549)) (lf 14027432133) (lf 140204578660539) (lf 6862891440528599253016)) (node (node (lf 130854635831471) (lf 1126035160061362246) (lf 130854635831471) (lf 130854635831471)) (lf 65427317907539) (lf 3277079) (lf 8043555122140730982430))) (node (node (node (lf 84671925944459) (lf 10335821850) (lf 84671925944459) (lf 84671925944459)) (lf 8389107757) (lf 106390194915959185433296928) (lf 3178857)) (node (node (lf 10256777044239291973655) (lf 9076689871766028861448) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 112163609419970) (lf 1675407239156768820) (lf 1135014319756378152)) (node (node (lf 855771900802187406) (lf 1126008768829112346) (lf 855771900802187406) (lf 855771900802187406)) (lf 1071971074416623758) (lf 1720445434923302974) (lf 6346391615862070296604)) (node (node (lf 11879653521) (lf 1126035162343063656) (lf 11879653521) (lf 11879653521)) (lf 1777753) (lf 3162407) (lf 8043681222930297585694))) (node (node (node (lf 112711552966797) (lf 2105394) (lf 112711552966797) (lf 112711552966797)) (lf 8523341855) (lf 1621361844068098120) (lf 3211639)) (node (node (lf 10268893321) (lf 107761535320076) (lf 10268893321) (lf 10268893321)) (lf 40136939708425) (lf 1684412239320891446) (lf 6346364587667236257808)) (node (node (lf 161631296618535) (lf 14093533222) (lf 161631296618535) (lf 161631296618535)) (lf 16174948553) (lf 2105585) (lf 7600833263271384809500)) (node (lf 34638307680295) (lf 1794139) (lf 3309875) (lf 8043699252721969889338)))) (node (node (node (node (lf 40133315338245) (lf 137449759113224) (lf 40133315338245) (lf 40133315338245)) (lf 12416639129) (lf 14832853197) (lf 3293511)) (node (node (lf 927837190414786698) (lf 16510099574) (lf 927837190414786698) (lf 927837190414786698)) (lf 1056825) (lf 140203907735727) (lf 3359103)) (node (node (lf 120407194820747) (lf 127552879132686) (lf 120407194820747) (lf 120407194820747)) (lf 128106595131529) (lf 136905775554777) (lf 9297870661063897497616)) (node (node (lf 385035) (lf 115461874925636) (lf 385035) (lf 385035)) (lf 14832804051) (lf 3244301) (lf 8043699236229295472668))) (node (node (node (lf 109962438312073) (lf 17248141326) (lf 109962438312073) (lf 109962438312073)) (lf 104466222637210) (lf 8523603999) (lf 3424597)) (node (node (lf 12080873624) (lf 78074452492296) (lf 12080873624) (lf 12080873624)) (lf 1614019) (lf 16175145137) (lf 878288799225069596)) (node (node (lf 17044242358287) (lf 127553416003606) (lf 17044242358287) (lf 17044242358287)) (lf 14832738445) (lf 1135045111048782010) (lf 7895909108658213191704)) (node (node (lf 3288719401) (lf 135254024044626) (lf 3288719401) (lf 3288719401)) (lf 65426780905495) (lf 3424537) (lf 7896026205547059920926))) (node (node (node (lf 42333143965709) (lf 108862456250406) (lf 42333143965709) (lf 42333143965709)) (lf 12685107357) (lf 1810593) (lf 3285391)) (node (node (lf 118209782161559) (lf 15973023752) (lf 118209782161559) (lf 118209782161559)) (lf 47834058006599) (lf 139104933028021) (lf 954870335600754742)) (node (node (lf 270365) (lf 134150754304026) (lf 270365) (lf 270365)) (lf 5436465169) (lf 140204578824383) (lf 7379409283991684235292)) (node (lf 168228903354419) (lf 5973286937) (lf 3326247) (lf 8855419026968287068190))) (node (node (node (lf 918828892453732493) (lf 13154656324) (lf 918828892453732493) (lf 918828892453732493)) (lf 17114325179) (lf 136905372803241) (lf 3342711)) (node (node (lf 1269787) (lf 115458116829196) (lf 1269787) (lf 1269787)) (lf 57729796874249) (lf 136905775538359) (lf 7526956208386795044880)) (node (node (lf 26940786663433) (lf 16509747238) (lf 26940786663433) (lf 26940786663433)) (lf 50033618231379) (lf 3219847) (lf 6862999529118679597084)) (node (lf 65424633159703) (lf 138003407855771) (lf 3350935) (lf 9150566947541339553850)))) (node (node (node (node (lf 40134926016521) (lf 10805673996) (lf 40134926016521) (lf 40134926016521)) (lf 16711622837) (lf 16980353237) (lf 3490121)) (node (node (lf 82209907429036952849072136) (lf 2048161) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1564849) (lf 139654084812974) (lf 3506559)) (node (node (lf 981886983952629915) (lf 16778379278) (lf 981886983952629915) (lf 981886983952629915)) (lf 8560262138234951729288) (lf 9445854497302812360888) (lf 8043618164838932889616)) (node (node (lf 1450157) (lf 135253084520516) (lf 1450157) (lf 1450157)) (lf 16443449557) (lf 3375377) (lf 8855419025868775440412))) (node (node (node (lf 1812045835) (lf 88520752775190) (lf 1812045835) (lf 1812045835)) (lf 1548349) (lf 778273) (lf 3318163)) (node (node (lf 14228553884) (lf 1125984578364981256) (lf 14228553884) (lf 14228553884)) (lf 46734412161093) (lf 16443662547) (lf 927848736091652124)) (node (node (lf 52231030431771) (lf 16778444822) (lf 52231030431771) (lf 52231030431771)) (lf 52232104501263) (lf 14020102025498824769596) (lf 6862900447727854010392)) (node (node (lf 7583703081) (lf 135255500439656) (lf 7583703081) (lf 7583703081)) (lf 135804116164807) (lf 3195163) (lf 7600896314765679738910))) (node (node (node (lf 81000834017446539126980612) (lf 2105382) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12684992669) (lf 1712289) (lf 3457393)) (node (node (lf 117659959230615) (lf 78074720927756) (lf 117659959230615) (lf 117659959230615)) (lf 118211393167559) (lf 1135043461982863540) (lf 1117002671837872200)) (node (node (lf 1319069) (lf 137454926643226) (lf 1319069) (lf 1319069)) (lf 7583965201) (lf 1153061708850118846) (lf 8043492070646436053020)) (node (lf 11363716799950966136882) (lf 16711885015) (lf 3506473) (lf 8043618178033072422952))) (node (node (node (lf 43433863553039) (lf 13288128545) (lf 43433863553039) (lf 43433863553039)) (lf 12819226783) (lf 136355549880488) (lf 3473785)) (node (node (lf 50031738724379) (lf 135249326424076) (lf 50031738724379) (lf 50031738724379)) (lf 114912455614661) (lf 140204310421719) (lf 7600761199080276983824)) (node (node (lf 10920940896786848227336) (lf 13153894450) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 185823505596499) (lf 3293443) (lf 8043600157037493141532)) (node (lf 135252682408119) (lf 137453719216282) (lf 3473729) (lf 134151224172660))))) (node (node (node (node (node (lf 1597579) (lf 10805641224) (lf 1597579) (lf 1597579)) (lf 3825639465) (lf 6241869853) (lf 3195205)) (node (node (lf 96216999387275) (lf 17248698450) (lf 96216999387275) (lf 96216999387275)) (lf 516145) (lf 16174915757) (lf 3375485)) (node (node (lf 10404224882845128286218) (lf 1125984578767634446) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 128107668906183) (lf 1117028513516011702) (lf 6641539514444890226704)) (node (node (lf 15637749897) (lf 16375513138) (lf 15637749897) (lf 15637749897)) (lf 1089988771796639938) (lf 3449251) (lf 8043618171436002656284))) (node (node (node (lf 92919001391241) (lf 1107974028415385612) (lf 92919001391241) (lf 92919001391241)) (lf 4094124083) (lf 6376087639) (lf 3457359)) (node (node (lf 7674638256168252850316) (lf 1108000967859552338) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1548449) (lf 1657395039200477232) (lf 1135014318145765392)) (node (node (lf 10478164998020239958042) (lf 10066640918) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 51132458639373) (lf 140204713140443) (lf 6346382606463792283672)) (node (node (lf 131403519221903) (lf 134153707094086) (lf 131403519221903) (lf 131403519221903)) (lf 1761367) (lf 3522833) (lf 8043537107742221467678))) (node (node (node (lf 9597722763) (lf 137449759227926) (lf 9597722763) (lf 9597722763)) (lf 4094074909) (lf 729121) (lf 3490145)) (node (node (lf 47832447049751) (lf 107761266884616) (lf 47832447049751) (lf 47832447049751)) (lf 1459212463857246212) (lf 68727597867061) (lf 878304192522305566)) (node (node (lf 105014031999119) (lf 10335174682) (lf 105014031999119) (lf 105014031999119)) (lf 131405532684431) (lf 16980549821) (lf 7527046284777389129752)) (node (node (lf 16174686383) (lf 135256305746036) (lf 16174686383) (lf 16174686383)) (lf 972895731106496662) (lf 3490077) (lf 9150422816960100646942))) (node (node (node (lf 95118293082253) (lf 16777527329) (lf 95118293082253) (lf 95118293082253)) (lf 4228309023) (lf 66528037642313) (lf 3277173)) (node (node (lf 10330573028833030774806) (lf 882782497342275596) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 1646665) (lf 66528440148023) (lf 1135024766928781398)) (node (node (lf 1409192) (lf 13288128550) (lf 1409192) (lf 1409192)) (lf 14027432137) (lf 2105599) (lf 6862945485923151052828)) (node (lf 2007221) (lf 14564270233) (lf 3162419) (lf 8043618185729653817398)))) (node (node (node (node (lf 4630618117) (lf 130852689346568) (lf 4630618117) (lf 4630618117)) (lf 8120639513) (lf 6241755165) (lf 3162439)) (node (node (lf 113810124955787) (lf 2105582) (lf 113810124955787) (lf 113810124955787)) (lf 499745) (lf 16107798700) (lf 3473789)) (node (node (lf 102814874558603) (lf 108861181181966) (lf 102814874558603) (lf 102814874558603)) (lf 114912455598217) (lf 113643749955258445145505848) (lf 7822131135164449013776)) (node (node (lf 385069) (lf 8560181070686570725444) (lf 385069) (lf 385069)) (lf 64327135158341) (lf 3178761) (lf 9371783744745506291740))) (node (node (node (lf 92369178460297) (lf 891790796242821134) (lf 92369178460297) (lf 92369178460297)) (lf 3959840795) (lf 6376054863) (lf 3293523)) (node (node (lf 14295474329) (lf 630578717172793352) (lf 14295474329) (lf 14295474329)) (lf 1450145) (lf 16175194289) (lf 878297595049787416)) (node (node (lf 14832345243) (lf 108861718052886) (lf 14832345243) (lf 14832345243)) (lf 14027432077) (lf 1144052860663513306) (lf 7379400274593406222360)) (node (node (lf 130853696299150) (lf 127557442535506) (lf 130853696299150) (lf 130853696299150)) (lf 65426781003847) (lf 3293463) (lf 6862972508620426952734))) (node (node (node (lf 1155085) (lf 10804936742) (lf 1155085) (lf 1155085)) (lf 8389107741) (lf 1810649) (lf 3211625)) (node (node (lf 1252047979033116695) (lf 1126008767621152776) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 116561655931074) (lf 1675405039931916340) (lf 963877534184423468)) (node (node (lf 855771900802154638) (lf 115459056353306) (lf 855771900802154638) (lf 855771900802154638)) (lf 130855776862350) (lf 14093889002893308837950) (lf 6420178592157042720796)) (node (node (lf 16174686377) (lf 137455464202358) (lf 16174686377) (lf 16174686377)) (lf 5973401625) (lf 3211559) (lf 8043699237328807100446))) (node (node (node (lf 774704907479523466) (lf 115459526115378) (lf 774704907479523466) (lf 774704907479523466)) (lf 12819325111) (lf 1621357445551554600) (lf 3252619)) (node (node (lf 12416393367) (lf 1126007668377944076) (lf 12416393367) (lf 12416393367)) (lf 57730333745223) (lf 1684415537855774774) (lf 6420151563962208682000)) (node (node (lf 161631833489447) (lf 15570108454) (lf 161631833489447) (lf 161631833489447)) (lf 14027399313) (lf 3162371) (lf 8043555121041219354652)) (node (lf 30239992635415) (lf 51133398278171) (lf 3326259) (lf 8043708259921224646714)))) (node (node (node (node (lf 40133852209157) (lf 88520081588236) (lf 40133852209157) (lf 40133852209157)) (lf 16711622839) (lf 16980353243) (lf 3342663)) (node (node (lf 927837191354310794) (lf 16509837430) (lf 927837191354310794) (lf 927837191354310794)) (lf 401441) (lf 132507191861423) (lf 3383707)) (node (node (lf 120409073901723) (lf 15973072910) (lf 120409073901723) (lf 120409073901723)) (lf 8560262142083443769540) (lf 136905775554745) (lf 7600833256674315042832)) (node (node (lf 483339) (lf 127556503011396) (lf 483339) (lf 483339)) (lf 14295916741) (lf 3211535) (lf 8043708243428550230044))) (node (node (node (lf 900812294652559497) (lf 1044913185855119374) (lf 900812294652559497) (lf 900812294652559497)) (lf 137451705696443) (lf 778333) (lf 3359067)) (node (node (lf 14228357272) (lf 1125977981295116296) (lf 14228357272) (lf 14228357272)) (lf 1630403) (lf 9445818464106941382832) (lf 878296495806578716)) (node (node (lf 34636696870935) (lf 15973138454) (lf 34636696870935) (lf 34636696870935)) (lf 990906280989720716) (lf 1144052310303523002) (lf 8043483061248158040088)) (node (node (lf 3288719377) (lf 16778936402) (lf 3288719377) (lf 3288719377)) (lf 135804250415303) (lf 3473689) (lf 8043600158137004769310))) (node (node (node (lf 42334217707533) (lf 311329) (lf 42334217707533) (lf 42334217707533)) (lf 12685058221) (lf 1777873) (lf 3375473)) (node (node (lf 118209782210711) (lf 135249057988616) (lf 118209782210711) (lf 118209782210711)) (lf 179225630408775) (lf 136905641074869) (lf 963877534855512118)) (node (node (lf 270361) (lf 135250265948186) (lf 270361) (lf 270361)) (lf 5436448785) (lf 140204310388927) (lf 7526983236581629083676)) (node (lf 168229171789875) (lf 8120901657) (lf 3375401) (lf 9150566932148176764958))) (node (node (node (lf 1171471) (lf 17248583748) (lf 1171471) (lf 1171471)) (lf 12819292335) (lf 132506789159081) (lf 3408249)) (node (node (lf 32437673631771) (lf 127552744914956) (lf 32437673631771) (lf 32437673631771)) (lf 57730333745161) (lf 140204444672215) (lf 7895891089861657165840)) (node (node (lf 57728185999399) (lf 2048038) (lf 57728185999399) (lf 57728185999399)) (lf 1522266157846528083) (lf 3227907) (lf 8043591149838238384156)) (node (lf 135802102669463) (lf 137453719216338) (lf 3375425) (lf 9298140900131284402234)))) (node (node (node (node (lf 40134926082057) (lf 17248124940) (lf 40134926082057) (lf 40134926082057)) (lf 12416524441) (lf 14832803997) (lf 3391821)) (node (node (lf 82209907429036952849055752) (lf 2048129) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1564833) (lf 131957436039342) (lf 3539327)) (node (node (lf 981886983818403978) (lf 1126027459721756686) (lf 981886983818403978) (lf 981886983818403978)) (lf 8560262142083443769480) (lf 9445854497302812229816) (lf 8043681215233716191248)) (node (node (lf 1548461) (lf 16778821700) (lf 1548461) (lf 1548461)) (lf 14832804037) (lf 3408145) (lf 9150566931048665137180))) (node (node (node (lf 106507) (lf 10805755926) (lf 106507) (lf 106507)) (lf 4094124085) (lf 761945) (lf 3375457)) (node (node (lf 1237015) (lf 882780298319020040) (lf 1237015) (lf 1237015)) (lf 46734143692805) (lf 16846348531) (lf 954870333855924252)) (node (node (lf 86441664369572614550798358) (lf 8560235088593331830806) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12322848423588720590862) (lf 1711438235534327868) (lf 7379409281792660979736)) (node (node (lf 7583703057) (lf 16779116648) (lf 7583703057) (lf 7583703057)) (lf 118211661586583) (lf 3244315) (lf 7822257243650597011486))) (node (node (node (lf 86321394720907) (lf 115459526115366) (lf 86321394720907) (lf 86321394720907)) (lf 16980091053) (lf 1153042465383121056) (lf 3482023)) (node (node (lf 963870386419859607) (lf 82472767504396) (lf 963870386419859607) (lf 963870386419859607)) (lf 963883583378350274) (lf 1117027414004367540) (lf 1135017070347386952)) (node (node (lf 1319065) (lf 1126034057596928026) (lf 1319065) (lf 1319065)) (lf 14027448525) (lf 1056895) (lf 8855148809891132719132)) (node (lf 1387172460931514421) (lf 14564368585) (lf 3522857) (lf 8043618180232095678508))) (node (node (node (lf 9961448981879765196810) (lf 13288874054) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 17114325167) (lf 131957033337000) (lf 3506553)) (node (node (lf 32437673615371) (lf 16778362892) (lf 32437673615371) (lf 32437673615371)) (lf 119310502125765) (lf 135805995245751) (lf 7895909104260166680592)) (node (node (lf 11879653513) (lf 13288128562) (lf 11879653513) (lf 11879653513)) (lf 120410953392339) (lf 3318163) (lf 7379535384781250838556)) (node (lf 1107989974287310998) (lf 1810525) (lf 3506497) (lf 16778535041))))) (node (node (node (node (node (lf 1589386) (lf 17248092168) (lf 1589386) (lf 1589386)) (lf 3825639449) (lf 8389369941) (lf 3260741)) (node (node (lf 113809185431691) (lf 15570575464) (lf 113809185431691) (lf 113809185431691)) (lf 516129) (lf 16980222125) (lf 3391869)) (node (node (lf 87421711769739) (lf 9529769998) (lf 87421711769739) (lf 87421711769739)) (lf 119310502125705) (lf 1144050111280234678) (lf 6862900443329807499280)) (node (node (lf 128105521160329) (lf 16509747250) (lf 128105521160329) (lf 128105521160329)) (lf 1089990970819895490) (lf 3482023) (lf 8855274910680699322396))) (node (node (node (lf 110511187435657) (lf 675618011645919246) (lf 110511187435657) (lf 110511187435657)) (lf 33539064487963) (lf 6376087631) (lf 3162451)) (node (node (lf 7674638256168252850312) (lf 137453047652434) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 2105533) (lf 13577380161131920359472) (lf 878287699444989976)) (node (node (lf 85837127663781805736280076) (lf 10066739222) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1495245659191222284) (lf 139105067229403) (lf 6420169582758764707864)) (node (node (lf 131404458745999) (lf 135253218738246) (lf 131404458745999) (lf 131404458745999)) (lf 48934106587207) (lf 3211543) (lf 6862963501421172195358))) (node (node (node (lf 10403029131) (lf 10335035418) (lf 10403029131) (lf 10403029131)) (lf 8389107765) (lf 1056849) (lf 3514795)) (node (node (lf 1252030385236410391) (lf 1126007668109508616) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 117111747322053) (lf 68727329169461) (lf 900827138461597726)) (node (node (lf 720663361889681550) (lf 107762474844186) (lf 720663361889681550) (lf 720663361889681550)) (lf 130855844044998) (lf 9445872513900345000124) (lf 8043618169236979400728)) (node (node (lf 11879686313) (lf 16779214964) (lf 11879686313) (lf 11879686313)) (lf 1108004270019068054) (lf 3490079) (lf 9297996769550045495326))) (node (node (node (lf 112710479126669) (lf 108862456250418) (lf 112710479126669) (lf 112710479126669)) (lf 4228243487) (lf 62129453998121) (lf 3309941)) (node (node (lf 84628054252200188107210760) (lf 9395552268) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 48933166964805) (lf 1684415537923154006) (lf 5756068777307456864272)) (node (node (lf 1474728) (lf 130855171833894) (lf 1474728) (lf 1474728)) (lf 16174948557) (lf 2105597) (lf 8043537106642709839900)) (node (lf 1499191) (lf 16711884953) (lf 3195187) (lf 9150548930943806783542)))) (node (node (node (node (lf 1122313) (lf 1098966828892192776) (lf 1122313) (lf 1122313)) (lf 12416639157) (lf 8389369885) (lf 3211591)) (node (node (lf 783713206245908618) (lf 17248977012) (lf 783713206245908618) (lf 783713206245908618)) (lf 466993) (lf 16913105068) (lf 3506557)) (node (node (lf 120407060603019) (lf 1126008768023805966) (lf 120407060603019) (lf 120407060603019)) (lf 128107668906181) (lf 113643749955257345633878072) (lf 7895918111459421437968)) (node (node (lf 483373) (lf 9002902928456405270596) (lf 483373) (lf 483373)) (lf 12544308438262711230546) (lf 3211529) (lf 8043681221830785957916))) (node (node (node (lf 109961364504713) (lf 9529729038) (lf 109961364504713) (lf 109961364504713)) (lf 138001394393243) (lf 8523604055) (lf 3342675)) (node (node (lf 14295670937) (lf 76974940848136) (lf 14295670937) (lf 14295670937)) (lf 2105521) (lf 132507192074417) (lf 878304192119652376)) (node (node (lf 121506572230797) (lf 1071965573032230934) (lf 121506572230797) (lf 121506572230797)) (lf 14832738501) (lf 1144052860663513274) (lf 7526974227183351070744)) (node (node (lf 1071961176731410574) (lf 15973630034) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 47834326425623) (lf 3375385) (lf 8043591150937750011934))) (node (node (node (lf 15944059559941) (lf 107756703236129) (lf 15944059559941) (lf 15944059559941)) (lf 12685107381) (lf 1810641) (lf 3309929)) (node (node (lf 100615985504407) (lf 115457848393736) (lf 100615985504407) (lf 100615985504407)) (lf 116561924366530) (lf 1675407238955171892) (lf 1135014320024813612)) (node (node (lf 1318945) (lf 127553684439066) (lf 1318945) (lf 1318945)) (lf 5436465229) (lf 140204578889967) (lf 6715326497336932417564)) (node (lf 16174686353) (lf 5973385289) (lf 3260711) (lf 8043735266125826129950))) (node (node (node (lf 918820095555379338) (lf 127554154201138) (lf 918820095555379338) (lf 918820095555379338)) (lf 12819325103) (lf 1621361843598065704) (lf 3277175)) (node (node (lf 14563877015) (lf 108861046964236) (lf 14563877015) (lf 14563877015)) (lf 57729259986953) (lf 140204444672243) (lf 6715299469142098378768)) (node (node (lf 161631833538599) (lf 1949734) (lf 161631833538599) (lf 161631833538599)) (lf 16174948497) (lf 3187075) (lf 9297933718055750565916)) (node (lf 65424633258023) (lf 1558297154291458074) (lf 3391797) (lf 8043735281518988918842)))) (node (node (node (node (lf 22541666230281) (lf 88520081686540) (lf 22541666230281) (lf 22541666230281)) (lf 12416622761) (lf 14832853149) (lf 3424585)) (node (node (lf 9346855575561) (lf 17248993398) (lf 9346855575561) (lf 9346855575561)) (lf 96718788214909369626001440) (lf 140203773255855) (lf 3441023)) (node (node (lf 837756402579759242) (lf 134149948997646) (lf 837756402579759242) (lf 837756402579759242)) (lf 7969930299079227113608) (lf 136905641238745) (lf 7895981161854204739600)) (node (node (lf 1342104577880981514) (lf 15973515332) (lf 1342104577880981514) (lf 1342104577880981514)) (lf 16443416787) (lf 3244303) (lf 8043735265026314502172))) (node (node (node (lf 1138699) (lf 130851413434382) (lf 1138699) (lf 1138699)) (lf 1126004373065261210) (lf 778329) (lf 3391835)) (node (node (lf 116560313417880) (lf 82472499068936) (lf 116560313417880) (lf 116560313417880)) (lf 1728707) (lf 16577896691) (lf 878304192388087836)) (node (node (lf 52228882915351) (lf 134150485868566) (lf 52228882915351) (lf 52228882915351)) (lf 1695823) (lf 1711438235534524508) (lf 6346391613663047041048)) (node (node (lf 3288702993) (lf 15973810280) (lf 3288702993) (lf 3288702993)) (lf 119311441649815) (lf 3490073) (lf 7379535385880762466334))) (node (node (node (lf 42334217805837) (lf 1318950) (lf 42334217805837) (lf 42334217805837)) (lf 12685058205) (lf 1777825) (lf 3408241)) (node (node (lf 100066162573463) (lf 16778330120) (lf 100066162573463) (lf 100066162573463)) (lf 179226167279687) (lf 139104664330421) (lf 981891933633462330)) (node (node (lf 270353) (lf 16778477594) (lf 270353) (lf 270353)) (lf 7583965257) (lf 1153061709118619838) (lf 7600770212876601507868)) (node (lf 168229171806259) (lf 14564384981) (lf 3408169) (lf 9298140884738121613342))) (node (node (node (lf 25840603766799) (lf 945863684692525124) (lf 25840603766799) (lf 25840603766799)) (lf 12819292319) (lf 136904835670185) (lf 3424633)) (node (node (lf 50029859676187) (lf 15973056524) (lf 50029859676187) (lf 50029859676187)) (lf 99135754527527676485877768) (lf 140204444672183) (lf 5829873768000938803216)) (node (node (lf 57727112241161) (lf 1108019656671526950) (lf 57727112241161) (lf 57727112241161)) (lf 185823237144659) (lf 3260675) (lf 6863008536317934354460)) (node (lf 135802505322647) (lf 120960977617050) (lf 3408193) (lf 9371927876426256826426)))) (node (node (node (node (lf 9740205143287027277828) (lf 945844441829752844) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 16711622825) (lf 16980353229) (lf 3457357)) (node (node (lf 79724190736521) (lf 2105594) (lf 79724190736521) (lf 79724190736521)) (lf 2105535) (lf 1144046262788145326) (lf 878285499884830736)) (node (node (lf 981886983952621706) (lf 1126034056791621646) (lf 981886983952621706) (lf 981886983952621706)) (lf 8560262142083443753096) (lf 9445854497302006923448) (lf 7600977371862391160848)) (node (node (lf 1417357) (lf 115462009143366) (lf 1417357) (lf 1417357)) (lf 16443482325) (lf 3440913) (lf 9298140883638609985564))) (node (node (node (lf 1812062219) (lf 945844442500841494) (lf 1812062219) (lf 1812062219)) (lf 4094124077) (lf 761937) (lf 3408225)) (node (node (lf 30238650343447) (lf 9127116808) (lf 30238650343447) (lf 30238650343447)) (lf 1459212463857270853) (lf 16577880275) (lf 963877533110681628)) (node (node (lf 86441664369572614550765582) (lf 1071972170102095894) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1504253957957607438) (lf 14020102025498824769596) (lf 8043492068447412797464)) (node (node (lf 11879702701) (lf 16376512628) (lf 11879702701) (lf 11879702701)) (lf 135804116164759) (lf 3391773) (lf 7896044219945569435678))) (node (node (node (lf 95117487743115) (lf 127554154201126) (lf 95117487743115) (lf 95117487743115)) (lf 16980091037) (lf 1990851) (lf 3506545)) (node (node (lf 117659959279767) (lf 1071939184081682444) (lf 117659959279767) (lf 117659959279767)) (lf 113263121064130) (lf 1135041812513849524) (lf 1144024269602144328)) (node (node (lf 1319057) (lf 1126035157108572186) (lf 1319057) (lf 1319057)) (lf 14027448521) (lf 1056893) (lf 9150296715071022415900)) (node (lf 1515701) (lf 16711885013) (lf 3195179) (lf 7600977387255553949740))) (node (node (node (lf 9961593105863934074890) (lf 17248600134) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 17114325151) (lf 136355079848104) (lf 3539321)) (node (node (lf 50029859659787) (lf 8560235083095773691916) (lf 50029859659787) (lf 50029859659787)) (lf 128106595147973) (lf 140204310192311) (lf 8043483056850111528976)) (node (node (lf 15637815465) (lf 14093533234) (lf 15637815465) (lf 15637815465)) (lf 133605092925651) (lf 3326211) (lf 7527109337371195686940)) (node (lf 135252279746710) (lf 6241869909) (lf 3522881) (lf 725156514947497992))))))
set_option maxRecDepth 524288 in
private def p18579 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x158426246478ad228da31dc21103f1186e2b48a108a1f1584287450d8ac21432093c153024d04960a981248a9715742a545398abe14e204ec157013902660ab809881d3055407440e582aa0392071c15501c5039e0aa80e68a7f157c29f45378abe14da29ec55f0a7912962b184a48be7191c30d45c78c8e171a001c5f3000517b62f985ec8b5b18ec2d646258cba189230fc65d0c3d185e33c86168c6f1a2431b46358d2a18d2325c6530cc9164e33685928c931a0c326458f8d06163a321c6810cc51906340864a88971924225463f8c86112a31ec641089517f631f844a8bf718f422542978bfa0a5a2bfc5fb052d000e2bf80028ae315c4001413d82a204f204dc157013504fe0a8813e89af159c26b4a7d82be2a2252cc15f1509091e1238a7c939f055c4e744a98ac612a2512c3dd144928ee0ad8a3a9473056451c40a982be02a2053c15f014d0b2e15982ca814b057c052413182b604c20a6c159029905260ac8148896b15ac25a4385856e0e121c1c2b7070506ee2b181ba85930acc16442e1856a0b8216fc2b505bd0e1e15b838687130adc1c445218ad214822adc5650ab5147e2b4851e8a3b15a428e451b8ad2146a28cc5690a31051e0ac8146829705640a545598aca15622abc5650aad151e2b385468637057c18d4a1985662962035c25b00d5176633c85d88bff0a5c2258a190bfd0476095811c8beb17d414b4601852e18042ff4a9b828202420d8c2b503610b8e0a08a4483630d1417141ad835a0a6c0d84a99912e0eb444244fd81ae13f406c4a778ace159453b45998c76166254bc50b09d52a5627586110cdf194c3374a9386ae1812548c16f0af7000c2bd85d0951f050406f460f8006183c3418570951b27dc0b74a8b803206dc0288a5095130724052431b86de073c05343198632115418d4a8786ca104c22e44a78ac6129a542c36d0149135e26b841b0a8d2a0e2b3821b09a61472540c24d0a790b3e24382ce8253055c029840d025129fe0a9824900a204a253ec55f080e131c29f4a7b89760adc1cb838694f308341ea8a6b889629ac0724a77897a14ba2e9c5d302d9293e0ab820d07aa293c04d4a7585fe294a105c20b02f529ce2048a668b47191c2d149cf837a0d6c04c47f7849a16260a9840f0b1114ee0a9853a8f930ad418082ca8a77103c126853a8f431a3c2e2c6470b891e3625b84608c6718cc3d0878d02021d8a319c6330f9203dc3fb47d9856a12ec4e745c98ace1594298458b8b161722319c0fb01ea1f622c2c301005d0e3e3458585071d14ee29d8124871f18cc1c74a7182a604a2533c15514cd17e614b80e70bf216ce33c85b294df17e414b4a5182aa2942525c5b30cf2167a2c4ca4b0a7717142c4868f0a7516de32385b69497093409444c5898a292a536c44b14d716cc33c86408b430e2c05a45878b0e1682068c0d1016929a615982ce94cf03a42df812894cb13b4531c5e70cd71a0c3354a6186ee278c0e94a5f8c560dda2bbc5770005297607580da94b70acc1d082ce94b30c4c16545a58b1616922dfc5bf0d1216c232dc5870cb5295e02f80068c33197430c4a55833e122a2eec58b0bb9294e2b5856908f1187616d80de8b07160c30e832694a30274527c59f0b0a16cc074406380c6001a526c2c30c1b275c30644a9837a0d6c2544a4b848e14fa524c24d081e143c29f86750d0f1a2434346098c7618222dcc58b0b71291e2608234948b012408f4a4386f618ae001862b0ca615da4fac0210b961636340858c8ba7174c4fa82d694830ef451a4a3f8092001a51ec56508b928ee20b810f026128e61388111029528de23985208edf28dc121823f0edd28de3b4824b0f1528d615a82e2944b0d945124a17942e04a2086c10d000d28ce0878006945f09d45174a318aca15ac24d4a2f838206a2516c15b04a609b41584a2b874202e2514c27503f1289e25c8460944b0b1c18b4a23808e001a2fbc5f7052d288600282e10691287e15982cc9427284c14b4a1d856a001a50dc04700d928662c586488cef161433b4a17889616fc344863e942b1aa4003406b82b6108403581308c631a2431846458b1219142254a138bea1a4e34a86928b4f1a0c2d345ef8d1217ba2dec66d0b79284623b85208be319e42f84a0f897a1182506c26d0465282e05980bb07c227a2504c2b3000d03c60ae83e501e127a60ae80f08b9b27a42e64a05849a28122cbc66d0b2d281e2a7850685bb0ad416e454d8aba1532502c55f081e0a5c09485f714071a242df45ab894e0a5c32d865d0bf515e62d585790b9e05b2310c6950c41280625e89ff856611824fec1e502d127ee32985aa93f30adc23046138c76184a2bac575000515f6001857b8afa15ea2c0c5810ba527de2e982d913eb160430a45bb8b76165634185948ae715cc0b749f38ad615a423c847b05ca05c416a816b0c2618ec2e849f18ad6159424c49ef85b227b61bd89eb8c1e27a634186288c070b142b7c6030ade15b62b680028c4f275c313462d8c7618b24f3c6530c5527961bd81d713c718b431d85ea8ae717342b985e703ad27861ab85e693bf074c2f385730b9a05b24eec1ef03ad1646340859093b70e5405d45e98ca617a24ecc5730b9a05aa4ebc6810c05275611681d693a7011400349d18d06183a4e7c3bd07110d5e34185cc83770d5c0dd8467094d) (ReplayFast.packedGroup 6 0x2425b3c2e5005d2d96020883096c705640ad82a5053a220c542c56b15092d8628884da96bf00f440d45bf81ca16cc537428185020a0c2df8a7096bb093429f4b5b95ce075a5acc38b03b202da270c2f10a160b0c270846e96af067c0b44b5586120b7a5a9c02d00660db453e46f58e1e02fc37a4b51841e059a1b0c2b509220d841a34a4b841a0f540738a4b01352d3e15b82b5169b0f641e14b4b856a0d7c1a443dd87ba0f5c1704b49833a066c15846278c4e0b0a270c6090c9d0b3e16784e0968f0ebc1bb4b45871602e25a1c1df02c50b361f183df05992d0613c8556967f2cc429f4b3d82d2085c0b24b3b83be2ce60c0816686d70dac25a4b378782036a59ac5030a0e0f6c2904b2d8a16294e529846e90670f64419489f913e2c8a561c211156d035613b80d502992ade0e3825105612a6e16d8348953318bc1bb4a878082000a4f7c3af13dd2a1611a811694ef056c0ae80b489af057c0ae802c84b3096424084d714d129d6245848d04b2107c2a34a5586c212540e284b494a7184c3274a318a9e1402516c271022a05224f9c1ed165927c6181889f89e6118244bc3db0a3d223e1df84bf0709186e10f861a911b103c444c6870a7922160bb846f0b9205b243fc3d907ca036a43ac3c1146916fe2df80e490d70cc416545958956127413e8498893b12ac24e4219872602ec05a821913d10956255848c810316542d38081150a033202dc05b04a9216e02d8ac2825f016c097422f80b608ba419c05b150d207602d8a2c88bb016c22e42b180b60ac2228c4510fad1e2e07b878a900f00e42be47ab82e2059a3d3c26b0a951d3e3ac80bf0e651ca63a780c10e511e7e3c987cd01ea1faa2b5c3f3023115a63a587ab01f61e9a2b3c5870b8515960bb816a88bf012454d4459878207ea228c7f501ea1e7a190c3bd07110abe1c682c2854f010403f40c38f7e1ec4061873a853f138c2a6405b855e22242b38565113e15a444b805b0a5e14c425c84c107d6223c4358885103a0dec314866b152e07bc42d405b90d6088c2b48897113e28c40d0856b0ace0a9c14f82330642117c2608489091622344f88337103a016c43f885b03de2a3202dc81d13e20664442805b05ca28c40d0845908a20d144198041032e201c2f183350c5a2ada40ec56900b60b941d282e115310c864ff8320900f0abc02d8331008e287443a42af80b60b94529405b94620abc190805b14ea0a7c0d589f1066e068442d89f310fd016e02d88888bc3189c1bb405b80b615a6435856914ee227a2b4c5690ace1594153829f044608d411984bd0a5a140428183eb07e60e940f389e5110917262c0865080b7016c190ca551669016e44f85650ace225c159856b091612241988a27111e142c2f0852f10d613042e483eb103a0c840cc803d111a27c402d86290c5e19242f6846f02e2059c0ec8b3680b72214159837b06f22a641c58345059a20cc180805b100d2cde586885a8bc315ac2b3848b09120cc440e819914620684111803d032e177c2f0886b0c9217a423781d5160f05c45834a558ad6159c52a4b358ad6159c22c8451066a122254cca9910fd2ca659484a496672ab416c44e78a16139a598c6870bf92bae575846e965f1a4c2a54b2d8af605b2595c0090af92ca632d8698964f16cc0744875911221fc1748874946328c44464b258c1a0b52591c2150a3d2c86098825701712c7e20e825302612c7620883fa9637183c16a4b1985ca11f258bc6870bed2c560f7816c962707cc0b64ad987e62b62588c1f103ad208615b8a3e84ab09540df82b0903f208440f82b0961f142c23744cf871a133a586c1ef03a5132e28584ca96170f0c06c4b09871a1332583c1d902cd2c160f78b0382da2bf60b88afc960306140b34aff8cde173a57ecad702cd2bee0b881e702d92be6075802e95ef0eb416b4a139426152a57ac21703112bce0e7809295e3077c0b34aef830a0c2423e4aed86ee2bae17283a505c113b61d284ec95d30c4c50f4ae78bd215da572c34315a52b8e29782790ab50b161ff82c48607085428e429986860c0c16f420186020b820ffc201053207fa570c22d13b92a260d08a8895bf05dc0b64add872a287a56dc21f0a39061e0c3851c95b313041c442c18ade0b0256bc1d903a504be08c815b025e117256ac301143d2b4e17d82de95a30bfc16f4acf83462b360f9816e9597169c0664ac98b8e0a5a514ca290ce12b1e0d1816e958b0bfc1704ac3943e0b2c1eb841908b92b061118116957f0b941c58a1e957b0ba416b469b8d36152a55dc0eb00652ae617782d6956f08c41664ab583b22ace28584cc95630b2c53482e507162abe16b8aad93d60dda555c00b0af92aa62be8aa78bd6074a118c38b06ed08be1178230954b0da4053423184620ac2551c52308c12a860e98a9f899a190c2f24a9d83b20752545c2eb05ad2a262a484a0950b0e9419b8a348a8712e42a185328b270684251849c80b7025c00485750b26016a540c047141129e615a8a2694e70e341bb4a4981d602d234dc6450d3528de0f384ea945318b41bb4a218ae2285e4e882d6823b011c08e4a11856a288a502c54909cd1a5625286898cb618fa341c153142d1a061ac8a8a8cf3055453c466d8abe2922332c2111451198e1e88a728cbb0124510465382a62812167c2b3059d19362af8a80898b)) (q (ReplayFast.packedGroup 6 0x9943ce83d50ac2110c090815f0e3605643e086d71762053c0ad82a508a609143f885bf02761fd4135854704cf2a8c319424582b21f0436b8bb102b60a74122826b04ce18cc3f08493064f1564507855a848b05743a382650f3a0f542b08443050204840af871b029e056c22d82ad0b12118c25a83270c02091434887dd00a2208c0398481173a1142193c15d0e8e09943ce83d50ac20a04090815f0e3605643e08bb1029e056c0db81b50fba1f841938485092611443f58633081e14fc1aa8433166116262b0866d0a1e1fd433f84830c0206dc3ee426588860a04090815f0e3605743a38bb108ae0aac0a782650b121fec29084630b561fc432384710fb600d400b880e8b132ec41328443050204840af871b02ba1d1c0ac87c10dae053c0ad8b750fca18cc2ae85890fe206f409d8601087a0f4434887ef0a7e13443fa45898dae2dd43f94443850204840af871b02ba1d1c0ac87c10dae2ec40a7815b0526080c10682070eee1e743f18b970c6610cc22184d309aa11443f7840f07a214fc2c4868f00a2014c32287dd0f3e0d6c24287f0888705743a3820d0f3a080c3bb86d708ae27c2140c15d0e8e1b5c22b84c30502080c106877713e21e72140c15f0e36170c3ee81b7024205743a38bb1029e0a04221843d07aa29fc3ce85c504ca0a5a140c2a508a6130c14087f50a8e057c38d85c30fba05743a386d71762115c0ac815b0d021fa42e0840d08121e7c3f782c70746194e26084608b83057c38d815d0e8e170c3ee86810fd201440db84c3024205643e08bb108ae053c53f8a670b82171400b85b30fb6039430d81350f3a158414b428182be1c6c2e187dd00a206dc0ae874702b21f045d8840f14a21e741ea820d0ca604d41404a518986057c38d85c30fba06dc52887f10abe04840ae87471762115c155814f0a42099432384710fb61fa41048b9f052d170e261812102be1c6c0ae874702b21f045d8845705560c9c228855f081e091414781b9037a1f6c3f88647090a1e743f583d506aa014c53886830b8204dc2d980e4848b0c9c228840f02be1c6c52887f1090a1fac1aa8053048a057c38d832708a229443f884850fd604842e1812894a3103c2af812102be1c6c0ae874702b21f0436b8bb108ae0aac0a7815b0b7e0d6c3ce852104ca118c254865f0cc2196c2d186011766080c3ed87770c362e5c3f4863307a610cc31f43278242057c38d8483090e1fc43f58053081a0c9c2e18a70864f057c38d835b048b187c193412197620a2414582490242091412687dd0fc61fd424187f11776057c38d835b02ba1d1c22b809d14a2168c1e883d50cbe1fbc3ce84a708c62e025ddc7dd0fc6057c38d815d0e8e005c0b087da977314fc1aa8b308b5706f41ad85aa976f056c0af86ff0f0a2ec40db81bd0eda120c3cd468986b61a24254458386aa014c2c185fc8fa72ec45da8b75098605640ad815d0d6e1f9431980b702b2056c3a8826b08561e2c20187d30a6d2ed65ba84c3176205640ad80fb02021acc3f286330852098c3d28761048614e43e9cb2f0d091e960ae815b016d1e6e0ac815b0f3603d43e9471d9762115c155851f0e7e057c0ae847308e200d43d28813002e007438e47a582b2056c3b380f50f491fce3c687f29767005c104809d024218023f9c4570556147c0af871b02ba1d1c23984710fb600d400b88128fcb0a743c685568f3b2ec43ce87f288a32ec40ac815b08a11ec6131854c8f3b05640ad879c8eef2ec40ac815b0fca1ec407b8776976305640ad811b10912ebe2558461175a148c2444bad8956126a5d5c1bd09491a560de835b0d29159e2b3809c9753100c1f74ba7830a0592593c1a1011d18f6593863c971f156c5c78558974b056c0ac86b302ba1c8c1e683d50eb22e0c3af4ba38b7203a24e7c15905b61edc23288868f4f10cc3d3413b82760d6c0de85ff052e048c2d185b7139e04cc072413b837a04ea2dfc1bd07aa08341268ba3027704ec09b85be97470934207835b037a0f5410685ff026a19e25d0c40f0c99099636b81590f82056c13582650c662e5c3f24b9f8b6e0f4c5c94b9d881e14fa5cdc45702b2082410387a50f5e135430d4b9588ae0aac0ac869d0d221534271851d098613445ca4b8388ae0aac14e84f5170614725cccb970c650c0e0ac80f502be1c44120845705562a0c28f830315921f5c23184c30a7e1a3432d84a8972f115c14e84f717060c0a0d5c2ad053a06aa5cac53f0fad2e4e00c80e8816f134c26880b69723003c18e4b8f897a14ca5c6c4d50f2d2e2e0af81590e0e06f43e14b8982b2056c3e280f70f111e2e0ac815b0f152e1e0af81590e0e0d6c1a987c309221eea3eac15902b6057439580f70e751e763ce80f50fa92b2607a840f0fad1cfe0ac815b02ba1cfc07a87348f8f02fc1018ac9027d1e2e3c587c68a87104c2a145bb82a6055c0a886f7004e1d4a0c6c15302ae05440c7818d020a16ec03e4b85882e04c25c1ca270aad2e0610d84d50a412dfe0e480a896fb00fc0014b7b8086000a5bcc2e106be28d224fca7d06c60dbc24f4b77897a14d25bac4b90a8214ca12cc19f16ae0cc42468259091d2dce1ca8a6896e30e345594ac384da05a4561816696df0bf450f4b6d96be057c0ad8037033e01b222cc2ab02b20a740ae80d708b203625b5c3af03da27925b4c15f02b2) (ReplayFast.packedGroup 6 0x158c0de835b09520f4c00c865f0cb6168c2f9809d05f20034001860b024218fc20082c4824301dc5d8815902b610a4212863317061d6207ac15902b62e24080875e816f01dc22b82ab0fa6147204cc07708ae0aac0ad80990f121f4c323409980ee2ec422b82ab02b2056c080875f176a191a03bcbb108ae0aac0af815b01321b043c286ff00ee06e40de87670f3602dc3ce864708e602fe3c6851e816f026403b8bb102b61e140af86ff037a1e6c05b81b90ece0a3c0ac875b02ba1cd414e83d501ea039c05e80bf0c761dea07ac09900ee2edc228815b02be1bfc0db876d17621e140de879b090a1e4c205828b111216c2072c133027229b407340b782b6057c37f81b90ece057439a82ab055a003c00c878f08ea062203bc15902b602643ad815d0e6a057c37f87851762048407a8075026601dc03c87710f2a04dc05b8289047a1dd4091879d07aa03940ad809901ea01d40ac875b02be1bfc03b877100f21e5409b8785176218cc09c8261165e16ba05bc15902b62ec404c812101ea01d43ad815f0dfe01dc3b880790f2a04dc319855d027204cc3c2826102ba1cd422b82ab029e02dc09d879d025217d453786930b66153407384e307a21474268879682770f5410685f8826f0ab414e8497035d02de0ad809902b21d6c0af86ff01ea2ec409c81210f0a09840ae87350d82053c00b80190ece1e3c05b879d0ac208342fa8693026e152c13340f582b602643c28bb1045205740ad80990e6a04840af86ff01ea005c3b380190f1e02dc3ce820d0ac21e140ac875b04c21b040a782970bea171c34981371546056c04c878502b21d6c130815d0e6a2ec4155814f053a18cc5bb8433027e1f1c05e813a826f056c04c878502b21d6c13086c117620a9422985470fca18cc219854a816f05740ad8457016e186a07ac12101ea056c04c878502b21d6c130815f0dfe115c155814f0136168c09b81ab0f3a14740948a8316ea1dd43fe823d052d06ae0ad815f01321bfc07a81590eb6057439a82ab053a292c05e80bf027707f43bd413782b6057c04c86ff01ea026c2cd86930b461e140ac875b04c2057439a8bb109c604ec3ce8a4b017e030409b877b0f32153427f8632827704840ad80990f0a05643ad82610d82053c094813b052e08f43ba812309de118209dc15b01321b045d881590aba099c3fe412982ba056c04c87350d82080c103877b0eea2e5c091412181ea056c04c8785176205643ad80fd04c2057c37f8451024210d420584070f3e1e5c09486330a6204ec122809b0b3606ac349829e848b05740ad873502be1bfc00c80110f1e0b04120c2c710f106ae0ad80990f0a1144121855f02b21d6c130815d0e6a115c155814f0b3a168c34382970a720834261851d0f3904ee0ac815b01321d6c0af86ff055a0a7403a80770ee206bc04c815b02b21d6c0af86ff00f21e5403b8771176204a431980f50f0a12543d38b290f3504a60ad815901321d6c0af86ff02521e5409d80770ee2125c0d5413b8132056c094879508a20484203879702b22ec4205879f086a1e14121855f01ea1d6c130815d0e6a057c37f86c1029e1f1c3bd8b970f3a08342bf82970b0e171c04d813f001e0064060878f0f320b6c512412982b602642288121080e1e5c0ac8bb108161e7c21a87850486157c07a875b04c2057439a815f0dfe1b040a780790f8e1dec5cb879d041a15fc2c386250136003c00c878f144a0b4419e412188a2056c04c87850486157c07a81590eb609840ae87350d822ec422b82ab029e14f4342868f0d221a4c3008203041a081c3bd879d0eea2e5c31984330a9a191427183d1171a147207ac15b01321e140ac875b04c2057439a815f0dfe1b045d88457029e111c21f835506b61e7c3cd8485090211443b7853d0d2218041048203041a1d9c3bd879d08e6227a04ccbb1013204a407a822b024103d60af81591762026407a871102b6158c2af879b0fae120424187cd00e6014c3fc412982be05645d8809901ea1c440de879b02b606dc2b484850f9a120c56484510482193434785c5025104860ac8bb1013203d436482410e7e053c0ad8121086e10f41e683d107aa0f4c3e887cf0f3a1f2c5c18b9b0c6618045ca412182b22ec404c80f50d921cfc0ad81210406083410387b50f3a1ebc5cb86330246114456485310c9a1a3c3428693027610bc3e884f90e3a0c0c3cd413b82be05645d8809901ea1c440a7864506b615343cd84e30e39048e22b82a508a62a0c2698b770a8d04860af81591762026407a871104821cfc22b814f02b6116c2bf86010bee0a5c32d8691140616dc5cf87cb0242048c2ff8ac9081a10243cf80e90f9e120400782c70f360c7c23185aa82472ec404c8241086a12943cd812302be05645d8809901ea1c440ad848314fe15a2091c53d08a104860af81591762026407a87110482056c1aa835b0f3e1e6c240888d08a102665d882ab02be05640a7815b053a057436b87c10e8e1c6c0908281088609943ce856107aa09145ba87e50c6609ac219813b0fe2162423180990fda29543f0878d036a01dc3e381fb0eed02660a78bb102b21f040af871b02ba1d1c132879d0ac20f54221812102b6091436b8b750fca18cc135813b0fe210cc140835300f202640db87dd090611442078b3e813315fc2ff858702460262122c15d0e8e))) (q (q (ReplayFast.packedGroup 6 0x57c0ac815b0df21d4407f809b003200443be809d08020ffc3bf82c104821e0a04ec077176205640ad875102be1be43ea809b002203fc2be8019002e01ec5ba86b70fca18cc135842b0986026410683d50ac2053c04e80b70cfa19fc322860106aa0d6c3bf8787090a12043b740b78c9e08341ea8561029e143c34a846c813b056c0af86f9176201dc3ea809b00321df400b8765037a1e1c23a80c2813705640ad8bb100f62dd435b87e50c6601dc3a8842b02be1be426180990faa08341ea8561029e0274071878701360a2c0db8769090a120c3bf8bb90f15026e0ad814f0faa057c37c81590ea210ac071878704d602dc04d40e3837a0d6c04d409d976201ec5ba807707da29ec453407b82b601dc5d8807b01ee03fc3ea82a508a6038c201840107fe0fb43c587830a8e03d45d8807700f603dc0ad815f0df202743c3835b037a02643ea820d07aa039409980e70b6a196c25240f582b61dfc35b815f0df20064008877d0582118416384c110ed03960af815b0df20d6c0de8a4e81c7057c0ad8077176201ec07b86f9013a1e1c21580990faa0f542b080f481870aac156800f031102760ad8077176201ec07b842b01321f541ea8561029e0394061876501c6112c31f86450b4a187c34781350ed20274094877e826b03940ad84830f1613140b08772813b057c0ad86f908ae116c0db8055013a0ca4007801905721df423a831e825303940ad848509021dbc29e878a81c701dc5d8807b01ee056c061876502be1be404c87d5041a15840ac835506a60d643bf87810efa121423a876901c606dc319826b016d030e5d8807701321f5410683d50ac203dc0ad815f0df2053c3ea842b01ca030c1aa877f09021e2c242876f002e06e405b853d026a1a2c2d980e681cb056c20184010f1612043bf40c3802e06e404dc0e50896169404d40b782be056c37c814f087e0d543bf848509021dbc3c586010d2214f203dc099176201dc3ea820d07aa057c0ac815b0e0e1d44202807b0f46005c05b80c306aa0d6c3dc87c3024312142b4824900a2299a05bc15900f61e8c04c807717621f540ac815f0e0e005c0ad8751080a1b1410683d5054a114c5d18691016d01ee0ac86c502be1c1c5d8815b08b60ab403d8b8b036e06d42b487ad090a1ee41aa80c30242124c25a407b80ee05640ad8751080a057c383809917621f5410683d50ac2053c03d8633085202fc3db812301860d541ad83530f721f0c3dd8485090229542b4878b0f5a092429e8269162d030e5d8807702b2056c31984290ea2101404c87d507aa158422b82ab029e0a94229829d02ba1914347864d0f16151c5bb8535098219e405e81fd078e030a091c15902be1c1c0a7846308ea048a05fc01906b218f203dc07702b2056c3a884050d8a057c383809917621f5410683d50ac2053c05f807b08c60484091c6890f85048614e84ab064d01ee0ac815f0e0e115c0a7845b055a03d43e184b501c62e1c24987bb0bf6112c3d686210b722e8c03d83411726003c168831d0f6d03d60a78694817f05645d880770faa026421c8427084a1eec3df80bf01c61f0c0ac815f0e0e08341ea845708b6273c5d5865f0cc22e7c5d18b910f6d038e22d82ad092212d205fc159084a1efc21c86c5053a118c05f84a70f8612ac2ad84fb08c102fe0ac815b0ea2101436282a508a6195c34380b78c9a1e2c5518546813301dc5d884570556057c0ac814f02b6057404c80f7080a03ec383873b0d8a1f1407180bf0c36148432387b708c602dc3e183d30ac612a432f8b9f0c8a080c2148b990eed02fe03b8bb1013203dc0ac80fb0f8a1b14202815b09862dd43f287a50c661e2c214824d0a7e1a1434980bf050a152a05fc4c301322ec403b80fb01ee05643e287a50f160934202853f0d1a196c342869302b62dd436287e50c6610a4071815f0e0e115c15580bf05061534271851f08c611cc05b84a70f8502fe2618099176201dc07d80f702b21f143d2878b049a101429f868f01c60564362815d0e76057c383845705562e7c3db8477017d038e03b8bb1013203dc0ac80fb02ba1cec0af87070f46005c0718b7509ae204a071cbb100ee026407d815d02b203dc3e286c508ae0aac28e846109e613c425e80c301ba211205bc35b06b21f0c23887b6813301dc5d884570556057c0ad80f50fa602dc290809902421f5437c80e302460d6c1ac878708e21df2091c15f02b61be43b280170372048c04d40e382be056c37c8765002e08240ac87510556115c290846300ea04cc03c878102521e1c254865f0b6e038a094c15f08b6057423884ab006a0d2c40083c105c1048e0af815b0df21d9400b81b904120aac22b852108c6167c2d185b30cbe129c3c384710efa0f4c07441218556115c03b87d30a42118c05b84e31762057c0ac815b02ba040437b86b30e4604843a4801702461d7423884ab006a2032091c15902ba056c5d8807702021c8c0af86f7002e12a432a865f0d26048c5d287b10c65048e2db820901d102665d8807701ea0aac22b87d30a42118c0ac815b0132186c09481010d66048a094c15f02b2053c0ad87d50df21d443c3877d01fe10ac2b181bd06b612a41e980190cbe168c2f98645013a0be420083ff001a180a091c2ab08ae01dc3e9852108c62ec40af8159029e056c0ae810302021bdc391875d0ea6) (ReplayFast.packedGroup 6 0x23bc2b188c8807f270c4d4803f138e10e42e1c50f12e910e600588d703ca2c0201fc38d007e17ac21c8974807f18b41bb83a5035e06c446b891b007e2aaa2e0c00d00760cb22dfc4b716c116e62a0848e8b6707bc56345b1895611e22d7c337166516ae1748af70b4b184430a85e90b47160458241d1875a074229ec9d106ae0b5429e816a8b3f0e34557429b853608ca0d5c0e9035513ce287896c857b0ebc0f882f9057a15fc14782690bd61844588810193f60404066439185d2010c1c842f9875e07c427980fd020603fc17c8b1081fb0ebc07e837a8b3b0ba452683cc89d71504275459b808613ca275c4df09b2076428481d314c613aa2c5c22d0929090600c88f083a309041bb86290c5e0d5c2f681d1161916260f68b0283a307640e8845084830eb412089dc818f05440aa80c68b0f0eb41bb458383ca2c04466457f8c2618b413482bd168d0cf6006833c8ad312dc28884d88ac7061400c45618a8212222aec4ab08f915660ca81930ae5134e26d8b3909a514f60b88b188a772d5c00c853983b205c44ef453584fe156a287c04309f708b419644f3876207c42bb8a4313f617a406681011621112e2a0844b16e90fe611683f889c3150426f43f983de0fe2269c3df0a3d12961d8837703da1292262c3f7002d12a601e88da880b2df41c6840c846f0e34202418d853a114c15282370319129e0f380dc836b2b341d881b4894b18a431783570bda05b45838b0c892f0e34215428380160a0a24ac3b104822c42249c4b7090104fe2a6813f0b161a72240c51109b911c60b889d888a31eac0b6444b8a5a09cc2ad444783da2a42221c5e50c862aca21fc3c1036110f60f68aa8865b07b45ad4267865a099a21cc1ed13a910de3d08ba0885f0e3421744358ba205b2217ca87081910ae1d881f114522a5a214c62d0ce10ed61da8425860e0b8220ac27503511036317860b0809102e304862d080b2bb416143f9834615ca1f6c2150a410f5617c81d687a7033408081d6879b0ba413443918c1e09a21adca9501310d66172803286ab153c29a434b871a2d1a19ec03b00050cce13489eb168d0ca61d7838d155a09a2193c1cb016d0c160168a5900650c0e2e582e90a16190423742f99596179a0c0c18116850b6e2a7849a859b05c458a42c587d62792160c1ef0ba50a7e1dc80f8851f0ebc4f6826881fb18a44f285a701fa0332145c1f114c909b6175838d04d906f617581bc8513070c1584285875e0b62141c56f017d0a063158b4684db0b0c3068269875e0b5a133c33308b90986229826084cb0e940d7426188ae0e8c53b424980da2a94038424582b6057c0364243968e002c17586268483278c1bb423f85d60b0211ec26d056108ae30582c28453010c116820d95ce0752103c15d02b602ca101c305076e0b820dfcaff152d06f659282c281c70ba407141b98a1203e20dac5cd06ed06be18482e08357169c064418d87f2005a09dc3af16f62a6209cc00b09c104de021818c825f011c097413584222d42094c55f0a75048e2078b5c82430e8450f40fb897a281a07cc4bd146103de13f855681eb09fc0a640e787c6186a072c2b30599038e1c680c395ee0eb455640bf80160bc416140b786c6029204ec4ab08f5026e14d82a903f102661d982d680f710542a34077837e06a200cc19f02c9005e0ac815b053a2ec403b801701f6040403d8633003210d421c84270eae02643b082430a7a1a3432d8b8f02b6057c0ac86f709222eac3ae409982b2056c5d8807b0c6601dc00b810101f61acc55182a508a61f942a340199762005c115815902b62ec404c8077002e03ec0ae81010e460f540af86f70ac2026c330809d0ad208fc0db8019087e100c20087610eaa1204252875c80331a440ac814f02b6112c29e80190ec102760ad815f02b21bdc0a7809d08960d541ad8755090a1d7204ec15902b602da04dc099176201dc00b80fb02b205740ad81010e4608340af86f70ac2053c04e8569013602de20184010ec2121c3aa409b9762056c0ac8077002e04040a780990ac203ec0af86f702ba1c8c106809d0ad20f5404d876109061a543ae409d847e06dc300409b81322ec403b801701f605640ae815b02021c8c10683d502be1bdc2b0814f048614f4300868f037a06dc322875d0ad20d54242875480f702645d88077002e03ec0ac815d02b60404391820d07aa057c37b8561029e10a4131807b0ec2100c121853d0d1e1a44322860106aa0d6c0db87550eba12142b4407b802e098c03b842901322ec407d815902ba056c0808723041a057c37b8561029e01ec20087550902121c3ae8569037a08fc509407b976201dc00b80fb020200641318429013205640ae815b0e460f542b0814f0d3500660ad815f02b21bdc1aa835b0eaa12043ae40178132158403b8bb102be05640a7815b0faa0f54106807b16ea006407b84050e0e1b143f28633085202fc03b815902b62ec403d8b75003203dc36287e50c6610a40af8707080a02643ea83d50ac2053c2c180771762006407b815902b601ec5ba86c50fca18cc214815f0e0e03e420284c301321f5410683d50ac21ee400b812102b2057c383814f0f860d6c31e401782b21ee43db815f0e0e0f542b0845708b6003c00b80110f4615f41608123016e0c7c33a82c70c620e443de401980f62dd45d880770faa)) (q (ReplayFast.packedGroup 6 0x1a7c123808b000d02260ee809f011200aa063c1dd013e00ac13b8155018e0a8c12984150296041c0b140c780560a240ee809f00ba09dc0aa814f051a13ac1588107018e04340e182bb838200b2144c1dd013e017401582a904220c14144828d821210d2144c02d01130224041825f82aa058a123c6ed0dd6062c37841dd813e00ac13b814f026a07a2056c2b30916123c21083670669027e015806584ee019202ec02b04ee0174032c213019e07e202ec15502ae017404f80450d3e001a02ec02b015a089402e80650146055420a8163818e043600386ab03161ab2063c6af000d02b6015827702aa053c0ab836f005a1bac51786ed03161bc4084814a810b0b4c43d402b805604ac042402b82ae05440aa802b0dd21aa404280ad0e6e072406383590e7a28fc52c40c782aa0544015813502ae1ba405687370392053c12d82b104f220740ed86a9010a05c4014818514661cf40638a3f03ee0364153849f112e1d043a184651151031e0f381ff16ee21940638842815b05440aa802b0d5202140b1810d0e7602b424a4163833204d40ab815102aa00ac37486a9010a053c0b1825703b61ce40c5810d0e7502b65178a33148900ae278828d088202ac0a881570e0a00ac38980ad0e1a131c14881dd0a7d00ae05582470056059a123c15702a213c41238701015a1c3405580eb010a1c2450f816709e6012433284870e060aec385424782ae054427886a1010a04340cc815702a202ac075870703161c0c332816283b709d41444085810a076c05584f3004a059a0f5c6c7000d076e042815102aa2852042c1eb02aa053c0ab8151008a076c12386e90142021439c818b0e76094c0d78434848f076c1238025033213ea123c1eb008a055c0a8842304be095c389815102ae1c14148828d015a091c386442385220a340ab8151026202ac05684230e0a1c343898247898e091c0eec68b0be207720edc1eb008a05540ab8151089e1ba4380825b03b5113e0f58045029e0284227825b147604c409a8423103a0ac413c8531113113c601280ab02cd113e0aa81510e6e00940b241eb89e2113c0f5802509f507ae0a881570a1e07ac38342bb857620ac0d1884e8a1f113c0ab81510e0213c40c58703145e13ee0558162889f13c412d844f03b60184279c15702a21a8400341db82ae05445c28131015602b438884230e0a1c3438981db141a1c1a0edc4c708820a44146843b0a7e1a1434586350be2076c1168ba889e305540ab81510dd213cc227c25b00ca13c4227813089e7055c0a881550dd21cdc0f5873b03161ce413a81c3035113c60328a7c892b062c39c4435963e02e21b7c02d042207a2153c36f09290a5e0be8164847b201c21a41e984b60ac40e381e8844b04240f5c253141907a60e4802c818f15e406341af841e08f20b9c4ad14e904f6570804315cd02060758b5280fb068c0208009012e15f42ba80810ba2178c2cb8ac702d6065c153807d03d207ac0b9822d044a10c414b85c70279040e15a81af020613c423044eb816602e420e813085830eb416044e183da2a8224bc0eb01b112560e780a4890312ac246848904ba106c2a3443988220f5c22e432d865a287a1e9c0db01b20f3613b81fa8723083c10a84da865b29a4419838685f307940b3424982560922147c1ed0ab202020c8c55f0fed0406064858303a503f60708b4481030cb40c88446807f079405c400180020ebc01f800d01020ba41e68329051e15fc30885eb13f60f4c0f688e712e207945ab403f800200fc07e839112d902060008101007e25b2000c2f90102000421c82b516ae11840f28971092e25d425e8972857b0ad44e9408181fe10e2000c03f12da10e417c82b5057a000401f81ed000e011411681d70bce244c09981a3010110e615e800d11ce03cc17c82b5057a001c025800d03da10e40d883a5045a075c47e85eb144e18b453988f888730af400688f687ab05a429c816485f3259415e80ff05cf003447742bd8b8200fc17384f30a1e25cc1d881f1092e08b427d849512ea12e415e42e7856a283c2e142bd871613aa113c5410a5904ee56f8a93017d040e0c2830908fd03fe0f6853a807f00fc07f813b0016118c0808103030a230415e858a840b17ac56b413b81fe118c01f810105f2010c09d822d0afa0e2c1c685eb12ee07544bc81d9035712e42704101820203f207fc03f08c603fc0058101117e0614081c16703b208b40ea857f0bd5040600583af03da15fc2e885eb02de05b40eb81d30366089c102817b0bb6175c2db85ef03ba0d2c194862905ce06aa07fc03f087212dc021813b045a15f41c585eb153a120207ec3af03da040407e810301fe0f52080c1ed075e15dc52181010659160e0ec80e1017110e601f84fb071a04ea132c38d0483000c206403f807e09942cd800d0016090415a8a270871090605e81ff06e20f2412083b103e21b5451385828b3700fc2cd85f68b83143c4b24265807e17041c685f50bf2002c2c582650c5e17b44ea81ed12e509961c6837704ca23522fcc5c1071a00fc2c585f78a1e25ca2fac5c1071a00fc2fa800d0016162c120c8cb030a09022fac5c1071a00fc2c5850f12d1170601f85c1001a27144b881f10a7623e22e0c59b0a1e25da01fc03f0b82173615a8a0e8b8b00dc00344fb808613ec4b845c192ca08b428785c10016) (ReplayFast.packedGroup 6 0x56406b8147031a12e40ac82a5053a057406c823309fe1504297414781aa0b4409bc45702b20574585412f82b2056c08b811904460b1206ac0d5021b056c0ae80b5040e0e2c0ec815902ba035c06c81e7074a298206ec2ff143d035622c8880805b05640ae80d701b2079c1d283c110ba22040af815d005a00bc0b882e50ba5028e440800f08ae116c18b887705d6174c0b8817708fe228203ac0a3019e01d2051c00501461182069c15f02b61c5402b86fa819f283c15982b701a5028e25f84bd02a1018e15a8460803b00740318856803b007400282ab02b20a740ae80d703f613f42304063907a007401b800502be0574434820703b205840168805087a0024005881b10e6018c5b980ce80ef142c4424075814604dc0a8401d803a057c0ac8b27003a01d443e885700ee20f406a85df06ae05bc0f6886881ab20f40cc80d516d2065c111801707d6226c19b812f07e627bc44140d5833e2d7a03bc19902be05640478b6903420cdc03b85df16da05640ad81970446045c097407782b205744e8835705b205bc1d284a6803b01d40cc829d16ca01dc43e88571062068c06a8849028e00742ef810c803b068c0af815902ba27441ab8ac702d6079c0b880dd09ae0e9400e8804828f212442b81a302be05640ae883d02661ce4381812f0bbe178c1ab857d02d600440b884d7100904be424810d832e08b443440d59062215c0d18b65033205640ad80d51582065a06ac83110ae068c03a845b06920a7403b888b0bbe0d5c0b5817109ae20140bb849d110d007616b801d00361bb203ac07501460ad4329810c81470a94229829d025d01d6445829d056a056c152815d00ea1184260823501aa005a03ac2b502a2283c0a88a79053a051c03a8077056a115c22d8453143a033c22c83c701462ebc56283348147115c22c83c705c2034c17282ad08b20aac0af815b02ba1614051816703b202d41c5814f109a218c42e8861107210ac42f414f82a6053c438883b100621bc40b81f3001205dc11e414f8332053c0ab81550ff6208c03e880e82af22ac252884082ab224c25281ef0a162214400415391462284452883f10da142c2704151854a114c14e823507ea005a0a3ca1d009220c2086c2a508a60a74086413782b2056c152829d150904be11c83fb002d033e2298047019d01be0af815b00de0014065c04708c2032c22984c1019f0fdc067411181b20df405a40cb88a60fec065410d84661312082c45308b60ae40cf833481ab0e0405a40cb802e115c0ac82a508b60a7406540d388ae056c229815d040e02d40f283a2819f115c0ac82a508b60a7400b812f0465032e0978238818f0e641ce845c816f087c054c1c70311028e18082ff031102861f080dc813f059c55b8168810b29a418a4083839602a2032c27701b6051a02fc35d00bb0cd420f848a80571004013c0650bf9009604181530056054402e81570dee00943a480270b761acc224843b0142188c02f809f09c602dc04280a2816f1acc03a83410145027e0a881530056009c0ab86f70d66027c051c0a30ead027e05086230d2e00ac0a9815100ba055c37b80250e92009c2dd80750892111414882870876003c04f867b0a1a1d7c2a683410ec613dc042409f8c320bdc04f82d30a9a1d6427f8762814305440a9802b001e017401385bb02ae1bdc01287490892111414886770c2e02dc3ab80a1013e1d8c27184f70ebe11a428640b782a6054435981570dee028e043800680bf1acc02f40a18c2e19dc015815302a201740ab86f7004a1d2401385bb00ea084c224844505220a1c21d800f013e138c2a686990c4a0d041698759016e13e4286875e813f021417b846308d21d7c1f38b22810b0b4c3ac80d303fd009e02e802b02a6055c0a8800f004e020c37b85bb004a0a9c3a4875d08ce02142ec86590375021614a829102f5019631b83ee804f01740138277019e0532013c05d0056054c0ab81510dee1acc2dd80250e92009c02fc46308d21d7c1f3889e804f054c015815100ba055c37b80250146009c2dd805f001e019420a874d034620d42ae883680cb054c0a887490892111414a829102f217542ed85d90d2617cc32c82f705a20d340a981510e920a1c21d81bb0eba1244050405f80be054c0a8802b00ba055c04280650eb2034c051809e816f118c234875f09f2225a050c54b0ec5027e0a881530d66288c0ab808502aa079c20a874d013e20a44138043019616a42de81050316295c3a5409f83462152042c6f701aa1bf202fc3a5146a0174015815302ae054404186f70b761d5c05182d3105a017c20a874c8107019402e405f8346214202ec02b00ba054c0aa81510e46035439981570dce1a9c00380830e4a072402f80b714b21cc416e80850e59020e0aa815300561a9c0a8872300ba001c0ab86e701060db404f80a50546070c393818b0e560444506409f82a6055401586a700ba288c4178137108d020e0aa815300561a9c0a8872300ba001c0198a2f0e4e062c51c872a80bb054c0aa802b02ae1b9c0a8872301061a9c003402b805609dc02e8257029e083c15880c70142052c08381db0392089404f825e818f027c015825702aa055c1128277029e083c15882bb03d2091a044c1070295017604f805d005609dc14480c7011213ac0a081f88113031c0ee809f005605540ab82530112)))) (q (q (q (ReplayFast.packedGroup 6 0x420a7c171029d080607580d680a7080402982de852310741d1428d856a2322145c1e100590a26006800b115d0a1e28583b303e20d6a053c31b014e0da4246426d82fe0592133c455069109861d280de84bf0eec1c4825b870a2de420883dd005d01e6127807884af0d74017425387c61472080c9fb0bd20402123c331143109165628ad105fe014a11cc3dd143d08ce0f78ade81a3041c068422f85be089617e802e84432de4017812d016905361658a1f06ba028a077c0eb0b0a0da4051408f85c2125c06c80ef063d020e04780830129047617880768233011c095811d057a053408c41138226125a03bc1ef00ed084e1db8424841f2c8405a4207894228d42a484ec829309fc0a441fd94fe01442b34127881e093409341e984fa155a0eec21f0059076e0e6847506d507261878a1e837b0ef41c141bb84420f9c4f4414d84e2053200ac369002906be1f382210a39065e1c7853e81cf11dc073851f096e137a03dc4610a4e01ea0c6c5210312071c4fe418b849e09bc016417989561262041c3630105058e1458b1082bf050406b415d868600ba0adc33114d10196032814a82471e84091402b884e0d3c0154125886e0492008c3950021018607580b300c2096c2754159828203620a8c03d11cd04e625e8354826f0d7408dc30b0595014e165835d00a5044615b8652821b0ad45d3818514ae0416184803081ab0a8410b84ea81a70f5c1e140cf85d20afa008c0110709031e4fb816a818b05dc09c40c1801606f2008c0110659028e00880c6813f004421c4079802206ba03ac011013d01be00881e880d30044133405b80222d2202bc01115850156008805a80a7004442d404f802208ba01ac011147900be008845c805b0044158401d801609b200bc3a5152d00560348b7e80270594165848508f9004601780130022005400b8b6d005e0354001862f02ba056c05a801d058e0e2c0b1845b11062d1c1bb887d074a197416e4017805a00d400b822310d2058c5b680110afa17ac0ad815d03160a0200bc02d02c600d41d78b6d002e0fac062403596c60052016c04f002a05640ad83eb0231007601a88311036015c01a802f005a115c22d801d0692065c029807903ba058c0cb80550182057c0ad813680af00bc159801502b2056c168804f07d6046c00e889b091e14a4230405582be05740ed8057037500d600a804902b2056c08c8b6d02c60fac027803511060ebc062405382b60634069805500a61daa027cb6d0022000c027806f0c5e00bc0ad815d01aa028c440406f874a01d400e806e80eb2b14017406f82ba00bc0af858505560ab40c48164809f01d400a801102b2056c037804f00922d7c2b58a43110501be01a8b6502b6057405a838b00de220a062c011148501d601a815080df0044088404f808a043200ac015002e0a9414e8232802b0054017403581aa00ba00ac45301aa0fda008c011005e004e198806e8023004401782ab054a0ab414e80d5002a205c40f8013019e00bc50f838b02c62094252881480270a74155802f01aa0a941568015103e058c17f881905ca056c0ae80130169005600a802f01aa01d400488091006058c016845705560a740fe83c710220ec40f880c4802b00bc0af815d0626061401a40118022206c0178163005a115c155815f02b2056c14e815d01aa01d40fe83c7002a03140608729009e1bba062c15f02b61de40278718802b058c0af815902b60574062874f009e1bd2009c38b066500461078011005e287c1c581630026005440580d507422024401880f08562044067c0cf02a1005601780d502ba00bc0af8585005a115c1e2810502ba00bc0af8585006a07241034013805e057c0ae87ff01aa16140bc401182b2057400a801100261cf20bcc29d05560a94156881f02c600b422b83c510320ebc0bc41c982c2058c10983af10ba0724436421382c6214c0e48866841f206c017815b02ba02d4163801d032d077606a83c482f3058c01682ab02b20a7440b81f9102a07b43d9410582be05640ad870f009e1d62065c1a3029d00be0178873020a114c22d833502f2032c08641c983da0f5202bc0570dd506ee0af815b02ba076c39280550dcd00be439802f001a06ea017c1bb003a00bc0e4889b02b6057442485b904c20fcc43480170166088c0ec820c839301345af41978392065a0edc15b02ba1cbc0af815d0e8a014437941c982be05640ad81c90eaa014438541c982be05640ad805700aa1bda017ca77003a06ec1c5802f091a12ac445402f803a0cf430582c302ca0b9401741bb82be056c00e80731035065e0af815902b61ea43a580530e0106360af815b0e3e1f7c028879083172d640ea417b82ee053a0bcc0050489058e016883c802b057c0ac815d0e120054374402f8556057c156815d005e0622010c0210b1a15b20abc9f502d905561d28a42829f15ec0b541478012201a09bc6fd0e2e015c39041118c560dd2086c19f048900b6434810d005a05640ad815d022104360ac802d02ba0364086837f13f104be50b85e6821b0a9414e8017148e0e1a06ac15b02ba0e5405a402d805a051c08682610566283c45340a38b420de2016c0d505a204dc0a8815902ba053c06b80d909f20e940f380d505a204bc42e802d10122804051412f82b2057406b80d9074a079c25b812f02a70014230414f82ba) (ReplayFast.packedGroup 6 0x7640f2894912a60e3407081d314c2179c2f585e507520d5c316864302da05bc1bc84cf099a06cc20183ef0416177431c40e18526079c0f6892314ba2aec1d282e50b3d008e00e894712860a4c4aa8945004625240708953021b0e340e840e192aa0a4c4a18947003a008c4a483ad128a07bc1b881e50276038400381ff07921b52011c955128a07bc14982b5000e021c4a7810d12a6008c0a48923074a048a086c2b5000e04ec4aa410583de2aa42be81d90ba20b340b34087830a2d540868aef020a021c153413b83de0a4c0f289fd05f201840b8892316260ec42e885cf0c5a08c408040e181c203ac5a240e1875a161c557862905ca0d5c1668aba80470ec40f98148803b251c4a181c3128a04ec4a98293071a22e40058241129200741758aaf12460abc1d286050c16181c2c783570bda192c070802303ce2c0a070c4bd12ad008e282850901b6133407081d902ce05c40114241856a0a4c1c6840d0b8a000a09dc293128a070c4a388b90016250c25b8277129e09044a482bb027616740f3892302ee0bc40058293017e2abc30283a50b1e008c07080da84ef12dc149800b0a2209dc120894905d62abc1d2850503ce0b0c302860b06ae17b45814277871609f2120c4b700c5070e4a388b912860a4c4aa894503de070c4a9838d04ee252400582930ab209020e1c94311720ac40e142bb871602da158c4b912ad070e0e180631291070e14982eb03860b0213bc3ad0265060652e849704ee07ec0ef806103010a6e1c58ab485272534088895684fb079424941c5838a00ba12dc4bb04b61f6213cc0bf15261592139c3bd04b60c82032c3c110ea019404684968247297424b8277024628d2135c06102d1097e2d881790a122812112c22507c61b620d5c3370355073e18881ce849f153c07c83df0449092e0f781ed1271091e1cb85bf078508fe4fb816c84770b4c1614239833e0952112c50107da141a10dc1e306ca08920f1c41308320e0a0eec39507050536187814c838b0bec0e282c8839f0c3401741c586ba2b4a0e1c17105f106ee195830d0595009e1ff8026836f0e2c08041ab8aca164c0d541af8cd6192428584e708d615242518498835705dc236419784da00b20c8c51d031b06bc1ed80da81430f5c050418b838e07720b0c269157e2d1a0a5c38d0762297a0a4ca7308522a5a00bc66b002d04fe4e88abc82670bac2cf4129826603361d780cc81e3085c0c540cb8082032a057c0af03be03c450f41278a162bac54b40658782125c0758064824b12bc23d4095812a060c0bf802c824702340a5402584d60092014c24700510456005823e82170bf411c4109843e0632029c30100a503d61ef8126815b0d1416f40a78826095a04fc4b9089502560f185450b7d02464fa816a80db097c04f406984f609d406b40678a8200ca02ac54f166901462078124809b05ac4f081d4806709f4137852e806309bc02a4025886604fa00dc1ab0036058417c401b8972150426c81ab0436130c2dc848b06ce289c00282b505660adc033803100d202441b0827f003614cc2a18335005e0fdc02683cb07ce0f8c28980f302b2042c06d855b00da12b4053802d001e009411d803302461b7437186e10dca1ac43318409085a0d44149868280671af436186bf0d721aec2af84070a6e10b41a88b30803700c42dc8a27056e024413f854109160d8425c84d906ce0ad403382b3000a06ac10d84c3049e14ac01684b3095a07340e281cf006614d40498513029600bc079810907fa014400d86c10d7a1ad436186b906e60f3c1258196803704a436e86e10d9e1b2c3528353003606da028c6cd0dca1a8c02886be8123150425c852f044e104c08a83f680d300c42a084b900d214bc516822680d300c451380050a82122c25c84d90356086c1b0814901ea01a402781c515e501a601884b90a8213642dc848b06ce150c0a4853302160aea018c4b90a8213642dc848b06ce289c15a82b700ce00c41b380df01b20f9c03482b1044d01a613c84f7164612ac2ad406787b60ac411384f5078500c60d584b90a82136410d85b90916289c01882b7056a0d9c2a084b900d2019c297809105720d1c256804e8123001404a80910386062a033c3670566104c19a82b7000a0d84295809107ee019c08b4069800a089c5ba8361049e09cc04a8091038600b2018c5b90a82122c1b384b909b200c42b484ab0a2e0ac42254031944e150425c84d90356086c03484b90a8213642dc848b06ce289c15a82b3006600c40564069856e16e42a0848b06ce12e40e681e3096a00b42a9852f044e013c15c403387c60c52018c03100660a9c1f38068815b289c15b82b30b7215042458367097213640dd831b015a104c19a82a307ed02b651385b90a82122c1b384b909b206ac10d822716ea093c139802d016a12b4056812b053501460288190857700bc1f380b48573104c1fb42b1882600ba14dc29b09690ab61f8839307050aae304862d046d021625f838880e729a4165835f014500a6435833116ae067c00c830d0622021401480b100e50a960f280ba83b70064198886b033e076c2464013830a0c4c00942a38256286a150c2b7053b12fc23042958c4a16d2093c4d108360e8a091c123024d097e22a83c4844f12e411341fd897e097a05bc1e513fa0be405b84dc836f06dc0fe40118982)) (q (ReplayFast.packedGroup 6 0x1c01b8103150e25cc317860b046e05aa045c0bb12c60ad4511800700920b8416f83a501160aec492408b856a288c473800d000e01244838037150e040c317840d12e629cc1c5896f076a25c40ae81e5011505ae3c6897082c70aac0568667059d040e0f883b10205054e47c8a7911f902ee035896a815b02e414880b2811704b405d401780a6005c04582b5141e2622045c1af002e261c4bd80f3056a0b444b08087000e26044c4898314f226141c6808b059602b41a281b1001a0b941d281628117242402581b3034600640ec817116e205ac2c0866880cb08f45838aa8809b079c09d4017835e03cc0a980170002022c02685cd00ca24ea026c2b5000e021c0d7838d045a03cc1688181040e013405682d303620b9400683a50bc20aba026c919009606cc0d1801903b205c4026420781e62b842f385eb06ae18b453983a5162a06c40b880190095060600080f3126a26dc0c089c081170ad404585cd0f1a271a045c08b14f2270c4e481ef07f22b8448d85e7068a19ac10381a703fb2cec02d89fc81170ad400381af000224dc4df89c503de0fe457089170bce0d143358207034e022c59d81fb0401005e15a899d132e283c53c8087133626644ca81ef07f22b8448585e7002e06c20a9c1af01e60ad44b18001045a118449281e9071a25d425e808712e6001c4b6850b02a62a7c0ea41e9856a11844ba84b912e1071604389ba830306040f783a5029106be035897f038a25ac04389ad00d60ad44da822d14f2283c4d889b307f2277448885e7015a0d140d882e5074a06ba0e2c06b135d06f62f685a283672d5c025415383b209aa03dc04b000d01ae0a9806b00f60ef40d889c280f707f403d416f893a07a40bc4163858606bc302407b838a054c49d806b1042054c4e482f500d601ec0d883a5068a0b740f68163151215ca03dc9c3002201ec4c141018086007203dc93512de0a3c4cb800d01fe23da035c06b02a6246a035c06b00f6086c080893a80d704040fe89c90202262403d810100a6086c0f8806b12e90406008807b836606f40888101127605bc03d41b382320444080808704ba235c4c480410346002c2234119822225d2080c153055a054c080811909c606cc49d416f898605ba080c2f502a6267408c8989056a118407f810105120a3a080c1f3143a012c10c83a506fe04042e78ace8233270c08c82f70416249a17bc11905ea0fe400e8ad9077a24d208cc99713060bd405e804107f2068c223801d001a0fcc08c88f685eb054c4ba42f38ce62a5a156c1fd13910976088899c838b04444c4416f927605bc4e341bd8222270a057c1bd117a0024472406b87aa0e545b981c500d6276c05780b483c7078c463800d1161078e004800b11d902de25d8397016d06f6005800d115902a60b380a902d106ce1de81b3011e04d41e6407b9482080c1de82b5095605740f182550902122412e807b037909ce1458168838b014c0e24219855a28d4170830702b907161ca821916de07120a9c1531439021e15a8087000d023e5bc808e8433113410c424f807209ca126c4bd049d070e09081c28493011c12440d5843a0352028c24d00a101b61be806c83830d7c54d40f1838203c2073c21f01cd086e1de82e1077a086c5b94219825a086216ec22d00390b660248a1c85af00dc504406580ca2872169c9a7057a23ea167c1d916e10b360248a08859723a415e897c859304f44e042c7874a2a2a013c33906760f3c01341bf83de06fc2d942c580820b062bd85b2857f0a3c48142bb95f20c9c55d42b195762bec52e40678972019a063c55d02e2031a092c125054f094c2ae41538982054a149ca27138909f6507899a84ef006c4d242738012025c17781770041098e0f683af1519096e2e885b2837306e423740238c2618b401142418c5e1854011c0230b0d08c631583788417130413941c3943e16c42ae839915b5061e2ae81870b6106de5a08bac836729041de834305c2297443f831e82df0ef412d413b874a2972091c3a10035040e52f81b70aed03be02d8a7502d103860f289fd07420b3a01fc3ad1515007601f801d0566283c4ab40dd875e07b42e9403f803a250c1498955007e2514015894915aa0e2c06e84a51245037601f801d0526250c4aa8945005625243e480ef15a901be5968af6807f0a4c4aa8943003a211c42588b9007e254c4a281ef00562524037894f046601dc28585d10b96173c17282f305ea18b432185e90cde287c4ee8a9709d20e2c13183ab06f21324201869a8057169401540cf875a0bbc5968ab880df091400e403f803a250c45c894503de0f5401f894f0466173c2f48b0d03b2059c0e38189043a28aa01fc01d12860a4c01f8171162a1744309802b048a252201fc01d12860a4c0b381d9161a179c4e8802b12920bfc06e84d508fd00ae0e88023957e2bda00ec943003a008c1498947108e212c070894f007e2514081894905d2048c4a983290b3e248c1d283a701d629740fb81f500560764059806f02d100ae1c682e903a6179c2f589d10c1218b416a80cf00560de2091c2f902e205b42e985cb074a19044ab846f0a1203e44a84103856a287403289230f1a254c120800d01fe238201fc0e1129e0a4c0f3894503da248c0758a5d166e0e944a482e9155e167c1c5803f12a50386007829308c62c040c28103128a) (ReplayFast.packedGroup 6 0x146c009820b134e07bc4cf89a51342142c03083c903fe24b41d887e680c30acc51f806101220784098404581de02d400989a703de156446488ef134208cc004857a805300a405a80ef0072048c00989a7133e07bc59d89a5121a26840df83f9074a0ec41ea801d125a016c0a18496805302d407780130366269c486814704b5009e0f780648027009c0098023808a01ba009c02912fe02d401480130072048c4c38985040a249c0f9802301de19c454b89808027009c05a8029056628fc08082b3004e28fc10580390246261c4c280e1021e199c00980eb00c2260414d820e80530acc01389d3005101be0ad8331033e2d5c0588070805300e41598a27004e0b34014403591ee234c49a802b80120a3a014c0b5004e082c00e802911e626bc4d889b303de04f457083d50012179c0ce8081119e19ac098814d152e02441d9893080530074116820b020202d4013802b138223ec01a814d005223540dd806f049624e40eb85e70bd627440b0406f81d6028c1074029965602242f582050052075201ac219002600d40e184ab00de2352048c061149207641c5844303a5020610c8035034e016a037c1a104a6053c23d402983b20182013c029150203bc01c8123004e02d41688981130e26144bf80bb0a160eb44618b3b0376146c03783c903fe249c0f987e680df03ac034817102fa01bc0528b6680f705c40484027816a009c090406981020592013c0b501de00a40a681371676009c4d989b1037e0e941d980d91261009e07781370056225444889c100d224e4125802680d300e459d802905a20acc00380eb00f60cdc06883d500b6154c03484a0826f053409b89b3136201dc4674137805604da06cc0eb01b229740a181fa80f700a416882b3000e01ec068c1e714ba080406980d080f703ac59d83d500b602040a1817101b20e9411f4027958e009c2e8402980f60b44014807b032e06ce198819f00322cf424681cd0311065e03d815d83b60cc411c414d935a00ac4dd413791aa26ec12788fa824324440158918821f25fc46188e9029a261a070c023130d02d6500803880e7016c0cb403984b201cc1ca8a1f16e60d9403582b3016a0484070831d0072113451f820e816b01cc1ca806b143e04845b983651412012c0708039063a02d41ec810f03b903860708072824301cc1ca811b943e082c0e7403980d600e456e40e195ba0c2c07040e788e218a2045c0e7039101ce4e189b5026e26a40458259131200ac4e488fd12760a3c1d781ed00122ac41ea88d7090a066c0ce8b3b005a01cc2aa891b0932068c19b826281df039c070c20b039101ce02d81a70aaa128424d848500e5022e070825904160acc4d489c3131226f411088fd08c2046c51f8061003a07640f0822d026207542f3808b037603ba08dc2b31236093c46b81bb000e03ac02584fd020e03be0518a4880c305a41598007147e018411e40e78656046a070c0130432038412c82b31352270c4c489b511ae27fc255802b03662724077803d0012165419b820681c30e844fe812105f2296c0f280e1090e039a0a7c009029d053600481e880cb002403241378416270c085cae50216057201ac20b093a2eb409b814d006908be1a28ae5045d08f60b380d50151051e47781471191022e324835713a226a44de808b11ad08962e885eb0b1108864e489b5135200ac4c4402180120082053c455014d01d610c807484370104254421983062bc2109c3d7048d039e1f180e684170cbc1ce8a68825309341124027875e184c2d6862d050a09a40948377004e0dea0b0c62d02c1081e2b884ab16360b9429e85b1034213bc5d641c981460724017407785de01da097c3b3025e2c4203dc2b300f508161d783ad127107a60018240838b0cdc0bc41b391f6283c47e41b18ade0aba0d7c8d705d6267201cc3e50639008601c802082bb05741174055897a0152010c097004106ae1bb8985071a25ea0c0c141022d05ae1c5838d04ed058e2a084b90722013c5714153933226544cd83ad152d02661758098824f016c24640cf82ee032a053c369014e117a042c3bf010902260048088817705dc067408b85de06ac16a408985de288202ec4ab00ba095200bc053011226240448017003a0ad400380491212288c474897b001a01ac4bf8a27085e2612044c0530116005c00e82b5000e012401b8a230112021c09380bb122623d400682c1038a17344de40bb856a001c0248037144602ec0a98163001a05ac2e6891a82d72a1c065862f0c1605c42e6823705f2271a0b1c5cd11f9054e15a88fb001a000c317860b1392289c11b89c481770ad40038049006e288c03581ef0176003414780651236240c0758213144e245c05682ab040902ee0f7804911b616cc0de85cf0ca219cc2f480bb02a5049e00b801d056a001c0248089010e265448581271336283c4ce4127856a07bc4ce85b3037a289c2e786510ce626642f480bb95fa049a045c06b0112005c00e82b5000e012448881a3010e26b401b8993144623cc0068447126226d42e68a27167626cc4d881bf074a023c1e68a5c8113005c00e82b51446239c4b1800d000e0124483808b060e02ec0b5892501d6058c4b983c1166e125c0f381f701120884059838b03b2102c5534163856a288c4738963001a021c4b6806b0302058c4b84181898607a20b5c00d056a))) (q (q (ReplayFast.packedGroup 6 0x1014149406d856a242c1fc827c804f009c00a806d002e0a2415a8007006e004c0378a3f003a01c409e89bb11aa0bc40d88035138901c643a83c1011a023a037c017051215f42e885cd00de244c4598233123101be2d980cb137605dc46a406d804e005415a8007006e004c4758017132a23140bb8009019615f448585d10466265c21f899a804f005404382b5000e00dc009802700da0ad41448a2704ca23e2036c00d056a001c01b85cd009601242b6857713ae279c11b8a27138a0b1448b404b801a012c00e808905910186030840c804f17344758087056a001c01b806d009223144cd8027121501b600e8087118a266c004813c806712f4019405581aa0622018c00b02f50056018899f002a015401a8031002601b403b898d131e264449481ef076201ba036c01500aa00d40188071134226944d3811d03de23240a48b3b01d60e941e940558062267c25e8031002a01544fe82f903ca150400d819d09b60e2c1cd818b02121544113852f07d6088c02b827106f20804317806d0bda03ec0eb81ed125d0156018801300aa262c03bc92d01fe0b9c1474055802a00c403b89a1002605ac4d18a0f005a0284146402d9676024c02a81e103ee016c14b802c80ef00c4038c0131315018600480028063005403080350062026c4d682e900e224c44d98287136101c604d89ad05d226cc4d88077119e2cec28d8079136601dc46780eb0a160ba4479800d027a00740388159147e2d3c36d4071922201a42d9817100e1026e0098992806300540308035013600c404f82e90b5608142cf89c48063005401a809f0b560ba44e28031071a167c0cf83a507aa079c52e88d50143002c05f82790c16064c001403191f600c44e2409f937204344dd409b802a018401a8013133607bc0de867302a501e600c8171162a01c62e48b0e80df06f41794061802a12f404f806113fa0be40f285410036067c0ce84db07160e6c0c581090aa2089c29783eb0446015c138820100da03ec4d7837916d618bc01188de80c3027c00a806f00c2077c4d6809b00f201c204dc9ad018e26ba030c06f013e12f400a816716ae05c4050809b0066018449f409b927a029447f406f813e005405a81d903be01bc0568079017603fc49a4079897a153c019805502e207e404d807902ca09d4297848305b502b605680ff126501be05c82e9018e02ec0cf801907aa079c4df859f074a29740c488d30396002c151806e818f12f4019805502e207dc02d8164817726fc01888f6817302ec0b8816500b607dc05c40bb93be079c05cc055136d02d604f84bd002a059c5ab8171014202b4174803301ba250401888de815b24cc47a80a5801a0a3a050c167002a004c04980a9026a087405683b901b5027e25e80150026027c4fe82f903ca150400d819d09b60e6c0c581090aa214bc02b827104020f1407d8996813f005400989951326027c0ec80a1125607b41d789df03a605dc0ba85e713a2169c1ab8269050a03340648ac705da0d4421880e9052a0cfa050c1df002602940b8816500b607dc05040a583b2004c4ef81e7014301544cb409f8026264c00a8167013e05c449581ed02da17442d6862d075e032407e8b46813f059c04980a9043e0874056829f132d024e0b4819d16ae2cec075805b016602e4275814303ee107405083a2806b12e417c81e50a82006c26d839b09a60422019c2e90a9e00cc0f380fb0a060e942848a53157900ce0b685d30b960e9432081b880630ba41c6800d0456008e01e800d0005005610c8023097227f417c81e5030a00c42a0801b00b6136c1cd839f006611cc5138561000a005412b80928063008c17c817f030a27f40f284b90432150400d819f00b6136c2df803308e6158403a809f04260ae402781630a5e09fc06f80348047008c04480b5133e008c10c801300ea068401880910b2a09d413380a5027203ec1f583a503820dec073855c816b008c04480230432004c05180750122165413380a58a3a02742d8818506be0c5a051c219141e153c0bc8bad066e0684048827501f62d2c1d280c68123016c13681a881130864032855300b605940b4817f051502062a9852300b6122a03ac4ab175a12742a9834906ba049a032c039175900c610c826f00ea03c40188164807308640d381a500b609ca011c9a30046019401c89ae80e324fc07f8061851e00344804039937e04344e04023804601944d78219002626fc1c68039051e24d403081e700de05045478201074a04cc469406f803a04045bd81b10c5e0bac539813b11a50196009899680c312f423083d500b6154425e81f7028a1b4c28180a1074603d4208852c8047004c1a689a300c2283c011899700720b144e040239222246448b802303a101860d68997135e24540d18041137e1b441c68039000618bc305823b14e500e6005800d11a6158c47b402392220e3448540138072044401180130416042c4c14029930e25fc4938909034606d2009c023002625f2011c023048a005c0d9802300520acc51f8245002e018400e820b15c2179c1ab813d00ca08bc46940658466002447a4029804600a400b81b300c207bc01182d7002e00a4032806f008a234a037c2330ba215f4004804511ed019648988d100ca23d2030c023016a2704022c20b021500a612280238052008c0778029008a02d401c81231676) (ReplayFast.packedGroup 6 0x3b4059810701ad005e0008af102e2085c1088183043a057c4838b5700020054473896d141200ac4b14015800225bc4ba88bf0232005445f896b12ea12f44ff89630046006c0148975097a27fc4b1802300360ddc00b8629027e2592014c96b097a27fc4b180230a9e22fc4b6801702f216bc4b2402387160e34018401b92ea0e9407d801712ca0ebc49281f701f2085400d896d00b62e9a00dc4bd141e153c07d81f7002e259407c89ff12c6118c17481fd025100564b58973002a0eb4019401592e625ac00a812314f2006c4b189650716030c17282e912da06142ae401592e625ac4b88029002a25b401c896300a6008c1bb838b0235008e4b986290cd62a5c0f3802314b900e64b880e30067005c4b24015805225c44b9896b002e00cc4b2896314e60e34314866b002a16c40c38509146e0632014c97112e625ac4928039002e00cc4b2896306960ca41c68028807325ac492897112e625b4285801712c207fc4b283c903e2038c3f3896301ca1462019cae9062616c41ef81868063006c4b8402b85e20082014cb330c520b9419b866b04bd009e0bf812480472d340698a1e802b0b94061400d82ba06ca003c49d0b2a024415481a88003004c000899d00620034000800701fe24ea003c0010046003401382b713a6288c003891b13920fe400e400d804601ac00089a9004e2cec011800113860a8447e89c9001a07bc09e828f003a24ec410804300d2246c4e3801502e22b1c18189bc800f0adc0038085077e044c0428b1d111d009e018800100262674013802300d600044d480230542000449d82250c26235c04c89c8804f009c011806b056e000400989d3147e26a44e182a1005227240f7802b133a0a844e48289027a0132015c023056e28fc4e9803d0542000401c8065036e00ac0b780f702e20cdc130823e805327f453d8029033a2e12013c033004e00c60008988804f008c02580b7004e00040268031123a247c45a82a1023a2482018c1a300820fe402a80310542236202ac2b7053a272a026c95912ba22ec150811d12bd012e01380230002012c53d8029082e0fea025c027004601ac000804b0542252c48783f91355012e10c80230002004c150804b00e22722025c1e30096241409e89208097068c02683f90196012c4e6404d91c622ec4ad809705d601ec015404b82e200aa013c04b0002246c46b8041004e26f2025c023056e288c0118043009600044c4802300d600044d4821900460004144891b11ae0bac15089c903de00ac0b88157012e23f2025c0011385010e15b8a7b146600a201ec1df01aa059a01ac041050500b617580208047008c4fe819f004627f40f282f902e200d4019800111fa2624006803d13e6032c49d891b00860124016814100ae094411a826f0402020a021c1c700aa03ac0ce84ea806b008c0f28b01002600044fe8199133a0a2417c88fd1312227444c88d7007a01f4082891b1386272404a855500c9008e00089b50066008c00089c7003205c45ab81d9033e26241c680ff1276270c53a817309562bd44de801713520ba44ef804d155d008e00089890002271c0198023000226d400088fd071a0004006803d1352005c03088d6804700044e38033000226d400088fd071a0004009800d007a008c14785710c5e182c1ab8a73058624ec1d282e5056206ba016c02d05c500ce0098001133900b60248181025a0fd2014c3970549009e0d1803080030444000401589560614153847a80030054000897e802b009c00a80010b9a29e40148983130e26140168089071a03144c040298b9a29e44848029008200b400585cd14f2004c4c18987003a2614031814b071a249c0628a1113020a6410c84ab04060174040851d00b6126c0bc85b1028609d430e4029802600a4016c017118500a600580430aee15c41ab80cb158e05c40b381d90c96279c0d58987130a1394584402780020054014802d12fa260c0198027006900ce4c082e9130a167c19483a5075a249c4c380fb03ea031a016c089130500a60008015005225f448489810346260c01682f9006a05c4019402d93020ba40098985071a0ca42cf8279124e0eb4461802d130d00ae2ae8253013900a60008015043225f44c18075012209ec13a80670b2a26140518337071a00a406082011185009e2a784bd13fa07942a0801b044e066c26d852f073e145402783f6802b0004009897a8003000400a802b004e0af448889b307f201e2015c001002a0ad4013809b005623cc4d98a3f001a04f400e402b802a0004488801700020054013804114f2026c15a88f31366233c4d889af034616cc04b811d08c217444d68599043212ac03f80810389009e2e680148003005400b80270056004c0258001057a1734036800b00dd000600b804b051217340378a1d00920074000813d127101be03782c5057d012e49588c5051e002407f88ea805700ac043804b0b9a01dc02180799422007203bc24b043201b4005857d155217440ec8167141605c40958b15003a000449c406d81fe22da025c02b002603fc495402b810e004c01582890b9a01b450e8049003a000402588dc80db092c10d857d155217440ec84508057021c49588eb00562312013c01500da009a037c9bb11aa246400580ce80db0af400b8a11003a004c03685cd00de01c60f7853a80df0ad446a89190016)) (q (ReplayFast.packedGroup 5 0xc000892512ea0054007800712d600244b285cd12e6040c00580108013000c0008925002a003c1d780130716008c4b1800d143e239c17280091441004e0018001124a00540078243050200464b18009001a239a003c001023100160008003002a003c4b0892502a201040ca800d16ae241c4b181d9057a075400285e705d604bc4e8826912e60a844b5400580022592001c003000225ba001c003000200440028015001e00f4054896103b200540078007002202bc00282290039000e00880050202001c00a800f0026044400080af12d6258c0448023120e000c543840d12c9004e0008974800700540078007002202bc05e88e710aa216400189068023001c002801500022d5c0ec8961003a258c0058228800f001c0098974800f0acc0088007141e004c0028015001e00744b5800d12e6239c004803b03d201144b24007802625ba001c015012e0bac2b88003022a008458d858f0c160c8c192833b003e0b0c1e8820914d500160028017000200540078975000e006c0cf801902fe013c09581810491006e003800112ea001400b8015001e054400d819b00b6013c0a1811f022e0fac20b83f3011625ac0578027005e080c01285950112099a013c00112ea005c00d805b0336013c0028143023e0fcc4b58015001e001c08b8417011602bc1f5815108aa12c401385950aa602245d6835f08f21054033851d02aa03ea013c007000225d400b801b00b6066c02780050286047c1f9896b002a003c08b8417011602bc1f58151004b265c0118230803700040a8800712ea001400b801502d205940b8817f009e07840398143023e045c1f5841707e602c4055896b0116006c258848b091a149c292805f014e018c0bc890712ce23dc0168996803700540078001015e0cd4017848d08ea11cc0aa83e8800f00145048001000e241c4ba811112d6005400d896d12c625cc01180bf0c0a274401f82d912c9006e0008007120e05044ba8005017a005400785cd141e0c642718975002a25b44b182f112de07ac2a780250dbd001e0008975022225ac0028015141225b44b180230069001600b8001002a003c00280370092011c483897512c2001c05481d903ca283c4738009041a063c00a80090ada16440018669012e03cc02c805112e225b42658972800f00044ba8005144e00044ba8005141e00540248047006e005c00388f71382006c0048011048a25ac0f48966800f00044ba8a0f000e12ac23080270102126c0d4841504f6064406f81c10b61006e00a800f015e265c4e0801512ea000c30a801b12d601ac56c82c712cd006e0018615002a00fc4b380230819005e00b813503be) (ReplayFast.packedGroup 0 0x2800112c2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18579 : (runProg 6 (evenMask 217) (s18579,get4 s18579 0) p18579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h73 h74 h82 h83 h85 h89 h101 h111 h114 h115 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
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
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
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
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s18579 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5966,(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R Z1412 u83 83) u89 89),(R u48 Z2350 48),Z3620⟩,⟨⟨(R Z326 u3 3),Z6574,(R Z326 u3 3),(R Z326 u3 3)⟩,(R u32 Z1627 32),(R u118 Z2774 118),Z3866⟩,⟨⟨Z634,(R Z7018 u55 55),Z634,Z634⟩,Z1848,(R Z3046 u115 115),Z4769⟩,⟨⟨(R u82 Z1029 82),(R (R (R Z7706 u37 37) u89 89) u101 101),(R u82 Z1029 82),(R u82 Z1029 82)⟩,Z2115,Z3328,Z5140⟩⟩,⟨⟨⟨(R Z164 u3 3),Z6076,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u96 Z1458 96),(R u112 Z2389 112),Z3680⟩,⟨⟨Z385,Z6630,Z385,Z385⟩,(R u96 Z1648 96),(R (R Z2839 u115 115) u117 117),Z3984⟩,⟨⟨Z679,(R Z7172 u61 61),Z679,Z679⟩,Z1924,Z3104,Z4870⟩,⟨⟨Z1148,(R (R Z7770 u37 37) u101 101),Z1148,Z1148⟩,(R u74 Z2182 74),Z3395,Z5186⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z6270,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,(R u32 Z1522 32),(R u48 Z2464 48),Z3760⟩,⟨⟨Z519,(R Z6816 u83 83),Z519,Z519⟩,(R (R Z1735 u33 33) u50 50),(R u113 Z2936 113),Z4172⟩,⟨⟨Z761,(R Z7392 u55 55),Z761,Z761⟩,(R Z2002 u55 55),(R u118 Z3189 118),Z4933⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z7813 u37 37) u55 55) u101 101),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2235,Z3454,Z5263⟩⟩,⟨⟨⟨Z281,(R Z6438 u83 83),Z281,Z281⟩,(R u32 Z1575 32),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z3832⟩,⟨⟨Z565,(R (R Z6938 u37 37) u101 101),Z565,Z565⟩,(R (R Z1815 u67 67) u115 115),(R Z2998 u114 114),Z4644⟩,⟨⟨(R u82 Z920 82),(R (R (R (R Z7580 u37 37) u83 83) u89 89) u101 101),(R u82 Z920 82),(R u82 Z920 82)⟩,(R u112 Z2064 112),(R u48 (R u32 Z3283 32) 48),Z5071⟩,⟨(R u82 (R u74 Z1350 74) 82),(R u112 Z2281 112),Z3522,Z5537⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6002,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u32 Z1430 32),(R u48 Z2361 48),Z3639⟩,⟨⟨Z334,(R (R Z6608 u37 37) u101 101),Z334,Z334⟩,(R u32 Z1632 32),(R u118 (R (R Z2781 u114 114) u117 117) 118),Z3875⟩,⟨⟨Z647,(R (R (R Z7120 u37 37) u89 89) u101 101),Z647,Z647⟩,Z1854,Z3052,Z4774⟩,⟨⟨(R Z1040 u83 83),(R (R (R (R Z7711 u37 37) u61 61) u89 89) u101 101),(R Z1040 u83 83),(R Z1040 u83 83)⟩,(R Z2135 u73 73),Z3337,Z5145⟩⟩,⟨⟨⟨Z186,Z6109,Z186,Z186⟩,(R u21 Z1474 21),(R u48 Z2404 48),Z3699⟩,⟨⟨Z405,(R Z6657 u55 55),Z405,Z405⟩,(R u96 Z1652 96),(R Z2866 u54 54),Z4056⟩,⟨⟨(R Z697 u10 10),Z7353,(R Z697 u10 10),(R Z697 u10 10)⟩,(R Z1950 u54 54),Z3138,Z4909⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R (R Z7775 u37 37) u61 61) u101 101),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,Z2200,Z3425,Z5213⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z6318 u37 37) u101 101),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1533 32),(R u48 Z2469 48),Z3764⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z6848 u37 37) u101 101),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R Z1759 u114 114),(R (R Z2967 u50 50) u57 57),Z4236⟩,⟨⟨(R Z773 u111 111),(R (R Z7453 u37 37) u101 101),(R Z773 u111 111),(R Z773 u111 111)⟩,(R (R Z2025 u101 101) u111 111),Z3211,Z5057⟩,⟨⟨(R u96 Z1241 96),(R (R (R Z7817 u37 37) u61 61) u101 101),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R Z2241 u111 111),Z3467,Z5267⟩⟩,⟨⟨⟨Z289,(R (R (R Z6502 u37 37) u89 89) u101 101),Z289,Z289⟩,(R u32 Z1581 32),Z2648,Z3849⟩,⟨⟨(R Z591 u10 10),(R (R (R Z6984 u37 37) u89 89) u101 101),(R Z591 u10 10),(R Z591 u10 10)⟩,Z1821,(R (R Z3021 u51 51) u57 57),Z4734⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R Z7603 u83 83),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,(R u112 Z2071 112),(R u112 (R u96 Z3309 96) 112),Z5091⟩,⟨Z1362,Z2292,Z3559,Z5712⟩⟩⟩,⟨⟨⟨⟨Z152,Z6022,Z152,Z152⟩,(R u96 Z1444 96),(R u112 Z2375 112),Z3647⟩,⟨⟨(R Z348 u67 67),(R (R Z6621 u37 37) u101 101),(R Z348 u67 67),(R Z348 u67 67)⟩,(R u32 Z1637 32),Z2821,Z3879⟩,⟨⟨Z658,(R (R Z7145 u37 37) u101 101),Z658,Z658⟩,Z1859,Z3080,Z4779⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),Z7739,(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,(R Z2162 u10 10),Z3372,Z5157⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z6138 u37 37) u101 101),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1508,(R u48 Z2410 48),Z3708⟩,⟨⟨(R u74 Z504 74),(R Z6730 u61 61),(R u74 Z504 74),(R u74 Z504 74)⟩,(R u96 Z1658 96),(R u118 Z2878 118),Z4116⟩,⟨⟨Z721,(R (R Z7370 u37 37) u101 101),Z721,Z721⟩,(R u118 Z1969 118),(R Z3155 u117 117),Z4913⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R (R Z7800 u37 37) u101 101),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,Z2205,Z3433,Z5247⟩⟩,⟨⟨⟨Z261,(R Z6413 u83 83),Z261,Z261⟩,(R u96 Z1547 96),(R u112 Z2479 112),Z3800⟩,⟨⟨Z545,(R (R Z6857 u37 37) u101 101),Z545,Z545⟩,Z1765,Z2984,Z4392⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z7464 u37 37) u55 55) u101 101),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2035 48),Z3250,Z5062⟩,⟨Z1255,(R u48 Z2255 48),Z3505,Z5298⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z6526 u89 89),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u96 Z1601 96),Z2671,Z3856⟩,⟨⟨Z616,Z7007,Z616,Z616⟩,Z1834,Z3028,Z4740⟩,⟨⟨Z989,(R (R (R Z7609 u37 37) u83 83) u101 101),Z989,Z989⟩,Z2083,Z3319,Z5110⟩,⟨Z1376,Z2328,Z3566,Z5743⟩⟩⟩,⟨⟨⟨⟨Z159,Z6066,Z159,Z159⟩,(R u96 Z1451 96),(R u112 Z2385 112),Z3656⟩,⟨⟨Z377,(R (R (R Z6625 u37 37) u61 61) u101 101),Z377,Z377⟩,(R u96 Z1644 96),(R (R Z2834 u115 115) u117 117),Z3884⟩,⟨⟨(R Z666 u73 73),(R (R Z7150 u37 37) u101 101),(R Z666 u73 73),(R Z666 u73 73)⟩,Z1867,Z3099,Z4843⟩,⟨⟨Z1095,(R (R Z7745 u37 37) u101 101),Z1095,Z1095⟩,(R u74 Z2177 74),Z3388,Z5178⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6242 u83 83),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1516 u85 85),(R u48 Z2458 48),Z3741⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R (R Z6785 u37 37) u101 101),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,Z1712,(R u113 Z2924 113),Z4152⟩,⟨⟨Z739,(R (R Z7375 u37 37) u101 101),Z739,Z739⟩,Z1984,(R (R Z3180 u54 54) u61 61),Z4923⟩,⟨⟨(R u32 Z1218 32),(R (R Z7805 u37 37) u101 101),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2225,Z3439,Z5259⟩⟩,⟨⟨⟨Z268,(R (R (R Z6419 u37 37) u83 83) u101 101),Z268,Z268⟩,(R u96 Z1558 96),(R u112 Z2484 112),Z3828⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z6883 u61 61),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z2993 u114 114),Z4564⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7478 u61 61),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2048 48),(R Z3261 u111 111),Z5067⟩,⟨Z1307,(R u112 Z2273 112),Z3510,Z5306⟩⟩,⟨⟨⟨Z309,(R Z6566 u61 61),Z309,Z309⟩,(R u96 Z1605 96),(R (R Z2675 u114 114) u115 115),Z3861⟩,⟨⟨Z627,(R (R Z7013 u37 37) u101 101),Z627,Z627⟩,Z1844,Z3035,Z4757⟩,⟨⟨Z1014,(R (R Z7632 u61 61) u83 83),Z1014,Z1014⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3324,Z5132⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z2344 u111 111),Z3616,Z5879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R Z5986 u89 89),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,(R u32 Z1419 32),(R u48 Z2351 48),Z3632⟩,⟨⟨Z328,(R (R Z6602 u37 37) u101 101),Z328,Z328⟩,(R u32 Z1628 32),(R u118 Z2775 118),Z3868⟩,⟨⟨Z638,(R (R Z7060 u37 37) u101 101),Z638,Z638⟩,Z1850,(R Z3047 u115 115),Z4770⟩,⟨⟨(R u82 Z1030 82),(R (R (R (R Z7708 u37 37) u55 55) u89 89) u101 101),(R u82 Z1030 82),(R u82 Z1030 82)⟩,(R Z2131 u73 73),Z3331,Z5141⟩⟩,⟨⟨⟨(R Z165 u3 3),Z6090,(R Z165 u3 3),(R Z165 u3 3)⟩,Z1466,(R u112 Z2390 112),Z3683⟩,⟨⟨Z391,Z6642,Z391,Z391⟩,(R u96 Z1649 96),Z2840,Z4028⟩,⟨⟨Z680,(R (R Z7299 u37 37) u101 101),Z680,Z680⟩,Z1937,Z3132,Z4904⟩,⟨⟨(R u21 Z1160 21),(R (R (R Z7772 u37 37) u55 55) u101 101),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2183,Z3397,Z5197⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R Z6289 u61 61),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,(R u32 Z1523 32),(R u48 Z2466 48),Z3761⟩,⟨⟨Z522,(R (R (R Z6831 u37 37) u89 89) u101 101),Z522,Z522⟩,(R (R Z1736 u33 33) u50 50),Z2946,Z4184⟩,⟨⟨Z762,(R (R (R Z7415 u37 37) u83 83) u101 101),Z762,Z762⟩,Z2009,Z3190,Z4934⟩,⟨⟨(R u96 Z1235 96),(R (R (R (R Z7814 u37 37) u55 55) u61 61) u101 101),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R Z2236 u111 111),Z3455,Z5264⟩⟩,⟨⟨⟨Z283,(R Z6442 u83 83),Z283,Z283⟩,(R u32 Z1576 32),Z2628,Z3842⟩,⟨⟨(R Z586 u10 10),(R Z6945 u61 61),(R Z586 u10 10),(R Z586 u10 10)⟩,(R (R Z1817 u67 67) u115 115),Z2999,Z4668⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R (R Z7589 u37 37) u83 83) u101 101),(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,(R u112 Z2065 112),(R u48 (R u32 Z3284 32) 48),Z5072⟩,⟨(R u82 Z1351 82),(R u112 Z2285 112),Z3524,Z5603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6006,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z1431 32),(R u48 Z2362 48),Z3641⟩,⟨⟨Z340,(R (R (R Z6614 u37 37) u55 55) u101 101),Z340,Z340⟩,(R u32 Z1633 32),(R u118 (R (R Z2782 u114 114) u117 117) 118),Z3876⟩,⟨⟨Z648,(R (R Z7129 u37 37) u101 101),Z648,Z648⟩,Z1856,Z3054,Z4775⟩,⟨⟨(R u21 Z1044 21),(R (R Z7733 u37 37) u101 101),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2136,Z3339,Z5146⟩⟩,⟨⟨⟨Z187,Z6129,Z187,Z187⟩,(R u21 Z1480 21),(R u48 Z2405 48),Z3703⟩,⟨⟨(R u74 Z497 74),Z6666,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u96 Z1653 96),(R u118 Z2867 118),Z4064⟩,⟨⟨(R u74 Z702 74),(R (R Z7354 u37 37) u101 101),(R u74 Z702 74),(R u74 Z702 74)⟩,(R u118 Z1962 118),Z3147,Z4910⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z7796 u61 61),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,Z2201,Z3427,Z5217⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),(R (R Z6319 u37 37) u101 101),(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,(R u32 Z1534 32),(R u48 Z2471 48),Z3793⟩,⟨⟨(R Z537 u3 3),Z6854,(R Z537 u3 3),(R Z537 u3 3)⟩,(R (R Z1761 u66 66) u114 114),(R (R Z2968 u50 50) u57 57),Z4308⟩,⟨⟨(R Z774 u111 111),(R Z7460 u61 61),(R Z774 u111 111),(R Z774 u111 111)⟩,(R Z2028 u111 111),(R (R Z3235 u55 55) u61 61),Z5058⟩,⟨⟨(R u96 Z1244 96),(R Z7842 u61 61),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2242,Z3498,Z5272⟩⟩,⟨⟨⟨Z293,(R (R (R Z6504 u37 37) u89 89) u101 101),Z293,Z293⟩,(R u32 Z1582 32),(R (R Z2649 u50 50) u51 51),Z3852⟩,⟨⟨(R u74 Z593 74),(R (R Z6993 u37 37) u101 101),(R u74 Z593 74),(R u74 Z593 74)⟩,Z1822,(R (R Z3023 u51 51) u57 57),Z4736⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z7605 u37 37) u83 83) u101 101),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u112 Z2073 112),(R u112 (R u96 Z3310 96) 112),Z5094⟩,⟨Z1371,Z2295,Z3560,Z5720⟩⟩⟩,⟨⟨⟨⟨Z154,(R Z6026 u61 61),Z154,Z154⟩,(R u96 Z1445 96),(R u112 Z2376 112),Z3649⟩,⟨⟨(R Z349 u67 67),(R (R Z6622 u37 37) u101 101),(R Z349 u67 67),(R Z349 u67 67)⟩,(R u32 Z1638 32),Z2822,Z3880⟩,⟨⟨Z659,(R (R Z7146 u37 37) u101 101),Z659,Z659⟩,Z1860,Z3081,Z4782⟩,⟨⟨(R u53 (R u21 Z1058 21) 53),(R (R Z7741 u37 37) u101 101),(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,(R u74 Z2169 74),Z3375,Z5160⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z6140 u37 37) u101 101),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R Z1513 u85 85) u89 89),(R u48 Z2411 48),Z3710⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R Z6740 u37 37) u101 101),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R u113 (R u65 Z1695 65) 113),(R u118 Z2879 118),Z4124⟩,⟨⟨Z735,(R (R Z7371 u37 37) u101 101),Z735,Z735⟩,(R u118 Z1970 118),(R Z3156 u117 117),Z4915⟩,⟨⟨(R u32 Z1206 32),(R (R Z7801 u37 37) u101 101),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2209,Z3434,Z5252⟩⟩,⟨⟨⟨Z262,(R Z6414 u83 83),Z262,Z262⟩,(R u96 Z1548 96),(R u112 Z2480 112),Z3823⟩,⟨⟨Z548,(R (R (R Z6859 u37 37) u55 55) u101 101),Z548,Z548⟩,Z1770,Z2985,Z4488⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7465 u37 37) u101 101),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2039 48),Z3252,Z5063⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u48 Z2260 48),Z3506,Z5303⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z6538 u37 37) u101 101),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u96 Z1602 96),Z2672,Z3857⟩,⟨⟨Z618,(R (R Z7009 u37 37) u101 101),Z618,Z618⟩,Z1837,Z3029,Z4742⟩,⟨⟨Z995,(R (R (R Z7610 u37 37) u83 83) u101 101),Z995,Z995⟩,Z2084,Z3320,Z5116⟩,⟨Z1380,Z2340,Z3613,Z5744⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R Z6070 u37 37) u101 101),Z160,Z160⟩,(R u96 Z1452 96),(R u112 Z2386 112),Z3658⟩,⟨⟨Z378,(R (R (R Z6626 u37 37) u61 61) u101 101),Z378,Z378⟩,(R u96 Z1645 96),(R (R Z2835 u115 115) u117 117),Z3885⟩,⟨⟨(R Z667 u73 73),(R (R (R Z7151 u37 37) u61 61) u101 101),(R Z667 u73 73),(R Z667 u73 73)⟩,Z1868,Z3100,Z4854⟩,⟨⟨(R u118 (R u82 Z1134 82) 118),(R (R Z7746 u37 37) u101 101),(R u118 (R u82 Z1134 82) 118),(R u118 (R u82 Z1134 82) 118)⟩,(R u74 Z2178 74),Z3392,Z5183⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6250 u89 89),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1519,(R u48 Z2460 48),Z3756⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R Z6792 u61 61),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,Z1723,(R u113 Z2927 113),Z4160⟩,⟨⟨Z740,(R (R (R Z7376 u37 37) u61 61) u101 101),Z740,Z740⟩,Z1995,(R Z3181 u61 61),Z4926⟩,⟨⟨(R u32 Z1219 32),(R (R Z7806 u37 37) u101 101),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2229,Z3443,Z5260⟩⟩,⟨⟨⟨Z270,(R (R (R Z6420 u37 37) u83 83) u101 101),Z270,Z270⟩,(R u96 Z1559 96),(R u112 Z2485 112),Z3829⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z6893 u37 37) u101 101),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1796,(R Z2994 u114 114),Z4580⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7485 u55 55) u61 61),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u48 Z2050 48),(R Z3262 u111 111),Z5068⟩,⟨(R Z1330 u10 10),(R u112 Z2274 112),Z3514,Z5368⟩⟩,⟨⟨⟨Z310,(R (R Z6569 u37 37) u101 101),Z310,Z310⟩,(R u96 Z1606 96),(R (R Z2676 u114 114) u115 115),Z3862⟩,⟨⟨Z628,(R (R Z7014 u37 37) u101 101),Z628,Z628⟩,Z1845,Z3037,Z4760⟩,⟨⟨(R Z1015 u18 18),(R (R (R Z7689 u37 37) u89 89) u101 101),(R Z1015 u18 18),(R Z1015 u18 18)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3325,Z5133⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R Z2345 u101 101) u111 111),Z3617,Z5943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5998 u37 37) u101 101),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u32 Z1424 32),(R u48 Z2352 48),Z3633⟩,⟨⟨Z329,(R (R Z6604 u37 37) u101 101),Z329,Z329⟩,(R u32 Z1629 32),(R u118 Z2776 118),Z3873⟩,⟨⟨(R Z639 u9 9),(R Z7081 u61 61),(R Z639 u9 9),(R Z639 u9 9)⟩,Z1852,(R Z3049 u115 115),Z4771⟩,⟨⟨(R u82 Z1031 82),(R (R (R Z7709 u37 37) u89 89) u101 101),(R u82 Z1031 82),(R u82 Z1031 82)⟩,(R Z2133 u73 73),Z3333,Z5143⟩⟩,⟨⟨⟨Z184,Z6094,Z184,Z184⟩,(R u21 Z1471 21),(R u48 Z2402 48),Z3684⟩,⟨⟨Z403,Z6646,Z403,Z403⟩,(R u96 Z1650 96),(R (R Z2864 u54 54) u55 55),Z4044⟩,⟨⟨(R Z694 u10 10),(R (R (R Z7324 u37 37) u83 83) u101 101),(R Z694 u10 10),(R Z694 u10 10)⟩,Z1942,Z3134,Z4906⟩,⟨⟨Z1184,(R (R Z7773 u37 37) u101 101),Z1184,Z1184⟩,Z2189,Z3399,Z5203⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6290 u61 61),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1531 32),(R u48 Z2467 48),Z3762⟩,⟨⟨Z531,(R (R Z6840 u37 37) u101 101),Z531,Z531⟩,(R (R Z1737 u33 33) u50 50),Z2959,Z4212⟩,⟨⟨Z767,(R (R (R Z7436 u37 37) u89 89) u101 101),Z767,Z767⟩,Z2022,(R u118 Z3202 118),Z4957⟩,⟨⟨(R u96 Z1236 96),(R (R Z7815 u37 37) u101 101),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R Z2237 u111 111),Z3456,Z5265⟩⟩,⟨⟨⟨Z287,(R (R Z6445 u61 61) u83 83),Z287,Z287⟩,(R u32 Z1578 32),Z2645,Z3847⟩,⟨⟨(R Z588 u10 10),(R Z6961 u83 83),(R Z588 u10 10),(R Z588 u10 10)⟩,Z1818,Z3009,Z4688⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R (R Z7597 u37 37) u83 83) u101 101),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,(R u112 Z2067 112),(R u112 (R u96 Z3300 96) 112),Z5077⟩,⟨(R u82 (R u74 Z1353 74) 82),(R u112 Z2286 112),Z3553,Z5658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6014 u55 55),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u32 Z1432 32),(R u48 Z2363 48),Z3642⟩,⟨⟨Z341,(R (R (R Z6616 u37 37) u55 55) u101 101),Z341,Z341⟩,(R u32 Z1634 32),(R u118 (R (R Z2783 u114 114) u117 117) 118),Z3877⟩,⟨⟨Z652,(R (R Z7137 u37 37) u101 101),Z652,Z652⟩,Z1857,Z3077,Z4777⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),Z7735,(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,Z2144,Z3351,Z5147⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6133,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u21 Z1483 21),(R u48 Z2406 48),Z3704⟩,⟨⟨(R u74 Z498 74),(R Z6718 u83 83),(R u74 Z498 74),(R u74 Z498 74)⟩,(R u96 Z1655 96),(R u118 Z2870 118),Z4068⟩,⟨⟨(R u74 Z704 74),(R (R Z7362 u37 37) u101 101),(R u74 Z704 74),(R u74 Z704 74)⟩,(R u118 Z1966 118),(R Z3152 u117 117),Z4911⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R (R Z7797 u37 37) u101 101),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,Z2203,Z3428,Z5224⟩⟩,⟨⟨⟨Z247,(R (R Z6406 u83 83) u89 89),Z247,Z247⟩,(R u32 Z1535 32),(R u112 Z2477 112),Z3794⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6855 u61 61),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R (R Z1762 u66 66) u114 114),(R (R Z2970 u50 50) u57 57),Z4348⟩,⟨⟨(R Z775 u111 111),(R (R Z7461 u37 37) u101 101),(R Z775 u111 111),(R Z775 u111 111)⟩,(R (R Z2029 u101 101) u111 111),(R Z3236 u55 55),Z5059⟩,⟨⟨(R u96 Z1245 96),(R (R Z7851 u55 55) u61 61),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2249 48),Z3500,Z5280⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z6506 u89 89),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u96 Z1599 96),(R (R Z2651 u50 50) u51 51),Z3854⟩,⟨⟨(R u74 Z594 74),(R Z7000 u61 61),(R u74 Z594 74),(R u74 Z594 74)⟩,Z1826,(R (R Z3025 u51 51) u57 57),Z4737⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z7606 u37 37) u83 83) u101 101),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u112 Z2074 112),Z3317,Z5097⟩,⟨Z1374,Z2302,Z3561,Z5727⟩⟩⟩,⟨⟨⟨⟨Z156,(R Z6050 u83 83),Z156,Z156⟩,(R u96 Z1446 96),(R u112 Z2377 112),Z3651⟩,⟨⟨(R Z352 u67 67),(R (R Z6623 u37 37) u101 101),(R Z352 u67 67),(R Z352 u67 67)⟩,(R u32 Z1639 32),Z2823,Z3881⟩,⟨⟨Z660,(R (R (R Z7148 u37 37) u55 55) u101 101),Z660,Z660⟩,Z1865,Z3082,Z4805⟩,⟨⟨(R u53 (R u21 Z1062 21) 53),(R (R Z7742 u37 37) u101 101),(R u53 (R u21 Z1062 21) 53),(R u53 (R u21 Z1062 21) 53)⟩,(R u74 Z2171 74),Z3384,Z5167⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6145,(R Z192 u67 67),(R Z192 u67 67)⟩,(R (R Z1514 u85 85) u89 89),(R u48 Z2456 48),Z3733⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z6747 u61 61),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,(R u113 (R u65 Z1701 65) 113),Z2891,Z4132⟩,⟨⟨Z736,(R (R (R Z7373 u37 37) u55 55) u101 101),Z736,Z736⟩,(R Z1972 u101 101),(R Z3157 u117 117),Z4916⟩,⟨⟨(R u32 Z1209 32),(R (R (R Z7802 u37 37) u61 61) u101 101),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2223,Z3436,Z5253⟩⟩,⟨⟨⟨Z263,(R (R (R Z6417 u37 37) u83 83) u101 101),Z263,Z263⟩,(R u96 Z1556 96),(R u112 Z2481 112),Z3826⟩,⟨⟨Z557,(R (R Z6861 u37 37) u101 101),Z557,Z557⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z2988,Z4492⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7466 u37 37) u101 101),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2045 48),Z3255,Z5064⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u48 Z2261 48),Z3508,Z5304⟩⟩,⟨⟨⟨Z300,(R (R Z6540 u37 37) u101 101),Z300,Z300⟩,(R u96 Z1603 96),Z2673,Z3859⟩,⟨⟨Z621,(R (R Z7010 u37 37) u101 101),Z621,Z621⟩,Z1838,Z3031,Z4745⟩,⟨⟨Z998,(R (R (R (R Z7611 u37 37) u61 61) u83 83) u101 101),Z998,Z998⟩,(R (R Z2105 u9 9) u33 33),Z3321,Z5122⟩,⟨Z1396,(R (R Z2342 u101 101) u111 111),Z3614,Z5745⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z6072 u37 37) u101 101),Z161,Z161⟩,(R u96 Z1456 96),(R u112 Z2387 112),Z3672⟩,⟨⟨Z379,(R (R (R Z6627 u37 37) u61 61) u101 101),Z379,Z379⟩,(R u96 Z1646 96),(R (R Z2836 u115 115) u117 117),Z3886⟩,⟨⟨(R Z669 u73 73),(R Z7162 u61 61),(R Z669 u73 73),(R Z669 u73 73)⟩,Z1869,Z3101,Z4863⟩,⟨⟨(R u118 (R u82 Z1139 82) 118),(R (R (R Z7747 u37 37) u61 61) u101 101),(R u118 (R u82 Z1139 82) 118),(R u118 (R u82 Z1139 82) 118)⟩,(R u74 Z2180 74),Z3393,Z5184⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R (R Z6262 u37 37) u101 101),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,(R u32 Z1520 32),(R u48 Z2461 48),Z3758⟩,⟨⟨Z512,(R Z6808 u83 83),Z512,Z512⟩,Z1727,(R u113 Z2930 113),Z4164⟩,⟨⟨Z747,Z7377,Z747,Z747⟩,(R Z1999 u37 37),(R (R Z3182 u54 54) u61 61),Z4927⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7807 u37 37) u61 61) u101 101),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2230,Z3445,Z5261⟩⟩,⟨⟨⟨Z275,(R Z6422 u83 83),Z275,Z275⟩,(R u96 Z1560 96),(R u112 (R Z2487 u111 111) 112),Z3830⟩,⟨⟨(R Z563 u67 67),(R (R Z6924 u37 37) u101 101),(R Z563 u67 67),(R Z563 u67 67)⟩,(R Z1812 u115 115),(R Z2996 u114 114),Z4584⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7487 u61 61),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2058 112),(R u48 (R u32 Z3274 32) 48),Z5069⟩,⟨(R (R Z1333 u10 10) u18 18),(R u112 Z2279 112),Z3515,Z5459⟩⟩,⟨⟨⟨(R Z321 u3 3),(R (R Z6570 u37 37) u101 101),(R Z321 u3 3),(R Z321 u3 3)⟩,(R u96 Z1607 96),(R (R Z2677 u114 114) u115 115),Z3863⟩,⟨⟨Z632,(R (R (R Z7015 u37 37) u61 61) u101 101),Z632,Z632⟩,Z1846,Z3041,Z4762⟩,⟨⟨(R u82 Z1027 82),(R (R (R Z7697 u37 37) u89 89) u101 101),(R u82 Z1027 82),(R u82 Z1027 82)⟩,Z2110,Z3326,Z5138⟩,⟨(R Z1409 u89 89),Z2348,Z3618,(R Z5951 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R Z6000 u37 37) u101 101),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,(R u32 Z1425 32),(R u48 Z2360 48),Z3637⟩,⟨⟨Z330,(R (R Z6606 u37 37) u101 101),Z330,Z330⟩,(R u32 Z1630 32),(R u118 Z2780 118),Z3874⟩,⟨⟨Z646,(R (R (R Z7099 u37 37) u83 83) u101 101),Z646,Z646⟩,Z1853,(R Z3051 u115 115),Z4773⟩,⟨⟨Z1035,(R (R (R Z7710 u37 37) u89 89) u101 101),Z1035,Z1035⟩,(R Z2134 u73 73),Z3335,Z5144⟩⟩,⟨⟨⟨Z185,Z6105,Z185,Z185⟩,Z1472,(R u48 Z2403 48),Z3697⟩,⟨⟨Z404,(R Z6650 u61 61),Z404,Z404⟩,(R u96 Z1651 96),(R Z2865 u55 55),Z4052⟩,⟨⟨Z695,(R (R (R Z7345 u37 37) u89 89) u101 101),Z695,Z695⟩,(R (R Z1948 u37 37) u54 54),Z3137,Z4907⟩,⟨⟨Z1194,(R (R Z7774 u37 37) u101 101),Z1194,Z1194⟩,Z2191,Z3424,Z5211⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6317 u37 37) u101 101),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1532 32),(R u48 Z2468 48),Z3763⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z6847 u61 61),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,Z1749,Z2965,Z4216⟩,⟨⟨(R Z772 u111 111),(R (R Z7445 u37 37) u101 101),(R Z772 u111 111),(R Z772 u111 111)⟩,(R (R Z2024 u101 101) u111 111),Z3207,Z5007⟩,⟨⟨(R u96 Z1238 96),(R (R (R Z7816 u37 37) u61 61) u101 101),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R Z2238 u111 111),Z3465,Z5266⟩⟩,⟨⟨⟨Z288,(R Z6498 u89 89),Z288,Z288⟩,(R u32 Z1580 32),Z2647,Z3848⟩,⟨⟨Z590,(R (R (R Z6963 u37 37) u83 83) u101 101),Z590,Z590⟩,Z1820,(R (R Z3020 u51 51) u57 57),Z4733⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R Z7601 u55 55) u83 83),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,(R u112 Z2070 112),(R u112 (R u96 Z3306 96) 112),Z5083⟩,⟨Z1360,(R u112 Z2287 112),Z3555,Z5695⟩⟩⟩,⟨⟨⟨⟨Z141,Z6018,Z141,Z141⟩,(R u96 Z1440 96),(R u48 Z2364 48),Z3644⟩,⟨⟨(R Z347 u67 67),(R (R Z6620 u37 37) u101 101),(R Z347 u67 67),(R Z347 u67 67)⟩,(R u32 Z1636 32),(R u118 (R (R Z2785 u114 114) u117 117) 118),Z3878⟩,⟨⟨Z653,(R Z7144 u61 61),Z653,Z653⟩,Z1858,Z3078,Z4778⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),Z7738,(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,(R Z2159 u10 10),Z3352,Z5152⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z6137 u37 37) u101 101),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1502,(R u48 Z2407 48),Z3706⟩,⟨⟨(R u74 Z501 74),(R (R Z6723 u37 37) u101 101),(R u74 Z501 74),(R u74 Z501 74)⟩,(R u96 Z1656 96),Z2873,Z4080⟩,⟨⟨Z706,(R Z7366 u55 55),Z706,Z706⟩,(R u118 Z1967 118),(R Z3153 u117 117),Z4912⟩,⟨⟨(R Z1198 u85 85),(R (R (R Z7799 u37 37) u55 55) u101 101),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2204,Z3432,Z5242⟩⟩,⟨⟨⟨Z258,(R Z6409 u83 83),Z258,Z258⟩,(R u96 Z1546 96),(R u112 Z2478 112),Z3799⟩,⟨⟨Z544,(R (R Z6856 u37 37) u101 101),Z544,Z544⟩,(R (R Z1763 u66 66) u114 114),(R (R Z2971 u50 50) u57 57),Z4364⟩,⟨⟨Z777,(R (R Z7462 u37 37) u101 101),Z777,Z777⟩,(R u48 Z2032 48),Z3248,Z5061⟩,⟨(R u96 Z1247 96),(R u48 Z2253 48),Z3503,Z5293⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z6510 u89 89),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u96 Z1600 96),(R (R Z2652 u50 50) u51 51),Z3855⟩,⟨⟨(R u74 Z595 74),(R (R Z7001 u37 37) u101 101),(R u74 Z595 74),(R u74 Z595 74)⟩,Z1828,Z3026,Z4739⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R (R Z7608 u37 37) u55 55) u83 83) u101 101),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u112 Z2076 112),Z3318,Z5100⟩,⟨Z1375,(R (R Z2319 u37 37) u61 61),Z3564,Z5733⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6058 u89 89),Z158,Z158⟩,(R u96 Z1450 96),(R u112 Z2378 112),Z3654⟩,⟨⟨Z354,(R (R Z6624 u37 37) u101 101),Z354,Z354⟩,(R u32 Z1642 32),Z2833,Z3883⟩,⟨⟨(R Z665 u73 73),(R (R Z7149 u37 37) u101 101),(R Z665 u73 73),(R Z665 u73 73)⟩,Z1866,Z3092,Z4807⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R (R (R Z7744 u37 37) u55 55) u101 101),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,(R u74 Z2172 74),Z3385,Z5173⟩⟩,⟨⟨⟨Z194,(R Z6153 u55 55),Z194,Z194⟩,(R Z1515 u89 89),(R u48 Z2457 48),Z3735⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R (R Z6771 u37 37) u101 101),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R u113 (R u65 Z1705 65) 113),(R u113 Z2921 113),Z4148⟩,⟨⟨Z737,(R (R Z7374 u37 37) u101 101),Z737,Z737⟩,Z1977,(R (R Z3179 u54 54) u61 61),Z4922⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7804 u37 37) u55 55) u101 101),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2224,Z3437,Z5258⟩⟩,⟨⟨⟨Z267,(R (R (R Z6418 u37 37) u83 83) u101 101),Z267,Z267⟩,(R u96 Z1557 96),(R u112 Z2483 112),Z3827⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R (R Z6862 u37 37) u61 61) u101 101),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z2991,Z4536⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R Z7467 u37 37) u61 61) u101 101),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2047 48),(R Z3260 u111 111),Z5065⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u112 Z2269 112),Z3509,Z5305⟩⟩,⟨⟨⟨Z308,Z6542,Z308,Z308⟩,(R u96 Z1604 96),Z2674,Z3860⟩,⟨⟨Z622,(R (R (R Z7012 u37 37) u55 55) u101 101),Z622,Z622⟩,Z1843,Z3032,Z4751⟩,⟨⟨Z999,(R Z7630 u83 83),Z999,Z999⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3323,Z5127⟩,⟨Z1405,(R (R Z2343 u101 101) u111 111),Z3615,Z5746⟩⟩⟩,⟨⟨⟨⟨(R Z163 u3 3),Z6074,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u96 Z1457 96),(R u112 Z2388 112),Z3675⟩,⟨⟨Z380,(R (R (R Z6628 u37 37) u61 61) u101 101),Z380,Z380⟩,(R u96 Z1647 96),(R Z2837 u117 117),Z3976⟩,⟨⟨(R Z670 u73 73),(R Z7171 u61 61),(R Z670 u73 73),(R Z670 u73 73)⟩,Z1870,Z3103,Z4868⟩,⟨⟨(R u118 (R u82 Z1140 82) 118),(R (R Z7769 u37 37) u101 101),(R u118 (R u82 Z1140 82) 118),(R u118 (R u82 Z1140 82) 118)⟩,(R u74 Z2181 74),Z3394,Z5185⟩⟩,⟨⟨⟨(R u1 Z205 1),Z6266,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1521 32),(R u48 Z2462 48),Z3759⟩,⟨⟨Z518,(R (R (R Z6810 u37 37) u83 83) u101 101),Z518,Z518⟩,(R (R Z1733 u33 33) u50 50),(R u113 Z2933 113),Z4168⟩,⟨⟨Z749,(R Z7379 u55 55),Z749,Z749⟩,(R (R Z2001 u37 37) u55 55),(R Z3184 u54 54),Z4932⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z7812 u37 37) u55 55) u101 101),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2231,Z3452,Z5262⟩⟩,⟨⟨⟨Z276,(R Z6426 u83 83),Z276,Z276⟩,(R u96 Z1561 96),(R u113 Z2518 113),Z3831⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z6928 u55 55),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R (R Z1814 u67 67) u115 115),(R Z2997 u114 114),Z4588⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7488 u61 61),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2061 112),(R u48 (R u32 Z3280 32) 48),Z5070⟩,⟨(R u82 (R u74 Z1347 74) 82),(R u112 Z2280 112),Z3519,Z5473⟩⟩,⟨⟨⟨(R Z323 u3 3),(R (R Z6572 u37 37) u101 101),(R Z323 u3 3),(R Z323 u3 3)⟩,(R u96 Z1608 96),(R (R Z2678 u114 114) u115 115),Z3864⟩,⟨⟨Z633,Z7016,Z633,Z633⟩,Z1847,Z3044,Z4763⟩,⟨⟨(R u82 Z1028 82),(R (R (R Z7705 u37 37) u89 89) u101 101),(R u82 Z1028 82),(R u82 Z1028 82)⟩,Z2112,Z3327,Z5139⟩,⟨(R (R Z1410 u83 83) u89 89),(R u48 Z2349 48),Z3619,Z5954⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18579 ok18579)
