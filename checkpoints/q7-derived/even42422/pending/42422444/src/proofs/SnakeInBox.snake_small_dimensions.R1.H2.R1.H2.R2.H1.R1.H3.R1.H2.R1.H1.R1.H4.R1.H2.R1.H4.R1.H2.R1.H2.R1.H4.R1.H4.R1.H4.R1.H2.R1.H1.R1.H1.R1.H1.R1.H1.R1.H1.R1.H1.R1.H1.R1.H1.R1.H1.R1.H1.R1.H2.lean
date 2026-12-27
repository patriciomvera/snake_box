import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s37195 : Store4 := (node (node (node (node (node (node (lf 141841429446666) (lf 900809545336029200) (lf 108856349081636) (lf 141841429446666)) (node (lf 4094058533) (lf 783709903281045528) (lf 4094058533) (lf 4094058533)) (node (lf 135804653068487) (lf 270356) (lf 135804653068487) (lf 135804653068487)) (node (lf 13946297033705294348346) (lf 8781343811501069385742) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 43433863553039) (lf 112161125400606) (lf 16509747238) (lf 43433863553039)) (node (lf 1024061) (lf 9371729708147047514152) (lf 1024061) (lf 1024061)) (node (lf 8523604059) (lf 108856349327393) (lf 8523604059) (lf 8523604059)) (node (lf 3285391) (lf 82468875190292) (lf 3285391) (lf 3285391))) (node (node (lf 7969822190145161576584) (lf 954870335063883822) (lf 137452510462026) (lf 7969822190145161576584)) (node (lf 47834058006599) (lf 8043744281021662281772) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742795) (lf 675614713312362504) (lf 7315742795) (lf 7315742795)) (node (lf 3309875) (lf 137447141310484) (lf 3309875) (lf 3309875))) (node (node (lf 57727112241161) (lf 117660831105102) (lf 8707773038774536716358) (lf 57727112241161)) (node (lf 130306155323533) (lf 1080973869248528456) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121131093) (lf 639588115450806284) (lf 8121131093) (lf 8121131093)) (node (lf 3514795) (lf 1044917583901917206) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188989886728962057) (lf 774708756306296856) (lf 16778215460) (lf 1188989886728962057)) (node (lf 65424633258023) (lf 9371864807339775852568) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901717) (lf 141297310793750) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658419804) (lf 1044913185855160334) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 82209907429036952849055752) (lf 819747502097350696) (lf 1062958370958917670) (lf 82209907429036952849055752)) (node (lf 4228309039) (lf 8043699242826365239336) (lf 4228309039) (lf 4228309039)) (node (lf 761937) (lf 1157562556476244038) (lf 761937) (lf 761937)) (node (lf 3326221) (lf 1107970178647539732) (lf 3326221) (lf 3326221))) (node (node (lf 102265051635858) (lf 963877534855512118) (lf 134156391448686) (lf 102265051635858)) (node (lf 99135754527527676485877768) (lf 1116988373153202222) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132507057627309) (lf 74771354386440) (lf 132507057627309) (lf 132507057627309)) (node (lf 3547567) (lf 1099009158747635732) (lf 3547567) (lf 3547567))) (node (node (lf 26941055082509) (lf 1144030864524427348) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465229) (lf 9372062994310682837068) (lf 5436465229) (lf 5436465229)) (node (lf 69826975031351) (lf 9395535884) (lf 69826975031351) (lf 69826975031351)) (node (lf 3408241) (lf 9076843001849941131286) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1812062219) (lf 1116982327987077144) (lf 135247849619492) (lf 1812062219)) (node (lf 466985) (lf 9371729701549977747484) (lf 466985) (lf 466985)) (node (lf 67626206978131) (lf 141302814277668) (lf 67626206978131) (lf 67626206978131)) (node (lf 115457138711704186097745982) (lf 78070828908558) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10335994003) (lf 1116985077504344104) (lf 13288128562) (lf 10335994003)) (node (lf 499745) (lf 9297942734051098345516) (lf 499745) (lf 499745)) (node (lf 1990885) (lf 5534653800828964536328) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 111055640772628) (lf 3490073) (lf 3490073))) (node (node (lf 17044242358287) (lf 981891933633462330) (lf 111056177938482) (lf 17044242358287)) (node (lf 58829174317131) (lf 7527172402059630149686) (lf 58829174317131) (lf 58829174317131)) (node (lf 140203907735727) (lf 1107960283042988040) (lf 140203907735727) (lf 140203907735727)) (node (lf 3539273) (lf 1062931982679572502) (lf 3539273) (lf 3539273))) (node (node (lf 131404458745999) (lf 1144050655733727352) (lf 131404458745999) (lf 131404458745999)) (node (lf 1080978823225868432) (lf 141303619682337) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1144050661371592886) (lf 134149814779916) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 3473785) (lf 1071941381091803162) (lf 3473785) (lf 3473785)))) (node (node (node (lf 95118293082253) (lf 981874339434151964) (lf 1062977062656868388) (lf 95118293082253)) (node (lf 67623924949019) (lf 8043735265026314502172) (lf 67623924949019) (lf 67623924949019)) (node (lf 137453853434010) (lf 17248632906) (lf 137453853434010) (lf 137453853434010)) (node (lf 2105473) (lf 8781559984283183562766) (lf 2105473) (lf 2105473))) (node (node (lf 117657945956498) (lf 963864889196724268) (lf 16509747268) (lf 117657945956498)) (node (lf 2105521) (lf 918828887218683948) (lf 2105521) (lf 2105521)) (node (lf 1621361844068098088) (lf 8559928836122088685576) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3195173) (lf 4563812372) (lf 3195173) (lf 3195173))) (node (node (lf 303139) (lf 1135017068199903304) (lf 1099009158747635762) (lf 303139)) (node (lf 1679437) (lf 9372062982216054931510) (lf 1679437) (lf 1679437)) (node (lf 132507191877809) (lf 1071931485487251464) (lf 132507191877809) (lf 132507191877809)) (node (lf 3342675) (lf 130851950936086) (lf 3342675) (lf 3342675))) (node (node (lf 7583703081) (lf 9371648634557661675544) (lf 7583703081) (lf 7583703081)) (node (lf 16376332501) (lf 141296773922830) (lf 16376332501) (lf 16376332501)) (node (lf 136905641107641) (lf 1071934784021889038) (lf 136905641107641) (lf 136905641107641)) (node (lf 3441023) (lf 1098962979258777626) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335443) (lf 954852740864573456) (lf 134148203528228) (lf 1335443)) (node (lf 7852154917) (lf 8043600154838469885976) (lf 7852154917) (lf 7852154917)) (node (lf 1108007568621101254) (lf 17247387668) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204713140411) (lf 78069889269774) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 43433863667727) (lf 117658683621406) (lf 111055640870950) (lf 43433863667727)) (node (lf 12685107373) (lf 9371765736944066543656) (lf 12685107373) (lf 12685107373)) (node (lf 6376054815) (lf 5503483937) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 1098960780235292692) (lf 3350935) (lf 3350935))) (node (node (lf 50029859676187) (lf 1080959579020197934) (lf 16375513170) (lf 50029859676187)) (node (lf 117661167575234) (lf 819750794927980590) (lf 117661167575234) (lf 117661167575234)) (node (lf 1941613) (lf 675614715459846152) (lf 1941613) (lf 1941613)) (node (lf 3359031) (lf 1044946171204288532) (lf 3359031) (lf 3359031))) (node (node (lf 89462576903014139050622984) (lf 138549404860494) (lf 1107994367903809606) (lf 89462576903014139050622984)) (node (lf 129756131049612) (lf 9372081006510169096264) (lf 129756131049612) (lf 129756131049612)) (node (lf 139104933028069) (lf 8559928838321111941132) (lf 139104933028069) (lf 139104933028069)) (node (lf 3228003) (lf 7453376400973216923670) (lf 3228003) (lf 3228003)))) (node (node (node (lf 92919001391241) (lf 878301993096364056) (lf 5503336484) (lf 92919001391241)) (node (lf 93696104730989123407757334) (lf 6346436651858344083484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901657) (lf 891797397272313882) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245805) (lf 108861181181966) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 97316511015049) (lf 900812295390167080) (lf 111056177938470) (lf 97316511015049)) (node (lf 8523341871) (lf 1116985074618318888) (lf 8523341871) (lf 8523341871)) (node (lf 1827033) (lf 1157559258209747018) (lf 1827033) (lf 1827033)) (node (lf 3440913) (lf 3355738132) (lf 3440913) (lf 3440913))) (node (node (lf 119859250946194) (lf 1116992774085738550) (lf 108856349327410) (lf 119859250946194)) (node (lf 128107668906183) (lf 9371900848231422787630) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080994217999302828) (lf 1071931485487136776) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3260741) (lf 693636808537489430) (lf 3260741) (lf 3260741))) (node (node (lf 130304007577741) (lf 1135024764781297750) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436448841) (lf 1144050653250650190) (lf 5436448841) (lf 5436448841)) (node (lf 140204444672243) (lf 1071933684510392332) (lf 140204444672243) (lf 140204444672243)) (node (lf 3506545) (lf 9224480004834669281302) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1155085) (lf 756694358065217564) (lf 1107994367903711268) (lf 1155085)) (node (lf 8120639529) (lf 7822239228152575868956) (lf 8120639529) (lf 8120639529)) (node (lf 52232909905995) (lf 1318950) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204578889919) (lf 909805195021025294) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 5704491029) (lf 783720904101576748) (lf 15838576690) (lf 5704491029)) (node (lf 1564857) (lf 7822239236948668891180) (lf 1564857) (lf 1564857)) (node (lf 1990819) (lf 8559919828922833928200) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 135247849373716) (lf 3375389) (lf 3375389))) (node (node (lf 86440483642843358226989070) (lf 1144016570873266234) (lf 1098989367538040882) (lf 86440483642843358226989070)) (node (lf 58829040082955) (lf 9371846809433940754486) (lf 58829040082955) (lf 58829040082955)) (node (lf 139654084812974) (lf 111059801817096) (lf 139654084812974) (lf 139654084812974)) (node (lf 3293515) (lf 10066640918) (lf 3293515) (lf 3293515))) (node (node (lf 1071961176731410574) (lf 6420151563962208682000) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1522266157712302146) (lf 141296371646472) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 113643749955258445950943288) (lf 1107962482066341900) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 3219847) (lf 10335322138) (lf 3219847) (lf 3219847)))) (node (node (node (lf 112710479093893) (lf 1134996726765027356) (lf 1099008059235991588) (lf 112710479093893)) (node (lf 138001528610971) (lf 900819985864507422) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241869901) (lf 17248911468) (lf 6241869901) (lf 6241869901)) (node (lf 1056881) (lf 9003056021156922195982) (lf 1056881) (lf 1056881))) (node (node (lf 13745439023113) (lf 1080958479508570156) (lf 127556637229126) (lf 13745439023113)) (node (lf 565315) (lf 8855355984270085161004) (lf 565315) (lf 565315)) (node (lf 128108474212521) (lf 675614712372822024) (lf 128108474212521) (lf 128108474212521)) (node (lf 3211559) (lf 127550328553492) (lf 3211559) (lf 3211559))) (node (node (lf 1315075283132653602) (lf 954875282128011340) (lf 1062958370958917700) (lf 1315075283132653602)) (node (lf 42336231399437) (lf 7896125300132025040954) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789224625) (lf 74772294172680) (lf 132506789224625) (lf 132506789224625)) (node (lf 3473751) (lf 82467935895574) (lf 3473751) (lf 3473751))) (node (node (lf 11879702673) (lf 6715371531134182948888) (lf 11879702673) (lf 11879702673)) (node (lf 16376332501) (lf 78073983025166) (lf 16376332501) (lf 16376332501)) (node (lf 9445854497302812229816) (lf 675618011981463566) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 95668450910254) (lf 84667898822682) (lf 95668450910254) (lf 95668450910254))))) (node (node (node (node (lf 9396355205) (lf 981874338628845584) (lf 13288128548) (lf 9396355205)) (node (lf 11363464596172407341076) (lf 9371783742546483036184) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 9076798002144061472918) (lf 5503197204) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204578660539) (lf 1071934784022020110) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1179791) (lf 131952334995486) (lf 111055641018406) (lf 1179791)) (node (lf 16980091053) (lf 900812289685913640) (lf 16980091053) (lf 16980091053)) (node (lf 14967070935) (lf 141303082745924) (lf 14967070935) (lf 14967070935)) (node (lf 3514795) (lf 84664945688596) (lf 3514795) (lf 3514795))) (node (node (lf 50031738740763) (lf 837769597188259894) (lf 130857453863016) (lf 50031738740763)) (node (lf 48933166964805) (lf 9371783754641110941742) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129722466349) (lf 8781325793804024987656) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506491) (lf 129749620506644) (lf 3506491) (lf 3506491))) (node (node (lf 128104984289417) (lf 981901277938794580) (lf 9003083073541012045894) (lf 128104984289417)) (node (lf 43435743043599) (lf 8043735291414593568844) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135043461982863572) (lf 76968230027276) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3178857) (lf 9076689879462610255894) (lf 3178857) (lf 3178857)))) (node (node (node (lf 756688309946753156) (lf 900827138058944536) (lf 134148203626532) (lf 756688309946753156)) (node (lf 135252682408119) (lf 7895963154052764991516) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564384921) (lf 1318948) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345131196) (lf 129751902421006) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 114908697043081) (lf 92369916117032) (lf 135247849734182) (lf 114908697043081)) (node (lf 17114325179) (lf 9371900844932887904296) (lf 17114325179) (lf 17114325179)) (node (lf 1777873) (lf 141304022384722) (lf 1777873) (lf 1777873)) (node (lf 3211543) (lf 127550328438804) (lf 3211543) (lf 3211543))) (node (node (lf 85837127663781805736280084) (lf 900822190994817082) (lf 129749620391986) (lf 85837127663781805736280084)) (node (lf 1044953874766045382) (lf 9298239972726016966702) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 69826572574827) (lf 74770146443272) (lf 69826572574827) (lf 69826572574827)) (node (lf 3211591) (lf 82465922514966) (lf 3211591) (lf 3211591))) (node (node (lf 129754184654988) (lf 1135026963804553306) (lf 129754184654988) (lf 129754184654988)) (node (lf 5436416017) (lf 9372081014206750490710) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672183) (lf 1062926485121449996) (lf 140204444672183) (lf 140204444672183)) (node (lf 3252619) (lf 84667898560538) (lf 3252619) (lf 3252619)))) (node (node (node (lf 42333143965709) (lf 819744752848519196) (lf 1098989367538040868) (lf 42333143965709)) (node (lf 16711622839) (lf 9371783744745506291740) (lf 16711622839) (lf 16711622839)) (node (lf 67626072629275) (lf 141304022384678) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204310388959) (lf 1107963581578117134) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 47832447000599) (lf 837764099630121004) (lf 16778215474) (lf 47832447000599)) (node (lf 1548473) (lf 7527109346167288709164) (lf 1548473) (lf 1548473)) (node (lf 16443580645) (lf 639585916293333000) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 13556596756) (lf 3490077) (lf 3490077))) (node (node (lf 86441664369572614550765582) (lf 954873083104755784) (lf 134148203888690) (lf 86441664369572614550765582)) (node (lf 58829979607051) (lf 9371864823832450269238) (lf 58829979607051) (lf 58829979607051)) (node (lf 111225898279995991998988336) (lf 130851011411976) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3359055) (lf 1071939182068547606) (lf 3359055) (lf 3359055))) (node (node (lf 3288719405) (lf 7895963147455695224848) (lf 3288719405) (lf 3288719405)) (node (lf 51132995625029) (lf 1157559253780561928) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775554793) (lf 9076861010750892507148) (lf 136905775554793) (lf 136905775554793)) (node (lf 3416479) (lf 127553684439066) (lf 3416479) (lf 3416479)))) (node (node (node (lf 918820095555379332) (lf 94568939094046) (lf 557094) (lf 918820095555379332)) (node (lf 137451705688218) (lf 6715389554328785485864) (lf 137451705688218) (lf 137451705688218)) (node (lf 8389369941) (lf 17248993398) (lf 8389369941) (lf 8389369941)) (node (lf 2105585) (lf 693636807732150292) (lf 2105585) (lf 2105585))) (node (node (lf 84628054252200188107210760) (lf 819750800632234030) (lf 135253218738246) (lf 84628054252200188107210760)) (node (lf 1630403) (lf 1080958476085739564) (lf 1630403) (lf 1630403)) (node (lf 136904835670185) (lf 74770146295816) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326247) (lf 135247849472020) (lf 3326247) (lf 3326247))) (node (node (lf 1324087979945549858) (lf 1080976068271767587) (lf 1126010965704917060) (lf 1324087979945549858)) (node (lf 59929625468997) (lf 7896161328929044070458) (lf 59929625468997) (lf 59929625468997)) (node (lf 9445818463007429755056) (lf 8560199052099731406856) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3391835) (lf 1044917583901769750) (lf 3391835) (lf 3391835))) (node (node (lf 16174686381) (lf 7895963151853741735960) (lf 16174686381) (lf 16174686381)) (node (lf 47834326425623) (lf 1071934785297694734) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827377979483) (lf 7453160223793056235534) (lf 69827377979483) (lf 69827377979483)) (node (lf 734172510832263184) (lf 891797394118197274) (lf 734172510832263184) (lf 734172510832263184))))) (node (node (node (node (lf 40134926016521) (lf 734172511369134104) (lf 15838576676) (lf 40134926016521)) (node (lf 1499191) (lf 8043681219631762702360) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 134148203487252) (lf 5973401673) (lf 5973401673)) (node (lf 1135045111048782010) (lf 78069889286158) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 9346855575561) (lf 774711505823563816) (lf 135247849619494) (lf 9346855575561)) (node (lf 4228341815) (lf 9371846801737359360040) (lf 4228341815) (lf 4228341815)) (node (lf 778333) (lf 135247849619489) (lf 778333) (lf 778333)) (node (lf 3293449) (lf 1044919782924828692) (lf 3293449) (lf 3293449))) (node (node (lf 102814874558611) (lf 100066497511478) (lf 130857722298476) (lf 102814874558611)) (node (lf 57729259986953) (lf 9371846805035894243374) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429734148749316948012) (lf 84671522357256) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3440961) (lf 1071984262045827092) (lf 3440961) (lf 3440961))) (node (node (lf 127555161366664) (lf 1117009266760155220) (lf 8781713139655863271498) (lf 127555161366664)) (node (lf 100948774286038799349235726) (lf 9371900864724097204300) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2023543) (lf 1098955282677137420) (lf 2023543) (lf 2023543)) (node (lf 3244397) (lf 9076707893861119770646) (lf 3244397) (lf 3244397)))) (node (node (node (lf 900812294652559497) (lf 954870333587488792) (lf 5503483940) (lf 900812294652559497)) (node (lf 466999) (lf 7527046286976412385308) (lf 466999) (lf 466999)) (node (lf 16711885001) (lf 8657453092) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 137448483930126) (lf 2089087) (lf 2089087))) (node (node (lf 7674638256168252850316) (lf 963877533915988008) (lf 1099009158747635750) (lf 7674638256168252850316)) (node (lf 1144019321196298414) (lf 9298239969427482083368) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1712289) (lf 1157559260491448428) (lf 1712289) (lf 1712289)) (node (lf 3375385) (lf 137447141048340) (lf 3375385) (lf 3375385))) (node (node (lf 87971467575436) (lf 954865386523361338) (lf 1071965570347876402) (lf 87971467575436)) (node (lf 8560262142083443769480) (lf 7527109351664846848054) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129856700463) (lf 74772293926920) (lf 62129856700463) (lf 62129856700463)) (node (lf 3342663) (lf 891795194289356822) (lf 3342663) (lf 3342663))) (node (node (lf 26941189316623) (lf 1135039058432458864) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432081) (lf 9298276037806919712880) (lf 14027432081) (lf 14027432081)) (node (lf 140204310192311) (lf 111060070252556) (lf 140204310192311) (lf 140204310192311)) (node (lf 3375481) (lf 10335076378) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9887797121271134789642) (lf 89620667285532) (lf 129749620506660) (lf 9887797121271134789642)) (node (lf 1116994424628641944) (lf 8043699236229295472668) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 138003676356763) (lf 2105412) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445881521099734106302) (lf 9076689875064563744782) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1252047979033067543) (lf 918841537910636588) (lf 15570108484) (lf 1252047979033067543)) (node (lf 1515697) (lf 7822320301741961707564) (lf 1515697) (lf 1515697)) (node (lf 66528037642313) (lf 639585918440816648) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473695) (lf 15972810772) (lf 3473695) (lf 3473695))) (node (node (lf 270353) (lf 981894680869027912) (lf 1099005860212703282) (lf 270353)) (node (lf 99740291233317385788735498) (lf 8043744286519220420662) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192107217) (lf 74771354501128) (lf 132507192107217) (lf 132507192107217)) (node (lf 3195219) (lf 108861718052886) (lf 3195219) (lf 3195219))) (node (node (lf 3288703017) (lf 7379400274593406222360) (lf 3288703017) (lf 3288703017)) (node (lf 64327672045589) (lf 141296639967244) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775456441) (lf 78069889138702) (lf 136905775456441) (lf 136905775456441)) (node (lf 3539325) (lf 137449289236506) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1171471) (lf 102265520603166) (lf 15570108454) (lf 1171471)) (node (lf 4094124061) (lf 6715398561528040243240) (lf 4094124061) (lf 4094124061)) (node (lf 8389369885) (lf 141303082745906) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 82466727706644) (lf 3219847) (lf 3219847))) (node (node (lf 119309428007049) (lf 918829992434565166) (lf 129755928952906) (lf 119309428007049)) (node (lf 1459208065542299714) (lf 8043735273822407524396) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1117020815994978472) (lf 1062924286098046984) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3391789) (lf 127550328700948) (lf 3391789) (lf 3391789))) (node (node (lf 22542605918217) (lf 1144026466477916236) (lf 1071984262045827140) (lf 22542605918217)) (node (lf 100344827939109294114897932) (lf 8855419042361449857082) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 137455464251635) (lf 9003056017858387312648) (lf 137455464251635) (lf 137455464251635)) (node (lf 3408225) (lf 1107967979624480790) (lf 3408225) (lf 3408225))) (node (node (lf 8855234388183685070992) (lf 7527046284777389129752) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038939215052822) (lf 141297310679060) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827243630651) (lf 84671925010446) (lf 69827243630651) (lf 69827243630651)) (node (lf 774708755769425936) (lf 9224281848650087874586) (lf 774708755769425936) (lf 774708755769425936)))))) (node (node (node (node (node (lf 1204357) (lf 900827137522073616) (lf 5503238180) (lf 1204357)) (node (lf 4094058517) (lf 6863008534118911098904) (lf 4094058517) (lf 4094058517)) (node (lf 122609976533143) (lf 1318932) (lf 122609976533143) (lf 122609976533143)) (node (lf 13946306040904549089338) (lf 78067876003854) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 25840603750411) (lf 10939383838) (lf 16778215462) (lf 25840603750411)) (node (lf 4094009373) (lf 6863008542915004121128) (lf 4094009373) (lf 4094009373)) (node (lf 6376087583) (lf 108860308766788) (lf 6376087583) (lf 6376087583)) (node (lf 3293443) (lf 1044917583901540372) (lf 3293443) (lf 3293443))) (node (node (lf 972878685320454280) (lf 963865988708352046) (lf 15570108498) (lf 972878685320454280)) (node (lf 1468216364308684866) (lf 9371909854331165917228) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 8255299691) (lf 675614713446580232) (lf 8255299691) (lf 8255299691)) (node (lf 3326259) (lf 108857154650132) (lf 3326259) (lf 3326259))) (node (node (lf 26940786647049) (lf 119857706909774) (lf 9002920943954426413126) (lf 26940786647049)) (node (lf 129756332400842) (lf 1117002666804363336) (lf 129756332400842) (lf 129756332400842)) (node (lf 8389566549) (lf 78074720927756) (lf 8389566549) (lf 8389566549)) (node (lf 3539297) (lf 1098960780235669526) (lf 3539297) (lf 3539297)))) (node (node (node (lf 84122371432581) (lf 878296495538143256) (lf 4563812388) (lf 84122371432581)) (node (lf 65424633258007) (lf 7896161310237346398232) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973385241) (lf 1157559254720086038) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658288700) (lf 1071934784022036494) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 79724190736521) (lf 878301994170105896) (lf 1071965570347876390) (lf 79724190736521)) (node (lf 4228309023) (lf 8855355982071061905448) (lf 4228309023) (lf 4228309023)) (node (lf 1056861) (lf 1157552661139882058) (lf 1056861) (lf 1056861)) (node (lf 3244303) (lf 1125984577425457172) (lf 3244303) (lf 3244303))) (node (node (lf 119857237680274) (lf 981884785264377910) (lf 137454926381166) (lf 119857237680274)) (node (lf 99135754527527676485861384) (lf 1135002771931119662) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 139104127393965) (lf 891787497707962376) (lf 139104127393965) (lf 139104127393965)) (node (lf 3178821) (lf 1108019656671526932) (lf 3178821) (lf 3178821))) (node (node (lf 59926672416805) (lf 981902377450422358) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465225) (lf 9372081008709192351820) (lf 5436465225) (lf 5436465225)) (node (lf 1684415537923154006) (lf 76969169682444) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3441009) (lf 9003083047152732979222) (lf 3441009) (lf 3441009)))) (node (node (node (lf 5033287691) (lf 1134996726496591896) (lf 137447141310500) (lf 5033287691)) (node (lf 466969) (lf 6863008536317934354460) (lf 466969) (lf 466969)) (node (lf 51133398278171) (lf 141303082745892) (lf 51133398278171) (lf 51133398278171)) (node (lf 115457138711701987074490430) (lf 1044913185855258638) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1946361877) (lf 1134999476013858856) (lf 13556596786) (lf 1946361877)) (node (lf 466993) (lf 9371729710346070769708) (lf 466993) (lf 466993)) (node (lf 1876163) (lf 630578717038575624) (lf 1876163) (lf 1876163)) (node (lf 3522841) (lf 5503238164) (lf 3522841) (lf 3522841))) (node (node (lf 52228882915343) (lf 1080966176089964602) (lf 1044946171204288562) (lf 52228882915343)) (node (lf 43435877294091) (lf 7822320307239519846454) (lf 43435877294091) (lf 43435877294091)) (node (lf 17047617775) (lf 9127215112) (lf 17047617775) (lf 17047617775)) (node (lf 3162443) (lf 1071939182068531222) (lf 3162443) (lf 3162443))) (node (node (lf 104465417232526) (lf 1144052854756982908) (lf 104465417232526) (lf 104465417232526)) (node (lf 50033618231379) (lf 141296371138568) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144050111280234678) (lf 137448349712396) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 3506553) (lf 1107970178647638042) (lf 3506553) (lf 3506553)))) (node (node (node (lf 112710479126669) (lf 981891931620196380) (lf 1071984262045827108) (lf 112710479126669)) (node (lf 94905178124558541550665754) (lf 9298113862040845713436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967331803290) (lf 2105426) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1056895) (lf 1071934784022396942) (lf 1056895) (lf 1056895))) (node (node (lf 963870386017198226) (lf 963877534184423468) (lf 16778215492) (lf 963870386017198226)) (node (lf 2105505) (lf 7822338316140471222316) (lf 2105505) (lf 2105505)) (node (lf 1621357445551554600) (lf 8707502788712033533960) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3309861) (lf 108856349179924) (lf 3309861) (lf 3309861))) (node (node (lf 319523) (lf 1144024267454660680) (lf 1108019656671526962) (lf 319523)) (node (lf 44535388921925) (lf 9372080996614564446262) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057856721) (lf 1098953083654127624) (lf 132507057856721) (lf 132507057856721)) (node (lf 3391829) (lf 134150485868566) (lf 3391829) (lf 3391829))) (node (node (lf 7583703057) (lf 783709901133430808) (lf 7583703057) (lf 7583703057)) (node (lf 1769685) (lf 10805690382) (lf 1769685) (lf 1769685)) (node (lf 136904835801273) (lf 1098956382188765198) (lf 136904835801273) (lf 136904835801273)) (node (lf 3473791) (lf 1107970178647736346) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597587) (lf 954870333050617872) (lf 135247849373732) (lf 1597587)) (node (lf 7852154901) (lf 9371765728147973521432) (lf 7852154901) (lf 7852154901)) (node (lf 999917878962077846) (lf 4563673108) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 139105067229403) (lf 909805195020763150) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 9961593097067841052682) (lf 117660831105054) (lf 127550328553510) (lf 9961593097067841052682)) (node (lf 12685107357) (lf 7379535391378320605224) (lf 12685107357) (lf 12685107357)) (node (lf 8523604047) (lf 8657715268) (lf 8523604047) (lf 8523604047)) (node (lf 3416479) (lf 1107967979624251412) (lf 3416479) (lf 3416479))) (node (node (lf 50031738724379) (lf 1116988376039227438) (lf 16509747282) (lf 50031738724379)) (node (lf 13423403202) (lf 837765193437495342) (lf 13423403202) (lf 13423403202)) (node (lf 62129722712109) (lf 7305586267904576503816) (lf 62129722712109) (lf 62129722712109)) (node (lf 3424567) (lf 1071967769371164692) (lf 3424567) (lf 3424567))) (node (node (lf 89464347826477860678582308) (lf 139648916504654) (lf 1126008766681727046) (lf 89464347826477860678582308)) (node (lf 129756332400780) (lf 1080976068271784012) (lf 129756332400780) (lf 129756332400780)) (node (lf 139104933028053) (lf 8707502790911056789516) (lf 139104933028053) (lf 139104933028053)) (node (lf 3260771) (lf 8560181045397803286550) (lf 3260771) (lf 3260771)))) (node (node (node (lf 110511187435657) (lf 837759151089598488) (lf 127550328553508) (lf 110511187435657)) (node (lf 135802102669463) (lf 7379454319987958022172) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384981) (lf 1157562553523453978) (lf 14564384981) (lf 14564384981)) (node (lf 139105067180221) (lf 111060204470286) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 114908697059465) (lf 900827139132686376) (lf 1071967769371164710) (lf 114908697059465)) (node (lf 8523341855) (lf 7896161319033439420456) (lf 8523341855) (lf 8523341855)) (node (lf 1827025) (lf 141302814277714) (lf 1827025) (lf 1827025)) (node (lf 3457297) (lf 4563697684) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 1135007172595253302) (lf 111055641018418) (lf 1286173)) (node (lf 128106595147913) (lf 9298140893534214635566) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135039063399170220) (lf 1098953083654012936) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3293509) (lf 84672461881366) (lf 3293509) (lf 3293509))) (node (node (lf 130304812884109) (lf 1144031964036055126) (lf 130304812884109) (lf 130304812884109)) (node (lf 7583965261) (lf 1144052852273938510) (lf 7583965261) (lf 7583965261)) (node (lf 136905775538391) (lf 9395552268) (lf 136905775538391) (lf 136905775538391)) (node (lf 3539313) (lf 10335059994) (lf 3539313) (lf 3539313)))) (node (node (node (lf 42332338626571) (lf 878294296783290396) (lf 111056177938468) (lf 42332338626571)) (node (lf 8120639513) (lf 9371765730346996776988) (lf 8120639513) (lf 8120639513)) (node (lf 67626072694859) (lf 2105382) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578824415) (lf 1044913185855406094) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1237015) (lf 878297596391964716) (lf 15972810802) (lf 1237015)) (node (lf 1564849) (lf 8043600165833586163756) (lf 1564849) (lf 1564849)) (node (lf 1597603) (lf 8707493781512778776584) (lf 1597603) (lf 1597603)) (node (lf 3391773) (lf 409620) (lf 3391773) (lf 3391773))) (node (node (lf 86441664234464075638292494) (lf 918844286085726280) (lf 1107996566926999602) (lf 86441664234464075638292494)) (node (lf 58829979639883) (lf 918834384776822838) (lf 58829979639883) (lf 58829979639883)) (node (lf 17047609518) (lf 9127477256) (lf 17047609518) (lf 17047609518)) (node (lf 3342667) (lf 891795194289373206) (lf 3342667) (lf 3342667))) (node (node (lf 1071961176731410574) (lf 684626313432203280) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1522266157846519874) (lf 1044909887320236040) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 113643749955258445950812216) (lf 1062926485121695756) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3244411) (lf 108861986488346) (lf 3244411) (lf 3244411)))) (node (node (node (lf 112711552835717) (lf 1144003926019784732) (lf 1099009158747635748) (lf 112711552835717)) (node (lf 104466222637210) (lf 1144014369366392862) (lf 104466222637210) (lf 104466222637210)) (node (lf 8389369947) (lf 17248927854) (lf 8389369947) (lf 8389369947)) (node (lf 2105599) (lf 8781713106670514438158) (lf 2105599) (lf 2105599))) (node (node (lf 31337759301653) (lf 1116987276527599660) (lf 129755660517446) (lf 31337759301653)) (node (lf 581699) (lf 9150503889449974857772) (lf 581699) (lf 581699)) (node (lf 136905372803273) (lf 74769206771720) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227943) (lf 129749620244500) (lf 3227943) (lf 3227943))) (node (node (lf 30239724216359) (lf 954875284275494988) (lf 1071965570347876420) (lf 30239724216359)) (node (lf 51132458688525) (lf 9371864826031473524794) (lf 51132458688525) (lf 51132458688525)) (node (lf 9445818464107210014928) (lf 1044909887320522760) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3490135) (lf 891795194289471510) (lf 3490135) (lf 3490135))) (node (node (lf 16174686383) (lf 7527028270378879615000) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 88520216051726) (lf 1761367) (lf 1761367)) (node (lf 9445854497302006923448) (lf 82472901722126) (lf 9445854497302006923448) (lf 9445854497302006923448)) (node (lf 117658683621443) (lf 1107970178647883802) (lf 117658683621443) (lf 117658683621443))))) (node (node (node (node (lf 1122313) (lf 1080953530431176720) (lf 13556596772) (lf 1122313)) (node (lf 11363716799950966112292) (lf 7527172385566955733016) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1108007568553853078) (lf 127550328414228) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1144052860663513306) (lf 1098956382188896270) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 11678122127) (lf 136350381572126) (lf 5503483942) (lf 11678122127)) (node (lf 16980091037) (lf 7822320299542938452008) (lf 16980091037) (lf 16980091037)) (node (lf 17114587355) (lf 141303216980036) (lf 17114587355) (lf 17114587355)) (node (lf 3547567) (lf 10334978068) (lf 3547567) (lf 3547567))) (node (node (lf 50031738707979) (lf 900819991971561526) (lf 134155988795496) (lf 50031738707979)) (node (lf 57729259987013) (lf 900815588220796974) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792233005) (lf 9002686722688942260232) (lf 68726792233005) (lf 68726792233005)) (node (lf 3350935) (lf 130849266352148) (lf 3350935) (lf 3350935))) (node (node (lf 128105521160329) (lf 981901280086278228) (lf 9224480031222948347974) (lf 128105521160329)) (node (lf 61029271330891) (lf 8855392030659290234956) (lf 61029271330891) (lf 61029271330891)) (node (lf 1117027414004498644) (lf 9395404812) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 3211625) (lf 9224263832052555104278) (lf 3211625) (lf 3211625)))) (node (node (node (lf 900803498022609028) (lf 918823944382414872) (lf 137447141163044) (lf 900803498022609028)) (node (lf 135252279746710) (lf 9371702679952213475356) (lf 135252279746710) (lf 135252279746710)) (node (lf 14564368585) (lf 1056804) (lf 14564368585) (lf 14564368585)) (node (lf 1153060609606975676) (lf 130851414065166) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 114910844559497) (lf 954855490918711336) (lf 137447141425190) (lf 114910844559497)) (node (lf 12819292335) (lf 8043744278822639026216) (lf 12819292335) (lf 12819292335)) (node (lf 2105561) (lf 1157554862176436328) (lf 2105561) (lf 2105561)) (node (lf 3277079) (lf 129749620129812) (lf 3277079) (lf 3277079))) (node (node (lf 85837127663781805736280076) (lf 900827140340645946) (lf 134148203774002) (lf 85837127663781805736280076)) (node (lf 972891882211819656) (lf 9372062977818008420398) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129856929839) (lf 74771354402824) (lf 62129856929839) (lf 62129856929839)) (node (lf 3227975) (lf 10066624534) (lf 3227975) (lf 3227975))) (node (node (lf 129754989961356) (lf 1144034163059310682) (lf 129754989961356) (lf 129754989961356)) (node (lf 7583965201) (lf 9298239996915272777818) (lf 7583965201) (lf 7583965201)) (node (lf 136905775308983) (lf 9395650572) (lf 136905775308983) (lf 136905775308983)) (node (lf 3277175) (lf 1044919782924910618) (lf 3277175) (lf 3277175)))) (node (node (node (lf 42334217707533) (lf 837759151358033948) (lf 1107996566926999588) (lf 42334217707533)) (node (lf 12416524441) (lf 7822320292945868685340) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608357357895706) (lf 409633) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204310388927) (lf 891790797048430606) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 47832447049751) (lf 900814494413422636) (lf 13288128580) (lf 47832447049751)) (node (lf 1548465) (lf 7896044227642150830124) (lf 1548465) (lf 1548465)) (node (lf 16443613413) (lf 639585916427550728) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 671764) (lf 3359007) (lf 3359007))) (node (node (lf 270367) (lf 954873085252239432) (lf 135247849734194) (lf 270367)) (node (lf 99739700883462732043010058) (lf 1144014369366589494) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 111225898279995991730552880) (lf 134149546344456) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3408207) (lf 1107967979624382486) (lf 3408207) (lf 3408207))) (node (node (lf 3288719401) (lf 9371720687753653223440) (lf 3288719401) (lf 3288719401)) (node (lf 64327135158341) (lf 76974471151628) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554777) (lf 78067741655054) (lf 136905775554777) (lf 136905775554777)) (node (lf 3441021) (lf 129752707727386) (lf 3441021) (lf 3441021)))) (node (node (node (lf 918828891648401540) (lf 107213926793246) (lf 13288128550) (lf 918828891648401540)) (node (lf 1548349) (lf 7822194198753371848744) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 17249026170) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 82465788182548) (lf 3162371) (lf 3162371))) (node (node (lf 84628054252200188107194376) (lf 837765199141748782) (lf 137452242026566) (lf 84628054252200188107194376)) (node (lf 1663171) (lf 1135001672419491884) (lf 1663171) (lf 1663171)) (node (lf 1117024664621449416) (lf 74771354255368) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3424553) (lf 137447141163028) (lf 3424553) (lf 3424553))) (node (node (lf 1324087980348203042) (lf 1080976071694614604) (lf 135247849734212) (lf 1324087980348203042)) (node (lf 59928551661581) (lf 9371900854828492554298) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 8707773004689676255240) (lf 16577896691) (lf 16577896691)) (node (lf 3539291) (lf 1062931982679687190) (lf 3539291) (lf 3539291))) (node (node (lf 11879653521) (lf 9371702677753190219800) (lf 11879653521) (lf 11879653521)) (node (lf 65426781003799) (lf 1157555955648282638) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979451) (lf 8781325797102559870990) (lf 69827377979451) (lf 69827377979451)) (node (lf 89619861585936) (lf 9076689881661633511450) (lf 89619861585936) (lf 89619861585936))))) (node (node (node (node (lf 40134926082057) (lf 89620398456856) (lf 15972810788) (lf 40134926082057)) (node (lf 31339772796967) (lf 9371846792941266337816) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901719) (lf 134151224066068) (lf 8120901719) (lf 8120901719)) (node (lf 1144052310303523002) (lf 891790796242862094) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 82208726765350394861289480) (lf 878296496611885096) (lf 909835981346619430) (lf 82208726765350394861289480)) (node (lf 4228341807) (lf 918826688195428392) (lf 4228341807) (lf 4228341807)) (node (lf 778321) (lf 1157536168196784198) (lf 778321) (lf 778321)) (node (lf 3326217) (lf 1062934181702746132) (lf 3326217) (lf 3326217))) (node (node (lf 120407060603027) (lf 954863187500105782) (lf 134156257230956) (lf 120407060603027)) (node (lf 57729796874309) (lf 8855355985369596788782) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104396091621) (lf 74769341120520) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473729) (lf 1099005860212703252) (lf 3473729) (lf 3473729))) (node (node (lf 127555698237576) (lf 1117009268907638868) (lf 9003083075740035301450) (lf 127555698237576)) (node (lf 100949364644900102929465358) (lf 9150666036628746534988) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69827109511255) (lf 82472767504396) (lf 69827109511255) (lf 69827109511255)) (node (lf 3244399) (lf 1098960780235784214) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1006739467) (lf 963859940656201752) (lf 127550328700964) (lf 1006739467)) (node (lf 3825655849) (lf 7822194192156302082076) (lf 3825655849) (lf 3825655849)) (node (lf 14564270233) (lf 4563697697) (lf 14564270233) (lf 14564270233)) (node (lf 69827243729007) (lf 78069889384462) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 7674638256168252850312) (lf 981877088682983464) (lf 1126030756914511910) (lf 7674638256168252850312)) (node (lf 516157) (lf 9372062974519473537064) (lf 516157) (lf 516157)) (node (lf 1153043564894748832) (lf 1108019656671526945) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3408153) (lf 311316) (lf 3408153) (lf 3408153))) (node (node (lf 103364831715482) (lf 963872585778118714) (lf 1098987168514752562) (lf 103364831715482)) (node (lf 1044953874766045320) (lf 7822257256844736544822) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 61030076637231) (lf 1044909887320277000) (lf 61030076637231) (lf 61030076637231)) (node (lf 3424585) (lf 909809593067274262) (lf 3424585) (lf 3424585))) (node (node (lf 61026049777679) (lf 1135039055815114819) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948553) (lf 9372063014101892137072) (lf 16174948553) (lf 16174948553)) (node (lf 1144050661371822294) (lf 9395912716) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 3408249) (lf 84665751093274) (lf 3408249) (lf 3408249)))) (node (node (node (lf 86321394720901) (lf 954852741669879836) (lf 134148203888676) (lf 86321394720901)) (node (lf 1531963) (lf 9298077833243826683932) (lf 1531963) (lf 1531963)) (node (lf 138003407790235) (lf 13288128545) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445881521099733975230) (lf 909805195557945358) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1252047979033116695) (lf 94568939372588) (lf 15838576708) (lf 1252047979033116695)) (node (lf 1515681) (lf 7896107278036934131756) (lf 1515681) (lf 1515681)) (node (lf 66528037642281) (lf 7305550239107557474312) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490079) (lf 16375513108) (lf 3490079) (lf 3490079))) (node (node (lf 1319069) (lf 981894683016511560) (lf 1108013059601662002) (lf 1319069)) (node (lf 13691871426) (lf 9371909859828724056118) (lf 13691871426) (lf 13691871426)) (node (lf 132507192107185) (lf 891787497708077064) (lf 132507192107185) (lf 132507192107185)) (node (lf 3227987) (lf 111060741341206) (lf 3227987) (lf 3227987))) (node (node (lf 3288702993) (lf 7526974227183351070744) (lf 3288702993) (lf 3288702993)) (node (lf 64327135043605) (lf 1157554856002420748) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775325369) (lf 78070828662798) (lf 136905775325369) (lf 136905775325369)) (node (lf 3359103) (lf 84666959151130) (lf 3359103) (lf 3359103)))) (node (node (node (lf 17043571204107) (lf 107214866432030) (lf 15838576678) (lf 17043571204107)) (node (lf 8389107771) (lf 7379481348182792060968) (lf 8389107771) (lf 8389107771)) (node (lf 1826911) (lf 141303619682354) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 82467935666196) (lf 3227907) (lf 3227907))) (node (node (lf 828750302635278472) (lf 95668451000366) (lf 130855440597066) (lf 828750302635278472)) (node (lf 1459212463588810818) (lf 8855392013067104190508) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1117024664621220008) (lf 1098953083653881864) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3457327) (lf 130849266237460) (lf 3457327) (lf 3457327))) (node (node (lf 57727112241189) (lf 116559171977294) (lf 1126035154961088580) (lf 57727112241189)) (node (lf 130306155323595) (lf 9371927876426256826426) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007157) (lf 9076842994153359736840) (lf 2007157) (lf 2007157)) (node (lf 3440993) (lf 1125982378402398230) (lf 3440993) (lf 3440993))) (node (node (lf 3959873587) (lf 7822194189957278826520) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 10804822036) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827243499579) (lf 7305604285601620901902) (lf 69827243499579) (lf 69827243499579)) (node (lf 783715955024183312) (lf 311332) (lf 783715955024183312) (lf 783715955024183312)))))) (node (node (node (node (node (lf 1335429) (lf 918823943845543952) (lf 129749620146212) (lf 1335429)) (node (lf 7852236851) (lf 7822239225953552613400) (lf 7852236851) (lf 7852236851)) (node (lf 135804653068439) (lf 1056788) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204713140467) (lf 9529753614) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 43432789794827) (lf 116559171977246) (lf 4563812390) (lf 43432789794827)) (node (lf 8389107757) (lf 7379517376979811090472) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 141300532297796) (lf 6376054863) (lf 6376054863)) (node (lf 3318163) (lf 1062931982679457812) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 963877534318641198) (lf 15838576722) (lf 1269787)) (node (lf 1468220762355195970) (lf 9371927868729675431980) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 7449960523) (lf 82472499068936) (lf 7449960523) (lf 7449960523)) (node (lf 3391797) (lf 1098987168514752532) (lf 3391797) (lf 3391797))) (node (node (lf 57727112224777) (lf 131952334995534) (lf 9076707920249398837318) (lf 57727112224777)) (node (lf 114362968260748) (lf 1144024264971239496) (lf 114362968260748) (lf 114362968260748)) (node (lf 1675407239156768852) (lf 639588116256112652) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3162467) (lf 1107967979624628246) (lf 3162467) (lf 3162467)))) (node (node (node (lf 110510650499205) (lf 783715955561054232) (lf 108856349179940) (lf 110510650499205)) (node (lf 65424633159703) (lf 9371900836136794882072) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901705) (lf 1157562553255018518) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672121417788) (lf 9529868302) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 97316511015053) (lf 837761900606865448) (lf 1098987168514752550) (lf 97316511015053)) (node (lf 8523341879) (lf 9371864816135868874792) (lf 8523341879) (lf 8523341879)) (node (lf 729169) (lf 1157554860163170378) (lf 729169) (lf 729169)) (node (lf 3375377) (lf 2550431764) (lf 3375377) (lf 3375377))) (node (node (lf 119859250954395) (lf 981891933365026870) (lf 135256305746036) (lf 119859250954395)) (node (lf 128107132035271) (lf 1144009971320078382) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135039063399366860) (lf 909801896485879816) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3195205) (lf 1126034055449444372) (lf 3195205) (lf 3195205))) (node (node (lf 59926403915789) (lf 1080981569252753494) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965263) (lf 1117024657037197390) (lf 7583965263) (lf 7583965263)) (node (lf 1684412239320891446) (lf 76970377641996) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3457393) (lf 9076870023447705403414) (lf 3457393) (lf 3457393)))) (node (node (node (lf 5033385995) (lf 1144003925751349272) (lf 909835981346619428) (lf 5033385995)) (node (lf 991289) (lf 7379517370382741323804) (lf 991289) (lf 991289)) (node (lf 67626206978123) (lf 141303619682340) (lf 67626206978123) (lf 67626206978123)) (node (lf 140204578889967) (lf 1071934784022134798) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 46731190542357) (lf 1144006675268616232) (lf 671794) (lf 46731190542357)) (node (lf 96718788214909369626001440) (lf 7379517379178834346028) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1876131) (lf 630578717172793352) (lf 1876131) (lf 1876131)) (node (lf 3244315) (lf 127550328455188) (lf 3244315) (lf 3244315))) (node (node (lf 52228882882575) (lf 1116994973108994106) (lf 1062960569982206002) (lf 52228882882575)) (node (lf 58829979623499) (lf 7896107283534492270646) (lf 58829979623499) (lf 58829979623499)) (node (lf 139654084812974) (lf 9127362568) (lf 139654084812974) (lf 139654084812974)) (node (lf 3195211) (lf 1098960780235407382) (lf 3195211) (lf 3195211))) (node (node (lf 130854635831471) (lf 1144052856904466556) (lf 130854635831471) (lf 130854635831471)) (node (lf 12470404365078758056002) (lf 74769341095944) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 2039929) (lf 1062926485121548300) (lf 2039929) (lf 2039929)) (node (lf 3539321) (lf 1125984577425555482) (lf 3539321) (lf 3539321)))) (node (node (node (lf 112711552868493) (lf 1080953531236483100) (lf 1108013059601661988) (lf 112711552868493)) (node (lf 11585104751533025091610) (lf 9371900838335818137628) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 137453651968154) (lf 15570575464) (lf 137453651968154) (lf 137453651968154)) (node (lf 1056893) (lf 1107963581578231822) (lf 1056893) (lf 1056893))) (node (node (lf 117659959222418) (lf 981879287706239020) (lf 111063962566726) (lf 117659959222418)) (node (lf 9445588753034933305504) (lf 7896125292435443646508) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621361843598065704) (lf 8781289765007005958152) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3326245) (lf 111055640870932) (lf 3326245) (lf 3326245))) (node (node (lf 417827) (lf 1144024269602144328) (lf 1126035154961088562) (lf 417827)) (node (lf 51132458688581) (lf 7896107285733515526202) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507057856689) (lf 1107960283043086344) (lf 132507057856689) (lf 132507057856689)) (node (lf 3359063) (lf 135249997512726) (lf 3359063) (lf 3359063))) (node (node (lf 11879702701) (lf 83568118448152) (lf 11879702701) (lf 11879702701)) (node (lf 16376332501) (lf 9530515470) (lf 16376332501) (lf 16376332501)) (node (lf 9445854497302812360920) (lf 1107963581577723918) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 3506559) (lf 1125984577425653786) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 106663500726404) (lf 963859940119330832) (lf 409636) (lf 106663500726404)) (node (lf 4093943829) (lf 7822257240352062128152) (lf 4093943829) (lf 4093943829)) (node (lf 1108007568621101206) (lf 17247535124) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 139105067229371) (lf 78070828793870) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 9961593105864873598986) (lf 119857706909726) (lf 130849266090022) (lf 9961593105864873598986)) (node (lf 16980091067) (lf 7896044225443127574568) (lf 16980091067) (lf 16980091067)) (node (lf 6375989279) (lf 141302814277700) (lf 6375989279) (lf 6375989279)) (node (lf 3449251) (lf 1125982378402168852) (lf 3449251) (lf 3449251))) (node (node (lf 32437673615371) (lf 1135002774548742190) (lf 16778215506) (lf 32437673615371)) (node (lf 14362927298) (lf 8855274920576303972398) (lf 14362927298) (lf 14362927298)) (node (lf 68727060930637) (lf 7453160220494521352200) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359035) (lf 1098989367538040852) (lf 3359035) (lf 3359035))) (node (node (lf 89464347826477860678582280) (lf 963886879429279828) (lf 8781695123058330501190) (lf 89464347826477860678582280)) (node (lf 61028331806795) (lf 1135019264605536332) (lf 61028331806795) (lf 61028331806795)) (node (lf 9298276040563618513108) (lf 8781289767206029213708) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3309923) (lf 8707754997987748134934) (lf 3309923) (lf 3309923)))) (node (node (node (lf 110512261177481) (lf 878304192119652376) (lf 129749620244516) (lf 110512261177481)) (node (lf 135802505322647) (lf 7527028272577902870556) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564384969) (lf 8657354788) (lf 14564384969) (lf 14564384969)) (node (lf 139104664527037) (lf 9530130446) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 114910844559503) (lf 918826693899681832) (lf 1098989367538040870) (lf 114910844559503)) (node (lf 12819325111) (lf 8043735271623384268840) (lf 12819325111) (lf 12819325111)) (node (lf 2105567) (lf 141303082745938) (lf 2105567) (lf 2105567)) (node (lf 3490065) (lf 111055640756244) (lf 3490065) (lf 3490065))) (node (node (lf 15944730714125) (lf 1144014371850010678) (lf 5503483954) (lf 15944730714125)) (node (lf 128107132035209) (lf 9371927869829187059758) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413527748780) (lf 1107960283042971656) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3342661) (lf 693636809342795798) (lf 3342661) (lf 3342661))) (node (node (lf 103365905588364) (lf 1080983768276009050) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436448785) (lf 9298239993616737894484) (lf 5436448785) (lf 5436448785)) (node (lf 136905775538359) (lf 76969169698828) (lf 136905775538359) (lf 136905775538359)) (node (lf 3309941) (lf 84665751076890) (lf 3309941) (lf 3309941)))) (node (node (node (lf 42334217674763) (lf 774708756574732316) (lf 1044946171204288548) (lf 42334217674763)) (node (lf 12416639145) (lf 7379535384781250838556) (lf 12416639145) (lf 12416639145)) (node (lf 50033349713947) (lf 127550328455201) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578824383) (lf 1062927584633323534) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 30238650343447) (lf 819749701120606252) (lf 16375513138) (lf 30238650343447)) (node (lf 1564833) (lf 9371765739143089799212) (lf 1564833) (lf 1564833)) (node (lf 133056209371298) (lf 5534662808028219293704) (lf 133056209371298) (lf 133056209371298)) (node (lf 3440925) (lf 557076) (lf 3440925) (lf 3440925))) (node (node (lf 86441664369572614550798358) (lf 918844288233209928) (lf 1126010965704917042) (lf 86441664369572614550798358)) (node (lf 50033081278475) (lf 7822338321638029361206) (lf 50033081278475) (lf 50033081278475)) (node (lf 1974385) (lf 127552476479496) (lf 1974385) (lf 1974385)) (node (lf 3391821) (lf 82468875321366) (lf 3391821) (lf 3391821))) (node (node (lf 130854635823246) (lf 9371648630159615164432) (lf 130854635823246) (lf 130854635823246)) (node (lf 1744981) (lf 1157552656710696968) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445145505848) (lf 8707908114877520871436) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 3277179) (lf 111061009776666) (lf 3277179) (lf 3277179)))) (node (node (node (lf 112711552966797) (lf 92369915805726) (lf 1126034055449444388) (lf 112711552966797)) (node (lf 137451705696443) (lf 963880277192015902) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869853) (lf 16375881844) (lf 6241869853) (lf 6241869853)) (node (lf 2105597) (lf 9003083042754686468110) (lf 2105597) (lf 2105597))) (node (node (lf 84626873552489231146975240) (lf 1135001675037114412) (lf 130855172161606) (lf 84626873552489231146975240)) (node (lf 614467) (lf 9298077842039919706156) (lf 614467) (lf 614467)) (node (lf 136905372803241) (lf 74769340989448) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260711) (lf 130849266090004) (lf 3260711) (lf 3260711))) (node (node (lf 10846928735012546469922) (lf 963882481382768716) (lf 1107994367903711300) (lf 10846928735012546469922)) (node (lf 59928551710733) (lf 1080966172667134010) (lf 59928551710733) (lf 59928551710733)) (node (lf 9445818464107209818288) (lf 1062924286098440200) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3539287) (lf 909809593067388950) (lf 3539287) (lf 3539287))) (node (node (lf 11879686313) (lf 756688305516773400) (lf 11879686313) (lf 11879686313)) (node (lf 52232641470487) (lf 141296774184974) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854496202495295672) (lf 675618012786769934) (lf 9445854496202495295672) (lf 9445854496202495295672)) (node (lf 734170311808974864) (lf 1125984577425801242) (lf 734170311808974864) (lf 734170311808974864))))) (node (node (node (node (lf 22541666230281) (lf 1116982327450206224) (lf 671780) (lf 22541666230281)) (node (lf 11363716799950966112276) (lf 7822320290746845429784) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1777753) (lf 141302814277652) (lf 1777753) (lf 1777753)) (node (lf 1144052860663513274) (lf 9529769998) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1425551) (lf 138549404860446) (lf 127550328700966) (lf 1425551)) (node (lf 1135011022429847708) (lf 7896107275837910876200) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 17114587351) (lf 134148203773985) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 84665750994964) (lf 3178761) (lf 3178761))) (node (node (lf 10404368998033204142090) (lf 900827140072210486) (lf 135255500439656) (lf 10404368998033204142090)) (node (lf 40136939708425) (lf 8855337970971087274030) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788193594314408012) (lf 9076473698983914684424) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3375425) (lf 134148203888660) (lf 3375425) (lf 3375425))) (node (node (lf 101166882300040) (lf 1080980469741125716) (lf 1107996566927065162) (lf 101166882300040)) (node (lf 61028197556239) (lf 9150539935839179931724) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135041812513980628) (lf 76969169551372) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 3309929) (lf 909809593604456470) (lf 3309929) (lf 3309929)))) (node (node (node (lf 900812294115631236) (lf 89620398850072) (lf 108856349327396) (lf 900812294115631236)) (node (lf 135252682399894) (lf 6715389547731715719196) (lf 135252682399894) (lf 135252682399894)) (node (lf 16711885013) (lf 2105380) (lf 16711885013) (lf 16711885013)) (node (lf 1153060609606910140) (lf 134149948997646) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 6493974569610265067656) (lf 954870334661230632) (lf 1071984262045827110) (lf 6493974569610265067656)) (node (lf 17114325175) (lf 9371909852132142661672) (lf 17114325175) (lf 17114325175)) (node (lf 1777825) (lf 1157559260223012968) (lf 1777825) (lf 1777825)) (node (lf 3293463) (lf 130849265975316) (lf 3293463) (lf 3293463))) (node (node (lf 85837127663781805736230924) (lf 918836589504331834) (lf 909835981346619442) (lf 85837127663781805736230924)) (node (lf 1044949476249747592) (lf 9372080992216517935150) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 69826572574799) (lf 891787497707978760) (lf 69826572574799) (lf 69826572574799)) (node (lf 3260743) (lf 82466727821334) (lf 3260743) (lf 3260743))) (node (node (lf 1062952877965025420) (lf 1117024659922944112) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027432137) (lf 9372063002007264231514) (lf 14027432137) (lf 14027432137)) (node (lf 140204310421719) (lf 9395798028) (lf 140204310421719) (lf 140204310421719)) (node (lf 3309943) (lf 1098962979258662938) (lf 3309943) (lf 3309943)))) (node (node (node (lf 42334217805837) (lf 900809546141335580) (lf 1126010965704917028) (lf 42334217805837)) (node (lf 16711622825) (lf 9371846795140289593372) (lf 16711622825) (lf 16711622825)) (node (lf 138003676356811) (lf 1318962) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204310257855) (lf 8560181040999756775438) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1252030385236410391) (lf 900827139401121836) (lf 13556596804) (lf 1252030385236410391)) (node (lf 1548449) (lf 8043618180232095678508) (lf 1548449) (lf 1548449)) (node (lf 134156258181349) (lf 78074452492296) (lf 134156258181349) (lf 134156258181349)) (node (lf 3408159) (lf 15570108436) (lf 3408159) (lf 3408159))) (node (node (lf 270365) (lf 963880282359513160) (lf 1062977062656868402) (lf 270365)) (node (lf 99740291179273090748661770) (lf 7896161326730020814902) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 111225898279994892218925104) (lf 135249057988616) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3457359) (lf 10066739222) (lf 3457359) (lf 3457359))) (node (node (lf 3288719377) (lf 9371765723749927010320) (lf 3288719377) (lf 3288719377)) (node (lf 46734814781461) (lf 17248124940) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775554745) (lf 9529622542) (lf 136905775554745) (lf 136905775554745)) (node (lf 3473789) (lf 130852219371546) (lf 3473789) (lf 3473789)))) (node (node (node (lf 918828892453732493) (lf 95668450738206) (lf 13556596774) (lf 918828892453732493)) (node (lf 499771) (lf 7895981175048344272936) (lf 499771) (lf 499771)) (node (lf 8389369933) (lf 10805084210) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 82465922400276) (lf 3187075) (lf 3187075))) (node (node (lf 101715094462601) (lf 900815593925050414) (lf 13556662346) (lf 101715094462601)) (node (lf 46734412161093) (lf 1144008871808450604) (lf 46734412161093) (lf 46734412161093)) (node (lf 1117024664621449384) (lf 891787497707831304) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3457321) (lf 108856349327380) (lf 3457321) (lf 3457321))) (node (node (lf 1384489) (lf 1117004868713644108) (lf 137447141425220) (lf 1384489)) (node (lf 100344827939109294114947140) (lf 8043744288718243676218) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846332147) (lf 8707908112678497615880) (lf 16846332147) (lf 16846332147)) (node (lf 3318163) (lf 1071939182068645910) (lf 3318163) (lf 3318163))) (node (node (lf 16174686377) (lf 6715389545532692463640) (lf 16174686377) (lf 16174686377)) (node (lf 65426780905495) (lf 1098956383061966862) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727731871803) (lf 9076473702282449567758) (lf 68727731871803) (lf 68727731871803)) (node (lf 756694357259911184) (lf 9224263834251578359834) (lf 756694357259911184) (lf 756694357259911184))))) (node (node (node (node (lf 1188972293469110281) (lf 756694357796782104) (lf 16375513124) (lf 1188972293469110281)) (node (lf 34638307680295) (lf 918817892102406168) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401625) (lf 141303619682324) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 909805195020779534) (lf 2072701) (lf 2072701))) (node (node (lf 82209907429036952849072140) (lf 783718705078321192) (lf 108857154650150) (lf 82209907429036952849072140)) (node (lf 4228341791) (lf 7822338313941447966760) (lf 4228341791) (lf 4228341791)) (node (lf 1056863) (lf 1157552660871446598) (lf 1056863) (lf 1056863)) (node (lf 3457291) (lf 1071941381091704852) (lf 3457291) (lf 3457291))) (node (node (lf 120409073885339) (lf 954870335600754742) (lf 135255768875116) (lf 120409073885339)) (node (lf 57729259970569) (lf 9298077843139431333934) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091597) (lf 9127100424) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506497) (lf 1108013059601661972) (lf 3506497) (lf 3506497))) (node (node (lf 1044936280432255112) (lf 1135023665269669972) (lf 9003083092232709718120) (lf 1044936280432255112)) (node (lf 100949364644900102929432590) (lf 9298239989218691383372) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69827109511223) (lf 84671790792716) (lf 69827109511223) (lf 69827109511223)) (node (lf 3285391) (lf 1107967979624742934) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1812045835) (lf 981874339165716504) (lf 130849266237476) (lf 1812045835)) (node (lf 3825655833) (lf 7895981168451274506268) (lf 3825655833) (lf 3825655833)) (node (lf 16711884953) (lf 141300800765988) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186634747966) (lf 891790796242960398) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 7674638256168252833928) (lf 981891932425502760) (lf 1108019656671526950) (lf 7674638256168252833928)) (node (lf 516145) (lf 9372080988917983051816) (lf 516145) (lf 516145)) (node (lf 876579) (lf 1157562559697469558) (lf 876579) (lf 876579)) (node (lf 3424537) (lf 3355754516) (lf 3424537) (lf 3424537))) (node (node (lf 846764701413228684) (lf 963877535123947578) (lf 1107994367903711282) (lf 846764701413228684)) (node (lf 1663051) (lf 7896044233139708969014) (lf 1663051) (lf 1663051)) (node (lf 69826438094895) (lf 1071931485487153160) (lf 69826438094895) (lf 69826438094895)) (node (lf 3457353) (lf 82468875304982) (lf 3457353) (lf 3457353))) (node (node (lf 11142328850567662002190) (lf 1144046257687216240) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 14027399313) (lf 9372081028500401651824) (lf 14027399313) (lf 14027399313)) (node (lf 1144050661371822262) (lf 129751768203276) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 3424633) (lf 909811792090546202) (lf 3424633) (lf 3424633)))) (node (node (node (lf 95117487743109) (lf 954870333855924252) (lf 135247849734180) (lf 95117487743109)) (node (lf 33539064487963) (lf 9371864809538799108124) (lf 33539064487963) (lf 33539064487963)) (node (lf 137453853434058) (lf 13288611910) (lf 137453853434058) (lf 137453853434058)) (node (lf 9445881521099197104318) (lf 8560199055398266290190) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 118209782161559) (lf 954857689941966892) (lf 15972810820) (lf 118209782161559)) (node (lf 2105529) (lf 8043681230626878980140) (lf 2105529) (lf 2105529)) (node (lf 62129453998121) (lf 7453124191697502322696) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522847) (lf 16509747220) (lf 3522847) (lf 3522847))) (node (node (lf 1319065) (lf 1080973872671359048) (lf 1099008059235991602) (lf 1319065)) (node (lf 119860459299010) (lf 9371927874227233570870) (lf 119860459299010) (lf 119860459299010)) (node (lf 132507192074449) (lf 1044909887320375304) (lf 132507192074449) (lf 132507192074449)) (node (lf 3277139) (lf 10067001366) (lf 3277139) (lf 3277139))) (node (node (lf 7583703085) (lf 7822122132363240767512) (lf 7583703085) (lf 7583703085)) (node (lf 102762089264516544363790356) (lf 141296773791758) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641238745) (lf 1044913185855012878) (lf 136905641238745) (lf 136905641238745)) (node (lf 3383707) (lf 1044919782925025306) (lf 3383707) (lf 3383707)))) (node (node (node (lf 25840603766799) (lf 109962102112286) (lf 15972810790) (lf 25840603766799)) (node (lf 499757) (lf 8855220874082240544808) (lf 499757) (lf 499757)) (node (lf 6376087639) (lf 135247849472033) (lf 6376087639) (lf 6376087639)) (node (lf 3252619) (lf 891795194289242132) (lf 3252619) (lf 3252619))) (node (node (lf 972865490711134344) (lf 107214061289518) (lf 134153975529546) (lf 972865490711134344)) (node (lf 1459212463857246274) (lf 9298113870836938735660) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 7449976939) (lf 1107960283042840584) (lf 7449976939) (lf 7449976939)) (node (lf 3195187) (lf 134148203773972) (lf 3195187) (lf 3195187))) (node (node (lf 57727649128487) (lf 116561319460942) (lf 909835981883523142) (lf 57727649128487)) (node (lf 114912724082829) (lf 9298239979323086733370) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727597867093) (lf 9003074032256896827400) (lf 68727597867093) (lf 68727597867093)) (node (lf 3473761) (lf 891795194289618966) (lf 3473761) (lf 3473761))) (node (node (lf 1378133375436873762) (lf 7895981166252251250712) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 119311441649815) (lf 17247272980) (lf 119311441649815) (lf 119311441649815)) (node (lf 67627146502203) (lf 7453178238191565750286) (lf 67627146502203) (lf 67627146502203)) (node (lf 819744752043212816) (lf 3355754532) (lf 819744752043212816) (lf 819744752043212816)))))) (node (node (node (node (node (lf 1597573) (lf 89619861979152) (lf 130849265991716) (lf 1597573)) (node (lf 3422855189) (lf 7896026202248525037592) (lf 3422855189) (lf 3422855189)) (node (lf 135804116066455) (lf 2105364) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204713140443) (lf 78068681310222) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 43433863536651) (lf 116561319460894) (lf 108856349179942) (lf 43433863536651)) (node (lf 8389107741) (lf 7896026211044618059816) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 141300800766020) (lf 8523604055) (lf 8523604055)) (node (lf 3326211) (lf 1071939182068416532) (lf 3326211) (lf 3326211))) (node (node (lf 32437673631771) (lf 981880387217866798) (lf 15972810834) (lf 32437673631771)) (node (lf 1468220762757849154) (lf 9372080991117006307372) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 8255266891) (lf 675614714251886600) (lf 8255266891) (lf 8255266891)) (node (lf 3424565) (lf 1107994367903711252) (lf 3424565) (lf 3424565))) (node (node (lf 57727649128457) (lf 136350381572174) (lf 9224281872839343685702) (lf 57727649128457)) (node (lf 1062963875027697804) (lf 7896161336625625464904) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104933028083) (lf 7305550241306580729868) (lf 139104933028083) (lf 139104933028083)) (node (lf 3195235) (lf 1125982378402545686) (lf 3195235) (lf 3195235)))) (node (node (node (lf 110512261111941) (lf 819744752580083736) (lf 111055640870948) (lf 110512261111941)) (node (lf 93696104730989123407855638) (lf 9372080980121890029592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973286937) (lf 17248239642) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792886373586534460) (lf 9530015758) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 114908697059469) (lf 878304193193394216) (lf 1107994367903711270) (lf 114908697059469)) (node (lf 4228243487) (lf 1080956277062484008) (lf 4228243487) (lf 4228243487)) (node (lf 106390194915959185433296928) (lf 1071967769371164705) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408145) (lf 294932) (lf 3408145) (lf 3408145))) (node (node (lf 981886983818403986) (lf 1080963977066709046) (lf 137455463252086) (lf 981886983818403986)) (node (lf 114912455614601) (lf 8855392014166615818286) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135039063399366828) (lf 1044909887320260616) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3227973) (lf 1126035154961088532) (lf 3227973) (lf 3227973))) (node (node (lf 11068532865974057410572) (lf 1117010366271782998) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5436465169) (lf 1135039055815114830) (lf 5436465169) (lf 5436465169)) (node (lf 1684415537855774774) (lf 1062926485121433612) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3482023) (lf 9076897045045469675542) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9814001127880497659915) (lf 89620666892316) (lf 1044943972181000228) (lf 9814001127880497659915)) (node (lf 3825541145) (lf 7527091322972686172188) (lf 3825541145) (lf 3825541145)) (node (lf 51133398212635) (lf 135247849357345) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204578889951) (lf 1107963581577969678) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 5704458261) (lf 1144021519011135528) (lf 15570108466) (lf 5704458261)) (node (lf 1564861) (lf 7527091331768779194412) (lf 1564861) (lf 1564861)) (node (lf 1990851) (lf 76974940848136) (lf 1990851) (lf 1990851)) (node (lf 3277083) (lf 134148203528212) (lf 3277083) (lf 3277083))) (node (node (lf 52231030431767) (lf 1135009371618508858) (lf 1071967769371164722) (lf 52231030431767)) (node (lf 50032947060747) (lf 8043681236124437119030) (lf 50032947060747) (lf 50032947060747)) (node (lf 16108085422) (lf 108860778528776) (lf 16108085422) (lf 16108085422)) (node (lf 3244363) (lf 1107967979624366102) (lf 3244363) (lf 3244363))) (node (node (lf 130853696299150) (lf 684626310210977808) (lf 130853696299150) (lf 130853696299150)) (node (lf 1522263958689046594) (lf 141296371286024) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 66528440393833) (lf 1098955282677383180) (lf 66528440393833) (lf 66528440393833)) (node (lf 3187075) (lf 10335174682) (lf 3187075) (lf 3187075)))) (node (node (node (lf 95118293049477) (lf 1116982328255512604) (lf 1126027458379579428) (lf 95118293049477)) (node (lf 138001394393243) (lf 9372080982320913285148) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241869909) (lf 17248878696) (lf 6241869909) (lf 6241869909)) (node (lf 1056889) (lf 8781695092272004923406) (lf 1056889) (lf 1056889))) (node (node (lf 1253401) (lf 981891932693938220) (lf 13288226886) (lf 1253401)) (node (lf 1597507) (lf 8043699245025388494892) (lf 1597507) (lf 1597507)) (node (lf 136905372803301) (lf 9224011622776840503304) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162407) (lf 5503336468) (lf 3162407) (lf 3162407))) (node (node (lf 3020234789) (lf 112161125417036) (lf 909835981346619460) (lf 3020234789)) (node (lf 59928551710789) (lf 9371846811632964010042) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057660081) (lf 891787497708224520) (lf 132507057660081) (lf 132507057660081)) (node (lf 3424599) (lf 137449020801046) (lf 3424599) (lf 3424599))) (node (node (lf 11879702697) (lf 6346436649659320827928) (lf 11879702697) (lf 11879702697)) (node (lf 1999061) (lf 17248141326) (lf 1999061) (lf 1999061)) (node (lf 9445854497302812360888) (lf 1125977980355641358) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 3539327) (lf 909811792090791962) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 9463472261) (lf 963877532305375248) (lf 557092) (lf 9463472261)) (node (lf 7852040213) (lf 7896044216647034552344) (lf 7852040213) (lf 7852040213)) (node (lf 1108004270018969750) (lf 141300800765972) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 139105067032763) (lf 1044913185855143950) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 11678122127) (lf 119859854393374) (lf 134148203626534) (lf 11678122127)) (node (lf 12684992669) (lf 9371783751342576058408) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 129749620391969) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 84664811470868) (lf 3482023) (lf 3482023))) (node (node (lf 50029859659787) (lf 1144009973803499566) (lf 129757942218856) (lf 50029859659787)) (node (lf 1646665) (lf 9297996778346138517550) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 8559964864919107715080) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391803) (lf 1107996566926999572) (lf 3391803) (lf 3391803))) (node (node (lf 89464347826477860678565896) (lf 963886881576763476) (lf 8781713137456840015942) (lf 89464347826477860678565896)) (node (lf 61028197556295) (lf 7896161338824648720460) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135043461982863588) (lf 9076437672385918910476) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3342691) (lf 9002902903167637831702) (lf 3342691) (lf 3342691)))) (node (node (node (lf 110512261243017) (lf 900809545872900120) (lf 130849266090020) (lf 110512261243017)) (node (lf 104465954168982) (lf 7822176177757792567324) (lf 104465954168982) (lf 104465954168982)) (node (lf 16711885015) (lf 294945) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606975724) (lf 127552879132686) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 97316510998665) (lf 918841537642201128) (lf 1126010965704917030) (lf 97316510998665)) (node (lf 12819325103) (lf 8855392010868080934952) (lf 12819325103) (lf 12819325103)) (node (lf 1826977) (lf 134148203888673) (lf 1826977) (lf 1826977)) (node (lf 3522833) (lf 5503221780) (lf 3522833) (lf 3522833))) (node (node (lf 85835946946058649289785356) (lf 1144014369366499382) (lf 127550328700978) (lf 85835946946058649289785356)) (node (lf 128107668906121) (lf 9150666020136072118318) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 9127116808) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 9076491721079005593622) (lf 3162439) (lf 3162439))) (node (node (lf 129754989985965) (lf 1117012565295038554) (lf 129754989985965) (lf 129754989985965)) (node (lf 7583965257) (lf 9372081013107238862932) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672215) (lf 909804095509151756) (lf 140204444672215) (lf 140204444672215)) (node (lf 3211639) (lf 909811792090529818) (lf 3211639) (lf 3211639)))) (node (node (node (lf 24740957921293) (lf 783715955829489692) (lf 1071967769371164708) (lf 24740957921293)) (node (lf 12416639129) (lf 7822257242551085383708) (lf 12416639129) (lf 12416639129)) (node (lf 67626072694811) (lf 141302814277670) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578693311) (lf 1071934784022282254) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 47830836387863) (lf 878301994438541356) (lf 16509747250) (lf 47830836387863)) (node (lf 2105535) (lf 7379535393577343860780) (lf 2105535) (lf 2105535)) (node (lf 15906709733) (lf 5682236760618164142088) (lf 15906709733) (lf 15906709733)) (node (lf 3473693) (lf 13288128532) (lf 3473693) (lf 3473693))) (node (node (lf 86441664369572614550798350) (lf 109962102161480) (lf 129749620506674) (lf 86441664369572614550798350)) (node (lf 58829174300683) (lf 7896125297933001785398) (lf 58829174300683) (lf 58829174300683)) (node (lf 62129856946281) (lf 129751499767816) (lf 62129856946281) (lf 62129856946281)) (node (lf 3457357) (lf 1044917583901671446) (lf 3457357) (lf 3457357))) (node (node (lf 1450033) (lf 756683904920043536) (lf 1450033) (lf 1450033)) (node (lf 48933972369477) (lf 1157554855733985288) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955257345633878072) (lf 8781713105571002810380) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 3391869) (lf 10335436826) (lf 3391869) (lf 3391869)))) (node (node (node (lf 774704907479523460) (lf 107213658325022) (lf 409638) (lf 774704907479523460)) (node (lf 137451571470490) (lf 1144052852273938462) (lf 137451571470490) (lf 137451571470490)) (node (lf 6241820749) (lf 17248977012) (lf 6241820749) (lf 6241820749)) (node (lf 2105593) (lf 9076870019049658892302) (lf 2105593) (lf 2105593))) (node (node (lf 84628054252200188107210772) (lf 1144008874291871788) (lf 134153707094086) (lf 84628054252200188107210772)) (node (lf 680003) (lf 9371864818334892130348) (lf 680003) (lf 680003)) (node (lf 132506789159081) (lf 9126969352) (lf 132506789159081) (lf 132506789159081)) (node (lf 3309863) (lf 134148203626516) (lf 3309863) (lf 3309863))) (node (node (lf 1324083581899038754) (lf 981896879892283468) (lf 111056177938500) (lf 1324083581899038754)) (node (lf 59928820162629) (lf 1144016568389845050) (lf 59928820162629) (lf 59928820162629)) (node (lf 9445818464106941382832) (lf 8560181037701221892104) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3359067) (lf 82468875419670) (lf 3359067) (lf 3359067))) (node (node (lf 11879686289) (lf 7822176175558769311768) (lf 11879686289) (lf 11879686289)) (node (lf 65426781003847) (lf 1157552657113350158) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 7305586271203111387150) (lf 2056315) (lf 2056315)) (node (lf 878285499884830736) (lf 7453376403172240179226) (lf 878285499884830736) (lf 878285499884830736))))) (node (node (node (node (lf 40133852274697) (lf 1144003925214478352) (lf 15570108452) (lf 40133852274697)) (node (lf 11363716799950965997588) (lf 7896107267041817853976) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 5973401685) (lf 141303082745876) (lf 5973401685) (lf 5973401685)) (node (lf 1144052860663316666) (lf 78068681326606) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1187857) (lf 139648916504606) (lf 134148203773990) (lf 1187857)) (node (lf 1564735) (lf 8043681228427855724584) (lf 1564735) (lf 1564735)) (node (lf 139652943790294) (lf 141303619682372) (lf 139652943790294) (lf 139652943790294)) (node (lf 3211529) (lf 891797393312530452) (lf 3211529) (lf 3211529))) (node (node (lf 10404369013426501148682) (lf 918834390481076278) (lf 137454523727976) (lf 10404369013426501148682)) (node (lf 57730333745223) (lf 9150485876150976970798) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429788193594314407980) (lf 693629111956094984) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3408193) (lf 1062977062656868372) (lf 3408193) (lf 3408193))) (node (node (lf 127555698294953) (lf 1080980471888609364) (lf 8781695125257353756746) (lf 127555698294953)) (node (lf 61028197523471) (lf 9298113888429124780108) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135043461982748884) (lf 76970377510924) (lf 1135043461982748884) (lf 1135043461982748884)) (node (lf 3178861) (lf 9002920917566147346454) (lf 3178861) (lf 3178861)))) (node (node (node (lf 900812294652502148) (lf 954852741401444376) (lf 111055641018404) (lf 900812294652502148)) (node (lf 1515577) (lf 7379472334386467536924) (lf 1515577) (lf 1515577)) (node (lf 14564368537) (lf 3355738145) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609204256956) (lf 135249460641806) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 7674566190327676371080) (lf 963862690173468712) (lf 1108013059601661990) (lf 7674566190327676371080)) (node (lf 17114325167) (lf 9371927866530652176424) (lf 17114325167) (lf 17114325167)) (node (lf 2105553) (lf 1157555961956515948) (lf 2105553) (lf 2105553)) (node (lf 3326231) (lf 134148203511828) (lf 3326231) (lf 3326231))) (node (node (lf 103914386186381) (lf 102265520767034) (lf 1044943972181000242) (lf 103914386186381)) (node (lf 1044953874296258696) (lf 7379535399074901999670) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 69826572574767) (lf 909801896485896200) (lf 69826572574767) (lf 69826572574767)) (node (lf 3293511) (lf 82467935780886) (lf 3293511) (lf 3293511))) (node (node (lf 1433647) (lf 1135039055815114787) (lf 1433647) (lf 1433647)) (node (lf 16174948557) (lf 9372081016405773746266) (lf 16174948557) (lf 16174948557)) (node (lf 135805995245751) (lf 108861046964236) (lf 135805995245751) (lf 135805995245751)) (node (lf 3342711) (lf 1125984577425539098) (lf 3342711) (lf 3342711)))) (node (node (node (lf 9887797121270329483274) (lf 918823944650850332) (lf 127550328815652) (lf 9887797121270329483274)) (node (lf 16711622809) (lf 7822338307344378200092) (lf 16711622809) (lf 16711622809)) (node (lf 122610245001371) (lf 2105394) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445881521099734106334) (lf 8781541969884674048014) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1252047977422454807) (lf 918828892922937388) (lf 671812) (lf 1252047977422454807)) (node (lf 2105533) (lf 9371783753541599313964) (lf 2105533) (lf 2105533)) (node (lf 1908841) (lf 639585917232857096) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 15838576660) (lf 3440927) (lf 3440927))) (node (node (lf 270361) (lf 963880284506996808) (lf 1071984262045827122) (lf 270361)) (node (lf 99740291233316286277107722) (lf 9371900852629469298742) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132507192107241) (lf 137448081276936) (lf 132507192107241) (lf 132507192107241)) (node (lf 3162451) (lf 10066886678) (lf 3162451) (lf 3162451))) (node (node (lf 7583703087) (lf 9372080975723843518480) (lf 7583703087) (lf 7583703087)) (node (lf 64327135158293) (lf 88520081833996) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775456473) (lf 78068681179150) (lf 136905775456473) (lf 136905775456473)) (node (lf 3506557) (lf 134150754304026) (lf 3506557) (lf 3506557)))) (node (node (node (lf 918828892453707908) (lf 100066497314846) (lf 671782) (lf 918828892453707908)) (node (lf 4094124077) (lf 9371720700947792756776) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 17247535154) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 10066509844) (lf 3195139) (lf 3195139))) (node (node (lf 119307280507017) (lf 900827139535339566) (lf 127556905664586) (lf 119307280507017)) (node (lf 11953868503918762827842) (lf 7896161321232462676012) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1080992018976014504) (lf 1044909887320129544) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3522857) (lf 5503483924) (lf 3522857) (lf 3522857))) (node (node (lf 31338833174565) (lf 1135019267223158860) (lf 1062977062656868420) (lf 31338833174565)) (node (lf 100344827939109294114947084) (lf 9371909862027747311674) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846348531) (lf 8781695088973470040072) (lf 16846348531) (lf 16846348531)) (node (lf 3375457) (lf 1098960780235522070) (lf 3375457) (lf 3375457))) (node (node (lf 16174686353) (lf 7379472332187444281368) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151126) (lf 1157559254183215118) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827243630683) (lf 693632410490978318) (lf 69827243630683) (lf 69827243630683)) (node (lf 878294295977984016) (lf 8781559990880253329434) (lf 878294295977984016) (lf 878294295977984016))))) (node (node (node (node (lf 1188989886728896521) (lf 878294296514854936) (lf 16509747236) (lf 1188989886728896521)) (node (lf 30239992635415) (lf 7822338305145354944536) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385289) (lf 135248588226580) (lf 5973385289) (lf 5973385289)) (node (lf 68727732084845) (lf 78070828810254) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 82209907429036952849072136) (lf 878297596123529256) (lf 1044943972181000230) (lf 82209907429036952849072136)) (node (lf 8523341883) (lf 7896125290236420390952) (lf 8523341883) (lf 8523341883)) (node (lf 778273) (lf 1157554859894734918) (lf 778273) (lf 778273)) (node (lf 3244301) (lf 1098962979258581012) (lf 3244301) (lf 3244301))) (node (node (lf 120409073868947) (lf 963870386754863158) (lf 137454792163436) (lf 120409073868947)) (node (lf 57729796874249) (lf 954858784151945262) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091565) (lf 74770146426888) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522881) (lf 1099008059235991572) (lf 3522881) (lf 3522881))) (node (node (lf 1417261) (lf 1135023667417153620) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 9372026965513663807564) (lf 1712209) (lf 1712209)) (node (lf 66528440148023) (lf 76968364376076) (lf 66528440148023) (lf 66528440148023)) (node (lf 3375473) (lf 8781695096670051434518) (lf 3375473) (lf 3375473)))) (node (node (node (lf 5033271307) (lf 1080953530968047640) (lf 134148203773988) (lf 5033271307)) (node (lf 8120639543) (lf 9371720694350722990108) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 5503221793) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186634616894) (lf 909805195020877838) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10403111059) (lf 1080956280485314600) (lf 557106) (lf 10403111059)) (node (lf 1056831) (lf 8855220876281263800364) (lf 1056831) (lf 1056831)) (node (lf 194620672196642) (lf 630578715964833800) (lf 194620672196642) (lf 194620672196642)) (node (lf 3473689) (lf 4563714068) (lf 3473689) (lf 3473689))) (node (node (lf 103364831715468) (lf 981886984287633466) (lf 1126008766681628722) (lf 103364831715468)) (node (lf 50033081294923) (lf 8043618185729653817398) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503521126143666798638) (lf 1098953083654029320) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3490121) (lf 1044917583901655062) (lf 3490121) (lf 3490121))) (node (node (lf 131403519221903) (lf 1135043456478969976) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948497) (lf 9372081032898448162936) (lf 16174948497) (lf 16174948497)) (node (lf 1117028513516011702) (lf 130851279847436) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 3449251) (lf 84667898576922) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112709673787525) (lf 963859940924637212) (lf 137447141425188) (lf 112709673787525)) (node (lf 34638576115739) (lf 7896161312436369653788) (lf 34638576115739) (lf 34638576115739)) (node (lf 122060489179290) (lf 17248600134) (lf 122060489179290) (lf 122060489179290)) (node (lf 9445881518900173848766) (lf 8707773007988211138574) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 100065759912082) (lf 954870334929666092) (lf 16375513156) (lf 100065759912082)) (node (lf 1450145) (lf 9371846803936382615596) (lf 1450145) (lf 1450145)) (node (lf 66527500509225) (lf 639585919380340744) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178789) (lf 16778215444) (lf 3178789) (lf 3178789))) (node (node (lf 1319057) (lf 1117002669690388552) (lf 1108015258624950322) (lf 1319057)) (node (lf 14631395522) (lf 9372026953419035902006) (lf 14631395522) (lf 14631395522)) (node (lf 132507192074417) (lf 1062924286098292744) (lf 132507192074417) (lf 132507192074417)) (node (lf 3293523) (lf 127553416003606) (lf 3293523) (lf 3293523))) (node (node (lf 3288670225) (lf 7895909108658213191704) (lf 3288670225) (lf 3288670225)) (node (lf 102762974726248130400518164) (lf 78073982910478) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905641238713) (lf 1062927584632930318) (lf 136905641238713) (lf 136905641238713)) (node (lf 3408255) (lf 1062934181702942746) (lf 3408255) (lf 3408255)))) (node (node (node (lf 43432789811215) (lf 109964249595934) (lf 16375513126) (lf 43432789811215)) (node (lf 499741) (lf 9150368779262130241576) (lf 499741) (lf 499741)) (node (lf 6376087631) (lf 141304022384690) (lf 6376087631) (lf 6376087631)) (node (lf 3260675) (lf 909809593067159572) (lf 3260675) (lf 3260675))) (node (node (lf 972878685320454294) (lf 954858789453594670) (lf 135253487173706) (lf 972878685320454294)) (node (lf 1630279) (lf 9371900847131911159852) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 1125974681820758024) (lf 8255283307) (lf 8255283307)) (node (lf 3277107) (lf 135247849619476) (lf 3277107) (lf 3277107))) (node (node (lf 57728185999399) (lf 117658683621454) (lf 8560199086184591867974) (lf 57728185999399)) (node (lf 130305886871693) (lf 9372080998813587701818) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389599349) (lf 9003083039456151584776) (lf 8389599349) (lf 8389599349)) (node (lf 3490145) (lf 82468875567126) (lf 3490145) (lf 3490145))) (node (node (lf 3825623077) (lf 9371720692151699734552) (lf 3825623077) (lf 3825623077)) (node (lf 135804250415255) (lf 8657354772) (lf 135804250415255) (lf 135804250415255)) (node (lf 13946306041455445884986) (lf 8559982882616152113166) (lf 13946306041455445884986) (lf 13946306041455445884986)) (node (lf 837759150552727568) (lf 4563714084) (lf 837759150552727568) (lf 837759150552727568)))))))
set_option maxRecDepth 524288 in
private def p37195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb8c16e842924bd050e336866b16c60a1c23c867116be0ecc0f181590cde2d84330814286ef19b43358b63050e11e43388b5f0766078c0ac866f16c219842be84210287173c3dd87bd0d161a3436586a90ef604cc04e84a7028629aa0a3c4b7096624bc26b833b0cd619c45af866f16c224bc26d8a890cda2d8c330926d005e00b450589d502ae10a41d9814716a211d42868c9f0092028435386ab0d5a1a2c34786910e9a1df43d48377094e15441c98b52993f19ac3388b5f0cda2d8c286925717b6014464f41478cd619c45af866f16c224bc26d8a89005a27540178a0b24ea49b492b84b7028e0e2a64fd2471495051e335867116be0ecc3378b610852055c3368b630092028435386a90d561a2c346868f0df21af438d877d01e2051c525806d159a143c14281a6828f19b43358b630cc211e414384a7058a051c535492f89662f3c1f1892e979f19ac3378b6109660b8c16e824b24ea497a497c66b0cde2d845ab84210cda2d8c2be867116be24bc2868b510a1e2b3492b866105c20b5c2e787bd0d1a1aa464f925d13aa078c5e781b4993f19ac3378b6116ae10843368b630afa19842e787bd0d1a1aa43388b5f125e14345a8850f159a495c25b926d07162f3e024806513aa0564935492fa4ae19ac3378b610ce22d7c3368b630cc22f3c936926f0f461a343de9275125e2d5c2be84210b9d24be335866f16c2495c5e7927519660cac6488c9f061e24bc1e6927308360c1417d9277a36e1cba93ac24904962a240178a0aa4e7495c5e7866b0ce22d7c936926f0f461a343de866f16c2198425985cf24e315ec1f4526f8cd619c45af86610aaa0e945a9526d83c2078c544802d13a949ae1d980a0a4d3078c1d98554a4cf0a043135265850e11e42e7862724c71eec3e7c7d10f9d4946336866b0cde2d849288b62a4c349744ea801524bf040c505525d896e0b8c17080650179496e371872b8eea1caa92bd257249d496634986c2a4af134c92ac4b307c6494e337866d0b2d009e013800ca4a315ec2be91cb16ad30ae08585f51855493e335866f16c219b45b1924d8afe492e6228c1d040e31ea924c2f90e4712fc39187c70f09491e17182d7027d4916176804306a9490e13681288ebb0f2c33fc0010eba1e7433f5241896e12cc007833aa3df007c37386958f8e1a520b9c6e902e51bc637891ef060948fe27685eca47b07b40ca523b858a173491cd2210e310c36178830ca46f482409a41198232003291ac15b02754876253921d07bd48c625392310c7d48ce25391ff24631f6c3bb522f82b60a2c15682e4a45b0b64915c2c90385278e040807f13c52f662ba84cc8ae319c41dd857097af2f5c5ec82e4940319c42b849e593ca01f450047178e2e0b1290bd217058948a6178800c894708e42514ec9843e3b22913c7db0d9148962bb85baa4471a4c3c14abb8cc6199c55d52218d1a1ef2904c4a70d961f443bc4a7995120aa453c43dd88ce0f72097d209025d0f7623e83dc84230a64108521f82b601b409e43dd882e0f0c25383dd243b1de43b1c7d10ec51dfe348877f094d486e11c85a124330b148ff92178e2a1f6e3ee87da8d631f24358505fa0be113482a421184ea08e40fd82c5242e0842382c7d10e09485e38287d10e2d485621c85ea8d8b1ec4362521389e217b2251c27f0945484609a82170d9a1c1e3df8706a41f15dc26644a383f60a642518210a41b133c26640fb82ba03ea905c3b50675482636882c50d221c7262acc5718aa0b92625cc4918960b92903c2ad04d5301e6018c0705c904060ae8100a40b1d1c3ad47338e661ec435146438cc6121c32152038c8a170a386c7dd0e190c261788308a403198c2458642a3ff198c32151fd8fa21b2a8fdc6690aa647e616287a50f4e1c6a3d0c7d10f411f2e3d887ca8ecb1f743b251f78f3e1d463ee87508f2f1f1c3cb51f58dd205ba3c3c787097d128e38287070d161a3438b86cd058a128c09a51f38dda1ace3ce86b2963b19c4336866b175614dc5d346858cda1a1458e4be783762f9a8f8c6ff06051cde3ba87368d131a2437851ef8d121ce233cc67905d61cc418351ed85de479237fc7370eea1bba340c6ff0d0247ae33f8000a3d312b422f51e78ce219ac2a151e5860e0f2c8f1c7310f921d623a3c7b10e8d478601e91df85fa19d639186750ce719cc00051c782c6471a372c6890dc90f2617783c8a3bb46dc3ab51db84420fbc8e851d98eea1d7a3c5c78b097d475e25f83c90f171e2c8eac79d0eb91ba625f86e90f921e1a8e9c26b0c29474617783cb03fa1d7c3ba8700a39f05ec0b851cd82c608848e0c4bf238207f28e5c4b307d147268d386fca38f08840fe51c58f1612fa36fc7c70dbd470e17685010cf947063c591bf8f3a1bfa33dc7b10cf546c60518092a35746ac1ac46858ce219b48d886848e931dd43a451bd85da0d9c1ab467d86ae1d1c33e91bb8cf600028d5d1ab0e8d46e68d68744a36f1f1c39151b18ce219b4288851316612b060b98abfa3621ba2342cac10a1a2afa341c4bf0f1a04b63428683000101660968058a36b0c1c8d9c731236319e433bc677000146be3c391ad8f921cc28d4d1a918bd46ae33e87898f1212fa8d4c38f18c1469e3e486e899370bac1768c9aa34b058c62551a389fa31a28d0c16302e50f1617783c4a33f0ebc0f084dd0aa5) (ReplayFast.packedGroup 6 0xb8c16e84b30206289c3d0866f177e2eec00b828317a22cd45e1406780ce19ac33684b705c20b8c0a280bb13ae12dc336866b18f22e7c267838b17b62e8a033c66d0cd6019c53384b705c20b8c0a280bb00d2275a141c4290766078c0ac84d9002e028419186af03971c843a040698cd619b417182dd0966040c51387a1096e0ccc1f48b89175e005c0628bc280cf19b433589c3138a072c006806900ce152458341cb8cda19ac0e58b89096e0b8417181450176275c00187a10cda19ac4e189c505c612cc25682dd05ae040c09d8a2709d2046c00b83e508162edc5e48baf07862ec20e5d27d028b19b4335866f177e2eec25b84b3028a135c26c8331171106d63d08c1d17fa082460441458cda19ac3378bbf028a49e40a286c117ba1284335866d0506275c0ac801303961e04356809f01421a2c3d287a70f8219bc5df8661036a2af40178a2708521ef2345c049177619b43358661096e154c2aa8b5f0a1249ec64241b582ea0124338866f0cda19ac25b82e105ae13d4267838b036a2e8c0298b06839719ac336828313ae051425086c1177619843d485530a5e072a141c145002619b4335866f177e0b8c25b82e1017200b40158049157a289c124842905061a2c5d78549160e0184533827f09491526335866d17461e845dd8671033e14442958cb919222cd460b42838cda19ac3378bbf085201243d084b300ca018c5838a6705061524252c0c508e632b2250c0130f4219b4335866f177e2eec17184b709660b8425284a107660eac4eb8ba3017200b4015806500c6012455e8a27160e299c1248283195a03142a44bdd828a12dc25983309757083c60a46c1977619b433581e103c62af401689d6828b004c3d0866d0cd619bc5df8bbb0cc22e241d78425028a289c3608cb517de327460a8b3506461cfc3c087a916be154c8cf81e3157a00a44eb4b5f8cda19ac1cb8baa966b1e84336866b09660f6c2a446c18cd619b40a28a270cde2efc5c4842517760ebc338866109f600a44eb81e3048a072c29785530f4a1e9c1ec8b5e83970b8416781ca828b0514065866d0cd619bc5df8b89084a004c3308157049603c436087810f861ef62e783d98f4219b4335866f177e12cc1f48581175d0516335866d24ce289c5c48013028a19b433587a109660f6460e80c70a910516335866d24ce289c5378b8900261e846228c21028a2f821ecc66d0cd629bc1078bf917ba05160a281530cda19ac3378bbf084a2eec26c83af0f42198425984ad0496033c5d884110b3217343de87c30f7e1e043bd86c1094e03cc1ec854987d22eba0e5c1cb0cda19ac5d58bbb166a14e4336866b175619c459a854901022fca941c7a925031e04356527f83c60ecc04e527d896612dc199527b86e60e2c5d152798492092c55e802f144d49d62b9927389a2133263ccbbb0cda19ac25b84b305c20b740ce8339157a31e45c4525588f24954615862698af055c125842901de497c2e74c2b8fae1b463c086d0984f15cc26646dd984e31cc1308c568c2f19b433586168d271a4c36e4b2d89b60924588d1f90aa9274e3358a410cda19ac59a8b2d18562c424e6d273139a01544e9527380a2014c51f526f82aa49ba938c42102aa092c062926f81e61b2c098526d835a149a925c24502aa10a406180ee8deb1e9c37a4cad82ae32b25dec2c501e21c6435ec7bf0d792eee338866b0cda2ef43378bbb0afe1e84925526b8e320b1291cd23905891aa60ab80f301421af43df86a88e131f74384526785c60b7425980fea41305540848483241204ca930c24b0b9603cc92fc7c324bb1e04360525798b2317c1898c6698f3137463c5255850e04d2929c57f24cd494612285cea49f32cc3bb46ab894e1af43df877a8d1f1a3c35552118f3e32ce3ee86d2995b03cc3658134993f169c37e87af8f921eba63cc0191799310e25385cf24421dea5edc66d0cd619c45de84b705c60b8416b80bd036a275c58380530a222f6a5cfc6710cde12dc259833309e527564ea866b0ce22e7c3368ba31886143c39e8aee9887275463c8c43040e305a5e7c70d0f712e868d784be8f4319bc33684b307c6164237cc7a10df12d8e0aa921096c319bc33884f496bf1f042e74143846208840a14a6b8e460bf23c2c785097d27564ea8c6f0ce219b4269852493ab19bc3358ba10cda15fc5d146cb8d961f4435d492f8d1e1e9239ec2e105ae06ba37bc66f0cd616f2348c7c10b2f1e9c39e45918b2e13042c8468d801e00321bbc73b0f7e1e8a0a3c6930ded050e92786710cde051c1bb857b0cd619c45af866f16c2051c5a484d9084a495c3368b63096e32cc287850d159a2d441c5804900ca01b44ea8a4b048a050a1bbc4d109e5051e92b866b0ce22d7c3368b63028e2d44286868b16ae324465683d5182d051e0a380130ce219bc25b84b306ee1a3419d84f509a20fa2346c66b0ce22d7c1bb8a89028e004c3368b6309660b8c16e868d0a1e4984566468d8cda19ac5b1866f16c22d5c2be867116be0ddc54484db24ae32cc65c84d124a50dde0a38013096e12cc1bb84d7067513a605f800c86ef0ddc92b9251197232cc27492548d1712cc1f14377828e004c92b866b0ce22d7c3368b63096e12cc2878bcf159a49744ea838b0676012403684d714960ddc5ab868b24e2050a345c147002619ac3378b610966)) (q (ReplayFast.packedGroup 6 0xd9c17e4bb7a3b20f1a5d9c3c71763477417e4baf86ce0be22d1c6390b452d8e22683ca965b0e4418349e58aa224bc3bb49e3805602ea3eec2a524351f460f08b2c8f93055491b412f82aa04ba3e3c15524a91efe13f8b628f63199493247a78cce49823cec46d2411128e0aa84a28f33058c8ed44a5884612923c9c47324e11e464f189e48f1b199c62b414582ae05121bcc46f06f11e0e33392528f0319bc91f4775849a08ba3b5c66f24250bf617482fc8b9f199c2e745cd8cce17322e4c6670b9104ce0aa813282630554098413582aa04d231fc6630c7d190633186408c7b198c31e409b82b2026a17bc2e905ed0bee17482fa85f30ba417c45cb8cce172a0b4c16102d10c16175830481430564050409d82b202722aac6690aa903ce0ab80f281df055c07740ed82ae03b2078c15701e1188e33286228c4f199431346218cca1882312c6650c490d56176835486af0bb41ab435385da0d4a1acc2ed06b1154633485508e271e043b546db8f021b6a000c71300011c0e38987028d6f1c4c35b46a18e261a8234dc7130d351ad63ba86b48d331dd434c40478f4e011a3aac7a70ea91d3e3d3874e8df71e9c37d47678f7e1d9a39dc7bf0e751c2e3df870a8ee31f443b8474d8fa21d32387c7d10e1d1dbe3ee876e8d8f1e74363477d8f621e6234fc7b10d3d1dee3e487928d2f1f2434b47798f8e1e4225fc78d097d129e3c184a68eef1df4253471d8ef6129a38dc779094d1a763bb84a6858b1c7416246878e360b12023c69d008d00063438000878f0bbc1e343cb85de0f2a0a5c153029505360a9814c829f054c0a7414982a6052204fc159013d05c60b1817082db058c0b6416f82c605ba183c2eb060d05460a981508de319bc90a46c18cda1b02356c15f0de105760af86ac8233057408c413b850204ea5d5c15924fd2ea63349268974b0ed41c24b1d8e822c7205ec15f017902de0af80b6816b057c05a40bb82be02ea05cc15f017104e60ad8138827b056c09e435b85e60d6a2b7c6710add15b6338856c8ad719c42b54ba38cd2467a185c2f106150d7e179835e8207057408140fd82ba03f207fc15d01fd0d76179835c8c6f19b431b45ed8cde17b232fc66b0cbd17ae33785ea8bd319bc2f445e78cde179a2f2c66f0bc91976335865c8cb719ac32d46598cd6196232bc66b0cad18d633686348c6719b431946318cda18c2317c66d0c5d0cde0af83368c2f057430b4b9f851e487a38cc2c50e321bce3df86f28e3f0b1425392230e3d1c5638a82c48e430b14390871e9717028c0394b89817e04a25c2c163239d2cd628384ff21f1073617583ef1669071e0e382cb03992e0e0228b8186ce470a5bfc50509fa32925b7c2eb16dd2de68d686e096df058c1ec4b6d82ca474259ac44b23c91d7e0b2866f0cd616f410c84bf0f1a47043ba85f50ebd1286336866b09412c9627f8503196d2c2e00784e8961319b4335845b0aee184a554c66d0cd62c2c5928b23161217cc5548c50811b01040464a918b8e16923b4c7550f4e1da23d2c6710f4a2a4426f84db17012a46338866f174a13745c147b38f3a1eca3e6c79d0f9929ee3378a7a8f4b19c433787a494ff116c3094a7d99422cd465e4a7b94fa2a4453f84d914f52d7e30f8066966b0fbc65841fd82ca07f2398c7c90e620c0e1758302964319c43368bbb176617cc5bc4b1789fa4712589c0450cfd19ee338866b0cf52c1e17591f123411e6e3d8879a95c314344ea4abd82ca470253ec6710cde29f20b9c2eb02c605ca554cc7f043e3092553cba9164214dc5d24a9189b6137458b4a7d965e29f426f8b1494df02fc0724a678e8219c43358b6d0a6e2dba513c2eb2369275e3c583ca8ebf1d7c1e549c5805a02423dec6e902e1050e63882e1059e0b7416b8c4b028631523d2caa715521364548478f8f1e12fa2fac5fb0bea019a3a0c53d0a722eea39fc16323e91b0e25f91af06051a8e4ea86710cda2e2c29a8ae10a1e2e3233dcb13170a14dc5c0408d82820234000867b0d45072e0e586c28de307bc05c46d3892a102219bc3bf03ee02ea19ac33509620cda360c2930c691abe1da84ba8aa719a42a946ad877a02e209fc15b027d1a2e65986b88c2f037412781188a9313ac276803486f30bd41d4837885c7129c9278150836b04442fa81fb1fc9051620e80cf01dd04ee33284710b06189a08dc209041e3b8a08cc43101fd019e2a4814500ce01e4336866b138627145dd82e305ae185c00980a3001a275c0da815903c60ecc04f8a670d4a04ec08c811b0fba04145bf8a6f176e1b4c14e8483029d185e3d0866b0cda12cc1f48baf0cde2efc2c0866b0cda0b8c16e84b30206289c3d083e9175e05144e189c505ae2f4460e80c501d2299c61184e90275051600781448a9319b43359247036a299a250c5770c2906d63d0866d0cd612cc1f48baf019206d21ecc6f102e10a0e8f4861680cf1e8403383d917ed01a60d683850a55019e033806905060cac0a2c7a10cda19ac17184b305ba040c0a2428380d21e84336866b0cde2efc5dd84b305c20b7414184db157a06740178145836a0fa451380c7175d01a6034814485071e8465a8bab188105165dd866d0cd62e241d7866f177e109403382ff09b20c8439f87810f8619841ec925080d319b43358b8905c612dc17080130176275c04c866b0cda) (q (ReplayFast.packedGroup 6 0x171e02f873c894319c433584a10b8e1512250c4a118d51d7e26e81688943318c2508b0909fa1304337866b05c20b7416b82cf05de1d7c25085ef0a5e2d7a3afc5bb07d61d7a4ebc0670ce219b45548b228ebf1d7c62a44a1898219ac33684a10c2631ca250c4c10cda19ac25682d7059e12848e984608943128421f8b0909fa29fc6588c7f05de05948e291d507960fac1868a7c894310fc58484fd098219bc33585bb07d6128465882ef18fe05944eb4a7f898219b43358a7e9753187c6374b5f80be31a4635812516be2eec2688b618a9e319a5afcc73024a2d7c63746a9802e1aa2599c1af00dd1cc61c8873124892cc61e68068965f088c5f04b2b98d230d40d28bd4964f017c25b8382964304fc0904b1f829a1a4c2534b0980be31a2553c36718b1274e34786d88f4b05ec0b74745a3ce31aa37bc2ed0cf919ee26984cc824b0494635405f8b8e017a301c74518b1171e338866b05c20b3c2a181c489430b5c16784a1161209aa2dbc737060501ae0ba819f02d1017e2db805f09a631ba02fd2a918d6171c02f806b0cda19ac16b86030a0631c463986f70c2a2c24903460380d6171c61a8c5905d20584337866b097e476463885bb18c60fac5ed45c7a55231ac2db84cf18ce171c55345b780be19c4336852506fe495a2bcc70103f9050e3e68602823f06ec0b740698e460bea02fc06b0cf60bc425b84b305c20b748fa8069032a4a9c19d8c35178e2c7c26684d307c2017c2bc87a50b6e274c646405fa3ea0b8416e8069032a19ec9538c35178e2c7c335866d00d6050c30a8613095a117c178808f00be047a58fc6710cd629ee45f88c50a6e2272034c66b0cda01ac0a186150c2612b422f806923ea19ec1788671001e047c26285250a4e0194047857911f614ae48785351211047e08f800c828731cc954814318d5017e03486710cda017a012c0250179017e02e805f0a55299e5d492831755050e2f78a67024a050a533c2cf05ae0b741708c5518c217bc136806b0cde19b433584ad0dee16ec22e8c6304320fac2258b2116da299c53d8c6f09a6163a533c53714cd2c360b284be954f2cbc338866f0cd62a9a55fc44b07952aa629a8b3094cf17cc59549d399560f4c65a474598de0f4c63145b78ce219ac5948b270a6a2c7a035c4c10cda19c4292806b06fe2cca2bcc2e105ba0b5c1678be718950496639863b18e101ae33d84c10cda19c429284b7070a149c03691f5095a0b5c167806b0aee11741368283061a04942db86dd14ce2aa44e9853516190a0e203830c80d719ec260866d0ce2149425b83850a4e01ac17884c9001a1e8416b82cf0af21d1405f826b05051d1633d84c10cda19c429284b7070a149c032806b096612b417082dd081a0c243a28197067603fc01845318a6212fa53dc66f0cd6019c2bf8bb48dc305a437091a702e11d1626082e105ba2d8419581948cf74aa433d8c6a8d872afc0b8467b8cf6133c338866f09e60c3c53d8c9b24da317c1c785050d851cc639887448d8730d40b086c2a4db29ec63052578ce219b4599c2e105ae49b2597c7410ce219bc3358b2f0a6a2cca8fad2a918d52c661f591f480d319c433684b705c20b5c0344b1586fe0d6a53dd2ad0cf712cc25b8331255231ac92b867a8f4b29ec3a087a48cf719c4335867b0e822c5429a8b18a55b19c433682e105ae133c293852506fe06b2955c2f918b1492693b8302989f0c0c397d2150e5d2f361899248978f313c5e6817b178d313e0bc8185189d4aa6338866b0a894a9e2678b60a54b09442f552a383d615b25f6c02f04a6040a5f5cbeb17da12ea950c2b3253f093c118529d812a024494dc1e901794a662e285a4a52f47641e5529587de0c1a949c22102e14a4610c8abca51f08940b84ded844a37b2946c26b0c354a2e11181fc8d8f28041698636822b47ac3638114a4b70bb492d528986ce2fba63ace3b18ea0704172528782ea05ba942c3b7140149fe21b80fea4fb07c42b6527b8f661bb293ccf7106263da28f4c3f323d149ce1f78304a4e3485c32047478e8e0d5a934cbfd16c5499e2a381f7012519d617686751829499621f83c8a4c30f1c18783eb0611496e5fb9212a4ab125432f5253801e00da928c2510bd148fe91f8070a49f0c94185423585f2496c0b44233846a0b24119524786260be291fc28f035d48de1f58304a44708941108deca43f0884683521b89ee13cc12a85e8a42b46dc17c52138cea0be2904c3b70ad947d639b8304a3e315d493951e9844a036a350c2750e3d015e17c80570d421cb28f2c17902d12e865d0838f060d476e11291a0a3a31ac406d51cfa3aa0f2a8e1c6db058946e68dc8358a3831b6c38851b58eaa1dda8d7cba10609467e21785e89fcb10fc1e54cbda3aa2d8a65cc231196f093c0704ca58b4a137c0b84ca186260c1264ecbd10c8132460518034976f2edc25f435587220d548dc8306990b0c1463cd1e3078d31461338c5098af0ee405d4c5184d20b92622c293027d310632585428f771eec3e78622984b0e445134c23862a0c12610c3ef07e63ce260ec3d307ae3aaa60bd03f07aa3ada60ac36707aa0bf2604c18502d12ff61f5830c97f30a4431b4bf7861e0c2a5f9ceb117df0f545d94be18f0e2f763d785a497b70f4c1e34bd18efe1f925e4c61d0a9a145237dc6fb0d0d2f0e1778000977f) (ReplayFast.packedGroup 6 0x2f5e2e185bd07f617b25eac3d3178f0f1c5e0d1dd05f52eee15a8495177316e432f4bb596560c2a5d6cb2b0ade0efc01a4bab87e20f1a5cdcb9b17560e541cb91349757451c1c8913897530c546274ba78afe3dda5cec6350b292e6e7228e3d071e38fa5cac3d315c12e4e24986110cb52e3615a865a9717150c5bfc54b16fb07ac5004b6186160c34578c49115e12d7e18e82f896630ef419d4b2b877615ba593d137062a44ba592c02902052c8e0b0816520192c762de85c3085e17b258dc31505f10d662258358961f10ec5f64b0986260bea57dc4930cb51c6638c818895e70d6c1858af1885a09c21acc359240a0f2a576c3850a512bae145811d24692ba60f6828900cd2b8617e91dd07912ae61f891ec85b70b6c16a82df059a31521ecc2eb07b12abe1db856e9553036c18386b70e712a9e32285ba9547000c8d68697234e0c14010817107d6039c10c80e293af0bb48d5453b82c60bac392872b235a469c25f83030a7605ba361c163043e1b0a4dbc5b324a11e2e21785ea8ed710ac206474584aa1daa36ec0c3083a03ba357c29904721c5a338c47900aa144c0998c2b0c4919be122857f0b9519b60ee85508cd7125415a85b90cb517d614885230c69170621e859184ae040a298c1f70179145621e80fe897710f42f644b3898a13d2172c55705ba0b8615b854285bb155c2a342d78aae14a2013c02718e90b3e0138c5084e3009c357426f804e48ba092c0270975019e01382e480bf09bc1638270804f12cc250805f004e019c2ba8c6f18c60b3c16b82dd05c2469417791e718d6468c25f91d907920f5c60340678966009c336866b05ae0b3c309861508b609aa013d1e7234a318c1778c7300be2c9425f91d916120494337866d004e0f342c84027804e2eec033850f05ae0b3c1368c6318e6017c33582e1035e0f2456b843f13ad128621f835e824b31bc639802700ce017c250402780be31a48d28c6305de31cc02f8b250f16318c3a281250ae631cc01385150c3e31ec2f885f305de017c592866f0cd60f2c1f592910b81009e8d28c6b18c60bbc63986dd1546009c2fa86710a611b763a281250ae62ea4639467187d64a5a28ac4b318c60bbc639805f164a19c433689b70f121df428a81c986c20d6a013c745024a2a8c2b98c6f18e617d46358c6305de017c59286710cde19b40138c670a9e26dc5dc84bf23b216041e44027824a19ac33785c109661d1455186dd059e132417981c90ce20b8416e84f509e608bc05f802703292a8e63582d7059e09b4338866d05c22df429b81c5161d29f601d812c8e8b017c3a28c6893af19ac2fa85f316091e868ec87ac8e8b1d1463989d70c3e1e824ebc52f05c20b3c0e28b1d13ad1e860e4866f0cda163c637460385d21a0a259cb2709660f8c5848c610f42180c53e8367181a325c1058c7694fb19bc3368b97249a2e524eac8c3117e143c44c49bb891e0aac9184971855619023e0c3d317651a8e35182fc8f7b0bc426647418fb6190239ec0a300651b3e0998bab0d1e1b3a351c1610e451a1612584290b9a19862a9892f0f81171e0b187bc8a2f0bb48eb43d982c60fd411283d8896f48d403841c98cd619c42a181c8895b05ec39f44a18c3e31a20e4c4a1039231821c6c00f1715072663581c91612134462c8c6f06ce0b5c170805f035e12dc25083830cde19b41c68aed0afe2baa1c6c4b70942017c1c189d505ae0b840d782cf071a14dc28781c50d090e3625b84a100be0e0c25641c980be31a40e4838d1925072628b854f0391145e1c68c8c839312dc250805f0706171c55381c8871b31ac2e38367096e128402f838316c207261c682e105ba067402f8671059e2ba4595800f171607243518741163512b6338866f0cda2e742bf8b9a872711341e4438d96120e345538b090a2e31ac2a784a1187a328c2688ca9041e303a1c6c393071a19b42568b8c8a2f0e4c1c686710cda2e9a256c4a1164d0e4e554838d98d6128402f86710cda12dc1c1838d13aa0e4c29a8b9c871b0e3425b84a100be0e0c6358517072a2bc458484b3095a0b8416e82d7059e0d9c1b68beb17ae0c2c920833b01461cf4039439398d62c2425b84a100be0e0c570851705da2bc45bf830b061e12dc250805f070619c495589710e450e3625b84a100be0e0c28b8b0918d6135c26889bb15c20e341c984b70942017c1c18671239619845518aaf06ce2ae2330c05f0ce20b8416b86611726144c0d78afa8cc319c4337866108e22ae41b38b9b14fa09242108bc118852ae62c18c96937719c433680670a6a2a9c5ce451798d62bc458484a10ce219b461e8af300ce14d44dd8ab906160c3c6438517194613446548b23175a0f6c6074b23894230f4643816100be31ac5bf8b308a2f128402f8b7f09ae135459183cd05f61c9c0b3877d0a2d2c8e336866f0b212b8629a8ae095e7128461e8c8700be31ac5bf86710cde2bcc65484d509f60c3c17481610f0a46dc2c182fa95e712846438c3d15e2017c6358b7f05d20584337866d0f0a46dc2c883cd17ee0bea578c4a118d646a416b82e100be06bc25084b7161219c43368aa915e62e9c288838317192aa616b82e100be06bc25084b7161231ac578851315512bc616b82e100be06bc25084b7161231ac3388af10a1a2aa61c186a294ff0f4c17d4a7d8ce219bc5cd857d1725)))) (q (q (ReplayFast.packedGroup 6 0x4d1c6ee8ddf1bce4c8c92351e3a3c60f2a9b1d349257d1c9e1b3872718294d861e98e7aa6bf3024285c50b09c54d0e1e99342a6bb0c549adc3d526854d6618a8302a6af0f4c64dc44d008a326a9aac44d008a0f5c64d5291a52200d29a9d33900614d460f480668ebf0f5476745198ebe14625bfc4d309a219145bf8c6aa69f0fc418344d586fe13529a6c3d307aa3c1233cc3f10cf22eaa9a5c3d307aa3b6a9a4c0a301214d1e1ea92b08e8f0d84570467f8cfe2eaa393c7470e4d4d161ea831326870bec93b933ea6830c4c36f91b70ef205a4923851109c54cfe1f88304a67b07bc0d7533b87aa4ae299cc0fb01fe10ec01a53378b12185299ac42b07c54cce0228df8a6631cac8ec9261a4c20bea997c01f240e138a996d31306b51c8e280872299c70d9c671532b86ce496a994c1f103ee01ca993c35f264b12442304c5780de315c03b4ba18a0a2e82991c4ff0e454c8621583e897832eac18a8bc08c3f187c300531f86260ba4034531d89824bd298dc73906094c661968034a62f0adc2de5315870601da989c37d02494c461118deaa61f0a2c91a530d9c561414719530b89620fa2984c6450c2537f61808dee9bf737f4700838f1bf54c1e7158e29071e38ca982c3131c514c0e038828f00e54c061048e6ca5ff07a405d52fd856e197297dcc510d261f120d4c1ab0352019a97ccc7306262f02956c2fd255a0f2297bc431006d4bd632285bca5e711341ab52f196464bbe17485010e463052976c2550bd94bae193830aa5b30c3c96c830897870fbc5db45179cda08247224347897e1e3c395851705fa0d1c5e152e986520ff41844a9182f62a42973c4350bc94b960228000a5c711346394a91844a05c493d8a90a5c3124c2a143c597620f125b0c35f16c20d6a96fd1d91fcb3f941af5249a4920bea96ec4c509861a3296bc16105d24b5c1e352db85fa1ca48ea84a107894b661f58bb6a5af1d5c8db92c905f94b566ea83db1c694b4e19583088cfb1134022867ca5a30bf41a383c8a59f14041b386a2a59b31fc3c752cb87e231325cac35117294b261a2834919354b1e174850114d70d9c53552c5836e1e92961c44b0a0e31ba960c5d70b754afe70292bd9bc6389295dc261089e2db295cc3f125554ade2188308a56b07ac0e152b389521182958c35b06be0d8421f8ae0a45f0d6c917835ea55f31bc35192ad887e0d841ae52ab878e1d5c8db81c905f948be21f836117292cce0ab8b3295e72bcc1864b2f82ca2cba5dbc2ef176d484e17492128fbb198c3ee43df88460f7a5dec15717792c460ac8b1093cb05644f251a582ae469265ac15919691d760b2875c80af00fc02b4c25808630924ddc15313751f4633387d08e130a64917423b84761c220d3c1db034d4aa60b28c868d5f09d43574b1782c22c5a928c2e923750d5602183548f8f0a1c3e347a782ae1e9a903c1e324a1472e0eb920698ff0bac63f46dd84861b72338c2850ce11cf6007873c8ec710a43b14c4f8766472a0cdc479189d06660cd82d903312fae2148bea8ed712443b552038aee480a553c577154d1e0612a87808eeb0acc3ba51e78562479a5f3c2eb17cd1d1621c87448977095c25d49b7885e26da298c3bf0a61145612b851497270ac45c94c79a4e60fbc63c52a7863a0bea948c25301fd49b61488634a4af155c27a4de38412081c6f1525385960b6411752518766027494191caa49b0b441698196a48b109426c85cca48307940e1460d851a1834319523b82ae090c38b523183ae154a917c27504721a1a903c5390aa5397672a8e67071e39728fac1e723db0acc0e147098552107406885a102d608a607882290e121ae28f3c61123af124c32e4763849617320d3c053034d0f7e06280f307be1d8c35d419d80260672203c40706112ef6214824b1779474e28d84cc9623078c1d98b10a397078c2a849e583c60ecc4f2463b8c76169a8e0c37f06b932d61238cb4a35f13442e884f2a35713442e884f4a353090c25251a5849610a491d51a38a021a0a8a3c57f227125c62478970a2731eec2e74cb5802a077c62a80f299631c54655c709044d0fde38e876707ed32a634786869667033411e91c302a10b5663f87390605057e06482fc82b70b7c16a815b02be2cca651c30b061a0c3c1f58bc6982f307460b4c9b8cfe0f2264bc491081531f60ab815307e2035a08ac15502a60452626c2eb062646ba5e5c43702052f166268bcb02f62f12626c179030a3132623cc7d0412311a649c0b924a602ea646c1ef0179321e020800098ff058c000467b8ae619ea63dc29103ca06b263bc1b111ad31d617c8341060531ce1ea83c898e313f43c246a385d21a8a637c2ef23ad300e14e82652382053a16dc2db1862081c60146798cf21d62635c6450a8531a61f1859498cf0fc410f8b6c98c70c3c0ba84f898c3057c0484c5f8ba2163a62cc131029a32cc3644c558d7a49aa628c48f0556053a627c2870c451a0634081fc989746dc06382fa98870ba40964c3d8922117a61ac44f07952c8605f8b2083670cac18541b183620b4c0d9405786d2015a607c037006210b41de8124981b07cc0f38092980f078c1d985528827131c2618592881f104c254840e97ef10b42044bed80fa0a9c0a8436586c60d9438e4beb8496172a5f3c2e905da459a5f0c44f07912f6e219842b0611) (ReplayFast.packedGroup 6 0x134c7884e959d2a134c26791589d2b4554268915c9b8f371c11a90c49b8f081c11a8ed29b47191430d4b17885a00da11ac235162e42fa6cac20f22b935861e98baa846b2c5c17592df099e134411a8d611b2a0f545918da3007a477c1b9915d041e40b26d1c789041e3ddc05f8fe09b2b0bac5918eef07a63bac73c8373017e3a548ef4d61a676358495c4235846a36546d1820f1b8d4c8e7aa80bf1f8d4b7e58b92df26464d1c99751e186e64782997cee916464cba9a1c03d00014cbe1758e791d0a02fc0008e95807a3a52991d33b162e1cd477452df962e08d49a38d948cff0594175867e9c1b0f5460b84d11d612c5e70684d1162e499680e922f201d491e18993429c1b383458b900e9c1b2c5c7068b1709a6491c9a38eb2a48f2c5c96f926506e6491c39491d51d4e1284639526585d63ac41ea92b91e7e02fc7d9803d24c94b7e58b8235268e3642932c16523be00041b0876124ca0d7296dd2590fb1478e1eb8baa962f478c58b52af89a6437a93cc209040e3b6a8f1cfd7040e08d46c98ecd007a31fc7428ed509a247261048eda9faf081c75d4b0987a62c2274fcfd109a23f5a6bfc76f08a52c5e1038b1709a235fc1048e9e9aff3b3405f8d7f1bb24ae26bfcd7f1d112c5e1ad82071daa3a4c1b080bf1cee2c5c7664303a39239c211ac303046a43128e8c49308c108d61818235239f44241058ed29d471bbc8d04ea189fa1a0a3bec45b06bd1ba63748e70846b0c0c80a82ff1d421df41ad8ea3164608d278bc2071dad08d61b084d306064d2486b82eb0626491c39584bf220a352c0c282349d470c0c78b4ea19d420c0c80a4ea186063a8c78b8ea11ffb42fc78cc2071d993a8659183131d423f3a78bc4d122053a8e26880bf2206435c7428689218a3d7473890769d4301040e492129d0b1cb40e49246811701049a7814101150c0e181900f06063a1474dc207217d3a661f7822102e24b7c3774e7182f639c2746c3f125bd1bf68e886fc9d0b0c0c7664d7da3e647a25d4c0a300dd1cd6189933f0e6a47545bfc3f11fc91cce8d6934e81171ccc045450b9cf202fc74a44d5817e3a4a181c35b268e0bfc2858303164613545d48d7d182e0bac1b08b7f1d0739cc05f8e8e9afb0fc406582ff0a160c0c26a8ba916460dfc75b83d3176e35f41af4e71843e05c26bec0c11d66116c27f8eb897532c8c1b082eb175235f41ea82fd0e5a00040208ddb017e37961078fd69bb7083c7b14d7d97522c8c1b082eb1afa0104000872d05fa0f4c1758b23008200043b0837f0d063f941f583ef1e3e13f427f93691e4135f66be8d7f017e082474a4d7f841239e26bece89017e3a7a5d4c36107e24d2c96d4b1786261cbe397933e86070c0c18984d106c20bfc2858b171afa2ea41038ed497530c4c59182eb24f202fc7748ba91fb935f6189836107e22fbc76a4cf98196030206bc0d701b608f40794bf38ec23f9258bc30306262c8c268836105fe142c1758b171e7e02fc7588fb317530f545bfc04123bd2c5e268830306260d841f88bf28f134c8c7d6469787fe2a9a181c2ff0a162c8c181837d06fe0d8417582f924261c943958041235a12fc99f830507de4d1c34b84ff1d3602fc742469786be1a5c738845b1d191a5e05f8ea316fe3a82181cb2309a20dfc17f850b05d60c0c34b831320564184831839709fa12fc3c78737269e3cfc05f92a91f651a5e26882ff0a160c0c1bf8b2306c23ff229dc3f123c64cfa181c37f06c20c0c189869722ae2c5c1cb831316460bac25f92af0d061cdc1ea8041269e14ec93c469786c20c0c1898b2306fe0bac1af9347087e1a5c55c83971e311a5e78b8f1909fa1e3c9548e830a7702fc74c430396460be49098725008246b499f8303072e4d1c74380bf1d39142e1ad837f0efa4d943c484d10d2e4d1c285934919f1142e268837f06c20bac59182f90e5612fc2858f1717520be40bd853b2231142e1b084d109fa3c6411a817b175108d617c87250ef6142c11a4cf996460c541898de51ae92ea61bf907b09fa41f258bd15709fa455234bc37d06fe2c8c0249349162e0d8417c87250e52475439686e50ef61a5c8db835f087e14bc17593470f0a0f2c1f78ba919f2357c0c2932e9abf134478b4cf99bb6134476a4ba999f213fc6ab8b7f1aa92c5e18a8313268e134467b4789a6ca0d6c1bf836105d62c8c9b184d526ce0d7c917843f0f122c5c17c872b268e12fc79084fd1e3d2c5e1758315060235f46bf91cf162d1e265d487891a9e08246bf84fd0d460f5467d47898f12358c6af84fd07a61a8a9b3c37f06c20bac591922f26ce0c5417c87250e5646b418283eb07de4d1c25f8f1f09fe4da67918f2518d6139c5535367a45e4d1c67d4ffd85d63ff29b2d3471d4d4d7e1898d26a64702fc79a4ffd85f24d1c8db8eb518e23aca706cc172561382681581811ff9379e0bd8cec9bcb35dc27e92af07aa33da6ecc3d31db535861e98eee8f1335848b0831507a649223becdd91c51146625f87890f0a1cac3be86df0a320be26efc75916da1ac46eec10d01b537666ec92be9bb706149af4dd986b637647068e41040e376a6ecc37d06be0d8421f8de71bb2389c17584d309a22c8c9a38ddd1bbe491c39491b723aa31c41e58de107de2dfc6f24de79ba64d1c7044dd99646379c71d82071bb1379e17584d309a2)) (q (ReplayFast.packedGroup 6 0x40529aac38102494cb619d830aa59f4b3c97952f98a0a1e3a979c04521854b3e7b98e24a2374b3c88d52ef808a43f2944d28921f14b8e16880fea5af14049b152d185b62d821b7c31b06de0be28dcced72367134c76d515597fe0b12850d15521d5357e37490c5040e1ba47694b95a20a134c88446e996461ba41e991b305d2357c9688b95097d357e59186e907a6357a374d0a109a640743748209041e3b2a6afd2d723651ba685084cf09a646cc374907f23724b4437791131ce24332374c6e902c24284269823507aa081c3e0913a8dd3428426986e905d23b1c6af817b0d86433296bc2e925ae477a96cc1610f830ba43e052d18e56476496852d780024b243c75249859606ba850d24919464282944c50522312e569648b94a4c3058430152498dd20f5476b52479646000290ac4010619478e28284be86bb116c1ae51bd9ee6134c95e51b3a37a404c37490c3041246ca8ded2b123731ba41ea8ed709a64d2a8aac4d321dd453e1049010a1431ba411a90ea982b087c85046e9982a0f5465186e89d2b2c8c74a46e98dd208d48604e9585d23a5425f514585d2321c7d94c1b87a6306c5b042f787d610fc184835d061e0d8417b513186be11549964c158dd23b2a3e0c0011f651ba60b287c125de1ba2399c2e923bd1ba675381650f82140439982e90dd23aea5c1c44d17051cce60a8732822f045c06981fc8e870e4c1858743061e4852897d1d90f693f7e0e185469ee731845b047c18f824d1c7b990129f671d8439692609ee7081c3e04e9587aa4cc2034c3d502ca0ba496c8068982b08247534b2d87e62eda584c0411d412bce13090f28973043c1e5415ba2421344888400380062d841ad84b902b60e2a535d0ef09a243a23e0ced1019603043e0835f08ae0b6c57947c1846a3b3a399ced509a23b6a285c32907f60c221e2c045089a14048de4393808a4bca11aca6b072640a43998393078a29ac11a9027205a1e2475484d3099e40c4811902b0a162c22399cc1507260f14535902d09a6133c8189023248e40aa1c9c3c51f661f041e283928a171ca48ea92e287270584535823505d60e4c8978ee122564d54596439382c229ac11a82eb07260f5428584d31ee6492428584cf072629ac175873326aa3a527b9c20f2291142e1c983d514d608d48a28f73017e3f7c226850b25f23a52285ca6b046a45141759354872729ac11a8ee51dd6134c2678eef1dd22c2439491d50726142a3e0c7c1078a3ece7d9913109a6083c5359150a26329ac8a74fb394d63b9a3e0c7c102c20f145358fb3226244bc17583d723c619d433c8761069e0002898cfb314d63b82897d13109a644ca7d9cfb30f8205848aa4b1396264d9a7d9c3c50f820fc40b08a6b1d2a3ecc1e992d70ce93ece89884cf225d1f067d9823514d60f148a284d3099e4524895924722851c9e1eb83c8878b0f145358235204e14043e087891d520114814844d0e4e408a828c1f703ea00d23e0ca6b078a40a411a83c514d6409c1f88ea92512408a33ec2510bd90f1611a8a6b078a19f489587c1165b3da405f8fda8cfb2cb41b3850120a229ac33e90c4a0a329ac991467d82c20bac33e47339ee202fc7ee43c5878a29ac85f43c594d62cb41e283670e6643121e2c3c5182b29ac8624b2d94d608d486147c182c24142399c3f10f811cbe1c891b9165919d61f89370878b0d9c0b08a6b07e21cbc189937507aa305433a83c50e4a0d3439953759dd2134477753739f6202fc79e532f89624c52535ca6b265e403a9b8c2eb097e1cdc8ec934f07960d34341536f8e9e1dda9b6cf671ec2480c7b244d589aa39da957d2af21b54dae334866709c146ce8d990f8a6d31bf40fe536787e22d8a9b1c4fd21f533e60828cf8a65f081c5358ecca5973cec05f8fae80d305941ea8068a2bb0f545db4e838ec6497c0784dc786264cfa535ca6b1d064574965820b1b8d4b7e80c84d320394b2e1038e82a2bb3a0c0b282eb07aa4574965924986260bec394872b23aa12fc639834b24914b2e74192cb099e081c80b52cf899e134c88952cb9d06082c535911ba21e134488d515d9d0608d48ae84d3258f082c87e515d94d608d487c4e839da629ac0b2915d1d0645547418ed71cee134c05f8edb1d262c248ee8392a367134c87e515d94d63b542678ed6a2ab0c4c1f8853b22aa0d446264d5f9abe134c2678f1a9abf357c78f515585d646cc99f4e9fa02e134480e4cbd87e232f21c9c3d3072529ae0b28a6b1d3e41460229154979b0bac5e64fe18412404a7d9c23521e93a7e11a8e83040e404a741c2351da138361e9936294d7059411a82eb1d3e38347d7850106ce3a0c2688fb51d1e0f6c5354e8382ca0bac5e68fb29c1b3a7c0b28e0d041608d47568eaf183a4b1a706c0bf1d3e059411a82eb1c1a0c4c74192df20964d6c79d4e8382ca08d47568e831d5e14049654e0d9d3e059411a8fe11c1a4b1c82884d120993a7e0b2823522ba4b3c74f932f1f994b3e8ae820f1d254576967820922b94d8e1ed8ed2a59f0c4c05f8165046a4cbc7ad90f526b63b428aec165046a0bac8ae8501259e12fc395936309a24d2c8845363a206305476a532f85d64b7e28083671799468e1038ed0a2bb43dc26890fca2ab0bac8d150599d1e00f46c84dc7a0b6134c82c4235846a371c80a4fe1a0b6134482b4f119e2a) (q (ReplayFast.packedGroup 6 0x2c8c174821f257247148d08b350a0e06dc9c682dd21ed2cb62fb83d51646477462690f104460fcc5969373078d31362fb91dd0006002c0048c27041643ba597c3b7193d17fe33186650bfd17de765860109aa17dc9c18b2305d20fc45978ed71dba088c27f84bf0f0e2af48ec87af26f52cbe001800b001213342b98b2e8bef3b2c9c1860109aa0fc41748c4d0bee135459193ad1e1d313600580090cf62cbe9c183f11bb2141c9d345f79dba088c2fb83f11646000c1748c4d165e12fc2e28ed50e6e155c9d753738eb21d843d787030b4e17e49454f0f87e219d425f91d9079610fc1af8f0b1e1e088c9b953af89e60c3c99f45f78bee1d643b087af0e06169c2fc81fca74f3b6c9d38ed0a75b140c76c53a787a64ae26eccb231bb22eda64fc1f50ad917de1f983cb0bfa17dc64f81fca7330fbc1e346018c023b7c868820720414e56396876125593e36022844d0eb91e668ee90f28c031e6428386011d964d1c86147998c02113c59193951d9518063008ffb1fae18067c6844f04c21e649cc8003001600243008c27203d4e9665981508c033e3422782610f324e640058009040e180427f8edd0cf63b5a300c2071f1a113c130879927322c8c00182e918de47141e686010ae63b729cccb2324f24e641058ea6a6870ba49a1539985d23b6c1ea8c9b268e43f2913d22723fd4e561ea8c6e9f1b47749ca8ece982b15cc2e8858c8c3f13fc30f47c1982a3e32300c7cd0f8218029cac44f18e6475459191dd05d24d1c9b391c4a7074774767537d889a44029b3d0f30a0e43928c3c44f230d4ace95983e2a4d318a429244b9897204b2897c3f3225d0d161ea82e90ec21cb43c78c73068a0bf26cec03f1b39477e0f980baa25f089489751dd80d24dc476551db8ec249a28e3c2e923bd12be2838f668183155c27b4069818201a496340eb8c524e0a060ced300d312bc1ea93a100d20ba48e380cb018204140758207203d03ae10f816507e60f1c3ac87610d62469c3d78703000247a406c91db02e2169c9458153053a03ac04181d30cc6314410191c2a38f081c001800b0012407c26692df26ce1c0c8e3820b203a15d43c444b987e612e23d9c24d046112e635a91d9097112be75393a102ca000c174800b0012477410f939907e6082425793a925764dd402284cd26fa3dcc9d38e38895f4774753939904120fcc9d0821f0196059400182e9001600243d98edb1da24e942578edf26e63b623d9cedb0f664e942838edea3bb3a9c9ca91dd1da14e5626a816500060ba49ca85071dbe47269d291c8a70716549c1858ea75700dc01981f3032d4ea61f9822302ca47ac3ae86b3237e036c088928aa74f4e9471a53738a064dca9d2c00b00122f629d1c57524194e8675d82071ff54e7e64d9012a3bb0d7c1ad843f06c247728efc50527290c6e0b282e90d861a048ef92130eba05f40bf825f04ba0c6c9cec3ed26ed4e6e3148594a73301a476e4bb1976231ca897c44b0c7644bc1e5539781d203629cac4bf23b249a29c4c1130d0501a6968806927124b1e1039014a0db15cc9bf4069a712000c005800900d213342bb8573258e141c103820b20d901a60349388a72701140208e5aa72343d4283910ca7134e24769538f87a60bde0b282f6a71b440428190faa7172cd488f468182ca1a02928c261223d1b160b282e924a247ac3ae81178d8a46fc08b53898012000c00584cd0ae64d2c65147658eca0fe29c3c0bf1fb14e16001800b0012483a857c44d215d4e0e21a83e2a47348e42e54ac184462b029c0c21f044642c29bfc3e324d912e625c91e8a6eb01040a0937523d54df6880857521f9300e08291b88f670fcc1108161239a1e3c25f91c50d061adc34491d90f6608048f491db0796169c24180830bf6300a9bdc3cb0bf6169a8eec30b061a0c3c1f591dca6f349643f3537787a20f3c38f53758d66036a9b9d1c50f6618ea7dccf49017e3ee2995c0431c294b7e7d580bf1e654b662b9926ca59f13c43784c61a3fe16d60a884b58d261f9a257cb61061a133416682df095e12d463081c3081a16d42a5526d8ba2164a8dec00b001249d28dcd327061946ce2e885baa28b49b42c74f1187c6164a6e9c2b10cbd2ef60228602972b14048804ac19e5e087c7e147c18c3a16523c4c26120411ba610f8ac0800708d437480031d9d1ba611a86e900064302374c207046a000c80842f785d2326a001c0031d960bdc00186e900824b3a374c6e900064312374c3d525b2000c76580030dd21e24001902907aa2c8c17487c11936409a3e0c00320520f545918f73228a381a17bc0030dd24c8a001c6e90006135410382f68e87199c5de42f7a6e2000c37493728007059400180450e861f0417b8ed28e870bdc001804502ca2e548dc850106ce1d0a5cad32b1e210bde10582f726e22e5217bc003008a0594995400380064dd48d983d326ee0bdc1748dd3255246f26e9d37523660f4c9bb82f71ee64b7c1748dd2a6ef4b7c76851b3a5be46cc001d2df00063b5a9baced325bf000c105820725bd0bde3b0872d07920bdc1e34003a6ea14240015375a6ea3b423e0c3d30f814dd687a937187aa328a28cc2e906e6069428c51dd8796477417c4dd3a552374a9b3c3d51f654d8e174816323bd478617491e08d03087c3404d5f863a484a348c5cd0d220c82374cd5f0dd2) (ReplayFast.packedGroup 6 0x43cc130907305ef087c0fe830321d101ae03582f7021e0ba437e9080821f0ba4087406b85ee05941748b13021e41d417482f7021e01ac697935d1d7501ae17482f7069e1284087803d1b56010470a857309a23fec3e5806a89430fc4250875c80d7028c00783f117562ecc5e3875706c20c3c36f838d00d600d2087c3f1043e13ec5d88113021e4da227dc21f07e205948f5875d1b921a021a7c2e905ee059458983f1069e43f41e98d610cfe1d643b090750d621c0c10f84b8869f0d3c1f883d31ac219fc3ac87610d621c0c25c821f04123fea25ccddd03f90d3e83f821f069e12845d8434f98fe1d845bf42f785ee13ec174861f069e0fcc08684b91f1a41d225cc10d02ca0fcc11193751ee63852086c3f302ca12e49d487012516043408986b10eb20f2a1a7c0cb04664204268816505d21d6c87f85f7008a4b941e686810e9609841e29127069e44723adc21f05e21d6c89391f11ee638dc0a088768c3f0bdc27d80cb0466103c87883f30446248495d891f23e243ca17bc61f07a613ec17b8fe107a61b141f992aa8bef05942fb46c584163b72086d1e9021a4ea230fc4fb21de0ba4892861f25de4ea230fc16507e6088c9ba8f731c6913ee36284fb05d22ae426885770c3d2ae627d816505d22f3c55c935720392ae60b282e926ae0ba47c683eb25a6354c83f804505d22ae25e7c4fb02ca0ba49a68c9a8d8b13ec174938f0d8a13442b9861f8f96187a362c2e90c3e1b141ea8f24957305e436146c5889a011413086c48c3f059464d44fb8c3e13ec55c9013179e13445fd4bcf8aee2f3c5fdc20921f92f3e285937e9573187c27d90e48b4b05946438de289f716945e784cf019613ec55c84d11ee640741e9816505d23ecc6438e0489f715dc25883fb0652175c2df85bb154e494c32484fa957316945e784d1157113ee117856d049a13ea5e7c5a50aee142c5e787cb17f52ff66188b6097f73dcc0b282e91f66321c5f191312686360a5e7cab916c24d1c5fd4ab995720f5460d4bb7838e448483f8e35028206ec43a4ab99f6608240b28c6d22624d0c6e045a581961ed42e885a5154e2ae42158c9706bd2ae62bb84d124d916963da84d10aee1f2c3da82e9157243b483990eb043e13f42d24ab989a218a41a247c183fe4dda3dad14f21dd187e30f9101020a46e4879461f8f6a13443e084cf09a2135c6018261089e187c5f083d314d51ed6130844f020a1ed423287c10ae62ae417884cd00be24fa5d0c141111d2ae62b982612136087c0fe870123b22f843e5c3cd24d91f0655c8ca307a642b43adc21f0eb51ed6130844f020a1ed41798c2700be24fc95992d88f6b300c3da475b97fa4aea30fc0cb0eb61d843e5870303fa087c3e0861f21491ed613087b5043e07f438091d9269a2f8255cd0450412460a3dad0010412429233cc2f3001916960b28c6f27122af226ac3a90f910d162b98c5e81af169406b932309aa059406b85a50cf241543da83451f711ed610392ca86930ba45d04345868a0f541a3834918fd1dce314852c8edf155c2794679a68e13562d280d709a916962d28ecb164619e41ea82e91936430a33cc5a50c034d1c76545f7993643fa075c57501d5169630085f70b4a0f540b282e9273d18069a385a48bef081c2d2cea70bee000c8e444bd859609aa1e8c7610e5a0f4c956434f8aea4e6a06bc2e9069e0f542d284bd20aa0fc45f792c901ae0f442fb8bab0eb246b46e391430c02083c8134601801600248f891488b4b41541a783d51de50f4682a933b069f3b2c06bd05507e233e417480d70c020d2c1a783d5268a4d6c33c8bab0cfe4ae418887590d621ebc103905304160f421a7c2e920aa035c1a585a5069e3b022d2c60120aa0fc467c85f70bde4ae439a8e8d07a60f3c38087b50ede088c94585a70b4a0a7c12285cf04ea2f3a3b7c00b00123c748f88f22869f0ba482a80d706960fc42fb821f0ede1dcc1e98bb726e63ab21a5c3f106960d3c1a88ab886970594513834b0eb92ede00580091e1247c478647738cf219fc1a78ed08edf41542fb800b00124ae439a83d31daa47c476d40d782ca41541f8915d01ad0f4611185a70b4a036c122808525f6173a06bc16520aa0fc467c85f70bde0ba433a8bb7238a12fc34183d1079e1acc8ea873718fa0f2c9a7933f08fe0e8c18a84530ee61dbc92c86930d3a035c15f8085029d41568ee905521810d1e1748346a0ab17dc8ee8003001600249c1820b17b243ba6efc19304b13726359811101b51bf61f8822327522ec4089810f0dfa4a2a5d8c3f11bbe0f2a3ccd14b22be2c546e44601a70a17da1a4c3d506a20d245d845f78c0217dc9c385f70f323d9a779c3f118991e662fb87991de60f548ee913f07e22c8c1748bb3176e4ae4964914c8f332c8c3cc92df07aa19fc5d591d5040e19e42fb82e9238a4ae41a79054979f2f3c1325373862605ec5b752df8bee3b7a596c5c509f11e663cc85f78c022cb499185f70c022cb496f45f7840e17da787c42b0b7d03560a9815701a931365918bb6965b2cb42fb83d516460ba46268bab23b212fc95c8dd98a0e430a626d1dd21812cb659185f7165a0ba41f883d5175647543ac87af0ec21c0c7878c4d1bb24202787c2232516169c2fc91c49bb34d14105800b001241fc93a9078989b17dc1ea8b2d17561d648d391d5268a))))) (q (q (q (ReplayFast.packedGroup 6 0xbf48db87849e1b29bc784c0e1049e040a779d2d725111dce26987729d5b0ba492343598a0e0d62751c0c314293a8634a86729d1b05e48f781709c6f0fac6b046ffa3421bfc1824e1d85d637740b74a278112289a6eec12d0ddd35861778d609b9347546324dc7825a3a8a6e0d1ad0f0d358667c83ca9abf070c2a54a6d85d629b2697c17902dd33e6923876094db491c98d4a6994da2d140678a6894db03440668a6c9647065427b46e3825a1b8a53ecb2314f92dfe5918b7e97032c8c5c046b196461ac25e1cb2317852c4e5918b1286932c8c1a4434796460d1a657cb232685329659192cc8c072c8c3014c9b96464b0a5decb23177932565918d5e97072c8c5c144c196461302648cb2323c1128659184a08a332c8c28c4675964619d25e6cb2317990fb659183ec99132c8c964468396461a0a612cb23184931be5918c6e98e32c8c63849d79646275a37bcb230ded321e591925a8cef2c8c33b4673964619ca63ecb23237531b659191ea8f1f2c8c3c74c65964647123c2cb230f0912fe59184be8f0f2c8c3c3408d96460232513cb23144d310e5918c4298bf15dc9844c5d824609aa62dcb23242504b6591812c8e672c8c3994c53886e03f2624c1f3017930c670e8e23071e386a617c42b0249306e245866303c614d490c4c198b7e196a60ac6090cb5304611c81fb0429302e6058fef230e45f2605cc0b231611447f84c0b889a112c7fa4771867e11a438d84538ee2114a190c3010641300e180839c9803079c0184bfd831a051c3e2482b905620b40064bfb851e06b25f1c2b326a12f660f781ac910f221c442800c90ff21f443f800c8fa71f4c383821690e721c4439800c90f721e443d800c97af0a3c030813c8d5b01843564bcf80c604f25e3d2630b9d2ede1dc8063070d1dbe1df876e97672ecc6448c1107b632ba5d9cbb318160f5c64a4bb387a60f5460c4bb182ce2c225d7cc531802081c6174bab854e053a5bfc2ef02592dbe3d791a7235a0fbc1108ca524e52d86249812496232c44599cb33089a113c8b84b33a2ea11448b74b119fda3fa42258fe696132c247db8fb108963eba584d05f08a2113c8254ab9a1763f0422890aa94d729ac8598fbf08a242a2535ca6b089e112c7de4a6ba15e3f124f2c52124f914ee29d9093212e0f5c75f49bb881e1034216830a8fbb15fc3d847c784ea1f1a3e5c3bf0add1f1e12087148f830b4c91a476f83ee02e23aec69502f2312c010475b856607ac03347578872179239ac3fd0e5f040c06f4723899e1dba0b0c161263d1c5e215849102491c0e18584088e0325dc63b850f12e50d5e01f836906ad1bf627981f503291bd621e80e08ddb4e8483746e98246017a1c9cb63240a0e4a370c4950c351ade7fd820920fd14ee29d907e8d631c8c5d74681898a486a29dc3db1d7507f686e81bb20e1058e48488c90a1e2432075c1bb21950006000873503f9035626980ea8003000406a81fc8003087c0fe83f105d2058c1038bf30d6e1a2400080db234206dc04180951ba907f60fe8116848f00ec6d041fd840e03669688ece81ab0fc410f811301ae2fcc35b86890e06036406d80d5234205c40fe8247054e074c12d827518663eac34381290dea10fc0c783150a7519fe18a817916dd187e1038dd48bef081c67745a585462cca27dc4870fb9130617692f88973010c39744a185da478a1f6c2ed25c90f7e23983de878b0bbc3ae436f8cd227921b1c66916210b5617582d4868b198c4dd431b8cca1f1a17bc4d106890b7e2688c1484bf010c999425d874a472a0bfc4cf24ad05f60078c9082cb10ec95b411797fa404208ac45706bd043e0868113021e0c4c9a2853b089a3b42089c10d0e6a043e035810d021e41e2086c11305ee0ba418d8045022a0b7c18d811505d201140358165021a19dc88a91a71ce2407a08ac2e9022e098408a90831892059490a91c720fa0c341858c6b07f60eec092411585d2045c12e825f04c21134022806b02ca4b9464d8677022a1d2c1e683d507a6469c1e283631ce21b0c0bf817d042e1c14619871686c7445c889911b221e15dc9cd434f851209aa18dd1a320250c0e314861285ef044c035816505d24394022844d022e097c12e907321d2317462d86c30636326c7c6824102fa0d8c9ce42cd82ca1ba208bc44d008a05947c691bb022e47aa0d1c4d317b1044e08981a3059a3dcc2d282e905bf4ea484042cda0e6068e08982e9021a056e80f82071db9044e0898bfd2022044e03582cd0606044c7b9815b03463854020816505d2082483f84d320fa3a8483d41a39ee613040d1415b9ee61304035820902b6068e3228c6b0a9607ac0e182c905660abc5eb93372639056e174816502b639c40bd91a70d861e1c02092bf1c66134c27e8e3082b7446c7178b0902b5044e83982cd00d60ba410f820905ee29ac62e8c5b2142097c12e8e7102f61bbc37686c30dc21ad439591d9237e044c0d184b906de0f241f687c0859b0c0c2bb834f1ee6128416682df09f616960208e1489f73dcc0b282e91c2a41f49548ea1272a41ec1e6939a85bf0c0c1a782f3241e3dcc16682e90b4a4e541e98bb6859b19145b0854b059a0b7c0e144a19ee615dc03582e90412128427d8041007a2f8c6c191310ba62f6c2c944fb8d8605ec6328b60894331b45b0434f840e3b3a181cc0300d6) (ReplayFast.packedGroup 6 0x9b240cc30b0012037c2078c1114d239fc7478c1f10313a3e06780d110ed39fe7be8f8b063a342a534c40f14d222a44aa812b1e7205e46854c118616103c5ff8bb1182244fc53488a912aa04ac674c17919d12cc600480df024609ac38c8b3117622ffc6088913126229a462cc1fb1cf1304660f83011162259c608897a983f22dc4c6896d1823006c17a83de97ff215442f830110b12ec606380c310b52cc6185886501862062432cef51e0639f4771810f1d2d206642a905510b6456477a4719801200144138833106e20ec40d882b103211bc8ac82a301a609e40838c58894b04342ef85e11661128e4958843136222544a3886908da0a8c0668279020e030c62c410d8bc20f8c0864217809206b409f882100aa206210ac8a1185a2ec4491412b9e963d4c1f78f4c821b178412b800504aa00c400985d50bbe15ec26484c504a208dc16882d905921654432810d014648b4251812b042a00140188013094a209c10b88a0894b129438280c71dfe08847704705903a05ac41244a59ffe3afc1039084825701242bd8009000a04ac2398077035e18a413680c904fe04d425286cd104e20ac3838c10842b15ec10a46bb82d61bb210ac0050062004c38c88a1103a227442481570846031c150806101e6226435d925d04fa074438282c5042a2ffc1108c1e8e33085c4138819104a05ac030882102ce3a941ea9002842f055c21180c701e61aec92e8705042e09f44398c2d02d63af41008ea4842f085c0b3887303a61c64616c8cd00c22142439c8c900c2213a38cc16b05424552251c049000a00c4009891b116620dc4b488ff02ae074c0b582a10946216c03088dd02ce09f46168718894709fc0618477026a2ffc8fe923a821b177c12b800504aa00dc01883bd0bc21314128886506620bfc09284c90b2a004c2bd823705a20b64164815d035a04fc1ad830d223a124424a840304d6186c2518861021a2374459887313212186426884910c221ce0b386e8821b09fc0028037061e00c404b80130012456474791dd021a015c46688731042033473f4e8f88e62074452886d1176108c088926e821b45640b38e731d5e3aa40868e8e8947472c588892311ca25bc49f899110c207640b3805522b2128a432c005006e00c41de82d910ca05741988f730709219626484c50b2a001401b8031002615ec11b82d1059201240328063014648b4890851d0c5209b443288b3103a2264424827d094921968f191dd109e214442688651032214c0eb816722b247828eec47304fe12948ee51e391fe246c46e8995106e216c49c81d70186059c8f0c66902ae08428eec82122b2059c3df51cb916620741ef8848a393037c20751c7955611bc54f5171849a45c225ac14d096a18fa8e2c66903c21c528dfc489091e26aa8ddc581048a172a8dcc2ad253d462e004805f055e3f828c3d2b50a851d7618a875ca3070024070915d01ca152c8bac24f22e30ad4118516f923e0c04489515f83ce070a0adc15b219d0b5616a86eca2bb002407092a101c91a9e1768682875b0eb423a809d0c4a1f3c3534c8b8786322c1ee51598192031c40c437d86fa0d6a8a7c9bf0b022672890c3b5066244841c1514d898a0ed41db84f2a2933aa47528eab1ce6000475746fd8332131421d82530df944fe7528eab19d63ac418e8181115144e619a9131227e34846918313227144fe89881811ffe0c7489cc95f09b62572898c8bf118213644544d27800a00cc420882f103a137c69380190fd944861af8af10619447e4c3830112bd44760048123012a048422c82af20d30a34136502da05a41a41058eb2a21f252429e88f28dd3002458486e9024d305e60b903920b60f6c75750e9800a06c4144910e9c1b38348749108a22714240d2836d18ed443e99e80709e2f3c5c86450f9a17e438c1308fc89c1b383486b83d71d9943a69a590de8f63108c125857d0f61436e0f690bb851206b2859c253000a01dc03881ed215f00a40ca4f1b9e36081c10791589e373c6c1048ee8978f031c0794783848a1e0c2bf8bc69e3f0a4428f8eeb83e206ba6caceeb040e3652775ceeb04123c7a374c0090dd142b61d0833f073542a60f281c4a14b47b448350a1a6fa443284bcfcd08963f3a615cc2b0335424e6da83671b71420649a89790be6447c6e181a5204141e60bd9138a0bf251c4a2857d1271415642d82f510ad414e0178194a097013c02888d6a08b13140d8852503e206b2800c26d10553fd623f83a10ee13fc61b9836d21a93fbe87c836921b53fb62f7826c9fd33a24763821f1ddd23ae0cc8899104223ac46e84c9098a164c2c080c71a563adc0c28f1a9af734ec6bd82211ab9173612484db0b99042e085926e9fcf078c04f4235801208d42664fe182460a2c1364fc5843e3f068d091f301b53efe14992349a57358c68f8d2b041633aa6b1cda31ac6083c6784da38412081c67d4d799af2349c1048d5c972b15dc6d149d78896275a59acb35172a4e2a1acc04307220d625f1c3bb18d525364a5894d09990b6e16d8be2985f0b6c617475b85b61d6a5b0c2db16c11c5e16d87169f7b0b6c9aa4fb985b64c4a0d4c2db0351303e16d8c0e95e30b6c5784ae985b62ba2167c2db059d09c616d8270824b0b6c092406785b6019a7dbc043248d3ece001900e9f63198c152926a9f5f01946464f2585d2)) (q (ReplayFast.packedGroup 6 0xdae1b584ab0012493c3cfc0df08210dae26b88b109560e7c40e81571142002416480e3116e3a94242841d0bc21684462865f0a5e15742a388bf0d0248b433483bd076a01e43fa88ad03c6301c3cf87a90ea24a043bf839b06d60272222c25504ae207412888a1021a00245d28445061a038c45b8ea50bc204ac696c22119db3dac1f78f6e888b189c0868ba50bca095412b82511162049423d881d1142002416c82c9092a124406f886d118a22ec06682a3088a22a427588bf0a8614d47d28f7517a708847a844458cc621b4458801302ae13141878427002e0e8c27b87f5066e01e404a8151038a1b6465986db0a5e1d5434e87e512e211141cd4ba584ae094412a8627024a11ec009881d11420b4416c82c90b3217643ec84010b5e0ce4462886d11520a9406680170fea02ec03c809502a2071436d852f0fca47fa3ecc8b1024a1324004830d0b8622dc19c8647092622a4136835f11760c040948c0a8c4f004c12a8257103a0024128842f0872178c0718ea511520c2475f831506323e022f0cf791e8e08247d345df8fea15c600b88a8894b22b445f87f5000a131403988990a52014c2888cca893f088c10f8d4086c7343c680817b1a05085e0c28f4e830705e41b1410d8baa178426484c504aa0b2410b847b021a22c4245847f118a22ec32d860718d104362ef810d04a209542ea82170bc211ec09282c9046e095c2bd818319da006c00a833b093a122c23f849f077a20644b1895903f62e4c498449f8ffa205c40881fb17261ffa24ec94f077a201a1b1c1810442419219dce0902f206148454183893e127424c847b00120014413881d106a122c23f8845107a196c5c986070bde20ac42181fb053209d47a586231c121f640c18720842f04342ea85df0bc20954128825705a20b642528571104e20743f68835074e085c4198627104206bc0d6838106760d8c3eac019105d189e12b8571094a20d43f683a7042e20cc12a881d04a2209c08685d50bbe17840b3920b061620bc00c912122a90d8e6968f4a842f095c3f68255103a0944413810d0bbe15ec002823705a20b6416483610c4e162c41b821706c620840398167027e45646c84363801200140d78f1f0a1218a441f826d105607ec14c82751e960d8c0c28e088c4f1fb40ef8159046e0b4416c88430cca0a0423a86a1104206bc0d685090092189c3ea87d90d1e1c8404e82a100f248b441246a186c20014262819f02ce014c28980730a5a369a2b8c4a5021a17542ef85e104aa094416882d91ab215c445088b10fea0e9c35081ad113209f490588ad00a62f4c2c588c3174a144c6d88dc5044237425e9c8b3027e108c063846f10922f4c3e446a184aa15c445884a50fea0e9c6ac810d0bbe1784350920b11591a8612a87f504a222840ab810d0bbe1784002823705a20b64164836100e606bc5d2858b0c523c7c459826d117e108c23788a50cd2078c3504ba586c213146bd457199da3564252810d0bbe178400284c504a208dc16882d9059200543fe88070ae2482c4028073074206bc5d2858b1af714941dd833a974b055c26484c50b2a20243148f1f084611bc13688130ffe19a40f086a185321a822b8c1ad0ff2059c70481fb0ffe09ac136877d0ae22e9440245718ff20d843b985711026144483081812009356e46b908112ed349649181fb127d33c60bd8d2499db04342ea85df0bc2095412891e90b1633b445088b31a5a031c6784ced9e9634b4676891b018e33dc0bd8cea9a5b33b411092051a5933b668d820719d9347e0bd8d1e9ab30c2c252810d0baa177c12a82511d1e44a445087f5002e47ac6bd8d59040e48146764d599ab20c4c6ad5205840e088467e51ef82f634cc1898d34a253477489491eb040e379c67b51eb9a464d7c6904e8f821a177c12a8251122622a48ee8e8f126207ec7a5cf4b1a3d3a3e12a88a9021a177c2f082d105b20b2413691e90b1618a44a881af1d1d47a626484c518d1478e1308d56a3c322c44548301116d477600a801b1001472e24a8612a25345545938f4a9f1709b47c588a1115222940fd8d5d964e35646ad83131ab92c9e5938319063a44a28aacd1f204a0c648154f8b9f162344488893102ce006c68f91219a5a088468d4f8b9f16206400d81fb11a6059c7044f8b9a3a059c46681fb1e9734c40bd8d5c9e0722740b388c89dc7087c1108e8a9033228400d8912894b04342f084a50772177c16482d904ae09442ea80bd01763b8c00480e305a209547d780631032049404a8c11038a3c0c249864b06be21840618e769e070ee426484c51716150c28e8c689dc7002406f932d081d206609284c900122074410816710321254248835f024620f4135861b0dd1206641a882700120c34071883b067220bc18090491e72088c81244a5821a17542ef85e10af61324262825504a2095c11b82d1059212941f188190b293afe73f8ea50036356c67a82071a453a9645080d1116d3a5e48988a912aa2544068812b018e33a489f48198616002406f840f103204fc0308b31182229a460f88a912a23a3e46980c702ce44fa60fce8f060222c460f88da9d1f22dc4708c1f8036059c6804a69881e304473f8a6898233a3c48f80cd11112cc600480df0616209c4178833106e20ec41a881b05ea0c040698f7c90330c2c00480df081e2cc440c87190c1e) (q (ReplayFast.packedGroup 6 0x1a04092900108f6135c004823705a20b64164832b031e14bc2a38543245a1254249864b00f2028c1af863304da06b41f08385025248d44308719094609fc60886650aaa08ec49189171a820cfc48c455583c20764474423b9e761694448418f838a062c382814702d624240f083a50476063c37987a30aaa142431b81af02c508ee0b58f0302ce06bc0d68873162a028c0618ee31735051e49388f103c209743d487ab0da2051c0c78167119a06b40328049185a245c13f80c308ee04d20c6c4d7030606d4086800504aa094412b823705b20b2411d8919088a00dc275892703c20e940c686f30f46154c12e852f038a23c211dcd130bc617640c181b5021a0024002825504a2095c16882d905923dd401b832b09d6472411d508191f6261429b898a9a4b2e6c0fd910e910f0d7c4c18d25173508ee0928009047607142a184930c960d7c13683e1025229ac29d8990847704942a38887092608ea443c095001200141af83e10a7625ec47f8887011230c211dc3e10a7620dc4d088ff04762632800c00901bd3dd60048d31093e037c6814d65893e08946b24ebf84ae095400280311a03060c6804705923205ac47d418b8e0a209a0c1cd13036a043412a825104ae004c0c1812503163dd441388350fda00644178ebf09d620fc048922d0e0a48b42a38dc50a7202047114f759a26060c092818b002606d4086800904a2095c00a91dd0ffa201c75f85d909d6204c80084951eea150c40b80df0fe648b429a80cd1b8a05ac7a85001802a1ff4004830d01c620340688091025648b40b58dc48307004c0da810d0012095412882570bb610bc21c84350bc60c3407181831d2f006c74b41838676209c41b81830a75062e16c8d13002602ec0da8009000a094412b823705a20b240c5854d2102209c41a83a5012a206c0e281530a5e150c890864b200144860f081fb053209d419d84d723f5420616c8d13002602ec0c5821501791e765358179161108562a68f75036a078433484a908f601e4024810d00120954128823705a20b641648095038a14bc2a1864b09261944319826d06be179409484d71ba23cec48c891f10ee248c10a83a5083a1e7279dc1570cd2002400285a5110621ec1d2829923f5374613a8281128d062e25482d91a26004c05d8079036a0434004800504aa094412b82d10592062c2f2833b1e7616646e89005003620644ae81fb0ade4204498852f12c609ac1529201020a3ec443f500580f2002400282d105b20b24413883f03f615bc840882b0a5e211413582a52402206c0828fb18fca1b6c628418b88f60b646898013017601e40da810d04a2095c11b82d10592135c8028827106a20fc84088450cc60a9404a881b038a054c29785570c6e06bc42188210502059c0ec8fb10e2a1bcc3ed8cb3031648041128150a00b176416c8d13002602ec0da810d04aa094412b81570036401427588192242033443e5121a102258c152866308f6025403c8009000a08dc16882d9059207142ab887f0c6e06bc0a8896111a632cc14081d90e29420616c82c9012a15040e250058012249c7ba830d01c6269406885e1025605e47cbc2211e693e0690881509eeb0b6416484950a863d3e0e280949e7710e475fc5e51c13485419c4d139a26095c12a8d011a7f001401883bd006d344e0da825504a2095c69f8d131c123afc2ec86ed02f24034110901e9d7f0ef412b825104aa06d469f84b1021a002400282d10592179419d8be303f609b43ff801510553826689825704a209540da8d3f0962043416882c91d1e179419d81fb1c113a3e262855d09ed3826704801b23ba24c41df8c6b04d938260048005105e20ac00c826d0fda0efc6354dd1906a006c4a74dc5904a00543fd4d7ba16a06148034d1384ae09540da82d9059207141288d3f1a261bb269fc827103200541de87fc9a271c140b5801b002a23d41de87fa8c4f15742a344459a6234fc1048d1a86d715742a141b5821a09541288257036a189c2f2836b04aa22c40da810d0c4e17942228257103a055c12888a1001208dc092847b1a2613ac45f8669074a35ec07188b71d4a10742f080f10b421ae435e88c519661c74249835f117621b46a08447054605326bdc8bf116220744508009092a23142a180df10da14d40668f751ea208842f04d13800a32c601b8d2a8c4f111412a810d000a094412b842f087200dc31341b58bb6095412888a1021a0024002825705a20b246588d13006e0ef40928d7b0c8e124c319826d117621b446188a5025206d26bdc5db1962095c00282551a2600dc1de81250bb2094426485c308020cc26a0cf971e7608247b64d13888a34060868d2a99630954222810d000a095c0188d2a974b1fd4002803111622074450800901be21b404880cd00fe3332313c81d0012038c7528d011a0e0824689444584aa095c40e815704a22284086823705a20b641648627088a22c45d285990bb235041de83b507761fd445688bf03c619a428b85af116e3a9420e8d59114a07ec14c827519613566135826d0c2204142f78ff51175145e45f87f5116223142a18535038a227404980810a2e38426a0c81d116212ac0ab88a10992002418588a9084e005c3fa83bf077222fc4568669164e07ec452826b04da04142f78ff5117618442e180df08152e9612a8257088a189c128810d0bca) (ReplayFast.packedGroup 6 0x1f94507846788ce11a42378aac88cf2a842338a9c941f198c3bf90b907522a6a4fec29f054a2a0a3d0c7a10cc62a1c54f91c713e22acc15283a902ae32723d0c27d03b2059c3d08b3d16b2281c14f848102ae482a3d0c663054a1e845ba8b69141e120423483a902ae1c7a3d0c1fb204640c481483d3078e1e842c246ab8cc61aac5a28b87142e2d9454a8157018e07640b382108d571aac5458a85152628e454b46ab84fa07640b38a190d562d0c4fe8a1494332d1c50c89fd82ae13ea355c4870786417461f85a1166e0a7c905410b958e1aac2368a35146e298413f8155147a27f453a8b0115a6006c0854a3d8cc6121c51e83a9147e1c744fd8a730d7a006c0794ac7959a2c145818aef15ae2b7c57f81fb07860bd489646ab8d5628de5628ad915b62b3c51c8adc8d57198c51b89fd15ee29d45728b0102ae006c23783a909021aac3d14a37946e28f251fc3a90cc60bd42378a3f13ea2b2c0ab83dc947f121c33182a50b4232649194a37827e012451b4a3d95c62b9c5638ad114730f0c2d081fb22a528de2438663075228dc56489fb15f20a942d0815708d248ca51bc3a917660de4237936e946b28d451c8a37147e11b451e8a3b054a0ea45d98663090e168491952d78b12139c16c85e698570aac31f4133985604ca966c42d085e1c8a965c4ab0962102a37bc03f0ded4b261db8124a58700fc35352bb9a8e34743768d4d03320cd40bd92b9862622a2269c57509a64e6a95bc2ef0f090c0e2ba8302a5670bac25f52ad8e6e1282955c3bd0121275e283839113ad4aa6635854b03d647b266fc49108c5335e1568120999f337c6668cd7021e333a950c31324e54a7e19b80bb25170ee42944451889e114487a515186da0d52899c1e5035e2c540d646af840e45441ea913284c709d40fd86af0e1e098a944c53b02f2305a4e9c1d904fa0b1236ec09d13a63b22365c23d01a203ba098c0c304fe1b7436581308fa7160c09d80c90fa53c3e21a8f0e99f30bb467c527d858e0b4c0e152778252048c145813ea457079c9158194a43f487c0b7526d81da08ac2df4b1b984649dc58d5263865a00ca92dc03700620ef419852578a020d9c5e645b7871e16dc250523b8e56072417c521f8102007a90ec0ab0121486e36581349b83121c6e0521983ea093403352138c8a1512908c3b114b1300e1d18c029eeb16047ba520b8cc609d42fd927097fb136c5fe85cca40b123c044853d18c147de12981949f03097404482a71f010e761d2853904ba47dc1ce413388f20a1c09951bb854612340a84fb59dc6051c73a4c7b856e196a628c52518f614a2603cc512422301a7d6c42d024937966f28fb504163eb28cec2ad15d1455e14680669f6b37947da4b09801604841798b091282223c43181071f55455617991298926117265fc051018632fa890cc0725061f5285cc48b07461dfa817c1f509de2caa802c41f05ea48727f3c4eb0de13ebe1498bce9eeb09142e74f4f8b1617b27a5c35b08bd32762408c9c9e771774092451b8bae0492273c4e70a362802764c29d029d3afe28e856c9b83166c31f4db78b1617a25c8c58b07c9298606480c313f5296603e81d5013d11b62368a6114ae119c52c4a6188d211bc530446d88e611dc2368b909acb033411e80f0884310848dd4d1582a60e9c03f8d1287ef0f0c23e83f69a2712341714d0184ae10f40804cb187723eba1c6c00f071a0a3c0384c15887a095c2f443ab87561542601c48518052f1e2d7919e90e70ac460a47d587663f9a3d5d01121d606946db47a384862f1a354c0c70d511c6606780f08d530ec412186a88bc706ec71c41b588961bda0c7c5570a8506361758dc124e5050e0a18c648183133c0604183a3ba1f543f6414784463b22086c49f1e9503b60c1818d036a03b47a58147021a094412b900106c6087c22240ed828e06340c18d13036a0434002825504a2095c16882d9006200dc21c8757024a166423d85e30a9a15bc29786510a9648b403c80a3035a03b441a898b11b6220c331827d03b21692076c23701da1b440ab80cd031d1b4642288211036198c152920104fa07640a9921681db01e4092900108f608dc0768821200a059c79a40ed82ae03b40c7c89710e2198c152818e81db0a8c0a886d70db61af43f280ed2402031c1f289a08bc7400416882d90592178c05c84a3038a1b4438c86bb098a242478188fb0a6a06bc032890f0a4a191c31947198dda00240b58705121214d44878647092609b41af890702522c22368c681200e40bc10f8f428d0308540bd919d0412455a10ac6812171051e0c681831a2606d4086800504aa094412b82d90592209c48c8157028e1114018803708721d5c0928215124e128c0e288f10a7242e48038681841242320a3c25704a2209c0ab8919031a060c68981b5021a001412a823705a20b641648d01006200dc21c8757024a085449384a3038a23c40a3817b0a72406a2f1c2d905923d3c251c6510a8508562cc8919046e0b4416c856f0a5e19442a5892d245a198c0518877035a0aac466818fa40209f40ec9216831b060c086800504aa095c0c684eb196106360c6825704a2344c2f190011d7e17640c181b5021a09540c782150477359490f8d14842b0b646898ebf04ae094412a810d036a060c2f185d9031a063c05d80bd024a209c10a8926831f)))) (q (q (ReplayFast.packedGroup 6 0x16cc04d85ed086a383441b418983ea065a04dc4c90072170c2cc8f1f01da174c2c5812508f620cc11689d103d607d40fb81cf0196049423d8f1f013623bc462890f102e09f40b3824102b2023c44b82a717da01f46598bdf0e29026e33189d103ea07dc16981cf0196049423d82191e3e001404d8f031192240c44e88ff0ff6209413e8417048205640818875002600d4155830f058a49ac4e687130de605441fc818900fe2c1a04dc66313a207dc16981cf0196049423d8f1f055220f40818013175e023c04d8241139a276413e81670c861c8437987e7031247fc0dd8e0493b321c45f687f8939b09043318cb30db61f1c3f289d30c7e3fb4468409b83ea07dc16981cf113227343fa886d0db201f4347809b0092013c09f884893a328043168066939b07dc0fa87f517da21b241ec00901c120ce0768515045e494c4228821052e0acc2b781970cc609f4412881b0a5e20740e8815323fe090490b403981da00242c485ab0f1617ac2f38fe709521bd401c47bf9dc639e201cc233099213143d6851d0c520d6c22e803912b225344a88913129e20bc4aa833f078603447ca40398f5a14741ad8309007220dc41d883d106620d419f82f50602459a3d6cb8b0ad500e611983091e3e18b431487ad059607dc0fa80391f151eb61198309000a065c01b8a691822307a3d1c3a30cc6122c27347578e9e47ac18e8315208d108e21187a28e9f348481d81811ffd1c2e0b38ceb0e16294c06389d88e17032475146cb99ee379c67546ab998633240bd8cc48d530ea423790048c87198c154926a86f3014c23783a90d520de44f9874d0cc6121c38d446d94ea27c423689d08c3b198c938460b82ae27b44f789eb13e20bd41808c808b5b107c21389ee8b57162c9734589887a095c2f5458784aa065a2c2ca79054a0a84540420d8752107c2379005041a1c7a273c46f083e1ddc3a7837888db014c3544441862634221eec17902f63532113c1bb1bd506860ce8d7b1a7906760bc817b1aed042e085819d0aee0684169822723a618da113c19d0216162490741a1833a042c273920e833b042c2cc85c507ba15cc2d585a90b5a12ec236851d0a3e161c2b7852f0c6609cc168828d052617b420a8435087206840ce82270882032406389de88830f2422081fb16ca13ec5b44441969e13ec5a243c99dce3bbc1e98ee0844f2ecc11380c90792110427dc2f51dc23bf477b82091839135667983191de91106239844115be286c5a4805524361b2a220c473090e11045628b3700aa0a7c9138134888311cc30587df0fc247f435e8135088201544fb43c9819213541e48a130c862d0226aca2116a22dac12186cb01a20a640fd8cab0d710f262398663090e0f2459c829f24660e8c5a543c98cc611cc30587e10fca1af485c84411439089e11383c914ba276c52380c70c85089e52a8a45149a089c4ec43c988de0ea417a83c913c2292c52880c703f63b821e4c663090e48cc14f82a514850676297819d1492297c53289dd149e089e11c860b054a03440fd87e10e16089a0cec52f07921354061819d0ead13560aa8a15144a287c50683a90cc6121c23b829f2465067629780c3033a2e643218b4c833b030c121847700aa067465643c995ee2e3c5118b8716aa2dc423b80550486030c0fd8cad1dd20c7477041a1852609cc30e81a109aa2bdc5558a5f144609040b383c889ab0a4c14689f5153e2a1c5188a8d152a032426a41a185260a34139861d0341110606286ca834306842208a4914ca28bc4ee8a4f0c160a9433181570fb628ec0ec87c688832ecc4fa8a2d146628ac2378663090e27f43df41a18d5611040648c1708e627d427d81a10472090c4f444fb954a2a3c5448a9909ab07ec17a8ee083430554331848713fa47fc3ef87e723fa1c840d081348883110454e8ab113de2a4c23b80550cc6121c06184d4888305540ec824102ce0f2451284fb14090f26061860d1d723ac475b8eab0b0a1eb439591d9254e0f245f0844124dd1aae0aa86ab14c227343ab89f5982e3c6c0bd853a939b27d44ff89f913f627dc3318487054a11bc3dfc3a924651d5e564864315fd1aae53b8a7114ea28a44f38a7314c2105c321c60b26f21b2a306ceaf1e2a0824773460b854a190a302c167182d161e169863287bb0f748e9846d94020b4c31843dd8b121332108c26d00ea08445a88b5d16a6273419f8db8842301d41088aa5151e27340fd8db2842301d4236821116d62bbc0fd81672019084611c89cd07ba05ac6d68d9f042207ec0b38ad487bb2b0c5208b2902ce03243df42119b5e367c19f816715e9042e96b810b0bce161c266410ba5ae18742e282d905a208dc12b825504a228042b785090a3a147c29784cd0b0e1d5c2f28415085e10d4319860d0bde1814305810b07ba1aac501821116922d445ae8b5714161e845ad4a03954a2adc5588a99156a27cc3d0c3a905ea031c645421183b2059c3d0821116e62d9c5bd8b7716d60f0c17a9038842307ec14c8c39204640c4131821107b604140618fbf14c91e8650d8a21142228940fd82f520451aae0ab8a0b13e628440b381fb186d0f7635587a107ba280c2d08c471975280e0ab89e9140a28240b383c3187d0f7613e84870cc6283c0ec84fb0e822cfc59c8b3b14060ea417a80c707b91d06331829f0e821f1a507c9fd0c82) (q (ReplayFast.packedGroup 6 0xd40fb80270bd61f2c32889d106720232109c1310b0a15ec01c82f308022e44315858704260bc41b290d9095a12bc8f544ad88f635141788185063222d44578c811906081c354402780720bcc2008131172218ac2c3821304a212b4013808d0dd3081c77c4585807204c45c8858705e20cc425d85850bd918ae0988587042600e41788331000e147c17385ab095a17b431581f7006a1d5a256c25704a212b2315c13114020494314862d0ade00e410985870a3e16ac2f586510c561d6c2a5462b8b0e00e426382f3004e02342e1904d20ae419c248844b0115147e0f8851f140116ae173816711be0bd446c42e7916a0bd4457408d804e00e4003821305e204c41988125011a12b42c484af23d600d40fb87cb0ca20b9a257c2f106320c7481a44ad800e0bc492d84ae811b04c40138125042600e400585ab0dd2023409480390262009c09282130b561ba404686f30d82147c2639155092212b431546f380160482046c2f3011a119404546e9898e1b4430d84910a9618ae2e1862a8da3191c325862b8bd60b642b7408d85e20bcc04645ab804e084c01c813103d62df42b7851f0a820494256c00705e20b9c2c485ab24b611141068713030a47ba222c00b05e24722173c00b098e0bc417985c309222e54094808b011b2c441898c0a811725040fd8924804f00e4003821305e204c4198800b098e0d9492d803504ae12ec2c4809703ee1f2c4e88a01058e194c31485c3024a1244202854b025206dc0e0808d004e0b9c812402785e60c4c0138f691fb644ac896839101150b9e17882e705e6421c9b384ac811b0bc417382f3226e390c8a18f711fba0e44046436585e23572109c03905e204c41988007126618ac48a81fb042612ec3c0925b11560cec6bc8d1f0889084e01c82f102620cc4499862b122a07ec13a858b12a6161c2bd82f10662245411c84c709860bcc455833b0da2280428e851f129a2354092816708f6408c61b82132052409c61c83cf0e0e0d92368c8ab000e07ac0fb88f7006a05ac698462b80720bc40988331126609d40038251254a17b47a785b10b66254c4b28957053e105c2c388ab0c561b440f881f711aa00d40b390171ff6060468e46d184a2274411685148c570bc419888ab12ca198c41880c7196a200c0fb87cb192627440e0854a826300e42178435087a10e4098862b12a620c449980c70da220c44ab800b01c61bcc48a462b8c5604c401c8007087210f421a842f09520bcc2c380370dd212bc3ce8a010a3a147c314820d08ba1c4c5e281671046238c46c87a111cd1e76257800b01c607c40f5820d0e26059c46788231196238c06880c702d639d2389c00b01c622e4453881f1146031c379c0d118b112be178875723d612bc40f420d85e2237c10688b48dd31b4401c458783ea161a368c42f00161bd4119462b826200e421c843d086a179c12a858584a2001c01b82f11a5614c459384af105207ec416453192a627d445544af85e22c9c00d88a703f6228a098c039000e10e421e8435085e174c2ed86c7026216c4257851f0a3a0a4c622863300e64ca432287ca895f002c07186c70a3e001c28e84a900ee12bc31985850a6112be179862b08ba12ba098c6c70a3e001c28e81310c660a4c03b81890a6300dc2988e0d0c87001c01b885d12a620e44b588b51016006c65f44af8016049c1788b090c8612bc7069279131e43041f890c4895f0bcc6a084af1bb62ef473d46439bca3a4a098c2f30952131c30d845f020a2c74315875b000e152c2b7932924a631140658e0d131e217441c896b08ee04c22efd2891a5516160fa856f00ce191419c92028ad7198c91944018a3a0e0a085cf0302ce21c447788db01370a9c9024039821603b40c48f1f000a00e404d8401085e10f421c8821103a0c2441780370419100607680090bd63d3c09285af0b621944186856b01ca147428a83311661026e076818900120014073809b0bd604942d785b10c8e1944249865520020c342b7835f18220b4c0f581f704da02540188129110e1f643ce8d04813703b40c48f1f001212a42178435013622cc20080c70ba61bd44398233114a3a9462c88a08137039c0028439006e10d421783090136254446e820d82ce1d5a04dc0e7000a10e401b8435085e0c24004809b0dea08cc74b80c70d95026e2e989f48073042c0768189000a00e404d80e7041a10d421c85d3006e1004695801b25122542200ce0d116508362648039041a170c07380ed001217b420080e124a5100626485c30ade274419cc2b30a950836073803901da062478f8009000a10bc2d985ed1e9e0494800857b08f6100424887ad06be0c0c316833124b608342b789d10a960abc0e0812919263efc430821123ba030c365421181ce177c5d2420d800a14740ab8f1f00120b2c0e781eb03ee156c994826d012a3114443812904222c4460586e914d6198c19c8585116622b4454824304190ce68ee81a10e0a0e5c667409b821600e419c843d09761454092840501350ce6085803901da062478f8005104220740b3864303d607dc01883390b66026c2f68d2b0872060a19cc0050062207407684c9163a170c0c585d31a3604940c184010671190e08580ed0312207412080390b323c7c2b7852f0c861bcc41386d110691bce42285990b6620cc243883a8c87042c800803901da) (ReplayFast.packedGroup 6 0x21cc2bd87451059083691280090992170c0768615055a08bc070843d23d2083218bc871112a19c4423420da44a03b426486150b860ab4004822f01c210f41f49225001213242e180ed0c2a0ab411780e1087a17b418b84c5061e184c365852d0b3217bc1d484f709aa107c1378195007200a486e820d12e60ebc1b8420d85ea08344d082a911fd107e21e80ed0bda06442e043a986460b4c2b4826b08b20492191c2cf0ada12ac7a54317800a1314187922501da132430a86130b860ab4365852d001208bc070843d0b3217bc18b870b0ba220f4033826f18d609cc03b8781106620b41d482f510620f84442834513410c5e187922501da132430a86130b860ab43658009045e038421e85ef062e17b441e806704e631ac3c0855d105a049423d83e1083e09bc21e83e1075203b42f684d7106217040098baf0646165c30286630eed181646289a10c0a23ba20fc41f0832263241ec4c50abe13dc0f39212862f489407684c90c2a184c2e182ad0d9608bc065859923660c5a365c34f0512047482281a921d10c5e2bd830f0612132430986150bde1dcc36591bf10e620f420c89a911c2144c8b4831722ed21ce4bc8977055625c43ef87e50f9e1b6c0cd814d10ae0414430c28b04d520f641e8aeb10611b2e43888951112225c44085130832121c64786ca8e17489400484c90b8603b430a82ad045e038421e85ed0af60c3c1848599000a17bc3858067032e09bc13982890ee601dc4168831106620f44388847112a1eac02a85130626373241ec3a902a646fc1a288ef1386144c3654833861e0c2418884190f562382418c47508ee21a2416c88112f222b446b8153237e0aac120880983b21872385d225001213242e180ed0c2a0ab411780e1087a0014187861305a609ac22c81250ac2484c0f481e7006a17021b8c96911021c2c4bc420d87520bd44c68809110a26544d0841902b21224615820d0fc60dc44978c4e905319a433389b486df252c4698951100221f442a895512ba11cc24484170a220dba3d1c7570f4606140bc90948f47200c6b5431b82aa0c6c4ce8961131225dc3d189c2904713340d688ad116222cc45488c500921e8a40fc56f096217aa405c2b7055e1852401d1ef23d5179e2f38e1e8fef12347c047ef892a374a3f3ce7519d239ca3ecc619092618521cec30107391e860a98159139d1e7615682308f37060c1b14791823a2e7a38dccd31a7a0e5c69a471380fa399a385c41f06891c1e1f58c1101a6209a379c86b109e026c42c46eb83e215ba2dac48f0b6a18f2368c45f09560e12365c665075211d438d87cf0c411b1e314857503e20b3c03386150c9a193c32486c70962158c2f546c79e7615ba354c2ad045d190e24881248c5710e4198460b87e6089448f45e79bee385c6f4810f1c3117963c889cb138e02244e444ad8d9612b475345d581ca14522d5cf911f320e446fa459187ea439a25ec4bd0add161600d856b8e9e35ac0bd8d328a7f1d8c214925f01dd0b7e16f8bc9235d14c600792288a3f16c45c644fb876e27920e4c1c9179913560f382b303890e1e3148386895f0e5c08f81bb0dd61e6c29f44ad82f20614762446da0b6082c81442139cfa084c745437986f23a247c183d51f350de61bc8e8107b63dfa233c1851e35108e7a28f35041639ca1efc7e10ece0fe21bcc3d726c10d96140827d15f90ce6180807f1cb10b9e1808e7e84270fbc740413b88464b6c09d420d890e15aa01cc039041a11c42398a5a841b00e452b8479172d00e6237847508ee298a013c5870072002c003808d087210f421a842f004e0bcc200851f006e084c0fb80bd00ee2bac070820d11aa22ac4a9883112ae256c43f8167019e0f0c79e420d8072023421e8439000e00dc21a82f30802147c17882e7011a00e4003851f087a10e401b843505e20d941068339040e135477c43399d561d3c063881e8427023421e84390072001c01b8435004e0bcc200851f00e6119c622864306720f7c1bc85d30426142436343df800e00dc2988365095e15ec4578c17040e13ea1bcc2510bce15ec25787f7103e212c12183de842710e421a843d000e01cc62283390c86119c01b842f082a0a3426385d30bb618cc5d986090b860ab403384af039e22bc1bc889a811b009c146803905e61004003851f05e20cc42c38b91011a18cc2bd8213006a01cc2568591188a190c19c853108da4a92298c4af0fee228c40f884b04720f7e00b83de88db009c146808d0c66175401c8b9104260bc419880070a3e18d42c380350b220bcc2008073188a190c19c841f095a14242d885b3055a27440e784af115e226c30583798fee0de423644af85e21d5c25791ef1ad512be00c801b0fdd12b60038035051a18cc5c884ad0baa040c233c00700e600d41788466895b001c039803517220bc42c48467988a0ce4173c2e70b561d5a19cc007006a235445588030e1600544184213804e0a3404682130bd60b24136421383ee1f2c0928027051a023431985d50ca22744098c2af0a95023609286d1011a18a43d6408d804e183c09286d108f600e45c8858705e20cc41798401000e147c2f284bb0bda166492d82d904a215bc2978531041a27d45d9841f115e119c46388a307520a942b540278262049401c82f3080204c45c8862b21b2161409885870072001c17883310426))) (q (ReplayFast.packedGroup 6 0x1f8c49780ed019208cc11880cb22ba038416382cb10ea305431481af2306220c1ce853d10da042c80d40c9a44a032407684c90b86166400485ef061a066c30d849706be0a34156826b045e041406580e1087a04941d7854b012a077c0a991bf0646262c4878b9b054e02240a68cb30db61164462824109363c7c477810b17be274a24dc2411316243c04482a70a960ea424d82011c2111662a582ad00ce073c8ce921911de0ea413e8bf10a2e38420efc0950a960ab411780cb00ce0d7c186888d1112225c441847d10ea077c5cd82a90a7a21b48ce921903e621c444887f304fa05640408c1b03fe38421d7c2db0eb6024463581c683bf220c44b839f039e152c04a8875055214f431f87e30d1e24bc0ef87f30102027c708820d82f2388a0efc1f7041a2e8c448419ba44a032426485c30b32002400285ef0c1e066c14b82cb056602540ef887b1112225c4418875090e18fc29e87e3125e0e7443681d3175e1d021cec0ed032e135c276825d1121077e2a580ed237e077c0ca81970026135c27884ed07520e7461587e10fc61cec497845911f6253c4c283af2461116622c890311ea10641d18320873b46fc4d5898b121e258c4de80890739077e8df81530a96077c4a4898b118a243c0e9808917ca1f1c6598ec9020a041c7df886a83bf054c3318c2b0fb6077c22c84b48a2f07fc38a44b5913a145c0f081d912123c7c4644459811214f471941df926e22c447d81d30f8d066e064860f244a03b426485c30b3217bc11780cb0336077c0a991bf08b212d433182ab18561f943ed86db02a201e495481c70de60a4c03381cf0a2e026c49b87c71161145e47987c7113912d62cc8949131621ac462829d04ea0a4c120849b1e3e1d6c487809502160224702449b9316054c63589bd238a32cc0a880790112071c487445983be032491280ed0992170c2f78459131621ac14980672432079c63583a9121e025424cc0891c6511668df84c90b8603b411780cb0b320c8c1558c2b020a1f9436d815100f247d47df86f283bf489406480ed0992170c2cc8009000a17bc43d8889112e211c441829f090e0a4c31f80670fb6077c436921903ce07cc6358095075221d43f983df810238ca0efc1cf0cc60a7c5d787c68337002426485c3244a03b411780e1019603243078599000a17bc0cd83df08b2121c24c81df0b3217bc1558c2b020e1f9449b86db0136054447980792552071a24cc5ef0b32032c22c84870336002407092250992170c002832303bf21ec14f863f0fc61a3c44185c1161e004c015886d0fe602441d381df2552071c04f808110e90f7e06488970c1e2524083829d0bde09e426485c3244a03b411780cb13561224143c14d0daa1c3c132419b833626ac44b89491316258c244829d020e0c0420c814d07f21d9c36b419b850e11640cd893107be21f222cc88912760f7e0838322833700240028419033621ec441829f06020f7c31f419b88320c8c61581070fc224dc3b3830107f1032691280ed0992170c2cc80090bde185430982ad045e032c070843d01920c3425a834508b20a1c24c819b12c226a444a898908320c041ef8c2a8933211c42f828717fe2154615841907bd0d1608e8860850f1264143419b896a132430992250012170c0768615055a08bc070843d01920c342cc85ef08f211640cd82878936121c245834512a9066e91284c90c2a184c2e182ad001203b411780e1087a0324186845908f20a1c0aa84b50cc6032c2cc85ef0a260c8c1558c2b0fbe1f943e786db033618940a8857b00f217b4954810504d60d3c16980790a1213148f6920902c613dc04d807d032a00a440345139112220c18b887c88b30ed4138845908aa0d3c31583b5098a13ac2938382896b132430992250012170c0768615055a08bc070843d01920c3406585991356225c4e1898b0912054c33284b504d60d3c1698273051623bc4358479062e258c1da9053118a09040b385130fa626841f091b30c55144e284850f137a13ac942431788320c041d18316896b19944c58459023a09c4092886b12c60e7c23c841906020c5e3b2869c819313242e1922501da1854156822f0196184c2cc85ef0d960324169826b020a047425a8317064623bc4358671138512d64408979064746fc15584b48193032429784c5244a03b426486150c26170c15686cb0a5a071419183a889ab144428989b8883f365481643a9a1020dc6295853d0a7226f21a2c97f1106262c20c834486df1574635431b9cd636341b98e4e850b1fcc40b809b0939083604b83bd093a21f44b1809b11e903262f79225099218542e182ad01da08bc06586130d960834142800901c210f41b791e901da132430a86130d9610f42f683e506e231ac275895111a62584145885501920154289858306350dc621e80ed0bda019c2af837086df489426486150b860ab4076822f0012038421e84c518d217bc91284c90c2a170c15680ed045e032c30986cb041a0a14262852d0012038421e85ed07c20ea41b882d304e60a2c13385c106de13dc1ad802b08be11ec20f8871112a21b435087f286df10f407684f1164a0dba20fc1530b8210f41f080ed0bda13142f784f70c0a00ac15585170482155430e4371887a03b42f684c504d6019c22c841f024a13dc19685c0850b1324262894d1102235c4bb91bf050a) (q (ReplayFast.packedGroup 6 0x24262822f0462038432385b1024a10ec21b80f706121bf42c984f9048a230445988a91a56305c2c08f1b0d5e0c7477e4245898a13242c98245182e1d5c4a84245898a13242c984671a5507fe064800903fe039407082b5049e08c432382450bbe0492122c0c9001207fc07282b501c2093c11885b10c8a0914132870b0c4210840ca470b8dda066445b86f387ba3474362c181202d188626284f9077612ca270c4e10302061470144e19c1e05e4710442185a6240c4448005098a48640f981ed03322694406808f11c2453403e896d0a5201cc28880531b1509960e381c503d20242122c0c9001207fc07282b501c2093c1188645050e240c122849b01d703ac3764245819200240ff80e5056a038412782310c8a0a1c48185b1134e032c44484c9098a17bc270893b048a0414083885f1f7e1082122c6ed054e199c0a9824504ea0994388870d0db61c540dc814889c3269c26484c50c1210864d4858f0afe0a7e93c901c850f10840e241ff9112032426484e1050e1924117891f0b7e0a7c0ff449b8156023a075c0eb1c4910860598005038e079c955803483ff3d5414384e101921924117891f03fe1b12143c233123e0a1c4d384210936157e37682211ec9126e14389a71eaa10861198420853f033414f42878466247c0ff893b11120324004855f0936181c4d18129050e0444560449b8b8a08cc48f893b099213144d4858f03f615fc24d455f83fe032431086070de626a42e284c9098a157a379c233123e1b160fd893a8c4308cc48f893b111200244d18129050e044479482211e5d1386270883b01da269c33382d9059222240ff893b053a032413a8621046609342cc8645116e071448181d3234a135c26d84df134a2cac4aa462189c220ec07689a703fe24ec06484c9098a247c60885bf03f60a1c30389a90abf163c5d344e181da269c0ff893b01921324262824f123e16fc0fd82870c0e26a42c7857f1eee126e847822522c50a1e49d88890012268c09481111fc63cb41128fba83ff0a1c06482b10c22268c30489a908d6132426285ef0dda07fc24d89a709c2247c117824d046e093c45b858f10760a0480e842920f1138637684c90432087c11285bf219d126e076822f0843304414fc515107507fe3768287111203241588611134607fc30489a9099213142bd829f123e304410f822510763f1c86782670b7e191c076843d1a0212ec0338125065a06442b484f6853f08cc2d8857f134d0a1e44480c9056218444d181ff090618244d4846b0bde3d54799820913521fac26484c51ec60a1c48f82330b62163a143cf631e663d5437684c904320a8c110814d1eca4db436a85bf0ba21f3c2e28f5f0c4205ec2a78c710ef213820ffc105021209ac145885e8337376c73c410b84421082064c10b033626ac155849b0abe46fc06480090bde1bb4110891f0466032c070824f0f3a08c449d82c704ea0a1c0828107246a217a0cdc49b0abe042c8df80c9099200242f7819b0466032c8ae80e1049e1e741188615052e0b1c165830d0d8a305431481af0de61c2c0ff88f304ea0a1c0828107246a213a0ffc0cb0dda07fc10088d1050e04140839235109907fe0ff866302a609f40e8829f0e2a06ec9d2470ba0220fbc80a46f3819646fc4a488ef04fa0a1c0828107246a21aa362c30d019646fc36586c504ea0a1c08292348b37243c2cd890a8d8b1b2c00481210d8a041c435859b10cd1b2e4a4859b12891b167e583ef1f9d066e24d810b01920024072867103361892350c3ef07e63d620cdc19b07de0fcc1868f5883373d741fa87070336439a210c4211e611a76119891b0e0e209c06382128c1f081c1048f048abf126c2af860f07de4312338c59b0b3e24b2312c9c10b4224a22afc55f0c1f0c3486045df8992002426285de8abf26ac24d810b0192132400484c50abe183c2efc0e1086e03dc21e898d0dfa164c2ef88b68c1f08cc48f859d134e10f441d80cd1ea9172e02190c28b2f37b470b455f8b2e03248ae8f550192165c8ae8233123e157c916810b019a03fc41d45978abe042c4818e250106042c51389028abf025424d80c922ba08cc48f86ed044a3d52295c3bf0a85145e1778b7f161912d610f86ec893703240ad4459a2160fc4878429f83fe080430e410b8192225c085829f111208cc43b85a11eca222411988770b42087c8058421840e3ed214fc889046621dc2d090ce8217042c44288971112032426480090bde457407280e110ea093c21b82a90f3a18546db88930b36106c6e087e12442433c12286c50b95042e44b888901921324004829f0216186c44683c3084208cc65b879c8843222400480e510ee16848a990b1043e3e7214fc8971112032426480090c2a225414f80ed0f3a039443b85a10b060f3426484c50b2a108214fc895079a22242648009098a1634449857d0b360a7c21091b901c910868b190bd04663e9c10f8876853f0024070881b046630447d3410b8012222444b80050bde183c43d829f0216224c2cd8dc10fc2077e91084208217225c00488890192042c2d08877046603842c485c103be0ebe862839da02a0c8e1038ed283bf0fbc969875f21a5042e00480050c1e21ec44480c90216039443b81fb1ef2454c60883f1103644f40cdc58925a63402085c5ef112e22242438009000a183c43d829f0c7e) (ReplayFast.packedGroup 6 0x99404a81df077e0eec78f8073057622344c18959102225bc472830100fe014c6c342bb812a0aec1718893110221f444187f30cce11a40ac831685c7129c1718667128a447c0888c2883bf0aec004812906be0e7c0ef83bd08de106c4d78893128a242c4c38975136a044419f85391fed11be4148095001204a4289888d127e260c4d68811120e25bc14e853900fe3454731930d08de31ba289c09505c6220444188910fe621d419f8539010239820efc829012a0aec0048129094e144c0ef82e3110221f4441889110ea11a419f8539194e0c5a171c15305c624dc4b38111053a11a458f42e382a60b8c47988f902221dc2289c095135e224c48582e3130d110e1af839f076a0edc1dc914d04ca110c253c41b0832257a221c829012a0aec0048129094e26bc4498443130d129e04a82bb001204a40ef84a710fa220c44887f310ea136418080811ca9129e2218937100e23ec4c2894f022201f426c8dfe88870b8c47987fb022201fc6fd42e382a60a9c04482e31bf6111c2218e5a83bf22344c18959135a077c48342c189620e7c26484c5136226fc23e86670836163c25383b5076e099416044a7912a054c4bb846907ee0f944ce414d8192002407282b501c2093c11885b10c8a032c184817703fe17bc30386110a36053425384b109560e7c13883b70772099415d88290582144c0a986230afa26642c889868a2722143f9847102b2144a2bec1530c4615f44ca85911309188e4a888f5129e200423882a71a2915f60a984d90afa23fc47d859188e20c5a2bec153054e3e044bd880708e201f417142c1912a26fc4b08989137224340efc4d91f010536253839f029a22544ce89bf12ee054c244846f0cce077c38e414d894e0aec06584ab073e05340828f4a829b16440a681530582224c442866f0afa1eea253c41b082e266215dc489090a220a0a6c6650b22129c38e877f0d2648843eb814d0cde224a0a6c14d05760a7482f86228b2311c423a89688a3712c41f14309819200242cc830901ca45d4070442180fa37aa184c59904660c340ff812b06121a847ae441d83d2070a184c30d0b2207fa0bbc1ff01921324004842101ca05dc20e83090a3610f42df812b08b2192c2c8c60b0b21192e09585cf086e10f4676864b0bbe3cf2325c91b099213141f783c31efa248c1e986070b1a3e3a22cc4c9087a16fc18484591ef2177c7a34647862a22a22efc2070425146e20e83090012108407281ff01920494323851b025704ac0ad83f307ea427228dc0c9024a191c0ad8009083a0c2421080e503fe173c43b851b1231173e110822519d9146e06481250c9e192c132809509260d7c004841d0612108407281ff1736088448988f10b9e0c04044860b1ca510760bb8009084203940ff80c908760c3409286470926193c325835f04ca025420e8877123223c40448c310b9e056c30583f51ca5107620e80d311062e6c10f822327020fc4853441d825634b47b24177861a146c0bb80c9084210740ff853f001203942af81770192108420e81ff0a7e00240728ced1ef1146e21088270a3624a40ff85df122605dc26b853f0012039448c83011ed63ce410482070f19173e2e781248d3b26642bf899c8bbf07fc210853f019205dc20e800901ca04ac7b28ced0442177a345cf9d04423dba2efc12b10ee173c09284330d39173e48c88770c9e192c13288f1012a02241138df28a3703242108177083a135c0ff853f00120394076851b061a049423d864f0c9604ac0ad8ced044221dc48c85cf12263f9c4938f8104ca23c22e7c3011eb1146e21c85dd0612084c6ed8422883b1324323851b0b7d05de0ff84210a7e002407280c9099205dc076841d0c8e04942e98f0f0872167c1bc8199042e22ca20ec0ed0a7e002407286f1061204ac2cf8199042e10744548b271a0d167e00293aa883b066410b88a1103a22a411d822114d20c547c2417783fe108429f800901ca13242df8177083a066445088c10b3e3d9220ec6ed099210842df81ff0a7e00240728f65002605dc21081ff0a7e002407280c90bbe0c34676822110ee209c49488a1091210741258719005a1a2c2e745df884205dc2ef81ff0a7e002407280c9000a0c2401b803303e633b41108877104e24a4489820704121e3426c89270f9615044788095123202246fe45df802613242df81ff0a7e002407280c91e8e3cd41108877104e24a44508489083a092c38c86b91966173c016830918423cf22e7c8770ffa2fb447882b703ce0d8e04881c282ef132421085bf03fe14fc00480e506c63ccc00480e50a7e085c00984c90b7e05ec0bb8fa11ee2088443b88271252107438c925d0f8608242e743638012108407281ff061a04aa10bc363042e177a29fc7071822206a210c1ff0192002421082d9046e03b4126824f01c208cc2cc86470c8a049426484c50a7e13e4219832f0b261c441bc88b30846376c3f3453f89920014262856f0a7e1c2c01b84330b261c3c388ce0d110a033c41b470f898a13242c983791332265421184db1e351c2e387870a842f05e410b470f87ba1bb2386c875019e2092385c5df0e1a033c449870b11211c36420883f0e17136c80b45df86c63cc40c08f3e8a7f21b440e80cf1e66207446084c9098a14fc89884330b2622cc6ed85811d1114fe7b882070a7d108606482b50992)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dde076823711822124461913113aa1f723b8c693115911e6076823710b626744cc8479228d1d968ac8bb1106d03a669580e909591d7e2dd82328e8b173c095473b82ea1c7627b819d83420674803818120c51c662648ae903da1854148806689ab0b1c924405589aa015446b4711898a49a2387c859100e01444b3470d930e136c4c2467192c6257429b88f48c4b19c431289a68e171c1c8884709834244e483146718ce226ac2ce891e8e0f1c1c4da84dd12bd1c1e26d84df12b91ae60c1819d0d560e3c69a8d6f02f6348a355cd7119e234da0cecd29033a34f2350c073027d1a1626d86848c9723043fa881d115a22ec214864a8d2722fc28888988d23108420f405589aa0154426464f9cbe39341b48d8a89ab193c02784d48c9f1fc4029885688ff1ff40fd87fe84c711fc0ac80a104c61a9419f84691afd192e0ac8ff48533201c0ac82988c932614493894303f62e6a311c8bf1142229433487088b230c540bc909e89ab0154402442189aa10822becdb11b4e05e46654055a09601543fc45499b720e3c6e7451b83e642ba289c0a103c6075448444a7899249b224dc1eb038911f6024920688e3014c288920688870014221446f9162300c454444384a600cc0cc442191d2143447643f783ca189a131c91712e6098c49a43818aba131427a81e70c4d0c862ae84b1098a17a427a82e702190a6648c8985126e098e334829904c50c2620e854685cf079c2a3425d8d1e1d54497809d07360db462741ff82f244820e5d0ad08d246d20bbc093077e151a056c1bf015a024a0a6d13d07e2454a086c55d098a13d4279832d032900be0ff8309029a043401782331eca145429f40c983ce065490e81c2805f0434076814d02ee0c340ff80c90c9219142d8802f04ba0b9c13280950396220c47d89850cd2075c1908421100d0c8648c88fb0542054c04b81f3093a06540338419002600a413988351aca08f462a41cb84ca02541cf838106ee0ef40f98195032e019c009802909ae09cc1fb808911e223d441284190642072c6b243f790ee21d4448881b0542075c29c8157047a47ea1bbc37710ea02043f943819bde37a46f98301071e089c6f888f5076a0d6a1bbc08900fe1fea173c14d021a05dc0ff830d019219142d8802f0c92097417385151a7d0b9e2628d0106ee0ef427b821711520b9c458437787024aac1da81c706b60fdc220844306ee00546e288070a72204a1bbcd031a160ddc6864443831617946f444419ea23d0c0bc8d1087ef071c43687f5117e22c444e853900fe37ca1c0c4c509ee1e6c40e87f51152005c68784411a1509761db83bf077609941ad825d1a020a1c17181831a06342c6868d1106ef0e3c38242e384222072143c0ed06ed09761df80ed000a0b042a48188805f032408685b10c8a1924076814d02ee0c340ff853f1a02004c143849b04ba00bc01482e306ef13b40c442e385c621d443e87f31122220c29c83010102395a171c0d311e2249c48987fd00fa48443528751123214e4601425d8936004c1cf82e305820c5c06988f1124e0e04489841909ba2464190837704b90e061de83b50ffa24641ad807d0a724484618833982f6384218bc8770d7621d2160c005077e077e1dd8034821b05340bb830d03fe032426482c103be043432486450b7e071c117824d049e18843868d3f062e033c436870b077e0eec44181830fe621f4180808119b50c5e69f8621103a1c2c1df83bb106a060c693882f060247bc6b7410d83be0b040a6830902ee0c3425881ff019208cc29f810d04a60404009802f00520c5c06989130ffa0ce448c4317894e131443b889310fa08fc18b84f3112213641c090b6862f0e7c0c4888309ae0c04348410d84661884171810d00260c5c43b8893047e106c1fb887502d6074c5fe90b71122137c1dd887c87ef08fc15b81c7038615040e7889109b62ff41c0c21f22b50c5e009862101a624a420d8317070223c415b81c7038614bc2a081e91232249c3fe84db00fe44821c0c013095600140db838104e60fdc32f82cb175a249c26d911487ef193403385610a8d0e060e982a70492199c0a9839f0d0e1c8434787c514b217343fe83bf124d0c5e0a984ab05920b64168922d0cbe0c5c478410d84660b8c31084b10956040416482d905a248b432f810d02a6034c4788929062f0a9c18b88cd02ce407a18bc39f098a06b40d785090702156429289270c121f4413a8910821b21dc43a810d02d6402c0c290b683bf053418481770956032404a82b703be2a9c0ad42e39142034c43642c1829a0c240bb84ab0192131416092ab012a0adc0ef8aa70a82024427980ab1f42085c0cc913085830534184817701920b0415b81c703862a9c0f381e91e8e3d4c6fa86211f4205ec43688b100fe1fd2160c14d06123d940a681770192132432486450b7e08bc126824f0c4234fc10b889d0dda089c7b041df8992197c0e292530b7d05361848177061a12c41cf81ff0192132400484c50bde032c07280e1056a093c11886450b6205340ef82c10cca163c171888d135e054c244841b0cde1f0c3bf847107ca2642171c4b1073e11ac17183f70836105c18b43f782a611ac23e86650e3a0fdc910866f062f0f944cc42e39126106c140866f0afe1eea0efc2b50bde18240ef42bb80321aaa0efc443001204a41af839f000a) (ReplayFast.packedGroup 6 0x132430983450c290926290808f09921314259858f0fb21f7c124844112ea136c3f94249905222444da88131372054c1538249013a0a046544441899213142c787f309b6205422089be8fe7390c70782091cd11f7e484890d0ff6110447c47d9899213142c783770e1e1a0625986808f37014436883f7000a01c414781af03ca151a367c72f0821148643687f5113a230c45688bf00fa1106140850d07590fde2628fbd0a49014626481b100a21484291844107ee02442a3880b24810fde0f786cf17f60fda220c0510362148c2f2802f000a11043cd8cb125ee1b3a3cdc79b088306c402885230992436c22086188f3702440e380510362148c2f28521005e132426284f70f2203b421785eb0b5e110430945e5805e10b42f2479181321c4e00280350966023c387879b113a22fc2dcc5391161110601781b100a2148c36884410e262fec165865f0b7220b41478bd903ca2e7c08281ed039e14842f7879108b62bc404c8005006a12cc047830b053219241bb8539113a1e6e38381a08e2706c402885230992184c3c886148da300bc2648491239511061fb844100a206c429185e5000a1b3c3898035024a0dec36890bb05b2040a368c4c90012186409086d08e2706c402885230a4200bc26484c504a6436c0f687d90c2a06b40cb82c7105a13ca367c1b100a2148c26481ef077242ec367444180a206c429183f70bca13240028441006600dc1dc90db0d9f1f64092444180a206c429185e50a4200bc2648009098a32c422080ed247a13dc2f585b30b5e0c2c06f8c970c2511063c684408bcb00bc26483b515e2472c0924441898a13cc0cc879b030620f21fbc1b100a2148401784c5096210ac2178431085a134c279876504ba32340cc884284bb00142cf803305a22f62028c0511e3e07c485d8bfb04b90d763b288a71d95044e74e8efb1dda044c743425d899218643ec835b0012048422f4051836200bc1f584c50a4a1c44628829110fe06b404782d903da014425484950a8e0ea4389830f021208361bb88830d9e201a084ce6d1c9e2f5473140578012037c047844100ae0834708405786ee179444180cd123101460d884c50a4a0a4443f802f00a204942178431085a04fc41b405183621c442628525052206b40f682d9039e0b2c628887f011e1424017839f00ae0d3c09e810900a209741ae87df0fe61fec4098153053a1f5c33483f68fbf0ddc44186cf80fa23ea1fbc24104ea47e42a8435d90f21ffc03e88f284bb06c42628c511c0a07b416c8cd509c205e431083f71c462f1c1d4405190da1fd444e88ad117e2294424807d04ea041c23b80510d9d0426258808f000a00d4193832d06b6151c2f6810910da1fd445888a5109201fc0838dfa8213151c1ad808f005e0974303865f0b720c5c324888706ba0424387c3770fae23ea084c54706b60424386870f1b11042629c8dfb0212213a1aec547011e232a12ec547011e0ea4465405789620e7c0d88711098a149414881ad03da0b640e78c5110fe023c0cf802f000a17bc1ae88b90fbe1c4c1d4825d00ae303c19684bb11971a04463c3771cce1c1619c8e228d031c34340906280af0c3c047819d0c42015c4db820d06ee1c1410a420d841a339212ec3a910da1fd4458889d118a22b445f848f12e2022412e87e28e27023c00284c5006a13dc2f6809914f61c1c0d087d711ea1fec00c8d78834313846704099898a13dc002803501321c1c0d090628133131427b808f10da1fd444e91310e25015e694904f207a36a4708809900ad22e600486090c0e04a223cc1b110fe14921b2c951132a0d944cc84d908f122be1ea8bc29157087c1bc81fb1271229e93c8ea691471d94765487f85222f62384c4c90b7a152c18584c509e60ea438448738b1621ae3b28ed890cf117c309470983321c2446288a1118244c42ce911490c316bc208485f9b0236141108d8e90b7001478f851d00e52166185824490af0edc1ad484d898a03b42178b230bd9211e0028033098a119c27c8843895a1e6a420c02f098a18a426987730a4e10ac964483f843e0884741483d8e0e353241bc005006613142798199005e1c443cd84ad0eca4c2c617483383ae078c3fd483191b623a429a88ee905b16bc32f481780a6424c2be464b91622aec3254811800a0ee40378388901b131427c84c908560fec2c9833a82371ed489d811b204915fe41d8841105e210c41a857f06021ed489d4467898a06540cc81f509e50cee0cc8d2b06761ed4406895108ce22ca406cc1725123c6c3f8c31911511fb648c88f10a7a24b23efc7df0a891fae0ac81570fd91f9e0f781e501251f7e2648f1f03e20b3c30a47dd837e499a3ebc1bb0dd91f4e3e98987106a16040638eda8fa72e6c8e787b50f9e1f141eb82091d691f3e1cb838f257a382a2b8c9d5083d060e0c187f50ae220723e3c4ad08ce20bc061885488cf119c3ab433b964e0cec454404f8eca12b446088b30fea21242c0804f1b311f1679091610f7f081c83547bb896638344598999132a136c78d90168f37131427c8005006e207445491310fea005c6bc478d89921314314858e81a3002407184c90b7e1e340688841106e209c2c087651fd103460688929123616040638f2281a303442f0478d8012038c4d3891f131a16048ac8fe88f030c3409585cf01a23d1c7bc82070f7d)) (q (ReplayFast.packedGroup 6 0x66491e81ff05920b44076849b0e463baa062c05100fa026413180a7005e131406284f709f23c7c21786d102490316028807d0132098c053830b00ca131403081ef005e132c26480c50f9642a416384d5055e0adc40585090c52186c42684910e2e0a140928d2b08621d943e38c1310450316028807d0132098c053806500c200bc19c8849115222b40aa8543092a0494215842f086222cc142881d018a0bd477c415580a201f40308099067221240aa8263014e01940f7802f099613242628f1f1402150428481ab0c261c5c411433980fa098c02880a700c200bc264834f1e3e15043688613024a1c5c19c434f80a201f40538061005e150c24a812508560ce621887650959098e13181c68133014403e84c5005e0fac04a8337013207fc27b830b0a8e0a6447a8909113a1d5c26e87a30b22353214cc7d7033a0a06458808910d906867ba8974813313140f7819f066e02ec1be830b0a8e026409988f511f630c40ff889d09ee06840c0880283ff13140cc923d01da13ca099c30b19aa042471483151c4d04264ae8539129d02666728e111c46393c72b817902d22de4611407d80a200bc2648009000a131403e84b1095210ac2178431085a00cc09981b7011e042404c84f909e648f478f84fb0b260b24126807101be0d1432f850b041a37ac0758cd503fe087c706891a83ff41dc29d8e191782386a04cc1b7011e06643758099050a1f5c7174109826606dc047802f00fa10b400284310066042409dc183041a3352099c02f00fa10b40028431006610bc21584b1098a04cc09d810909f2060c1408d3a8277001401984c5027613e40c181ff1a7504ee0028033098a04ea099c02f026601f209dc1ed033248f427982c91e3e15b424d890d0a121fec47a88ff104a005c09d41ff898a13e40ff81e50ade0a163839130850307fc048826389924904140880a83ff23d448584df113904ce2168005086200cc26284b1085e1054099810909f2060c0eacd4506164aea099c0050066131409981ed033248f426b84f305923c7c27d856d0936243428488f9121611d43c14133800a00cc26284f90306353468e8d4502f64aec89881f117690426216842f098a066491e92cd09e60b44775407d82663c7c148807d021202442a381e524820b940d7410980fa135c09982911e3e02440e3820d02120ea47088e231c8a075426a81af17f20b640f691ab046239bc11087fd124e07fc45041d58122071c10681331e3e04241d48e451c2218a4980410980fa04cc78f802f098a12540928109078213cc29184d51059042601781330c0e0d7c24a81250c1202440e3820d00fa0a4478f805100920cb41da81d505922ee408441d5805e125491e84b3178e20b438884d482130c9418784d705b206bc284864914ce0c5a03ec13305223c7c0288049005e132400485ef00fa07b40cc8197049a06bc00982c901da110c12985090c52148c18780df01222c549208547041a04242de84950c12181c092839f064e192418b88871066481c0ea853904c621d408888f283ab220c49b8111053104262a383eb021249541d441099cce38447118e6d1be62a44737407d82660a4478f805103aa0eac03e82c909aa18a42f6800501220fdc0e38035075a0ea4463868080fb0eac0ea81330522014401784c9001200141fb8035075a01f40368af102464a3203ec3ab215204cc78f81d500a20a441fb8005006a00c41d683a9061e023c024802f07d61324262835b050a049423d84910c360d3c082861700fa48542c483e30b261a041bb810880fb0fdc009844107661a94659833911f6220c03e8baa8673023c1bb8c310672399a220c08f0ff6110440343b38a260e9c1d98984850b001402890a902663c7c1488035075a012401785ef050911063fe816b06ee30c218bc49d08fe2e6a142c005006a0c9c255839f07520c3c01880132596102430b80cb0b320c5c22086a50a260a143fd44418fb632cc4b8892d13160ddc8dd43ad805e001424a88b9024a0ed425b43ab82663c7c1d580912482151a1d5c13305033c7c326854284f725c431e88930b3a21da0eac13305223c7c02880490f421fd445f81e304f607940d785090a460754456852f0756481c4978079248247b4157862284f722fc1d981e310da17bc44e807d013a1a943ed8cb304f6182430388a51176120c0888baa84f729ec4b888c483ab04cc78f886d00a2012428481d5113a092604881c683ab22fc3fa807d0b72481a099c051009200142f786d1024a04cc1db9329077601c4048828f035e14242ac8563038e092414082c908860d145d683f70f42230c45688c1115222c40ea8665084a35620eac86d0fea227446188ad114a075403e827b07590a06099800500a21b4409283b700e20a3c0489329035e15640e385630a1201242f78197175a0fdc43687f5113a230c45681d500fa0a041d643f78122071c0ce870f09c23352124c6d1024a01441db8005265206bc2b1855906b600bc26480ed103e17b42d786c7187a184a099c6d1024a0144024802f0992001426285ef07ee1354124806d0bca02449208547088203b441686150e320ea41a7803509ee04140ce85ed118621242bd81328883151c8a6879103da110c0cb424980a21b441fb84d5024a0e7c024802f000a17bc038828f035e073c0f681e50f360d144168248868b) (q (ReplayFast.packedGroup 6 0x1664337889483df1f5c035820d00a2025401c84c50112236c0f7898503fe0b3c076826304ee02ec0cc83bd09e509de0768987001200b40148193129e037c41a84d9019a3e7a131c4c5116213d40b5870d216907fe3eb820d03e622c40b58167200d07be00484c5077e0cdc0fb856f059e03b40c984f9116200ac0b580df106a03347a8405583fe21e2028c095005e014403a805503de083403583bf03ee1dbc09a856d162a0c2c0aa81fb10f223cc0ffc089126d07be04a8e25012a058a0d0c2ef1c59058e71a82091c09015602a8163012a38920b1c05100aa058c04a80391c6606840f781fb123107be41481ef112226d447489271212054c24682a3047e09dc0e882c50dda1b6c10f815083df14e40fd88f08343250c4798539126d058e04a802f01da2f1c0a3c3a91c6501560288075005e13141068135028e0154076842f178e17b415c84f703e6019a02ac147005e014403a820d026a0c2c035809500721314279805503e6066401481630c6e14a47d783b9017230bc58a876502aa07ec3da89370f9e3b620b1c02f0072014403a820d026a051c02a81f3098a13cc0cb8009033200a406f830b00d602541f584c90bde149c30c843f02c606841dc80b126420d6c09e864902aa3bcc3b2841f0a9e1ed425c8f0a8343049438b8415246a1bb41b2876511560f220b1c1350616058c38b845f246a3c6c3b2914882c70ee4058813d02c5015626284f300aa01aa0b1c00500ee44443eb88c911f60e5c3d5414785a20b4c017805100ea083409a806b0072132400484c5028e10bc5e3884d0bda18541d484f726420a4c01480df00f9051e16882d3098a13cc0cb8055850a015209ac42d077a049203ac02f09921244370405580aa01963eb911080ab23cc78181fb2055014604a8039005e00142628051026a019403a83a90a520ac4304882d04d60b4c168828b00ee01540ae84f3032e0a1471787d702c63c0c8304055800a01dc04a805480eb0254002930f00ee1dbc02ac20d00aa360a032c13500a2019401c802f095612a424a86d107521fb4146826b097a0b24165814709d617a414384050a2a02541858155000a1bb401b8c93043e48d403a8055030633020a3c3a90fda13242de930f012a001403b876f041a015442f413580a200bc09a84950da20ea4146851d0c6d04d60288065012a00bc2648009026a0494215842f086210b406f830b02aa051c3f685bd03de48d40d041ef851606863b28fb4828f00bc216830b085610c421782b104d60a2c3b288650f9e1f4c4bd413587720ed41db83a9056220b4135914d249a1c4a032c02f099200241ad835f08aa184406283a9076e190a028c095005e1324004805100ca0d7c22a8611018a190c1dc8119841a38ca062c42f086216f406f89ba80cb019401783eb012a0c2c0aa8e33203608248c88c252335014603280950072001426280c5023218dc294930f00ee1dbc0284119812a01941ad80c504d60ac426486d110cd031601c802f0012001426282d305a20a34145852d00ee36fc02a80b90ede02d4258930b00fa037c01484f70ae217b4385407d823221aa032c03900fa0b4c146828b0bca019203ec02f007209ac165842d012a0fac91a806506c20ed457883e906be01f410680bb005621aa03ece01261a39841c98e6280cb0254002807702ba014610680551b1900e601783eb09920024028807d03de01940308039061e10b41de812509221254368861b02463c7c14890e904d61c442a182af012a0ea405d802b07ca1d947898efb17aa3c8204cc22104463d42035c87712320224478403980a201f40f7802f013202c401c806b018a167c16881af026a1e349904135801203140028099006e00e42cf824d01be01f40f782d1035e08dc028806100ca1314058806b0026067c01783eb0992164c3b28135024a10540a38fe9034216f40ff86450f9614920ffc4c9000a026406280370072167c126805100fa018403284c5016201ac01783eb0012037c3b2819f002608dc09a8125082a051c2c98fe9034216f41fd81ef05a206bc051922d1e3e484c3038609117247044328be702aa22ac7618e751d822c4c74841a19f6a3bc47748ea91cf22a4475e4147809230b448b882708ee09fc65641358992002424a830b0b7a4722062c05100fa01840328099016200e403580a3005e10c48598125092a1b441318f1f0a8e0ea4142911080d700bc076842f0f16167c0928405023100e6028807d0132028c0588065098a018401784c9001200e427b84f30052064c21781250922125436882630c36048c2a183a9233a43a406f862907d21d9477d8eed1d3a3a1c0358f128073135c028807d0132028c05884c503de00bc78f86d1024a10bc27c819304c604d42b68509035200bc028807d013202c43688125086210ac21780610eca1054051801300ca01240cf84c900120c2c1ad8039233a0ac42de80df1cee03140a38155973603ac47d40c5925230b448d88270f6224aa01cc765098a13242c980391ba2031209ac05100fa02640518263098a00bc0588f1f0da20494217843100c210ac3b284c90b26019401c841509ae004c02492cd1dd643a413980c5826a03147558ee104123bf209ac82f10aa46a44a840c5a0aa04d436486cd19664884062888511fe25ec49c8089091a041c76440c585ea068204cc099018a) (ReplayFast.packedGroup 6 0x96c0ff854b0c6e0abc0f5818f0a3a019c13581c3011a08dc0828079069e072e15f81cb029e1b6436d87550fca19044c590ad13650afe441888d08d242b419f84530ea5072e0a982bf05560a8c4c589c1136624b41d081cb049e10a4422434f9102235c4bc88ad02a609f4155880884cf00bc028842d009e00e42628125073e0ed495583bb17c614a42a185470c9a49f491686370462467c348888111ae245c4ba897312ee22b40a982a304fa143c3e840b58b06453a028c04f005e001402882d3016a099c2ad81f70c6e00d436881250862060c6954267816a013c01781ff024a10ac21787ba83ff12542a140b580a20b6416580b5009e002425584b106721cbc1334051809e00bc028843103fe0b1c168825b024a040c19cc005006a0b04134c0ab061107fe01780510862013c13480670c9a0ce40ff81248673013c3268131068909a605a805104d2013c0178431061617bc16480ed01ea0c7c19c8408868b013c26486150c6e15642a14339898a13e4065830b0a5e12542a583e5048a070c450886d1182231403c82a50b3a16d2134c04f005e10c4185826901da103c18fc4c925e907be0178009092207ba134c04f005e099c033849503ff04c403a40518616014405a81ff00ce00bc12d800901be099c2178005006e20342074267809e00bc264830b024a104474786451639096e368828d00e90966149834483ff03b412c4051809e00bc32685432642013c32682c9058e02d401784c900a216f458e842f0aba030409286370da10146027864d05920b1c00480b501be14bc01785ef233e014491a826900ea26ea05ac02f264200140178617006e0c2c26289b709f208641f58859118220744598d2b018e160489f8ec71e0a19fc77e4051800a131401b84f90eca12b489f88a910da231455d88b31092358c78d831f0b5a054c247897108e62f42027c039005e132400284c500a226dc5dd825b05920b64126824f009e02d436883450c26303c0928717082a10b43b284f9095a15bc3bb40b5809e096c16c82c9038a0144127824d05a200bc4db803907d6131431b80b503fe14a42b784f9061e02541ad929f036605548e787b50fa632120ffc1c5007200bc0048005098a025494f80b91926303c0318af103df317403a40b584b60b4431b82d905920714028824d005e2eec01c80b50a3a023c10683a903de4c0470840b584b60b6416481c5011e0144126824f000a00c402782d1005e2eec4db8039098a17bc294856f09f210b41068125092201d413581050c96335470281790dd9013e12d82d905920714028824f049a0b4401789b70072131469f8621012a013c31b8055016a14a41dd8183041a0fdc66881ff113902d628e83b50f21013e12d82d90592071404a802f00a226dc1268621049e34fc2588bbb007200141a28c57016a0f9402788ea84b700bc0288bbb136e086401c83eb0992099c16582d324a608c420280dd07fe049419c825b069e18dc1a28613087e0f943b28ed316da3b2a1a7c2cb000a13142b380550a520ed48a6834e867301440178bbb04ce0b2c1189253080a0ffc09280dd05a626dc01c84c9000a131430a861b0c6e159c02a833909e60d3e019819904ca1e4219ccaf1077614a2133c2670992014403382ad0c2a18dc30d8075056600bc4db8039000a131430b8339246a04fc22d834f0a5201cc1df81350f9630bc27c8195014606cc0aa87d30f6a23fc4bd88850f9e0d740448de086bb082c3df434f898a2bc428e806309e6065c3c84339a642185c1ae411382263c4a162c48f02a1099e028802f136e132400482c7045e08c420280dd07fe0494133828d0526186c09082c484cf01441638231005e08bc20283ff024a03744db84c9068a184c30a8267058b0f9422f876506b60ee41da83b7108d09ee10786ae84c71f5c6c141db83ce065416481c482c723243fd805311f1014601c802f099200242628051038e099404882c7055e0adc40580750c6e0154062812480ab0efc945405180720254028810500aa058c13188c910ea23ec47887fb02a60a8c24681db029e32cc13e82390e2a2fd45f4820917bd098e02a809504ed058e02a80510efa0254017816300ea04d4185815504c609de0ff8e0484c723c40fd88f282c7025402a8e0502c603b402a8051012a00e40ff88c910ea23ec478827712163c0c13e848d0cce094c2d2882483ff378c075416380aa014404a8039059e07cc0b181ef9c0e03ac781405580a21df404a8039005e0834035805501d6055443a88fb06160a8c09a84950da201d490a828d0c6e09dc0ff850904c60b3c0fb823906e207ba131c09501d600bc1068135092a243c03a8875054623ec16c823701da05740f7890b00920e542ce879880ab01ac0fd806b041a014404a803900aa21d447d88f30546098c13b81ff047207ba13bc0391192073c0ec81dd059e2274484833703261f2a131c8fb11e608343be802f072e0e5413186d1026a0c2c8724263841a025430483a9066e07dc3e581b30f6907fe13e88c883df21d42468153005e17bc30e890f092a1fbc30486110b5e04d44868907121623d4332846b0746109438f405580d6014401c87d7054201540f7887103a207fc35d886c83ff00e4438820d005e17bc0f982cf046e03b412988931036199c0ab842904fa1c5493587db244209ec44b87ef0c12)))) (q (q (ReplayFast.packedGroup 6 0x25741b987a284b73fbc2a441a186b6071c46488fb11f22424288826706160c9c09a81ee813b04c40298051009e00e404e812510820efc16083b701220d6c0e381ee813b04c4029804f005e12ac23d8491092a1b4403a825b06be0c0c951856d10ea025447d890f0596073c0fb82ab04d61fec08283a7029e1b64347809d00920e1c0d04131809e00bc13182bf076e0494321849500ea04c403d835f06060abc5db81eb06c50afe131836100a200bc1f584c503fe31ac2a181250c9a0ed41dc830b067213dc04882e7050a338472a8b1b1c95098e017826301220afc0ff8c6b026a1c0a173c0ed0f150afe1318095038202443ee852f005e17bc1df8541024a11ec248807504b609ac033810501da0afa131c02f04c6049403a81ff00f60a0615792b484c7013c01c877306b6001414085430a8e193420e826285030d6c00283bf04c701cc0d041ef800a01cc44e88c911f2205c3fd4053809e00e40178005036e014c04a81ef00f6151c0928841077e0edc039835b034107be0db809500a600bc1318125092212541af8281028e00bc24a804f09220c0c12d80050ada0b2c994813f03dd0a0602783030705098e0db809500a63814028804f0072001426284ab1082098c1db83b5077213dc185803507ee226445888bf01364c1c29c8fb91b19098e002835b034201cc05883bd077e04cc71941a19c0a38ac71891131b05014e0db802f00a601ec092811f8a8e0efc106407b892a152a029c05104b200e4140816710e2022446d4051809e00e401783eb00a2047c0db80530956124424a809506be0c0c7798c9f075238cc10681f3017600b418590fb223243b41c8898511b614441aa4053823e06dc028802f07d6025403d805306be10fc22d82631c6614cc0d08e2d059f37241e5426381d600bc1f587d71faa441c02083c484b31f5c80d41dd9c0a0774131809b11ae193c1b683731c91026e0d28e3080a701ec08f81b7024a0254027803910820144017800501360c3c09a83b5041a01cc70281dd04c614e446d849d00a6259a0eece6b1cc2444c6df409b80f6047c0db8125012a013c01c884100a20c2c04d81dd04ce144498381b7041a02241dc888083bb00e40278051023e0494420807b013606dc0ee820d0fae0ee44b385112231077601c804f00a2047c092884100f6026c0db809503ba0ee44b385111c61077608f812511060a9c185802f009e00e4420807b03ae15341cf83c1100e20441c48049013a1a946598409081646bc06584430292065c08287c081370c2c0db809510e2234c46d80890a7239847358e5701360ee43fc8e4f03970c5418991208137235c1b38e4e80f7047c0db8125012a013c01c884100a205d4002809b0396077481783bf061608340398e0500f6235c327831b04c6444c715407b97ce4c1c4418967100e01ec18d41dd836e0254448898501124c1c1858325064e06620e5c1b7012a0edc1da83b904b2261204dc04f024a047c01784c9098a0d6c1db83b511222614185840908161664065809b137a16bc788411f809e00bc0e5811f06be115409281dd10ae24220eec8fb0a9a049443a800506b60ed41dc830b0ff60834204840b235e032c0cc801300661f5430b86a511e232cc8dd411f839621d401c88c900a2013c01785ef023e12ac23d8491092a23ec181890f0556327c48483a903ba0e9432087e30d1e24bc2a984d7059e19b428888f8859f0664009825b0da212ac0278387009202843fd81f300c6065c16481ee823f00e40e588c900a2013c0928841012a047c1de83b9077e23e448488fb06161444133d30704ce463c1ca918084cf0e5c1c89198823f025443a811f076a23ec12cc20d06164c1a08fc7fb0fd223240ba800500e623e40298dbf00f7014c8498d8b1b6201ec6ee811e839701440e381e703b607141578075243a0492028c0510a5e013c01785ef0a96150c0f3828704b2049423d849100ea096c098830306de0abc1358067171601e404881050326072c624806304cd09662a1854b06ee0dac916818880a300bc00484950c9a19148b8812500a2079c0e180c925560c2c129879e80a300bc24a81250a8e189c1dd83bf08860622027c04f00a2096417382cf03ea151a173c39304b30c84028804f03ce0964167834502620df2167c32100a2013c01784950c9a191418f425980a2079c190804f005e096491a82e7059e1254326831f869e0492167c02f00a2079c12c923505ce0eac0828321009e14bc2f7834506fa2bac167836f08f61b440ff80790c6e147415f42e7864201440278645068a0b3c076824d063d09661908051009e0b4412d82590c8a0b9a190c009005e10c402783210c8a014432687b301be12a44dd4321805e12a42648009018a0d94028804f005e132412687b30f3a0b2c1ae861484b30b1c12c42e7824a0b9c19043ab81da467a1c9c54b009d0df6092837706de152a1bbc52b01210dbe157915e8263096c09881ee86bb09343d98197058e0d721b2c02f085e01440278697063e1dd42a5434580ea0144027802f024a0d1416382d305a20d3c1b7819686bb4b3431b42e78ac20b9a1a7c4b10f660024190825301be0d3c185841086430c840cb434f885a04d4092809107763f7a15fc1cb04cf22044bc808d9f6225c2028c04f0a5e00e401785ef00a210b413384ab08f6124424a86d100ea) (ReplayFast.packedGroup 6 0xea42768467074e09342c785e70fda0f8c45543ab805e4c9c004835f08c2038424984a909560d6c2648005098a00dc1d583370a42324c27b82d924a6170c2f587088757001401b802f264e00241af846101c20c34249843f098a060c2c184f909ee03b42c0830d05ce00bc02f84c9199e0eac106927d0eb6170c11d891106e2142a2c1c183000a00dc017932700120d7c070830d087e4aec2c0c2e7005e43e46b38d331a12319c6b4456b895a33dc67a92b919e5143e0c18ccc86e345bc48c42e7805e161c17381b706e203ac8e8854a86e30b9c0db809485cf00bc2c39325005e017c17385b912920dc4186858306b624dc28783b50c5613ac4a185430a6a432a287c2e7005e017c49b893b061a24c418090c086e300bc2c391d1005e017c173893b099216ec36590ce85cf13242dc85e506e20b9c2dd915d0466189486742e78b060d6c2d284a909560c342b5802f01da143c2cd8581004e147431786350d821744163823105cd1606186802f00be16042be459b89d60cc22c0c02f0a16159c2f985811351159e4d5830112c5143e2c1835b061a15ac01784c9098a150c0e3826501220b1c1598bcf2266170c17385270ace166c2f989bd0a1e23ba2cdc00901ca26a44958869112a04ac2e781071fc50b9e076800905ce1754451437185d200bc2f2830d0a16160c1ad85b9201a15ac2a588fb121e16442cd85f90be624342fa837d11920dc40b3873f2119166e2f289030b7213242dd859b219d17962c3802f26490e9e26284f30a3a0e9a2dcc5870b6b00bc8e845ad91f223fc17a88f48b4b00bc23085868b2323ec481830111e9161e1af858385d242fc2b58dd91f8e4bcc756878e8b0300bc02f894712c20c04285457d926e262c2f989888ae3152c0aa456b805e43422b3d0c924a23f4a2aac2e90d05154e15781c485df16ec33e85c285d30bbc17490d68a930ac432e41bb9c5606ec83a4533877e024a295cf0901c9148e0d79303036114861dc92fe8a2710cc1f1450b8a164302288c3b50661142e5798fca852b06c414a44e1855e09b226cc37b0c860d7a012c4e9012a02440f4802489ab0b742ab8c50899f140435344bd84c23b7a25cd3471d7511fe2b5874f08fe061484a44b7834a36ea24ec65b1abd120e1ea873289030894947927b0b4d11b6107846c88ff05e43a741818302138a1d5cd031a72043c68b409b9b06026c702438d86160c3420182708497028c1c640f1849603c20c3c42924421af43b1818701e50bb617683aa88eb010c1c882d488d70fac53741cd8722073222fc3ef17e50f0e017920e86a70f0c1a94455801e19e2229c6e323c911062188642883b0abc8ab4411913e2274006440d84a600a4080440185e2102a1b6c02901bd017640e89e700ba0032183c24d06d90bae1dc80b685af10b42054087899e0b5a042c2eb010a3f0406d8aa90d66021c636408585d6100439c8307011202146e344018d1231fc04191a087f744a409443ed81ae40521f4cea100410f96218873c878b3edc26040039f660f141038002879301143534003800642fa1e2c0031d990ece17685010f1d0eb61f691da8757010c09642cf88960b3a1d3c4f9165e13ca0fec1fd1c4d0b7e1b38bbf05f20f3418782de87270f342698e0c8713174418185bf056a475a0d1c02f05e2068a1c3c43316c10e062408640834f14440d3437d877613ac013436d83ce0652114c23d04510d9617686b086c71344836435d855616d21aac24113a506d628381b4869f02fc786434589564a7219ac2ed1f1902d61e680b4821b0e04086432585e6309a162c2ab05890c861db8ebe863f13b42c3431b876e1002181c57323650b9e21a8db6846b002c11a42bf89a24b62135c43304e1099e2ba8f1084b70bb464441a185d6329208fc5bf092a16f204ec0bf01c101f60d881ed247d01d6217812480a7081c708405181ae4352027c2b301bd00e63d185910ead00be02784c9005e00e421784c50856164a01cc04f007200bc1f5800500a20274029807d06b61dcc03a83bf05820eec039830b03421eac08f81311fde36e42be8391116104c64b3888100fe201208fc7ab06b6047c0d281312025068643888db00fe1fe208fc35b0f56424c6dc839112cd01d6027803900fa1dcc029809d00f200bc0928075050201ec10681f70ad901f6029802f076e190c092835f08021b42029c09d00f2014c028804f007200bc2f7811f024a124424a86d103fe0d7c18181c7113a232443a88fb121208341d4890f0aaa0e944b887e3125e2e8c2a8855311ea144426b84db11f206744858bb7005603b43c585b31e9e400403e411f805e12ac0d08c6b04b6047c1938bf6823f12ac0d0809d00f2150c3268c6b023e48b4118802f0012099c92786ce84cf096c25581a118d6027403c811f245a150c3268231005e002419a87350819096e25581a118d6027403c811f245a150c326823100a200bc004830b06721b3a098c50122a102760178131013a068424a807504b60254157826484b7071c0a341a180a601440278039005e00142628125108206841da83b9006a13dc04883f7038e22720d0c4c50342025404892ab0616099405580a709ee0adc12d88991062067212dc35b04b622c44c289670a22098e7f7857c84b7131427b825b115a25cc4bc85350339096e3d584c509ee096c34985112126)) (q (ReplayFast.packedGroup 6 0x17c1aa88f3038203c42cc852f00f2002400280ed0b6608bc49d80cb090e21ec1558c6086ab18e41148321836e152a078c2e7005e017c0788949047a31ec15b8495061a24ec1ba915d122204ac110815a81e3039c04a8009005e017c002887b01ce01e41908377122208cc06582c50dae1af436d82ab0cc6054c11482b322ba06fc11887b301ba0b4407688a51056251421480f106aa492c00a88d110a61ffc03081ac86ef0024017805f000a21ec155848f0c7208a429780e700f20b9c11185a10b3a0b1449d89450db610bc3f28377024a12441af83aa86430024017805f000a21ec155848f045214bc073807905ce47fc3f286db058a032c11984b5122108a607382e7005e017c004822906420fa4188891101ca157a1f4c22901ce13241f483fd0b861954132809487fb0c4407343e98452039c26483a70622170a1d3c02f25fa02521ccc6670412080491c4375801232e41194321805e017c07382e70dda087c488831187d20252114c2e7005e017c1d388f304ca0acc48884b50dda00bc02f8229092a252407380790012001443d82c50db61f9436c87550dae488436a874d074e23cc13282cb095624dc1fe8535128615b4284856f09ae0acc4888663058e0aac0a98491127e11ec1738221043618fc2f889470c660c842bd89350b920e8419f8469128a0e641ba8d1309d60c4449843fd805e017c1d388f3045209941598911092a2524004800510f60aac248893f06be11ec073807905ce0eac55c87e5043e1b6c1624229805e017c1d388f301ce131497e89490452049449b83fd077e0ef4055894303b614d438e88a487fb02440734229805e017c0028009086220ac1d388f325fa25241fe8911054a08a4264842f0b7a26ea1fec02f00be0e9c47983e9856609921d3c1b7047b0254073422981960b9c017805f082a0ff41ff842f085a11844a28931127e167411483a7047a3fac8bd844f22e50e9e7f99193089e462211ec23d062a0c4c41f42298452426418a90a686ff0d6c1dc809284bf0b9c0178fcf04c24432067c009000a033c4154227982214fc41d40cf9276033c43d416586fe248a089c82b1262005c3ff40e781ce1104017846508cd039e1d3802f01ce142c22082e7022637e41c88fcc822700bc1309101072238e2073c0e708820c34201822681cf0ba422083a70226039c173802f093213ec3c482610dda440471c825f07222bcc1858165061e0494927832707ba0fa48f144fb893211041d3802f1f9e0dfc6fc8fcd04be0e442858e3706191266017844108c6119e1bf898288830d7c2d5844106be0e9c173802f09261244186850b0b0e16942a588fb08a21f5c2338e3888830d7c1ad83a7022600bc26484c5093211042d5830d0952124c2858587049e16942a5845107520e5c27d85b5066240bc27585bb04620b2c19090f907c6163430292d50a7a23fa2dac5670a7a16422c3c2e7099200242e180e50b06161c25a891e8b0f0fc41fa910a89330d7c01784ab08c10e9e1d3835f0b5600bc02f8937074e0d7c2c388f300120014249854b221e126443d45ab805e11822c3c3a706be0d6c08981c70b6a150c2c383b70881161e017805f12760024002887b05ce13242d289110b860394069855e874f00bc02f893709920024002887b074e118c2c0830d092624ec4a485870b4a24442e180e501a616842d54587874e00bc23184930012017c002858710f5166e0dd8e60875700bc02f893f05ce47fc1108a6a874f00bc02f83a6822700bc02f8009000a0eac2cd85e30b72044c43d45b98012071c027918682270eac2f181130b72152c22845e3805e0024070866b01bd16e6173802f0dda179c13091011c72178c2dc459b8756044c173802f0012038406f85810cd616942a5859b08a2179413085e79f9a37e43eb85b88bcb1bb40178fd90bc6044448345b9872a23ea2d2c1c724fa48b43ad85428b3700bc02f8587926e23cc2a5910f0931160e173802f1e5609847b34581805e337a233c2611bf11146173802f1faa098489143e1a4a647b21d5c113044f00bc232805f044e0e9e49f837f805e0dfc84b8fd886ff114401790a0844f00bc23282e7044e0984880910d1ece38e422681411119089e376802f08ca0b9c7e78fd91e563f346fc844b043e260c44689230112494c85241138dda044c1bf802f264e002407082e70a42089a089c37f005e4c9c004835f08c203841868493095212ac1ad84c90466494c2dd91ed01da166c2a5822f07520b1c719820d179e044c3154227805e4c9c186835f08c2124c25484ab0992089c0e3927d245a150c3ad859b0b860e263128f64844f00bc02f854b1ec2089c47d88f30a160e5c6f5437f805e4c9c004835f08c2038424984ab06b60b9c264800507560e9c01981f30172018c1bf8543038e0ea471986ed0712170c035852104423e921c4c009005e118407084a9099208cc126859f02270e241f0876502250dfe1ad8005074e00cc1af802f08c212ac1d581f301720dfc0ba932700120384186849305ce13243d684ed193e16ec2a58233036e18942338581213242c47a9810f1f85160600480e104660b9c2908f2f1f22010470e45219822087c29f8a0688cf0b9c2f38e651ca200046fa43a7875600bc993800906be11840708493095212ac1ad82e700be132426281992456152c8ef820d1c66) (q (ReplayFast.packedGroup 6 0x14262822f0eea03b4127803709f2034c0c381790fe1025e37680cf005e00b4185850b01e211ec11e81b701ce01e417380970b06087c48c837107d612542488fc5125a0d7c491829d0bf604447648ff90db60e3c3f28380812f00bc07886ed05ce0024072840509224c9c0ad822102c900b60a786ed019e039c173802f061e00b40bd8179030e034c0d990f90a16025c10c821f0b0640040158090812f0ba4376823d036e033c8d086ff160e1bbc8d383eb0e6e1cac91d82fb05f20f3412f933f14fe1e1c2c1834121fa0afc8ae402d847a039c086802d138a0c1a016c10d047a079c09e830f029e06dc37680cf01ce01e417390010b06087c0b688270dce1de40c6823701da24a42148207012e034c0798193005a1afc0c387fd0d1e1f5427140978dda0b9c067810d047a079c09e90010b06087c0db816d0dde1a6418780e7003e025c048418d829e033c086823d03ce04f480085830dda0b9c10f81b702da08243738827061e00bc0ca8197002606cc278850b21f224a41ec86ff1896106c3d3413d84a6414a086c0f10dda033c073807905ce0024458813d031a14bc436829d021a086410f82212376160c36d80e50fca125490088c4821b039c0788091012e04f40c6810d061e12a40a7823d036e1bb4067802f001222841018583071a142c37f8e8d07d6034c01580e0840708f40db86ed019e00bc26480cb046608bc0b692150ca203b4377850b163216ea0c6c265047904f611e80cf05ce0acc0fd88a0821b22b41ad88b1047a06dc37680cf05ce00bc09e826122020cfc022810c827b08f40db86ed019e00bc7e6833f0686043670e88bb0a16160418640f1829e0b9c10380cf005e12f4174810d030e053c376817b047a06dc39f802f1fb21bb40868187029e05ec07880cf0bfa118445d40d3819e0b9c01780d281e3043411e80e701e206fc37680cf05ce00240cb824d04a604f40718204827b0ba40c68125047a039c07881bf021a065c129824d05a206640db86ed019e0b9c017800907d610b4215830b08861cf487c850b06da04f42c18765043e0b3476a937320b10636073810d243a0662086c23d01ce03c40e081b70dda033c173802f031a05d4101812506d6493c32d850b02de1bbc39b810d0b6213c42d782a4821b157401784c9098a0434279824d061e48dc60c4203831a05d411e80e701e2070406782e7005e080c185850b047e15042ab828704f21ecc15182a583f60dc2151c2e9005e08f40db86ed02de469c9938b350f0d09e626485bb0b7a0ffc3ba423f805e13142a184f30bae196a101c02f099210e4277832f085a150c1838c18831b03c411e80cf005e1324262820301da12cc310817f09f21504092830f065210b42dd850b04be11841af8b35031a056a101c23d01ce03c40e08009098a02441148125040608c411783ff0bae038421d84f884530ef47474203847a1bb406782e7040610bc2eb843d22ba08162908582840708f4067802f098a12cc27c8541045103c611e80cf01ce00bc26283a7040607ac24d82c705920acc04883bf0f960494078820509f208a619481350b0e142a102c23d0dda033c07382e70012076c28d801301be028c2c1813d043e089c4288827125221dc2158279020e1e4c48d4203847a033c0738009098a0c44132809105920b2c10181db032e146c06f80ab005a160c09284f3085e089a101c0e7074e033c22881e10dda033c173802f098a053c0bd8179030e13d427b8439024a0cb406941e1917e231429a88b0830f033c173802f1fa2098488b414f819e0b9c01787891f5503c6067802f001212a4217843d0bae195c18680e10a1608cc2c340d3a3c63462067c0e7012a00bc02f8229030e24dc0a7893b090a03c432884c9019e194c60c89110a5e039c03c8009000a21ec15180d302a21b643aa8c03126210e49558124829f00bc02f8229030e24dc2a08943074a19a40788651019e24442cc852f01ce01e400480050b5e251411f887b0122054c24682a3026a24c492284250f721f0c3a88cb30efe0e6c0a7833d088e118c49f4187805e017c4a480cf01e224441528599045214bc073807905ce0024002887b091e47fc49b87e50db61bb410f91ba819f03c42cc82290a5e039c03c82e7005e017c0048005019e0af41618203128a0784335894910f60d5424788f323fe07043f087e524421b6c16280cb045e1dd412788a51056061c1058bea840703c4017805f0b620ddc4a441e181e208a426485c50b76194c06780e7005e017c101822f012a09342a088a503c2250a101c02f00be24dc0788229099217142dd86511276106c2cc852f01ce01e400480cb028a24c407092ab087604920a2c4850602300c3b483f8819f00bc02f80f1040a25242d889450cd624ec20d80e70452194c00480cf045e038404a80f10b3208a429780e7005e017c2a089370122250c28d83a5114a173426d8660819f0024017805f000a21ec0788205129216c44a286670cd624ec2cc82290a5e039c03c82e7046e093c126882b019e22940a282a711e6150449b8943074a1a120a2c48902a6054436b8cb30d7a1c541018144840b03c42cc82290a5e039c03c82e7005e017c00480050cc60d5447981c106ee251443d8153091e0aac8ff87e10fca1f6c91086db058a032c1178237049e1c54415820517d50dde11480e7005e) (ReplayFast.packedGroup 6 0x8f4013802d005e132400484c502420a4c3198301024a08ec61785928477132400485bb06ea0394312811504750c060be8223004e132424885bb05cf0dd40c6423d805e41a2111c02d005e00240918129052609b20bec027047a05f4092829904450b969888596853300b40048493056204a2111c2cb059200b4264800904460ab40948491013a1d7a111c02d09920024800811f05321244094841d012a152c0ad82a501d6014c7da82210446081c7984053812a1fb40358052854b243c485859d11e10a66264811f031905f611e802f058e18d416582c9004e00b42648009095205f45ed842b013a0a6458a845d0252107415682b1012a15c478782270c4a3d1c1038e8a853308f4016817d0856027416382cb0592009c2648009027e048420e82ad0562025478782270c4a02e41068df482fb00bc1638633004e05f211ec02f058e18cc013811507c600bc163863302fb13242628592822b132426284370b250306016802f001208f2013c2e7005e18d401380c108720494089837d01da00b4004811504da019c1fd81210a8604fc13281a9065207e208ac02701da05f43788439024a044c1be802f05ce18d416582e504fe04540fbc091038e031a08ac115004e10e4092837d005e0b9c31a802d017602f4194911c822b009c076817d0602162c173802f0c6a030421c812502260df40168009000a07dc0188299059604541948765060d0a66016802f001209b40338121015e04fa0fbc0ed0de20cac21c81250056024408980ed005a00bc004851503ee08f613682310252124407241f785ca09fc0e383a90ae20834029417d8602009c21c8125242a174419840c7841a051a060c439024a08f42788087a42a18aa013c02f05ce18d4180858b01da00b4004830b010e10f409281130182174401384a3018e0664014819701220b2c0f3815504da083409484930752014a063c43d024a128c0898005098a0c2c0638385022a314429487e717b200d4151829902660a92063c0ed0012001428a85c1080a00d405780e5045a019a060c087087a049408983010b160014262830b005e0b9c31a850901da00b42c480c7060600d427b80c103ee3c7c28e806704fe05f43b7813f223905f6089847b061601240be81c702aa0cfc1aad01b040e3b6219fc33f0fae243c47a85ad11f223fc78188fb0cc630ec1d084e6867f187c702427f805a00bc004827e8607162421e8125022603b4016802f001200a414381910122019c17281c7041a055402983a904ff0ac41fd405380a6378208ac4c5035a2bb2089c1150059031e2e08087861600bc17386350602162c0768009000a131413f813f067e031c089806300c20ca4043828703ee00dc94f831101be103c1138b31039e006c3c08110839f0c2c07883711a15044e26b830b005e18d400284c50066216c04884f7245606542a382cb039e09b411886592002103c08940c7867e0024180858b05ce09fc09f802f0c6a03b42f5859f0f16066401386f506060ca4119818301e2246c0638826867f0c042c582e704fe04fc185802f0c6a03b42e985d1024a167c0cc802709460ca404881c7067e17d40d482a30caa0a641fb81e105490cfe25181990616071c0fc80670caa0fdc10681e1054a2272194c4c500c60184294427f8602162c18580ed005a1d9419485d30ba204942cf8199004e12b423d911d0ad622c440e8849116622a445f81830746109c239827f0cd202dc02487c886530c042c58765001200b41818125060f048c248802d013a08cc1138e7686070024076842f0bba1bd42cf8199095a08cc45b881d0f022282173c02d00120b9a180c02d005e002431982e785260a361468120858b10bc37a42c3999635b41b48d728073151418e8315231a00e453d42bd8a8a131427b88a90ce20672153d28301410a960fe819d04f6339418e88a88547001400488f5082216b43d1425f816a097a14acfe1025109ee0ce8d7722f2191c8c6427985960b4c13640b5816a1a7212fcedb219a081c80e42438de61bb211fc2e90e7d08f607692ce8477089c7b24237846614542dd42058992131421e843709f216ec119862508b222dc4d38955131a137c2c9906504f63c72101c24f045d0636312815a830f06341198227086a17740c3418d89924b020c3c3790bc2263448d85a11341044e00280330012061c078811303f61bb486290cf0c163d520c3c7eb11e2244c4138911125a1ff449383b104860a6c13a853723f505b629480730c6a059609c8d4e803722dc41d801b12a905460c18005006e34120a7c0e70b8504f61b38d748273131429484210e01005e47a8825002e1fea088c819104d03c611d80f11a61043622e812881e7060c6a640f18476127c68140e7819e1aa2069c0ed0329033e01782c905a209b204bc2d1045d00b611e80cf005e001426280f1005a0c2c2858097056603cc08680e7080a03743d98231006e03b406984f90632061a073c23d01ce03c4079809103d2025c18882b3019e00bc016830b0a16053c376805f001203848ae824f0ca2146c03391e102f605e40c380d301820c0c051862f02720a52086c0e7012e03c407983110a5e032c10c80cf005e00b4185850b08f608f40db86ed00f221f44a786ff053a05441f586db22ba1f942cc86512402159a079c23d012e0acc067802f005a0c2c285814f0dda))))) (q (q (q (ReplayFast.packedGroup 6 0x26407385bf017a033c00d80910a36081407f40bd805e2e4c8c580948133014c067830d0036009c01784c9098a02548ae8091231616ec28d858f0926150427b8125086e03dc043c245060d014e06780790036009c0168105005e10f4092847b010e0a1c04a82af04ca1504136852f04e60a2402980e70f3a032c2cc80970cca0274054807510fa258c454809911a502a601681051316220c458809911b502760168105111226ac47088b70133054c0a582ab048207648e14097931225844d4807588320512029c01b0012175200dc027098a025c07680bd00360a1c02b8195032e13c4029873d010e42ec09285270bba0e2c035c139083d014e04b80ed003602f402b8195032e06cc14380d1005a00241b7854700d610bc03a812506be12540aa8123075209bc800805280d70264186809700360a1c05e836f0a8e03b402b819701a200b415882ad00d60ea404e8227024a17747d14099817a025c00d828706de00bc136828b0a8e00b4004809d0246039c8f3822707523d8202bc02f04f1006e05e80d1012e009c0028057061600dc04c8125085e10d405480950036174c2eb833a8153001401b802d005e462c08e810a8037002404b8099024a10bc05e80ed0f3a038c0028057006e0c2c11381cf0306006c08880bb025607a43c0818a8133001402b8037017a025c07684c5095202643ce85eb200213dc0548281066e060c07889190ffa23c40408cd4815302f404b80ed01321e74800800500ae00dc185802f012a462c03a8227039e056c00d87450221026605e8097005a00bc2648099012a021c157918b04ca150403a809d029d02660028057006e02f404c8281066e04ea04cc09701da12a402b80270992131427b8c690bd9021e0178095055e462c970826480af015c04b8439010e0cca035c0bd05620abc2a583a900d6125a02bc097010e02642758439024a02f4016802f00120c3490a8403092212540ff82332316048c1d48095051609b416580bb041a015c6f9886d1142033440e4099887204940768e090bd5021e04b8439024a03b400280310132021c2f54099812e10e409280bd005e06cc2758099012a02a4157918b25c2071204cc09709d610e40928113017a0344017815104da0ac415682af0a860ea4800815500a7014c04c815b0ba21f12035c11302aa400404b84c900ea38cc2e1822700d62f4c0ad4151804e001426282d305160a240ae8527262902f60168009017a04a2085c4c9098a16543b2810b060e3b1c0bc8eb68217132426285950eca33ea05ec09700ea03b401684c900120014090809d033608bc08580bd0926170c2a58543050e07ac7f3803700ce096409b8344817b042c04b8075005a0274076819b045e089c068802f024a10e422e825f06b6196c2a58543030e0a1c0f592850b3e085c58a80bd05c5042e04b8075005a0274076819b045e089c0048121005e099404a810b024a197421c845d030e0d6c2cf819902a2018c175410b8336025c03a802d013a03b411784c90226124c2e1815b005a027404b80ed045e13242e18265061a02542b882270216014a0cdc02d012e01d404e800902420c3401384c9098a0b1c165819b012202540e0806105660adc2e1822702b604fc031852d0ada0a3c210896d122e173c376428f9e2e3d020cdc2cb005a025c03a809d01a200bc002819b09260ad415b8125044e10e412f86570a8e0a1c6498037041a143a12fc5d31ec5066e165802d012e01d404e830d03360acc0e382590a8501d6248807484b3025c14380ed099200142e182271fce324c01b8183039d066e1658009005a048401384c50a96066c10686ad0172018c1ad852d0ae208562b683a906a9066e2a582cb012e00b40cd835b08ae0494217809d030e38cc55783a88337152c1658e330a96025c013802f000a0ea4143856f09d600dc649818319ce336c66e838f0af903a6283844b0ded03460688ea704123b2a068c02f01a2082c10790332052408c9588c9b204d03462bd83d708d90186147806117b1025e013802d005e132400484c5012e048c094918b051609b42c782b1055a16f406f815b0a96025415280eb00a60b9411082590fae085204bc0270992131404b87170b1a097a04bc02d013a034404b8303099216fc016802f00122e4c249812118320b1c09f4097805a1324004809681a3009c068802d013a0c342648009000a13140cd80e70466494c09085bb0b1e04dc15a83870afe019c12684f9006e0c1c0748216860f0c348f0811a833713242df8227004e0344016809d061a131418183870b1e3d641b884230336376c7da4303899216fc113802d013a0e22068c02d013a1324262858d06060c1c11385bf01a20ca431285e0865300b408e802f0012124c1fd8c7b06b60254031820d257a108a183c4c509921634004802d005e039c1199253024216ec09b8493056a1174033835b00c60244916820d016a4af47094303805a027426480090606025e0738233024216ec09f82b5012d0c0e016809d005e132411385bf01a204fc163830281a313242df802d001204840688b930c490c0e7b28afb0c490c062488fac816f02dc94d8094844700b4004812082fb22cc45482f51159009e0be8027060208f4016802f0012088c090845d005e0a4c3608b15027d0c06249822284770c341b88f07227a081c824402782fa) (ReplayFast.packedGroup 6 0x71c0aa80390056001401981f5032a093406787ed03f6349449b4061803601741df8091038e046202ec02b003612c41cf84cb001201d401c80bd077a0ee4185835b019a040c04a83a901ce067c03080c1016206640ce827b057a02a402e8849115a22fc45888c5050a109c0ab84770cd2122c15480ed0bd6166491940e780ea00e408183a9005602f4066801b077200bc00284c500aa039c03b80b10d8206640ce89d52231040e03a802b0012071c18880de81cf131400d80bd00aa00ac03a8039019a0ee41ad80e71a7e03ee0ce80f1915a1dc47f78dbe81cf131400d80bd00aa00ac03a8039019a0ee41ad802f03e6065c16880cf0c6a03466ad8dbf02723fba066c01b07720ef426284f709e607cc0768195015602c40e383a901820154064c02f223204e436088730c5d030600d83b9098a11e205ec075007207da05dc1c70012001405d8033033206740c187f5116210440408ce48177071c0048005017606640ce87f511620f7c20840bb80360ed41ad830f073e00140098d3f25d607b403e81970a120b44067824d035a192418b804903c60a9c2a840b98036001416482cb032a498c0cb40758072150a00ac8210ff2005444c40398bc600ae00d8005007203d401583b5076e0ee401a80750a86151c15b80c880eb006c01583b9012212c41c683b7076a032c25581c7041a01d47dc837b0362026c46d88711192234c47487f7260a07f203ac01b00560ee404881c7041a0edc05c402b807203d403a835b003600a4955802b016a071c10680b9828e006c255802d005e00242a4810c816b00b40178009000a150c2a3927d056e09b492086a1024100a61ad801b078202ac01480650a86151c15b833880cb131427b80a903fa02d44c2894f116213740328e2e816b02a426284f70616027405a88a910da0c4c0448e28816b0c2c05a887d0212022438240b5862613747148089112102a60e384c509ee0c2c47d890911ea227426e809d9cba02748cb8391231902761cb839522fd01d61ad801b000a0b041df8189012215742b181c700fa083403980a8807301d401c409781220c2c1fb82a302fa07f203ac01b076e02ea02bc30b0b3638a466a809703f900e603a80b5038e006c05d83b9041a12c41c683b5013a12ac0168009007204a405c8fb909b206c404d88c911a61fe447481331c52072c0fe4039838e006c255802f098a015c2a491f7075213dc15e8ce50072393a05dc01b096200b4004835b017204a406781028173006c255802f08b902d600d802d012a02441328099014e0b1c5904075803612ac016802f0012151c05a809107720d6c22e8074816b151c00d84b1245a040a04ec01b096200242954097871e0c544a74087841a024418683f723c238a2029c1b10fae12bc3d588c8804f006c059800503224c6200dc009012e021c0728087012e0c34029801b005a00bc26480090a2a16fc05c80b5013a049432d843b022a009c16382b104fe04841ad811b027e018c1b886ed041a488a04ec4a925c6027205ac0970992021c00d85150b7e0632013c0970992021c00d85150b7e009c21b843b022a02d42f0823b217a087c8b140b9812e1324043801b0a2a16fc0298027005e131491680ff24fe163c254843b016a31ec102862506de1bb411d88ab22c502de110821f1f310276016802f00120a642499242810f025c00d84c9013a08dc04e80530b4a006c0438097061a009c26484c501ee04940898571016e08b41f18595182a02d414f40b780a602742d28097061a021c00d80f7024a044c2b8854b049e009c26484c5046216ec05b8087003603dc1f140b78b2a0bbc05b80b906aa1ed43eb85908173014c95f40b780a602742d280870036152c275802b018d027600d824f010e00b400482b5045e03dc09284930252048c02b826e810f025c00d84c9013a021c68085bb0b7e0ad41014087813a025c00d84a7010e040a054c09b03ba2322043c097099202a4186801b004e131421e843b010d02a604b809d094e2f2c00d409d812e006c004809d086e14ac629409d8036027407d84c50992009c00d809d1a02163411980970592033c05e80b50c4a449204ec0970012006c04e843b0a55027604b84c9061a006c01384c5013a0b2c16982d90182049421e80878dfa13e42c68086813b014c00d91f7017602a42e0809c8153025c8c1409d898a13e402981c70ade1e4204bd33500a6006c2188125092200bc004802d0252462c04e820d012e381204ec01b086204940898053092200bc004802d0252462c24a854b013a0c2c0aa812300ae009c26280b900c2018c2968214813b006c2188125092200bc004802d0252462c02b8053013a278c106409d80a6006c2188e0507c6025e0298027099213142ca92bc80a7006c016802f0012014c21881250922025403ad18b0251014e00d800900a610ec048802b0a5603f2029c01b004e00b40048053016e03b421e812508f6088c0488129012a146c249807522ba145203ac09500c201e426485990b860c4415982db0a5e08bc13980cb012e199404e80a900ea21f44b189310be60d7205bc053003600b42648009019a16fc2dd824f056a08bc5c480950122124c09082db024a04dc07b80b6819b025406682b3056e0632066c05305ce02f6016802f0012196c249812880a70254029809980ae154a029c4c900a6)) (q (ReplayFast.packedGroup 6 0x14e01487fb002a004c10691208033005400d84ab005e00140308009076a0ee4019803504a6065c16581e70126151c32e80c68013002402480150052006c26288f918a2006405980ab002d0066024809118ee04c404d400980920054014802b003612ac01784c506c20d6c00480c103620f042928c51064e0a44049854702aa06b416592530cba23c410683a91ec2087c7114009898a0d84294800906b63fba00bc1c705c2070a004c049005a00bc0048509036204e431a86c10519005600d8015076e0d6c00c80531fe2006c00a83b7002e15740cc82431159014e002801b002a0efc1db80170ac2156401c80730aba06641dd84c9098a014c40288ad05762532029c019000a006c00a83bf076e005c2b08559007201cc1ad90928033001400d8015077e0edc00b85610ab200e4039835b0aba06641dd830b00a5005600b801b098a151c00a81992456079c0ca80ed255613ca00ac0170a86151c15b801b098a00541de83b9061208a4185835b014e030462880190272014e12188a9115a22641618fef0f560c546e54019805a00bc00486c1047a048200ac01b005612c407e80170a86151c15b802b003600541f0924100a6006440e8211076a1292029c01b03060ed405a4019802e150c2a382b7002a490493e801b005e00142628019076a05b200ac0150036005c056802f0956151c2a18c7b056e0014262805303060ed412191ab09ea03b4033930309aa06c4317806a80a7005400d8019076a090c00d8017015a00bc25585470a8631ec15b8005098a46ac27a80ed00ce4c0c26a81b10c5e059200cc4c509ee090a00ac01b002e02b403c85430a8e14bc01584b109560e7c45f87f503c60054890809f0d4a4a043a887a90aa2142400c83b506160a142378861116d006601c84a4802b1fd445f801b098a060c1da88ad08e2005401c850908fa314200bc01b098a006400b805309ee0ef4124801b0032131400b805309ee0ef43108075010200a401584b1095600bc44e80931b8a35441d488610a3e08341138ccc80a7005c00c807509ae006c0ed8053077a02f2029c0291212006c255802d020a00bc05c87fb0cba21d410683a9180e243a00bc01900ea0204014801b005e00142a683bb077e0edc2b1856900ae0d6c59a88fb0126005c6a8871b007207bc03988c902ea014c04d4039800a148a00cc0290036066401c83bb077e0edc185835b00ae23ec3fd889d11ea024c00c88030139015e00d83bf049100e60cc80290012001401c8057033a09242084057833200a400d84ab005e0024002824308224bf40f04039833200a400d84ab005a00bc00484c5077a0ee41ad80a9074e029c060805500720ea40f0809902421b0409c82631ab500e6262801b033200a41de83b906b602a405380c100aa03ea014c01b095613140db802902ee14cc1d38093014e0dfc1d483b90156030402a803900ae066407840578052006c0db8093015605dc25583a70a6601d406640398052006c0db809301560ef4299817709560e9c1d484c50e7500a60db801b0052189c03280571aa200e40438075012e083405ec01b098a0efc0f980d309e5025e00d84c509ee0efc0c1408780360ef4106403980ae00e2040d24f0035015e014806500ea06dc00d8627005612ac01787d71bd6015c1d486570cba0b2416582b5032a089c2d7862080af1f5c03281b7003600a431383bb076e0d6c02b40758056006c25881011a02094c3104065836e006c0148627000a01d41df83b70582158c1ad807d00e601943eb81dc80eb00a40d9801b065a06dc313802b096212ac01784c509ee13cc03a83b9081a033405888610a3e030411380551bd61f5c06440758052131400d832d09e606dc31384ab005e01941d487d70cae174413b4065836e083401cc1b7003600a43138e32805306dc01c80610a8e00a2030c01b000a0eec1df82c10066094c0c44029807200ac00d84b1000a00a41da83b900bb4a440194029807206dc00d84ab005e13141ad805d00520ef4058859f04ba0b2416880cf00aa197431a83a901a100a601c801b00ba0ef4014405d86b600e40db801b0782083418783270b3638a42db8e3280730ba40db802b0036066401c805d00c201941de83b506b608341fb859b1bd622b445f88b1068614e471186c301d501960db803900c201740cc802b003601941dc81831a021e42032c1b70072018402e819906b60192030c05d033200ac00d84b1095600b401784c900120eec1df83b70306040468082c9019e093c32e81290b7a021c3b5809680bb0664015801b0962151c1dd83bf01fa060a01cc1b7003601d46a8854707760752015c01b000a00ac02e83bb077e0c2c0198091007215740cc8183017a018407380f311521fd4458808119b60c4c66c40f381ce006c02e83bf005600141dd803301220edc1ad80390aba06640c180bd00c235242ac830b08fe200c4a788011296020467140e7803601741df802b0776001401980390aba066407940bd8072006c02e83bf012200ac2a085b880c3006c02e83bf00560eec0028033007215740cc81830ab20edc1ad830b104a227447c88f50b0a1aac401813c8073006c02e83b706b60efc048802b000a0eec019830b038e018401c818300ea23ec44e86b90ac615a429181ee80eb1f5c66a403980c2006c02e83bf01220edc1ad83bb0616) (q (ReplayFast.packedGroup 6 0x9e016806b02de00b40108027027202fc001800b01ae0f0c7ab8ecd01d600bc8704027805a0144035802702df439c03490d681d7434c0d98d44804f01140558761004e113406b8199032901ae862818100590146028802121e901460108051005900be0bc802e80ab03ac33a4039807e366a016c02d06464314016c02d1e3242fc016c02d007206c404b816d00d633ba01cc1b1007205bc04b820900aa3b6a0b7c0971d9d00e60d890c105e23b2c01c92f1219100e601c820f219905761e683d302dd00b60d88155031605f401693491b6900b60c3818b0362057404b806102da4d2c28084d1016a00b48db879705be3b720aec15d036105f60c3803f033a31fc0be419d831a42fa0c5c1b1033a062c0cf419d836207140cd8097033907160e281b321a5071601f8369090606cc76741b1804206b68d190c2831b00fc1b4818d0e65067e6dd80fd21cd06766da80fd21a5066e76780fd1b25062e86b803f06d2321c8734027804e183c18683eb0669009e226857509a2009c869819b0aae134c314818a8337434c2268045170243aa0ccc5750af6009c869844d21da14145c18c6f079a05ba0cacecd0e4e437a0c6c4cf07aa03520c5c3cd0e8e14920c3c3232189060e0a9818181ae42fa016c3ef044202b4016811882ab05540c08e271c5a025c6ea415582aa06060b18177008602ac0bec207076605b20bbc20700423b420b8c391008601840558475184a1d2c17a835282df43bc26990ea82db3b3476b8ed3072601820b2c0971da9058e862815b82b642fc0aec0971d95056e01090c282af35f494741559c5600860108155202900863be815500423f3a0aac77d02aa3f249a38e9282ab00849b2900e828b016475940c7a56647641f78fe481830f547534059879a134c60b402180b200841914059a18a00860a280590182031c0aa81571e320f742fb831524761bbc3ca820702de05c476a80210d363a12063c15502ae0bcc06341579d3205e42fb415585e6034c0a9c0d71e31031e103820902a503067659347217d00861508baf1d963b54677821b0041016602c8dbb00b236d49a38d9280b3030402c90d6818305147fe803d18fe117c17983d1018200f463f872d018e05541ea82fb0626081c86341559daa05ec9a0939501ab0e4c76b40c189ae054c1ea8c912236081c1e190ce80b300f4060869f1da6016488280d5041e442202cc03d06e612dc02c41539dba02a476d4151822643820a7c3c321c1052e0bc9359062a487a0a2d2d10287050c0a290d2828f13f428c4111822205a20a2d3471d9d050e96890e68217042c9ac413f80064b7209ed297256504ee0558739018e46dc1898c750aa904e609c8fc8810302cc8ec8081061904e67e78fcd012e3a4a099c31324c20b541a08c5a8263010c2aa412d8086498208ec30f003104665ee80ac822b14143014113a34e1914190816e804305ec18c80210302139421481d70731044637280ba821746b405641098086275a081d1b7016900961748452800b0014012410185d20f1207ec0050a6103ee174814281e7001419240f185d229f2076c2e9059903ae174834a81cf001433c40d3800a1a32068c0051615033e002920c819b001427440c985d219da063c2e90ce503061748c7c817b0ba463640bb85d21e3a05cc2e918c902d6174878481670ba425f40ad85d21e1a055c2e9248d02a60029274801b001400640a785d22af2050c2e92399027e00284cc813b05d4596409b87de3582014c7af0051026696983eb19f22afa03ac2e90a0e01d204bc3d500c1021e969808187d62afa03ac3ef059d01ae18a836480cb0ba40964029a53200a2030c34704b61ccc1a88ae080af05ec0154055800a0bc48f8405382f200aa01cc005274500be1f98225272e47cc947402d8b8a00a2015c2e90b8d009e0028026805346b48d3830518c605c2013c4d10f79006e00282f324e90066391818f0b8a168a00bc00508a90056002867a801310dc2198032800b005400d8009076a00141dc8033005612c49484009802a00ac00d802f000a006400b802707820024196850900521f7401c8073027218d41688197267234fa014c0270012142400c80170a8e150c15b802f000a49f4920863500e604e2013c019002e151c2a182b7002a09a400d40098032005c2a38543056e0054015801b095600bc26484c507820c9c00481e5007231440d480ed004e4b2c60c4027802a00ac00d824f0eea34fa004c0190012001426280730a5236f200bc0150036005c90e81c6802f009c00c8009002a004c014802b003612c41cf890900a61fec049883301424a043d48017005a02ec2a880ff0a120b6401c402d8052242441987fb11f6002400d84ab073e00b4082802f0752152443a820d11e6123436e4017803200a447c835b0012001426280730a52005a029c02911f60064484802706b6002400a801b098a0ef405880ab018201541858dbf1b7a153c04e402780320d6c00480150052006c262832d078202c405580c100aa36f40e3909311f100661ad8009002a00a400d8005077e0b04030855d0ac6015c03e88f900e6005e8498dbc801300a400d80490032005c00483bf0aba158c02b81b102c5005e00d83b90122006c1db80150032009c00b80150036006419683b9076e135c01484ab005e24242a380530752195c10691af257d) (ReplayFast.packedGroup 6 0x232040d2d120264b4406a8081204101a60348021202603368078c1700c101a603480d5011b040c2aa4069822e00be80a8ffb024200bc0349013011a036c58a8011048e02ac066901e81b7023458a8247203e02ac39c80da811b0234063901e80d30464806810b0af603cc034808d201e072474f4119823205947fd811d024305c4807411d805e046680a900d24ca042e08180d50a2d040e021901282034a1c0bf40cd8e721edc06640ef9dae13fc76f40dba01e4054950901681a70344809408d811a4082068c5012031032687e80c921fd03361f7811d24e5032615f90f6818b37c40878e488097102c2df401f863a1a64395801f00962d7a060c5a70f5e02b2012c0251da100fe01f8db2814b12c41da805c813b0314861401d803a3b2a04ccecf02fa434a043c0a3001e00c2034c2f300290156297808700aa0404702405580aa01a48094087a01a00f47b9839d1d4e404c80783d52662128202ac011010e404475390151d2a403a01ed011002300441f6900e804f0c540134011a0364054008900f201a3ccc1f88055202600047fd4011a02a00f400840558692403a01ed00f012e3a9a008c0112026403400b8da100aa3eac01e8517010e01a60108ffa80ab0044809900d201e3a9c1ea80551ff6008404390131d4e01a480b801b00b7082c80e405581ce005c80f83ef078e1d648d687af0132381402d805504320274810405b81be008c048405588b649da008d01b202a0044799900f1a3a03045e04011a01e3474008838f255a4d62008d00f1a3a405480982f300223eac006805500b6368202ad01305e6347418a803d195e29b439683ef1ff629fc80f8055203a02a4362405ba01e0c5475383d5162a403c80c84fd020500468098d1d201e3fec010808702160bcc1cb8e05019a004417980cd012a024402d80a50aa6048204ec3ef0c7502661cb9294811b13fc80c4087a042140c80d4069a01e3a9c189806587aa040a013d23b0165009601f8d92803b0264001839d05fe02740128027012e3c9c03083cf012e05e4283844b256e014c05980b9047e1a5436f821d043e086c8ec87cd23ca2afc10081fb03a203ec2ff848707f21db492c872101de056400e4027867a009c04b8cfc804b000c1ce833d004e08840348207011a05e402992930a0e141437791d905da01940228139004a021a046c207067a009c67740698442000c19e808d02f2014c94982010a0a140437786e70d321cac36f877900d20322046c22100060e7419e8027012e33fc283808c813b02741038efe813b026419e80270442000c07580531a8902661ce9071012e3aea043cedf1cee2afc97483eb069d01a60c2831d18122d7c00f84e3034e1be462740278132009c04380690a0e05ba034c2f100d2034c0598749012e3b7c6c9844b06ad026601382f100d2034c6dd815d2585021e06d8027000601a4178800501a6021c01f806107aa3642043c00500061554280806107aa0512013c177004e021c0688181013a0262068c2f101a60274755903b041646f481f409d83661ba2043c17701d6021c08c4099a086053c04c903a810f0554013817701b60bc4068813f0302021c374903a810f02e48ea92d30656021c1f5917b013a3e1a013c17701b6009c0758283015a469c0c5900e804f036c0aa817703020bc40c680ad0166469c0138555029e00fc1038d96804f03440c58f3702ae30ec820912f07e60bb4013418d8a0e055a0c5ce71040e39ea0c0d039040e3bda0bbc02d01b505560bb8fc881b741c4178806901a641dc06d81551b56420c1b481b481b741dc75d92f120f6068c06d417d87aa326a08cc1190aa905de0bb90c302fa05dc8d1417da02605de1d683c902bb05749c8416f812e3b7a0b6d3810d163d320aec15d02cb0014801415d800641da0adc1d30e81055e78082072085055601f8daa823300fc6da409d81761a24112928f013a04620a7cda5007e40da06dc207029d032606490f681ab03548094027843e028408c802b016602b433386b5234e036c8d0829d03a6009a0a9c2071d8105460208e2a829f082c804414782ea00aa081c10305f504f60e9829b004f09d4120802681d7141c87140d58a0e4082064c507222d031628390d0817f141c84140bd808a367204fc4a901890236256802a805f0084809402d8006403a002d0150007000c10380048007000c7694005a18a000e0028153000500961f98481011a055a002c1810007000c78c815a8007000c05e800524ae025c0b64005800602f40028097005a0c741b2816c8007000c86c80bf0179001605e803f02b6001463f80c9004a05ec09984c116de054486e4025817a000c0c690d8800b02f401f815b01d600140178d4521a6082401282f121be06942ba92af013d00be01f8369005e32546a78d470346368a002c15b1e32055405e80eb02f600fc024802106d20354017813d05e20c2c186830f064e0fac17c87250e521dec8ea84e316c6153409c8c4118d600144dd413d82ba4d8a06ac15b017a03ac1038ed902b60da41038505028e035435140eb8006436405fc00302c902f60bb815a813732f405e406b801e028c9a9405595460322028c3ef027900be2808518805b066c677400380d6000c19140278df606f2001c02700d6014401680030016008406b802f027202fc02a8f56805f0114226809b029d)))) (q (q (ReplayFast.packedGroup 6 0x16fc08f845d08023c3c20980bb06f202ac4c9897d069a350202ec015001e0044020806b00be030401782c90016131c17980850b7e047c22e840101f2303c0ba802b043e0a5402e85cb1c49021600a800f00220104035805f005e131c2618219049e093401b8085065e10cc2c9808f80ae3c6a042c011049e003c1268037006202c417883310082017c1878219011e00bc1798363257a02141f8860d08ea081c8a0408f801e0044020806b00c6093c1268037011e131c17884c30866164c08d408f801e018c127824d006202c401b808785e20cc417883630235018e031806b85e2095412b85db0bb2496a031c4c705e216fc08f840b0856104c08d405f898e0bc402f810f0b7e047c20582d707c9017e12a8257010d0106178840f04660104031804104663d74178840f00be3dac79c82210bbe248202fc3ef011e24840018f96808301047a380030125010611982f1081e026c00a82f3232a454c8b9905d043e498409f80431cc9004600a82f10082103c119801100be01ac04980a322a6087c09f40a385e2026e87883f11242087c867409385e63ea47c28f9d1f3205f4745406b8082004411982f1081e0bcc031806b011e3dac7c98f7d1f1208840be82131241023e17983ef124208847b680751ef501ae00a805f00821a2c09f406385e2089449083f507e6439a02fc041002208cc178840f005e017c490801505e20bcc031806b1eba0fbc2aa8f89008637ba035c01505e20bcc1fa83f322fa04c47294063802a0bcc031806b1cca4654096917280d7005417882f307e245b472c812d2309018e17882f31f2237d47d48f9d02123e6202fc2f105e6017c0318221016e087c0b68f911bea0d647d4406385e20bcc031822524461a2c7b68f6b039a3dea031c2f105e6454c89e91651c8e04248a5405f85e20bcc2e7805f016e087c0b68f911bea04247d4405f85e205347bc405d85e604e4232805f007b054404d4011818200f48d881b7002100f606080a300060bc402e808f038200f202ec0c100060174051800f0352024c0f281af04960294179838304950176178800f175204dc035803d022e3034033404181e601048d8802e808303cc8d880150006010400584c705e6003c06d8219045e335c15a82c7055a04a422e84ab0952124407f85bb00ba018c356814707c6000c17884c3006e496c2e884eb02ad036e00180410016036c14a84c705e60562091c00b098e0bcc09b812302b311748aa84910b85036e26382f100060104079800b05e6003c16382cb01b60ac42de85c3085e4b2c64b81230a2a0f8c02e80630d5a056492d81010ba238320acc0030986065c18f85d102af14a431980c59c1a25ac4cf89970a1a365202ec2f100ba4d4c278862a808303cc8d8802f0182031417984650272010402f815182aa05444a04155802a098428b910c818b0bcc04d813880830bcc02080452726031471f4151802a0bcc9308b3281e706dc9a480c124fa138400880ed838e003c07681c3015e079c9a940ed8016131c17882b30ca604642e18129085e325a053c2f30272119402f894118862cca008c2f30272026c00880a7008a03cc0768f5c81e7017c1798465089a250407990f881370bc417992f3014e43147aa809b218104f645e816711cd04ce00a817282270054930410f849e093404340f3802a2ef2014c3ef005103be00a860281d7005405640d5802a02d2068c0150165033e00a81c8819b00541ed8160818700541e440c1800600ba05fc0150aa9029e7ad90c321aa043c87a40a1840e3d5204ec15120e5025e995907480b315cc2e882bf235e047c2df832d185d00b601786b71e36422409990848043003c0438031005e1ab4001853b1072217435b80c31d790056016801502c600b400a8011800600840089012802b0ebc028805926ca0164028802d013a00549a380ee802b4d1c76d809705e600549688ecf1d963b7422f82210d122e140678ed4813b01649178050812f3b642818ede80b3014406a80591da2081c04e4059812e03ca028cecd1d36403a016c02d20e212e483b402da0ea41dc05f850120f641c403083cd07a6134c83f4005802200148109015089602e48ea900f18e63a9a008c005005a000c80a801118662ebc297802f00f217bc05680b923aa014480f85770c8a044c11a80590432087c90185bd1e660fac1e5843f0a96037c5ca8c5f037e095c20e4059815a469c02c80a680a302b48d3822100a20fbc0509293234211240ad80c080b304f48d0402d800617bc0a8802d061a0fac80c83af201e0d9c5f78ea6805b000c1d781a301990016016800501d500b602c802d01d5016607580d10006016403040d180060342075c0eb0a0e3b7c04b910c82a3404400190f280fb01f4039414f82f20c5455141458102498200cc3ef273231e43ac830f0f5e006209fc0ad234e46840db91b08243390471e88af1c7504765e183d522550466159931681e303c46ea411781460704047410ba1b23b5404b9102820322d448e816b120100e601c8f5a819f0bcc067835f05ba063c0db849318f616a408041039da6000473b40f39dbe141c768401b9aa6355400d8d4c81d30e441ca916a81b70ae4094865508b9034e1b480e8811b18cc29340819bd60104795403b9b6a00ec7134069808a0542017ce05202a3fec017901125a201a404081a301a6) (q (ReplayFast.packedGroup 6 0x2404b84c7001e062412682550b7e00b40158400805b0954263824d0b7e01e41798f0f07fe104c01680628063015c02085470022131c178800f006a0eec02c803300620cc43158189085a09342df403580ae01042a380110ca60bcc007905100da00d40338197260615742ab8382809f2ba4027405980ae01042a380110ca210ec1dd8124809f049c02c404180ae00443288653002601e400781c303ce079403880af006a01cc21d8270802700249a48e1480234d2400582f1009e01bc00882b500f6039407b86d280230044027806f00fa010402b800f0386151c00980b103bd0046027806f00fa01040cb824d0021004e02b804f00de01f4020800f00be12a424e80f7005e0bc401b862b0025017e17886d300fe0cc402f80f5006d010602b82f3001e01042a3855b265215841c1404180e2079c07b804080fb01bc027800b05e201f407b80f50da601fc15a80e480ff0bc4369800b0462039203ec00b009e01bc03d802f01be038411882510cd6064c009407b856a037a019c03309de00c2038c00f056e070c0578c0080df013c0048e1505e2103c09589811116022403f8905101e0adc05781c2809f002402b854b0a8649f40f591ed03860abc70a802f05e20bcc027840f02562604490893d03f600f41c89086809f0abc00584c705e20bcc02780e501ee102424881290c3604e491a8a6b1282223c083886280db00d4129803280d301f401a405994d600a202bc00905e20bcc9a48e15038e015c04b805911fa01a408a907c80d306ec855405980b2426c1ca90a280b30e5c1c890aa80af071c17882f31c2a42440fe80e911f9010e179846514d604f2010ca6b004100f60a99088805700f4178802b0d6e3c6c08d9085211e033475e40298a760f9c4c940219c2a2e847a44013801e00dc261801307ce10cc1334013801e00c40588009098e130c2c9853b004222d40b388de802303d400580de80134d2400480110026005401480b305da391c00a82f10242375a014c015005e1554021861e8027005417980ad002643fc17884c305e60884872802921e9004e00a82f105e6452c7729135023a4502008c0090022003c02c801300d20bc458b925a8027016400882f10016131c261800f00ae03d4071925b006e0944219801280af016400880090016015c071806981ee16241f1806880af015c1184069898e130c00940598022002400584c70986016402f8197059608c407180f70b120f8c009405f801603d412680e280b30044004805901ea093422240598012131c261878b266a004e2c9806c8013002416482cb0026065c0088057802a0a5c01780cb05e62ebc05680bb234e1dec37280ab00d2017c0bd80570f4a4dac0b4886f0472074413e808323860522009c011001208b416380c1098e01b42e882f7057e01642df811f185e158c31a40098182004426384c3001e0024009802b00ce01b42e882f700ba18b48a2406d802a00bc17882f3023649e495e85cb034100ae11580f50055017617982f706c618b4149932e805701ac6ef401380120044007804900560174082801301ea019c0cb8273026e01dc1b08015005e02b405a91a70ef646dc02f817b00ae1e949b5889b10960a840e88239025e081c0af90be80bf0bcc08590f68027005400880090196002c178800f002601b407183ff24b605d40cb806b007a0f9c02f806f257e383411f899b10720a840dc827d0e8501be1f38e0d123901b6008802b00ba002401782f1001e08ac0338197026e00dc92d8077061e10e42198361082649e400a82f105e64304712873121850176008805d00da0864179813900d203040378155014e15e2037c2f30186430a036c00b01c9017600a82f3027201a406082f107d602b405991ad014e43e40aa850b1942431a015c00900ba0044007802b00da0ffc03780f501ba065c1f38e0d020101be00582f124b6037c115819680db002c0708015005e131c25d85bf0432023a02fc011098e0bc4007822b01ea01ac2df83ff24b605d400a8111005d00ae0048011098e003c0158067045601ac01e85be80570044060800b098e130c14881ab228a165416283e28013030426384c3001e0b4c16c80af00da00240d481ed006a144c5ce400980da02bc02e800f001200ac0c8805f0069002626384c3001e00242e985928057003c057807300de01b406080110016131c17884c30a2200d40ba83e30b2a1b047de840501ca086400a802a80db02bc169805d0182004426384c305e6003c03681ed032207d403986330a4e0e0c25584b1076a4bb42a38071006501b605782d900ba030400884c7001e00c401a80f700be07c403684ab065a151c2f680718cba16f406e85ba80db0b4c007805d015e00d4008803101ee017c16c81a903e20bcc036838300e101b6060863107ce00bc03680c480bf0bc417981f900e60eec288856507050176060801105e2130c179800f03860b4c05781e503ce07ac018803500e603dc28883b5235602341c1404185e2003c05781e5006a1444039403da66a104a008c4c7001e004416482d10082017c060806b00ba01ec2dd9155018200bc00582f3052a09b409c8081007901ee00a8011001e010402f805d010a093c1268037061e00c40588219018200bc164800b07d6303c180842d010e1bfc0db807b052a05140fe4085802a01ac06084c705e6) (ReplayFast.packedGroup 5 0x44c0008cef005a4794697821b043a0744343804702960362004c04b00063b7c00791d51da22afc1f5800919de03bc0168045043229bc09c4011807e0044010804b01963b440818eca804300440c3804b004200dc01a8cef1d96087c016403f9d9a004674d818707aa0044018cca3006d007600e910b006200246a540318096002c34481792526431200ec04b0006007487191270096034400180311dbd00767fe801d00863b7400e804b002e35549b8803f006d010e0218ecb01a200c61ea8031266200da021c04b040e08840168042803b06b400e817d1db9007603a817d003a00da015c0f11b25000600791d517c230d420b844f18e6002c34486e501d62ebc6028cef02f247940168d2f1d96074413e82a10472000494981fb020649ac015803d0ece121c0a783f880973f5c8374037806e439c04c809c806f050c8724023812a02440db80230266086401b4043802e33ba020c35f202500fe3ae80d4806b00d407e4017806a005a01ec03501cd002601a8008806f037c01ac0351da600d48628035258d00168098005201900d606b8183201d00461f88010806700fc861402987a600a200ac015258500c600a88ae805f00540634027802a009a016c01500a500ae00a80fa805300547924021802a19d2009c01518dd004600a8c4c801f005405c400d802a0192005c01501750026007800d0016131c179800f0012015c008801300f200842a5854303d6070c8f68119055e170c04f802b080a00a4405831b06fa0494058855900d100a6179845d05e601e404b800b05e204a453589410052022c87c850b06c6422409d908a8057131c0108011002601e402b854b0a8607ac8f685c30016070c04f82af0592002417882f31e9203b464b8139172a0504535888e8043004c03c801100ae002400786530c8a194401880af005600b4033802f045e0082017c01100ae00c4328802b016203dc092402182460082016c4c705e203d407c806b049e012a015c057002219443228653002601e4004800b05e600b4168826d005608ac086802185e604e423280208057004402b802d001e01ac01580370062194426381350b7d00b600880570ca600c40578067001e00ac01b80b10082151c3288645002601e4017800905e20bcc016803500ee06a41488a01065e0bdc1f18032806b01e401784c705e2130c179831b04d61654019c53b12fa046c1c8803c805b04dc5eb8042805700c405780b100ae01042a380110ca21914329800905e6003c0158557032613b4033845d070600b409b8bd714d60174014402d8016131c26182f300ee4514027402b80ae01042a380110ca2004c03c802f05e6))) (q (ReplayFast.packedGroup 3 0xbf400a801100520f3494980c88013061c00b80090002012c0018cc71a92034c6ab40179ffa4b4401b8009030e005c067922f005e006a00bd2d1004e00da004c0bf1ffa00240088601030d004600080328013000405f8009040e0092004c04b001200dc008803d040e3b340118102802302fc0c380010021002605f818700020024008c03b01a24d1c0154009830e012c0d9800b1ffa1a249b88095258a3b52000c0011d36012c0c380d50002004400e83d5001a0c3c0508407006e01843ae82072186005c6a140019d9a00440c380490096000c5d7800b01d61a6c3728689235a3b7c6028e771d960804004833d002e) (q (ReplayFast.packedGroup 2 0x407c054805b2019002600083af1d4e01441ea901900264bc421f804080070ebc0288001202e3a9c1ea800d19460c4c01b40019ffa005c0c380010096000c004800b1b66370c6dc8113017a003c01691d50432087c55f846b0071002e025800902f2061c00b81130016035406886e50d1246dc00f91e5009a) (ReplayFast.packedGroup 1 0x8ffb000600f40024003875e01440008ea707aa00c40008055203600240018007075e3a9c02883d50032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37195 : (runProg 6 (evenMask 217) (s37195,get4 s37195 0) p37195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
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
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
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
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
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
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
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
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h26 h50 h51 h57 h67 h69 h74 h79 h82 h83 h85 h89 h98 h103 h105 h110 h115 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u90 := (R u26 Z1307 26)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37195 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4010,(R (R Z7492 u82 82) u83 83),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u26 Z1312 26),(R Z4971 u103 103),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2232,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2232,Z2232⟩,⟨(R Z3130 u57 57),Z7078,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z310,(R Z4218 u79 79),(R (R (R Z7576 u21 21) u83 83) u85 85),Z310⟩,⟨(R u32 (R u26 Z1532 26) 32),Z5339,(R u32 (R u26 Z1532 26) 32),(R u32 (R u26 Z1532 26) 32)⟩,⟨(R u48 Z2404 48),(R Z6533 u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3324,(R (R Z7181 u74 74) u105 105),Z3324,Z3324⟩⟩,⟨⟨Z616,Z4396,(R (R Z7666 u21 21) u85 85),Z616⟩,⟨Z1770,Z5494,Z1770,Z1770⟩,⟨(R u49 Z2687 49),(R Z6765 u82 82),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3560,(R (R Z7256 u74 74) u98 98),Z3560,Z3560⟩⟩,⟨⟨Z999,(R Z4628 u103 103),Z7771,Z999⟩,⟨Z1966,(R Z5764 u103 103),Z1966,Z1966⟩,⟨(R u26 Z2962 26),(R Z6888 u83 83),(R u26 Z2962 26),(R u26 Z2962 26)⟩,⟨Z3763,(R Z7356 u98 98),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4062,(R (R (R Z7511 u21 21) u82 82) u85 85),(R (R Z165 u2 2) u3 3)⟩,⟨Z1375,Z5028,Z1375,Z1375⟩,⟨(R u48 Z2254 48),(R Z6240 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3179,(R Z7101 u83 83),Z3179,Z3179⟩⟩,⟨⟨Z379,Z4266,(R Z7600 u83 83),Z379⟩,⟨(R u32 Z1577 32),Z5385,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2462 48),Z6600,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3380,(R Z7200 u74 74),Z3380,Z3380⟩⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4492,(R (R Z7682 u21 21) u85 85),(R (R Z665 u69 69) u79 79)⟩,⟨Z1843,(R Z5563 u103 103),Z1843,Z1843⟩,⟨Z2776,(R (R Z6796 u82 82) u98 98),Z2776,Z2776⟩,⟨Z3620,(R Z7287 u74 74),Z3620,Z3620⟩⟩,⟨⟨Z1107,Z4670,Z1107,Z1107⟩,⟨(R u48 Z2032 48),Z5815,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3018,(R (R (R Z6947 u21 21) u82 82) u85 85),Z3018,Z3018⟩,⟨Z3827,Z7386,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4110,(R (R Z7529 u82 82) u98 98),(R u1 Z205 1)⟩,⟨(R u32 (R u26 Z1424 26) 32),Z5114,(R u32 (R u26 Z1424 26) 32),(R u32 (R u26 Z1424 26) 32)⟩,⟨Z2301,(R Z6380 u82 82),Z2301,Z2301⟩,⟨Z3235,(R (R Z7121 u89 89) u105 105),Z3235,Z3235⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z4302,(R (R (R Z7634 u21 21) u85 85) u89 89),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R u32 Z1634 32),Z5429,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2508 113),Z6715,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3437,(R (R Z7219 u74 74) u83 83),Z3437,Z3437⟩⟩,⟨⟨Z735,Z4536,(R (R Z7705 u89 89) u105 105),Z735⟩,⟨Z1874,Z5663,Z1874,Z1874⟩,⟨Z2822,(R Z6816 u83 83),Z2822,Z2822⟩,⟨Z3660,(R Z7315 u82 82),Z3660,Z3660⟩⟩,⟨⟨Z1194,Z4726,Z1194,Z1194⟩,⟨(R Z2079 u103 103),Z5942,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R Z3050 u115 115),(R (R Z6979 u21 21) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z3862,(R Z7419 u83 83),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z287,Z4170,(R Z7552 u82 82),Z287⟩,⟨Z1485,Z5173,Z1485,Z1485⟩,⟨(R (R Z2344 u105 105) u110 110),(R (R Z6464 u21 21) u85 85),(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,⟨Z3264,Z7148,Z3264,Z3264⟩⟩,⟨⟨(R (R Z560 u67 67) u79 79),Z4346,(R (R (R Z7650 u21 21) u85 85) u98 98),(R (R Z560 u67 67) u79 79)⟩,⟨(R u96 Z1656 96),(R Z5473 u103 103),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6742,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3489,(R (R (R Z7238 u74 74) u89 89) u98 98),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4582,(R Z7727 u89 89),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1924,Z5706,Z1924,Z1924⟩,⟨Z2876,(R Z6835 u89 89),Z2876,Z2876⟩,⟨Z3706,(R (R Z7339 u21 21) u85 85),Z3706,Z3706⟩⟩,⟨⟨(R u32 Z1219 32),Z4920,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2183 u98 98) u105 105) u110 110),(R Z6116 u82 82),(R (R (R Z2183 u98 98) u105 105) u110 110),(R (R (R Z2183 u98 98) u105 105) u110 110)⟩,⟨Z3094,(R Z7049 u74 74),Z3094,Z3094⟩,⟨Z3883,(R Z7441 u89 89),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4022,(R (R Z7498 u82 82) u83 83),(R u65 Z31 65)⟩,⟨(R u26 Z1316 26),Z4997,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2236 u105 105),(R (R Z6192 u74 74) u89 89),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3135,(R (R Z7085 u82 82) u98 98),Z3135,Z3135⟩⟩,⟨⟨Z320,(R Z4230 u79 79),(R (R Z7580 u83 83) u89 89),Z320⟩,⟨(R u96 Z1547 96),Z5362,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2408 48),(R (R Z6541 u98 98) u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3328,(R Z7185 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z622,Z4406,(R (R (R Z7670 u21 21) u85 85) u105 105),Z622⟩,⟨(R (R Z1812 u103 103) u115 115),(R Z5524 u103 103),(R (R Z1812 u103 103) u115 115),(R (R Z1812 u103 103) u115 115)⟩,⟨Z2734,(R Z6769 u98 98),Z2734,Z2734⟩,⟨Z3572,(R Z7266 u74 74),Z3572,Z3572⟩⟩,⟨⟨Z1010,(R Z4642 u103 103),(R Z7780 u105 105),Z1010⟩,⟨(R (R Z1975 u98 98) u110 110),Z5788,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨Z2983,Z6895,Z2983,Z2983⟩,⟨Z3769,Z7362,Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z184,Z4076,(R (R (R Z7515 u82 82) u89 89) u105 105),Z184⟩,⟨Z1385,Z5073,Z1385,Z1385⟩,⟨(R u48 Z2261 48),Z6315,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3189,(R (R Z7109 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨Z385,Z4274,(R (R Z7605 u83 83) u105 105),Z385⟩,⟨(R u32 Z1581 32),(R Z5394 u103 103),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2473 112),Z6620,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3394,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3394,Z3394⟩⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4502,(R (R Z7688 u89 89) u98 98),(R (R Z670 u69 69) u79 79)⟩,⟨Z1852,Z5571,Z1852,Z1852⟩,⟨(R Z2783 u117 117),(R Z6802 u82 82),(R Z2783 u117 117),(R Z2783 u117 117)⟩,⟨Z3637,(R Z7294 u83 83),Z3637,Z3637⟩⟩,⟨⟨Z1137,Z4686,Z1137,Z1137⟩,⟨(R u48 Z2041 48),(R Z5836 u103 103),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3026,(R Z6955 u82 82),Z3026,Z3026⟩,⟨Z3831,Z7397,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z247,Z4126,(R Z7537 u82 82),Z247⟩,⟨(R u32 Z1431 32),Z5131,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2306,(R (R (R Z6402 u21 21) u83 83) u85 85),Z2306,Z2306⟩,⟨Z3250,(R Z7129 u98 98),Z3250,Z3250⟩⟩,⟨⟨(R u26 Z478 26),Z4314,(R (R (R Z7638 u21 21) u85 85) u89 89),(R u26 Z478 26)⟩,⟨(R u96 Z1644 96),Z5447,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2519 113),Z6725,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3451,(R (R Z7225 u74 74) u83 83),Z3451,Z3451⟩⟩,⟨⟨Z745,Z4550,(R Z7709 u89 89),Z745⟩,⟨Z1881,Z5671,Z1881,Z1881⟩,⟨(R (R Z2838 u103 103) u115 115),(R (R Z6821 u21 21) u85 85),(R (R Z2838 u103 103) u115 115),(R (R Z2838 u103 103) u115 115)⟩,⟨Z3668,(R (R (R Z7320 u21 21) u83 83) u85 85),Z3668,Z3668⟩⟩,⟨⟨(R Z1198 u85 85),Z4737,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6004 u105 105),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3074,(R Z6990 u89 89),Z3074,Z3074⟩,⟨Z3868,(R (R (R Z7424 u21 21) u85 85) u98 98),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z291,Z4182,(R Z7558 u82 82),Z291⟩,⟨Z1508,(R Z5248 u79 79),Z1508,Z1508⟩,⟨(R u48 Z2350 48),(R (R Z6476 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7160,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z567,Z4354,(R (R Z7654 u21 21) u85 85),Z567⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5477,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2670,(R Z6748 u74 74),Z2670,Z2670⟩,⟨Z3500,(R (R Z7242 u74 74) u89 89),Z3500,Z3500⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4594,(R Z7736 u98 98),(R (R Z906 u2 2) u50 50)⟩,⟨Z1931,Z5719,Z1931,Z1931⟩,⟨Z2885,(R (R Z6841 u98 98) u105 105),Z2885,Z2885⟩,⟨Z3721,(R (R Z7343 u89 89) u98 98),Z3721,Z3721⟩⟩,⟨⟨(R u96 Z1235 96),Z4940,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2188 u74 74) u98 98) u110 110),(R Z6127 u89 89),(R (R (R Z2188 u74 74) u98 98) u110 110),(R (R (R Z2188 u74 74) u98 98) u110 110)⟩,⟨Z3101,(R Z7055 u83 83),Z3101,Z3101⟩,⟨Z3919,(R (R Z7446 u98 98) u105 105),Z3919,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z4030,(R (R (R Z7503 u21 21) u82 82) u85 85),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R u26 Z1328 26),Z5011,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2240,(R (R Z6205 u74 74) u105 105),Z2240,Z2240⟩,⟨Z3147,(R Z7091 u82 82),Z3147,Z3147⟩⟩,⟨⟨(R (R (R (R Z348 u67 67) u69 69) u79 79) u103 103),(R Z4238 u79 79),(R (R Z7589 u83 83) u98 98),(R (R (R (R Z348 u67 67) u69 69) u79 79) u103 103)⟩,⟨(R u96 Z1560 96),(R Z5374 u103 103),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2428 112),(R Z6552 u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3337,(R (R Z7189 u74 74) u83 83),Z3337,Z3337⟩⟩,⟨⟨Z634,Z4470,(R (R Z7674 u21 21) u85 85),Z634⟩,⟨Z1820,Z5541,Z1820,Z1820⟩,⟨Z2750,Z6775,Z2750,Z2750⟩,⟨Z3595,(R (R Z7273 u74 74) u105 105),Z3595,Z3595⟩⟩,⟨⟨Z1034,Z4654,Z7791,Z1034⟩,⟨Z1990,Z5797,Z1990,Z1990⟩,⟨(R Z2995 u90 90),(R (R Z6903 u74 74) u82 82),(R Z2995 u90 90),(R Z2995 u90 90)⟩,⟨Z3793,Z7368,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4084,(R (R Z7519 u82 82) u89 89),(R Z188 u67 67)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5082,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 Z2275 112),(R (R (R Z6354 u21 21) u82 82) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3206,(R (R Z7113 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z392,(R Z4282 u103 103),(R (R Z7616 u83 83) u105 105),Z392⟩,⟨(R u96 Z1602 96),Z5402,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2481 112),(R Z6652 u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3424,(R (R Z7209 u74 74) u82 82),Z3424,Z3424⟩⟩,⟨⟨Z694,Z4514,(R (R Z7692 u89 89) u98 98),Z694⟩,⟨(R Z1865 u98 98),Z5582,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2789,(R (R Z6807 u83 83) u89 89),Z2789,Z2789⟩,⟨Z3644,(R (R Z7307 u82 82) u83 83),Z3644,Z3644⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4702,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u48 Z2048 48),Z5862,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3032,(R Z6966 u83 83),Z3032,Z3032⟩,⟨Z3854,(R (R Z7404 u82 82) u105 105),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z262,Z4142,(R Z7543 u82 82),Z262⟩,⟨(R u96 Z1446 96),Z5147,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2315,(R Z6448 u83 83),Z2315,Z2315⟩,⟨Z3254,(R Z7135 u98 98),Z3254,Z3254⟩⟩,⟨⟨Z522,Z4326,(R (R (R Z7642 u21 21) u85 85) u89 89),Z522⟩,⟨(R u96 Z1648 96),Z5455,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2550 113),(R Z6734 u82 82),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3456,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3456,Z3456⟩⟩,⟨⟨Z749,Z4562,(R (R Z7715 u89 89) u105 105),Z749⟩,⟨Z1891,Z5679,Z1891,Z1891⟩,⟨Z2864,(R (R Z6825 u21 21) u85 85),Z2864,Z2864⟩,⟨Z3680,(R Z7328 u83 83),Z3680,Z3680⟩⟩,⟨⟨(R u32 Z1203 32),Z4793,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2141,Z6020,Z2141,Z2141⟩,⟨Z3080,Z7029,Z3080,Z3080⟩,⟨Z3875,(R (R Z7428 u21 21) u85 85),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4194 u79 79),(R (R (R (R Z7568 u21 21) u83 83) u85 85) u98 98),(R Z295 u69 69)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5315,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2360 48),(R (R Z6488 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7173 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z590,Z4374,(R (R Z7658 u21 21) u85 85),Z590⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5484 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2674,(R (R Z6753 u74 74) u89 89),Z2674,Z2674⟩,⟨Z3506,(R (R Z7246 u74 74) u89 89),Z3506,Z3506⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4605,(R Z7747 u98 98),(R (R Z960 u3 3) u51 51)⟩,⟨Z1941,Z5732,Z1941,Z1941⟩,⟨Z2892,Z6857,Z2892,Z2892⟩,⟨Z3735,(R Z7347 u89 89),Z3735,Z3735⟩⟩,⟨⟨(R u96 Z1242 96),Z4946,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2204,Z6155,Z2204,Z2204⟩,⟨Z3108,Z7060,Z3108,Z3108⟩,⟨Z3978,(R Z7454 u105 105),Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4050,(R (R (R Z7507 u21 21) u82 82) u85 85),Z160⟩,⟨Z1360,Z5016,Z1360,Z1360⟩,⟨(R u48 Z2247 48),(R Z6221 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3156 u117 117),(R (R Z7097 u83 83) u98 98),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z354,Z4254,(R (R Z7595 u83 83) u98 98),Z354⟩,⟨(R u32 Z1573 32),Z5381,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2456 48),(R Z6561 u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3357,(R Z7196 u74 74),Z3357,Z3357⟩⟩,⟨⟨Z650,(R Z4482 u103 103),(R (R Z7678 u21 21) u85 85),Z650⟩,⟨Z1828,Z5550,Z1828,Z1828⟩,⟨(R Z2757 u50 50),(R (R Z6781 u21 21) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3616,(R Z7279 u74 74),Z3616,Z3616⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4662,Z7808,(R (R Z1038 u82 82) u83 83)⟩,⟨Z1999,Z5801,Z1999,Z1999⟩,⟨Z2999,(R Z6914 u74 74),Z2999,Z2999⟩,⟨Z3813,Z7375,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4096,(R (R (R Z7524 u82 82) u98 98) u105 105),(R Z192 u67 67)⟩,⟨(R u32 (R u26 Z1414 26) 32),Z5093,(R u32 (R u26 Z1414 26) 32),(R u32 (R u26 Z1414 26) 32)⟩,⟨(R u112 Z2285 112),(R (R Z6359 u82 82) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3211,(R (R Z7117 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z403,Z4292,(R Z7627 u83 83),Z403⟩,⟨(R Z1624 u79 79),Z5413,(R Z1624 u79 79),(R Z1624 u79 79)⟩,⟨(R u112 Z2485 112),Z6680,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3432,(R (R Z7214 u74 74) u82 82),Z3432,Z3432⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4526,(R Z7701 u89 89),(R (R Z719 u74 74) u110 110)⟩,⟨Z1869,Z5654,Z1869,Z1869⟩,⟨Z2797,(R (R Z6811 u83 83) u105 105),Z2797,Z2797⟩,⟨Z3651,(R Z7311 u82 82),Z3651,Z3651⟩⟩,⟨⟨Z1154,Z4714,Z1154,Z1154⟩,⟨(R u112 Z2071 112),Z5869,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3044,(R (R Z6974 u21 21) u85 85),Z3044,Z3044⟩,⟨Z3858,(R (R (R Z7411 u21 21) u83 83) u85 85),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4158 u103 103),(R (R Z7547 u82 82) u105 105),(R Z272 u2 2)⟩,⟨(R Z1463 u90 90),Z5160,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨Z2337,(R (R (R Z6456 u21 21) u85 85) u98 98),Z2337,Z2337⟩,⟨Z3259,Z7143,Z3259,Z3259⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4336,(R (R (R Z7646 u21 21) u85 85) u98 98),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1652 96),Z5466,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2645,(R Z6738 u98 98),Z2645,Z2645⟩,⟨Z3464,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3464,Z3464⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4570,(R Z7720 u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1897,Z5693,Z1897,Z1897⟩,⟨Z2869,(R (R Z6829 u89 89) u98 98),Z2869,Z2869⟩,⟨Z3699,(R (R Z7334 u21 21) u85 85),Z3699,Z3699⟩⟩,⟨⟨(R u32 Z1212 32),Z4911,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2155,(R Z6064 u98 98),Z2155,Z2155⟩,⟨Z3087,(R (R Z7043 u74 74) u98 98),Z3087,Z3087⟩,⟨Z3879,(R (R Z7433 u21 21) u85 85),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z300,(R Z4210 u79 79),(R (R (R Z7572 u21 21) u83 83) u85 85),Z300⟩,⟨(R u32 Z1522 32),Z5328,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2364 48),(R Z6516 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3320,(R (R Z7177 u74 74) u89 89),Z3320,Z3320⟩⟩,⟨⟨Z611,Z4386,(R (R Z7662 u21 21) u85 85),Z611⟩,⟨(R (R Z1735 u2 2) u50 50),Z5489,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R Z2678 u115 115),(R Z6759 u74 74),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3528,(R (R Z7251 u74 74) u98 98),Z3528,Z3528⟩⟩,⟨⟨Z992,Z4618,(R Z7755 u98 98),Z992⟩,⟨Z1950,Z5743,Z1950,Z1950⟩,⟨(R (R Z2942 u89 89) u105 105),Z6871,(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,⟨Z3759,(R Z7351 u89 89),Z3759,Z3759⟩⟩,⟨⟨Z1250,Z4957,Z1250,Z1250⟩,⟨Z2214,(R Z6172 u74 74),Z2214,Z2214⟩,⟨Z3120,(R (R Z7070 u21 21) u85 85),Z3120,Z3120⟩,⟨Z3990,Z7467,Z3990,Z3990⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4012,(R (R (R Z7494 u82 82) u83 83) u105 105),(R u65 Z21 65)⟩,⟨(R u26 Z1313 26),Z4991,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2233,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2233,Z2233⟩,⟨(R Z3131 u57 57),(R (R Z7082 u82 82) u83 83),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z314,(R (R Z4222 u79 79) u103 103),(R (R (R Z7577 u21 21) u83 83) u85 85),Z314⟩,⟨(R u32 Z1533 32),Z5352,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2405 48),(R Z6535 u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3325,(R Z7182 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R Z617 u74 74),Z4398,(R (R (R Z7667 u21 21) u85 85) u105 105),(R Z617 u74 74)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5498,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u49 Z2692 49),(R Z6766 u83 83),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3561,(R (R Z7258 u74 74) u105 105),Z3561,Z3561⟩⟩,⟨⟨Z1001,(R Z4630 u103 103),Z7773,Z1001⟩,⟨(R (R Z1971 u98 98) u110 110),(R Z5765 u103 103),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u26 Z2965 26),(R (R Z6889 u21 21) u85 85),(R u26 Z2965 26),(R u26 Z2965 26)⟩,⟨Z3764,(R Z7359 u98 98),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z178,Z4064,(R (R (R Z7512 u82 82) u89 89) u98 98),Z178⟩,⟨Z1376,Z5036,Z1376,Z1376⟩,⟨(R u48 Z2255 48),Z6284,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3181,(R Z7103 u83 83),Z3181,Z3181⟩⟩,⟨⟨Z380,Z4268,(R Z7601 u83 83),Z380⟩,⟨(R u32 Z1578 32),Z5386,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2463 48),Z6608,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3385,(R Z7201 u74 74),Z3385,Z3385⟩⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4494,(R (R Z7684 u21 21) u85 85),(R (R Z666 u69 69) u79 79)⟩,⟨Z1844,(R Z5564 u103 103),Z1844,Z1844⟩,⟨Z2780,(R Z6797 u82 82),Z2780,Z2780⟩,⟨Z3632,(R Z7290 u74 74),Z3632,Z3632⟩⟩,⟨⟨Z1108,Z4674,Z1108,Z1108⟩,⟨(R u48 Z2035 48),Z5816,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6948 u82 82) u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3828,Z7392,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4114,(R (R Z7530 u82 82) u98 98),(R u1 Z207 1)⟩,⟨(R u32 (R u26 Z1425 26) 32),Z5127,(R u32 (R u26 Z1425 26) 32),(R u32 (R u26 Z1425 26) 32)⟩,⟨Z2302,(R Z6384 u82 82),Z2302,Z2302⟩,⟨Z3236,(R Z7122 u89 89),Z3236,Z3236⟩⟩,⟨⟨(R u26 Z471 26),Z4306,(R (R (R Z7635 u21 21) u85 85) u89 89),(R u26 Z471 26)⟩,⟨(R u32 Z1636 32),Z5430,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2509 113),(R Z6717 u82 82),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3439,(R (R (R Z7220 u74 74) u83 83) u105 105),Z3439,Z3439⟩⟩,⟨⟨Z739,Z4538,(R Z7706 u89 89),Z739⟩,⟨Z1875,Z5665,Z1875,Z1875⟩,⟨(R (R (R Z2834 u103 103) u115 115) u117 117),(R (R (R Z6818 u21 21) u85 85) u89 89),(R (R (R Z2834 u103 103) u115 115) u117 117),(R (R (R Z2834 u103 103) u115 115) u117 117)⟩,⟨Z3661,(R Z7316 u82 82),Z3661,Z3661⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4730,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2084,(R Z5964 u74 74),Z2084,Z2084⟩,⟨(R Z3051 u115 115),(R (R Z6981 u21 21) u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z3863,(R Z7421 u83 83),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z288,Z4172,(R Z7553 u82 82),Z288⟩,⟨Z1489,Z5176,Z1489,Z1489⟩,⟨(R Z2345 u110 110),(R (R (R Z6468 u21 21) u85 85) u105 105),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7154 u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z562 u67 67),Z4348,(R (R (R Z7651 u21 21) u85 85) u98 98),(R Z562 u67 67)⟩,⟨(R u96 Z1657 96),Z5474,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6743,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3495,(R (R Z7239 u74 74) u89 89),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4586,(R Z7730 u89 89),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1925,Z5707,Z1925,Z1925⟩,⟨Z2878,(R Z6836 u89 89),Z2878,Z2878⟩,⟨Z3708,(R (R Z7340 u21 21) u85 85),Z3708,Z3708⟩⟩,⟨⟨(R u32 Z1221 32),(R Z4923 u79 79),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R (R Z2184 u74 74) u98 98) u105 105) u110 110),(R (R Z6122 u21 21) u85 85),(R (R (R (R Z2184 u74 74) u98 98) u105 105) u110 110),(R (R (R (R Z2184 u74 74) u98 98) u105 105) u110 110)⟩,⟨Z3098,(R Z7050 u74 74),Z3098,Z3098⟩,⟨Z3884,(R Z7442 u89 89),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4024,(R (R Z7499 u82 82) u83 83),(R u65 Z32 65)⟩,⟨(R u26 Z1317 26),Z5001,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2237 u105 105),(R (R Z6193 u74 74) u98 98),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3137,(R Z7087 u82 82),Z3137,Z3137⟩⟩,⟨⟨(R Z322 u3 3),(R Z4232 u79 79),(R (R Z7582 u83 83) u89 89),(R Z322 u3 3)⟩,⟨(R u96 Z1548 96),Z5363,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2409 48),(R (R Z6543 u98 98) u105 105),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3331,(R Z7186 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z628,Z4410,(R (R (R Z7671 u21 21) u85 85) u105 105),Z628⟩,⟨(R (R (R Z1814 u67 67) u103 103) u115 115),(R Z5534 u103 103),(R (R (R Z1814 u67 67) u103 103) u115 115),(R (R (R Z1814 u67 67) u103 103) u115 115)⟩,⟨Z2738,Z6770,Z2738,Z2738⟩,⟨Z3575,(R Z7268 u74 74),Z3575,Z3575⟩⟩,⟨⟨Z1011,(R Z4646 u103 103),(R Z7781 u105 105),Z1011⟩,⟨(R (R Z1976 u98 98) u110 110),(R Z5792 u103 103),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨Z2984,Z6896,Z2984,Z2984⟩,⟨Z3771,Z7364,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z185,Z4078,(R (R Z7516 u82 82) u89 89),Z185⟩,⟨Z1396,Z5078,Z1396,Z1396⟩,⟨(R u112 Z2269 112),Z6348,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3193,(R (R Z7110 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z386,Z4276,(R Z7608 u83 83),Z386⟩,⟨(R u32 Z1582 32),Z5397,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2474 112),(R Z6632 u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3395,(R (R (R Z7205 u74 74) u82 82) u98 98),Z3395,Z3395⟩⟩,⟨⟨Z671,Z4506,(R (R Z7689 u89 89) u98 98),Z671⟩,⟨Z1854,Z5579,Z1854,Z1854⟩,⟨(R Z2784 u117 117),(R Z6803 u82 82),(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3639,(R (R Z7295 u21 21) u85 85),Z3639,Z3639⟩⟩,⟨⟨Z1141,Z4690,Z1141,Z1141⟩,⟨(R u48 Z2044 48),(R Z5837 u103 103),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3028,(R (R (R Z6959 u21 21) u83 83) u85 85),Z3028,Z3028⟩,⟨Z3832,(R (R (R Z7399 u21 21) u82 82) u85 85),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z251,Z4128,(R (R Z7539 u82 82) u105 105),Z251⟩,⟨(R u32 Z1432 32),Z5137,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2312,(R (R (R Z6404 u21 21) u83 83) u85 85),Z2312,Z2312⟩,⟨Z3251,(R Z7131 u98 98),Z3251,Z3251⟩⟩,⟨⟨Z512,Z4316,(R (R (R Z7639 u21 21) u85 85) u89 89),Z512⟩,⟨(R u96 Z1645 96),Z5449,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2520 113),Z6726,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3452,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z3452,Z3452⟩⟩,⟨⟨Z746,Z4554,(R Z7710 u89 89),Z746⟩,⟨Z1885,(R Z5672 u103 103),Z1885,Z1885⟩,⟨(R (R (R Z2839 u103 103) u115 115) u117 117),(R (R (R Z6822 u21 21) u85 85) u105 105),(R (R (R Z2839 u103 103) u115 115) u117 117),(R (R (R Z2839 u103 103) u115 115) u117 117)⟩,⟨Z3670,(R Z7323 u83 83),Z3670,Z3670⟩⟩,⟨⟨(R Z1199 u83 83),(R Z4743 u103 103),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6005,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3075,(R Z6996 u98 98),Z3075,Z3075⟩,⟨Z3869,(R (R Z7425 u21 21) u85 85),Z3869,Z3869⟩⟩⟩,⟨⟨⟨Z292,Z4186,(R Z7561 u82 82),Z292⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z5257 u79 79),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2351 48),(R (R Z6480 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7163,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z568,Z4358,(R (R Z7655 u21 21) u85 85),Z568⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5478,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2671,(R (R Z6750 u74 74) u82 82),Z2671,Z2671⟩,⟨Z3501,(R (R Z7243 u74 74) u89 89),Z3501,Z3501⟩⟩,⟨⟨Z941,Z4596,(R Z7737 u98 98),Z941⟩,⟨Z1933,Z5724,Z1933,Z1933⟩,⟨Z2887,(R Z6842 u98 98),Z2887,Z2887⟩,⟨Z3722,(R Z7344 u89 89),Z3722,Z3722⟩⟩,⟨⟨(R u96 Z1236 96),Z4943,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2189,(R Z6130 u98 98),Z2189,Z2189⟩,⟨Z3103,(R (R Z7056 u21 21) u85 85),Z3103,Z3103⟩,⟨Z3951,(R Z7451 u98 98),Z3951,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4034,(R (R (R Z7504 u21 21) u82 82) u85 85),Z141⟩,⟨(R u26 Z1329 26),Z5012,(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R Z2241 u105 105),(R Z6209 u74 74),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R Z3152 u117 117),(R Z7092 u82 82),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),(R Z4242 u79 79),(R (R (R Z7590 u83 83) u98 98) u105 105),(R (R (R Z349 u67 67) u69 69) u103 103)⟩,⟨(R u96 Z1561 96),Z5375,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2430 112),(R Z6556 u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3339,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z638,Z4474,(R (R Z7675 u21 21) u85 85),Z638⟩,⟨Z1821,(R Z5543 u103 103),Z1821,Z1821⟩,⟨Z2754,Z6776,Z2754,Z2754⟩,⟨Z3613,(R (R Z7274 u74 74) u105 105),Z3613,Z3613⟩⟩,⟨⟨Z1035,Z4656,Z7796,Z1035⟩,⟨Z1991,Z5798,Z1991,Z1991⟩,⟨(R Z2996 u90 90),(R (R (R Z6905 u21 21) u74 74) u85 85),(R Z2996 u90 90),(R Z2996 u90 90)⟩,⟨Z3794,Z7369,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4086,(R (R Z7521 u82 82) u89 89),(R Z189 u67 67)⟩,⟨(R (R Z1410 u83 83) u89 89),Z5087,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u112 Z2279 112),(R (R (R Z6355 u21 21) u82 82) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3207 u110 110),(R (R Z7114 u21 21) u85 85),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z398,Z4286,(R (R Z7617 u83 83) u105 105),Z398⟩,⟨(R u96 Z1603 96),Z5403,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2482 112),Z6656,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3427,(R (R Z7210 u74 74) u82 82),Z3427,Z3427⟩⟩,⟨⟨Z695,Z4516,(R (R Z7694 u89 89) u98 98),Z695⟩,⟨(R Z1866 u98 98),Z5585,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2791,(R (R Z6808 u83 83) u98 98),Z2791,Z2791⟩,⟨Z3645,(R (R (R Z7308 u21 21) u82 82) u85 85),Z3645,Z3645⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4706,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u48 Z2050 48),Z5864,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3035,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3035,Z3035⟩,⟨Z3855,(R Z7405 u82 82),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z263,Z4146,(R Z7544 u82 82),Z263⟩,⟨(R u96 Z1456 96),Z5150,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2319,(R (R (R Z6449 u21 21) u85 85) u89 89),Z2319,Z2319⟩,⟨Z3255,(R Z7138 u105 105),Z3255,Z3255⟩⟩,⟨⟨Z531,Z4330,(R (R (R Z7643 u21 21) u85 85) u98 98),Z531⟩,⟨(R u96 Z1649 96),Z5458,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2553 113),(R Z6735 u83 83),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3460,(R (R (R (R Z7231 u21 21) u74 74) u85 85) u105 105),Z3460,Z3460⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4564,(R (R Z7716 u89 89) u105 105),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1893,(R Z5686 u103 103),Z1893,Z1893⟩,⟨Z2865,(R (R Z6826 u21 21) u85 85),Z2865,Z2865⟩,⟨Z3682,(R Z7330 u83 83),Z3682,Z3682⟩⟩,⟨⟨(R u32 Z1206 32),Z4812,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2144,(R Z6035 u74 74),Z2144,Z2144⟩,⟨Z3081,(R (R Z7039 u74 74) u82 82),Z3081,Z3081⟩,⟨Z3876,(R (R Z7429 u21 21) u85 85),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4196 u79 79),(R (R (R Z7569 u21 21) u83 83) u85 85),(R Z296 u69 69)⟩,⟨Z1519,Z5320,Z1519,Z1519⟩,⟨(R u48 Z2361 48),(R (R Z6492 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3317,(R (R Z7174 u74 74) u82 82),Z3317,Z3317⟩⟩,⟨⟨Z591,Z4378,(R (R Z7659 u21 21) u85 85),Z591⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5486 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2675 u115 115),(R (R Z6754 u74 74) u98 98),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3510,(R (R Z7247 u74 74) u89 89),Z3510,Z3510⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4606,(R (R Z7752 u98 98) u105 105),(R (R Z962 u3 3) u51 51)⟩,⟨Z1943,Z5737,Z1943,Z1943⟩,⟨(R u113 Z2921 113),Z6858,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3741,(R Z7348 u89 89),Z3741,Z3741⟩⟩,⟨⟨(R u96 Z1244 96),Z4951,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2205,Z6156,Z2205,Z2205⟩,⟨Z3109,Z7064,Z3109,Z3109⟩,⟨(R Z3982 u79 79),Z7459,(R Z3982 u79 79),(R Z3982 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z4054 u79 79),(R (R (R Z7508 u21 21) u82 82) u85 85),Z161⟩,⟨Z1362,Z5020,Z1362,Z1362⟩,⟨(R u48 Z2248 48),(R Z6222 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3157 u117 117),(R Z7098 u83 83),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z374,Z4256,(R Z7597 u83 83),Z374⟩,⟨(R u32 Z1574 32),(R Z5382 u103 103),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2458 48),Z6572,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3359,(R Z7197 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z651,Z4486,(R (R Z7679 u21 21) u85 85),Z651⟩,⟨Z1830,Z5555,Z1830,Z1830⟩,⟨Z2771,(R (R Z6793 u82 82) u83 83),Z2771,Z2771⟩,⟨Z3617,(R Z7280 u74 74),Z3617,Z3617⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4664,Z7812,(R (R Z1039 u82 82) u83 83)⟩,⟨Z2001,Z5811,Z2001,Z2001⟩,⟨Z3005,(R (R Z6920 u21 21) u85 85),Z3005,Z3005⟩,⟨Z3821,(R Z7380 u105 105),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4098,(R (R Z7525 u82 82) u98 98),(R u1 Z195 1)⟩,⟨(R u32 Z1418 32),Z5095,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2286 112),(R (R Z6361 u82 82) u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3222,(R (R Z7118 u89 89) u98 98),Z3222,Z3222⟩⟩,⟨⟨Z404,Z4294,(R Z7629 u83 83),Z404⟩,⟨(R u32 Z1627 32),Z5416,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 (R Z2487 u110 110) 112),Z6701,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3433,(R (R (R (R Z7215 u21 21) u74 74) u83 83) u85 85),Z3433,Z3433⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4530,(R Z7702 u89 89),(R (R Z720 u74 74) u110 110)⟩,⟨(R Z1870 u98 98),Z5656,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2803,(R Z6812 u83 83),Z2803,Z2803⟩,⟨Z3654,(R Z7312 u82 82),Z3654,Z3654⟩⟩,⟨⟨Z1167,Z4715,Z1167,Z1167⟩,⟨(R u112 Z2073 112),Z5870,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3046 u115 115),(R (R (R Z6975 u21 21) u85 85) u105 105),(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z3859,(R (R Z7412 u83 83) u89 89),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z284,Z4162,(R (R Z7549 u82 82) u105 105),Z284⟩,⟨Z1466,Z5163,Z1466,Z1466⟩,⟨Z2341,(R (R Z6457 u21 21) u85 85),Z2341,Z2341⟩,⟨Z3260,(R Z7145 u105 105),Z3260,Z3260⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z4338 u103 103),(R (R (R Z7647 u21 21) u85 85) u98 98),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1653 96),Z5467,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2646,Z6739,Z2646,Z2646⟩,⟨Z3465,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3465,Z3465⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4572,(R Z7721 u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5697,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨Z2870,(R Z6830 u89 89),Z2870,Z2870⟩,⟨Z3701,(R (R Z7335 u21 21) u85 85),Z3701,Z3701⟩⟩,⟨⟨(R u32 Z1215 32),Z4912,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2156,Z6084,Z2156,Z2156⟩,⟨Z3088,(R (R Z7046 u74 74) u105 105),Z3088,Z3088⟩,⟨Z3880,(R (R Z7434 u89 89) u98 98),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z302,(R Z4212 u79 79),(R (R (R Z7573 u21 21) u83 83) u85 85),Z302⟩,⟨(R u32 Z1523 32),Z5330,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2401,(R Z6524 u89 89),Z2401,Z2401⟩,⟨Z3321,(R (R Z7178 u74 74) u98 98),Z3321,Z3321⟩⟩,⟨⟨(R Z612 u74 74),(R Z4390 u103 103),(R (R Z7663 u21 21) u85 85),(R Z612 u74 74)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5490,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R Z2679 u115 115),(R Z6761 u74 74),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3540,(R (R Z7253 u74 74) u98 98),Z3540,Z3540⟩⟩,⟨⟨Z993,(R Z4622 u103 103),(R Z7768 u98 98),Z993⟩,⟨Z1953,Z5746,Z1953,Z1953⟩,⟨Z2946,Z6872,Z2946,Z2946⟩,⟨Z3760,(R Z7352 u89 89),Z3760,Z3760⟩⟩,⟨⟨(R u26 Z1255 26),Z4959,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2223,(R (R Z6178 u74 74) u82 82),Z2223,Z2223⟩,⟨Z3121,Z7073,Z3121,Z3121⟩,⟨Z3994,(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),Z3994,Z3994⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4014,(R (R Z7496 u82 82) u83 83),(R u65 Z22 65)⟩,⟨(R u26 Z1314 26),Z4995,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2234,(R (R (R Z6187 u21 21) u74 74) u85 85),Z2234,Z2234⟩,⟨Z3132,(R (R (R Z7083 u21 21) u82 82) u85 85),Z3132,Z3132⟩⟩,⟨⟨Z315,(R Z4226 u79 79),(R (R (R Z7578 u83 83) u89 89) u98 98),Z315⟩,⟨(R u32 Z1534 32),Z5353,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2406 48),(R Z6536 u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3326,(R Z7183 u74 74),Z3326,Z3326⟩⟩,⟨⟨Z618,Z4400,(R (R (R Z7668 u21 21) u85 85) u105 105),Z618⟩,⟨(R (R Z1789 u3 3) u51 51),Z5502,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u49 Z2693 49),(R (R Z6767 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3564,(R Z7262 u74 74),Z3564,Z3564⟩⟩,⟨⟨Z1005,(R Z4634 u103 103),Z7774,Z1005⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z5767 u103 103),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6890 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3765,(R Z7360 u98 98),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z180,Z4066,(R (R Z7513 u82 82) u89 89),Z180⟩,⟨Z1380,Z5041,Z1380,Z1380⟩,⟨(R u48 Z2259 48),Z6292,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3182,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3182,Z3182⟩⟩,⟨⟨Z382,Z4270,(R Z7602 u83 83),Z382⟩,⟨(R u32 Z1579 32),Z5389,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2465 48),Z6612,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3392,(R (R (R Z7202 u74 74) u82 82) u83 83),Z3392,Z3392⟩⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4496,(R (R Z7685 u21 21) u85 85),(R (R Z668 u69 69) u79 79)⟩,⟨Z1850,(R Z5565 u103 103),Z1850,Z1850⟩,⟨(R Z2781 u117 117),(R Z6798 u82 82),(R Z2781 u117 117),(R Z2781 u117 117)⟩,⟨Z3633,(R Z7291 u74 74),Z3633,Z3633⟩⟩,⟨⟨Z1114,Z4678,Z1114,Z1114⟩,⟨(R u48 Z2038 48),(R Z5832 u103 103),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6949 u82 82) u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3829,Z7393,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4118,(R Z7531 u82 82),(R u1 Z212 1)⟩,⟨(R u32 (R u26 Z1426 26) 32),Z5128,(R u32 (R u26 Z1426 26) 32),(R u32 (R u26 Z1426 26) 32)⟩,⟨Z2303,(R Z6392 u82 82),Z2303,Z2303⟩,⟨Z3248,(R Z7124 u89 89),Z3248,Z3248⟩⟩,⟨⟨Z472,Z4310,(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),Z472⟩,⟨(R u32 Z1642 32),Z5444,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2510 113),(R Z6718 u83 83),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3445,(R (R Z7221 u74 74) u83 83),Z3445,Z3445⟩⟩,⟨⟨Z742,Z4542,(R Z7707 u89 89),Z742⟩,⟨Z1879,Z5666,Z1879,Z1879⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R (R Z6819 u21 21) u85 85) u98 98),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3663,(R Z7317 u82 82),Z3663,Z3663⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4732,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R Z2105 u9 9),(R Z5977 u83 83),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3052,(R Z6987 u89 89),Z3052,Z3052⟩,⟨Z3864,(R Z7422 u83 83),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z289,Z4174,(R Z7555 u82 82),Z289⟩,⟨(R Z1490 u21 21),Z5177,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R (R Z2346 u105 105) u110 110),(R (R Z6470 u21 21) u85 85),(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7156 u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z564 u67 67) u79 79),Z4350,(R (R Z7652 u21 21) u85 85),(R (R Z564 u67 67) u79 79)⟩,⟨(R u96 Z1658 96),Z5475,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6744,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3496,(R (R Z7240 u74 74) u89 89),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4588,(R Z7732 u89 89),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1929,Z5711,Z1929,Z1929⟩,⟨Z2879,(R Z6837 u89 89),Z2879,Z2879⟩,⟨Z3716,(R (R Z7341 u21 21) u85 85),Z3716,Z3716⟩⟩,⟨⟨(R u96 Z1229 96),(R (R Z4929 u79 79) u103 103),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u110 110),(R (R Z6123 u21 21) u85 85),(R (R (R Z2185 u74 74) u105 105) u110 110),(R (R (R Z2185 u74 74) u105 105) u110 110)⟩,⟨Z3099,(R Z7051 u74 74),Z3099,Z3099⟩,⟨Z3885,(R Z7443 u89 89),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4026,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u26 Z1324 26),Z5005,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2238 u105 105),(R (R Z6196 u74 74) u98 98),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3138,(R (R Z7088 u82 82) u105 105),Z3138,Z3138⟩⟩,⟨⟨(R Z326 u3 3),(R Z4234 u79 79),(R (R Z7584 u83 83) u89 89),(R Z326 u3 3)⟩,⟨(R u96 Z1549 96),Z5367,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2410 48),(R Z6548 u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3333,(R Z7187 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z632,Z4414,(R (R (R Z7672 u21 21) u85 85) u105 105),Z632⟩,⟨(R (R (R Z1817 u67 67) u103 103) u115 115),Z5538,(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z1817 u67 67) u103 103) u115 115)⟩,⟨Z2748,Z6771,Z2748,Z2748⟩,⟨Z3589,(R Z7269 u74 74),Z3589,Z3589⟩⟩,⟨⟨Z1014,Z4650,Z7783,Z1014⟩,⟨Z1980,(R Z5794 u103 103),Z1980,Z1980⟩,⟨Z2993,Z6897,Z2993,Z2993⟩,⟨Z3773,Z7365,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z186,Z4080,(R (R Z7517 u82 82) u89 89),Z186⟩,⟨Z1405,Z5079,Z1405,Z1405⟩,⟨(R u112 Z2273 112),(R (R Z6351 u82 82) u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3202,(R (R (R Z7111 u21 21) u85 85) u105 105),Z3202,Z3202⟩⟩,⟨⟨Z389,Z4278,(R Z7609 u83 83),Z389⟩,⟨(R u96 Z1599 96),Z5398,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2475 112),(R Z6636 u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3397,(R (R Z7207 u74 74) u82 82),Z3397,Z3397⟩⟩,⟨⟨Z676,Z4510,(R (R (R Z7690 u89 89) u98 98) u105 105),Z676⟩,⟨Z1863,Z5580,Z1863,Z1863⟩,⟨(R Z2785 u117 117),(R Z6804 u82 82),(R Z2785 u117 117),(R Z2785 u117 117)⟩,⟨Z3641,(R Z7296 u89 89),Z3641,Z3641⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4694,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2045 48),Z5848,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3029,(R (R Z6960 u83 83) u89 89),Z3029,Z3029⟩,⟨Z3848,(R (R Z7400 u82 82) u89 89),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z257,Z4130,(R Z7540 u82 82),Z257⟩,⟨(R u96 Z1444 96),Z5138,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2313,(R Z6425 u83 83),Z2313,Z2313⟩,⟨Z3252,(R Z7132 u98 98),Z3252,Z3252⟩⟩,⟨⟨Z518,Z4322,(R (R (R Z7640 u21 21) u85 85) u89 89),Z518⟩,⟨(R u96 Z1646 96),Z5453,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),Z6732,(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,⟨Z3454,(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),Z3454,Z3454⟩⟩,⟨⟨Z747,Z4556,(R Z7711 u89 89),Z747⟩,⟨Z1886,Z5673,Z1886,Z1886⟩,⟨Z2840,(R (R Z6823 u21 21) u85 85),Z2840,Z2840⟩,⟨Z3672,(R (R Z7325 u83 83) u105 105),Z3672,Z3672⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4767,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2136,Z6008,Z2136,Z2136⟩,⟨Z3077,Z7022,Z3077,Z3077⟩,⟨Z3870,(R (R Z7426 u21 21) u85 85),Z3870,Z3870⟩⟩⟩,⟨⟨⟨Z293,(R Z4190 u79 79),(R Z7565 u82 82),Z293⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5271 u79 79),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2352 48),(R (R Z6482 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7167,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z586,Z4362,(R (R Z7656 u21 21) u85 85),Z586⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5479,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2672,(R (R Z6751 u74 74) u83 83),Z2672,Z2672⟩,⟨Z3503,(R (R Z7244 u74 74) u89 89),Z3503,Z3503⟩⟩,⟨⟨(R Z958 u51 51),Z4598,(R Z7739 u98 98),(R Z958 u51 51)⟩,⟨Z1934,(R Z5728 u103 103),Z1934,Z1934⟩,⟨Z2890,(R Z6843 u98 98),Z2890,Z2890⟩,⟨Z3724,(R Z7345 u89 89),Z3724,Z3724⟩⟩,⟨⟨(R u96 Z1238 96),(R Z4944 u103 103),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2202,(R Z6132 u98 98),Z2202,Z2202⟩,⟨Z3104,(R Z7057 u89 89),Z3104,Z3104⟩,⟨Z3974,(R Z7452 u98 98),Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4038,(R (R (R (R Z7505 u21 21) u82 82) u85 85) u105 105),Z158⟩,⟨(R u26 Z1330 26),Z5014,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2242,(R Z6212 u74 74),Z2242,Z2242⟩,⟨(R Z3153 u117 117),(R (R (R Z7095 u21 21) u83 83) u85 85),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R (R (R Z352 u67 67) u69 69) u79 79) u103 103),(R Z4246 u79 79),(R (R Z7591 u83 83) u98 98),(R (R (R (R Z352 u67 67) u69 69) u79 79) u103 103)⟩,⟨(R Z1570 u90 90),Z5376,(R Z1570 u90 90),(R Z1570 u90 90)⟩,⟨(R u112 Z2433 112),(R Z6557 u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3351,(R (R Z7191 u74 74) u89 89),Z3351,Z3351⟩⟩,⟨⟨(R Z640 u9 9),Z4476,(R (R Z7676 u21 21) u85 85),(R Z640 u9 9)⟩,⟨Z1822,Z5547,Z1822,Z1822⟩,⟨(R Z2755 u50 50),Z6777,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3614,(R (R Z7275 u74 74) u105 105),Z3614,Z3614⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4658,(R Z7801 u105 105),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1993,Z5799,Z1993,Z1993⟩,⟨(R Z2997 u90 90),(R (R Z6906 u74 74) u89 89),(R Z2997 u90 90),(R Z2997 u90 90)⟩,⟨Z3799,(R Z7370 u105 105),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z4090 u103 103),(R (R Z7522 u82 82) u98 98),(R Z190 u67 67)⟩,⟨(R (R Z1412 u83 83) u89 89),Z5090,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u112 Z2280 112),(R (R (R Z6356 u21 21) u82 82) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3208 u110 110),(R (R Z7115 u21 21) u85 85),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z400,Z4288,(R Z7619 u83 83),Z400⟩,⟨(R u96 Z1605 96),Z5407,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2483 112),Z6664,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3428,(R (R Z7211 u74 74) u82 82),Z3428,Z3428⟩⟩,⟨⟨Z697,Z4518,(R Z7697 u89 89),Z697⟩,⟨(R Z1867 u98 98),Z5586,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2795,(R Z6809 u83 83),Z2795,Z2795⟩,⟨Z3647,(R (R Z7309 u82 82) u89 89),Z3647,Z3647⟩⟩,⟨⟨(R Z1147 u82 82),Z4710,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u112 Z2067 112),Z5867,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3037,(R (R (R Z6972 u21 21) u85 85) u98 98),Z3037,Z3037⟩,⟨Z3856,(R Z7408 u82 82),Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z267,Z4150,(R Z7545 u82 82),Z267⟩,⟨(R u96 Z1457 96),Z5156,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2335,(R (R (R Z6450 u21 21) u85 85) u89 89),Z2335,Z2335⟩,⟨Z3256,Z7139,Z3256,Z3256⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4332,(R (R (R Z7644 u21 21) u85 85) u98 98),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1650 96),Z5459,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2574 u82 82) u98 98),(R (R Z6736 u21 21) u85 85),(R (R Z2574 u82 82) u98 98),(R (R Z2574 u82 82) u98 98)⟩,⟨Z3462,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3462,Z3462⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4566,(R Z7718 u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1894,Z5687,Z1894,Z1894⟩,⟨Z2866,(R (R Z6827 u21 21) u85 85),Z2866,Z2866⟩,⟨Z3684,(R (R (R Z7332 u21 21) u85 85) u89 89),Z3684,Z3684⟩⟩,⟨⟨(R u32 Z1209 32),Z4848,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2145,(R (R Z6056 u21 21) u85 85),Z2145,Z2145⟩,⟨Z3082,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3082,Z3082⟩,⟨Z3877,(R (R Z7430 u21 21) u85 85),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4198 u79 79),(R (R (R Z7570 u21 21) u83 83) u85 85),(R Z297 u69 69)⟩,⟨(R u32 (R u26 Z1520 26) 32),Z5321,(R u32 (R u26 Z1520 26) 32),(R u32 (R u26 Z1520 26) 32)⟩,⟨(R u48 Z2362 48),(R (R Z6494 u89 89) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3318,(R (R Z7175 u74 74) u83 83),Z3318,Z3318⟩⟩,⟨⟨Z599,Z4382,(R (R (R Z7660 u21 21) u85 85) u105 105),Z599⟩,⟨Z1723,(R Z5487 u103 103),Z1723,Z1723⟩,⟨(R Z2676 u115 115),(R Z6755 u74 74),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3512,(R (R Z7248 u74 74) u98 98),Z3512,Z3512⟩⟩,⟨⟨Z989,Z4610,(R (R Z7753 u98 98) u105 105),Z989⟩,⟨Z1945,Z5738,Z1945,Z1945⟩,⟨(R u113 Z2924 113),Z6869,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3756,(R Z7349 u89 89),Z3756,Z3756⟩⟩,⟨⟨(R u96 Z1245 96),Z4954,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2209,Z6159,Z2209,Z2209⟩,⟨Z3115,Z7066,Z3115,Z3115⟩,⟨Z3986,Z7460,Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4058,(R (R (R Z7509 u21 21) u82 82) u85 85),(R (R Z162 u2 2) u3 3)⟩,⟨Z1371,(R Z5021 u103 103),Z1371,Z1371⟩,⟨(R u48 Z2249 48),(R Z6224 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3158,(R Z7099 u83 83),Z3158,Z3158⟩⟩,⟨⟨Z377,Z4258,(R (R Z7598 u83 83) u105 105),Z377⟩,⟨(R u32 Z1575 32),Z5383,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2459 48),Z6580,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3366,(R Z7198 u74 74),Z3366,Z3366⟩⟩,⟨⟨Z654,Z4488,(R (R Z7680 u21 21) u85 85),Z654⟩,⟨Z1834,Z5557,Z1834,Z1834⟩,⟨Z2774,(R (R (R Z6794 u21 21) u82 82) u85 85),Z2774,Z2774⟩,⟨Z3618,(R Z7281 u74 74),Z3618,Z3618⟩⟩,⟨⟨(R Z1041 u82 82),Z4666,Z7837,(R Z1041 u82 82)⟩,⟨Z2002,Z5812,Z2002,Z2002⟩,⟨Z3006,(R (R Z6934 u21 21) u85 85),Z3006,Z3006⟩,⟨Z3823,(R Z7381 u105 105),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4102,(R (R Z7527 u82 82) u98 98),(R u1 Z199 1)⟩,⟨(R u32 Z1419 32),Z5096,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2287 112),(R Z6372 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3233,(R Z7119 u89 89),Z3233,Z3233⟩⟩,⟨⟨Z405,Z4296,(R Z7630 u83 83),Z405⟩,⟨(R u32 Z1629 32),Z5417,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u49 Z2501 49),Z6712,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3434,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3434,Z3434⟩⟩,⟨⟨(R Z721 u110 110),Z4532,(R Z7703 u89 89),(R Z721 u110 110)⟩,⟨Z1871,Z5657,Z1871,Z1871⟩,⟨Z2807,(R Z6814 u83 83),Z2807,Z2807⟩,⟨Z3656,(R (R Z7313 u82 82) u105 105),Z3656,Z3656⟩⟩,⟨⟨(R Z1172 u21 21),Z4718,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u112 Z2074 112),Z5871,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3047 u115 115),(R (R Z6977 u21 21) u85 85),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z3860,(R Z7415 u83 83),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z285,Z4164,(R (R Z7550 u82 82) u105 105),Z285⟩,⟨Z1472,Z5164,Z1472,Z1472⟩,⟨(R (R Z2342 u105 105) u110 110),(R (R Z6459 u21 21) u85 85),(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,⟨Z3261,Z7146,Z3261,Z3261⟩⟩,⟨⟨Z548,Z4342,(R (R (R Z7648 u21 21) u85 85) u98 98),Z548⟩,⟨(R u96 Z1654 96),Z5468,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2647,Z6740,Z2647,Z2647⟩,⟨Z3467,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3467,Z3467⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4574,(R Z7724 u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5701,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2872,(R Z6833 u89 89),Z2872,Z2872⟩,⟨Z3703,(R (R (R Z7336 u21 21) u85 85) u105 105),Z3703,Z3703⟩⟩,⟨⟨(R u32 Z1216 32),Z4914,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2158,(R Z6104 u74 74),Z2158,Z2158⟩,⟨Z3092,(R Z7047 u74 74),Z3092,Z3092⟩,⟨Z3881,(R Z7438 u89 89),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z308,(R Z4214 u79 79),(R (R (R Z7574 u21 21) u83 83) u85 85),Z308⟩,⟨(R u32 (R u26 Z1530 26) 32),Z5336,(R u32 (R u26 Z1530 26) 32),(R u32 (R u26 Z1530 26) 32)⟩,⟨(R u48 Z2402 48),(R Z6525 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3322,(R Z7179 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R Z613 u74 74),(R Z4392 u103 103),(R (R Z7664 u21 21) u85 85),(R Z613 u74 74)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5492,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u49 Z2682 49),(R Z6762 u74 74),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3555,(R (R Z7254 u74 74) u98 98),Z3555,Z3555⟩⟩,⟨⟨Z996,(R Z4624 u103 103),(R Z7769 u105 105),Z996⟩,⟨Z1954,Z5748,Z1954,Z1954⟩,⟨Z2958,Z6875,Z2958,Z2958⟩,⟨Z3761,(R Z7353 u98 98),Z3761,Z3761⟩⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z4960,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2224,(R (R Z6180 u74 74) u82 82),Z2224,Z2224⟩,⟨Z3125,Z7074,Z3125,Z3125⟩,⟨Z4002,(R (R (R Z7490 u82 82) u83 83) u89 89),Z4002,Z4002⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4018 u103 103),(R (R Z7497 u82 82) u83 83),(R u65 Z23 65)⟩,⟨(R u26 Z1315 26),Z4996,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2235,(R (R (R Z6188 u21 21) u74 74) u85 85),Z2235,Z2235⟩,⟨Z3134,(R (R Z7084 u82 82) u89 89),Z3134,Z3134⟩⟩,⟨⟨Z316,(R Z4228 u79 79),(R (R Z7579 u83 83) u89 89),Z316⟩,⟨(R u32 Z1535 32),Z5357,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2407 48),(R Z6540 u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3327,(R Z7184 u74 74),Z3327,Z3327⟩⟩,⟨⟨Z621,Z4402,(R (R (R Z7669 u21 21) u85 85) u105 105),Z621⟩,⟨(R (R Z1791 u3 3) u51 51),Z5508,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u49 Z2698 49),(R Z6768 u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3566,(R Z7263 u74 74),Z3566,Z3566⟩⟩,⟨⟨Z1008,(R Z4638 u103 103),Z7775,Z1008⟩,⟨(R Z1974 u110 110),Z5768,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2973,Z6892,Z2973,Z2973⟩,⟨Z3767,(R Z7361 u98 98),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z183,Z4074,(R (R Z7514 u82 82) u89 89),Z183⟩,⟨Z1383,Z5056,Z1383,Z1383⟩,⟨(R u48 Z2260 48),(R (R Z6304 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3184,(R (R (R Z7108 u21 21) u85 85) u98 98),Z3184,Z3184⟩⟩,⟨⟨Z383,Z4272,(R Z7603 u83 83),Z383⟩,⟨(R u32 Z1580 32),(R Z5393 u103 103),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2471 48),Z6613,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3393,(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),Z3393,Z3393⟩⟩,⟨⟨(R Z669 u69 69),Z4498,(R (R Z7687 u21 21) u85 85),(R Z669 u69 69)⟩,⟨Z1851,Z5568,Z1851,Z1851⟩,⟨(R Z2782 u117 117),(R Z6800 u82 82),(R Z2782 u117 117),(R Z2782 u117 117)⟩,⟨Z3635,(R Z7292 u74 74),Z3635,Z3635⟩⟩,⟨⟨(R Z1119 u21 21),Z4682,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u48 Z2039 48),(R Z5833 u103 103),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6954 u82 82),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3830,Z7395,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),(R Z4122 u79 79),(R Z7533 u82 82),(R Z218 u21 21)⟩,⟨(R u32 Z1430 32),Z5129,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2304,(R Z6393 u82 82),Z2304,Z2304⟩,⟨Z3249,(R Z7126 u89 89),Z3249,Z3249⟩⟩,⟨⟨(R u26 Z475 26),Z4312,(R (R (R Z7637 u21 21) u85 85) u89 89),(R u26 Z475 26)⟩,⟨(R u96 Z1643 96),Z5445,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2518 113),(R (R Z6719 u21 21) u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3446,(R (R Z7224 u74 74) u83 83),Z3446,Z3446⟩⟩,⟨⟨Z743,Z4546,(R Z7708 u89 89),Z743⟩,⟨Z1880,Z5667,Z1880,Z1880⟩,⟨(R (R (R Z2836 u103 103) u115 115) u117 117),(R (R Z6820 u21 21) u85 85),(R (R (R Z2836 u103 103) u115 115) u117 117),(R (R (R Z2836 u103 103) u115 115) u117 117)⟩,⟨Z3665,(R Z7318 u82 82),Z3665,Z3665⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z4734 u79 79),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z5980 u83 83),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3054,(R Z6989 u89 89),Z3054,Z3054⟩,⟨Z3866,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z290,Z4178,(R Z7556 u82 82),Z290⟩,⟨Z1502,Z5192,Z1502,Z1502⟩,⟨(R u48 Z2349 48),(R (R Z6472 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7159,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z565,Z4352,(R (R (R Z7653 u21 21) u85 85) u105 105),Z565⟩,⟨Z1659,Z5476,Z1659,Z1659⟩,⟨Z2665,Z6747,Z2665,Z2665⟩,⟨Z3498,(R (R (R Z7241 u74 74) u89 89) u105 105),Z3498,Z3498⟩⟩,⟨⟨(R u26 Z894 26),(R Z4590 u103 103),(R Z7733 u98 98),(R u26 Z894 26)⟩,⟨Z1930,Z5716,Z1930,Z1930⟩,⟨Z2882,(R Z6839 u98 98),Z2882,Z2882⟩,⟨Z3719,(R (R Z7342 u21 21) u85 85),Z3719,Z3719⟩⟩,⟨⟨(R u96 Z1232 96),Z4937,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R (R Z2187 u74 74) u98 98) u105 105) u110 110),(R (R Z6124 u21 21) u85 85),(R (R (R (R Z2187 u74 74) u98 98) u105 105) u110 110),(R (R (R (R Z2187 u74 74) u98 98) u105 105) u110 110)⟩,⟨Z3100,(R Z7052 u74 74),Z3100,Z3100⟩,⟨Z3886,(R Z7445 u98 98),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4028,(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),(R u65 Z62 65)⟩,⟨(R u26 Z1327 26),Z5006,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2239 u105 105),(R Z6204 u74 74),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3141,(R Z7089 u82 82),Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),(R Z4236 u79 79),(R (R Z7585 u83 83) u89 89),(R (R (R Z347 u67 67) u69 69) u79 79)⟩,⟨(R u96 Z1559 96),Z5372,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2411 48),(R Z6549 u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3335,(R (R Z7188 u74 74) u82 82),Z3335,Z3335⟩⟩,⟨⟨Z633,Z4418,(R (R Z7673 u21 21) u85 85),Z633⟩,⟨Z1818,Z5540,Z1818,Z1818⟩,⟨Z2749,Z6773,Z2749,Z2749⟩,⟨Z3591,(R Z7270 u74 74),Z3591,Z3591⟩⟩,⟨⟨Z1015,Z4652,Z7787,Z1015⟩,⟨Z1989,Z5796,Z1989,Z1989⟩,⟨(R Z2994 u90 90),Z6899,(R Z2994 u90 90),(R Z2994 u90 90)⟩,⟨Z3774,Z7367,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z187,Z4082,(R (R Z7518 u82 82) u89 89),Z187⟩,⟨(R (R Z1407 u83 83) u89 89),Z5081,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u112 Z2274 112),(R (R (R Z6353 u21 21) u82 82) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3205 u110 110),(R (R Z7112 u21 21) u85 85),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z391,Z4280,(R Z7611 u83 83),Z391⟩,⟨(R u96 Z1600 96),Z5399,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2476 112),(R Z6641 u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3399,(R (R (R Z7208 u74 74) u82 82) u105 105),Z3399,Z3399⟩⟩,⟨⟨Z692,Z4511,(R (R Z7691 u89 89) u98 98),Z692⟩,⟨Z1864,Z5581,Z1864,Z1864⟩,⟨Z2787,(R (R (R Z6806 u21 21) u83 83) u85 85),Z2787,Z2787⟩,⟨Z3642,Z7305,Z3642,Z3642⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4698,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u48 Z2047 48),Z5852,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3031,(R Z6963 u83 83),Z3031,Z3031⟩,⟨Z3852,(R Z7403 u82 82),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z261,Z4134,(R Z7542 u82 82),Z261⟩,⟨(R u96 Z1445 96),Z5141,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2314,(R Z6428 u83 83),Z2314,Z2314⟩,⟨Z3253,(R Z7133 u98 98),Z3253,Z3253⟩⟩,⟨⟨Z519,Z4324,(R (R (R Z7641 u21 21) u85 85) u89 89),Z519⟩,⟨(R u96 Z1647 96),Z5454,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2549 113),Z6733,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3455,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3455,Z3455⟩⟩,⟨⟨Z748,(R Z4558 u103 103),(R (R Z7713 u89 89) u105 105),Z748⟩,⟨Z1887,Z5674,Z1887,Z1887⟩,⟨Z2841,(R (R Z6824 u21 21) u85 85),Z2841,Z2841⟩,⟨Z3675,(R Z7326 u83 83),Z3675,Z3675⟩⟩,⟨⟨Z1201,(R Z4768 u79 79),Z1201,Z1201⟩,⟨Z2138,Z6012,Z2138,Z2138⟩,⟨Z3078,Z7027,Z3078,Z3078⟩,⟨Z3874,(R (R (R Z7427 u21 21) u85 85) u105 105),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4192 u79 79),(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),(R Z294 u69 69)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z5312 u79 79),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2359 48),(R (R Z6484 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7168,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z588,Z4366,(R (R Z7657 u21 21) u85 85),Z588⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5480,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2673,(R (R (R Z6752 u21 21) u74 74) u85 85),Z2673,Z2673⟩,⟨Z3505,(R (R Z7245 u74 74) u89 89),Z3505,Z3505⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4602,(R (R Z7741 u98 98) u105 105),(R (R Z959 u3 3) u51 51)⟩,⟨Z1936,(R Z5731 u103 103),Z1936,Z1936⟩,⟨Z2891,Z6850,Z2891,Z2891⟩,⟨Z3733,(R (R Z7346 u89 89) u105 105),Z3733,Z3733⟩⟩,⟨⟨(R u96 Z1241 96),Z4945,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2203,Z6148,Z2203,Z2203⟩,⟨Z3105,Z7059,Z3105,Z3105⟩,⟨Z3976,Z7453,Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4046,(R (R (R Z7506 u21 21) u82 82) u85 85),Z159⟩,⟨(R u26 Z1333 26),Z5015,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u48 Z2243 48),(R Z6216 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3155 u117 117),(R (R Z7096 u83 83) u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z353,(R Z4250 u79 79),(R (R Z7594 u83 83) u98 98),Z353⟩,⟨Z1572,Z5377,Z1572,Z1572⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6560 u98 98),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3352,(R Z7193 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R Z644 u9 9),Z4478,(R (R Z7677 u21 21) u85 85),(R Z644 u9 9)⟩,⟨Z1826,Z5548,Z1826,Z1826⟩,⟨(R Z2756 u50 50),(R Z6780 u83 83),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3615,(R Z7278 u74 74),Z3615,Z3615⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4660,Z7804,(R (R Z1037 u82 82) u83 83)⟩,⟨Z1996,Z5800,Z1996,Z1996⟩,⟨(R Z2998 u90 90),(R (R Z6907 u74 74) u98 98),(R Z2998 u90 90),(R Z2998 u90 90)⟩,⟨Z3810,Z7374,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4094,(R (R Z7523 u82 82) u98 98),(R Z191 u67 67)⟩,⟨Z1413,Z5092,Z1413,Z1413⟩,⟨(R u112 Z2281 112),(R (R Z6357 u82 82) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3210 u110 110),(R (R Z7116 u21 21) u85 85),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z401,Z4290,(R Z7621 u83 83),Z401⟩,⟨(R u96 Z1607 96),Z5411,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2484 112),Z6676,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3430,(R (R Z7212 u74 74) u82 82),Z3430,Z3430⟩⟩,⟨⟨Z705,(R Z4522 u103 103),(R Z7699 u89 89),Z705⟩,⟨(R Z1868 u98 98),Z5653,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2796,(R Z6810 u83 83),Z2796,Z2796⟩,⟨Z3649,(R (R Z7310 u82 82) u98 98),Z3649,Z3649⟩⟩,⟨⟨Z1148,Z4713,Z1148,Z1148⟩,⟨(R u112 Z2070 112),Z5868,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3041,(R (R Z6973 u21 21) u85 85),Z3041,Z3041⟩,⟨Z3857,(R Z7410 u82 82),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4154,(R (R Z7546 u82 82) u105 105),(R Z270 u2 2)⟩,⟨(R u96 Z1458 96),Z5158,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2336,(R (R (R Z6452 u21 21) u85 85) u89 89),Z2336,Z2336⟩,⟨Z3258,Z7141,Z3258,Z3258⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4334,(R (R (R (R Z7645 u21 21) u85 85) u98 98) u105 105),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1651 96),Z5463,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2628,(R Z6737 u89 89),Z2628,Z2628⟩,⟨Z3463,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3463,Z3463⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4568,(R Z7719 u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1896,Z5692,Z1896,Z1896⟩,⟨Z2867,(R (R Z6828 u21 21) u85 85),Z2867,Z2867⟩,⟨Z3697,(R (R (R Z7333 u21 21) u85 85) u98 98),Z3697,Z3697⟩⟩,⟨⟨(R u32 Z1210 32),Z4903,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2146,(R Z6062 u98 98),Z2146,Z2146⟩,⟨Z3086,(R (R Z7042 u74 74) u89 89),Z3086,Z3086⟩,⟨Z3878,(R (R Z7431 u21 21) u85 85),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4206 u79 79),(R (R (R (R Z7571 u21 21) u83 83) u85 85) u105 105),(R Z298 u69 69)⟩,⟨(R u32 Z1521 32),Z5326,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2363 48),(R (R Z6496 u89 89) u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3319,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z600,Z4384,(R (R Z7661 u21 21) u85 85),Z600⟩,⟨(R Z1734 u2 2),Z5488,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R Z2677 u115 115),(R Z6758 u74 74),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3515,(R (R (R Z7250 u74 74) u98 98) u105 105),Z3515,Z3515⟩⟩,⟨⟨Z991,Z4614,(R Z7754 u98 98),Z991⟩,⟨Z1948,Z5742,Z1948,Z1948⟩,⟨(R u113 Z2930 113),Z6870,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3758,(R Z7350 u89 89),Z3758,Z3758⟩⟩,⟨⟨(R u96 Z1247 96),Z4956,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2212,Z6160,Z2212,Z2212⟩,⟨Z3119,(R Z7069 u83 83),Z3119,Z3119⟩,⟨Z3988,Z7464,Z3988,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4060,(R (R (R Z7510 u21 21) u82 82) u85 85),(R (R Z164 u2 2) u3 3)⟩,⟨Z1374,Z5022,Z1374,Z1374⟩,⟨(R u48 Z2253 48),(R Z6227 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3163,(R (R Z7100 u83 83) u105 105),Z3163,Z3163⟩⟩,⟨⟨Z378,Z4260,(R Z7599 u83 83),Z378⟩,⟨(R u32 Z1576 32),Z5384,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2460 48),Z6584,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3375,(R Z7199 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z663,Z4490,(R (R Z7681 u21 21) u85 85),Z663⟩,⟨Z1837,(R Z5559 u103 103),Z1837,Z1837⟩,⟨Z2775,(R (R Z6795 u82 82) u89 89),Z2775,Z2775⟩,⟨Z3619,(R Z7284 u74 74),Z3619,Z3619⟩⟩,⟨⟨Z1095,Z4668,Z1095,Z1095⟩,⟨Z2030,Z5813,Z2030,Z2030⟩,⟨Z3009,(R (R Z6946 u82 82) u83 83),Z3009,Z3009⟩,⟨Z3826,Z7384,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4106,(R (R Z7528 u82 82) u98 98),(R u1 Z201 1)⟩,⟨(R u32 Z1420 32),Z5101,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2295,(R (R Z6373 u82 82) u105 105),Z2295,Z2295⟩,⟨Z3234,(R Z7120 u89 89),Z3234,Z3234⟩⟩,⟨⟨(R u65 Z443 65),Z4298,(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),(R u65 Z443 65)⟩,⟨(R u32 Z1631 32),Z5427,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6714 u74 74),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3436,(R (R (R Z7217 u74 74) u83 83) u98 98),Z3436,Z3436⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4534,(R Z7704 u89 89),(R (R Z723 u74 74) u110 110)⟩,⟨Z1873,Z5658,Z1873,Z1873⟩,⟨(R Z2810 u51 51),(R Z6815 u83 83),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3658,(R Z7314 u82 82),Z3658,Z3658⟩⟩,⟨⟨Z1184,Z4722,Z1184,Z1184⟩,⟨(R u112 Z2076 112),Z5872,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3049 u115 115),(R (R Z6978 u21 21) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z3861,(R (R Z7416 u83 83) u105 105),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z286,Z4166,(R (R Z7551 u82 82) u105 105),Z286⟩,⟨Z1478,Z5172,Z1478,Z1478⟩,⟨(R (R Z2343 u105 105) u110 110),(R (R Z6460 u21 21) u85 85),(R (R Z2343 u105 105) u110 110),(R (R Z2343 u105 105) u110 110)⟩,⟨Z3262,Z7147,Z3262,Z3262⟩⟩,⟨⟨(R (R Z559 u67 67) u79 79),Z4344,(R (R (R Z7649 u21 21) u85 85) u98 98),(R (R Z559 u67 67) u79 79)⟩,⟨(R u96 Z1655 96),Z5472,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2648,(R Z6741 u105 105),Z2648,Z2648⟩,⟨Z3488,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3488,Z3488⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4578,(R Z7725 u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5704,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z2873,(R Z6834 u89 89),Z2873,Z2873⟩,⟨Z3704,(R (R Z7337 u21 21) u85 85),Z3704,Z3704⟩⟩,⟨⟨(R u32 Z1218 32),Z4915,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2162,(R Z6115 u82 82),Z2162,Z2162⟩,⟨Z3093,(R Z7048 u74 74),Z3093,Z3093⟩,⟨Z3882,(R Z7439 u89 89),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z309,(R Z4216 u79 79),(R (R (R Z7575 u21 21) u83 83) u85 85),Z309⟩,⟨(R u32 (R u26 Z1531 26) 32),Z5337,(R u32 (R u26 Z1531 26) 32),(R u32 (R u26 Z1531 26) 32)⟩,⟨(R u48 Z2403 48),(R Z6532 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3323,(R Z7180 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R Z614 u74 74),Z4394,(R (R Z7665 u21 21) u85 85),(R Z614 u74 74)⟩,⟨Z1765,Z5493,Z1765,Z1765⟩,⟨(R u49 Z2686 49),(R Z6763 u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3559,(R (R Z7255 u74 74) u98 98),Z3559,Z3559⟩⟩,⟨⟨Z998,(R Z4626 u103 103),Z7770,Z998⟩,⟨Z1960,Z5752,Z1960,Z1960⟩,⟨(R u26 Z2959 26),Z6878,(R u26 Z2959 26),(R u26 Z2959 26)⟩,⟨Z3762,(R (R Z7355 u98 98) u105 105),Z3762,Z3762⟩⟩,⟨⟨(R u26 Z1309 26),Z4965,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2225,(R (R Z6183 u74 74) u83 83),Z2225,Z2225⟩,⟨(R Z3127 u57 57),Z7076,(R Z3127 u57 57),(R Z3127 u57 57)⟩,⟨Z4006,(R (R (R Z7491 u82 82) u83 83) u98 98),Z4006,Z4006⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37195 ok37195)
