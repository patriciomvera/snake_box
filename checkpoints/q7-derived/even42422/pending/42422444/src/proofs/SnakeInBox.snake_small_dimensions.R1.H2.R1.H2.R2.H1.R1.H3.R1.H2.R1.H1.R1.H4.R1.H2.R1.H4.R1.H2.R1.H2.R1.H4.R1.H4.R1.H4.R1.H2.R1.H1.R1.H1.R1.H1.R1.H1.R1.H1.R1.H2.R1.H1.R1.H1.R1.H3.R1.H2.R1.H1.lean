import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s36831 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3441009) (lf 1044943972181000212) (lf 548875)) (node (lf 103915460010125) (lf 7895891089861657165840) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523139655) (lf 9297969756748374245422) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104664330421) (lf 1157552660871446598) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 96217938927759) (lf 1134986279256612880) (lf 747682206042079258) (lf 96217938927759)) (node (lf 134153036538020) (lf 7822194189957278826520) (lf 134153036538020) (lf 134153036538020)) (node (lf 65427317907479) (lf 9150566947541339553850) (lf 65427317907479) (lf 65427317907479)) (node (lf 2072701) (lf 9126985736) (lf 2072701) (lf 2072701))) (node (node (lf 50029725442059) (lf 837761900606865448) (lf 134151559610406) (lf 50029725442059)) (node (lf 8389107757) (lf 7822257242551085383708) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 1157552656710696968) (lf 8523604055) (lf 8523604055)) (node (lf 3522833) (lf 1107962482066096140) (lf 3522833) (lf 3522833))) (node (node (lf 270365) (lf 954863187500105782) (lf 9076897071433748742214) (lf 270365)) (node (lf 1712327) (lf 8855401012569777553438) (lf 1712327) (lf 1712327)) (node (lf 68726792233005) (lf 141304022384662) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506491) (lf 108861181181966) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1138699) (lf 3449251) (lf 1126034055449444372) (lf 1138699)) (node (lf 855780697969049742) (lf 711647914417700880) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439694991) (lf 963865986225324078) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905775308983) (lf 17247879250) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 26939175837705) (lf 981874339165716504) (lf 9224281848650087874586) (lf 26939175837705)) (node (lf 135252682408119) (lf 8043618169236979400728) (lf 135252682408119) (lf 135252682408119)) (node (lf 5973385241) (lf 8043744299713359953998) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609606910140) (lf 738665111182671880) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 120409073885339) (lf 810742495423397932) (lf 9076897053841562697766) (lf 120409073885339)) (node (lf 8523341883) (lf 981870489130188828) (lf 8523341883) (lf 8523341883)) (node (lf 1056857) (lf 1157554856002420748) (lf 1056857) (lf 1056857)) (node (lf 3522841) (lf 108861046964236) (lf 3522841) (lf 3522841))) (node (node (lf 94569275629730) (lf 102265521160250) (lf 1099008059235991634) (lf 94569275629730)) (node (lf 1044953874766020744) (lf 8043618178033072422952) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1135037413930401964) (lf 90170758676516) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3244363) (lf 1044913185855520782) (lf 3244363) (lf 3244363)))) (node (node (node (lf 42332338626571) (lf 3383707) (lf 91266847391766) (lf 42332338626571)) (node (lf 7583703057) (lf 918813497277120528) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 963869284760207412) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955257345633878072) (lf 141303619682414) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 29139004497941) (lf 954852741669879836) (lf 108862657576996) (lf 29139004497941)) (node (lf 12416639145) (lf 6641539521041959993372) (lf 12416639145) (lf 12416639145)) (node (lf 52232909905947) (lf 9150666042126304673878) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105593) (lf 9127706632) (lf 2105593) (lf 2105593))) (node (node (lf 51129237069837) (lf 837765199141748782) (lf 137452510462026) (lf 51129237069837)) (node (lf 499761) (lf 6862972508620426952734) (lf 499761) (lf 499761)) (node (lf 1925283) (lf 17247158292) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 76973196591116) (lf 3178789) (lf 3178789))) (node (node (lf 31338833174565) (lf 113260637438030) (lf 31338833174565) (lf 31338833174565)) (node (lf 129206509478091) (lf 6862999537914772619308) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856946281) (lf 1157559255793827878) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539285) (lf 135247849242644) (lf 3539285) (lf 3539285)))) (node (node (node (lf 918820095555379338) (lf 783705504496336912) (lf 1098989367538040854) (lf 918820095555379338)) (node (lf 1482805) (lf 6346391613663047041048) (lf 1482805) (lf 1482805)) (node (lf 64327672045589) (lf 963870384271835190) (lf 64327672045589) (lf 64327672045589)) (node (lf 69827377979451) (lf 639585919380340744) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 13745439023113) (lf 963859941058854942) (lf 9224281854147646013476) (lf 13745439023113)) (node (lf 138001528610971) (lf 6862963500321660567580) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241869909) (lf 141303082745889) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 1107960283043348488) (lf 3514795) (lf 3514795))) (node (node (lf 52228882882575) (lf 819754099167117364) (lf 16375513198) (lf 52228882882575)) (node (lf 1450145) (lf 7822257243650597011486) (lf 1450145) (lf 1450145)) (node (lf 7449976939) (lf 141303619682324) (lf 7449976939) (lf 7449976939)) (node (lf 3391789) (lf 78072707727374) (lf 3391789) (lf 3391789))) (node (node (lf 128104447385737) (lf 1117024659922944112) (lf 128104447385737) (lf 128104447385737)) (node (lf 59929625468941) (lf 7600977387255553949740) (lf 59929625468941) (lf 59929625468941)) (node (lf 2007157) (lf 17248878696) (lf 2007157) (lf 2007157)) (node (lf 3228003) (lf 11140382740) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1335443) (lf 3539313) (lf 1062960569982205972) (lf 1335443)) (node (lf 846773498580074636) (lf 6420169578360718196752) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 43435743043599) (lf 8855256906177794457646) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135041812513849524) (lf 1107994370789785670) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 113810124955787) (lf 734173610880778264) (lf 111061009776666) (lf 113810124955787)) (node (lf 31339772698647) (lf 7600842268271616311320) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 1080966173606936634) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852675792889672658419804) (lf 1107960283042856968) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 50031738740763) (lf 954855490918711336) (lf 8707755006783841157158) (lf 50031738740763)) (node (lf 12685107357) (lf 9297996768450533867548) (lf 12685107357) (lf 12685107357)) (node (lf 8523603999) (lf 1125988426656464904) (lf 8523603999) (lf 8523603999)) (node (lf 3293461) (lf 1107962482066112524) (lf 3293461) (lf 3293461))) (node (node (lf 1319069) (lf 1116992774085738550) (lf 1107996566927065162) (lf 1319069)) (node (lf 15638077639) (lf 9150566932148176764958) (lf 15638077639) (lf 15638077639)) (node (lf 13429788191944845393964) (lf 891801247240732698) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3440961) (lf 129751902421006) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1812062219) (lf 3187075) (lf 747687700647411734) (lf 1812062219)) (node (lf 855780697969049742) (lf 6641602564839673528336) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999913480378728590) (lf 981880384734838830) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1117028513516011702) (lf 141304022384722) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 82209907429036952849072136) (lf 1116976278525206552) (lf 9076843004048964386842) (lf 82209907429036952849072136)) (node (lf 1515577) (lf 954846692342661144) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 981897976920883278) (lf 16711885015) (lf 16711885015)) (node (lf 69826975227999) (lf 91268592222216) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 120409073868947) (lf 927836086473351212) (lf 127556637229126) (lf 120409073868947)) (node (lf 4228243487) (lf 6420223629252828135454) (lf 4228243487) (lf 4228243487)) (node (lf 1827033) (lf 1157560353560641548) (lf 1827033) (lf 1827033)) (node (lf 3375389) (lf 129751768203276) (lf 3375389) (lf 3375389))) (node (node (lf 30239724216359) (lf 1080976071694614604) (lf 1108019656671526994) (lf 30239724216359)) (node (lf 58829979623499) (lf 954855488435683368) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929839) (lf 1157559255659610148) (lf 62129856929839) (lf 62129856929839)) (node (lf 3391821) (lf 1044913186258354190) (lf 3391821) (lf 3391821)))) (node (node (node (lf 42334217707533) (lf 3506559) (lf 13288128534) (lf 42334217707533)) (node (lf 16174686383) (lf 9298275985030361579536) (lf 16174686383) (lf 16174686383)) (node (lf 1974481) (lf 9298239976024551850036) (lf 1974481) (lf 1974481)) (node (lf 136905775456441) (lf 141304022384750) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1243022086335823893) (lf 1080953531236483100) (lf 129753378816036) (lf 1243022086335823893)) (node (lf 12416622745) (lf 7600770212876601507868) (lf 12416622745) (lf 12416622745)) (node (lf 67626072629275) (lf 1135024762298269782) (lf 67626072629275) (lf 67626072629275)) (node (lf 3219847) (lf 7453376393276635529224) (lf 3219847) (lf 3219847))) (node (node (lf 87971467575436) (lf 954858789453594670) (lf 16375513170) (lf 87971467575436)) (node (lf 1564861) (lf 6715425577628246376478) (lf 1564861) (lf 1564861)) (node (lf 66528037642281) (lf 2105364) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309861) (lf 1107962482066833420) (lf 3309861) (lf 3309861))) (node (node (lf 57727112241161) (lf 1117009266760155220) (lf 57727112241161) (lf 57727112241161)) (node (lf 129206375243915) (lf 7896017206044386557996) (lf 129206375243915) (lf 129206375243915)) (node (lf 62129722499121) (lf 13288874054) (lf 62129722499121) (lf 62129722499121)) (node (lf 3490139) (lf 84667898478612) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1171471) (lf 837759150552727568) (lf 1108013059601661974) (lf 1171471)) (node (lf 3557072917) (lf 7526983234382605828120) (lf 3557072917) (lf 3557072917)) (node (lf 16443449557) (lf 9298276005921082507318) (lf 16443449557) (lf 16443449557)) (node (lf 67627146502203) (lf 738665108095533064) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 84628054252200188107210772) (lf 1080950779504255006) (lf 1125990074984054820) (lf 84628054252200188107210772)) (node (lf 1126004373065261210) (lf 774704906270769180) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241820749) (lf 137449759055994) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 9003074032256896827400) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614550765582) (lf 954862087988478004) (lf 137455329034356) (lf 86441664369572614550765582)) (node (lf 581699) (lf 9150422816960100646942) (lf 581699) (lf 581699)) (node (lf 7449960523) (lf 141304022384660) (lf 7449960523) (lf 7449960523)) (node (lf 3506479) (lf 6125057700878335901710) (lf 3506479) (lf 3506479))) (node (node (lf 8560081976655523119240) (lf 131952335110256) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12249124504285802504204) (lf 954857687458938924) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 68727329169461) (lf 1319022) (lf 68727329169461) (lf 68727329169461)) (node (lf 3178857) (lf 1107976775717404692) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1188972293469110281) (lf 3342709) (lf 129749620506644) (lf 1188972293469110281)) (node (lf 1062952877763625100) (lf 8043483056850111528976) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100949364644900102929465414) (lf 9297996778346138517550) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69827109511223) (lf 111061479833674) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 927828394321764490) (lf 783709902542848024) (lf 10335666202) (lf 927828394321764490)) (node (lf 7986405399) (lf 7896017195049270280216) (lf 7986405399) (lf 7986405399)) (node (lf 135254427492550) (lf 9150512914241415659596) (lf 135254427492550) (lf 135254427492550)) (node (lf 114852675792886373586534460) (lf 8707556831907562078216) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10404369013426366930954) (lf 1080956277062393896) (lf 9224281855247157641254) (lf 10404369013426366930954)) (node (lf 16980091061) (lf 918820094346887196) (lf 16980091061) (lf 16980091061)) (node (lf 14967038159) (lf 88520081440780) (lf 14967038159) (lf 14967038159)) (node (lf 3277079) (lf 90169349013516) (lf 3277079) (lf 3277079))) (node (node (lf 1368227) (lf 927843783054745658) (lf 9224434997425697816650) (lf 1368227)) (node (lf 15637995657) (lf 1080950780444147742) (lf 15637995657) (lf 15637995657)) (node (lf 130307900154029) (lf 1044919784603189274) (lf 130307900154029) (lf 130307900154029)) (node (lf 3547567) (lf 137448483930126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10403029131) (lf 3375485) (lf 90165456699414) (lf 10403029131)) (node (lf 3288719401) (lf 774698309201002512) (lf 3288719401) (lf 3288719401)) (node (lf 7583965263) (lf 1116988373556199470) (lf 7583965263) (lf 7583965263)) (node (lf 66528440393833) (lf 1108013062487457896) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 97316511015049) (lf 711654507528044572) (lf 9224470999834437779482) (lf 97316511015049)) (node (lf 8120639543) (lf 981868290106933272) (lf 8120639543) (lf 8120639543)) (node (lf 14564368537) (lf 1135020364251758670) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186097745982) (lf 747672312316477448) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8043618172539944263818) (lf 1080958476085649452) (lf 135253218738246) (lf 8043618172539944263818)) (node (lf 12819325103) (lf 7895963155152276619294) (lf 12819325103) (lf 12819325103)) (node (lf 1777873) (lf 1157509776159227918) (lf 1777873) (lf 1777873)) (node (lf 3490077) (lf 137448349712396) (lf 3490077) (lf 3490077))) (node (node (lf 161631833538599) (lf 1135019267223158860) (lf 1126027458379628648) (lf 161631833538599)) (node (lf 58829174300683) (lf 1080956278002286632) (lf 58829174300683) (lf 58829174300683)) (node (lf 69826438324303) (lf 17248337958) (lf 69826438324303) (lf 69826438324303)) (node (lf 3162451) (lf 1107963581578461198) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9887797121271134789642) (lf 734170311808974864) (lf 15838576662) (lf 9887797121271134789642)) (node (lf 11879653521) (lf 6346382606463792283672) (lf 11879653521) (lf 11879653521)) (node (lf 1522263958689046594) (lf 9297996782744185028662) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9445854497302812360920) (lf 630578720125583368) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 30238650343447) (lf 774708756708950046) (lf 137449960325156) (lf 30238650343447)) (node (lf 16711622809) (lf 8855148809891132719132) (lf 16711622809) (lf 16711622809)) (node (lf 122610245001371) (lf 1117012562812010586) (lf 122610245001371) (lf 122610245001371)) (node (lf 3285391) (lf 9002902895471056437256) (lf 3285391) (lf 3285391))) (node (node (lf 1302559) (lf 1080959579020197934) (lf 15570157672) (lf 1302559)) (node (lf 2105535) (lf 6863008537417445982238) (lf 2105535) (lf 2105535)) (node (lf 197920146923560) (lf 141300800765972) (lf 197920146923560) (lf 197920146923560)) (node (lf 3227943) (lf 909805195020632078) (lf 3227943) (lf 3227943))) (node (node (lf 89464347826477860678582280) (lf 1080981569252753494) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 981897982156300426) (lf 9297969755648862617644) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 111225898279994892218925104) (lf 13557047370) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3408225) (lf 1125984577425457172) (lf 3408225) (lf 3408225)))) (node (node (node (lf 43432789811215) (lf 954842291477438480) (lf 90170288537626) (lf 43432789811215)) (node (lf 64324987297813) (lf 8855148807692109463576) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587159) (lf 918836587021303866) (lf 48934106587159) (lf 48934106587159)) (node (lf 139105067032763) (lf 1044909887320129544) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 118759605141657) (lf 89620801896478) (lf 1107975676206366756) (lf 118759605141657)) (node (lf 4094124085) (lf 783712105525526556) (lf 4094124085) (lf 4094124085)) (node (lf 6241755165) (lf 747686057956655112) (lf 6241755165) (lf 6241755165)) (node (lf 3293453) (lf 6051171644292049518604) (lf 3293453) (lf 3293453))) (node (node (lf 122608365592719) (lf 1080962874132160564) (lf 909835983762571334) (lf 122608365592719)) (node (lf 1736908) (lf 8043699237328807100446) (lf 1736908) (lf 1736908)) (node (lf 16846250187) (lf 1056790) (lf 16846250187) (lf 16846250187)) (node (lf 3309875) (lf 738668411596603406) (lf 3309875) (lf 3309875))) (node (node (lf 1417261) (lf 136347898544195) (lf 1417261) (lf 1417261)) (node (lf 15906480331) (lf 981879285223211052) (lf 15906480331) (lf 15906480331)) (node (lf 139104933028083) (lf 16510099574) (lf 139104933028083) (lf 139104933028083)) (node (lf 3178861) (lf 671764) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 10268844169) (lf 3309943) (lf 1099008059235991572) (lf 10268844169)) (node (lf 61026049777679) (lf 6862900443329807499280) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858300559) (lf 9298086850338686091310) (lf 114912858300559) (lf 114912858300559)) (node (lf 1684412239320891446) (lf 141302814277714) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1187857) (lf 918823944382414872) (lf 8560181047596826542106) (lf 1187857)) (node (lf 135802102669479) (lf 8855256894083166552088) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 1080976069211586636) (lf 5973401685) (lf 5973401685)) (node (lf 139104664527037) (lf 9224065665972369047560) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 102814874558611) (lf 92367432998952) (lf 9076843010646034153510) (lf 102814874558611)) (node (lf 1564735) (lf 963856090620674076) (lf 1564735) (lf 1564735)) (node (lf 778333) (lf 10805673996) (lf 778333) (lf 778333)) (node (lf 3408153) (lf 91268860657676) (lf 3408153) (lf 3408153))) (node (node (lf 160531650773029) (lf 1080966176089964602) (lf 127550731649106) (lf 160531650773029)) (node (lf 1777801) (lf 7600842277067709333544) (lf 1777801) (lf 1777801)) (node (lf 139104127393965) (lf 747687708901818404) (lf 139104127393965) (lf 139104127393965)) (node (lf 3260743) (lf 909805195557945358) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13624369291) (lf 3473789) (lf 11140382742) (lf 13624369291)) (node (lf 3288702993) (lf 8043618164838932889616) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 7822257255745224917044) (lf 7583965201) (lf 7583965201)) (node (lf 66528305946681) (lf 141303082762348) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7674638256168252850316) (lf 810737553593761820) (lf 8560036937906308562980) (lf 7674638256168252850316)) (node (lf 3825541145) (lf 1116976278928293912) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 1080980467258097748) (lf 1794139) (lf 1794139)) (node (lf 1056893) (lf 111059801817096) (lf 1056893) (lf 1056893))) (node (node (lf 15944730714125) (lf 94568939765804) (lf 129755928952906) (lf 15944730714125)) (node (lf 12819226783) (lf 7527046288075924013086) (lf 12819226783) (lf 12819226783)) (node (lf 1712289) (lf 88520216166414) (lf 1712289) (lf 1712289)) (node (lf 3440927) (lf 8707773006888699510796) (lf 3440927) (lf 3440927))) (node (node (lf 100066833784994) (lf 1080977171206242382) (lf 100066833784994) (lf 100066833784994)) (node (lf 99740291179273090748661770) (lf 8855220876281263800364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503584177088541573198) (lf 1044926383820439590) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3293523) (lf 180244) (lf 3293523) (lf 3293523)))) (node (node (node (lf 112710479126669) (lf 756694357259911184) (lf 16778215446) (lf 112710479126669)) (node (lf 3959873589) (lf 7895909108658213191704) (lf 3959873589) (lf 3959873589)) (node (lf 48933972369429) (lf 927841587252805686) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445854496202495295672) (lf 6124958618387998687240) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1252030385236410391) (lf 837759151492251678) (lf 9002902910864219226148) (lf 1252030385236410391)) (node (lf 8254906427) (lf 6862945485923151052828) (lf 8254906427) (lf 8254906427)) (node (lf 122060489179290) (lf 1135039055949430896) (lf 122060489179290) (lf 122060489179290)) (node (lf 3350935) (lf 9076707886164538376200) (lf 3350935) (lf 3350935))) (node (node (lf 34636696870927) (lf 1135002774548742190) (lf 15838593132) (lf 34636696870927)) (node (lf 2105533) (lf 9150404802561591132190) (lf 2105533) (lf 2105533)) (node (lf 16175145129) (lf 129753177489428) (lf 16175145129) (lf 16175145129)) (node (lf 3424553) (lf 9529638926) (lf 3424553) (lf 3424553))) (node (node (lf 92919941079177) (lf 1080983768276009050) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 9150404810258172526636) (lf 1679437) (lf 1679437)) (node (lf 9445818463007429755056) (lf 2105426) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3514795) (lf 90165456699412) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9961593105863934074890) (lf 1080943082922860560) (lf 9224110711864247484442) (lf 9961593105863934074890)) (node (lf 103366442524836) (lf 7895963151853741735960) (lf 103366442524836) (lf 103366442524836)) (node (lf 52232641470487) (lf 8043735281518988918842) (lf 52232641470487) (lf 52232641470487)) (node (lf 1135045111048782010) (lf 1107960283042840584) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 17044376608779) (lf 783718705078321192) (lf 11140743206) (lf 17044376608779)) (node (lf 4094074925) (lf 7896026204447548293148) (lf 4094074925) (lf 4094074925)) (node (lf 6376087631) (lf 909815644542287880) (lf 6376087631) (lf 6376087631)) (node (lf 3408145) (lf 693631310173995020) (lf 3408145) (lf 3408145))) (node (node (lf 8191210140627843104910) (lf 98964502765620) (lf 1062958371093446726) (lf 8191210140627843104910)) (node (lf 179226167271490) (lf 8043708244528061857822) (lf 179226167271490) (lf 179226167271490)) (node (lf 68726792478765) (lf 141303082745878) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359031) (lf 747675608972312590) (lf 3359031) (lf 3359031))) (node (node (lf 90673421238059478307602444) (lf 6346364587667236257808) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323533) (lf 1116987274044571692) (lf 130306155323533) (lf 130306155323533)) (node (lf 134706483601589) (lf 17249026170) (lf 134706483601589) (lf 134706483601589)) (node (lf 3285391) (lf 16375513108) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 17314627594) (lf 3457393) (lf 1062958370958917652) (lf 17314627594)) (node (lf 130304812884133) (lf 8043465042451602014224) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028331806795) (lf 810743598894448686) (lf 61028331806795) (lf 61028331806795)) (node (lf 1135043461982863572) (lf 1062958374515998790) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 113810124972175) (lf 89619862372368) (lf 9076545766473557393434) (lf 113810124972175)) (node (lf 1098981675520925860) (lf 8043555118842196099096) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65426780905495) (lf 9298140900131284402234) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727732084845) (lf 1044909887320145928) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 50031738724379) (lf 918826693899681832) (lf 135251071254566) (lf 50031738724379)) (node (lf 8389107741) (lf 8043618171436002656284) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 1157554855733985288) (lf 6376054815) (lf 6376054815)) (node (lf 3178773) (lf 9395421196) (lf 3178773) (lf 3178773))) (node (node (lf 270361) (lf 963870386754863158) (lf 1044946171204354122) (lf 270361)) (node (lf 1777863) (lf 9298122870339612098590) (lf 1777863) (lf 1777863)) (node (lf 13429788193594314408012) (lf 747686059164614682) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3350935) (lf 111060204470286) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006739467) (lf 3473785) (lf 747682203089190934) (lf 1006739467)) (node (lf 104465417232550) (lf 6420223621556246741008) (lf 104465417232550) (lf 104465417232550)) (node (lf 122609439662223) (lf 8855419035764380090414) (lf 122609439662223) (lf 122609439662223)) (node (lf 135805995245751) (lf 135250735710290) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 44531361882121) (lf 1080953530968047640) (lf 84669777985562) (lf 44531361882121)) (node (lf 135252279746726) (lf 7896125281440327368728) (lf 135252279746726) (lf 135252279746726)) (node (lf 8120901657) (lf 9150548944137946316878) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609204256956) (lf 738665113061720072) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 102815008776339) (lf 819749701120606252) (lf 9224480013630762303526) (lf 102815008776339)) (node (lf 4228309039) (lf 1080949680932519964) (lf 4228309039) (lf 4228309039)) (node (lf 729121) (lf 141296640311308) (lf 729121) (lf 729121)) (node (lf 3244315) (lf 111060070252556) (lf 3244315) (lf 3244315))) (node (node (lf 98967322140834) (lf 102263037648954) (lf 1108015258624950354) (lf 98967322140834)) (node (lf 1663051) (lf 9297996775047603634216) (lf 1663051) (lf 1663051)) (node (lf 1135039063399170220) (lf 1044925284308811812) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3260747) (lf 78072708218894) (lf 3260747) (lf 3260747)))) (node (node (node (lf 24740957888523) (lf 3408255) (lf 1098969576328445974) (lf 24740957888523)) (node (lf 11879702701) (lf 954842294296150032) (lf 11879702701) (lf 11879702701)) (node (lf 1712333) (lf 9150566944242804670516) (lf 1712333) (lf 1712333)) (node (lf 136905775554793) (lf 135247849963553) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 46731190542357) (lf 963859940924637212) (lf 111061680865316) (lf 46731190542357)) (node (lf 12416639129) (lf 6715326497336932417564) (lf 12416639129) (lf 12416639129)) (node (lf 67626072694859) (lf 1080981566769725526) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105585) (lf 134149546344456) (lf 2105585) (lf 2105585))) (node (node (lf 85837127663781805736280084) (lf 918829992434565166) (lf 15570108498) (lf 85837127663781805736280084)) (node (lf 466993) (lf 7600842271570151194654) (lf 466993) (lf 466993)) (node (lf 1990819) (lf 91270269943828) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 1107962482066604044) (lf 3195173) (lf 3195173))) (node (node (lf 22542605918217) (lf 963886879429279828) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813212455051) (lf 7527082324569524437036) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129856913489) (lf 1157560355305472038) (lf 62129856913489) (lf 62129856913489)) (node (lf 3424599) (lf 137447140933652) (lf 3424599) (lf 3424599)))) (node (node (node (lf 918828891648401546) (lf 810737552788455440) (lf 1107996566926999574) (lf 918828891648401546)) (node (lf 3825639461) (lf 6420178589958019465240) (lf 3825639461) (lf 3825639461)) (node (lf 12544200349672429731860) (lf 9298140897932261146678) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 68727731871803) (lf 639585921259388936) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 48929945346069) (lf 981874339568369694) (lf 90167336124452) (lf 48929945346069)) (node (lf 104466222637210) (lf 7600833263271384809500) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241869901) (lf 134151224172660) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 1125974681821265928) (lf 3547567) (lf 3547567))) (node (node (lf 52231030431767) (lf 837768497676632116) (lf 16509747310) (lf 52231030431767)) (node (lf 2105521) (lf 7896044219945569435678) (lf 2105521) (lf 2105521)) (node (lf 8255283307) (lf 135250735710228) (lf 8255283307) (lf 8255283307)) (node (lf 3457325) (lf 6051225688587089690638) (lf 3457325) (lf 3457325))) (node (node (lf 128105521160329) (lf 1117024657037197379) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249124504285802504266) (lf 9150503889449974857772) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68727597867093) (lf 15839010924) (lf 68727597867093) (lf 68727597867093)) (node (lf 3260771) (lf 91264968343572) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 10872832138) (lf 3178869) (lf 111058056986644) (lf 10872832138)) (node (lf 1062952877965025444) (lf 6862891436130552741904) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 61028197556239) (lf 9150404811357684154414) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135043461982617780) (lf 111061479604298) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 113811198697611) (lf 756694357796782104) (lf 10335436826) (lf 113811198697611)) (node (lf 4228309031) (lf 7895990173451506008088) (lf 4228309031) (lf 4228309031)) (node (lf 1108007568621101254) (lf 9298276008120105762874) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 114852675792889672658419772) (lf 84671522357256) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 50031738707979) (lf 963862690173468712) (lf 9002902911963730853926) (lf 50031738707979)) (node (lf 16980091067) (lf 837755301054070812) (lf 16980091067) (lf 16980091067)) (node (lf 14967070935) (lf 1157562552315494408) (lf 14967070935) (lf 14967070935)) (node (lf 3326229) (lf 6051225687487578062860) (lf 3326229) (lf 3326229))) (node (node (lf 1319065) (lf 1135007172595253302) (lf 1126010965704982602) (lf 1319065)) (node (lf 14027382921) (lf 9298140884738121613342) (lf 14027382921) (lf 14027382921)) (node (lf 139104396091627) (lf 1157536165243994138) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473729) (lf 9530359822) (lf 3473729) (lf 3473729)))) (node (node (node (lf 5033287691) (lf 3219847) (lf 11006148630) (lf 5033287691)) (node (lf 104465350049934) (lf 7600833256674315042832) (lf 104465350049934) (lf 104465350049934)) (node (lf 999913480378695822) (lf 9298239972726016966702) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 136356019486902) (lf 1157554862176436328) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 82209907429036952849055752) (lf 1134996726496591896) (lf 9224416956638909235226) (lf 82209907429036952849055752)) (node (lf 3825655861) (lf 8855401009271242670104) (lf 3825655861) (lf 3825655861)) (node (lf 14564384921) (lf 9298239990318203011150) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186634747998) (lf 7305658325498614562824) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 6862900449933387776138) (lf 954857689941966892) (lf 129755660517446) (lf 6862900449933387776138)) (node (lf 8523341871) (lf 6715371534432717832222) (lf 8523341871) (lf 8523341871)) (node (lf 1827025) (lf 1125988426924900364) (lf 1827025) (lf 1827025)) (node (lf 3391773) (lf 9396142092) (lf 3391773) (lf 3391773))) (node (node (lf 1324087980348211239) (lf 1080976068271767619) (lf 1126035154961088594) (lf 1324087980348211239)) (node (lf 50032947060747) (lf 963862687690440744) (lf 50032947060747) (lf 50032947060747)) (node (lf 69826572574799) (lf 1107975679092113444) (lf 69826572574799) (lf 69826572574799)) (node (lf 3457357) (lf 1062927584767868942) (lf 3457357) (lf 3457357)))) (node (node (node (lf 42334217805837) (lf 3539327) (lf 13556596758) (lf 42334217805837)) (node (lf 11879686313) (lf 1116971880881782800) (lf 11879686313) (lf 11879686313)) (node (lf 1712273) (lf 1080962875072053300) (lf 1712273) (lf 1712273)) (node (lf 136905775325369) (lf 1126035157578367094) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1243039678521868309) (lf 1116982328255512604) (lf 11006754852) (lf 1243039678521868309)) (node (lf 16711622837) (lf 7822131141761518780444) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357961242) (lf 9298239996915272777818) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227907) (lf 891787498513547272) (lf 3227907) (lf 3227907))) (node (node (lf 103364831715482) (lf 963865988708352046) (lf 16509747282) (lf 103364831715482)) (node (lf 1564857) (lf 6862999530218191224862) (lf 1564857) (lf 1564857)) (node (lf 197920146980969) (lf 108862456250388) (lf 197920146980969) (lf 197920146980969)) (node (lf 3326245) (lf 1125976880844750860) (lf 3326245) (lf 3326245))) (node (node (lf 26940786647049) (lf 1135023665269669972) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314800843) (lf 8043591158634331406380) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991999184976) (lf 17248600134) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3539291) (lf 1044919782924828692) (lf 3539291) (lf 3539291)))) (node (node (node (lf 17043571204107) (lf 918823943845543952) (lf 135247849963542) (lf 17043571204107)) (node (lf 7852171301) (lf 7600770210677578252312) (lf 7852171301) (lf 7852171301)) (node (lf 16376332501) (lf 1116992771602710582) (lf 16376332501) (lf 16376332501)) (node (lf 13946297033705294348346) (lf 747672307484491784) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 84628054252200188107210760) (lf 1116982328389730334) (lf 8707908128071660404772) (lf 84628054252200188107210760)) (node (lf 137451571470490) (lf 6862972507520915324956) (lf 137451571470490) (lf 137451571470490)) (node (lf 8389369941) (lf 1157502079175065608) (lf 8389369941) (lf 8389369941)) (node (lf 3260681) (lf 9224434961141814099976) (lf 3260681) (lf 3260681))) (node (node (lf 105014032031887) (lf 963869287243235380) (lf 137455463252086) (lf 105014032031887)) (node (lf 614467) (lf 9297996769550045495326) (lf 614467) (lf 614467)) (node (lf 8255266891) (lf 141298384551958) (lf 8255266891) (lf 8255266891)) (node (lf 3162419) (lf 90169483231246) (lf 3162419) (lf 3162419))) (node (node (lf 8560118005452542083208) (lf 131949851967555) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027432139) (lf 8855401020266358947884) (lf 14027432139) (lf 14027432139)) (node (lf 1675407239156768820) (lf 2105454) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3211625) (lf 1125991174495322132) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 145138219352073) (lf 3211639) (lf 7382646804) (lf 145138219352073)) (node (lf 8707709976289488437388) (lf 702640715162943504) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100948774286038799349235726) (lf 837765196658720814) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 66528440148023) (lf 141300801060938) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 927837190414786698) (lf 810737553325326360) (lf 134150754304026) (lf 927837190414786698)) (node (lf 34638307581975) (lf 6863008534118911098904) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568621101254) (lf 9150548943038434689100) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 139105067245805) (lf 693629116787933192) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 87421711769747) (lf 1116985077504344104) (lf 1107976775717765158) (lf 87421711769747)) (node (lf 12684992669) (lf 927827293601644572) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 76974471151628) (lf 14967038111) (lf 14967038111)) (node (lf 3293463) (lf 738667310205927436) (lf 3293463) (lf 3293463))) (node (node (lf 1351717) (lf 963872585778118714) (lf 1098989367538335818) (lf 1351717)) (node (lf 1908945) (lf 9298275992726942973982) (lf 1908945) (lf 1908945)) (node (lf 139104396091597) (lf 1157554856941944858) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162439) (lf 7453376396575170412558) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13624254603) (lf 3391869) (lf 1062939679260966934) (lf 13624254603)) (node (lf 3288719377) (lf 7600842263873569800208) (lf 3288719377) (lf 3288719377)) (node (lf 5436465169) (lf 1135002772065714222) (lf 5436465169) (lf 5436465169)) (node (lf 66528440295513) (lf 1157560359734657128) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 97316510998665) (lf 756694358065217564) (lf 9224480007033692536858) (lf 97316510998665)) (node (lf 3825639465) (lf 9150666008041444212760) (lf 3825639465) (lf 3825639465)) (node (lf 2040025) (lf 963886876946251860) (lf 2040025) (lf 2040025)) (node (lf 115457138711701987074490430) (lf 9002758780282980319240) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8043618171440365453450) (lf 1116987276527599660) (lf 137452242026566) (lf 8043618171440365453450)) (node (lf 12819325087) (lf 8043537107742221467678) (lf 12819325087) (lf 12819325087)) (node (lf 2105561) (lf 10805690382) (lf 2105561) (lf 2105561)) (node (lf 3522845) (lf 891789697536802828) (lf 3522845) (lf 3522845))) (node (node (lf 100617059377319) (lf 112161125810252) (lf 1126029657402884204) (lf 100617059377319)) (node (lf 58829979607051) (lf 1116985075021316136) (lf 58829979607051) (lf 58829979607051)) (node (lf 69826438324271) (lf 891803996489564198) (lf 69826438324271) (lf 69826438324271)) (node (lf 3195219) (lf 9224480000436622770190) (lf 3195219) (lf 3195219)))) (node (node (node (lf 112710479093899) (lf 684626312694005776) (lf 901142) (lf 112710479093899)) (node (lf 16174686377) (lf 6715317487938654404632) (lf 16174686377) (lf 16174686377)) (node (lf 1522266157712302146) (lf 918834387998048310) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9445854497302812360888) (lf 8707493781512778776584) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 47830836387863) (lf 783715955963707422) (lf 891802891676336164) (lf 47830836387863)) (node (lf 9150418326558640242840) (lf 9150296715071022415900) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 138003676356763) (lf 1135026961321525338) (lf 138003676356763) (lf 138003676356763)) (node (lf 3293443) (lf 909801897023062024) (lf 3293443) (lf 3293443))) (node (node (lf 17044242358287) (lf 1080959575597277230) (lf 134155988795496) (lf 17044242358287)) (node (lf 1548473) (lf 7600878300367170224158) (lf 1548473) (lf 1548473)) (node (lf 1621361844068098088) (lf 10805198868) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3260711) (lf 78070828662798) (lf 3260711) (lf 3260711))) (node (node (lf 89464347826477860678565896) (lf 1117010366271782998) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1053955576194228362) (lf 810742499382820908) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1153054011597586640) (lf 17248632906) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3440993) (lf 747687700647411732) (lf 3440993) (lf 3440993)))) (node (node (node (lf 43433863553039) (lf 963859940119330832) (lf 7453223280784909303834) (lf 43433863553039)) (node (lf 93091568025198314593222676) (lf 9297870665461944008728) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426915254295) (lf 8043708259921224646714) (lf 65426915254295) (lf 65426915254295)) (node (lf 138004481663163) (lf 1062924286098046984) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 972878685320454280) (lf 86869874860062) (lf 9224480012531250675748) (lf 972878685320454280)) (node (lf 4094124077) (lf 6862999529118679597084) (lf 4094124077) (lf 4094124077)) (node (lf 8389369885) (lf 9127075848) (lf 8389369885) (lf 8389369885)) (node (lf 3211535) (lf 78074720927756) (lf 3211535) (lf 3211535))) (node (node (lf 855771900802187406) (lf 1116991674574110772) (lf 9076707920249398837318) (lf 855771900802187406)) (node (lf 1630279) (lf 9150503881753393463326) (lf 1630279) (lf 1630279)) (node (lf 137454793089226) (lf 2105366) (lf 137454793089226) (lf 137454793089226)) (node (lf 3326259) (lf 91268994875406) (lf 3326259) (lf 3326259))) (node (node (lf 59926403915789) (lf 138549404876924) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980237) (lf 9150666019036560490540) (lf 13758980237) (lf 13758980237)) (node (lf 136905641320661) (lf 17248993398) (lf 136905641320661) (lf 136905641320661)) (node (lf 3244397) (lf 15570108436) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 11342585993) (lf 3375481) (lf 1126029657402867732) (lf 11342585993)) (node (lf 11142328850567662002190) (lf 7526983229984559317008) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 114912858267791) (lf 9150539919346505515054) (lf 114912858267791) (lf 114912858267791)) (node (lf 1684415537855774774) (lf 129753177489490) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 9346855575561) (lf 927831143637172248) (lf 9002902905366661087258) (lf 9346855575561)) (node (lf 135802505322663) (lf 9150404799263056248856) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901719) (lf 9298276018015710412876) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606975724) (lf 6125057697579801018376) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 120407060603027) (lf 783720904101576748) (lf 1098969576329035814) (lf 120407060603027)) (node (lf 4228341815) (lf 8855419025868775440412) (lf 4228341815) (lf 4228341815)) (node (lf 778329) (lf 17248124940) (lf 778329) (lf 778329)) (node (lf 3424537) (lf 747674509460684812) (lf 3424537) (lf 3424537))) (node (node (lf 160532187643941) (lf 1080966172667043898) (lf 1099005860212703314) (lf 160532187643941)) (node (lf 1908873) (lf 783718702595293224) (lf 1908873) (lf 1908873)) (node (lf 1135039063399416012) (lf 11006148641) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3293511) (lf 8560199055398266290190) (lf 3293511) (lf 3293511)))) (node (node (node (lf 909811796654784651) (lf 3506557) (lf 891803990382395414) (lf 909811796654784651)) (node (lf 7583703085) (lf 837748703984304144) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 8043618184630142189620) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955258445950943288) (lf 1157559260491448428) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7674638256168252850312) (lf 819744752848519196) (lf 8707610890496253411364) (lf 7674638256168252850312)) (node (lf 8120639529) (lf 1134990677437808664) (lf 8120639529) (lf 8120639529)) (node (lf 51133398278219) (lf 9298276022413756923988) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056889) (lf 9127477256) (lf 1056889) (lf 1056889))) (node (node (lf 33537051025429) (lf 94566456254508) (lf 13556891722) (lf 33537051025429)) (node (lf 516153) (lf 8043555122140730982430) (lf 516153) (lf 516153)) (node (lf 1153043564894748832) (lf 1157554856136638478) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3473695) (lf 909804097925365772) (lf 3473695) (lf 3473695))) (node (node (lf 100067236438178) (lf 1080977167783411779) (lf 100067236438178) (lf 100067236438178)) (node (lf 99740291233316286277107722) (lf 9297942734051098345516) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13503521126143666798638) (lf 1157552658723962918) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3342675) (lf 108856348950548) (lf 3342675) (lf 3342675)))) (node (node (node (lf 112711552868493) (lf 756683906732064784) (lf 1044943972181000214) (lf 112711552868493)) (node (lf 20535754804) (lf 8043483061248158040088) (lf 20535754804) (lf 20535754804)) (node (lf 51132995624981) (lf 954863185017077814) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 78074452492296) (lf 2056315) (lf 2056315))) (node (node (lf 1252047977422454807) (lf 837756396606275614) (lf 9076689887159191650340) (lf 1252047977422454807)) (node (lf 8254873627) (lf 8043537106642709839900) (lf 8254873627) (lf 8254873627)) (node (lf 137453853434010) (lf 1135043453995942008) (lf 137453853434010) (lf 137453853434010)) (node (lf 3416479) (lf 1044909887320637448) (lf 3416479) (lf 3416479))) (node (node (lf 52228882915343) (lf 1135002771931029550) (lf 134156257230956) (lf 52228882915343)) (node (lf 1515697) (lf 9297978755151535980574) (lf 1515697) (lf 1515697)) (node (lf 16712016041) (lf 141303082745876) (lf 16712016041) (lf 16712016041)) (node (lf 3457321) (lf 909805195020648462) (lf 3457321) (lf 3457321))) (node (node (lf 128104447402149) (lf 1080983764853276739) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162635) (lf 819749698637578284) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577896691) (lf 15570108449) (lf 16577896691) (lf 16577896691)) (node (lf 3539297) (lf 1044925280483049492) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9961593105864873598986) (lf 1116982327450206224) (lf 91269800181786) (lf 9961593105864873598986)) (node (lf 1098981675520925860) (lf 756688308737998872) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65426781003847) (lf 8043744288718243676218) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135045110511911098) (lf 1125974681820758024) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 32437673631771) (lf 783718698635870248) (lf 127554489745446) (lf 32437673631771)) (node (lf 4094074909) (lf 8043600157037493141532) (lf 4094074909) (lf 4094074909)) (node (lf 8523604059) (lf 1157536164036034568) (lf 8523604059) (lf 8523604059)) (node (lf 3440913) (lf 738667307118788620) (lf 3440913) (lf 3440913))) (node (node (lf 999903581619609742) (lf 837769597188259894) (lf 9076861042636729712710) (lf 999903581619609742)) (node (lf 1468220762757849154) (lf 8043735266125826129950) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 68727060930637) (lf 141303619682326) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359035) (lf 8560036925811680657422) (lf 3359035) (lf 3359035))) (node (node (lf 97318390243469) (lf 6420151563962208682000) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480269) (lf 1135001672554086444) (lf 15906480269) (lf 15906480269)) (node (lf 139104933028053) (lf 909835987185123398) (lf 139104933028053) (lf 139104933028053)) (node (lf 3309935) (lf 16509747220) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 1204363) (lf 3482023) (lf 1098987168514752532) (lf 1204363)) (node (lf 130303739076749) (lf 684626316653428752) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232104534087) (lf 7600878309163263246382) (lf 52232104534087) (lf 52232104534087)) (node (lf 1135043461982863540) (lf 1157554859894734918) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 113811198713999) (lf 79173293465616) (lf 9224119719063502241818) (lf 113811198713999)) (node (lf 1499191) (lf 8855211858086892765208) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 981886981804605498) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329366109) (lf 74774172844040) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 32437673615371) (lf 918826688061136936) (lf 137450094542886) (lf 32437673615371)) (node (lf 12685107381) (lf 8855274910680699322396) (lf 12685107381) (lf 12685107381)) (node (lf 8523604047) (lf 141296371875848) (lf 8523604047) (lf 8523604047)) (node (lf 3195157) (lf 909804095509020684) (lf 3195157) (lf 3195157))) (node (node (lf 270353) (lf 981884785264377910) (lf 1062960569982271562) (lf 270353)) (node (lf 1908935) (lf 963857190132301854) (lf 1908935) (lf 1908935)) (node (lf 13429788193594314407980) (lf 10805788698) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3375425) (lf 9530130446) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1812045835) (lf 3506553) (lf 10334978070) (lf 1812045835)) (node (lf 96768768655502) (lf 7600815242275805528080) (lf 96768768655502) (lf 96768768655502)) (node (lf 999913480378728646) (lf 9150566940944269787182) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 136356019716310) (lf 141303753916498) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 44533509398537) (lf 1080947480969371672) (lf 1125984577425915930) (lf 44533509398537)) (node (lf 1107989974287311014) (lf 9150503878454858579992) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384981) (lf 9298122896727891165262) (lf 14564384981) (lf 14564384981)) (node (lf 69827243729007) (lf 9002749773083725561864) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 120407194820755) (lf 918828892922937388) (lf 111063962566726) (lf 120407194820755)) (node (lf 4228309023) (lf 1116978477951549468) (lf 4228309023) (lf 4228309023)) (node (lf 1056849) (lf 1157559254048997388) (lf 1056849) (lf 1056849)) (node (lf 3277083) (lf 9395912716) (lf 3277083) (lf 3277083))) (node (node (lf 98967590576290) (lf 927853684363739212) (lf 134148204118098) (lf 98967590576290)) (node (lf 50033081294923) (lf 837761898123837480) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574827) (lf 1157554857613033508) (lf 69826572574827) (lf 69826572574827)) (node (lf 3293515) (lf 1107963581578231822) (lf 3293515) (lf 3293515)))) (node (node (node (lf 24740957921293) (lf 3441023) (lf 1107976775717404694) (lf 24740957921293)) (node (lf 11879702697) (lf 9150666003643397701648) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 9298140896832749518900) (lf 16174948557) (lf 16174948557)) (node (lf 136905775554777) (lf 135250735710318) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 46732801155093) (lf 981874339434151964) (lf 11006525476) (lf 46732801155093)) (node (lf 16711622839) (lf 6862900449926877265948) (lf 16711622839) (lf 16711622839)) (node (lf 50033349713947) (lf 9298276023513268551766) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162371) (lf 135249057988616) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280076) (lf 918829986596020270) (lf 15838576722) (lf 85837127663781805736280076)) (node (lf 1056825) (lf 7895990176750040891422) (lf 1056825) (lf 1056825)) (node (lf 16242262178) (lf 270356) (lf 16242262178) (lf 16242262178)) (node (lf 3227941) (lf 1125976880844521484) (lf 3227941) (lf 3227941))) (node (node (lf 57727112241189) (lf 981901277938794580) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314784459) (lf 7600869300864496861228) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722695761) (lf 1157562554328760358) (lf 62129722695761) (lf 62129722695761)) (node (lf 3359067) (lf 10334978068) (lf 3359067) (lf 3359067)))) (node (node (node (lf 918828892453707914) (lf 810727102260609040) (lf 7382646806) (lf 918828892453707914)) (node (lf 4094074917) (lf 6641539518842936737816) (lf 4094074917) (lf 4094074917)) (node (lf 102762974726248130400632852) (lf 9150666024534118629430) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827243630651) (lf 9002650693891923230728) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 48929945346057) (lf 981871586225709086) (lf 1098968476817178660) (lf 48929945346057)) (node (lf 137451705696443) (lf 8043555121041219354652) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369947) (lf 141303753916449) (lf 8389369947) (lf 8389369947)) (node (lf 3383707) (lf 1044909887723470856) (lf 3383707) (lf 3383707))) (node (node (lf 86441664369572614550798358) (lf 918833290969448500) (lf 16778215534) (lf 86441664369572614550798358)) (node (lf 2105505) (lf 8043618172535514284062) (lf 2105505) (lf 2105505)) (node (lf 7315742795) (lf 141303753916436) (lf 7315742795) (lf 7315742795)) (node (lf 3506477) (lf 84671925010446) (lf 3506477) (lf 3506477))) (node (node (lf 6789194545579406164104) (lf 1135039058432458864) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12249052440094493458444) (lf 918828890439909420) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 68727597867061) (lf 15838748780) (lf 68727597867061) (lf 68727597867061)) (node (lf 3309923) (lf 1044926379994693652) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1122313) (lf 3277173) (lf 1107996566926999572) (lf 1122313)) (node (lf 1062946280693858444) (lf 7600761199080276983824) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 61028197523471) (lf 9297978763947629002798) (lf 61028197523471) (lf 61028197523471)) (node (lf 2023543) (lf 1157552661139882058) (lf 2023543) (lf 2023543))) (node (node (lf 113811198828687) (lf 774708756306296856) (lf 127553684439066) (lf 113811198828687)) (node (lf 3691307031) (lf 8043564126041450856472) (lf 3691307031) (lf 3691307031)) (node (lf 122060287959238) (lf 1116994970625966138) (lf 122060287959238) (lf 122060287959238)) (node (lf 114852675792889672658288700) (lf 7305604282303086018568) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10404224882845128286218) (lf 981877088682983464) (lf 9076689888258703278118) (lf 10404224882845128286218)) (node (lf 12685058221) (lf 7600977378459460927516) (lf 12685058221) (lf 12685058221)) (node (lf 14967070927) (lf 725157614727577612) (lf 14967070927) (lf 14967070927)) (node (lf 3162391) (lf 84671790792716) (lf 3162391) (lf 3162391))) (node (node (lf 1319057) (lf 100066497904694) (lf 1062960570116702282) (lf 1319057)) (node (lf 15638143175) (lf 981871588641816606) (lf 15638143175) (lf 15638143175)) (node (lf 132507057873101) (lf 141297579606042) (lf 132507057873101) (lf 132507057873101)) (node (lf 3506497) (lf 134149948997646) (lf 3506497) (lf 3506497)))) (node (node (node (lf 5033385995) (lf 3244411) (lf 891802890870751254) (lf 5033385995)) (node (lf 1450033) (lf 7895981161854204739600) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1080959576537169966) (lf 1712209) (lf 1712209)) (node (lf 135805928128694) (lf 127554154250344) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 79724190736521) (lf 89620399243288) (lf 9003074042152501477402) (lf 79724190736521)) (node (lf 3825655849) (lf 963853891597418520) (lf 3825655849) (lf 3825655849)) (node (lf 1777877) (lf 1080977168723214414) (lf 1777877) (lf 1777877)) (node (lf 115457138711704186634747966) (lf 747672310437429256) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8043492070650799079562) (lf 963864889196724268) (lf 13288456262) (lf 8043492070650799079562)) (node (lf 8523341855) (lf 6862945487022662680606) (lf 8523341855) (lf 8523341855)) (node (lf 2105567) (lf 88520215658510) (lf 2105567) (lf 2105567)) (node (lf 3440925) (lf 134149814779916) (lf 3440925) (lf 3440925))) (node (node (lf 161631296618535) (lf 1117004868713644108) (lf 1099005860212752488) (lf 161631296618535)) (node (lf 58829979639883) (lf 9298140890235679752232) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826572574767) (lf 11140382753) (lf 69826572574767) (lf 69826572574767)) (node (lf 3490125) (lf 9224434964440348983310) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9887652997286160605194) (lf 100066497421366) (lf 671766) (lf 9887652997286160605194)) (node (lf 11879686289) (lf 1134986279391297552) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 1135006070600597556) (lf 16174948497) (lf 16174948497)) (node (lf 136905641238713) (lf 1157562559697469558) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1243039680132481045) (lf 89620667678748) (lf 134151425392676) (lf 1243039680132481045)) (node (lf 12416524441) (lf 7895918118056491204636) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608357357895706) (lf 1080983765792981082) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3252619) (lf 8707754990291166740488) (lf 3252619) (lf 3252619))) (node (node (lf 846764701413228684) (lf 963865983540813870) (lf 16778215506) (lf 846764701413228684)) (node (lf 1564849) (lf 7896017198347805163550) (lf 1564849) (lf 1564849)) (node (lf 1621361844068098088) (lf 141300532297748) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3162407) (lf 9076897039547911536652) (lf 3162407) (lf 3162407))) (node (node (lf 57727112224777) (lf 116559172321364) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416439435) (lf 8855247897879028072492) (lf 120410416439435) (lf 120410416439435)) (node (lf 111225898279995991998988336) (lf 13556596769) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3318163) (lf 1098962979258581012) (lf 3318163) (lf 3318163)))) (node (node (node (lf 43431850270731) (lf 927831143100301328) (lf 1108019656671526934) (lf 43431850270731)) (node (lf 7852171285) (lf 7822131139562495524888) (lf 7852171285) (lf 7852171285)) (node (lf 1761367) (lf 1135007170112225334) (lf 1761367) (lf 1761367)) (node (lf 139105067229403) (lf 9126969352) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 84628054252200188107194376) (lf 1116979577060089886) (lf 1044925280886259748) (lf 84628054252200188107194376)) (node (lf 137451705688218) (lf 7600842270470639566876) (lf 137451705688218) (lf 137451705688218)) (node (lf 6241820701) (lf 88519813005320) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 1098953083654619144) (lf 3293449) (lf 3293449))) (node (node (lf 122606218076303) (lf 981883685752750132) (lf 909835981883523142) (lf 122606218076303)) (node (lf 680003) (lf 837756400565698590) (lf 680003) (lf 680003)) (node (lf 16846266603) (lf 270358) (lf 16846266603) (lf 16846266603)) (node (lf 3195187) (lf 738668409717555214) (lf 3195187) (lf 3195187))) (node (node (lf 8560118009301034123400) (lf 1135043456478969976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130306155323595) (lf 963864886713696300) (lf 130306155323595) (lf 130306155323595)) (node (lf 1675405039931916340) (lf 16375881844) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3309929) (lf 13288128532) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 145138219417609) (lf 3252619) (lf 1099005860212703252) (lf 145138219417609)) (node (lf 1433647) (lf 6346391609265000529936) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 9298077843139431333934) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826975031351) (lf 1157560357721391178) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 927837191354318991) (lf 819744752580083736) (lf 135250265948186) (lf 927837191354318991)) (node (lf 65424633159703) (lf 7600878297068635340824) (lf 65424633159703) (lf 65424633159703)) (node (lf 135254830145734) (lf 981896877409255500) (lf 135254830145734) (lf 135254830145734)) (node (lf 139105067245757) (lf 9002704737087451774984) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 102815008792731) (lf 1134999476013858856) (lf 1125991174495682598) (lf 102815008792731)) (node (lf 16980091053) (lf 8043735265026314502172) (lf 16980091053) (lf 16980091053)) (node (lf 14966972575) (lf 141296639574028) (lf 14966972575) (lf 14966972575)) (node (lf 3326231) (lf 8707601870102859120652) (lf 3326231) (lf 3326231))) (node (node (lf 29140078370853) (lf 981886984287633466) (lf 1107996566927294538) (lf 29140078370853)) (node (lf 1712265) (lf 1134993975972691998) (lf 1712265) (lf 1712265)) (node (lf 139104396091565) (lf 141297579835418) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211591) (lf 891790797048430606) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10403045515) (lf 3416479) (lf 90167335747606) (lf 10403045515)) (node (lf 7583703087) (lf 783705508455759888) (lf 7583703087) (lf 7583703087)) (node (lf 7583965261) (lf 7896026217641687826484) (lf 7583965261) (lf 7583965261)) (node (lf 66528440295481) (lf 1126027460996972648) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6493974569610265067656) (lf 774708756574732316) (lf 91270471270436) (lf 6493974569610265067656)) (node (lf 3825639449) (lf 1080947481909264408) (lf 3825639449) (lf 3825639449)) (node (lf 1777817) (lf 981901275455766612) (lf 1777817) (lf 1777817)) (node (lf 2105473) (lf 9076545756577952743432) (lf 2105473) (lf 2105473))) (node (node (lf 8043618172539877081226) (lf 1116987273641484332) (lf 13556662346) (lf 8043618172539877081226)) (node (lf 12819292335) (lf 6641602572536254922782) (lf 12819292335) (lf 12819292335)) (node (lf 1777825) (lf 9530515470) (lf 1777825) (lf 1777825)) (node (lf 3359007) (lf 9076689873965052117004) (lf 3359007) (lf 3359007))) (node (node (lf 819750800968704162) (lf 963883580894396494) (lf 9224471044914414518380) (lf 819750800968704162)) (node (lf 99740291233317385855918146) (lf 1134999473530830888) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 61030076637231) (lf 1157536166049300518) (lf 61030076637231) (lf 61030076637231)) (node (lf 3227987) (lf 90162369576980) (lf 3227987) (lf 3227987)))) (node (node (node (lf 112711552835723) (lf 734172510832263184) (lf 16375513110) (lf 112711552835723)) (node (lf 16174686353) (lf 6862891440528599253016) (lf 16174686353) (lf 16174686353)) (node (lf 1522266157846519874) (lf 7896134305132256542774) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9445854497302812229816) (lf 630578722004631560) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 47832447000599) (lf 810737553727979550) (lf 8560181053094384680996) (lf 47832447000599)) (node (lf 1531963) (lf 9297870667660967264284) (lf 1531963) (lf 1531963)) (node (lf 138003407790235) (lf 9298276037806919712880) (lf 138003407790235) (lf 138003407790235)) (node (lf 3318163) (lf 8707773004689676255240) (lf 3318163) (lf 3318163))) (node (node (lf 34636696870935) (lf 1116988376039227438) (lf 135255500439656) (lf 34636696870935)) (node (lf 1548465) (lf 8043600158137004769310) (lf 1548465) (lf 1548465)) (node (lf 16712081641) (lf 17247649812) (lf 16712081641) (lf 16712081641)) (node (lf 3309863) (lf 78072707710990) (lf 3309863) (lf 3309863))) (node (node (lf 97318121824421) (lf 1135024764781297750) (lf 97318121824421) (lf 97318121824421)) (node (lf 1053962173263995018) (lf 7896026213243641315372) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1153054011597390000) (lf 671777) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3473761) (lf 11006148628) (lf 3473761) (lf 3473761)))) (node (node (node (lf 43433863667727) (lf 963849490866397200) (lf 738675006787321882) (lf 43433863667727)) (node (lf 134702591025317) (lf 711652312464211992) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641470535) (lf 9298086856935755857978) (lf 52232641470535) (lf 52232641470535)) (node (lf 1135045111048913114) (lf 74774172827656) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 972878685320454280) (lf 774711505823563816) (lf 108862791794726) (lf 972878685320454280)) (node (lf 4094124061) (lf 8043591149838238384156) (lf 4094124061) (lf 4094124061)) (node (lf 1826911) (lf 10805641224) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 7305550241306580729868) (lf 3244303) (lf 3244303))) (node (node (lf 999887088878043278) (lf 1135006073083625524) (lf 1044943972181098566) (lf 999887088878043278)) (node (lf 1468220762757849154) (lf 918821193858514974) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1941613) (lf 17247649814) (lf 1941613) (lf 1941613)) (node (lf 3391797) (lf 7305658328797149446158) (lf 3391797) (lf 3391797))) (node (node (lf 11068316686594672459788) (lf 5756068777307456864272) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130305886871693) (lf 1080958477025542188) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104664576213) (lf 16778535034) (lf 139104664576213) (lf 139104664576213)) (node (lf 3309933) (lf 15838576660) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 11342651529) (lf 3408249) (lf 135247849963540) (lf 11342651529)) (node (lf 97318524477583) (lf 7895918111459421437968) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439695047) (lf 9298113871936450363438) (lf 122609439695047) (lf 122609439695047)) (node (lf 136905775538391) (lf 141303082745938) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 26939175854093) (lf 954852741401444376) (lf 9076689881661633511450) (lf 26939175854093)) (node (lf 104465954168998) (lf 9297978751853001097240) (lf 104465954168998) (lf 104465954168998)) (node (lf 5973401625) (lf 1117004866230616140) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345131196) (lf 90169080578056) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 102814874558603) (lf 783720897659125804) (lf 1107976775717994534) (lf 102814874558603)) (node (lf 4228341807) (lf 9150566931048665137180) (lf 4228341807) (lf 4228341807)) (node (lf 761945) (lf 891801246301208588) (lf 761945) (lf 761945)) (node (lf 3473689) (lf 8707610877302113878028) (lf 3473689) (lf 3473689))) (node (node (lf 160532187676709) (lf 1135009371618508858) (lf 1108013059601662034) (lf 160532187676709)) (node (lf 15638077577) (lf 7896026211044618059816) (lf 15638077577) (lf 15638077577)) (node (lf 1135039063399415980) (lf 11007172644) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3342663) (lf 909805197436993550) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1155085) (lf 3539325) (lf 91264968343574) (lf 1155085)) (node (lf 3288670225) (lf 7600977371862391160848) (lf 3288670225) (lf 3288670225)) (node (lf 1712335) (lf 9298077846437966217268) (lf 1712335) (lf 1712335)) (node (lf 113643749955258445950812216) (lf 1157560360003092588) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7674638256168252833928) (lf 837755297094647836) (lf 747687705479266340) (lf 7674638256168252833928)) (node (lf 8120639513) (lf 6346391615862070296604) (lf 8120639513) (lf 8120639513)) (node (lf 67626206978075) (lf 1117009264277127252) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056881) (lf 127552476479496) (lf 1056881) (lf 1056881))) (node (node (lf 51129237069845) (lf 810743601377476654) (lf 134153975529546) (lf 51129237069845)) (node (lf 516145) (lf 774706005782396958) (lf 516145) (lf 516145)) (node (lf 23757406274) (lf 1157559254183215118) (lf 23757406274) (lf 23757406274)) (node (lf 3490079) (lf 9076707888363561631756) (lf 3490079) (lf 3490079))) (node (node (lf 1384489) (lf 1117005968225271886) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385788735498) (lf 783720901618548780) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503584176538449985582) (lf 1157554857747251238) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3391829) (lf 7382155284) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112711552966797) (lf 774708755769425936) (lf 108859033698326) (lf 112711552966797)) (node (lf 20535787572) (lf 702645113209454616) (lf 20535787572) (lf 20535787572)) (node (lf 64327135158293) (lf 8855401025763917086774) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827377979499) (lf 7305550239107557474312) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1252047979033067543) (lf 927831144039825438) (lf 909817290185850916) (lf 1252047979033067543)) (node (lf 11585104751533025091610) (lf 756690507761254428) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1126021967331803290) (lf 88520082333708) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3449251) (lf 1062924286098554888) (lf 3449251) (lf 3449251))) (node (node (lf 52231030431771) (lf 95668451393582) (lf 135255768875116) (lf 52231030431771)) (node (lf 1515681) (lf 819742002056183838) (lf 1515681) (lf 1515681)) (node (lf 136355549880488) (lf 17247879188) (lf 136355549880488) (lf 136355549880488)) (node (lf 3506473) (lf 78070828679182) (lf 3506473) (lf 3506473))) (node (node (lf 128104984289445) (lf 1135026963804553306) (lf 128104984289445) (lf 128104984289445)) (node (lf 59929625469003) (lf 8043618180232095678508) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846332147) (lf 15570575464) (lf 16846332147) (lf 16846332147)) (node (lf 3162467) (lf 1098968476816801812) (lf 3162467) (lf 3162467)))) (node (node (node (lf 96216999387275) (lf 1116971880478695440) (lf 7305658335394219212826) (lf 96216999387275)) (node (lf 134153036562613) (lf 6641602569237720039448) (lf 134153036562613) (lf 134153036562613)) (node (lf 47834326425623) (lf 9298122885732774887482) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298289549712696230074) (lf 738665108095549448) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 50029859676187) (lf 810740302842593320) (lf 129753513033766) (lf 50029859676187)) (node (lf 8389107765) (lf 819740902544556060) (lf 8389107765) (lf 8389107765)) (node (lf 6376087583) (lf 88519813513224) (lf 6376087583) (lf 6376087583)) (node (lf 3457297) (lf 9395404812) (lf 3457297) (lf 3457297))) (node (node (lf 1318945) (lf 918834390481076278) (lf 1098987168515080262) (lf 1318945)) (node (lf 14430101703) (lf 954849990877544478) (lf 14430101703) (lf 14430101703)) (node (lf 68727060930605) (lf 141303753916438) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391803) (lf 747675610851360782) (lf 3391803) (lf 3391803))) (node (node (lf 130304007577765) (lf 7526956208386795044880) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027697804) (lf 7822230230848925761582) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104933028021) (lf 1157536168196784198) (lf 139104933028021) (lf 139104933028021)) (node (lf 3375473) (lf 16778215444) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 1335435) (lf 3506545) (lf 111056177938452) (lf 1335435)) (node (lf 130304812884109) (lf 5829873768000938803216) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197556295) (lf 7896026214343152943150) (lf 61028197556295) (lf 61028197556295)) (node (lf 1117027414004367540) (lf 108862456578118) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 96217938911371) (lf 734172511369134104) (lf 108861986488346) (lf 96217938911371)) (node (lf 3825655847) (lf 774702707247513624) (lf 3825655847) (lf 3825655847)) (node (lf 135804250415303) (lf 9298239979323086733370) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329366077) (lf 1098953083653898248) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 50029859659787) (lf 927833893154439208) (lf 891803991187963942) (lf 50029859659787)) (node (lf 12685107373) (lf 9150422815860589019164) (lf 12685107373) (lf 12685107373)) (node (lf 6375989279) (lf 1157559253780561928) (lf 6375989279) (lf 6375989279)) (node (lf 3277077) (lf 1044912086343401484) (lf 3277077) (lf 3277077))) (node (node (lf 1319071) (lf 1080963977066709046) (lf 111058057052234) (lf 1319071)) (node (lf 1630345) (lf 8855419026968287068190) (lf 1630345) (lf 1630345)) (node (lf 13429734148749316948012) (lf 17248239642) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3408193) (lf 127552879132686) (lf 3408193) (lf 3408193)))) (node (node (node (lf 5033271307) (lf 3539321) (lf 1107970178647539734) (lf 5033271307)) (node (lf 104465417232526) (lf 756683910691487760) (lf 104465417232526) (lf 104465417232526)) (node (lf 8191291231262545068174) (lf 9298140893534214635566) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136356019716278) (lf 137449758998610) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 82209907429036952849072140) (lf 1116982327987077144) (lf 9003056027753991962650) (lf 82209907429036952849072140)) (node (lf 135252682399910) (lf 918817895323631640) (lf 135252682399910) (lf 135252682399910)) (node (lf 1777879) (lf 963883578411368526) (lf 1777879) (lf 1777879)) (node (lf 69827243663423) (lf 9076536749378697986056) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 120409073901723) (lf 927836092177694764) (lf 13288226886) (lf 120409073901723)) (node (lf 8523341879) (lf 1134992876461064220) (lf 8523341879) (lf 8523341879)) (node (lf 106390194915959185433296928) (lf 1107974028415385612) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293467) (lf 127552744914956) (lf 3293467) (lf 3293467))) (node (node (lf 1368103) (lf 963882481382768716) (lf 135247849963602) (lf 1368103)) (node (lf 43435877294091) (lf 918826691416653864) (lf 43435877294091) (lf 43435877294091)) (node (lf 62129856929871) (lf 1098968479837356068) (lf 62129856929871) (lf 62129856929871)) (node (lf 3342667) (lf 1125977980356149262) (lf 3342667) (lf 3342667)))) (node (node (node (lf 42333143965709) (lf 3473791) (lf 1125991174495322134) (lf 42333143965709)) (node (lf 11879702673) (lf 1080943083862753296) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 981883683269722164) (lf 14027432081) (lf 14027432081)) (node (lf 136905775554745) (lf 137449758998638) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 46732801187861) (lf 981870486714081308) (lf 127554355527716) (lf 46732801187861)) (node (lf 12416622761) (lf 7526983236581629083676) (lf 12416622761) (lf 12416622761)) (node (lf 67626072694811) (lf 1117010363788755030) (lf 67626072694811) (lf 67626072694811)) (node (lf 3195139) (lf 137448081276936) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736230924) (lf 927837191689322542) (lf 901202) (lf 85837127663781805736230924)) (node (lf 96718788214909369626001440) (lf 8043564129339985739806) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1908841) (lf 1318932) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 9076861010750892507148) (lf 3260709) (lf 3260709))) (node (node (lf 26940786663433) (lf 1080980466318344259) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410282221707) (lf 7822230229749414133804) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129722695729) (lf 13288128545) (lf 62129722695729) (lf 62129722695729)) (node (lf 3391835) (lf 891797393312530452) (lf 3391835) (lf 3391835)))) (node (node (node (lf 918828892453732493) (lf 819744752043212816) (lf 135247849734166) (lf 918828892453732493)) (node (lf 4094074901) (lf 6862900447727854010392) (lf 4094074901) (lf 4094074901)) (node (lf 12544308438262711230484) (lf 1080963974583681078) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 69827243499579) (lf 74768267247624) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 84626873552489231146975240) (lf 1080953531370700830) (lf 1107975676206137380) (lf 84626873552489231146975240)) (node (lf 1126004373065261210) (lf 9297933718055750565916) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241869853) (lf 141304022384673) (lf 6241869853) (lf 6241869853)) (node (lf 3178761) (lf 9076842994153359736840) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572614550798350) (lf 927840490224205876) (lf 135256305746036) (lf 86441664369572614550798350)) (node (lf 9445588753034933305504) (lf 8855274911780210950174) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8255299691) (lf 137449758998548) (lf 8255299691) (lf 8255299691)) (node (lf 3457327) (lf 693632415322816526) (lf 3457327) (lf 3457327))) (node (node (lf 8560118009301034123428) (lf 1135039055815114819) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827939109294114947084) (lf 927836089694666796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528305913909) (lf 17248911468) (lf 66528305913909) (lf 66528305913909)) (node (lf 3342691) (lf 1098969576328445972) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 22541666230281) (lf 3309941) (lf 127550328815636) (lf 22541666230281)) (node (lf 1062952877965025420) (lf 7895909104260166680592) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 61029271330831) (lf 8043618181331607306286) (lf 61029271330831) (lf 61029271330831)) (node (lf 69827109511255) (lf 1157554860163170378) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 783713206245908618) (lf 783715955561054232) (lf 129752707727386) (lf 783713206245908618)) (node (lf 7986405415) (lf 6715425574329711493144) (lf 7986405415) (lf 7986405415)) (node (lf 135254830153943) (lf 1135009369135480890) (lf 135254830153943) (lf 135254830153943)) (node (lf 114852675792889672121417788) (lf 8559982879317617229832) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10404368998033204142090) (lf 1080956280485314600) (lf 909818389697478694) (lf 10404368998033204142090)) (node (lf 12685058205) (lf 8043699236229295472668) (lf 12685058205) (lf 12685058205)) (node (lf 14967070879) (lf 1157503178955145228) (lf 14967070879) (lf 14967070879)) (node (lf 3211543) (lf 9002704739286475030540) (lf 3211543) (lf 3211543))) (node (node (lf 1351843) (lf 927843788759089210) (lf 9003074068540780544074) (lf 1351843)) (node (lf 14564253833) (lf 9150666011339979096094) (lf 14564253833) (lf 14564253833)) (node (lf 139104127639725) (lf 1044919782924886042) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522881) (lf 135249460641806) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597722763) (lf 3277179) (lf 909817289648668694) (lf 9597722763)) (node (lf 3288719405) (lf 9297933711458680799248) (lf 3288719405) (lf 3288719405)) (node (lf 5436465229) (lf 9298276001523035996206) (lf 5436465229) (lf 5436465229)) (node (lf 2039929) (lf 1157559260223012968) (lf 2039929) (lf 2039929))) (node (node (lf 97316511015053) (lf 83571339976728) (lf 1125984577426145306) (lf 97316511015053)) (node (lf 3825655833) (lf 8855419023669752184856) (lf 3825655833) (lf 3825655833)) (node (lf 16711885013) (lf 1117005965742243918) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634616894) (lf 8560036922513145774088) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8043618172539944263826) (lf 1080958479508570156) (lf 134153707094086) (lf 8043618172539944263826)) (node (lf 12819325111) (lf 7600815249972386922526) (lf 12819325111) (lf 12819325111)) (node (lf 1826977) (lf 725164211931660302) (lf 1826977) (lf 1826977)) (node (lf 3473693) (lf 135249326424076) (lf 3473693) (lf 3473693))) (node (node (lf 161631833489447) (lf 1117004865827602499) (lf 1108013059601711208) (lf 161631833489447)) (node (lf 50033081278475) (lf 981877086199955496) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129856700463) (lf 11141390374) (lf 62129856700463) (lf 62129856700463)) (node (lf 3457359) (lf 1098956382189502478) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9887797121270329483274) (lf 102265520676922) (lf 15570108438) (lf 9887797121270329483274)) (node (lf 16174686381) (lf 5829873772398985314328) (lf 16174686381) (lf 16174686381)) (node (lf 50033618231379) (lf 8043618185729653817398) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641107641) (lf 76974940848136) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1243039680132513813) (lf 756694358199435294) (lf 135250937036836) (lf 1243039680132513813)) (node (lf 16711622825) (lf 8043492070646436053020) (lf 16711622825) (lf 16711622825)) (node (lf 138003676356811) (lf 9298276025712291807322) (lf 138003676356811) (lf 138003676356811)) (node (lf 3260675) (lf 891787500392595464) (lf 3260675) (lf 3260675))) (node (node (lf 103364831715468) (lf 981880387217866798) (lf 129757942218856) (lf 103364831715468)) (node (lf 1564833) (lf 8043591150937750011934) (lf 1564833) (lf 1564833)) (node (lf 197919610052648) (lf 111061479538708) (lf 197919610052648) (lf 197919610052648)) (node (lf 3211559) (lf 9529622542) (lf 3211559) (lf 3211559))) (node (node (lf 57727649128457) (lf 981902377450422358) (lf 57727649128457) (lf 57727649128457)) (node (lf 1053962173398221003) (lf 9150395803058917769260) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 111225898279995991730552880) (lf 13557309514) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3375457) (lf 1107970178647539732) (lf 3375457) (lf 3375457)))) (node (node (node (lf 25840603766799) (lf 954852740864573456) (lf 1126035154961088534) (lf 25840603766799)) (node (lf 33538661720085) (lf 8043492068447412797464) (lf 33538661720085) (lf 33538661720085)) (node (lf 65426915254355) (lf 8043699252721969889338) (lf 65426915254355) (lf 65426915254355)) (node (lf 139105067163867) (lf 891787497707831304) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 118757994471560) (lf 1134996726899245086) (lf 9076843009546522525732) (lf 118757994471560)) (node (lf 1548349) (lf 8043564128240474112028) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 725164211529007112) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 1107960283043577864) (lf 3244301) (lf 3244301))) (node (node (lf 122608365592731) (lf 1080962877555081268) (lf 8707773038774536716358) (lf 122608365592731)) (node (lf 1745101) (lf 7896125284738862252062) (lf 1745101) (lf 1745101)) (node (lf 15906726091) (lf 1318934) (lf 15906726091) (lf 15906726091)) (node (lf 3277107) (lf 8560027918612425900046) (lf 3277107) (lf 3277107))) (node (node (lf 8560118009301034107016) (lf 136350381621368) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912724082829) (lf 9298140892434703007788) (lf 114912724082829) (lf 114912724082829)) (node (lf 1675407238955171892) (lf 17248977012) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3342697) (lf 13556596756) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1188972293469110281) (lf 3277175) (lf 1108013059601661972) (lf 1188972293469110281)) (node (lf 34637770711055) (lf 6715326490739862650896) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300615) (lf 9150512897748741242926) (lf 114912858300615) (lf 114912858300615)) (node (lf 1684415537923153974) (lf 1157562556744679498) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 927837191354310794) (lf 837759151089598488) (lf 137449289236506) (lf 927837191354310794)) (node (lf 93696104730989123407757334) (lf 7896026202248525037592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 9150666036628746534988) (lf 1777753) (lf 1777753)) (node (lf 139105067180221) (lf 9076491713382424199176) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 120407194837147) (lf 92369916510248) (lf 1044926380397887526) (lf 120407194837147)) (node (lf 16980091037) (lf 954848891365916700) (lf 16980091037) (lf 16980091037)) (node (lf 1004422578034032798) (lf 1157516373094875148) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3375385) (lf 9076536751577721241612) (lf 3375385) (lf 3375385))) (node (node (lf 1315079681447624741) (lf 981886979388497978) (lf 9076897073632771997770) (lf 1315079681447624741)) (node (lf 1908953) (lf 6641602578033813061672) (lf 1908953) (lf 1908953)) (node (lf 132507057627309) (lf 1157562553523453978) (lf 132507057627309) (lf 132507057627309)) (node (lf 3227975) (lf 9076689875064563744782) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13624270987) (lf 3441021) (lf 1107975676205760534) (lf 13624270987)) (node (lf 3288703017) (lf 819734305474789392) (lf 3288703017) (lf 3288703017)) (node (lf 5436448785) (lf 819754096684089396) (lf 5436448785) (lf 5436448785)) (node (lf 66528306077753) (lf 1157562558757945448) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7674566190327676371080) (lf 783715955829489692) (lf 747687703600218148) (lf 7674566190327676371080)) (node (lf 8120639541) (lf 9298275989428408090648) (lf 8120639541) (lf 8120639541)) (node (lf 16711884953) (lf 9298239993616737894484) (lf 16711884953) (lf 16711884953)) (node (lf 1056895) (lf 108860778528776) (lf 1056895) (lf 1056895))) (node (node (lf 1286173) (lf 1135001675037114412) (lf 127556905664586) (lf 1286173)) (node (lf 12819292319) (lf 6862963501421172195358) (lf 12819292319) (lf 12819292319)) (node (lf 2105553) (lf 891801246435426318) (lf 2105553) (lf 2105553)) (node (lf 3408159) (lf 909804096046317580) (lf 3408159) (lf 3408159))) (node (node (lf 95668787273890) (lf 981897979403911246) (lf 95668787273890) (lf 95668787273890)) (node (lf 99739700883462732043010058) (lf 6641611587432091074604) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438094895) (lf 141298384912422) (lf 69826438094895) (lf 69826438094895)) (node (lf 3277139) (lf 91262015422484) (lf 3277139) (lf 3277139)))) (node (node (node (lf 95118293082253) (lf 734173610343907344) (lf 16509747222) (lf 95118293082253)) (node (lf 8855234388183685070992) (lf 7526974227183351070744) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1744981) (lf 9150512902146787754038) (lf 1744981) (lf 1744981)) (node (lf 9445854497302006923448) (lf 6051171642093026263048) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 47832447049751) (lf 819744752982736926) (lf 891802893555384356) (lf 47832447049751)) (node (lf 8254890043) (lf 711654511487467548) (lf 8254890043) (lf 8254890043)) (node (lf 137453853434058) (lf 1117024657439916144) (lf 137453853434058) (lf 137453853434058)) (node (lf 3326211) (lf 909801898902110216) (lf 3326211) (lf 3326211))) (node (node (lf 52228882915351) (lf 1116988373153112110) (lf 137454523727976) (lf 52228882915351)) (node (lf 1548449) (lf 8855256897381701435422) (lf 1548449) (lf 1548449)) (node (lf 136905372803241) (lf 141302814277652) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326247) (lf 1098956382188765198) (lf 3326247) (lf 3326247))) (node (node (lf 101716168335525) (lf 117658683949142) (lf 101716168335525) (lf 101716168335525)) (node (lf 1053962173398212746) (lf 8855256905078282829868) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1153054011328954544) (lf 1318994) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3490145) (lf 891802890870751252) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9961448981879765196810) (lf 1080953530431176720) (lf 9076536759274302636058) (lf 9961448981879765196810)) (node (lf 134702859460773) (lf 6715371531134182948888) (lf 134702859460773) (lf 134702859460773)) (node (lf 65427317907539) (lf 927843786276061242) (lf 65427317907539) (lf 65427317907539)) (node (lf 1135045111048913082) (lf 1098953083653881864) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 1269787) (lf 774711499381112872) (lf 111061815083046) (lf 1269787)) (node (lf 8389107771) (lf 6863008536317934354460) (lf 8389107771) (lf 8389107771)) (node (lf 6376087639) (lf 17248092168) (lf 6376087639) (lf 6376087639)) (node (lf 3375377) (lf 639588120282644492) (lf 3375377) (lf 3375377))) (node (node (lf 999903581619609754) (lf 98966986276916) (lf 1062958370959016006) (lf 999903581619609754)) (node (lf 179225630400578) (lf 7896134291938117009438) (lf 179225630400578) (lf 179225630400578)) (node (lf 68727060930667) (lf 141302814277654) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424565) (lf 7453232281387094294542) (lf 3424565) (lf 3424565))) (node (node (lf 11068532865974057410572) (lf 5829855753602429288464) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14027432077) (lf 9298276000423524368428) (lf 14027432077) (lf 14027432077)) (node (lf 139104664576181) (lf 16778272890) (lf 139104664576181) (lf 139104664576181)) (node (lf 3244399) (lf 901140) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 92369178460297) (lf 3424633) (lf 1108019656671526932) (lf 92369178460297)) (node (lf 105015105872015) (lf 8043492064049366286352) (lf 105015105872015) (lf 105015105872015)) (node (lf 113813078204559) (lf 9150548926545760272430) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905775538359) (lf 10805428306) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 44531361898509) (lf 963859940656201752) (lf 9224263834251578359834) (lf 44531361898509)) (node (lf 1107989974287311014) (lf 819738703521300504) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120901717) (lf 1135019264740130892) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609606975676) (lf 7305649318299359805448) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 120407060603019) (lf 810742501865848876) (lf 1125991174495911974) (lf 120407060603019)) (node (lf 4228341791) (lf 9298140883638609985564) (lf 4228341791) (lf 4228341791)) (node (lf 761937) (lf 141296640081932) (lf 761937) (lf 761937)) (node (lf 3490073) (lf 9076545758776975998988) (lf 3490073) (lf 3490073))) (node (node (lf 99517413531813) (lf 1135009369000796218) (lf 1126027458379579474) (lf 99517413531813)) (node (lf 15638143113) (lf 819747499614322728) (lf 15638143113) (lf 15638143113)) (node (lf 1080994218401956012) (lf 17248321572) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3195211) (lf 9224281842053018107918) (lf 3195211) (lf 3195211)))) (node (node (node (lf 15944059559947) (lf 3359103) (lf 1044926379994693654) (lf 15944059559947)) (node (lf 7583703081) (lf 7896125277042280857616) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 918833288486420532) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955258445145505848) (lf 1126029660020228204) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1261715) (lf 918823944650850332) (lf 9076545771971115532324) (lf 1261715)) (node (lf 12416639157) (lf 6420178592157042720796) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905995) (lf 1135023662786642004) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105597) (lf 129751499767816) (lf 2105597) (lf 2105597))) (node (node (lf 33537051025421) (lf 819750800632234030) (lf 135253487173706) (lf 33537051025421)) (node (lf 499769) (lf 6715398556030482104350) (lf 499769) (lf 499769)) (node (lf 1990891) (lf 1107974028549603342) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 1044912086343893004) (lf 3522847) (lf 3522847))) (node (node (lf 26940786663461) (lf 1117005965339246659) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 6715425585324827770924) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 91270270533670) (lf 1974385) (lf 1974385)) (node (lf 3424597) (lf 134148203397140) (lf 3424597) (lf 3424597)))) (node (node (node (lf 774704907479523466) (lf 783715955024183312) (lf 111056177938454) (lf 774704907479523466)) (node (lf 20535787574) (lf 6198817661073102192664) (lf 20535787574) (lf 20535787574)) (node (lf 64327403610133) (lf 9150548930943806783542) (lf 64327403610133) (lf 64327403610133)) (node (lf 69827377979483) (lf 7453124191697502322696) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1252047979033116695) (lf 954852741804097566) (lf 909817292064899108) (lf 1252047979033116695)) (node (lf 138001394393243) (lf 6641602571436743295004) (lf 138001394393243) (lf 138001394393243)) (node (lf 137453651968154) (lf 10805583892) (lf 137453651968154) (lf 137453651968154)) (node (lf 3482023) (lf 74774173335560) (lf 3482023) (lf 3482023))) (node (node (lf 34636696838159) (lf 95665967882286) (lf 137454792163436) (lf 34636696838159)) (node (lf 2105529) (lf 7527109338470707314718) (lf 2105529) (lf 2105529)) (node (lf 1925227) (lf 134151224066068) (lf 1925227) (lf 1925227)) (node (lf 3522857) (lf 1044913185855029262) (lf 3522857) (lf 3522857))) (node (node (lf 128105521160357) (lf 119857707204698) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551710733) (lf 837764097147093036) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846348531) (lf 15570313320) (lf 16846348531) (lf 16846348531)) (node (lf 3195235) (lf 1107975676205760532) (lf 3195235) (lf 3195235)))) (node (node (node (lf 113809185431691) (lf 1134996725959720976) (lf 7453232287984164061210) (lf 113809185431691)) (node (lf 134152768102564) (lf 7527046284777389129752) (lf 134152768102564) (lf 134152768102564)) (node (lf 65426781003799) (lf 8855419042361449857082) (lf 65426781003799) (lf 65426781003799)) (node (lf 1130536563082215610) (lf 747672307484508168) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 32437539397643) (lf 819747502097350696) (lf 11140972582) (lf 32437539397643)) (node (lf 4094009373) (lf 7527109337371195686940) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 141296371646472) (lf 6376054863) (lf 6376054863)) (node (lf 3490065) (lf 1098955282677137420) (lf 3490065) (lf 3490065))) (node (node (lf 270367) (lf 927841589735833654) (lf 1107994367904038982) (lf 270367)) (node (lf 14362984647) (lf 8043744273325080887326) (lf 14362984647) (lf 14362984647)) (node (lf 62129722466349) (lf 137449758998550) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473723) (lf 9076545759876487626766) (lf 3473723) (lf 3473723))) (node (node (lf 130304007577741) (lf 7600743184681767469072) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 9150395804158429397038) (lf 1695823) (lf 1695823)) (node (lf 136905641074869) (lf 108862456348742) (lf 136905641074869) (lf 136905641074869)) (node (lf 3408241) (lf 108857154650132) (lf 3408241) (lf 3408241)))))))
set_option maxRecDepth 524288 in
private def p36831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x84c0cf855c8eb71b046358c5b093e1afc63685e30d6a190441186df0eb6207c36e86fb0d86319c97b857b18a615f45ed8da906c60d6497d922104260e6c0c98e2f03a6182c0cf8b9ea44300f402d8a37030a488297bcda925ed4bf615d82bd173e007454f52fb847e09045cf801b146d4be66d486c318ce1afc636836f18a615ec97bcd03073638aa974c241244310e40554da99b521b0463586c30d7e166c9749220a5eb090421c85d0a5a70bf434852218d861afc6d4859b0b3a0d941ac922125a64bce57e805d029d4b4e96985750d8231ac35f8c6d0d6a14cc1b2835f25de4bc615d82bd173e2a7c00e80f4a4431b0463586bf18da14cc2f085e324414bbe18184f30c821a44976c81d25d720d441952e9893e0dbc62d52e7a5c628dc00792e581ea2a7a971c53706ca0d8c02d80bca5c34b5c61b52dd80d2089a969c6c31b521afc969859b06de4b2e35f8c6d0d824b2c63552d7833e0a0a390c6e30e414b4e36186bf1b52166c2ce8c670d8231ac2a48b9f06be0d641b7860b033e09e26d4d2d70a7e4b4c6d44e379c6e38342618e18a5af0d7c1ac92dd25ae4b7e2f0827ca5af4b7c36186bf25ad4b7e96e853f0aea1b0463586c318ce1afc63686b506ca0d640a78afd09e60c0c34888330db61ffc6f7860306de168c629819f086a2e7c11f85490ba14b7629f86c118d61afc6368c370c0a4b6e2f28deea5b3040c3318d9698b331642838b5ca5af081496ac3fb0b4536a63608c6b0d7e31b41af8359050630dc2f28da904d23582969c6bf0d820d7c1ac82790c094b4641c86df0f560fa2967d23f10394b3641487dca597316c2f18deea5930d941ac814ea58f0dac01583b8a4671154367c0030f6e1fe436746e790521b9a3abc75724660de2962c27103394b0e2ab8658a583092c0cf81e495cf4b0417b82f315cd4b06570830116114afe93e8788a57b49ec0a352bb86a214b40bc52b9823a046400552b78062018a95ac30f256706240a552ad8a4e4ab435752b18b564abe2939243255b49c43e752ab861e4aa60c4811b029520fe41f8841106146de1ad834b236d4a9e039807114c54a962ee8544a547090c1074131895a11aa097c131000a04ba946c43d0a1a4a3429d83bf254312b41b845d98d8611242ec529f8a5a14bc1b3529d8bbe0a8294dc6c30bb14a66535806f15114a5e3c38346a51b10f4946853aa52b0efc1fe5273a4e60d1a949c19f03dd4a460c7819103c94a3e2ed8626a51b0e0c213528b851a3fa2944c03100bd4a1e2ef8624a50b126c93d52838dc61f6a940c1b3053949fe35b86bb176549f636e881ea4f7149c39588350fa149e641a8760a4ef20d43de47d78dc21f5c29350dba1b611f487347ad86021d96277858103f20fa43b287d90f5949d61558615068e490c939c78524e3210441f526f877e1362387c82b0e1d438687484c521c149b62598656a4d71ed4391c8150e4549a62b685a0a4cf156c32c52658ada167a931c24b061a067c1045261831649342998366a4bf051c139872d0eef20843bb525d8bbe151292dc19f24b30c3413d5257861a092c1b34173830e05ca92ac56d0a89297e0c3818b14bd36c66d78db106cd494e19782e2a447488c38752518aca3fd2927cd471a920d9a079c18b096a03ca926c18b01e5492e3d087b4a4930c0c92052478ea21bd640a86f4a48b11e423885268ef721043bd43e5874a0f92359c6b70a0a1aca921c6b70d65490635c84f3068e051c3c3923f906a1caa91ec6bd0b9e20b61a38803100a1e2a2c2c6b90d7a16123dcc81510591b563dc85ef0daa203a3f8c8290fe148ee3a781ac8fbf1f7c29e4cab8ea61c463fc8710982b1b0c35f8cb10b5a32aa5dcc6bf1772305291cc52d06ca0d440928176a46f48bc1bb479b8f9a1e6a36cc6d90ead48d63ab837b24671b643ce46c98d920da43ca837aa4630db491346f390561bca8ffd1ff036148be3cd87cd0ea948b63b786d124571b3c001522986da11ec913c37b08aa48963ca922390561eca3d0c8150f411b163628002a44311ac62d474b8db21d2a906c6c30d7e483290fc3f306e1114e1b68452a43b0d7c1ac827ca39f000c8e7819c8e0720a43814111804a04e4088521b851e11ec905521986da17942f1825d2412114a90bc7cd0f7148562f39212a423484429e52138a7a114c908c7e3241f1fe43db474f8a7a1d3c41587dea41b0fc42cd520b86da115412f92098f721f343b85207843206c2902c28f23e1480e0e281aea4030a3c8f0c53d23c2097a8ffc74f0d921db412f51fd818a35828fdc139019d47e68dd876ca3ef096c8fac76d23e71b243a781aea3e30a346be51ef851e097a8f6c7e30a7947ae3b591e990521d028f3d1e323cb478429e51e384d609728ded1bd0f4147863f191df8ff21dba8eec5691ba5476e30a8c30995f184c65751c7a3820ef25dcc6c30d7e471c5dc51d986b20d4417147a58f9a1e92366c3bb0f421b34365c6cb000547068e087a0a3af470c3cf51d586d614f28e3c6c30d7e15fc2c08c2a9777471c3a74bb9977615ec5dc51d38abe474629e87e50da71b543698002a39f1d0441486c480a304e402851cd805e002a8e5c37b23931e548e3c6c90d8f1b1c00151c58fbe470e4158794a3831b348dfc7e10a7946f640a87e0a37720ac3a74dfd86d20dac6fe51b98ac2379a8dbc1910441) (ReplayFast.packedGroup 6 0x38ee904825a9c3b35e41af8351054238f46d2c2910eb5327601892ba99330d7c1a8829c987f1b0435f85430c092e9e36186bf174e30fc66c4c958a7e180a0d1c18f034531ae55c86131559316e36086bf19b6184c6644c3f8afe2fea5d3c6c3174d2f968f88dc2974f15ec2c08bf4973f17948fe41f983f231ac3618c990d7e327c5cf857d17b62f925cfcc6b03f236946708c3f04d2356a588c28d0eb52a9e37187008f6f0d8c0fc8c6b0d7e327c3618c9906b2084c5f2857d1bcd1dd60078d0086eb0dd437cd1c50a7907e63608c9d0d8632640fc8ba70a92378436086c30aba07e63db803d03261afc64f86c319322c44006801b14820614120843901561be436d87610eea30fc0cf8be50afa0c040fc477596220074553801b14821b0464e86bf193e17943ba4b118d82327435f8c9f06be0d6458885e10bca09f461f4b758a6e0d941b1806700ca00bc05d4b118f6e00f40c986c1193a1afc64f85370a660d941b1835f16ea290405d802f173e2c4403284f30606067c61f82b718e2030462d4c718302497a5cfc3650f6e31ac35f8c9f0d863264299835f00ae2f942be8d0301ea356c70e8aa696eb1edc1b2835901322dd40cf806700c600c40a54b758a660d941af8c3f18b61dd63608c9d056e1afc64f82fd0d86326412081850f6e26cc35a836506be0d641a884a30eea0304588814b00622e7c36d883316ea0d1c3c486dd103e18f430692b918e20964150875a96eb1afc64f86b51c762dd408a811718e2325416c84e50d1938ee4d9831f257231c25cfc6c1193a0adc35f8c9f05fa1b0c64c8241030a26cc35a8787068e4ae40058c7102260c7c5ba47758d82327425182b70d7e327c17e86c3193210e412081850f6e00f40c986b50a5a0d941a882730eea1b6c37c87190f0e029c074834700d2057c0bd8b748f6f31ac1b18359041e1b0464e86c319321edc2a48ba71c56290463586bf193e0d941ac8be50afa34840228b9e9c5714dc1b28363003602f25cfc14f16211ede71586c10d860d941ac814f162215743db8c3f1c5631ac35f8c9f0d86326429b836506c6067c0f08be5017a2e7c5204dbd8d861b040ed855c8f6f38ac63586c1193a1afc64f86c306be0d4413085e50f6e38ec30285db0aba38f40ed8e2f1b791ede35f8c9f18d61b0c64c836306b21eda717c29f051e1d6a715c35918d60d8c3618c990d7e327c71587b78afa083c5f2476f8ede1edc12d861308a11f763ee853c9c0b009c692c53d237a0ee2635c6c1193a1b0c64c86bf0b4631ac69292630aba2e9c2a48de09a4b1afc3608c9d193e30fc6d492da98d71afc36185a3040a31ac6928def1b531b0c36086bf0c0a14fc2cd4d258d7e1b0c2d1820519c30d7c1ac827898d71b0464e86bf193e0d7c1ac85e10bca0a0c61f4c678e5620d438c48038dbe200a62dc0f5154d31661af835918a717841414c3789464bba5edc36306b2082a5cfc13703e215f402280671a412bf636186c1003a157251bc6c10c4d1d7e371875e8fff067c105475b8a6e1d6c0068533146e0e842a386c318ce30dc62984350d7e31b42bd84ef0d8231ac35a835f06b22bf401e83e90f521eac36d86df0ffe20e42e88341047608fc3488bdb173e17842f292e0946f36a43618c670d7e31b461b8c530af6338421a84ef0eb600343608c6b131a1ad41b1835f06a20e147158549173e07b40dd8afd007a0fa469287a90db61be43e8852718b228dc12092dd014d316629b836506c602ec042808118b12bf661b8c530eb6003429b836506c602f457e8a36986f0dbc3618c67186e2e7c3ad800d0d7e31b4299836506be316c2be92e717b5316e35f8c6d0d8231ac62d85e30d86319c61b8b9f0a9236a47158e051c7530de3ad800d1b5214cc1b2835f186e356c07a8a9f1c3b03846bc4e059b521b0435f85330a5a180c2ed8e3d1c3a0e14702848b08f63182692c75b001a1b04635853306ca0d7c25192e4986f1b0c63386bf18da15f45ed92210eb600343608c6b0d6a14cc1b2835f06b20dbc62d85e3093e13ac61b85470c82207436d87bd08ce03d454f80c325e530de35f8c6d06de316c3608c6b0bc61b0c633875b001a15f45ed836306be07bc0cf860b1c5e1704720475b9b521b0463586c318ce1afc636836306be1d6c2a38549173e349468181ef0afa15ec5ed8c53033e0dbc61b860b0bca341a692c6c318ce1b04635875b0a922e7c35f8c6d25f6007400d8a9f146e060c21c8d2518a613bc2bd8afd007a02ac37c86db0f520fa257ec6c318ce1afc636857b1b5234840238afc9a4b1b0c63386c118d61d6c2a48b9f003628dc00e8a9f25fa4bec971836f1a4a4b2c5ed804515fb4b2457e52cb8d86319c3608c6b0a922e7c6d486bf06c60d6410992cb033e182a692c6bf18da1b046358c5b0bc636a43618c6706c60d646908d250afa182c5ed819f04254b8e3618c6708721b0463584a303061afc636803d01561be437d86fd0db61b7436f872b0ec21c6c3c587d501d64b8c57e805d17b615f418081f6a5c71afc63686b50a5a0d941a884f30606149c0a2834702c603dc0bb8b5c8eb7488497c875aa4431b04635853306ca0d7c978405580aa002a3adc6c118d6316c24f86bf18da178c3618c6725ee15ec629857d17b636a435a836306b2190440f86dd0df61d6c68092e31a0e28dc120860b2442)) (q (ReplayFast.packedGroup 6 0x13dc66680390ec232b436186e4995b1b0c299852d06ca0d7c91c80f117222ad40698cc3070e12325d8c2e90d8613dc66680390ec207d44f4853706ca0d8c1af835906a202f49308a47156a2ec491c8b9101a2034c3ad8cc30542188c2a2856f07960f141078cad012207e45d380711a752ec636182e900721b964f4800a89ef1b0c37284f7198614cc29684f9195a0d441b284fd172205ec20f848c8dcb1afc3618cd91762322433186e497632ec48f8528f841216728f8c35906a20b92372c2e901ee0e8c35f86c319b20c0c27986c119ae1ad41af8359099a1f14372883125e21a325d8c4b90ec21afc36185330a5a0d941af83510ae219d42ef82a1091e1d6c66180d518a50ba63b086c30d7e14b41b2835f06a205dc5c882e9199a03f49738ab501a21d6c5d88d970ae24a7433a4bb18d7e1b0c66c835906a2196c33192f285d31b0c299836506be314c36183510a5a1d841b2817717221afc29980d301a2330c3ad82e909b6123c2b886230ced0ba61748bb098b32ec4629c0f115692ec636183510a5a1d841b28177172227a429980d301a2330c3ad848f0c4615123dec30309e61a343b2d2ed0c790ba61ac83510ae20ba23b0c6bf0d86336418184f30d82335c35a835f06b21d8436d88330eca1ef42ba92cb0d22314c62547bd83ea346c3de86c303ea0d641b1876504262fd40f98d9e8f7b1b0c3b287610db620cc35f8cd9060613cc3608cd70d6a4b2c3488c5918951d963b086db10661afc3618cd9060613cc3608cd70d6a0d7c1ac87650aea4b2c34892df18951d963b287610db61ef435f86c319b213cc0fa89e90d82335c1b1835917620dbc65c85e3093e119c0618ab5003a083c0d04bb183f207d41b18359146e2ec46904a3783ea1b0c1b18359009628da5d8c20f174d2e7e2ba853706c60d6401c820f07fa2e9c0fc4a37841e2fd23b2c6c30d7e33643b086db146e1b0466b85e50eca312a588c36f19711d963618765197214dc1b1836503ea02f452387a90d7e3364279853306be03d455a836f03f2011c21b8b1107d128de36187610db61d9465c853706c60d940fa80bd148e20cc39586bf19b20c0c27986b50a660d7c3488a3701ea2ad40608c4b06de07e40238b11974e33ac0cf800f176128de361853706c60d940fa80bd148e1afc66c84f303024b4c02387b68ecb1b0c3de86bf19b213cc3608cd70bc6127c23386c30a660d941af80c301ea2ad23b0c6bf0d863364181818103ea1b0466b853706ca0d8c38c881d0ec2312c9738ab509460af407580e9001a030c05e8cb9148e003c5d88a370326067c5fa804504720dbc0fc84370ec928de35a836306be0d6414181ef0bc2151c32047b786de1eda3b0c36506be1b0c3608cd70e321d849728ab48ec30adc0c084a3018203a20fac6bf0d8633643608cd7007a4b9c55a818309460af40fa8c4b0ec24bf43b086c316222e449738ab5030627a41b28359029603dc01892b9146e002c644883102360c7c3728ccd0e6a13f40b24a378d7e1b0c66c86c119ae07d462585e505fa27a435a80312572002c644811b199a1394331868c8ec31afc36186c103ea2c445c892e7156a0d7c1a880d301a2330c3ad82a10c4618145cf46dd830613cc06092d283eb1b0c36081f50aba0d7c1ac827d146e1b0c4f481f50a6e14cc8f883a103722c445c886c119ae4b9c55a82bd0946060c35f8cd90d6a0d7c1a885e1054218342ed86250c7a180c1be881f06de32b436e81f90a0e10bc3e98760a3e307d4973801f015a07d43618a3713d20d8c1a88227036d1e1e0c191f083eb1b0c5888b9125ce2ad41af835904f209f40c9819f17ea07d43ad80d10f0e30b6360928e8f0f1b043618cd70a6614b497b8d7c83eb1afc3618cd906022c445c88a370d82335c9738ab5057a060c01e86b5036630b4194822f068e07d43c352ff8062002a38dc8210e354b3e29b836506c6021405d4b1186be0d4458882a10d8627a4296836506a205ec8e686c306a214b41b2817701ee18343608cd725ce2ad415e84a3030600f435f8cd90d6a044c5918b9f09e60c0c2f08145259e18f2588c6c325ce2ad43608b110c4e176c5cfc6bf0d8633643608cd70a660d7c1ac827d08d62e7a588cb110eb54bf659184f301824b4c63380e88f131e241a34d079a0e03846b04b118d821b0c66b85330a5a2c4497bc613091e330a64ec365005e3272588c6c325ce2ad4299852d1afa123c97e411386ca0d64089814a946f1b0c9738ab506be0d646b98b1104fa1b0c299852d06be0d4497b829d0eb603546618a37091d2c4636186c10d7e312c97f86bf0d8633643608cd70bca2c4297fc60525ef1b0c299852d06be0d442ed82a5091e4bda97ec0d519852e7e65c8b9f18954afe95f83468ec313bc29341f58db61d840fa52fb830603b405592f98e36208437d52f7998603543ad52f385d232223bcc8410ef14bc62f085e504fa312a973c36506be4b9629980f0a5c7060407e84fd24f749ec0a252e1904a4b763ec871ea5b700dc00552d38606051a965c5e525a52c466e0835f06a235ec14e8b10a5931b0c36086bf0c0614fc2ce529386c60d7c94947758a921dd292fc52724431c6c41087d28dbf1b7c37e51fd90821cd28f8c0ed18ce051a8dec76d102720ac4094e4183b2068a71ec6c10d7e176c31286270c0a11b4142826108a2) (q (ReplayFast.packedGroup 6 0xf0c24d863c8fc70d941af807d06b20d8c1048533031e03c40a782e90eea29740c086bf157613cc18180f7041e15d42f086b50d2220ec3708731028a14dc1a882a1144e176c0068545017a1644502804703f10ba636086bf06be0d446ba836d0fc60d641b18209031e083c1428c2d240a35ac0dc926305d236a23bac35906c61dd41b2814f041e15d42f081f50d821afc35a85330a5a0384513875b185a03542478cc9198e2c6433980c10a9231049318baa944f0d641b18209031e083c36086bf06be0d4415085db0c06151422b856f070e33ec67f836b1c791dd636086bf06be0d446a08d5506da1dd43f1c75b0542176c71e84570c051dd61428291185a35923b7c4f306061a440a1876190761cfe3ec87308ce70af461b43c98bb615121e1c6c118d50ba636086bf06de182a044c1f50d7e14cc296836506be0d442478e1d01e20a842bd875b18b6332455d808781aa35f203ed1d900f901fe03f8b211616042456b407f944e2db407e8c8480fb14b403e84db00fa1afc29685dd0cee15c426c407d80fa1afc2ee867880fb0d641b2814d0a6e0d8c1a8807f010e321403e80b9257628ec5b680fd1a6201bc113876e80fb021c642835906ca053403f807d0112365c1748d8b09863632174c6c10d7e107c1e883d70a7e022e1b7860281133214296836506a203f40bb8b6c810f361c16d8df880ff1afc5938b211616198c6fc407d8bc20d941b1835906a20ba40a683c3006e01f410782e30ec219cc044808b0ede021c03f8b2116162b5c0848d8680ff0d641b1820f06a20b8c3b08673079201fa045c35906a20b8c1b2814d03ea022c3ba8c770b5e348c39f8d948eeb0d641b2814d06a20b8c04581f51b0e040c65485af1a461cfe09c8d5c811707d435f8b2716262c8458585af0ee902261ac835105c600dc3b0867300d21afc044808b0ede1cfc5938ad716422c2c33181091b2d19ce35f86728ec314b426c473f86b20d4417185750792060435f86b5191e32145b684f306061a4427e832901fa20f40b386e38dc61cfa1e4ca271b0d01fe6428b6d01fa362c6c684c31b2d01f61e1835906ca0ba40a686c30d821afc03e853f0c0601fc1e3c36f0b4501fe01b853706ca0d8c1fe8761070e02f203ec03706b20d940a68537078e0ff40fc8761174e28dc03f807d15e207d471c85af16250f1e36186bf0b390f0e1ac836505d2053436186bf0a6e0d8c1a880b90fc600ec3b083c707860f241138a470b3a379a523c35906ca05340fa86bf148e2c9c2be8ae8948f0d9495d853706c602e40fa86bf148e15f45268c33196201140398d0e948f07d45f38bbd167a2fc42d780fd1b291d8636186bf03f2168c5d38760946f364c69081391ab520b641685d0946b07d43608c8d0a922e92513c10301f62e323f1c2e906c60d6401d820f0f6f15bc906476f8ede2bc23bac6631c911dbe35f8c3318524b6460942e9800e07d436186c10d7e14dc296836506c60d641a88b9f007200d405c814f05d207e421a87611b52168c931859b0a7e15b4214822705ca15740db8c990eb6189c3b7818504821dd40238d17051e34a23bac1f50d821afc5928b2716162b745898af105620bdc18d85490b5e48f23b7c1f50d82292c5138a350a9206a46dd476186c60d64690820f0e56284c0258a308e57011c0248ae885d30d9401c853706c600d405c8b9f01ee0dbc17446d19b760a3c71942e98a6e0ff41ac8365029e178436086bf0a6614b41af83510c164b243019263070e0e142ee80f509ae0b9417486d119b632f45258bb3157213cc18184a10186003c15c84f68da30d941af853301ea07d435f86b50ec2128c15e86d1149a1cac513476183ea1afc35a8aa914f62aec24f82bb0e57152497746d183ea1afc3ba8baf17522ed45d28663018635a2174c1f50d822c9456e8a130eea29720fac6c306ca0d640fa82e9029e2c8a339c56d0cf50ba60fa86c30a6e0d941b1835f06b20d443b08673017a49845238ab505d207e40238ceb01c23452174c6c10d86335c35f8cd905d2178c58842e985d21b0c1b1835106b20d7c3b0867324c2341c55a42e98a6e07d417483fd0aea1b043618cd706c60d441ac835f0ec219cc9308ab5057a128c1b280bd148e1afc66c830309e6060435a85330a5a178434888330db61f4440e863d0c1a123c661847f0902347c67f80a30a4d19ce36181f5001a2ec465c87b703021afc3618cd909e60c0c33986d1028a07d41b1835900962fd410786c30d7e3364279830325ce2ad43608cd709460af439585e10ec21ad41af83510aea1a4441986db103a18f430682a11b491cae35f86c319b213cc181800d0ce64b9c55a86c119ae128c15e84f70182487462546d18d8600349738ab50d7e336427983030ce61b0466b84a3057a13dc0608c4b06be0d6496f87310dc220ec39586db103a1b0c0068bb125ce2ad435f8cd909e60c0c33986c119ae128c15e84f7018207d44f586b50c7a1a3434885630a7a1f8c3688a370ede347a51bc1f505d214dc2ba83fd146e07e227bc18109ed19ce17486c30a6614b41b2835f06a203dc0bb8b9101f603f46448ccd09ba19cc62c4bb185d21b0c296836506a22ec407b8177172203f426c8ccc97631b043618cd70d7e336418184f30a660d941af8c530dcb127c0c082bd018613de0768c6702850ba65d882e90d86) (ReplayFast.packedGroup 6 0x158c89c4c3f8ac2457a610c36908f63082115c21921e90896112834d045530de2b485611c1d2aee2b38aba86cb0da41b24c33a3861d0a610c4c3244d2ed6206922896332ed43608b18983f159c2b58e12878f1afc1e34c0b8d4a07d25fdc5630ace38e25fcc6bf09aa177c33a4bf5a3861db25f7c48d0c552f962f48cc486ef47241bb4bbd89060dea592cb251b892ed63608bb5195e1d6a5dac60f0c2a315a5d9c6310c312ec61b4837b175f18643cc88178ff2205a417c7f9105d2c6658c8ca69757376423d8dca8f2b20ac3ca8ba986d20dda3a0c53d259a1d025d3c6c103ea33442a48bae95732ae455a86bf0eb62ae43308c62974b1a9403f4b9f8d861afc0fa8ccb0cc231fa5cac56123d92e461b4923503612dd635f8ca5194e197c6504b2786d248dc0d847f7902a1fda592c28d1b012c8e33091fe8ed3086c39e87d90ed12c6662a861119452bf657e8d6b05222f92589c6a515b92c461b491ca9617484422a4afd851e2f92578c74f035d2b766f9836306a20d7c1ac8e2f1b612aee35285bc946f1b0451b8abb0c22183c6034abb8d8228dc3ad861318411b461af8351053e1b443ad47e78fce14f255cc6bf0eb6313c32f8c50956b199c331808895532f743308bee94f716dc2d781f48fc31f848ea4a4d8a7a47141bb4a4b87f6166a523c18101860ae40764a418bea151251dc24d017128de60591db183d289e2268255017527ce18b86a09067110c29d45cf8d7a173a40fc18b02f5206e22580b88fc7180434f47758d7e0b2c2fe8654829f06240a7476f849a083a3b2c3030d1d1d5e2ef92548e6b0b0c33947318a560ff2395c4a70a2210f429d471f893a034c0744701830a011c27881468dff060417f8045028d1bf602e831325451b8615e84a30a4e488407446db80660f42339c4ab01e10f1e2ef867686cb1d5c0d7408981121afc1b2853306be0d64078867304fa11ac1e38aba8ce702246b086bf0d82336c299835f06b209f462685e708d632fa1f2c3f3006601821e3ccbf018a31321e1c0c309da1e1a0f0c80702971f6437f40f5848210e405340898112151c2f086bf0d82336c36186b506ca0d6407a83c3029e2c9c1e38abb057a128c320881f10421bec400814b1c5615720a5c181001a151c0fa86bf0d6a0d8c1ac8a4d003e090421c92f503c2052c05543c781122bf407a43c3811203d435f83c315fa2aea1e1c03d01ea003404485470bc21afc3608cdb03ea1ad40c182bd0946190440f88210df60f0c9748a4c87871b0407a80890d86006c2ae414b808a15d41098bfa81eb02241c286bf06ca0d7c29980f5157614cc296848d0d82052c2ed862482971afc1af8351078d022635f86c119b60d941af85330ce603d455d84a3057a0d64044814f007a052c01885e113e607d435a85370742002c089811b172a334c1e1860d0bb618f43018625103a0dbc1be8835193e32c43d4843509c60f92339c35906ca02240a7814b006203dc2f086bf0d82336c4f986b50a6614b41af800b2572044c08d8c8f172a334c07883c3063e05fc27e8abb0c1a0af4251863d1036210439a816501a60e1c37044819c0235dc23e8e1881131afc0448c4d164e1b0466d81f506ca14dc299835f090203d41d08abb00fa19cc5ba9293176a15246ab8d0101c235da339c6c10d7e14b41b783f3197e180c06185dd1aaa35a46a884d70986334a240c6bf0d82336c24082bb057a2ed400e8aba89030e1c00685e10d7e1b0466d81f50d6a14cc29686db1576128c3958549176a006c526824108721c7c31e860d091633242408c9f06de32fc0618d550ce63532240c18109e2011c05587010dfa1e4440287db0e3a149c24080ea8e3f07d421c82410d7e1b0466d84a30302207c41288210fb21bec38f80ab01da011c0618c9f06de32fa395c6bf0d82336c36d8abb09460e1c00681810bc207d435a85330a5a355c70c86410186207c4128cbf10421f641b787d30e3e327c075843509e24914370c48d19911b6e1c3800d0302178435f86c119b607d435a8019003a29345da82410872152470c8e010ce638cc31d85db103e180c410836f0df6327c02380aa8ce71afc299852d0c1a11ec2458cc881131b0435f82610c0a176c305836f193e36a404443c785421b6c63643c38d7e1b0466d85330a5a0d7c1a8848f054233243ad861301ae35f2174c4f325a61d84348408786be0d640c78279187d01f617486c10d7e0d7c1a8807d0eb6021c15085db0115021e1b2835f0a6603c41ac814f0d861afc29b836303f2168c5d38d5b1af234843958387017a340c0708a0480fb0a14616836506be14cc0788359029e0ba42f081f50d8214b424783c30db60f1c2be807d164a021c58c43c78d822fe45f680878c26021a03ec285185a14cc296848f0bc20ba41ac8365029e0d7c07883c30db6060c03e80f70d861b0435f86b50ce61dbc66380c301aa32f41e38d788db71afc62d8087199119ce25182af030607d435a876f09e60c0c33980c30d221524419883b0db61b8440e87310c7a05143098bed19662eac022804b1c560dbc52043c383ea1b0435f86b5150e297455c8abb155a0f0c18084f3056215f424d87650d210ba62f086c10d7e1ad4299852d06ca0d8c1af8359041e15d40a782e901e21dd452e8ab9157613cc181869110661b6c40e87e30eb630b4158848f155a)))) (q (q (ReplayFast.packedGroup 6 0x2bf46068b23146f123c51b4b2395fa39345918dc295332a640698b56809f008c02752d98c464b2264cc02319312ff62f28bfca5a737e43528df2a59b169429e4add9be637843528dbd15b94b2e9048452a433198490c52c986be0d4415052c3833247ce8f98742a5832eec0d7479f8f2a1e7a58ccb191be54a3e3db8dd29bfb1edc6fe8dd294971b0c35f854114964a3a6fecdfd1bd54af62ed846a9bfb37f42038dcaa51f1b0c35f836306b2063c2a0928ea57707640db4dfd8f6e15a46fe8a4d1b954a9e2b68c66a54715bc01983f507a51a9e2b783d28c6f090421c830309e6060441d88070d1e1a442e685d10c6e1a9c1a3529d858a195a94cc313041d4a4e12485d4a5070894113824503714a0600e82cd249949d62e08d950b0d49ce161829ea4db025c04882470179499e90b8454a4c711ec1bd4bf597ea096a930c2bf054133ee23f8cfaa4b71a349759296a4af11fc2285249850a06e2922c28f035d490619982e2a4730a148f05237852a06ba91ac1f11a3d489e171867ea4430d541ad827ca43b092c107520d8522097a902c30d04860d9a8ffc6310aa147c62ee86010cf9476e147825aa3b3111494d51d7870e07b28eac4b101e1471612785d4a05b09840d14e49851e362e0d781bd1b1538f640b87529b17362c0d14e3b88f60de2719c1db036d38be93986b09c57329c62d4e1d88da0dfa709c5d904a6093c0d041df83be09d613a81a29c1f111c51d4cdb88fe336a700c3d906e1371633f867506161a8a6ddc3110d4536a616286549b4b369403042a788122ea2151c2a706960a8a6d2c3130415365e0e481ae9b2b1fc43ee40af815e017a6c9c2d5025d36363cd837a9b17098412d47e187721e843f04d87888a17526c0c3bd2496114a6bec5c10a9d35e609681890a7535de22e84509ad70a446904d6588ae114a6b0c2f10f1d19ee15e878e8cf319ec29f86789ab7070c0cc4d57880e0dea6a8c70f01bd353639e83468f031cf43c04d418f5e1f4269dc3d91a63115c1b84d23897211523bec77d252d3486135825a9a3f06f40d04d15850a06f40dc4d0f8c6217b2636cc6d0a79341e20483b923ae0dea681c37108ae34061bc8cffa44a114267dc0e119d70374388922a99b70a446504cd98da61dc412d4cd785820a82170c2df05c1334e13a81d70345334612d80c508a13336136825a9997111c05d42e185c20d9a664c4b9025d331e18b814e998707540db404f8136013a65fc409162132e6130825c9967115c658c2610c0d32be23d847f205932b60e68198995306f40cb4ca788da0ffc1bf4ca5a42e1d22651c3150d45323e1348c8e994311741368c9f9c76114264cc09b0d961bbc0274c8f84b632368f5819c991306f410a81b6990b1f7c409861898ef0c1c1074c718fae2122636d21708a131ae8e1837898cf063c9524c6387be0ee262dc4c508a931662e68c5790061f42523c019017521061939274906b060495e47bd8d721ef2370c1830dc10ba60c082e890570bec63848298d724bba410c36d1c79205627392e2901b060492043c389420f0a372c4ed0dc9202e9539298900b060492447f98942291a38fc1830e3d1d9635c87648fe71aec96547eb83024b4a3ecc6c125851f3616392568f930b0494047918d82499a320c6bb0c8118fe35d863e8c771aec31d4145830205120a1c1810285051e0c081468d5f1adc35746b18d6e1ac2355c6b70d551ab635b86ac8c7b1aec31e468b8d721a2a1bcc36906f102ae0c280aa814f061405345cb8d7a172a2e8c6bd0ba103b60c180ec81d3060c07440e78306039a075c18301d51a3635c868c8d231ae434846898d721a22347c6b90d1d0ee61b583b887770dac1dd43b786d60eda1dac36b07690ef61b583bc8b9b1af42e647338f221cca3c1c7d90f911cf63ec873c80071e0c00147738f061dca38ac7830e291c2e3c1870a8e4f1f3439347138f9a1c4a384c7cd0e111bc63e686f08ddb1f3437647af900a1eba3d5c8050f551d9e40287668ec720143b147c390421f0a3dfc8210f7d1f1e41a87c68f5320d43d4477d906a1df23e2c8410f891fa63fc880c8e4b1fe439247078ff21c1a3f2c8150fe51bbe40a86ee8fb720ac3f546e990561ba23eac82910151f4e41487e88a7b1f9429e45278fb6149a3e8c7d50a4d1f3e3e985268f1b1f44293478b8f9e149a1a3c78d068d1b5e3c5834680071b5c001445186da114222ac36d08a905960bf816482cf05fc0b340a9830a02a21bdc36906f505a60bf8168987f159c61f4bf98ae22fe240fc513103d1f8e35f87e298ab1b0493649f38d7e27ca51dc18d1475206e0c6881a8ce7062c33940f5830a03d2629c6bd25e9314616392c0989b0b1c92d4c1594f6305205ec18d017902de0c680b6816b063405a40bb831a02ea05cc18d017105260c48148829b06240a6417b830e05ea0bbc18702ed175e36185d68bab1b0c2ea45d38d86174a077c18b01dd03c60c580f0836f06440db46a38d7e1a8a32cc6c10cb106e60c881b8837706440dd41b5832206d232bc6c10cad195636086548ca71b0432946518d8219420d0c18f034106960c781a482eb061c0ba4179830e05e2350c6bf0d411a7e35f869e8d3b1afc34e469b8d7e1a6a513c18d144d1cd60c587348eb320843ac478f868e149c941878e8f0b1e141a34c4b868e1e443c74c418ad6) (ReplayFast.packedGroup 6 0x2243d08dd31562131465e4ab196422ac415e84a30f7932f65268a35070a07d470c85c11c41326e0de855098171f6c40985511a2a18620fccc2503f1208e15e84a30c7e173c40188229573170460547a19ba615ac6ec84c3149a374c64d84571c020dac8df87a123da483c55c83b4996f04dc38180ce99370dac9094ab987fe2ae41bf4c37846a16b421c85cf03c202a2526cdd3186e0dac6e58deb080e2932595cb2b173a034c53b4c8b8d820d7c1a8829d0c55321664180fb163d30060148c0098931bcc03c4c4797c6325a622cbd10afe3122621c6831bcd2f8e36086bf193615f45f14c3780fa159461b8e38986300b41de4c2da3820ed2615d27d0f9d30a68f68c27a3be096a60cd2a9001525e604486c30d7e25e460c4c2583ea15ec0444c238b8224c260fc037012d307623f8b0a982f47a40ce4c0996c62d4406a8a6696db197c5b64bad80660fcc1e947e187b2159401587e08f3f10243cf92c68227044c8e643758c1e0dd258cc29119092aee0c082ff009649ea55cc46d08a928d603e8de68f6f36542c443c7838a06b2043c1d9034101f603e86c30d7e0d8c1ac8351010e0f1c2ce859b07f608246de8222878f1edc1e38dd2892709c40cd43c7810e0e141e38dcb080e37aa1e3c6c10a7e1b0c043855d00fa0d8c1c28351044606cc31387b70a6e14b42128b190d82189c299852d0925021e6f087b71ba62aec6048bad1572305c1e380870d861afc2ce8df9146a31346f78dd90d821afc2618c1f190217946414ab9975a2aec6048c17078e021c36186bf1bde30742ce8df9156a2ae46ec8259183e313451a4c1f8d821afc6218c452432311a60ec07d06a21f2455d8c09182e0f1c5d68a351bf12eb655d8c09182e0f1c3db8bac983706442a24c178d821afc1ac835105aa0b942ef86750c4a189c25c846d050a482c6ec4c0995761edc03e86c10a5a0d8c1ac83510a7e15b4313822303660b946fc84d71469021e3db807d0d821afc1b1835906a2176c616860308ae021c2b6822303660b945d68a35104238a25d6c52d09ad021e2ed808697571b0435f85db0c06115c4108dd8974f4b2c12e4abba51e2aec6f98ba70ad237aa5d3c56d06d61b0c35f859b07b20fec68d80270fce2e8c3b984b90cf20b549068d7295772aec6fc4ba386d61b32043c0870a892dd60de902c946b2dd451a4b9f8322088a51aca35156a2e9a5bac6c30d821afc5ba8ab50cbe321c645854917452dd635f8b9f16ea15245d6866117412dd636086bf199e19846404abb8f6e01f410a8dd31be60dac2b58deb16ea2eac1bf83ff15761fdc8df4bab8a6614b42474b758cb614dc299852d1b96109420384d709162eac5ba4c05a5a637aa601ccff06f52fe61ac8351078e2fe41714c0182a601ea5ffc79b175101f63db807c97fb1d240cc4b9b843206b25abc0290da52c9648789170b5a23e2589c95d0b562542525c18f0a8916ce35f8b9f0b5a16cc6074a37a5d61e324b8cc5303c203d22d9c5ad164901f61af8351146e18345258b13050a0a7c0db8deb0d4a25c46f785b31bfa1b0c36086bf0c0a01f4670819f25a92c4e0dd8deb146e292c3068b12949716cc52585450ada37e24b8ca370c1a25c251bc5b3149615142b68df91be616cc52585450abe1b04312846d1ba628dc6ec4b23870a378253dc4c308a928de1b589e789862c2a4b8cdfd0b66292c2a2856d0abe0e143608de113ce385470b86310d4a27c44b849e78b66292c2a2856d0abe37e41b589711be525e62d58c2a92e318c43528617102e47b2368c36d19f516ce6f586bf0d8614fc2cd83f10b3a16cc6fe81b71646178462681bd037628dc8ee8385050a1b0c36885ad12e225e43ee87d313ce15346f049e78d861afc2f285e706de32da4bcc6c30d821afc4f185e513cd25c612d897123c91b4614286d104b625e48f246d181121b042f285e906de32f22d9c6bf0d8614fc2cd83f11bd616cc2ef86d10ad2307c70b46d18d7e1b0c29f859b07e22d5c6e945b38d7e1b0c29f859b07f637f41c283f1164637ac51b8a7b07b21b041af8351053e1b442d685b317362ff46da8e0d051e18c46324bfd9bd637f435f86c30a7e166c1ec8a3716460fc41c283fb0da216cc5abc36b0d7e1b0c29f859b07f637ac51b8a7b07b214f43d283b9004e346a368c35f06a20a7c53d81f50da21d6c2d48b5717373854694836b1c092d5e360863113e214f43ef87a50fb615440d48d171b6a009c1dc4b239bde37f42ed85dd1bd61b0c35f853f0b360fec969807c946f1b0c35f853f0b3a166c6fe86c1146e06dc1fd8b57011230c403e8b231bdd2d5e5ab853f1bd6150c6f792a50bb64b4a5abca37036e1b0c35f853f0b3a166c36085e1189a0dbc5ab8c2f1802179c60e4b5796ae2ff460d4b578bc617a45ff4b238bc217946268c02946f1afc361853f0b362c8c51b8dfd0a5a0fc41c284d7185238dc1c286c1186207d41b1835f0a92475c5cd4b23964628de2ef835f06a20a7c299852d146e37ca591c35f06a20a745914b258cc2309a591cdeb0d7e1b0c29f859b1bfa1b042968b230bb618ac5ab8c09164a3014615865f18460fc426b4c05964a1afc2d58c0506fa3062602c5ab0d8214b432f8c05184a305c606c3bf09ad30266bd828d1b81301632f92191aea0a346db4b578d8630242d5837d18092c8e35f85330a5a)) (q (ReplayFast.packedGroup 6 0x1f408e8de6867b3044609865f181d07e655a866117e104766f58df9023a0cf4341865f03f21b0435f808b1bdd0cf60448c051bf2047455a85630d821afc1ac83510c4e0a14172899f23c10a9660a8978823b37e4360811d0d0602246028625054a11b46fc85630a7a485c22a8dd8854b0db46ec411d86b237e436086bf06be04746f786051be62ae456e827882471dcc12e411d975637ba072c3ff1751038e2a792350b0d01560de81a280a735cc51a87a11ba61b0435f86b50a6614b41af805300aa30941ed83dd023a03946628123172605fc24780f10c1a0cf425f84a101c632ec6aa882108d5048e15286bf0d82014c072836306b201f451a80550d8633542bf8bf7041e14b41a88177193a0ee2072ca4d070e014c02a8a350a660d7c926833d19ee060c36080530d86015451a857b1ba60f741ed8c250f421ad40728123171e034425f8c650c1a4b22091c2a50d82014c3618055146a15ec1b1835900fa16045f9820f13c2048a25fc509065a4ab2152c05500a628d43d08a4d0a660d7c1c3924d1a160a9419ec6c30d821afc559857b156d058619686b0823b28d402a8c25023a185430680530d821afc1af835102c215ec1508c6882c328d402a8c25023a185430680530d861b041af83510542319208ec46d0f4205842388e29023a38920b0c7a108da0584526837f146a015461285011ba60f741ef83db00a61b0435f86b50a6e14b43eb87d110921b7c357833d065a0cac2148069014e12fc2bd8c2f010a292225fc6c30d822e3c0418a4482c3339c672811d8d824a1a02acdeb146a01542e08ab080ab058402a86bf0a5a0d641a8811c80ab07d43608055031e058403e8537097e0ff409186c300a62e3c1968509146a1e846e985330a5a0d7c07b80f11566034c660848f0c1a1abc424873d02ce102c3f041238a5a0d440bd81770246473225fc053146a1b0c36081f9192e12fc64885ab149a1b04029853306be0e1c9268aa51a0a03846ae44bf8d82014c299835f149a0e1c9268aa500aa28d43618c9717c60d8c1ac807d02c2083c0c7852d06a212fc1be8c9301a62dcc0918176854b03846b440558f4237e402a82a4897f14dc29684be80ab001c0048054854b0d7c526807d070a0d8c1c381ef06b2014c509820b0a6614b4152848f140a3522152ca4d0a6e14b41bf82a5097f473421442a5949a0dfc35f8359000a0a940dc81b7259e017c25f86792572494a152c053146a0d7c1a88c8b054a2bf436186c10d7e3194634857d17b1284e51a807d0d861b0429b836306b20ff41098c4682331424196878e80ab1b0435f835f06a2015400581910a860a744c5862715f9014e029811914260582510c7df0fb635f2509c53306be03c46e98a350aca0dac29683511bb23524502848f054237cc307861115f22a5c0618c6c940b376436085df1756189c3128def050a11b4650475ba4e21ac231ccb0f16e203ec63745c9957a2cec0818b36823b0b8c26c867882330d640b08119023a047c959411d8d7e0d6433c811d256504660b086bf097e19e42e481190015172635f85410a8619d208cc35902324aca25fc35918321afc1ac83510a82150c33b812105c50ee6091800b0d7e058e2a085430cea049c33b41618f4237e202aca350d861b041af8351001601540c88543053a189c57e89230afa261a091c6bf024a048c33c415f8aca044e1b591d080ab01f4005818f17b5014e296835101124b9c029817b02ee0154181815e80ab01f429b8a3503f20ff4034803d03ea02242be87a11ba61afc35a811300ba297402a8a130306128c0928123087203d4590867914422a9c71484bf0a4d044e49c811315d1057e03e8537146a07e41fe80f700d200f404481f50f4204dc27981450e5e1cfc36f883b01ea1a342f085e302be016c518415f8a6611ac5214055919a0154574405380fa14dc51a81f907fa00f40fa80890afa1e8435a83b900a6058c53a8a5d150e05fc18184f3028a016c397873f247e281436f883b048210e407a868d02be05841a386390f19058e02983b900fa14dc51a81f907fa00f40fa80890afa1e8435a8183057a128c0b1875b02be058456b8a13060613cc0a2873f247e0d1c2e4878c94272ba402d8a1295af374c0158a35184a15941b580711a49288627984eb06de2c5a3adc03d15ae0c0c27981450e7e20ec1b7868d0bc62df20b1c053077201f429b8a3503f20ff401e81f5011215f40b18b3d15ae016c18184f314421a160a280f50dbe1cba0b1c4a3057a060c29b807d146a07e41fe803d03ea022435a835f06a20344069875b1462016c5918241087203d437d86df24fa058c31e860d0541058e34386850dae058c3e84b2389460af429b807d146a07e41fe803d0112374c2b2836b14260c0c279814525921cb4306927d0c7a32f42f18c6c946314dc03e8a3503f20ff401e81f5011215f43d0853315d20c0c27981450e7e20ec34685e10bc611ac5f440538a6e01f451a81f907fa07d4044857d149a1b0435f805300ba016459e8a8714620344069875b17da4b641be836f0c062f9c0488be900e2178c69e43b986b203dc95983b895632c8c52643b981ee022429684d900fe0b541dc8ab10bc632f46e98a3503f213141b78cb48773374c0168a35184a159452685330a5a1834247837f07fe0ee43d191df24192ac607b852d09b2) (q (ReplayFast.packedGroup 6 0x2c0c641830316ca1424196818d14721adc29c83610baa31fc2d6824108720cf40c58aa1031a28e40c38b6502fa0d841a78223044e01a46948c4f03662e8400782b9015234f636f86d69a5303441578d4d02d134960c381890cce19841ee4d1b830e062432f83db87b62daa68bc3f3175a0f545ef827e9a1711ec6bb4d05895a07d267dc50b0919043e391810e99ef0b24258924c99cf144c0bb4ce580ba053a670c2cb0bfe196266ac24d0179333e0148002998b11a40fa4cc187e20f52648c5690056324265ec43d06fd15e696282710a7a15e42f74cbb862a090c1044cb58bbe15b433f4ca987aa10ec1eb4c9d8ada1774349867c903f207c255834b01e1325e21f85d69927040c12e4c9186d6102c8e34c8b841a2492643c3f307a131f62b88dc498eb15843ee4c618e0e1d1a5c2c3670a1a0f523d1c36d24251e0618f82dd0f02059a000c4b91bae2e146308c2d004206240c6805f03e201841fd83d9030e00046e78de31ade159404883ff076a1e8c907845508fa37241c28ddd24ea37a2630cc3d170b375c25c8c7d07fe2e14630845708a61e543d946c98d921eca630cc7d077e0dc262ec1f303312e1663a8c69004231146e44b8185aa09725bbc56124e92aae0c3818b18ba2e040688aaa955b061c0c58c61170a03445564a6b830e062c53580d516ed025604a8d3298fb31d4010818d030e0244634cc691a3131d60c6818907c931a60118d3298cb11f41468ca0988f06340c38090988b06340c38c43883e024261ecdcf005634ca617c6430c0930b668c80271b9d3096000856b18591ede34187b69833050c0b291fd0e51305638d878898271424196816698230c0c3464c0f801e33d2602c31d068d2fee916825e96fb0b1c5be4bf9840a0692108c4c708a90836106835504212fde15f81a297e7007c253844b03e92fc612084390b9d125615e84a301d64be40544491892a14a42484bef894e122a5f6c2c1048a06cc0f64be9857a18f25f3c4c708a507f610181fd023907ee0fd820102392f9620d842314891f8e18887e297c70fc42b783711496166c2cf8383070217d410181f50d3e107433683ce97bf00dc20f83d297b709245594bd98ae249725dcc03701252eae254865097271b9c0094b8f88fa11425bec2bf03712dce22580ba967b4acc02f4b3b83720cd415f8052966f19e433f85dd0d452c8e124929a96430dc41ea84ad0a1a10f40fa4b1786fe29762858a5c961f111c05e45878b82161a584c6830bdd2bf62618d8095f328dc3464ae98986114a56ec1d9156d2b5e259865895731f4c6be4ab783420c340d14ab5862206920dac1bd03692ace22485d68ec71d8c3bf4ab181c20052552c4b525012a1e2ad81ee94bb129c1524a4da53a187c2a24a49829e04ba522c38303e9290e19b851302f528d628a843d085128c612583070239284e1be8426933f06340c5899e940b360c09c8d42933f076400f497988fa48c2419c59d10430c4434f47e1887e09242eb47cd888a175a3d0c4490ba51e4628981748ec3037c1bd87158e2a1e72395c51103e91b0e199850f024e05da360c56b09920ef235fc36b238d1ad614692c08d4f0c4c9594623806e15c41ea45b39b52187c92a453b8c4236a229bc4a90cad148e28e85210a461984190925a8a670b3c3c8452da4f207da25fc4f3009616040a287610d1d120611d85cc86cf0fc43534363862a1664350435f896e0b449264359896e03c21a8c4b70cb10bb60328061049a02ea029c05324090bae0298d7885c3014c17042a580a620ca140c0530e5509fe029928c83f3014c3e641f580a614ea08ec05306cd0226175834905d901f6140835304fd014e02980890ae201f435f836306be0d641a88dd906da04746f981f9097219e416a82e300720f5c0fa8dcb083e37ac11391b923c2480414281bb1b6107d602980890ae207e425c835906a21afc33c82e300720f5c1ff82d503ea17746f78dd9023a37cc299852d06e611ec24582a50f320dea152c6c10d7e477c907825d08a2179c5f241f980fa02240fa85dd1bde37641a8835906be0d8c1b68deb237214f490b845308ba493a0fac053011215c435f835906a219d433b84d505c5047602980890ae22fe2044cdeb1bb20db46fc807d17f61f9c29e874b242e28d424082a5011207d436086bf0b8215f40fc84570c16098408e85db1bf21b0c3608add1bc2367c654855c83f30a940fa80890afa17041ac8351023a120417285db1bb237e403e836315ba082c2298bdf097207e2240cdef1bf20a94044807d18850a9603e8de71bb20db46fc807d17f648446ec8c051bf20a9432f866106da01f45fd86c108aa11b491c862a854b0a9423684811bf22ad46ec836d00fa2fec58542a5823a301424085db1bde37e455a8deb1bb20db403e8bfb0d861b0435f862b050a0a946f085c119aa1f9c29e8773242e096c2f38452854b3014360862b06a20d7c14e86c10d861574602862b023a176c2408def1bf22ad46f5835906a20b946ec836d00fa2fec02986bf06c60d7c6de81b3041609ec15285b3077e2ee425f85ad242a3352240cdeb06b20d4408e8c0505ca014c36186c10d7e0d8c64385ad0b5617046088c750446089c20f85370c4606cc63e855d090114de36085330a5a2fba25fc6c30d7e311461e43dd990a2e2a1edc0fd16110ee601186d2823b) (ReplayFast.packedGroup 6 0x586284816082bb062c07f8aa104e6320425182bd17120624581818d1472061c5b2817d06ae0d8412084391aea04f417d82ff027604fc61d8bdd25f6003c3ff8ba0827b057421c82410f1e0d1c09e814102964b7407a815301d10576120815c95f3090425182bd06062be40aec15d02b6055c1a3814b25ba31c257cc30309e610e412084a3057a1e3c293815902aa2a9c07a81390dc109ce5c480ff03162a840c4818d1472061c5b2833d0a6a2d1c13982b9056a2e8461d8d4918fe01fc21c85090a66062c55081891606061c5b2817d0bc217fc2fe8c79190a13b42508af89713061c0c48a878d6e01fa139c0ff1aea2d1c139818b15420624581818d1472061c5b2833d0a6a0d740be835706c20d1c94b878902964b74975875917122e8400787f918f22a1c3518659190a151c2aa84f30eca074c63f8193087215f40558bdd007a084a5c4c0ff1aea2d1c139818d14720cf46a48b89087231fa6bac18716ca06246b9c32d00fd2d1e0c480ff1606061c5b2835705f60c0c61d8b4719092e260c58aa103122c0c0c38b650a6a05f41a3929725ba4bac2998a8718f213b425080c30f1e055c0744a878bc217ec64284f30d1909ce0c68a39047a09045d08d4918fd03fe19e818d030e05f40c4865d04e603ec17a8a1f01fe146c290851d0942128c5bd8b890aee01fc3e18c15189608f41208b33150e2e1a60ac535030e0ae415a8b33169e17fc29947c38a6a0d740c3884b107a1abc30686550bc217ec6b94577830e0624190807e81ff061c13980fb031203fc599857700fd1c0615c823d001e0d1c60a814b0f8515de32e82b9031a061c07d8a1f047a003c17a817d0a720d8435b8321182a0d1c09c814b015610e42bb40ff830e09cc07d818d143e197419e817d03120d5c38080ff06760abc15e82b516aa2e245a78d49170e10e403f8b1f0c1a18845bf85010d5e21243eb8aa9168f17f43514b1f830e062407d807f031a287c21c82f50a6a0d740be87750cae36a45548b8b0cf2151c2f08e4b0d1a20e441d88030fae1aa45f840ff84e603ec0c380ff063a0c6c5a38b5503660d841a7822281ff09cc07d818d030e287c29c836101fe09042bb40ff84e603ec380818705ea0cf429a817d189620f407f8b4f163e2e2429985e10bfa2aa46b9c68d17152c7e13980fb030e03fc5a7865d02fa1c0417a8a87170e312c3e0883d06ae2c7c35185e10c022dec2768cde81ff05f413980fb0e020bd43c4871b0cba030407f80ec99bf030c2334b1f84e60bd407d833d030e06241ab836115522e2c3b2868d0bca15f45a787ff0b912a1e29c83610ab24a6a472c0ed0f8704e40554701830e1af435d8b871a922e2207fc18704e603ec29c836101fe1af42bbc5d5170d03fe139818701f6239432e818d143e03fc00187bb01820bd40be818918961e241a387c10e361cfc07487010c7215dc3bbc36f16f515de380818d030e14e427686ff028e00f464c83fd1a5a00dc62184631a9611f422a42738cba0d740c6818702fa06241ab8361159e284418f8577163e1a8c2f087c30bfa17ec57a8b1505e20ad406284a119be305456d8d49163609043c4871b0eee03b4139800d03262a1a60ac00f047a30540764b1d807a02aa3e1c18906c214e42bb8b1f0cba2c7415e84a30f864a6c58d8d5d9bd237742e08de28f87062458e86bb06ae1a8c2f08187159e0c7c0c68a1102fa14e41b085470c8217544138b1b0482312c17982f115ca2bd43ff855c8aef061c0c48acf063e0634508865d0a720bdc3e18b1d0aee151c6ae84a3057a1ae40c4835d02fa0d5c62588270c8217842f2827d15e915de15e86b903120634508817d0a720d8494d8b1b0482312c1a3814b25ba20f40c4833d030e15dc345868f0bc613bc58a8d5586de18e22bbc18906c214e494d8b1b107a0634508843909460af435c88c7030e2b3c19e817d0af615dc31c8d550d1a149c2f185e502b6055c3f380f501d21c2c8fd4d55831213ac6aa4d698a720d842ea4d5d8472090457291c5163535561b78b148f870bdc35c8681030e0624567831f031a284432e833d0a6a0d740be853906c219e403f8e3f0f864a6c32b86591c6a2c6c30685e10b820904356884310964bac625868d056a13ac57a8d4d8bfe2c523e1c33d03120634508839b1a12003c2ad8ada890b1f3c3e1848498f706340c38a1904822d9a583c18703122da407e8b0687b7061c0c483da94ab061c0c4818b14aa03f45334c7181ea04e40744c2b963a03ec5c44aa981f613cc5c5465d830e06240c58a6f01f6296a1bac6bb057a128c615863e867b0d5c32d86a1031a061c0c4853900fe349468d8a39067a0dd411c82411552471463f437583122c0c1ab865b0d42320c2798303030e2d94284832d0d6e05f429c836118e20d1c625884b104e490c3068d4d18fe4a6c2a383750aaa32021bac18916060d5c32d86a1190613cc32e818716ca14240c58aa1031a28e44cb86b702fa183c2518c7b0fae1904219868306ea31cc1be8e029a9b05f4625880903162a840c68a390a6a0d7421c8bf10f1e151c2518657190131c60c38b650a120cb40c58aa1031a28e435b853506ba05f415c82af057a0ad45d08c4f190230ec6a48c7f0872156c32b8ce10c1a188463c924318f612646384d498a720d842ab929a867b0d5c32d86a1030e062403f8d251a36))))) (q (q (q (ReplayFast.packedGroup 6 0x13cc0c68a39030e2d9407f85750a5e14e40cb8c7f0b2e31bc21b8047067e1b7c3d580a707ce01a4038813a867f063451c80ff027e0f740cb8c7f0b2e31bc023818b15420d741ab872f0dba30ec14182051a31065e35c818d1472062c550818716ca057407f85750a6a0d740be8af908722d4432c8d750a8e314c4038809029630942998ba0827f03e40c68a3903162a8407f85950b3231fc637804709e204fc3978147032e030461d419786ba0d5c13e413f831a28e421c824101fe15d429785390dbe1eac40180f507ce1734034840b02770e8c2148c7281f305740c38b6501f2063451c818b154203fc19f834105fe04fc17d813b06062f7461d8c830b2a31fc2c7800f032e2e842f08c4c8b1f063451c843903162a8407f85750a6a02ac97d814b0942128c4038c7916a217442a38ce0832f2f7407f858f1876063451c818b154226544cb800f17421b4c0cf8749032e15142fb8da6901b1a4421b8a368f83090421c882c8f53164c68d47218872315c629468b886e011c3c687a907cd11960c3818902ba03fc64e868b0d1203f403f84fb0d6e063450c84e714aa17840be85fb0bfa2d845a584a101860ad4232468982ba1a2c52a80ff193a17842ba818d030e05f40c48a0b158a13f403f86b70d1217ec2fe8b0115e6138425082b5018a11966b384c9098e353c232856f101a1f0493b8d110e421e3405180ec8d13061c0c48ac5065a13f40c68a0b0a6a0d741ed8d1b09ca1a24418883924e2200c357860d0cae151c6298acb8aaa2c12345c0ff193a17840ae85750a6a0d740c681870312040c0848a0700fe199c27d832115962b5417b868b106220e493888030d5e183432b854718a630ae2aa8ad09597061c0c58189149e17ec2fe8acb15822e1e0628d669637061c0c48b1b01f62e1a605cc0b1821309600782b9015604fc6254c118a6a0d742aa8656981714e41b086430bad2d460ae8b5119010f760ae818703120f725c6c3210d5d2e2629a835d06ae030c060827d08d630e25c1c0fb15e92d460c3818918552bde0ae81870312313c5a880fd15ed1b5613586d508a12db63ea85ee96d700cc1ea4b638c62302a5adc47b1a052d1e1ff86be966f09042e64ac3848210e462c467b894619ea539c6a50c3523962b7880d80660fd41ea47b78c8615723aecc25174518de2b187b68a47061c0c58a7316b603545c1433d867a198c3308b8c867b2db45b2415d830e06240978d8481ff061c0c4812f1b0a18dc0c480ff02ba04240c681870206281c6b48ad10872090435e818b149e0cf41ab85230d462b5427282f700fe19e41908e3f0af62b1c3ae84a10fd70dbc565475d830e062c0c48a4f0a6a05f43c5878f24e20abc15e86af15862b4c3068da88a4718dc0c480ff02ba04240c681870206281c6b48ad10872090435e818b149e0cf40be85e10eba2b5427282f70d1a20ec3eb84a109462b2c56985ff158201fc15a85228ebb178431b818901fe0574084818d030e040c5038d6915a210e435e818b149e05f43ae85fd0c022b4c56582bd094613843e7927d0c82151c6ae475d86ae1a8431b818901fe0574084818d030e040c5038d6915a2090435e818b149e0cf40be853906c20d3c56082f1056a01fc59b83210ae20d1c625814b10961ac42d68abf044e01a407a803d07fa083c56380490b9118de07f82138312061c3f5415d831a061c29c836102ba286410984390baa2d9a109c53906c2175407f8a5504262c1c251817d030e06240ae8ac509ce2e2403f84fb0fae201c080818d1432236c5b386d30c6e4b345f84637830e06340ae8a1901fe29540c48ac504262c1c2518b8909ce05f403f84fb16ce1f5c08088db067a0d5c31b86a123a62cda31bc187031201fc1ed86790c6e170472346fb8e422a9c47242139712061c0ae80ff03121d7437d82130fd713ec03f46fb830e05740c48ac501fe295429a835d094212745b08b6300fe1fac63d8b470df6195c32c8ce10c4217ec5a58b5107b60bf406082b5064e203237dc7eb18f6061c5b3875d031a28641b0834f0a8e156c596800f057202ac37d814b0eb2201c0e885cf034e16b41118b40968f061c0c68a1903122b14023836f16bd1fae29c83610fd51d760c3818d143214e41b08439168d084e07f81870312057456284e702fa14e41b087d70f1a20ec3ae923f24ee084c5a3cb670fd7155494d421381fe061c0c4815d158a139c0c68a1914aa0cf429a835d06ae09045a385e10d4619641ed85470eca15ec2be8b5f0b92084c1b78b608427061c0c68a1903122b141ab8361018617a43f58b4b007a084c0c9819f165a003c15c81d2968f061c0c48ac506ae30445b586a30bf61a1e66f8b6082bb03fc52a818d030e05f40c4835701fa13f4505807f0d6e35a4582843902ba1a843518b370bc215c43438b070bf617f45808af309c21284062878d1a9e49dc26284648d0f062407f80fd1ad22c1427e818700fe1adc1ab815d0d46178452a82bd094635740c6818914162c1421c817d0a8e190441287d704e7138c2708aff06de2c020aec18d031203fc07e8a0b1ad22c1421c8241030e01fc35b815d09fa295419e817d07b619e42728e3f1c8e170471a8273160e0af4251878f0fae1a1c3ffc8250c8109ce0c6818914160e6c684800f0ab62b620aec189030e35ca07fc0ff0a720d840ae85d518fd) (ReplayFast.packedGroup 6 0x14d432c85470aea05f41ab815302b2155458286bd18a61f04403880925ba1d7c07381d3032609bc1418af2828306340c48a0b15b208f41ae85350cb2151c0a588070ba22b2a07cc35d0a6a019c34486590a8e03e4306815d030e0624084814102b630aa109c1a7030e06241b0834f00d208641148abe82b7061c0c4815d00ce04240c68a0701fe15d462987fd24e201fc3338b8c82af0574033813d0a6a1a24299414180ce084c0ae413d830e0624583810915a503e6033853506ba1a2432a406780ce03e40ae8189160606345088241027a2c6a09fc15302b6497c075413d83120634508823d15b604ee29c8361028103e60c3818900ce03e40348acf031a28440378aef06c20d3c11340f98312019c581815d030e2b3c08288c701f201fc33291d081f306240338b0302ba061c56781050316296c0c68a11118e04ec0078adb0da61d2407c82f305e22b940cc8af5033e367207cc18b0312019c52d80f9031a284409d800f15b604f45a882bd0d762c0c0ae8187159e041446386d3063e05f43c2878924e249f409f80ff0312019c5818187159e0c7c0c58a5b02ba0d740be834f00fe32d42848d2902ad04fe0c5818900ce296c56d813d16a20af425187ed1606061c567831f118e05741ab869f0bc2190403f85090d624b342a7413d831606240338a5b01fe14d42998c9d0bfa17ec57a8b87162904ee07c813b0312019c5818187159e0c7c0c68a1101fe14d41ae817d0152052c09e82b516a2195409f8775193a2bd467482f1068d0ad60c4818d00ce284409d8187159e062c52d835d069e1254068815785422bea09ec189031a019c508813b01521bdc938814b1606061c567831f0316296c0ae860d027a2d4424a81570d5e01fa09ec0f90312019c5818187159e0c7c0be813f056a0d1c178813c856b06240ae8187150d04fe0c5818900ce296c15a813d827a2bd207cc18900ce0f7407c84eb162a061c0ae84ef1aa903e61ee813f030e06240ae83dd00ce03e4581413f8312019c58182f70d7204ec0c38acf063e062c52d815d01fe15d429a835d02fa1a3c418883b107a49c462582bd056a2d4457a807f0a121abc3eb860d0942353432a413b8312019c5818187159e0c7c0c58a5b031a2844462815d01fe15d429a817d0a4a147c21b84390c722c6c2cb858d0b260f74573813b0d1e20f462582b9055e0af456d8afb16a2155c526413b82ba061c0c480f98cc201fa033c15d01f204fc03385770275065e0d9822280cf06340c3815d01f203ec50f80ff03121af435c8b1b1716164c2ca8b7100ce011c66e413f831a061c0ae80f901f6287c1208b1b01fe062411c85c90b2a0f7433c833d1be904ee0c3815d01f203ec17a865d02fa06241ab813b0a36147425084a316f62d4460a807f18961f0c32d8d250bf61a7a09dc18702ba03e407d865d01fe15d40c4813b055e0af415a8b5516a22d3c03f813d07ba2aa46928765107620c4938813f0a022dfc3108c11163e2c6a09fc18d030e057407c80fb143e05f43eb84390d5e2c6c3068c10827b03fc29a83570eea17f465a869e827706340c3815d01f203ec50f82f50cba05f40c486d7252e200c09e8701027604fc3c784f109da1ddc31c413f82ba03e407d8187166603fc2ba853906c204fc2e68b1b028315642eb413f80d2061c0ae80f901f614bc0c48539081e2de4215837d16fe140403f413b82fa03e417a9297027a312c41e86d70dbe06340c3815d01f6287c07f8575031204ec0538519008a011c2e486390b320f7419e868e827b06340c3815d01f203ec50f82f501fe15d40c48437087218e458d85970b920114296413b8dae1e3c36f8141014d03e60c58aa1032e2d4425186bb027e03e40c68a39030e2d940ae817d031204ec63f8d73027904ee0c38b6502ba06246b9818b1542065c5a884a3027e04ec07c818d147203fc0be853906c20ba42a385d685d31aec2ba88290c82320c4138595189608e45ee4197827e04ec07c818d1472057407f85750a6a0d740be8d75032e338c32c85470f82155463f419782ba35d409f813b01f2063451c818b1542061c5b280ff0aea05f40c4807f0d6e302c63f8241027a312c28e84a1107a31e434885fb190504fe09d80f9031a28e40c58aa1030e2d940ae80ff0aea05f40c48345057a0ad45a88c3b00fe142409f85fd0bfe0f7463c84f30942030c34882e91076011402387d717ba18e421c859718fd04fe0c58aa1057a2d441578af705722e841a1899501fe14d41ae83570fb216cc63f869f032e0f7209dc18b1542265407f853506ae178409f8c830d3e04ec15782bd15ee16cc5a8413b8bc2062c55085350276030c2358c788277063451c813b17ba08e407c815d02fa0cfc290851d0dfe1cfc6ba8346867f05740c38189067e13c4276863906de31e219fc18d1472062c550813b17ba011411c85e101f2061c5b2815d0a6a05f437f87870e5a1cfc007871b174203a4299815516a21aec1a3413f867e2d442f18c7906de04fa19fc5e1031a28e409d8bdd0472065c63f853506ba0cfa09fc5e1031a28e409d8bdd0472065c63f853506ba31bc09f8b51067f155432c413f831a28e421b813b17ba011411c85e106ba0d5c2f28c3b0506064c3d6413b8bc2063451c853506ba0d5c09f83dd027608f41208ba118fe1f645a885e525ae30ea09dc13f07ba)) (q (ReplayFast.packedGroup 6 0x322a180c301097d0ea61b48bbc80ff128c03f435988722cda0f5c56f198107a60f5835b03d10d462518be8868b00dc62143438066321a1a0c02d0d810cfe19a87c8867b0cdc673433b86263392174c4af19c10ad601b8c44852f12cc299428385a20d42139c4a90a7509be1688358832f38ec0bec47b19fd057622080b882b70c54350415984d609a47ab4157869a0d6c14e414b8872029c0f08b36828311743d1413d89060de2080c219240e15842de87f70ea103fe121822081f308140d040e78b5e173a052c32b093a035430a81a901d60a5c3bc871680ff0af431f4067830e06240ae807f01ce057403380a50206061c0c581890212293c15e84a3031a281c35d80ff0aea05f433384fb064203e456a84e505ee1a3c41d883d0fae312c21b843904722b1c56885970b9103e6052806702ba040c0c38189021203e427184e10fd62b1a07cc0ff02ba019c0528103021203e419084fb0cce039c0c3818b0312293c251810b0d7605f43c592710d621abc306860f02022b3209dc56923a104060c38189116214d4297848b06fa2b242d891d081f306240c68187140e10dc21c8ac70b262b42052c067030e06240ae80ff0276327405280fd00fe13ec0c68a1909ce039c52a84a30d7615d40be80f90d1613242628e2681f3019c0ae80a501fa061c0c480ff0276236403f84fb031a286408084e70bc2039c52a82bd09461aec2ba8b5f027a03e42cb858d0b920bfc022878701822d2c1e185450bf22d8207cc187031a28640be8b6718f610e407c413f818603b423392770e3104f60c38b5f11b6063450c84a3001e1b4c09f881d06de49dc34340a580ce0624139806702ba061c0c48ac5031a282c52a813d020e22f4369800f01fe04ec03f832d09fa178407382bd09461aec2ba817d014a04fc41288270fae312c21b843915fe2c142cb859315cd04fe3f682bd09461aec0be86410a9e4b3456140a583120634505815d00ce295409e8187158a03fc27e80e709461aec2ba817d048208e40528b0515c21f5c2ca883b07b61fcc0ab413d830e06240ae80ff027601fc0338ac509fa063450585e101ce295415e84a30d7615d40be813d02962c1409f834104722b842cb859515fe20341ed413f831205f452a818d1416061c56284fd02962c14196813f086e05043d48afe8297090421c813e827b057407f813b193a019c25e8df48277039c0ae806714aa0af425186bb01fe06340be8189027a13f407e8a0b02762c14120843902b22b840a5813f09ca138c1ed859915fd052e0c4806702ba04f407e815915c20634505813b160a10e445e84fd020e039c52a84a30d7603fc2ba817d02960f6c2cc8aff09c61f443d583e3075247420a5c06702ba04f407e818914aa0634505800f15b200340ac8ae102762c1421c824109fa039c15e84a30d7603fc2ba835d02fa0d8427287210a4e052c2a38c4b03de0bf40cf8af282b305740338159027a03f40c4827282b306340c4806702ba04f407e8a0b02762c1421c824109fa039c52a82bd09461aec0be87d702960d1c17c81578312019c0ae80fd117a041c36981558ee209720a5c0e702ba019c52a84a3031a062409e80fd141604ec58284390d7613f40be8527154e03fc2ba87210a8e0af40a58ad904820564194832501522bac57b800d17d904ee033815d027a03f40c4815502762b620aac0ff02ba019c07e8157031a062450584fd01ce295415e84a30d76061c0be814b086e2bfc2c983db02aa197c03f415581fa06240c68a0b02fa295427e8157029610dc57f859307b6165c573800f047a15d40a0868f02aa20dc38d80ea82af062427284e307b6164c57f414b801e08f409fc13f0a4e2a9c0544141831a0624505857502fa147c21b8aff0b2e164c57383db189620f4347413d82ba019c07f818d030e062450c8ac500fe050409e843708722d7c5b385970b26172433c804507f634aa0a0c15d00ce061c0c4807f027a13ec56284e701ce295425186bb01fe15d429a852f06ba05f41ab834f03161f5c41d876507b61a7c65a8b890dc20a842478c08827b0d5c32d869f1a3503e637d852681cf019c0ae8535030e039c07e810316d203e429980f900ce057407380fd030e040c5b4853906c204f463d85570bad04f62f080e702ba019c08180fd030e2da423283db0606139c07f85750d2220e4401883124e2062403f8d1b09f603e40c68a190a6a0d740a0833b0d5e183432b85470aae04f42e88b6682831784073815d00ce040c07e818716d211941ed830309ce03fc2ba8691107a062403f86b701f205f46258141064e2bda0a0c6b7030e05f41b0834f18960cac0cb8b4081f3019c0ae80e701fa061c0818b690316299c0c68a1909ce03fc2ba8189165a003c07c85e1193a119403f83db1a360c0c34888370e361fe45b085ff169603046b340f982ba019c07381030316061c07e8a67031a2864007823d16d2236407f85750a6a0d740c486550cb204f407c80ab008a011c2e48b5f0b3216442a283db0c3e18742ef833d181235fa07cc187031a28641ae85350cb204f42a3823d0296201c2e880f8827b10e407cc55516cd039e033815d01fe15d429a835d031a062409e86890cb2055c07c8a551416039c0a08439159505060c6818914162b64007823d028202a2073c18d0312282c56c800f047a0ae40c38ac506ba) (q (ReplayFast.packedGroup 6 0x176c3218602905f477c417825d16f619aa692c5632255348e16d81109a3713148a04d17a26615ac8924d09a266159c8964d078d26166a62ccc590ad642ba618c4c5186133fe0138f0c8eef23941fa82050eee2fe2674c4c50f761e9c7158c3099cf15a48294ce58ad64162671c261037a47da670c569228d337e0e2915499bb0b0414f440f881e005266bc29108fe327a665c009198315b49524cbfa4d6044265ac6930c1132c620e837e993b0a3c9034c8b9776481a643c0231e0532162b88c66990715a47fb4c8181c203723abc53d242e1d5a63fc4d900cd1d5e62d84c5005a1d5a63dd1050ace43fa63cc5671d8d033656d80cc98e745342b3914698e300b40148f9898df44d42b5914c98db45042b3913a98c331842b58569236531868c88567231931662b485672141315e20b8b47883a07d23abc46d168e0dfa2bbc0090ead0b9e1a7835705ce15da629c4c52221313e136853a989b159c82c4c45a0a615a48254c43a57e18f229bc2c50a6d265e4cb819a987740e41489102987315848484b8385222e0a61ac00f1ca130ae14682912225081e1038abe984f1a1c3f34bfb8052054c5fd922a984b45942ee9160982b45042ee913c9823180c188827881c715840714c0b8c5e32c25fdc71101bd2fde2b883d697db14ac22184db07a12e2623f87792419267e4cf8b8897d300ac7b940e38b82038a5d9c5db17652f7e2ad8c5497bb158c8b24bbda48605a4371884a9767190c3034baf8c8618925d0c643171f06940ad8604971b076c59d81b90346068455b834f0a720d7413e91c50f6e0a825c4cadd2576076404381b90346090c19a8b7d02392cee71981db03462cec0d04b0984da2c2202ac055035d014e5be80528e9f1d3c5c44b8b80563e122a6c1bd0c5e15325c4c28d18522dd40d74b87859614da1f7c57107dd2e162b291409707409c146908296f71a045bd4b7f85b643425bdc2610c112de613690d896af07145ab4b71851a33625b4c28d17f52d9e14b862887f30fe40fa4b658ad21f9a5b0c0e101992d3e5a79138960315945804b5f839a2afa57bcaf703392a1e3698a8696af2eec5cd441b8846106c0fa4b558912108c1bf4b51869a082a5a7c56922b12d362b4853c969713541ea47c98eaa06ba1f7c7c9099e0fba3e4c3d70f920f525a4c33504412d06318847f163114ce15a8532966f11fc27e4b33851a481a596c56121fd10466a0841096430b6c8994b1f852229ca58dc1f3193114ce5ef841f0a660dfa332c02d0cc92c5e07b80be962b0b1432c4b07866605da582c47d06d214f43cd9217105211541d791d096070eb422a4a6594ca097a580c561227517ae35c86bb0bd503260c08183019101fe03f92e101d52bfe93e807e95f7485c32e4af986d2472440e4af78de21d2257ac79b10392bce1348fee95df2ebc09e4aeb8a2a05da573ca37038a1d348f48abe95cb008c7b14ae1903a48945c74adb8e061daa56cd1eb04b92b56135865c95a709ac1348ff895a343f40f98f189597070c564d1f3157d2b162b091d0958713541eb4ac1881a424255fc26903352aee1348aa9851a2a860e191f303352a461348ff4951f0da45ab45c988f61722543c2690cb928de0e28a3694cf06ec16081b68b93476c3b685c90ee129966a8876c94ab02b400f4a4d815a017a522c3ff105128e60de9244946f0a340d74a218f3a1eec2d94a1188fa284440e4a19836e06ec16081ee820b1ecc905870f020a037a508d22508a9282e1348c28932f318406648db84da0332463c1cd0c731b4c31c48bd81c209c422e81cd019a318424948418ffa007a41dc561228920de0e281cd1d5920c6895882d8ac244b2414c47d06f5209e829856120a11b2623e86c9171d209619c8176903b11f41bc45c9a3861722406c24d04151ff625a80f08ff3143426e43ef80660fbc0fa841707a51fce127825500c51fae1eb87d98a16136a3e4c41d07dd1f0e02f8ccb00c91f0616586588f5306240c6805e8f130c1413d47459f0615947c4411982fe04622c4c19d0b121f943a24779a41211423bbd2ab00c91dd63ce83788ecb0cbc08e43ef87de07d23a8c1bb19ae06da3a3c2911eb11a9e35380628df70cbc37d472b8e561d1c5608103169d1d1e0848b828e572bcc61d80fd16951c8618492b28e033e0c2b48f8a8dff0f5c654872a8df70cc40dd46e1986a2d240698a8e8dbb3e0c7c084071f151a3e3478b4d01a22a4236bc5610ace3eb2360c2c301e11a3e06b80d514c91a2e19c817a8d1309ac7d74207984e1d1a0ffc20703fe0472343c74b0ee6190233dc26b0c81199626283ba8cbb1d243b88641833606f4924825a8c731d240cd461f838a187a310c02d000516462c88d0e8c3f0a540d78e3d1765187613591da8bef0f5c58b83d28b93485c2d9c37b0b630ffc69183d68b2f09ac0cd45918fd21d1a2c7c4c30ad61e8a2c6c2850c5915de26d80668a770b6c2638ba68a6729741eb452d9f22158c7c4452584920882290c1f100c914760c1867a82331adc08c451b830634a227ec36d18d913ee35b8840827f128409f44eb805632fa272c561144112fe2788aba85d700c417540a5855a02921bac18306e912f60198d16892b0e04522446796420f4a232c02b1a0d103e35d86e0829709040a540e7846a039a1f3c36900050f8e1608bf687bb0fc45c243db831e) (ReplayFast.packedGroup 6 0x12cc32845a78b3e166c18a869e8247048c2d383018a5614c41c0848c82472e240c883010daa43e409184b908ae114c3dd877304b60a142d38543197a43d481c8c3b08fa18a44b5864305d1169e18084571712048c25c81911b5e150c29090f908a61eec3b9825b050a18b461d4521894a142c0fa4301824606446d783010a42142c0fa8393032243e409184b90a4211b422a87b123d206440c790b521f6048c290850b06022e246d781f50336148418081230322063c85a81cd1d520e2c67d45218a4206441808daf0cd514860c890f918760644091850d06fe143c29585210a8643e41b6830117121b5400386250c5a18bc321828521f6096c3b68c290fb60e842a58019012243fc11285a70b52251a2bec9b107b615f44d44521832243e43228521031e09e41a486628cd70a941b846638a86064461d829d0c5919161808b8902461b540c88daf0a8618244b488931fc2030c45c8371062e053c15292b307f6134c35045218322150c87c86d50a42181c3238c3a8a43150c15f82cb0a410c0636a85430322063c18086030c0e0c4413c82bf21f2129c290c62918750c0636a81910952191461d90f8824706447f08191031e42d42a1854104d21a0488281230e121dc45c0867e824706440c790b504d2198c22b80cf0cd62b6436a86630322063c85a8269026e048c1808601033a06440c790b5000e15040f880650b422b42180c1910d0244140c790b504d20c04003854102460f5487b86d50a8618144b2869321fa0f7c290466b826e19ac0048191000e0b5408187b88d0306440c790b504d2198c22b876b0e0e477c067868104b91dae0c880070a82048c1ea90f70ad60dac8f6466b8cc6115c0c8818f216a3f84134866b220a43e42298ba70f6232dc62d4681826e316a335c6d50cc606440c790b51fc209a44b684570a8247c416a8ba721f1198e09183708603048c1b8819102461b540c790b50bfe0c04335896486031b542ff85fb03223f8422b8191000e150409183d521ee063c85a826912da25d433190f90986131412e87710ed61c248f480cf06020672091c191024643e43408c3a93bb0cdc14f46818322150c09190f906da0f6436a818f216a189432190fb0d0243dc87f83f107e643f478c81f316ed1a060c886d50a86048c316828521f20db42a086810cfe19d434982d521fa15948f046818daa150c09186250d02064487c818f216a441426189dd0bfa19ac4b64b898322063c33590b48d0306442a185410d022e2416a86630cfa441433089de97131a040c885430a822e2433e8995220a197c4d04b898d0206442a18541171219d48824c3b832240e488182a3187638625c4c1910a86002409190f9000e196c0448b89025a0c24172832f0c5a440c61d90391c3311fc4c14b898cb606442a1812321f21b5419982e506a60c14304845720720a743168b892205385e04482e5066604b262dc1910012001c16a82db0f7304cc83d47b5860a09e2335c2691fc1048e1b78191000e15046d7828107ae43dc23686d50a8643e433586090cea098488284c308aa277c4ee87bb0cc2048a335c191000e15046d7828107ae43dc22184a703ea144c23683d900121a0462d9105098615ac22a86650f6a41ec3dc813505aa19aa62dc191000e15046d7828107ae43dc1b58443094e07d4289846d07b21b540c790b50a860024349867f21fa0ff416a85650cca41ec09680591fc202441348f7304ba00ac916466598b6492c33246d58322440487c86d508ba3f824e2ca5d05020f5a331c2d50a8606442a086810cc51b560c88daf1c2e38641b88a5d21f211b4880818f216a150c2a084510daa27143dd86810ee6478c16a86638cc619f48824e19832243e470b846d08ae0dbc2288e190f61385e0c8818f216a44041358e1721f201f47f0845d12d1385e1b781912202150c70c876b1c2e0a143168c3a9c33115c0c8818f216a4404135854123d21f540ce85ef03e21a042d090fd0b0201f44b24e178322063c69090b48a4306742908f189c2b0fac1e94e0d8ad243fa702c12b0a1e04ca645c0231915380e0a980769bfb00e48384df984b609a47a7451b864a146a27dc50109f52fb621e8bec96cb0dac5b24b4d86d62d326f9c3690da518861b58620827f13b409f4def86da48ca1bbc36906ed37ae0c8925c9bcf06441e44c59874631626f0ca5d06e137662b8913a81cf10c407343dd8ade0f725a5c03916952b0e01c8ac28af3203c2bc4dd3843223e26e5c2691fd9371626883d699c7069467181a09b87063c1e44dc18bba15b460d4dbd860e0b8a6dbc6930ce936d638380ca9aeb07149614a658ac23e22085c4492389041e1ff83ce820b11f41468d75020a042c0838a649aeb0a3423e922b246635d45b44da98322369e2b892a49b3f14443164d9583224b6a6c5c41f06fd14ce01b8532985f176c6174d838d2649a23bbc0050eed3606349859c9aff1e643ce91df1afb1b647244d7b9fee15847fa4d7988fa35e41d883b312f135e658883ad24652d2e2b88b4a958715c45614d758e22042406f410588fa041422a4d499a92430230cd1bd0c3135ce3bd82dc9ad30a346c54d678302359a02ac26104b201526b3c18301951de623d877923dd355614d821f037535460138f209a9b05fc0c180d89a93267c75b4d4184a61752695c5611e9534a62b783c896f7)))) (q (q (ReplayFast.packedGroup 6 0x35bc0c3818b14f203445984a518a6a0d7432b8d6f14a22ab46038c5f173a16b42a48e2c94a314d41ae8657030e294459f8b5d16b216b43078e4494a314d41ae86571ade062c0698d4b084a29dc2a48e30944735bc0c3818b14462a64555479f9ade061c0c5879f14a129ae6b7818703162ab406b80d514e9288e6b7818703162aac06b80d514e11e7e6b7818703161e7a502cb01169d23266f48569238d0b9e37c882884530fc42b7859a8427219c0d4885e820b31fc1ae834f17c20a746b785350a5e14e41b0822304260da41b9848d161a34cc2158d8514d6103470f81051b7d084e63f8213056a3722109c36106ae35bc0c4818d18fe0f9468c8d33042608a40c7820913fa054c6c2421386ae06240c68c7f07ca0d841f8834f05c6019c1df8d1917c2088c173835d04260e1c1148b3925220e144648a0519da34bc5118cee99db0d841a78223027228146968a2319d9232629c83610baa06246ae88c897c306441144ba78a6a4af25a2cba719f92ce62ef818f0a722f6452583fc958f350c6b18de71abd2a2e0128d1894ff0eec2b58df494af158429e4a51968a03445454a1b8ac614f24fcc04b13f128560c681890316043c528804913e904366b7922b0e4a0432503c47d162127f65038a14821f06240c58a57031a062c53f804513f904360a9810d1c9a043a503c18d030e06245038ac7008a286a503c18d030e06240258049140d1b3626186cc961b00dc0c68187011d2af623f8dee942b06340c3818916722af40238a14947b06340c48a3d17c201145864db38312062c528804714fd043e0a9810f0d9528360c38189007228340964db1812a4a226d1c3e50129352e54d80d318bd34762ef862898c7009c2b28c6299b700943ba4c6b8dce1b12618c1c303352e662058b538ad230c2597c39b03cd084e1098b299b1228fe6a581391a3928965cc8f571b71288e0c681871732289451f8a2300e22ca2512c18d030e2d4c512806f165d2e660e181c91b4528fe5cc8de8945b12e46f74a0f941e28b40258a3e941b13545064b8d82221c8c3654aed98d61db2103c269040d1dd61b487749457070c31c4a09a45a478a114c2e717b231fa109cdb31c0e14bc0c681890a720d841a78d37085608a410c8213141201c45764a0d85ce061c0c48357069e3dd4172803902550b9e29782e68eeb000c3ba4465831a0624515804b14190bae2ef8a4a812b025423282eb18fe336c7ba8a4b06ae0d841078b8d031a0624018806107b2373c1b581f11bd2378c5bb8ddc99b7177c7ba4465812a1194175818f0a6a0d740c6818906ae0d841a78f7518fe00d415081b9033e076c005865719b6332c2ee8607041e0dbc0304d4f88fa120c7114cf999f203846a74cdb9ade2d0e6f88dd71bda336c6a3446586ba0d3c150809506c20d3c11381ba884b2a6c54b860f153d02562328e470042109404a4a89951237ec8168e06951310242068e10884b0d841a782230a5e14e421281870316373c6f48dc91ade10245cc8a891686298e0698b10812b06340c3852f0a7210941b0834f04460252519c12d05c51e7e06a80d714c5119672382eb0a5e0d740c6818906ae14e41b0834f084a088c6238465040a373c6f48db11b9234cc68c8569205a08645768a33008e1e7a232c35706c2083c0c6818900c20f6429785391c8e1094623834f044611946e7507588d60dc2723ce471bd13dd62978357069e0b9426b80669c8f31fc7238f75006a34ca63fc34f0a5e0d5c63f4f7586c20d3c111818d030e023c6994a4b8ada292a723c35d06c2391c1c38f7497330d741ab8361069e2e627bac52f0a7201a42148361069e088c1ae83571b9e33d46d8840b04322d4a175c18d03120d5c1b082091eea41cc1758060973308646d84b53831a062c5448a33001e2e62535c153030e29ac5a95073831a0624002806085d700c4175502d880e102c69b42eb8a5e13641754fad86da0dac7054f7586ae0d847b1c20b07f6082263fc2e318fd3d5e0e681c91b313d2e0338357069e0b92728c52f031a061c29c84250121393625c82d500cd0bae29a852f030e0d5c29c834f00ce0bac17144659b920d740c3835706c20d3c0c58de91b6234cc6b78569081608642328a8901a62d0a725c2e300cd1d762b5875c8f8312cc14b83850f82068a723c387070a07b271fc2cd0ce538e671a81bb0672047238ac71506f138de0078ebc9c6b06e412281ba9c67094405e483f9eee3df42038f748f8f12940fa468d8a021984357883f0d19138e1d284e30f1a1f1c2664e2b848e089a714c0330015389e0c8829c912f225c005424d849a082208fc11f0236002a712c8d9001528ee02b8a3a9c43111c02c83fc8d0311343404e19832a2e22187c30f04f11f261dc87c899f7092c94c4cc3861e053a370c2c30dc132de19481668ecb0afc3b24c9386da1b4a066c45d04da0334666421d843a330a62dc6930ada19da629d1c31c75313e22e8c4e8dc312ac926468f8d1e1b8261dcc9308a52e265c4907920ea130c8394b89a1c2132426390dc97032e0488a90810992443a5c0cb81098e130c83f4b8198a64212575c4a7091d2b6612981b695a3023c575809293630bc415947b9889a175a159c2b30f091dae1aa92b28e13145404181748dab116c22c87d68d03095405c466b84b61db48e1813c8cc70cd4124811c8c8b) (ReplayFast.packedGroup 6 0x3412214c0011c710fe600083f8884b000459d441b8002315a1f7c0010bed0f96000841a878300041f741ff800207fa1dfc00119890ef600084bc876b00045f241fb800207ea0fec00103f90d860008bf286bb000452e4357800237821a7c00117c50b860008a30856b000424a42a58002119a150c00105c10a0600082a484ff000414041f9800209fa0fac00103f1063600081f4823b000408e418b8056000a0c4c7ed0c6206242d2854a831318c440c87ed0c2e0a1464d81b8830f00045a3412987e20dc2087c41f06cd043602d8cd4820b00dc1ee4095806a05b4936406b898a2e8a033c5690d7d00060828189031a0a84035810f0a7202541fe800106d21b4c3b8806705aa04342b680011ade48345b48df11bd636ba033c06b1ade375c23e8001145a019a086c10f012a01ac000836900061e9c1ec8f4b097229fc6e740959bae01ac6b7800106d2000c3ce810508fa04a45228ac280d701ac0878539021a02541fe41398ada37aa04ac001020a061c0c484b91f5a1b4c3b8812f05aa35bc7ba856d012a48345b4825d04c2069409c826923c62b1a09ccdab1bd63662086c1871a32043c1ec8001031a062c1f881391bfe386c1c3834519fa043469c809b10a61b1c64c8b1b0dd207c46d08d1f002104e603584b906da3d2c0c38189020a01ac25c812f05aa372400086d30ee2043c1f88d1907b235bc0c68187070e0d146f18cf51a66483458d8df116723672094c001145a3d2a087c1291a6634641da8129020a14d4297818d030e06241ab8361056a00e41ae848d097201ac087820f06ce0ffc1a7813916de2b340238a1c869f06340c5834f02720ef45004139827235ba1dec189031629640238aa2869f0da40008d6f01a6472a087c06b000235bc4fe810f00e2298c1a742b58a5e14e404a842715120ad2087cd6f13fa043c069818d0312283a1dacd19070e33d41b9806b09720d7404a83b51ade026c08780e11a8d043e0c6818b021e27e450a43b5825234ca1aec10516963d2a094cdd7020a00d40c3818906ba04a47d6812f05aa01a40008d6f0a720d8436983b50ee2097c72880d701aa0e142eb87a8876b04a47d6800100061eec698845086bb04a425c806b020a00d41b98e50869f043c0248db2856b062451e84650092011c57141299ade041401a8b4b1e9612e40358c4707fe04a409cc47d1bad04a60358b11000304140c3818906ae0d3c0108001025e04b4094907318d230b431182e482530624010818d0252368c02f412998d204140c38189004200040968009025e35bc0c6835706c20d3c048808f02520f04172822324ba36a45a14129820a06340c48db1185904366b7810d1aa501ae1de81290002019c16a835d00d6097a086c0e119f901ae1de81290002061c0c4802100ce0b542368d6f031a1dc43d28dc9070e01ac0698acf143e00fc0868d1106fe0f9403083fb07fe33e41ec8d590aca0ed2035c001030e06240c6818b140629bc52d806b007e0ad41df813918590efe0c6818b0002280c0c38a6f00d6062452d803f187a0ad60c6818907ca0ad4686435d9ade061c0c580d701aa29ba150c3e51b6104a61de8dc908da04a42978539020a00d401c842906fd04a62368d6f0252034c1508d6f01aa034c1c3846d070a0d740c6818706c20d3c0f6829d142e303c3cf42a1870a0dfc21282b503220e1c1ae835706c20d3c11381bb14320a845ec82e500ce0efc1e583711b8604c2212c37f07fe0e1c6b7852f0a7210a404a8fad0272000c3d38d1913fa0f641db8cf8825314bc29c88b1025210a470e4129916204140c3818906c20d3c1138129091e04ac0048e1d070a0f2c1df838708da0d741a78545084a0dc414e81310bf22322094c8b106c20d3c113848f020a04a4506448f831206341f2818706ae0d840c581eb140629bc52d8a8d041e01bc2478a82884b11b46b7835d030e06241a7818b18360dc40988ba70bc217d42fc85f305421a3c2918a5315262a6c2128a9f153a126c15b86610f79148e2368d6f030e06240c580d714d6293c5348c090a46185419382fb09e21a32464c35d06c207b43cf81a3144922c60c6818701220ffc15a8fad1192373a3d4c187031629c40c68187031627dc0c48a4f020a03dc04a8a61008a0bfc34284ed09e229b41b78a68877b37241de8189031a0f9415a8c691bde375a1dec105031a061c3d48139006a30b47d680030f4e02441ff8def1c1633841de47a9987a1ea46f78d388f53373c6488de8891f0114686410d9ade038406080c3168904166c2810518fe043401b8d6f031206341f28a51030e297c6a78b1107fe0242086c189031a31fc1f28a51091e35bc0c38a7502a604343d48a23147e22c2511cc7f031206341f28a51021a1ea4511410d8312063463f83e514a204142478e0906d2043253ac189031a31fc1f28a51020a123c69b8d3f0f530da436391c3027a35ba09cc02f012a1ea2086cd271a7e358c09c810c94bf123c6e44a5195163612511c48f1b122ca40868d36891f0d5c1a78e4b0a5e123c26c479f94be29d2247c52f0a6a041424782b5069e0d7415083870a720d841bf83cd070a175c5118a77031e064494882270f3e294253bc0bf0015297e52f8d6e944b289467a4a759ade061c0c58b2a8f3f0d841ae81e51ade1e7c53b8a5f94ea035c06a8a5e94ef06a45128cf094eb)) (q (ReplayFast.packedGroup 6 0x217c28dc0750a3529be4318543031e082442e819504b221a417182e5158629bc435844306de32d41fe4a6f90ba06440c783d91b06176443b857f21d6072485d4a6d860626a605286470c9a193c16782cb058a0aa41a9834b135217ec53a818f14de29b45388981018a39c40e28e6894df06444b0886312ce29bc4b48433047a3ad473584a10522030c07588b90e3a053c36f8b1c9353150c30489a914eb23fc47e8a6d831e29c41478a6d1d4d29c60c8818f1d3609a473549a98322063c4d483a114e214ac75a8eab1d3639ac756848b04d211ec4b549a98a860024003854106fe0e0424a818d0a2619d4172813513523a044bd80d111b129c60c78a6f14e229b413488ff038a39c2538ce691d3e3a9c750828f08f6314c2fb4a6f831e258447e86ff051e07147534a6d84d20a3c73c46ff83221bfa535c1c51cd526a60918a69135207147474a6985b63b1a4d4c18f1d392596146828f1f8123060c68191000e04fa3e7c37f07411c6647f80d512151c5e38b898301a2238238bc0d301aa235a1f4c0c501822302181c0a50c9a193c0c8800706b60d2c225818d01760e841bf813f8a2603f61118096814b191c326864f0bc2064416782cb058a0b44154835306b6003400f844b031a13d409f85fb12ca0e1c1b78491014a03f418189d51156245406a849d14c203ac0d4871712b247f48db808100d223bc19281688607007c1a9835b05fa0fa41818899113613bc21784f30e321eae96886908e33063c2ba857b0b0217641058a8489e7063c01e8209029e2234025888687d3063c1a9835b136a269c277842f09e61a4441c87ab07d200f4104814f125a012c46144f3831e0d4c1ad85750af616042ec820b17d50c0e0c1800d03220aa41a9835b01aa127453080eb0e321c6c975830309de13cc48188bf0352053c4a180ad236d0c0e35c87cf0d2215d42ec8303134a10c44d44303885e10d44dc40fd831e22544be898b130625fc0c184ef085e1ae417e849d0f1a4bac34885750af616042ec820b17ad029627a85430012001c2a083530696143428a867507aa0b9409a92b3010a029444a893f12fa22ec4c58983130a235c277830301820ca406980fc814b00240038135014a29a2042c085236d29a644788b712b2252c4a788d3060613cc06080d5064a03f607e8c1894c7063c47f882b1c322612052c5410a8619d40528259120102960c881a91702277c45080a5139d259600f844b031a0aa447e89750d72224c0c1896109ea00340c8836f070e259424884ef12d6035424e80eb0e3629843e781a9085e10d449e89670fc225ba530d03b208a11ec81e413f85a20b3c32382cb058a04fc1b84a5f911606a4447492b8352048a415c92300ae22ea09fc00d0bc2063c154835306b620ac104814f070e297c248813f138626044b4892b113a230406a80c1032a3ed209fc18f14c204fc45d88b51172230c0ca89ed01aa3ed2530c18f1126223444f89ed032a3f7c6578fd89057007c2f082a9007a016c02c80ad236e00340c8838714be12444158949130225a444e89c3118206a40608a609057064441588b7117622e44618887035227b4530c0d51f6d20ae276813f112622344f681951055297e484888b027e22ca52ec35314ba110c259818d059e0b14168835b06961914351862d0912144428983a104460fec00f8097103529762f886450bbe1a7a52dc19119b918f6281850913ad0ade2f382b70c79296623e91a68c2f002400380890662185a518ca3114b2296c0c790cf024606441bf8387070a108c76281e922c608947c781c31ba5296652c8a5ba262452c51f8b0520ad29665188cbd14a30e0c0c64a31831e433c0918a3f06d60644253827f146206345f7844307160e2476281e90386240c48383a723a128c68a581230322142c52884c514612946289850b02460dac0048007212a04d416a8a511f1e00ac5b4905694a3002400385130a16425409a827f149f06440488097048e293619882228cc73b140c790cf1ff609a409181910546415c14680e112c2198c44a4a4584d23fea51fc56922c528f603e896694630a8c82b828d130928b61fd8370944b06440c7800d001e23f42ad81e8944706440c7855903d127b606380c5110d272e4f689cb0bce25d250fc543031e01f41648c10943b0024003899501fa389250cc009000e05b409680970256134c1988a1786160b9250ac9a10b6e2502406c007031e0834183880c87b715d40f983df07b520364068060941f063c18382088b2b0c540c78595049e082a506c009000e385a501c1911403090c11149fd9692253a3dec7bd20e127e668d914c938b4224261908a9193001c52648b18012001c1828e1690a7063c18747c7868e1cfc0a147bd9e1a07cc84747a9803a4a423d2c045008e2492271c4f9085e138a3cfc1911f7e0a347f34765831e06440f488f5111a24cc4958543123e181c2f380c50b4a3f740e690148dff3abc1478ee68d1b08d460240a9848202a2331c2c901e517e62fc837e8c2f04b418482e48bf3143465e818c8bef1db43d98cd08beb314c3b645f3862e4aca2d2c5a51d4a09b473445a584d609a473b454b89861afa29ccc41170a318229ac5710a6514be0d68053a45e0dea000c00100a5148e00087c68a43000433144bd80021bfa24ac0010a41123e000876488cf00044e244658002) (q (ReplayFast.packedGroup 6 0xd6c325800d0176064400382cf058a0b441a9834b111a0d6c325800d017620e409f83a5047e02f443780a50a8606440038541031e0b3c16282a906a60d2c0c180fd02da143c04082e307ae19fc34f82fd100a21fc4db89cf129e277c2d784fa90ff2e040e18b88900b00f44c6893f1316298c19580c1100903f60c8800706b60d2c07e42fd85e20bf44ce483986b6192c00680bb014a20e41ad864b001a02ec0c88007059e0b141688353069621fc446c89501fa150c0c880070a8205b4287808105c60f5c4508a5f0cfe2e0243fc64906b6192c00680bb10de02941628555031e261c09f89d101aa046430a89e890df003432583a5014a0b2c16282d106b6224c5128863017612cc0c6883910de15544b7486f92ce224c4b0819106b60d2c09f896b01aa2e7c49e81a90b5e410209fc191000e0d6c1a5813e907312cc3288b550741192e32582d105960b3c37f883d058a25841d2819106b60d2c22582230f9f218c4b38191000e24f404981a900e6396238cc34b04451bfe225801e8d23223c007885e8c9b445c0e690bc8c970b4416783a506b60d2c0c88223058a193432581228c9b2254007844b10cd192e52f81a9001e112c42f44f39d6609ac74d43a5814a06440c782cf05960b14168835b069623f432683a509e6241c325852b0d220d8411188f9122e16dc41c8ea28c970b3c27983a5014a12cc32882d111160b2c47e82c511fe063c0c685550dfe243c483888b11fe06440c78513122e233c2d580d120820a3c08c44f389660b2c16788fd014a0b14168843d09e50e9632682cb059e23f416880a5031e0b1432583a509e6110438c43a58c961f3c16882cf089606344838649059623f444582c511fe02942a18191000e15040c789170c5a144c28588cf07ae2434068886f074a240c52e836f122a19d4484865f018a3f0a437d06104d640ba41ec0a5031e169241cc26b1dd91f3e167864d059623f4052818f05a21c6600f85a48d1339f41358e868c9b0b3c16588fd014a0d6c1a5864d087a112c224890f10b2241c0c88007031e245c2d5822311f2024c03986891ee11a4644588ff031e1bfa326c2cb059e23f4168888b058a23fc052818f0c9a1a4437fc90b0e32046430a89168d2312cc052864d0ca20b3c16882c5059623f42798907031a222c47f81910a26233c48b80d10aaa243c2d5906b0c9f0a3c820464d85a20b1416780a5059623f425984f3031a0034324851b8f9e12241d044f3831a150c6cf888b11fe063c0c685150a22245c38b890b047b185408cd03704d641b2052c2cf058a0b443278647023208f405288ff111610f40c685150a221c5c485861520ad0c0e21e818c814b046405286470c9a193c16282d106b610f418144ef85220a3475a4303831a145428884ef112a222444f80d7060513be0c685110a2a1c5c18184ef001e219c1d08423017513be0c8818f09de3a0a181c191031e0c0c37f84ef9cfa071473f43038322063c1819029039a40fa181c1c3060508f608c80a50c9a193c16782c505a2245c11e818d115a26341d0851511e206441ad834b0846088c05d895d110606a4037800f1cb108f621e8119859e046411e89070a0a245a11ec1190c9e13d40c682d1047a13bc22589a889df003c22c85050896220a22cc44b10d90c0e0e4828f21dd08f644d8505115904660c782d106a60d6c181851b10a2226c21984ef113204647b1888c82330b4428d83031136214421984ef11320b2c2a1811906de182208cc2cf05a2146c44582cb112606540f883031136214421984ef11320b14052864d0c9e001c154835306b60d2c2fd889d09e6017c59e8691113a0be40ca823d113610cc44a8009000e063c12c8443112e1f3c090811511822284456888909c2046403884591ed91a460c8818f1cd23f4c0e48fda89e7063c0a7888713da011477d44ef85a20b3c44582cb11260b1444a85e1000e063c1a9835b06960f6427785fb113a13cc348888d00c606540a789ed1df51a460048007031e082c34982e504b2225a277c851047a06140c782a906a60d6c45586b905fa13bc3d5888d041608242ba803d0d2220e441e86df1896029c1918069236e223a3d5c3d9000e15040c781f1032a01242c080630b423c5228dc303014a191c326864f0bc206440c782cf05960b14154835306b621bc47f88fd120e2164219851b041223d417c823910fe240c0248a6d0bf624543d585811e3a0a3c7a34a6d91fa24240a784a1018a13a44598d13106921fe221818d07420dbc1bf890906ba144c250890d119e245c27081188a370b3c43789070606216421982cb11fa0b1447f80a50c9a193c0c7835306b60d2c43f8903088606341d083fb06fe176410588c10a26243c47a91b7119e1af411d82f90a3623e243fc03d059e216416588fd058a23fc0c185e1000e063c154835306b60d2c1ec806304161eac2fd86930b2a2424172890f094213a448086bd048229d23d5c5750f562452437ca6d06060294326864f0bc2001c0c782cb058a0aa41a9835b0696003c433886310da29bc01e8a7110d6018c217820b0aea21bc2fd887f0f570bf427787aa90df218c0c185430c1221bc3498595094213a4172887710d21af411f8a7586363582538c86d10ce063c1a9835b0696110c0c683a107f60dfc2ec820b1182144c43b885d236e215c35e823f05f2) (ReplayFast.packedGroup 6 0xae43ac8463018d1d665e08adf0e5613dc0a1849d0e522f248fe86e48e5703ec0818b350a1e2f2a231c31506220d541e180bd00362e5c4158a7d0572063427a831506220d54098836f0736178434c85fb17864a6c5e78bcd0d76152425184350eb21ffa1e1c18d06220c544158a7d062e2b7c177803d08c6003400d80ad172e0ae41e18bc70e5600c43dfc36f00c91cae18a831105de0c5c56f83c3178e0c2c5e08349107a0514394927123fa1f14395817316691cae27a831506160c445e0831f02ca059c0698bc90a22210c5e2446390560d5405d818d005e01a401e84f506220c5453e831715be0c2c5e082ef00ca0dbc5e380c70942051c394872d23fa1efc3728bc908c6113c5e5850f17a62cd419080fb02cd1b9627a8bc10a26142c59a872b0d830c7c0b346b3895a12d4063466d862a0c4404e8375178a0c5c56f84ed09ce2f1c5e5850d08c90a06337866d0a89027618a8311062e2b7c2958531013a13c41408bc2813b10b418a830b06220c5c56f86bb03020d4c04e91fd0f16126c251851d90022f2204ec42d17820c7c07d86bb0302059c04e923f0f1a126c5e4827f08962f140388a28813b2f0418f80fb02ce10b435d82ef028a1ff453e851d013a21421bac31506160c445e0831f062e2b7c07d82ef06aa1b045e483750d661ca493891fd0f8a059c0348071145202ec0068843178e1b9400c8a7c90870c54185831117820c7c18b8adf01f612545e58bd3100f199c358840b09991ace18883150d822f241858bc1062e2b7c07d835305de050c3598673018d1ace18883150d822f2435d8353092a2f2c5e986b3094620063398a7c8d670c5418583111782199c18f831715be03ec0c082ef06aa1acc27186b1178616ac3ebcbcd0e6f164c2ea46c1862a0c2c1888bc1063e0c5c56f80fb0d760604177835509361b0439b91fd247e0dd40a2878b007a10cc218842f14522f345e1880701790dd61888315062e2b7c2768bc7095a0c54188831715be139c5e5837503191b060b3816500d201c40698a29148e29f2359c1811086212491f873d0fae05140b38433007a01a44004375862a0c2c1888bc1063e0c5c56f80fb0a162f245e9860f06ea1acc424873d02ca035c0698bbf0d8229f21bac31506220c5c56f83550b562f342ea85d70b26151c5e184f1085e0dd43fe8a7c911b183c357486f8bf61952428c44b145120f607d8103166a2f2c287817890570d4c404c4b500324932403c593073647623fec3530ff9200605c8a28818f031c53e80c3178d031e06380c115010ade24f82b68f9f0ccc0bd410d888e04323afc6150d5d1d660c184a30fad1be635e83210b5619842828e2e8d1f110c1d0818d07ca0252054c43901511a26860912b03e63c82325c43b2529169610c8f9089f7130c5d144f3836e06e40d181a100030cd400043a586ce07e40f54303a43e12541a142c587e60a9211ec3690df238ea07ec29509060372052c02515c9021616582c505a2150c05283a501fa0c0c29585290a2a1444316865109e602142aa84fa810b150c31680850e2e222406b889e810b063c04285a5001e224c456823d113d16960c7888310e608f44314085801a063c1ad808501760f942d281c3035240dc4ae8615129516960c8818f14c240a4821826b12d513ee00685430c5a06440c7835b112a26344c189870e2e003c4338085017624fc1f285ad14c2070c81a44f3860614a405282c501fa150c288862d0ca20b4428a82cb073606440c784fb042613cc3478e7e89f7063c44a89610e2e1a22181c0fd059f12cc181413f85224a2a07ec13f01fa192c1d280a505960b14168835b096606342eb819106b60d2c11182cf1126259c4b7893d0b5e06a482080d101aa2354289896a859f0644111818f059e048c0d48b1309f50b3e0e990bd051a40d20e9c1d1038a09ac8d641d184d6446a09fc0fd0c9602940c8818f05960b141ad834b12c225fc09f85a5130e088c49f85af223609ac85e413f85a20b1444a897f059603f409f864b074a06440c782cf05520d4c1ad834b03a2007c2d28987044624fc0e981c50b5e432a2d2c35b0bad074616282cb12c204fc41e40fd8aaa0744324813f073603f4109c5a5051e3a2207ec35b0c96084c16882c505960e9409f839b0176151c1548353112a25fc0e9808101f90bee11f8237125d074e0c78961130e24fc11f80e7100e202439f875f03a60654491820900b600f4415897d05f60304278814683a3151c09f83a503220b14154835b06961f3c4bf8555130e08fc0e887591002039c111893e8f9f192409f839b0f9d20e64a389b90b5a27023e7c19109dd084e324813f014a06440c782cf05960b14168801f042613cc4b084ef89de39fa109c87f042516960c884ee84270e9416291b704260b141d291b709f60b44167801f027e02940c782cb0b4a258449f80731cca09ac72b45a5831e16943e744fb92fe06a44a3413f8c960e9405282cf058a0b4400684b3031a13ec09f88951136214441c8555114621fc8db8a5f10dd21fe0c8800706b60d2c111809290df06448db86910b5e01cc7be413f8c9612cc0c684fb10de00341d280a503220b14168800f10ce21b441c86490aaa21dc43f8513027e220c42b91b70b56034434881a9208121fe0078867031e21cc06a81190c2a220a41cc51b0ca12016244837e89f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18b2237c0e10e0e1c448ef920f0196036412f8453026e054416a8cc8819b02fc07b815b04c209a486481a3037a03841b68ab10dd61ba438886c7019a457423f829101b9056e0ad81bd08de13cc864415b9fea4514828815b0aa603348ae82910a31154e5b084710e090336006914520a23fd422b8ab10dd21b9c3a187930aa6432421280cd103a44aa066c3710886423c1c185792272033490f868f1f1115e60158f8916aa06322a9cabf1fe9146612d876d08e31ba4558446f9fea09a48a2905101c206f40e6914f03720a1412d876d070a1c3c895847d01b9056e1b686c519b21b9c14285190371033675f8069004600a4794908f228a3fd482883f31696033414281b9037606f4070800506e2115c2378ab100c21bac09b8db4819b3ca41f980e1000a3794066915b243e115c2ac826104d2099c86481a3034a109415281bd02b6453c8ac853f1562181437586ed0c5e1c1c388920f0fda154c06580dd01b2114c2e184711029156612d8adb16c1149e1a483550441147e22e84530f62485c8f485788a3b068428cc1bd156113fe08783a489cf04d40968309029d0fd647292a30a1a0fd421e847388ca0dc20d6c4730359133609687cf0265132e2b5916889430d541ad827a8917101c5ff8b4c88e701cc009446f848e2dca231c50111191046280875e87db083c52582088787142403a85b717790dd6192850702d10bbe1a48355044d04fe4b2813f1f6d0a062cd8cbb0b3d059601680251e45051e1478ac8818f0c2c08e40a397e2078405440a184a6156204fc55518a902762fd8658808f0c54188809f10a2027404f8311062a0c5c1a982ef018e011c21e8bc50a0a2f4a023cadf01462f1c27680470d7a0282023c42d008e20d2063cadf018e0d4c0a2c53101e1011e02384431785028e5e384a10932147204ec3150622027c04e80a188922f3204ec09f08860c5418880a11796027c04e84f9028d027618a831117860c2c5e0831715be02845e5810309ce1af404f842d03020bbc0518bcf013a2cd41408a29008e05940a2928517910a06225809e82cb1af40c08047028a1a1491f80690f1a207c2518a7c8147027c29883530bf60e4c32c40a1813e14c4050869508d5028604f8443062a0c440508bcf013e14ac18b8adf06a62f0c27880a302ca135c5e982810946475453e428187460c5c18a831115be2f0c27886bd013e14c4295842d03020a042458373082e2f1428285ab08210a0618a830b06222f04190831715be2f0c27886bd013e10b40c0860d05020f2c5e2850525610a0618a8311123e29020b2c31506222f3c5e48bd309361af404f842d062e0c541888adf03020c2c5e083210c1e14040b292ae81470c542df809f0a560a0434d40a18b7e027c29583150bf6028434d80a30503167c2b784d682cb16ac0a3c43d1789028e29583ed09ad028618a8311123e0a0204fc311062a247c18b8adf06162f041a98355013e146428f84ed09e2139c5e38bc317962f4c19080a1179e12bc2fd818d10de1964286860d0a8e2f1439b8bcd0b56490c42388030b9615d434d866f24b9028618a8311062e2b7c04f84e7179613b45e385190cda2cd42878464813f0c5c18a831115be0c2c5e0835305de0f0c51480a1031a1cac0518143028a011c5e1809f001a49341b780c6813f0c4418a8bd305de0c4418a830b17820c5c56f8181078628a4050818d0e56028c0a2803f008e2f0c04f84f50d6e051c287850d06ba2cd45e28bc918260dd4219873b23fa2f3c3c586df093212740548bc714fa2f342fd85550505051e1778311062a0c2c5e0831715be06041e18a290142063439580a30286051401f80471786027c01e84f51796199c0b284cb099a051c1d18bc90e620dbc28986990d2e2f1c097845d2161059618a831106aa1f2c55380a90fad027e0c684f51242027c0b28b350a1e144c5e58bd317920c8433381470f0621243af8cd882cb063427a831f00e22f1413f850d17922f4c5e586b70cce051c3e587c50f061b8c3c5884902ca11cc35741478996113c1b78bc681472f0456f818d0e5613d4394927123fa1f140518147166a0c7c0388165178a09fc2868bc917a62f2c33386af08fe132a0a3c4f50a1e14545e58bd3178a0c8440340a38e521f148fe92710e662f0456f872b09ea06043728bc90d822cd4287851517962f4c5e286b70642199c3578433099611bc29340a186220c541e18a29062e2b7c1858bc105de0d541a48529092e12cc25384b50d662f3c5e48a7d057a028c03480a10f0e03b4023871d17861b7c0548bcd0b260e5c94d40a38146050c396871b0e3e05ec59a40a381ee20f2050c311062a12d453e84b3179e0af435d84a717920c5c56f86b3092e14a40c0830b17820bbc1aa834900d2051c05080a309fe118c0a144ff8e5a1cfc91f871b068e1e3438f831d09fe2cd45db808d1789051e25a8a7d001e2e5c35981470e5e1b7c07a8bcd0ab3156455943c3862e0c541888adf03020c2c5e082ef06aa0d244158a7d078614a424b84b3094e1acc5e78bc90d760af43ac800d017a02ec01e81470e5a1cfc399871b0e3e2cd40408083176e2f1418e868d09fe0d1c5e68527046210bc5cb8bc30ab2164c8ec4759857a13dc231c0f701f605dc59a43c386220c544158a7d062e2b7c18582ef06aa06341e1881b017a01a4006801b172e) (ReplayFast.packedGroup 6 0xd461a890288eef1ddc134826b20091dde5bc8fd68e37183c309898c8cdb27bc30a8988882312cc2fc40eb81d2039c075866d03220a8c82b8981130623948a5847d089e261420891308cdb039c336467193ae273422789de8cdb127482b46019462418a24ec28d0245104625a85f881d703ac07480e70322063c151898320ae23943bb8961148a433a15bca311f1e44fc29a914b08fa44c2075c0e901ce415c0c8818f01a2035c146889f217e1ddc1a8896a81d3039c0c8818f0cb6238447882a311ae0c9c30a8411108a1c6c15b80e911121c5c24e82af0cda03ac8229037038609a446788d5058e1ed2074c0e711e203a446f88e103220a8c46b86150eee235482b88e103220a8c46b8615031e0a3485f835184d204fa15bc0e701d2237c2a185410cee00240038e2503220a8c46b818f04b22354300807c81d323c447080e703220adc07488e3089e0a8c470819111ae1854889828d20cd0ade47888e101ce150c2a0867711de0d44042846311ae185415b85e10bd21e2446a42b788ae150c0c782b70f6a1822231c19112290d46477845711c2150c30188eb0bc6183c15bc19122420a8c836828d11ad03a600488e1093223c40738191000e196c3388e2506422334475860f08c6211493e871b056e23544e0888905461c5c1a882bd20ce117407449c188ae287a466c18f0bfa235400480070ce23894466825911ad0b46168839106bd233607386c183220a8a276c4ed09d222fa073c0e7250e15042a1862d0322021414e832f13ca19fa2c5c5550b15039e94380850a8618b42a080e7133a19fa11fc1c31ef9039e0c7928713ea17f42a1862d0c1a0024003865b0ce2287418c834d066a025c11f8e2511c223c446e88d511a6140435785b7108e200c07388cf0462036c3ad40e7810a06440c781e70a8e155c07388e6847f02140c8818f047e18f62ad81e6847f18f40bf818f0bfa08fc4d089c112ee245c4ae823100ea34d44d891fd0d8203dc07d85f3119908fe0bf86b70f9649c45128a29127a23e44ff823f046e25442ca891a945301d42db8f8a944b263c4b38907128e08c44d84a1da50e02142a18e270c5927fe4a089b111f127ee03a8f8a93ef01cc7c549f5a50e02142a1862d0a8219dc4cec32f1c4d0486090899c93cb143416745818afe16044f247ab8f56250a4d4c43d107320e44accb130b6e16bc4f447ab91f224f448d885f0f5625623c4c18f0f11134e269818c933b0c241714103943a040c07d88e28d7b1af435d89e09243287c303491f8a1e0ccc09381788ba308fc2e84915865e0a7a472c15108da1c5c06b88949183093c2eb48ab8a160632421c47f052a260a405c80b13fe27dc03a89fa8faf0db460e47838fae20547ea42cb8bba15b434986030f060b2c421489994624622446c4b303192146286926e908719dc18292a704f120f613581f3191a478a2c3c5610b0d20d614d8299023920ae1f892a08f27131c65f8be68eef0b248ea46e787b201ae016806a86cb00cc0c7877700150a4e16680f2851313441a142398d260ff207ac1c908fa20741b2879305260a2437391e90fa6004c656819b0a9e08e407a82f91a7920961b491d0903f02444128092902b070c0e68fe4900f09b487248018a5230323ffc1bb03cd0b7e16f86768fdb072474e45fd862217f21e1c93d06520f0a2c5c58b0966021404e87ec8183030406189688ffb094c0f347ed8ba6164c1b847d79ce229ac73447cf8d6e38ba168c4b705a2195a329c1c3038a3af2326c2191eb119162f8864d1d6117c60e181c51dc9162e32286530bbe175c1aa85f10b161a8a329c6450f9e176c34f835315ad162e2c585448c8b191432985f18be21f3e2a2858b0ba519161ad929b0b1615142f886448eb71adc190875b136117f616585fd04f51f2e19686ae891b14ac298848c8f8b009c5d147b1a386355a3c6c44503191e2e2b883ce8f0f0fac0c6415b8ae22eb490f843d02b51e0e2ee8cb48ebf143428780968eb317742b68db68e7f0f3c24a837e8e67103436442e786da0b9a398c3690a7904160828037077e10641b3472f98f23b02394c3050df638d4394472b804a2e3215ac41d05691a9e35380608e532df408e471f8a7e181a386c43d08960242382ca57081a3632372c29515e11a2e20c83d2821b1454046868a81b7375400bc1831ada04340bf80171b8e036c388879910391b8e2b5854a821b005c6e3847d1ad903263748704802f0e1c6a281830302061467980170dd61c1c0648d6704c209a422b8d9b03460dc40d28aa50676043200bc183030a0e1400b8ddb037a07240e68dad09e6366a367c2c307064932359c6e70e19043608689f48d3711ec5d8837b1806179c5fa46999d721a3e2b28ebe8cd70a4433544478c62120c1488aee815f289c05d84470b3d00be01780ae8d1b131c26491348d0b157c29e466f805637ca181c37f07020c0a336c2af01aa03a22e5c33105c10f0601983c0891f0c1424745c38a1a10ec0c640cda28a414422b80cd15c244aa237c2f10f01033658b908f1fea414422b8385229e0e1c75f80cd21fa07241468ab108de1baa228c6cf08a116fe2628453005a0db436745798012369a2a9c3810319056e2b883bf06de133c1ea40cd817e03dc0ad826104da09a48ad90c9034606f40668ab10dd6483c2378451050a0a44236915d0bb6)) (q (ReplayFast.packedGroup 6 0x89441c8ff685a70644169822510721c6a169c00704aa165402f82d30b02164c1fe42d394623cf2110c14501ce150c0c880070a820d2c1ad808505a60b0c16486290c9612d40c6851502da0dfc561864510ee19b4110905711321c6c41c85d50b2a164c45f88a70f8602bc459c5811e5d229e0c880070032017c2c08f351e9a3c046328f1e8e3728c48ca42d385a6192e1a980e70696490442a817685a7192c07382d30d261912169c18f00fa0b4a022c191031e0fa43c189131212216445985e7008a3bfa169c085114e1c6c16948bf8a861a4c30248a78c96021407382c1058e191443b866d0d262276098879f8a8618a445688bf114e224c44e88950bce0fa43cf48bf917e26244b089810bce031480f48bf8322063c06a904512ca046406088b8915b274c4c189c312d6179c4f6879e914710544c489611302179c06290051f7e120c80f46138a8618a40c8889f114e224c44e8895143e179c3099181235211f44fa464b8c960d4c0738877256521562a185410a1e19fa1f4c9ed07d22272325c0850c961c6e2a181910cc71894151464b8c9602141a9835b069605140738543032215040c786290cc61454287867f0cda0b8c0b6822110a9198e1a580e702f61c6c0408663028a192c04285430c520d6c0c8818f0cda215682b85d5107215748d7911d21e22b9c80e471b81ce0d2c0bb8663158605140c6818f06a60d6c105800700be0ff495046638c9602141a580e702f6020c00f85430c5219b4331464b831e0d4c1ad820b000e039c0a282c70c961c6c03280850a861914351836f0c0d1ffe0c8896b12c20a3c50f471b86b6006c05e464b858e0b042a180850c5206f40c7835306b6082c0a280e70322001c02f871b0a2a192c2c0866d1e2e3c7c7848f010f4b0a34103464b810a150c32583fd18fa0efc303471b800e063c1a9835b0416017c1a5814501ce150438d83fd07ae2b0c26781768e37001c0c7835306b6082c02f8543010a18a42c0866d1e5d051622481448c8b0d4c1a585430a8219dc33a812705c5051622581448be3063c865414d8c8a17c485e81c921d905160738145010a14c42a1814d0a8e195c31683370f4a10f438d47a5888614c40a28085029a151c04e83708be721dc2f9471b8a86064400385410cee19d4093891f2482024c1aa82228a03150444185011b010536221814c8a03150c2a085990cee19d419981271b790b862a1854105c2092c33b8315023905e60c7834916a105360738145010a14c42a1818f0e3618b432a888302f208340a685811e56063c65e820d0b021e9434489a90322001c2a082250a0201a41e98f23080e21b44dc89a50afe25c23d2c5430c5a24e4496892f124618547a487ff0b56140449345818b021e94492414d8a86150443b814d0d2a0c2433b41798a56001c0c7806300c20c4c43b820b069a090c42a81789107150468348778a86150408b81150cfd1c6e0a2808501ce0cdc7134501832221da0a2c0e70a861894280871b0cda06448b1843d10720ce4111835b028921ee4de8549137121de04682248fff24e449785ad12351c6e0c8833724e519b638d866d13a5140622585430c4a14ac073818f0a0221dc43d839d0d5622fc0bd834b069a1ffa43dc52b0322063c35588bf02f60d2c1a681e48e371c6c4eb8611130521de19b8a5a8d57064419c8a608a03150c3128cbd085a001c2a0865b0dfe10f422183d310f621dc48b8859121e242c48389030a02090430785ab0d5645fc8ca884708120d6243bc6ff087a21ec2ae85430c4a06440c7888313d2274443b88a30c1e003c71b8ea7038a3ad2441c6ff087a21ec2ae85430c4a15244418e37115a24344f0889a9107220c43984590c1e27862d591ae90f715744f789e110f6229c48989bd001e16ac2f8490d913e22b430788a68be306440c78ea30be23ac245fc00710a9138e48988591116240c48684a309c51e962c087a51169215621e80928b032154022858090ab215402488be94db219c12c886889c706142714a6b930e266412c896e90d7112c03045818f4a21aa2bdc5810af51e963d2804b10b927fe05582410466254249bc1910492088a421c0490afe052a2bdc92f0af624da20ac0d513fd0d6636f87af1006029c20a83df06b1028e0e180a2856f064450f82b7031e210c241828f21a645d40e288fe94c7415c13788e494c30914111485794c2234c039885694c301d4038885e94bf06440c79041206a070c7424557810a06440c785570ff929760e28f70949706441124a47a17e073488c40d791fe035c4674a45824619348294a29800e023c2208096944b0a3c09148df91be413250fca61143e443423e9112943f11fc2419106943b0a341488c2b08fa44324ffc19106a229824fac28f20d927961479066848f06440038223044a091c04848e591ca1c5c44449cd91a6034c44749c1896a063248ac6531d3a072486348ef88921572466c191031e23340e481cd1ed123360c8818f1ede070c7bd486f82460d46147905681d7408c147902681d30a3c1a840e781d203ac073819102460a3c151898281d3039c0c882a301d11ed6843847b211510466b9878481d303ac091828f01d2039c2a185410e3619b404288cd095e21bc33a84110f6a237e23d847f209123364c087b508f611fc2279049082226123dad04d09062394168c2d1224d) (q (ReplayFast.packedGroup 6 0x3bda051c02f0a86150412780a300b6015c253844b031a142c217867f0b2a2034441820b82620dc20e9c28f02f30a44820414b91ae25fc03a893e81ff241c03a88ce814700bc253802f04fe03fc2a383f9062a165408c8191000e063c0488225082a20e47b88f7d029605e41058ca306b6092c3db829f1f620a3c4338987014623fa0a5c1190322001c0488225082a0fe42ca8839031e3dc407f8547049e00f42ba86931f5e09ac03e82d281ff0fe418a8595023200bc2a18191000e063c0a5824b03ce0b04105834b010a1a4c13f809101fe1054313846d0322063c41c8fa91ee23df47d78f610c3e3ec20a5c3f90b2a00bc0c7814b09c60d2c0bc86930cb2496413f8119005e0644003818f0122089441c83e903a5138e1fc8315049e046401785430012001c2a084e300ba0d74096922689c7280c1fc85950296133412781190506007c41c8007007a00bc2a1854107a60e540c684f50a1619fc6de80f70e6a0e1c141800d09c613c437b91fd0a02251c46e806f196d1406003808f0322063c42b883f14ba3ea2271c007011e064442f84e310d913c64ff8433087226e2271c8670352215c41f44d994da218a266c27f005d12fe0b086ad11d6184446b414b87f20c542ca824f007a063c42c84bf0486052c10544bf921e10e41208119119e196c47c806f014e1bdc9388b2502c2245a0a5c3f90b2a0464467824f007a00bc0c880070aea052c47c822504fe02420a5c90f10b201bc0a585af04fe241a1fcc42f031a11241fc42838322001c0488225029a0a0c4668e5a87f30a04127842f07f205e400380610243150c2a08675024219da0e9c55d04fe074a1fcc54107f2166a127c24f031e08342cc8280890f121c0c6442f805e150c2a0850b0ce90a0601785430a820d7433a424f850216541278a0f085d129624a8370885f15042a1867687db11240c64281831e083408c802f0a86002400385410b360c541f6834d0502142c33f82e3198e04b220ac85711ba21b4037894686b3001c0478191031e297c1ac823f1ee10d6642b880b11ba03444bf4281805e0a04193c4a703190bfe46c886900de2502141c8570c96251a140c42d031e083444185430a82166c18a83ed0942092c11681190502001c17f808f005e064432d827f10720c9c1ac8361073a0a0c0e983e990ae3ea452e8f7c83a706440c7896710f6074c87643598726053211fc23f1cc50c9e41c88cf10b2241c47c89171206243c284816100ea0d64423414d8322063c0a64301894e00ba17fc18f062a0932170c44b03190b7e0608ff685a7218c4b8896e856f150c0c7860300f90ac621f844507a5011602288fc844300bc2a086930596360c2ce84a50f1901fe146828f00fd058e1ce81e681830fa406088b8828b144c5754119805e144c25383010319039e0c8833904450206483927f09c500be073814505a606340178b070a82150c33b817706920d3419b867f01020464384885101ea18b42f98007031e018410488b28233150c0bb83370c5a0ce41a6818d000e15041e987371072458c07ac4b30cd90206073802f0a860b4c2a08b0709b219fa025c97f127e16dc4c6402f828a0b4c0c6838300960514169818d0442150c0c784b5096612b4017807d04f21a54301402f83220884073802f02d60a742a186070c2500be01782d3028a0024003842709aa1332025c87701cd00be0a282d3031a12cc0c880e70c8a05ac110829d158603dc0a282d3031a125c32d808101ea21dc08c811d005e058c11c804b13a6230c4eb89b5125a12fc4d341198a86150434a82de81eb02042a1819101ce19140b58221053a18a4034837f000e063c33682e105621af42ae8501140608340498839007a02b488e917f20d643c472191a7235e03d477740818a860644073864502d6088414e862906fe063c336808124b204641588a03107245fc52c906a8563150c2a08595049e0a8433b41198a8618a4336818f130625ac24e811881030644073864502d6088414e866d10ee0514169818d092e196c04089d31306230c4eb89b5125a1aec1588181064e141417f86af108a212c93e8c4b0c7e08b411d8547056e174c4e840818c8a039c43b822102d6020415b818f0942064414e866d028a0b4c0c684b507fb12b43cf42b78a861504150811d0d2e19da040c0e710ee150c0c8864502d6088414e862900d22b0c1bf80f7028a0b4c0c6865b00960ff401788c925220e5c15b889880970dfc0c885430c52287c3368497000e019445388a30b02020420a89331196012c4d64415800e01941bf8191143e228c24b86bb0562105449388b51236249449c850503020c8c2db842f09e24aba20ac37f115a12d420a8886915b060417f804b134a250c4d98505064616dc11787ce914f26244bf898d1176248c4be84bf8d76141421784be91470a3478448998a8618a41bf88df20ad184e2a186290c26228c456464b8432048a322c14505a6063432284b3250d03061f480c11125191632280e710ee0514169818d0442192c0bd8349096a22640a282d308c922660c68543031e09e425988558c0e1e7a325c19113b91916073814505a608840c8860d13ba223433642d38442051407385430322001c2a0818f0a521454287885506fe0f5c33a833306160b8c08a929f02da0a7431682d30cda19542fe85fb0ffe09bc1f4809f0322) (ReplayFast.packedGroup 6 0x8941fc40a7810201140518119031a088422180070e1a150400383d30322089448d8947128625442bf8381064d01961f68081008a046401780070a8214ac27a850b085e093c03284bd0eb24a4c2ea88d3012e251c4ae834d045a095419682e310be03dc21981670e761b7c053803d047203fa059c3310a4902060038119042a133404b80b3005e05640c6850b00ca0aac1fc802f008a142c3ac8065000e17541a687f3029e0202155c0450eb2001c08c8215012e150c0c7836f1f1620e46c385d306b6155411dc2790c0d05660038119042a133404b80b3008a028c29582210886001c2a083d301fe112c03140ff831e3dac7c18f8907b63bca059c3150c96088c02280a30232001c059818d044203fc220843b00c605641178f2a81ff085422584148167048c18a864b042a01140518119005e1444285824f0eb203fc0d481c302963b0405988d100ea249a059c415045e3cac0ca82d30166123a111c045023200bc0038223042a08ec29585110a16025c3ac8d4110723e2c20a825184a2006c05d423b8446085408c802f08da001c2a0818d145208ec15584bd097213541918f8b0b5214045858f84864700bc236864b2122451c0148dee862b192c2f842ab805e09fc15542b183e63e22155c23b0232088c10a818d145201140518221005e001c1708443082a018c15582b1062a16bc493845900922692158cfab1f3a0f6c795423b8232088c0c6802f0476028410a8a2911ce09fc0c8818f137201d436e8389071607a211dc3250319088e02280a3005e001c2a08223047612f4267818d04420c8c1588950864706340038541097a246c19189470b8611044a1885f00c615fc0248f2886470634003854107fe385211dc1190446234c051891b008a00bc32d83230a5613d4288850b128e1d644ae832d1a82254441c823b08621ac442386df1006173c2a38361090215fc4a143618322063c0f4800d00ca10bc2958045047200f4055885f04a201640f3834b01010c8e191818c864f1b741939179081645ba193c40d08124632191c191031e0e541c981e8844704640c88007044a09141118331049e1c340c640af815e272c2f18972815f17a44e54081823200bc00480070a160c8a032c42f0616093a022c02f008a0194217832680cb01141f4835b03220d2c111806505860b041a9802f0146046400385410d4602041b0859f0bae09fc04b839b015d12fe4b385b712790d860c88223014604640178009000e150413f8097015e02e41b0805906ba0c8e519824e81030fa41a986a306b606441a5822300ca0b0c160802f064609cc08c801f0102164c2ae827f000e023c0c7841510720a0c7b88faf04d623f2040c11907d20d6c0c8834b0446001c047806505820b0c00f804506a600bc139865b04fe129c20a818d0a16093c17180f70102396c15581218386048a022c3e906a6028c2a080450d46110c25f404582320fa41ad81910696088c514802f00ca09cc16088ef05861bfc29883230146001c0c781210f8602d423580c10eca1e0c02243e980ca06440ab83e8897f11242cf43e987d215042a18065023a0cbc33f802f02620d5a1f4c0650692389a192c443005e001c2a0827f07a50c8e2a18541031e128415f848f04f60c4433b4065805e09fc03243158c963bca17cc191031e091438c81e4845f07cc8ac415991a201bc42e4065823200bc0c8800700ca0894123809106620c8a032c22f00ca2b0c08c80a30cb60c5416a8007012e0aac7c681590e020be218ac007012e03dc18a849d1eb10c8e12782e0862b235c491897f12f6141c179878085f30be44268c2885f3001c04b8f590e0206441468f7706d6479a155c18f1ed508be08c814b031e08bc12c8314845f04640a5841500ca001c04b80a3045e234c4a38941064a0fa425f82f906460aa4155878905a512fe051891b045a08dc11d82a111f2254451381e30f710fa64a3840d023210540038097031e20e451382550f720e4403e877705a50be648d818f05f20c52191c11911a6141c0bf865b0f9e2572117c11902960194051864b06460fa427188d1045e12fc49588ce897f028c08c88d1082a196c12882a10552021416682c711d6222416986bb03060be43c29271097e23c2271c64b0232052c20a8065000e025c0518075124e138c27882a1010a141400d8b728a0b0644483855d035221ec88b44f18c9610540c8818f04a2128448382d30352065485e44e38322113451382550bae0a840f18907003206a444d80d120810fa627888d880cb04640178065049e0fa427144f180ea263a271c065000e046404b8f8b09c613c4469893f04b224f47b280fb256a22da278c18f1f1a3dac135850109e216d451e450186da3e12278c123031e3dac61487dd035247a455f8f4e89c7063c4278941131e16d47c691e71ed50fe641c8f8a87d30b8420a431580fa0b4a170c4a705c1093e01785430a82142c33f40658232028c12783151072001c04b872100ca1a0420a85811de50c561278315085e20e418585930d450c5601782df88860c9a169c93d12ce01d446a42818ce60b7a127c0a302320b4c1aa830b06120a0412742d3805e046405182e306960d343c484a7000e025c23685412566093c1ec844306ba0dbc25e82d3082a02ec00c82de85a73d9c3808f9d0cca3e8a127c007012e019440d84150b02)))) (q (q (ReplayFast.packedGroup 6 0xe92244c38119620632233c14906e110ce0248f2487970db48a341498d6205241e5837f0a01104e1b18ab50d410c367d18fa70d4a3e92107d221061a083a1f5c8a5115e16b444843cb856a14020a4c3eb0c620db41b48149224d0f0659090868293121c0a4435d839a072486e84f3221d05261b6914307961abc20984a70f0e144c1ae85d3078210cc0a4836d228e45348a58651229110ce1b689f30d420c2c09784328293129c3c3851306da0d741b783c1192a119c01c8149011210ce8a3914d22962e9484543cb894e104c3c3836d0ba60e1c11186af170e4a740d181b9041a450c8a283cb0cea20dc47b44138ba6088c357836b06da460c24484131c2610ca2e9c6af06d60db41f991830ba61222219c36b06da43748c29183221e3cdc0e281f3041a23da111c4330a020c0c1b6850107821abc1119145228e453435683811a8218c48a185c113b6199c4f54631870a1402111c36d07824534280837d06da451c3579145044608348628675125218c405089308c6316ac49d422386da14048a386af070235041118631133626442d589a2844714041c0836d209a451c0de846d034a121c8a586a50c7e268c87c82230e511ab61ab8381092918c61258c76894b0e0425283d08bcf063c0c881e88bc732043598ab089c3206424fc713190110ce1b6836b06d245b41c2843289130db41b591890d5e46141e0918b230e170435289ea88670dac1b4836d22da0e1c1b5836d20be460c35791851da6401c71f91870f42038436e4413a5362c8c56c43c186da0dac0389134830b24c449a854911ed01c628085710dca1abc1c083850ba6121c29a8489094e0f040c684f50a16144428986ad0d760dac1b68369070e02cc1b785e30bce271c43c89db137623a424f818509c210cc03887d10f5e104a2f1c36d23363e8479f8edb0136178a2f3c6f90bce170431891a08bcf4694318919889131b9428085e70d5e0db41c083850ba6278c253818d0a22144c56189bf13e223b42d58fa320ca054c85144878912121a37cd1a3234e17048ce45e7870212a40c68489070a2eaa2f1c8710bce178c4328dbb11011a8e1ca818c808f011c35146f7805e369a372c02f1b4e1ac236ec5c111491b3601792a48d7b07140a341078972041a328c6a50a8e18c432889f08d5f140435786b186d60db489a46af8ade04a41f88381092a0df41e7450186d21402356c50b0a220f3a345c0370d151a76288818c8d2f0af42068bfe8d0332049118d768c3f32f430f467f8046393a33bc4552446320233ac1f31e4919968a68683229119168a28563229918fe14a92371c7a186a310c02300523be2138c271100d0ac677982b11ed5187e1c6818c89ef07540eb811c839f09dc08e410587e220ac1b8810508d5050e251814309ee1cb40e78afe8c33066c619837887b70dac1ed4613805610241bb421188f61cc490b82108bfb11ec22e82208bef11ec51045f384322ccc9238c008b9f07cc79545c3895622aa063c331018d16de47c800a80b7016c70745b5806a025a2d1c6970b390ea620683a88b37101c1d443cb9d4242dc2a381e921c614ac2ba85610b82174c2d1859b0796439a2d1c5470a5214ac1d043cb83920f2c818459b83922d547b6836115721d321e5c9110dc90c0e1f9921f06061b6c1dec4ad08350c0e1de83cb0605165690f8bad095a164e210818c8b1b0e0c402818c8b172c7c40c88130e2603762fb80dc8b03131c3d1457f88da16322acc1b9037a1392292c0470d39005663580148927124c6528d768a3f15842b191b08a0f1e440ba851506fd062e0c58b648a0b18c423f82910c3235aa218c025086114061b6912689f70fcc5a544f186d600ac5434451851e1142240c1c50901138e23f829101bd12062408abe899b1db412d44bd8e822afa247c36d0ad21d5a246c45d09f912063698748822700b4089413b86d604ea22cc28f038a11468fa8d20888b0a3c550444186d615943f3443b9876033a218c1f3239d10be22e855887db188467443e9a4561c1c5b043db80561b4a1b0c1c917350d6e135819a865b144450943278892162a0cdc1cd03350bde17b86f8864b0db45a040eb970603aa0adc03302b50c8e1b4870486030db428f42fb8ad613ea04ac52b01290b8e2b58afc815f115c05742bd86d2295a157c8010b850aae28487ca8503176c5d7410f806e043a111c32f24c1081632185db0c060c445d940f987f6081407c8bf9014249941114251841a092c6d2424f8896094211ccbdb036d088e0d083710fc602842d1422186da11420b3c48d092905866ab9090823318b4313848d0a2603fe254818c8167112c05b40a7800a1c3493640a384d23dc204ec0e10dd21c3c5588d1501b902060f98d5a80cb0db42b183df004e1b32022c2af057a2622017c3010102112402280a3005e360c04084cd00ca01a408c818d049e027420a82550ba902760c880b2805f0204266806500d2011408c802f03221114455818d049e1d642e9839b144e02cc20a4081899a01940348081044601140518119005e06440038541031e196c053818d0a1610bc25e8759044a23e448d88d3128e254420a883912ba0bec2188161108e200c2e685cf0afe151c2a4894312aa3884042809d0bfa0a02053c4cd0a56029a032c02f04fe04640038065014e093c52780fe82b30cc412340ff8322) (ReplayFast.packedGroup 6 0x150c213848705870b3c312429f80ea088c0178089083210cc4ca422d824601d41ff802f05b60f3420c85f31f2105ce21e80748207040c03a8a4b1eca00bc84b8123011211cc84882190459054e174894e820701d40178089086e088c14f8153132a0b6c21e89c10a2a040c46292b502e60b0a21bc075086e11cc24482db138200bc7c880750322145411283cd0c96119c469448980ea11cc091802f011206444ca82251282122426385a522c912260c88651228d11ce2868488886f00bc00385410a56136c65442c392c62354084896c853f00bc044818f16fe434486184c9132905ce1348ffc80eb01d40b9802f09be0ba44db4075886e00bc03a83c102e60a7c7b2840921110a7e01782db228210247c84075853e05cc1bf851300e90a7e0b98437005e0a7c23982db22820b0c7c84473853e05cc21b8f6521120b0e20583cc853f00bc0b984dd136e0ba40b9c541000e0f5c1e9843702e600bc2a1819108e6170c1bf83c1094a0b0c52583cd107213942aa8625053e0d341d28d8689cb001c1d287a0894b150c3168419094a12744c144a588fa120c8a54437800e150421b83d7091200bc044898f086e001c2a083d714962504004850f142a27ec7124489805e136a239c0070a823852234c1910c7e3e7221bc02f0112002400384691c4a0644112843688d300bc044830d005e143c26e4467824600bc84b85a50212253a21bc02f0112263c4a08a1513f510ce017904b204a132482c42438322090a20cc02f204a0b6c82c43cd805e424416d916486d327344a5424382ae2d220b9c243005e137c09180750a0e1e440b9833706720ba44508985139e03541b44075805e137c0448075061b2654174c02f02a6271484b41538d1a00bc4fc4075805e137c03a82db2282453482c8f91098a054c4714075824600bc26f81912116425c81290891eca130c14689b711c6261403a815713f9090e0918243005e001c2a087eb07ae136c28782e90799090e01780070a821fac1eb84db0a1e14ac1e9854303220a8c0ab86251692090c41c8f8b061a10521e6c02f000e15043f5837f032208941b4436d8cda415a1b4c02f0112414c326894712820f042068f58861b0fcc05c42e98e2e0a344728a9685bf001c3af4299800e0d3412a8ad0848715541f885d8845b25744a786671281088e01787f883df0b7c1b841ed88ae16fa0c3c04923a1061602484e48293189458a862c8093012435840b78ade1682038c469243d01261b4836d224e012420f8037029212946c54049848601c4024822306fd01261c3804906da061c0dc81ed044a218447d8303070a08b2059c1ef06964a0a038c41d02920e04239404986060e1c038836d01663b8c7d38381030e3d1405b809b10c206140d98048830b0e1c038836d01663b8c7d38f4501360e0405b885b070a467c0e481cd222a13cc87440b3830a01c414c8381060602dc05981b309e60f343579293070a0c3429b82e8861b0db41868879110a216c37c86a52332073487143cd836613cc1b6837f070a0e0c3f0929d05d20c3443a887d10f2221442d85490c1e4672174c36d05d23b6c48c89eb0a9227c2186c36d0832026c7d0830d079a3db220cc36d1e863d0479f8f130d4a0f360e6891881670a641c08303016e0614038836d030e299c059895f10c20e144a6830d05d2026c62a8f430c1e255a116c6b3045a026c78d81c91e7d02ce0c2836d030e088c18186e111f6257c44882e9001e02cc43042e99dbe1a947704185830a0a661128243030e218402488fb03da0e1c1b68385045a003c3678890845b3ab476d81c51d4107b61c3836d030e05241b881a10702068c1c2822511820ba467b88fb10c2254c4ab88910a92003c76d404980e2061c0a4833f05820e1c4a28861086e0e140f681e9045a092c0c98371034a24743f180490f5a256a121c303070e02ca0c2c29b030a093c71581b6830b0e0c181829b030a090c1118488848705241b681b7120a216c1138243086623da0c2c38306060a6414d81bd09e606dc1c382ef044e49342908243070a10640c286591bce15bc1e641858a0206f40a4836d030a22a44d7846710f914060de814906da18bc2a4818510f226ac4528467809230d220cc36d228501c60388466879b08341b69147228a43148a18675184501c60a4857100e20ef41e9407180e210641e6837e883305241de878a87d700cc35343cb85b609721b5c56f0b4d0d7620c859284570dc44cf8425095a0e820c3c501079608541b68187036e08ac35686b084570d741c3822a86bb08541f5836b083e307c1ae851305c10fae6c5836b830e08540db83cb06da19421aec215030e06dc1e5836d17721942115c22b030e0e141e5836b06da0fac8c18ed306ba2442359cf791cc207247d043eb86d60db48c185c12309061e1118cbd07060dfc0c3822306fe0ed410a822306fe1acc1c3822b07960dac72f8aa51ea20fac0708f5a8d670f2c0348a35049e1acc2d6888500de23ca359c22b10f201bc474463f9f06086487b422b814218fc11583850f421ac41e5836d0d5b043c328d0f904323e12115c36b06d244940a483cb06e2112431f836904561944232422b806e08ac7c046518292112431f83dd0f42042c2ea839b03421fcc1b68369220e45dc7998ecb21a607cc0e188f68c7f085405081b68c63113404945d38066)) (q (ReplayFast.packedGroup 6 0x260c0178543032218b40b88173121605fc3368085059e027c28a80a913a2185c4a581a90b5a05e20bfc27f02e6242c0b885430c5a260c21e802f0322001c0bf8175096a0634054851500ea185c4708809129621cc04781a900de3dfa0bfc9cf003600bc0048007031e04cc4588a0d12d60c1c185892d13aa065432f90f282e705c42a1827f0c5a05cc0bb866d154a05d20bbc08517bd05d64e785430c5a260c017819102ea264c3339123051a41ba0bac5430c5a006c08a810282e710f400d802f00120644003818f02662834096807506aa14540f281e7073e06320b8c54304fe18b44c1843d03221434167818d0cda12d4256889f138605c446180c312ca3fa20b8c5430c5a006c08b810386d2415a078d1d5130103b6151826f0c4903ae0c680a900ea03c2073c66d0c0102a600d8009000e143428a8134813315042cf857b0af902260c8821309dd01fe4ce8075805e0d2c1a982e48037048c0448419051a01fc03a801b011a0ffc10a802f0a86064413f8b270782108c1f282cf096a18940ba401b82e6048c00d81c50386040c1cd80ea803701fc073833f01ce01fc122815d02e60854091808900ea01a420c828d035622543a687d302e20aa404282c7131225842518269013203ac07681e300361c7408188670dbe02a42a7409982e2048c044807f08320a3410a81ab0eaa1bb403a8013013221fa0b8c0e700fe09140c8818f165e4a420aec2cd0f51039e073807f01120f3449b815281cf241c073807f0246022403a8069031e0d241a5834d066a05c41e688ff119e054c12c828d051e0a1c1ba8ab311fa1ce42a3855504f649f448985e10c7503ae044802f01d5039e03f808900ea00bc003815d049224dc0738335012211343dc818d071a0b8425283c082bb01fc03a800702ee02440ae801b05f10576044815d079905de04483cd00fe1aac0aec153024602240178173038a070c081855d096606341ce80ea82a7243c48b85ab120d040e044802f211a0b6c8ab407f8112040c03f8839079901fe0448075005e15040bb815309b6253c174807f0a660f0203fc07502ee00bc0a984db129e0ba41ae849702e602240ae83ff024605fc4a58b910a5e12ac2548287038a070c447807f12a905fe22784ad1291054e0bb807505be10840a94177811205740bb802f079a16b42d4817f0446136c21e818d095a19c20b9c089005e063c0b9422380ea0b7c21082e913bd05fe1ff846d009202240ae8075005e15043ef853d2386485c22a82e90a660dec1e041778462040c0448075005e15040bf83c10a66088c0bb417f82fe08c60818089137225641e6417f820602240ae8075005e150c1ff827f175227443cb847b0fee05fc16d916b0c4a0b3c16f842102ed05fe04483cd04fe0ffc0818075005e150c84a90970c4a159c16785b905be199c4ec417785d227620b9cb7f20e105a618882b682af12fc4bb41038112106403a815702d20634044802f053205cc1ff810307820e34559417382460a340448075000e025c0bb83cd066e012a081c089020611f40ae410382460a343b0815100ea040c0b48007012e023c13f817282eb0a8c1b441738a8618940178255011206443dc861f02e905a60818075011200bc2a18191000e14a40b4809702e6108c312817587820a8c25241698112144c28a83cd083205d40bf4103811201d404283cd020605a40b885151c4e10640bfc49d009505a603a888d02af001c21f8630820701d4003808f04aa15543dc40eb94d23a2a044c02f011203ac0b4815712f605fc081415782ae01d20bfc16901d601d42a1862d02af05d40ab416981d6150c0b4862d02fd08b635d826b04ca310a0bfc02f011205a44bd8103820621ba0b4c0eb02ea03ac2a181690d8218940428e2682d300bc04480eb132600240038e250a06040c03a806903220c641a4834b069a0cd40b4894123fa1cf442482a313421adc4c9850302fe00bc2a1818f0c1a189492185ad1332325c2ab8281120209ec34f823112c60bf41594103805e0224075807502460a344bd810302ea055c111830c82eb06441518543066e1894042829c82af001c0ab8096820700bc0448123051a25ec03a80070a82040c1eb84db0a1e0b7c0abc335048d040e0c8802f0112048c146897b054603ac03a854306ba189404284b71c4e0cdc0ab40eb805e0224081894102ea14442898247066a03aa0bac4a7031a112c13f8075000e207a081c10300ea0854003833d04fe025a0b9c007012e28a434e4109946244fa081c02f011203ae4bd849d005e41648128089209a131c3ec899480eb01d413f807501d61454081829f045a3d92081c19100ea03ac1128515020600bc0448157148a2502075c049065a040c0ba807507fe00bc04484db01d6055c1e0815d08fa273c470810906f6425c8e186690fbd0576017908b05b645320abc009000e10cc44b40eb832201d40ba817301d6105c0ab82430a82001c01784db07aa022420c83f302ba0bfc7ac44178a860b3c31440eb805e136c196810302ea02240c882a306d210644ca897b132603ac50f89e5051e131c83743698e2e239444f432d82e601d420b8a50853f0644112810308320f34325836880a7014c0d74173824605cc03a832d00ea040c0b9829f051a088c0c882e9114226144e782a301a6109c28a88e28867264c0698e24884f) (q (ReplayFast.packedGroup 6 0x23544b581571126034c82940a3895e11aa037c0190036064405480a3050a0cdc14e835305820afc063816d031a02bc256806e815f150c3028ff9095a03040a78a55015e048c5658ec2818f0644151854314861892057c18f2199028e06380a90146143c0c6801b022e1b0c00c80d7092a030405740d78a86181433683fc818f02a4051850f0032063c03e83bf056d028e05480190a86063c063807d0c06119400d854302de189c03f80a2818f02a400c85430c0a031c29485130c4e19b4051846b01ad031e0548019003a006c0c7818d01ce2bac063837f0cda045409f9057095a05fc86d815d015d039e2a184a70c51031e2a1860515d619b444e4057831e0c4c02b824c8153006400d802f0a86002400380a9025a04d430b80750612214c1728605065e189c063810915d6040a063c01d000e025c0c8817100961d1c14782d3062a192c0e840a98152030e24a8356815f150c313818f0c0601f4017812312ca26244c5897b131a25842f28661204102a62a181910cc6150c1b4862906d9028e0c882a30012006c00381350a26031a00cc0190152039c28981ee8033150c00c80af0c4e19b408480af003219b40738543003a0dfc31380a90146030c00d802f031a05ec25a80eb0c0e04cc08b9057027e05fc4bd898d130203cc4c2413f82ea275a099c02f02d21a8400d8009000e04cc08284d681d700bc34f8821062e1e7a073c0af003202a4073866d0a86189c0848464815f02a405180190a86064471380af0cc6039e2898522815f00bc2a18353057e181c34f40a981460064057818d005e001c004801b018604ac18b869f094e150c31286c10cda02a408140af814602bc00c85430a16189436080c78cda0422061c02f142d02be00d802f0012001c0968135062e0b92051c019015e030c075818d069a0d2c1a4801b0a8600240c8800701460cbc09a850b0cc5028e00e801b0a8600240c88007031e189c073850b026a031c13c8109009604fc1478291205241041348156809700740038097031e2584025814b014505c64ae89550c2224fa0aec26912c10426078810881cf150c31380f106d2039a075c4ad005e0d2434f834b0032150c0c7823a818700bc1a4869f0696006400d8543031e05bc0c684ad047502be1a5801923aa00bc1a4869f0a862482054c5430962248200cc4b3031a00bc05486a1015e17ec00d8009000e0064287816f05ca04cc1b883fb029d006605785fb015200bc350815d064e021400e801b0012001c00c82e5023a04ac0a7824703fe030c12b401982e20064259818d01e20c9c00e8191031e0d340b980eb044a105441c8f7d1ee21c6c7aa828f047e2b220b9c17109660634193802f01521a8400e801b017602f40618a1882e3021400c839b18a9006605785fb015200bc350815d096606341938085003a006c0c888050c860e841b8859907f605c400c80eb044a095c08e816f082a0fe20b8c01d003600bc0048007003e053c50c881b069a0b94702415d89660634042801b005e00240c88007031e156c0f3834d06e20fec172814f1c09050e7c58127803a0b4c2f880f584d23fda051c0a31ea903c600e801b000e15046e240eb803a006c003816d0121030e2a0805900ae167a054c01b0012001c05440af803600bc00480070d3e02a618b830b025604cc04fc50f111902360f080aa8113048c7c4821922b101be057806f12d1020e1a6835505c901fe017830505c901be05789cb0bca272200ec543032209fc00e82a300fe02a41614045831e2454091401d84fe150c316827f008a03d40228171087a09fc0c6866d0a2a0074241847f05a2239200ec43d04fe01143368085013e06340548515005e143430b8c55003a05c40378987131a24fc2d68a5f20ca0e4423d905c80df02a428a802f0a1a185c0c8861512ba277c0d48a1f208e40f4820841d0846130c31f404582e209fc02282cf0a2a298a022c01d02e209fc0c8818f008a01bc294808302fe187c1c7828d148e0222041c191031e411481b808d038a0e7c834406f887a09fc0c68515020610f4075404582e210f40178007008a030c0c6850d0a2a02a404189850c2e235c03a8019127e023c43380f100de113c7d240c3873e0e3c82b81710322287c00e818f19be436a022c01d13120aec35d8171087a09fc00d80f7005e011444a8183010606342568981011a23944c680d712f60c840798985055e045c27688bb01860bd40a187c681e7199c22791aa81af006c0178543024e04544588854811b06440c79045206e070c744408384fe14540814045887a12d4079818d00ea02a200ec43d04fe035c47f81770cda415c022818d0a2a02a41b48075003a03ca022c27f01ae23fc0bb866d20ae26340b88989093606440c78529096a05cc44a88e5030601140bd806901060234433893f04660cac0ae800d073e0e3c50f90db045a258412d82c70eda1ff48dd8987240630da0aec2330bce288c2a389870b5a10e441140d782e210f413f80d70a2a06340ae9057096a06440c780d5111605fc30f838f03d105fe0c88a1c82f3012491d40d782e209fc00d802f0012001c0bc850d015204b418482e5069a035c82b815d8cda18540bb891681af0da40ae80d682f305c421e827f059e063425a88e506d905ce0c8818f06960d340b9417184fe05c44eb417383ca0e7c0f3417184fe) (ReplayFast.packedGroup 6 0x4a942af80490fbe1ed484387b1212104661c88121003f048c08c801f1d21048e8568e950aca0302090c00700924a942af87df1d1646ec079411781460e6c024811702423a5208bc3850386114484d811708f602a2090c28f04d630a42b48e928233070c228411780923a5478781c3004e2eec922411587363a2a084c00724a9040e62c908881ff11b453d40f383864912078c1c501db1f9c3a58abf1f9d03ae0a38fd081d30a3c5058fc881cf009c6f940d780921b4a06ac565211d03462ee82cb18b6115c16a8778818f0344849401f851e031c00f40d3838a01d2068c4592119031e8ef8d208183070c05cc28f00e902c60e18074815f07f441981a4813f11fc04f40a987f6340a051c0071981027e2708a7281332bd415e408d809218dc34183d91a6217ba044cd7f1c75021623f8295190232ac91b408380921d04040407f8092370c2af874e80fb01241478cd90da609843aa8a39034501d60248af080e7001c2a2406f8092309a02fc049038612f202cc0491851012e0248684808b001c694402f800e38a200fc0490aca47b200ec3990d45006e6538dee803306bc007c7550dda2ac2004c269132d001e00c839500320e4c00c8449031e06440f4800f0032007400d8009000e007c017814d0b6e2164487822500d202440b58a0311ea210c2218902805f063c0c881e9003a01140a9401f88960062007c019003a001c10a800f0896024a007c215001e007c02f802f1d8201bc039831502420064295801d000e15042258443082a0f4c0bd804b00b101ce0178f8a80df0e2400c402f803a0854017883880bf0064298924d06be0b34477401f803e003e01780190886001c00e854107a6003c10a801910720e2c7c5912d0c2644ea02bc48b1f15003e0248215003200740c880070a82063c0f4802f0896110c1e9800f082a0a0c2348f591206243c48383a70b5e1ad47be400f8032110c2258215005e063c0c881e90a6214ac00e801b0a8205ec1a58839249a053402b8859256e167c47a800f0561016642c801d001e251c47c86911d9e102476b400f803a01cc44d8907001e3b0202bc191044a00740048007031e015c0f4814d10b2241c4fb85b680af001c00c8443085a06440c7800d0dfe012c0fa824b04a2079c2ba835300ea0b041048a6b09b200f4120808d0b99012e00c8191031e0d2c1a68163252100be2248018803f0e7400cc01f0a86012c00c826f0c5219b401781090319012e00f80190a860644076402f896a006200fc0190012006c255818d0a26001c285813500ea19ca00cc18f032201bc0428019009618f401780828033012c03e806f010a007401781910966063400f80590aaa015c00c86430152089402f830905ca0d3405d8839082a3eba02fc06f010a012c3c4807d1ff2028c0604057803a006c0b681590b690066057806f09660634025808508c6007c32a849100b2155400c802f0a860644003854100ae0b9403f809f0a4e0c24183860900be16741b787ab0132022202bc04b003a0ccc198883900ae145a057c06f003e01642aa84b3031a012c00e801b005e00240c8800706fe2014289850b0546185c0968839012e0c24172834d017610541ac8f61119e23fc068888a80b312cc0c68085003a146c32b401f80de12cc0c6804b010a006400e818f003e0e6c32b86590152016404f8349069a0cc42eb883904f2050a04fc02f0a86001c172807f06aa0c2418386090f7e206a02cc06f010a12cc0c6839b0cae02a4025801d003606442da80b11499015e078806f003a150c0c880b91f1618b41b4814b0c9e1c6a025c06f010a006400e801b0012001c2a0804b07ae04d4259818d02de05b40548e270cae01642aa805680b301bc02584b3010a002400d8007026a0634054855b0cad015e00e8191044a20e438d81d312fe22544c5898d12f623fc4c3893f03060ae411a82f6809701bc04f806f111a001c02b806f0172006c0428e2706d2002409580190a86063c29480f10c5a1954300804b061e1822025c06f010a389c2a1862d003a091c1bf83690bfe1ffc0c8818f01d2012a02bc01b00de02e40038009025600741bf80850032150c2a08349069a02bc04885b500ae0cd43168369018e14a407886550c02034c2ff87ff029e01642d085d501aa15ec512897c81ab063c548903281a701bc04280190a86063c13c8608818f223403740af8322089405740b98a1603fa057c34d0692001c004801b025601bc0428019003a15040c780af082a28ec05c805904f216842ea8839024d02be1a68f8b003a01bc41c85550bad01f603785e1014601f2054c01d100a006c2a1816f1c4e046203ec0a900de02bc7f8818f0bc201f400c8975018e034c341801d000e3fd41b8836707f60f647f78efd0ad6130c3e240d3831e01f4042802f03223fac25982970cb223f41cd81c31cf5031e0c78fd4815f063c054826b1fa902a62f0806f031e01f405180a904da25a2054c06f0bc2028c00c818f00fa02a4057846108ba117c138806f010a12cc32a801912ea1ae4449806f0a8612cc0c680c70a1618b2063c60d003a259c00d802f0012001c0638513026a23544bb861701a20f0a063c01d12ce25b427c8541000e0f5c306818312d60354242905f08064192057c961131617a44c040a98bc201bc042819104e60a7419b8335003a063c2f0807d04da))))) (q (q (q (ReplayFast.packedGroup 6 0xaf47c542fb95860ffc588847b08fa0be62b882f78322415a17ac11f01763d9401182df80061e745608ba8823f02ec08f8ac305be0ad479042df95860ad47c09049051a063c89642af856a2b0a08fcf651e1a047c3aa9091193a05fc84a40bb855e02ec16f82af006e0204788802507ce035c3ce81472192079486542df85be0abe1578081219602041748c930eaa3dac64e817f219d0ba601280291de10b9690b879b08f616ca16fc5350102430205dc571056d02060408571056e02ea15dc2690b9102ee04080330ae203dc1f98bad087a0fac15d82ed0ed602ea15dc57107e62dac267801c828f03941b3408181023c940a382bb010200dc16f42e18ac23caa16fc57103223cbc2fb828f0ee6096c1348efc81030204012857105b306447f8914b05a709a4163c28f03c5020615d8147010200946498749020a0b1c111914f04d20892040c0250ae200dc1f385f719261d240c8839b1d8a0204082915c858f3fcc1638ff4857f1e6c71d42bb85760afc15c82d19f0e088c7a742bf85760afc8a182830572088c7fb42bf828e0aec15f42c7838a317215fc2b9058e0afc8a882cf881a0dda163c3e70f7615c4161c3f106e2115c1bb8107820e114a160c79d1c750aee2b882bb0572064406b8f8f0ee20a3c6fc42bb873615c40c882b90582393c79781c301ae0aea160c39b0ae2064415c811f0eaa01cc2ee82c7058509fe2b88072846300a4118414784fe0c0c0a342af8ae20a520a3c27f0a6a0ae40a385710582324c3aa86f7058601cc2ef82c7055e396a163c2af1d82327476242c39d863e3413d916085830e1c13f42bf838a0a0c6498f2b045e2ff215dc75524890ae601280291de50ade1f9868b0b290ace8f4815c855f09ac08b427f84fe44a40e2857100e605fc2ee913108a244ba14cc5df021109fe2b8819104fe15c436683f5225e44c4895826b051e20b402c429587e62eb40fc8b6a84ff44b413f8295020a0a62154c28f191d0a6614c8f8104f60a7e1cd8eb6853300940148ef4852b05a48954283805205d213fc0251e41051e0a38385224d051e8a391270a6a05fc13f8fa11f4a07140a38f5284ff05fc2b880730bba086413f83c70eaa00a406b427fa33a466c1478c9d23f2348213dc1c3046308c45cd4279804e1afa139c2f3082108ee148823a822b176c08a426f85220162125c47b09d50456321862681ab04540ff401f803e09bc8449071049641c42ef810901a9014e148805284df09bc00f908920e2092e62c824a84e3499c398426f803e4224845826f212a41c406a907101461ed47e2909319423454249426fa12a42241379071003e035606a824a84df0e1c00f8dc1211641c47e2909315a63a2c22e8385211a16441ad42598056006e00d86be81ff15ac07f425784d6095606b865c81ff1b8c07883ff242e03fc1bf4251994e29ea126c4870c49092e7e2824984d201ba122c02b030d090e3378730822b0a1402c401fa0f6422c08a9089048a007c8388c590486071409191e90412165c7e64243a14e42ac2b584c302823f2a00fc01f2112092483885df021203541214249822a4232123c021030d091600f8115211a41c42ed80730abe090e0e282091f8909063ed80ec847f1d2c095422d8e962d9208ad0712116422400f822d047e3164849826b024604548f48c30847f08b41c2823f210d055606b8154847f190c2ed909721223f14261840704d248c42368629050a1e54266422d8bbe042406a8385210e03b41169090847709a402c4235a41e3594417423384d2096a118c0d70ea908b62038794844b07cc0b140498f2a03b200ac0490029088e02484808427012431c4209809212f20ffc0490ab107d6024843083df012446341e980920fa20c5c0490315079e024872a83cb012452b41e3809233620f0c0491435074e0248a0883a301243e4411f80920ee2003c007023d06ae0248d78835301245b84195800e4b6a0c8c00724b9063e0248c8a830701245b4417f800e2f620bbc0490e9d05d60248b5682e701245fd417180922c6a0b4c0491589058e02491ce82c30124667415d809231d20acc0490d69055e0248b9482a7012458c414d80922dda0a5c04919d5050e00392fe827f0124363413580921b12099c0490d9504b6024922a825701243f34127809247b2091c0490fb9040e02491be81e3012429e40ed80921f7a001c049000503ae0038a4081d3001c1e440b9800e4732005c0070015014e02491e0803f41ec0249089003e014c85990770ad602e407890a88173422405c90b30092070c2b580ec81730e6c74b4053803e41c4074908901d602e4029856b0246130c0e281c1037e363c6c88fcb21320a3c90d8269184211ec16b82d9193e100420286d5068d014e024909f21560a3c23d8c53038a014c3d98b030fbd02e6844838702063a3c05c8e9882070a3c08180b081d70e14075812b08f6049a095c0490ad6279a093c12707363a32093c56b0386048e11e81471f8d03ae075839b1d31048617d8d3b0b1d03a600f80e920e102e62b581c5017103a60249089214a15ac07440eb838603aa08cc28f018f072403a40c188f637ba00fd095211241c400f80c7000e0124952855f0fbe470c0608387023103060608e8a803f007c84a4117809228aa00fd0712112422c08b839b003d04663da8161210d007e00f80070232) (ReplayFast.packedGroup 6 0x5c08b865b1f7235c414382188437045c32d83e7043606ac22090570aee414208bc02d0b7e131406083e708ae1e9c1cd8371053e0f64035855f1fee064413481171d89044e1c280810736044a167ca05030d0aee2038ba8809702041cd804a854f37cc3b8410b82161eda143c55f05560bda0d5c1ab1609044e8939049224a3adc0e1828d035e1d543a986d9242e477c15384410c3a044c92b404b9fde3ae4134805f088a012a141c0271e0503ce079800d04e700d4005421984d2048c093805923d2477c1458287157e067412e81bf04e503ce0798081003e44d4016813b228d03ce040801f04320aec262802d01e60f9c06087a708820a7c14140f3805a000c64987550ee20e6c1c282a70c1a187407942bb8102007c10c802d010216fc00184570f4e0b2c262802d140a09ee70083ba8433020400f800d0102086404081870abe06441694219804a0862089c4570225086605c8f22842f02e477e404b8abe0bfa006c00d00963d3c7ac8ae71f0d012e006808100963d4c7cc8f5d04d22e2c0d4404b801a0e1415d8f80801b0204006804b0056088a025c08100960036040800d042e00ac89a421781ae1d548268b33228d0036040800d043200ac1c28217224905d60118f228097012c0ba42198102003410b827b04310afe010800a857702040068f8305760afc5828f58857f157c0c88f8e8577196c10d823d05570ecc1d8922884370a3c06b82c70eaa1dc41329245036247bc0df8187063a0b742b4821b0ece1dfa111d1371fde2b9c8254217842e184c1114283a2c6177c0849158844744fc0c8855f1bb201262068048842f11ec15f828f0cb61d543b88819248a06c48ed91ef0c3606fc10b82650d6e0b7406d82828097003401583db0eaa1dc415580030cb6036c15d829900960b3c1358d2102c6084c14381bf038a377c11142cf8882456a025c04b0d990aee0c591628557196c14782c7248a47bc0d88265037e071410b82dd01b6377c141c77b136109ee01583db0eaa0a0c155839104f6012c0c8427b9d8a09ec8b142ab8056000c153d1310bbe0424220912a8507491464e81c3059d08c68ef81568433035c3aa8003043209ac095855f032208c43669196846349140e182ba83ef0bcc0fb876305b9088e12d825d051609ca10cc0d70ee2196c0b1821304b609740e081bf05160bcc16e8dcd1ba21df2089d12f059644aa068c7d5024501e65028244801b0034040807902260c0203cc0290506035c3aa80d10cb601e48a841ad898a00b4033c40700cd044e01682d081a3088c51b8fb88157101c1bb407b8f3a0a9a03cc02d02661bd400187a707b61fec3aa8219081615a413d8231193a0bf403d80790b7616f40df82ab086a211c36f88030156318c2e8400d8226020400681ad01a23e1401680030f4e13140608441053e3ec42bb8faa853f101c5a941ad9f06034601480030f3a0a9c0689134801b020400681ad053e070c1c2802d01ae1d547ca85bf248a115c7cb837105f61b9a14fc385073639720d6c081001a0a7c1c2802d027e1ba400187a701ae1d540e19127098a16fc22b837107b206b41db429f870a0a7a17ec40b0ad24b1a006c00d070a3e4a006c029057600341c282fc86033d447ad8ae71f350bf6764827b22e10b66673818685a73fbc169913e859f44b41c88ec0857744941c88eb882270aec7c2811301020aec30991348577044c04082bb1f060b3c16c82fb8bbe0aa216cc02d10490b3e7c1802d098a03047c742bb82260aec3098081050505d60ba913a85770204089861301a1063e01482ce81a30344547865b01b644e415e8dd905fe2a3c40c87710eaa00a423d80c10982063a068ca8f0ee215b406881910575034606885dd18b61a4c89f82d5197230ba154c55f00e507b62fe8fee822702040898c7103da020489a815f228907b604081130ada31c416c411381020bec0f68f8301021d1408941ed855207b40408f8305f70bec17e802900061e9c04082831732057c8ac4283a26e0a0c89d42fd81020e1417e42ff832244fa17ec02900061e9c8928b9922590bee154808107f60dc422b85bf053200a4649877101460aea0f6c3fb03d90aee89f861d227907b60f683708553020407b803b001505d60ba913681e746040798ed0831f0a3c64e924523de476c30d81bf0eb5020e134843a8103020404190c481772e4c09a408181762d2c1f980810176135404180371e4a07ac8a281f3209a0a346ba92c3228605360e1839b1d7502060418081029a13ec845414d81063e14792904d051a063c8a340bb8102422c041c08309f602ea08fc1c9030902ee05d90710176020c2b883f316d60fd436684b9211e424c1808fc481070534041811f15862d2c1ff90cb07e243242b082e720550536041811f15860ad4860411f817641c4041c2fb1696020c1f88ac307fe047c7948f2b1e061584173411f81060bec5a583f1041a047c29a80370ae206440d382a3092205340f982a908fa0a345ea42a99f720aa482b414da2ba0aec7fa4083823e14d417d8b4b07e21a241ec8f21225a44ac2b08083029a3adc1cd912885f702ec08f81051f8a423c3de8269033a47a461c812285eb0a3c34d411f823e0bd417d8b4b07e23bcc794857103223cbc23d83231e550bee05d8f0d05eb047c17a8b4b00720fc417d80231f1215c40c88f8f05ca)) (q (ReplayFast.packedGroup 6 0xc120d6d141035a45921eecc6d060d0a0623e867682cf059c14043c98cea45121bdcc7306ad0c4623e812705ce483c2d842978e2a3202133cbdd22b1094e8ac8bdd04923fda11cc2491fd907fe298846a8313159c84b40858392021208bc41f070e0c0c053409d813a0e1c1eb409d822e02740c58f6a814b08e41298ab2813b045c1eb809d04ce07fc86186f706060abc05281870ac2035c86490cd218e062414c90ce84cf0e141eb41ffa186020485a4117813a0f5c29a8117003e0a5c24790c2822f0f5c04e80d5216a0e1408b90c681ab3a741eb809d0a6a0a5c07b80690cb60c442b48fd5070a40ac86380d50532370486783252199035686380e12192079406a81ff02561c4c13382850ee6097c64080d908f21e02188c53521850ba622e88da852f0d6486e409da18a027486883d705d2007c14b90c285d30c0c8388fd505b6131c2b3831102223c42102c28d018d05065bd82050d4102761ce8141013909661c1837a82830e1c860409d813a0f5c7ea8e9d216a0e14815800f218d02761eb82e9071602741ac90d104b23daa04ec3d705d20e8c1c583591faa434474e84c32056006c0138f110282433404e85731bce1f5c867409d87020fec1b88457077e2ba45aa87b3219e11fc04e42e985d2430c01c839d218213fc1818f111ed60f2486443d7873a4302174d0c3073a0ba418190c085d3430420f8381070e0dfc04a858d15d5029617480a51e150f4e148858a879b101c1e343c98ac20c3a1e3c4c30eba34ec3d14279898609e21b3c36707ba09c4224842a873f008c1cf43c3881a2c421ddc46d1a010ee601c84d509cd0e76865839d0916430a1cfc09b189204fa1ced0cb1faa0e742b7839f218a05f48678de7219a04e4868845d189e37f41b383ff0d9240aa0bec47b07e205f21dbc03706ba2fda1d9c0e50685079e16d81e6873f42d41cf90ca87630a3440e847d01b90e7e04090d11faa43141ce83f51e220e7c8388b7f03cd0e7e01c836703d60ffc25c897920550e7686290c9013240aa1ccc45d16110e462108288871f00141c6c105074905f61b8845702fa0de21c5d0d10ace432a0f3c4c703cd0da61ff8376845b061c01581c3070608b41bd8f86845b070c1c18369005608b41bdcb550aa508b60e68f4f16be08b43a184711ec10da61c38207849239b20e1c385043600341b4856b22d615ac006828f06f6070c1038ffc86f700341c38ec684f72ba4261845704f50da61b4821b070e0dec0e1838b202e1e94834438b81a608241468fc086f73b9c0e282091cf10da610d828f0162086c1c38ebd0d7a39b210dc21b2206086c51f82491ff6086e1c2838b06f60da41c6821b04d2082402c81cd052240fa1c6c38b06f60da410d835901e203b437692170fb63fac53d847708fe20547f28a7b08da163c261837f07fe15442a7875d09d210d4207438b86f60e341c5409f8522027a1c6c2d104910e2e1bd82d106f60d647fe84c30fae3ee21bdc38b06f60da41c28e0d0412073487d438b9fc20dee1bd826906b201bc343855f0ad22044366916108ba343c1c2915086f70e141bd4389804e3bf21bdcff306d207341bd826b0d0e1fbc8ff437b86d207347fc8dc11fea06147fb436987120dec1ac8269070e3aa41b4868708ba204468783851d790e261c38e6d04d2082402c81bd050a06e4754437b870e39b212cc4c304b10dd614886d086df00b4649436d804e393a1b4c56b0d1e3b0c6e08ec686b343141ac90f9070e3aec7f88269155241321afcff106b709a412a4359a18a33841ab422d845a2d7a1abc2491fe10d361248efc82db1a1c4084091806a0dfc048816d15d507460e88b7503c50d2e3b98d7c86231c8c08142978ad60fb20a4c4b302920a5c188434781ae1d24656433fa27e009c797433d804e3c6219ac1030e4604420bcc1c902f10cce14880591816054a198c4cb22790cb60de8184865715a4636432784923fd2190c025030d0c762b18176862f008c786431580463c62188c1a3156e192413e430f8046061a186c0d70e921dc457986408617159c7c84309940a0c1e1248fee860b09a41e5430184923ee217fc26900520b6c0aa40b39c6a02cc0dc42fd851e0bee03a8b7500b10bde1478ce282031a941478100858f0b1c5ba924482b305640de81a304c206a2169c1a319f6069200ac0e100290b462b4856b22c90aee2b5916a853f009c0158ef280f30e8c03c4173852205ca143c5db174109c61f8836a844700b467f40b787e202da006c193001906060c087c684430e1487d421b8ad615a488f414d84923d3a0a5c5650299045e00681170102430a08bc117029508662b490ca829700348154117822e06ac0a58387043103763cc91c30e22037210cc00d2181052e0a5800d1fa9052e10c821a818b052c06282208437003474e4219801a003c8154117801a4312007c1c9051a003c6cb400d801a045c10c4217804e085a08bcae7022e3fc2008c0e10021003608b800d2285045e08b82190356086408b800d051a086c0e28ae7190601d210dc28d1fe644a456483870ca5086608b8219038a3ee4673820884330034827414d8f4634ec5d14117801a02041114113804e3c9a035c06b1a7616fa056c0ad108103ce23d827080971e6c15d4017870a3ffa006c00d1fe24134146814d15910036089804b01e60034034821b0356) (q (ReplayFast.packedGroup 6 0x5f46f38f8e82af131c16d856304223e3c2ed8f8b046a055a07ac0f502b63e2c7c482b902d101ee004806f1f0a3e34135807b1f220b6c29d81d308ae487c15c407b84d615c407a807b1f1103d60be81391f1d01ee0fa82951de501be00480f5003e05843d3802900f60604037835b1ff906068a082ff1fdd01ee0c0816100f506060c0913a832b04440c341818cb600a40c3855f0ad244d46f581ed227d05b67fb8f2b04d208bc0b141459e6206447974115a2b205c479540f58012051407a816d211600247e282692122045418b802f0ba6487c0ad81e9211e115c1939096822b0dcc0f781e30786423414287b5022a42520b6c0f5211603d48488fc521261174399902481eb05b40c780f5151e1dc41e58da922c905b654787710e922b4c32041459d1600a41ad8e6c8267115c0ca40c188fa0c8a037c409068100260d680091f020304004806f1a2e091489241318566066a059c26902da0e62037c0b3001203047f683f5226609a4692806e81f704c490f40b3801203047908d09061d00260608009070a02cc7c880fb1f0502ce7c580b3070a0c0c05280770dae3e1c158814481670e1c72d404d804607e2004c385009a0e1c06081a70166002410d802b045a095c2af8de7066100260999139226e060479183fb06e2115c0e6904b1fde0384004418180460c32099ceb91d8e03ee2b5822c8167013406085750a720ada026c3850182013405940eb805a061a059c0a500ee0c0c794802d061d01de2b783f1025208a4075836a809b03041c3804d06060d342b18d2a809b008c0f980b306b60d1c04d817101ae04cc0b1851f07c21d243b887f50dde1bd413182650332161402681bd039606e40db8285042a097c03b831f01f60602059c1f301660a146478e6c847f15b41c083f1025212b4139423b87f60e5c83a4217872a1a4c05b41f9813602ea0c5c3f1169502ce05981ba818308ec06090c1047e3dac861818b2195030611d82171f020a9c00283a5018244aa0f4c005175a0fcc0fc83d481830e8c0f49131105a030210bc385047e085c133855f056f08b418342678cb637ac60d81c3182a44dc89f8505209508fe002826682e711fc0b9423b835a08fc11d8f81054f3fb4278912484770a9c7a78fef0056095c1c2823a854f0afc1ad423f847e3e040178f21004636a412b912e84df008c792423f86060abc1378f65047e3d3a137c2af060615c4366826f0c42095c7fc427388361cfa137c26700420d6a133c571056a0fba11fc2b906b508ee0d3821b045a0a642af85651bce456a0f4c17f2249065613481e8828b08fc65640c19fda08ec8244067989a414a016cc3f04cd006e033801b00a20a6406081ad038600b2060c01b00a20a640d6801b005a14d40288dc1227e44f4135868710223fbc22e8d0f070a44da033c02d003614d410b4051805a0e040288b5514a10146016801b035a14d40e18308809744dc30c8eb8805b01440168195224e006c033813902fe451c8a2913500960af2033c01b228e452c033913519c203040a2914904d609bc1804145a28a332c00d40c1a26a0af43cd859b2099019e2b88579229209ac1c782b7228a19d460b815c80a30f5c02880c1225a019c89240c18036051409c80c1188a06ac89f82a71fdd094e60a8c1a84730e247f74145940a0306079830080a30f5c00d857100a244b408282b722561a240ae91e91b960672028c02d003615c46f583d7020a03046bd8571056e037413481450ac2458c79585cf08f600940ce87490de2485c1828050828b15c415b915d1e5211ec66d40c18ae237ac00280f10f3609240608ffa81bb15c40028239028a2b0c6bd83ff04d2209c23e8829144203743a58291033a45740f98f2e847315c400280f106221e6c060905681e72bd407840c181e6498c25c83ff17ed00b601681951b2a451c89a856906ad00b60168d95224a094c89680678ad208e2016cd9500360edc1e682730532007c01684c500ce03048b143cd876e006c14c83b7073a365489f83cd003507b660d81ed18290f362b6865b1fde09a460d8c1515f6342a1dbc39d1b2a0c24502824901e202e41c480d686f7133c1db40b7816e2304114436f9076451a1acd1471fe220ec12442e185c23ca2182c45507b212e43114253813a435a118cebf0ac23b020a2d0910ac2423a092cc73030d045e8a3914d1fe2422c8a282310609006e08b801b06f5045e00d90c481ab04941e8401b8036094c08b811101aa0dbc06a801b04a6045c1ee40d58036094c1c380bf01aa432a08bc381083e362c08b858d0289094e1eb8253022208e41ac825302220f5c1ee8b0502220f348294359a266094c08891652282416423e8099104a340c8af802707f63cc2193c55f07ca1604848425387ae0d6408282531fda3424124425384a6159c19383e581320c021acd13322ca4164082809922bd0a9e13482910bea096a10bc359226906561ce90d28227044c89b411185a231b200dc01b054e3fc200dc2a7022206547f78ffd05a2130c10b801a854f04440ca81ad054e0b441b7c38504590a9e6368248835b02748654111835a449c0d691331b2a44942618fed218209cc00f83c1060a1dc4393811101723c820d6cd9504e6007c0d690c5226a3fc48a6802d054e0c120d6c2731b2a007c1ce81ad098e0f74016836f00ce3fda1b7c36f0ee2) (ReplayFast.packedGroup 6 0x2ea423683ff0a2d05861b780890169055e0bb9048829b09042a7414782ca088c8444145853e05d47c1414382ee3d620a0d16b226602248a6413b8696455209ac7550ee235a2046c1a3034209840f8808c820f05dc826401f820e007a092c33d21ed045e1c0858c822b064c0e1410780520c5a07dc01b216d014602880088037006c004409984e20e14559809906aa1a7a07ac09d2069039658282ab157a0eb450340dda28e122c89a40c18312424205bc2bb227d02d68ae856122c502661148449016d004e2418aed2419002600480130739020e79185691e5501e61858f8a80db11f423d906280973fec0748ff88093000c160404780060ddc3dd8106806329947c5401380623e140048013008e00c6004801300623384121403180f200ac00184090f3a498c015813b030e0b4409c91628027004c7c28031002600247c1803d1f123e2c04c8f588063004c0188f83005e07a42af814c8063004c7c280131f063d9415c80091be603d43a487710cf63e3200fc2b91ec9004e0048013003e012489a8031074a0d62024c04900960fec1b8845722761ccc825404ba276412c04c91388093050c0f4921f0abe115c5708300803f004c00480490ba6007c0c79187009604d438180030f7637cc3b883fb06e2115c2e9801f031e020c80540498012004c024806d003e46148c38c7102d101b601781e90ae2045a024c049003e00a4167404987e60dc422b80490052423c34b90908093000c3dd845309720da41a140138012004c02480b5007a44d401e817500d902d605a826f016a00246f980030e921e741e4819d175209a42069012816b012400480b5059e008c79c8f0501323cea05ac009016a008c7948f0301823caa05ac0030072061c2af8a2108fa209a037c0030f761e742b783f106e2115c22984b901ca0f3a024c00900260124025839b00da44d402b812480db000c3dd81870582157c03682c318d901b62af839b1bd644fc02bc3f1042e082a025c02100520e9400f404980920ae418b4049830e0d6c6bd403d80720e92009c0090026015c01e404783563d6201ec0131e9e00f4009800900923e2c124855f1bce011a024c03d002636a47c140478ace1b5c7cf8fa702fa3eca020c039028d004e0048613001201040099135227631b40254013807a01bc0098008808b03a48a54013808e01b40098049228d004e0118047040e02d4022801306e603c43cd80dd17520ffc022814102ce0d0a06ecf2b081a0b9c781401381e21e6c376801322a21a5c8a740b581e21e6c11e9163081a2ea2036c187008f00e4023802300da19142e98f2480db008c2af80e9052a01b2059d16b0ac64572036cf311e5e158c0be8f28809f3cc42b38f2a808f0d7c09f91c30006157c2fb80e922d6158c0a3915c8083002401e806f0082011c89a913b00971034173904a80270734009806d1751011e6d4803c808301042af865b0bc2094a020c04100462d2c26a8759008e15841f98f2a808f0fcc79440419586157c26a8039195203dc1b98de70eb210ac0ad851502da0ee406e883a807b00f47c2803d1eb200f4004804103563e0a01ec04f007a011c135806f01ee012c01583db02c6084c0f182450ee208dc2b5856523c60c6c0fb404b809e011c1358041001244d4825847d009608ec89c83232275013e0238009008201bc027826b01ee02cc01583db02c6084c0f18771046e0ab48f1831b05e6036c122856b1bee1042059cf23004637cc56a404f8cb609ac07b80b3009e04e42b6865b1e4644d489f802303d9013e32d826b01ee013c059c02b07b6058c10981e30ee2203c11b82ad23c60bcc18d80db05ba1dec2f58784809f09ac79181572271011e02380090082013c89e802b081245248b483310a95013e02783fb027245245ad9166809f44f48ad83db057a4582023c0090082011c8a4913d22d23cb4198840904f1011e76180470272452489e824b22cd011e8ad8f2d02e20f7c89e4041809e00241b9806f0072058402383671f120024037816106e600e40238367009e3e34135852d1f221a0c07d820d1de60ac40b185250b122f4402084a1016a28ba027c00906e601bc01c8161008e0d9c0279145001201bc0b0804706e600e41b3804f229209ac33280fb041a3c9433a809b0a4a28bc5e884a10169013e004837300de00e40b0804706ce013c13580b3022a03ec794411580460952059c04f001201bc0b080fb001209ac0ab80471e6202cc77e404f80120dcc037803902c2011c1b3915b009e03ec796404f804607cc5698162808f00e42b884d5169607ac1f9804f1f1a3e147c48ef3056209ac41e8047033a0b543a5867d0bee177c7c7404f807213540f58b4b07e60f6408a91451e4a452433a804f04d62bda08ac03909aa07ac5a583f307b22b0c1ff818104d604547948023073e078c1098215050a06d208ac03909aa07ac5a583d907e615c432d8171022a0af4172814483033cb40b8915a82c3396c0b08ebb007206042e98e6d1d863afc0598ec6830306040cc867f030d066676385630332000c0118e5483331e740a38ebe8303060463c818701e2008c3cd81471ca5060615e867f1be5058601c84d5169607ac1f98ec31cb63afc727826b02af008c112407b88ae04a2037c06f1eca01bc004807b00ae3e0a03dc07b00de00247c280f581ea3e440ab8f890ade)))) (q (q (ReplayFast.packedGroup 6 0xe1c38002803f007c02a801d06ca35ec047401f80aa00740c48055003a0d94016803307e6487c15284570a7e007c0459149225e0eec03d401fa43e115c1b2826d003e03c43cd804680f70524312404780660fcc15280470765015602a801d01f2281202ac1ab003a03e4502801d00aa0e1c07c8177070a01ec8279051039206148294055803a03e402a9251011f05dc7dc405580aa022600e80f9011d015600e80f9140a0154083808902ee0bec093905520ae0a143f4826d08ba12342f6846d0c5e3472047c17d02ad01f60bb816880f71a64032c1771d01015600e80f90a7205dc828905500ca015482c4065803a03e429c810680af0cb40d14047878a082a01fc16b011d00e666182d2803f44cc89586830ac62db4091401d80060e1c01c803f003a000c00f8047002205fc0b040478abe00b41c683f100420dc403e8457008e422a00fc01d00060e6c01f80391e423fb4893801f00ae20c200fd087078244cc3c9807b1a49007601f80390006019404c801f02ea007204cc8251e420c848434065807201940108093817e002a032c039104a019203ec12d0e4a0f9c3dd83f106e2115c1bb83ff079e12e42298ff11e4a348c8a640659fda3c848439127078244cc263833480870304012804e807f00e40a38159188a00fa01eca3f227d00e6021803d00720e344188065026a1e6c40e836e80cb00e41c68826807b010c032803d02b23112032d1250ad244b2021c03f000601941cd81b5025605dc081870b1f724124828904d209e1f94412809300fa41545a5826d08ba0f6482980cf0086161a049d05120a606140de81a1156e09d4042c76f1081019601f804180720e3201fc177025641241f3803d808a04d43cd881d1e4a009c89a40118736015a001c003007e393c008803d1d7205fc29a8ec50302396a01ec36d0079004675d8eb701123b142ef8ec1002209fc75c403f800639b47278ec71d7600fc020836d00463ae472d80931d823b14740847f07a50106001803c807f3aec7368eb707623a0201ec1591d01004601380aa800700fc01e800300820194010801f071a0674157801080cb035c3aa82c700ca05fc1c2819880cb026407540418a6a043c016817700f900fe01e8385007e08e4022828d00320724089403d807a0104042857102fe028c0328021004602ca042c003007a01042b880850322028c012809f1fe23fb40448ffa81473c8479280891e5d027e0458105013e028c561816107fe02dc6328106816f413417a90568147059c84a409f84da4124893828d085d022e897916701124522042c15901ae1d5416382f88083022c01fc15905b2412a01ec003007a0084020838d00fa004600181a7051a338c10781a305a606f4149921d035e0d241a987550ea60a7437691df002233347fe831d1fe900467fc8f2d01c2004401f8a5280fb41547dc905920a2413402ac56301a20e62020c03d000605140b28069008201141468239199a01543b9832b025501561468ccd01c21db438791bb190203640d881af0a060ca40e38769196d0116141904a808341548978f2d00aa44f201ec003032a056482c815901ae41540f080411f72035c3b8826d02aa0f2c828803d1eca0b7c1e04041806e0e3482840038006010403e86f7070a011419f8299140a06d401381aa80fb1bdc03e815920ae0a64167404b82be4142020c0030082012c010838d005a02140518f2f051e027a051c093033a0a3404fc0c70145024e20f8116810b01040258021071a00b41c081a70046021417b8cd501263e447a78f851f16027c7ac4093883e0d140498339140102160118143083e0e1408b9155040a415a025c04101ae01f43aa80850095028e1c28f26810b0e04082882b02520e140c683bd100a0662020c041028a0e140228259067d01160228389004e3c9478180851e4d011689a8fef2096021489b404180fa01140c340038082000c37b80a28167060c7c040a3859e022e0e58389004e3c8479281a91e05019603e816c8007000c0208065014602cc7908f2501123cbc2ed8f2b023e3c9c321808b1a0611b431240b3816e00b405940b7804a421c8458fc507624092059c0a3016e02cc306808902823fb4824809f225902ce0d380fd051a031c67180b315ea04d2059d131016644a207ec021033a415c2ed9053023e413c32183970726022c1b883bf06ba13441e8408b8826022a05bc1a71fe2449c826828d026a03840638ce30e2603f48a1914b01670a1c628810a814745148958ff503524142032c04100fa012e0c3855f01d202ca001c00303960e240138f311e423c9478184c3051a0a02001c0410a72056400187bb0f4e41440258f311e4a09ec791404ba0b2412c032904c8083028c0208f211e0604d43cd881d1e4901162af80e9016d01060208021004e0732020c5e10006061c03e879d0abe011402580e9226245ac05b81e70082063a0e6c38d039744d48928fef209606a6146847d093e04d20c7d09301d24252073cf0301ce412a0c1cf85031e3e3a02ac02701ce06a402a8182838705140c341b582ee3c0a02ac75500a906ae0bb904a833b321c7ac419b83f606820ccd1551d8a3e3c1b0916283030a3c0c0418f869617da0c4c03302e1060601181d082fb44ac2b2912482eb14a41bd41718ae20b120b6c15920ad05a6245905282cf0224845416386f2) (q (ReplayFast.packedGroup 6 0x14a035c00d00d5017e006805e80fb0034058407b801a082203cc00d06490166006805880ef00340a94075801a13f2039c00d024d01b600680f280d300340954067801a2cda032c00d024a061a027c00d00e900ee0048dc101f2012c1c0807707060d2437d818d029e0124021803b0125012606185f88043004400480f900420e940a2404382de04ba020c00909e607540eb80a10f820e04057853f044e09343a8403d801a070a01bc1d70ada13dc0fe85a280672adc1f1811c806300340a6402f801a03b2014c00d0479009e006812280470034123401389060a4414b4011830e00360068ce1002100360068ce700210036009800d002215ac2b4855f184a306a009c0110ad615a48b2800d0036004c00885690746008c175912d007a00a423f8027070a04fc5b19150805300441d1802301f2020a012d1432292111c8a540138026003400885690abe339c6f5916301ca3382009c2d10021003600883a3001a01ea008c013004a008c0148dc100360bac008904b227e44d489e829108fe1a047f740138046004c11f8029804a004c00d8023022213cc050834e802700a4088802f0052004c0119125226a01b402480a9028d00be03980328053004c01280290036008c1c6802305d600dc0178f812092421c8988173224d00be010802305d600bc3ba8af908f6415a017c037004204fc8e191471f0a41341d4914a80530094009802300360d9402180110182019c027813f0de600c401b8079013600a464480ba802700bc00980210061004e8259125022200cc011801305d644fa009c1110cb600bc07b813d0f32205c38884830066008c33582910026098406f861b05e22fe4284814500d21e02019c01b004900be01780331a2e31bc09f91c3103a412a019c02f226a00940118139009200be0208022804b009401780230066003463d82eb21f2004481c910306ea3f82019c00d0046004481c90b5025204cc7f04025801a43dc01183f5006600340124033801a31ea012cf19004a01f483d402fa1ee0036019800d005e0192019c033005f000c03f809d04320e2c01790de80ff01fc006806680ff2aec0084049807a0124892407d8316008a03dce0d21ed01ce175802280e30b2416681a280630e34011402d884a006a011c023106201c40168a050a6a00c2038ca05005a00bc59690fc806300c450280110abe006c2798295037a01341704023805a008c5028071209a11ec17c4071940a11f4241817f2295008e1bc8799102e1c4432d8a050abe209c1b78a1109722be40108bf707aa0ffc1f982e100e605fc0118025016a0a4434d861b0cd6004c2718c250d5211ba014c0291c0500be001808080230044030802e80cb3fdc2b38ffc805f0444397802d18e604141fa838700f2013c0178d0880b7016c420406384c2078a008c0650022018c11840658022006c0088065133e1cbc175855f00e2076c03d83f106e208fc4158457074210f41e784b900fa3b1472d8ebb176a3ada03eceef1dbe065c767407b820a0192038c4f30021019600880650ad201be0318ec080cb01540084063933e006a02ac01b133e3ae2008cea921fe31ec2b4856121ee004487e404b99a607f40d081a504ee13da022c06300aa048c8f480451fe2017c55f8ebb038a0e6c8a1404580aa0e8c0258187160a0112025c06100aa012c582905880970154093920f14f611f47dc8055024e477c03182330516061c10481bf038207142c7845b241e29ec23a847d0932115c02581030fca036c1e38371080e10041d383fb0f1e48f482886b90b05018e00181ac80c3000c00681ac80ab000c2b482d1001a432a025c2d704ca0972023c1c5157e47a4573800d19ca048a019c0031fa900be011806e803f03c490b910d2076287c1488153064a495c02c862f1966442a00ec0032181001e00383871d5243f487f8fe104d204c41104007a1ea43fc81c90fd057a1e6c40e90f88007000c00e8303000d003e05c809702d602fa003c01f00060074017800700f60d240198365001e056c1f9921f07260e6c0a082ed25660efc14483ff008e44c4895912d02023e02023c00309a2007c00e800700f605bc0b187990f3a1e6c8ef86d9026a392482b400f803e000c00e802f000e0d9407480890ae20a1c0cf800e805f007c001801d000e487c1c983bf072202fc017400f80660fcc1278062800f000c00e800703120d9401640078006007418182fd000e3fec03e9130800f001c1c38003003a062400e800306ca00b40bb904901da470c00f85db06f215fc17d4007800600741818003003e3214001801f003a00cc1f98071074210f45f6844b0db6001c0304003800603e400e400380063fbc0018ff50aca023c001c00301f2003c50282fc801f01541c2801f008e177402a800f0552012c12c913e8097003c02a8387034e3ae489d91370c7e05e2023c5390356003e02a8385001e03e4001400f80aa0e1c025800f0056069c75e904f22863e1c14680e1070603bc12c82a322aa04ec23f87bb08aa2a5c1d7837d1529003e025802b00aa0e1c032807f001e415c023905080ff01fc12c8f5880ff01fc00f40658d1e0192001c00300ab007407c8a0500aa06aa044c10b034101f68a583b120ad01ee0ef81fb033606940ee81ce80ab022400e80f9140a01f2025c1590095011e2b28118803f007c02a8303003e) (ReplayFast.packedGroup 6 0x240169155004a0064006800109e606f4016802f22a63fcc013c0130022038455880c905d1009600c800d133e0142006c00300190066001801b001b00b487d40098002000c016860d0012006c85c811521ee0e3c0034009800600b487d899f005a3af4004802d1fe5002600884f3037a0a44009847f0bc5000601680452252000c02280130022006430680790002002400d91010bba0032004c0130022006403c8045225e009c000801100320a44009847f0c1a000c022802d0bba332c8848cd318aa400c01c845706e2181c130825b0eda1c3c6408ecd004a002201cc003008a44240088291002611fc92b8cd70f6609843878e4119023b3201bc011002611fc03a845700fd009e00080130022006403c829108fe011403b807500b218bc22b826100ae00e48be4001808a00048994019800201148998045225a00640018045003643d200cc0450032009c58b912b0006011409c803720f9009e022801322f60e3c01b917300d6427200cc019008a44c200cc05704c2016414285c10bbe006401387d309e6153431340398bba181a000c019007200fc00d8193008a004489681e500ae1bb47f68d490002147201fc045225500e600c801b071e03e40229125008a004c6a88120803b014c00840198006011487a4003807e00440018ae7008a006400e4003807e01140168019000600e486a4019807e013c0258019070e01460168ebc809f0064001802d218d00661c3803f0022000c57387ed0022000c01f8ae7070e0a3400c8e9c807f00fc008828d009d00fe00181a7008a00b43c1803f038a0e1c800403f800601141c38fd6805b004c008806d070a00fc01690f4809709a45548010807f0144008803f009501461c280130022012c1d8801c80970e1400180451fae0e6c0088385051a01f473740478026019c0084045802201b40094033870200bc0194041933e3b12012c1d9015a01a200bc26100b1004e009804b004a011c87c4013804a0104008828d010201140308013002d0116022900e809700947f180031fb1004e7f8801100960a3403080132189012e00980fb004a01060228fe28027009400180131fc5009601291270036069c0098ff0804b010400d8425005e0e044cf80250066006c809900f010a4042017c01b1b8602fc0178087011615ca020d14b0036267c2798049037a02fc75d80291fe100be1c083830092012c0c680f906921bec0a780428053004414880e11562146437582610e0e1c448ef81a501b2483403881511b2500960088045008e03ec02084f3037a10940178edb1dbe021476e401380260372000c19f037200040db4013a1f200441b98029071e00946698069228a451c75d801322961bdc04786971f090096212801100a215c46f5802480a310941c780270fa601cc3f49149228645348a291470b8202340de854e808f000c86280458072064c032403f851a018201cc26900220a3402c4029800a05c403d401180520044001904b20563ee40229049008e0e1482740118022014482840358702012427980391c6600fc0978035021a1d42028c01120720144212904f010a414a041c08300e5021e27981d503ae0e0402480bf0542021c41a86950cf1021e2ef84870c59020e8ef920f199a0a146bb846d16cd017e28a851306fd01261c08383009101360398083241e0942008c0112072013407c801a809b017c0089039003641241c384f30702075405e8021007b02fc01e8041884a02941c0803304b200ea019c2eb0f8209642438041053618aa008c05f000603d40198011005641247ac82590099017e014904b00be006c022903880bf03e401490532096039c5a6404d8052412408a904a8067412c014c38f20a2017c0148033010e414a019c01b084a00cc82d8381070e0c0c2798e331d063c1c0de804d1ebe107c04880be810f006c042c32d09e501a656e806880f7022400d4069810e07640424029806600a202fc05f000640e202fc03300be00a6826802920ad017e02f903880c309a402c405f80660d44034877300be40d41198fbc80bf01a43b9809d00fa08cc7dd83871ccd00ce1c7805f006615c46f590388067017c030807b20a200cc21290388067017c030807b2072022c0449049209e414c0f28df3030a06740de8d55043a00cc0dc4089800a0fcc115808917da10f408d8342811f08746aa80050bb6334c08e8277171e12cc05f835d012a029c3c380d481170ad408b407b803640a2030c05f0326006c81c405f800640ac7dc805f00f63a040e2839b209d00be55886e9005d016e7b98315002100fe04a8aeb06fd00de0c5803700360a6402d806121ee00fc08a90f480b7018414c80370036016c88082cb08ae022c0cb9102811700dc032c01b21f1016e01f803700360a6402d911300e6477c6b5903c80b700dc00d82990316440c23d80110152049201fc1ad006f00dc001805a807b0ed4048403781f200dc0c5803c806f00fc1b98109133e177407c821d084a13cc01b837103fe08aa01bc7cd161e00d401b403f81f201942798383070202840eb81d509a600dc150834914920d2419b8428806b00d410f803e80cb062c89280f91aa2004202dc18b01f20192004c009010e0764669805a81130fdc4354071826e0cec69880ca803f01c4926400d801a007a041c00d078d020600680d280ff00341994053801a))) (q (ReplayFast.packedGroup 5 0x4412007c00f000a000c8814007801e00140019103000a000c003910100020e1c85a80050012000c00980111d5222f47f04007800a000c85a8015000a000c003401580060014009838f21ee000412c8be90aee176c1c180bf070209340c684870c8e2014286862d07fe0a7419783490086053c516845705c64412007c003000200140048013002201e4880800f21ee0c0c01b853f0a66016a007c00f0c1a00140008003022a42d2007c003000a0024009801100f24404148847f00ee00dc02c80750c5e177413084570c1606941b18370800b006c00084f3003200843a88349001e001427f8303243a00940d2400f8032006c27981bd133e0044007801d002e3b6400a900c802f006c000801900421d441a481bb065e0cdc02480bf025e053c142804708ae0dc402e801703490076008802103760a14009802708fe007406281e2803b00041c18381002200640108751069206ec19783370092004c05f812f029e063427a8027003a002403c801b01f20a1480c80630022006401087510692004c00d84f303ae00b462a802f08ae019a00ec0090022004c23f801900421d4418c81bb050a006c27981bd029601dc00e805900e600c425d86bb0c6618d417887110b8e17146a6878e804f006c2798011003206f401380151ff5009e00d80190081003e00780290056009a014c019005244fa007c001003200843a8834903760cbc19b8049017e04bc0a78005076a003a014c01b000202fc02484f3037a01540148fee805f2fe438f860b18ce1a82012c1bb050a005a010c0110036009400c800900420a448b1808522b9008600b8020804f000405f801b0092006427981bd133e3d3c7c780291cb5009601280010702006c279899f01f238cc01e402585de006c000802109e6075c01680a5007609f2010c01b09e6009427b821f0042006c00084f3034a06cc01281d70852172c02480bf025e1bf41b8845700260044033801900360024066808522c5009600d84f303ae06942e583490402080c18980bf0002012400c801b133e00d4097805f02f5006600d8001133e00240198025003239cc0428e748033006c012899f001200640428ec08033004c000802f0036267c0068033004a00642ef84f301063ba2012c01b000213cc0178033037a00947fa802722b50096000802f0071006600d84f3037a0064012803f231e009c804403f8032009400d84f3037a00240429193004e402a012c0250073006c004808509e606f48b080271fed00960008013009a006c27981bd236a009c80d40198026006c000899f001200640378085009a3baa00cc01b133e002476a80851dad003604580008013) (q (ReplayFast.packedGroup 2 0x43dc00a8011000e00041c38383003e002401680131d5243f400b910521fe1e845a685c102ba01ac3e987f120f60e047f084d301ae038407183ab155d0036006800e802f00040078003000a005c12c8be8802f000c002801521fa004c261814a802b00040078007000a000c009857701f20e3c09290f701fe) (ReplayFast.packedGroup 0 0x46002c0018005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36831 : (runProg 6 (evenMask 217) (s36831,get4 s36831 0) p36831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [15] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h25 h50 h51 h57 h66 h67 h74 h75 h85 h89 h98 h100 h105 h110 h114 h115 h119 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36831 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3828,(R Z7259 u74 74),(R u1 Z14 1)⟩,⟨Z1138,Z4745,Z1138,Z1138⟩,⟨Z1978,Z5519,Z1978,Z1978⟩,⟨Z2991,Z6580,Z2991,Z2991⟩⟩,⟨⟨Z334,Z4043,(R Z7416 u105 105),Z334⟩,⟨(R (R Z1358 u74 74) u89 89),Z4959,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2208,Z5744,Z2208,Z2208⟩,⟨Z3158,(R (R (R Z6767 u21 21) u75 75) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z627,Z4270,(R (R Z7575 u21 21) u85 85),Z627⟩,⟨(R u32 Z1534 32),Z5141,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2407 48),Z6008,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3399,(R Z6915 u74 74),Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4486,Z7794,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u100 (R u98 Z1845 98) 100),Z5299,(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨Z2754,(R Z6292 u75 75),Z2754,Z2754⟩,⟨Z3595,(R (R Z7109 u21 21) u85 85),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z194,Z3861,(R Z7291 u74 74),Z194⟩,⟨(R Z1195 u85 85),(R Z4783 u127 127),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2018,(R Z5576 u127 127),Z2018,Z2018⟩,⟨Z3035,(R (R Z6640 u105 105) u119 119),Z3035,Z3035⟩⟩,⟨⟨Z365,Z4102,Z7467,Z365⟩,⟨(R (R Z1409 u75 75) u89 89),Z5007,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u48 Z2255 48),Z5823,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3208 u110 110),(R Z6799 u105 105),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z654,Z4319,Z7630,Z654⟩,⟨(R u32 Z1576 32),(R Z5186 u127 127),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2466 48),Z6084,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3439,(R (R Z6973 u21 21) u85 85),Z3439,Z3439⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),(R Z4550 u127 127),(R Z7824 u105 105),(R (R Z932 u66 66) u114 114)⟩,⟨(R u100 Z1869 100),Z5368,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R Z2785 u114 114),(R Z6374 u105 105),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3665,(R Z7152 u105 105),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z251,Z3881,(R (R Z7328 u75 75) u119 119),Z251⟩,⟨(R u32 Z1221 32),(R Z4875 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),(R Z5642 u127 127),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3078,(R Z6692 u119 119),Z3078,Z3078⟩⟩,⟨⟨Z471,Z4162,(R (R Z7503 u21 21) u85 85),Z471⟩,⟨(R u96 Z1444 96),Z5060,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2308,Z5857,Z2308,Z2308⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z6825 u21 21) u85 85) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z680,Z4378,(R (R Z7666 u21 21) u85 85),Z680⟩,⟨(R u32 Z1633 32),Z5224,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2517 113),(R (R Z6172 u74 74) u75 75),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3488,(R (R Z7018 u105 105) u119 119),Z3488,Z3488⟩⟩,⟨⟨Z991,(R Z4646 u127 127),Z991,Z991⟩,⟨Z1900,Z5432,Z1900,Z1900⟩,⟨Z2841,Z6440,Z2841,Z2841⟩,⟨Z3715,(R (R Z7186 u74 74) u75 75),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3995,(R Z7374 u75 75),(R Z295 u66 66)⟩,⟨Z1307,Z4922,Z1307,Z1307⟩,⟨Z2155,(R Z5697 u127 127),Z2155,Z2155⟩,⟨Z3109,(R Z6741 u105 105),Z3109,Z3109⟩⟩,⟨⟨Z567,Z4230,Z7545,Z567⟩,⟨Z1508,Z5091,Z1508,Z1508⟩,⟨(R u48 Z2349 48),Z5934,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3337,(R Z6867 u105 105),Z3337,Z3337⟩⟩,⟨⟨Z742,Z4422,(R (R (R Z7682 u21 21) u85 85) u119 119),Z742⟩,⟨(R u96 Z1655 96),Z5261,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u49 Z2682 49),(R Z6224 u74 74),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3528,(R (R Z7064 u75 75) u119 119),Z3528,Z3528⟩⟩,⟨⟨Z1031,Z4710,Z1031,Z1031⟩,⟨Z1944,Z5473,Z1944,Z1944⟩,⟨Z2946,(R (R Z6472 u21 21) u85 85),Z2946,Z2946⟩,⟨Z3769,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3832,(R Z7267 u74 74),(R u65 Z31 65)⟩,⟨(R Z1142 u85 85),Z4754,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1990,Z5528,Z1990,Z1990⟩,⟨(R Z2997 u114 114),Z6594,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z341,Z4054,(R (R Z7426 u21 21) u85 85),Z341⟩,⟨Z1368,Z4971,Z1368,Z1368⟩,⟨Z2232,(R Z5749 u127 127),Z2232,Z2232⟩,⟨Z3179,(R Z6777 u75 75),Z3179,Z3179⟩⟩,⟨⟨Z634,Z4286,Z7600,Z634⟩,⟨(R u96 Z1548 96),Z5146,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2411 48),Z6026,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3418,(R Z6930 u75 75),Z3418,Z3418⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4502,(R Z7801 u105 105),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u100 Z1850 100),Z5304,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2759 u50 50),Z6314,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3616,(R (R Z7113 u21 21) u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3866,(R Z7307 u75 75),(R u1 Z205 1)⟩,⟨(R Z1199 u119 119),Z4800,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2027 u119 119),(R Z5580 u127 127),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z3049 u115 115),(R Z6652 u105 105),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z378,Z4111,Z7477,Z378⟩,⟨Z1413,(R Z5041 u127 127),Z1413,Z1413⟩,⟨(R u112 Z2274 112),(R Z5831 u127 127),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3228,(R (R Z6806 u21 21) u85 85),Z3228,Z3228⟩⟩,⟨⟨Z663,Z4339,(R (R Z7654 u21 21) u85 85),Z663⟩,⟨(R u32 Z1580 32),Z5194,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2473 112),Z6096,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3451,(R (R Z6977 u21 21) u85 85),Z3451,Z3451⟩⟩,⟨⟨Z941,Z4606,(R Z7830 u105 105),Z941⟩,⟨Z1879,(R Z5402 u127 127),Z1879,Z1879⟩,⟨Z2791,Z6392,Z2791,Z2791⟩,⟨Z3672,(R Z7159 u119 119),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z263,Z3885,(R (R (R Z7334 u21 21) u75 75) u85 85),Z263⟩,⟨(R u96 Z1236 96),Z4901,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 (R u100 Z2073 100) 112),Z5648,(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z3087,(R Z6700 u119 119),Z3087,Z3087⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4174,(R (R Z7507 u21 21) u85 85),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),Z5065,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2315,(R Z5862 u127 127),Z2315,Z2315⟩,⟨Z3320,Z6848,Z3320,Z3320⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4394,(R (R (R Z7670 u21 21) u85 85) u105 105),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1643 96),Z5235,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2646,(R (R (R Z6188 u21 21) u74 74) u85 85),Z2646,Z2646⟩,⟨Z3495,(R Z7032 u119 119),Z3495,Z3495⟩⟩,⟨⟨Z999,Z4662,Z999,Z999⟩,⟨Z1907,Z5437,Z1907,Z1907⟩,⟨Z2856,(R (R Z6458 u21 21) u85 85),Z2856,Z2856⟩,⟨Z3739,(R (R Z7195 u74 74) u105 105),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z300,Z4006,(R Z7386 u75 75),Z300⟩,⟨(R u25 Z1315 25),Z4928,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R u98 Z2176 98),Z5705,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3125,(R Z6750 u74 74),Z3125,Z3125⟩⟩,⟨⟨Z588,Z4239,(R Z7551 u105 105),Z588⟩,⟨(R Z1516 u85 85),(R Z5101 u127 127),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2359 48),Z5951,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3352,Z6875,Z3352,Z3352⟩⟩,⟨⟨Z749,Z4442,(R (R Z7686 u21 21) u85 85),Z749⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5265,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2693 49),(R Z6232 u74 74),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3542,Z7082,Z3542,Z3542⟩⟩,⟨⟨Z1038,(R Z4718 u127 127),Z1038,Z1038⟩,⟨(R Z1950 u34 34),(R Z5493 u127 127),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2965,(R (R (R Z6478 u21 21) u85 85) u119 119),Z2965,Z2965⟩,⟨Z3793,(R Z7225 u74 74),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3849,(R (R Z7273 u74 74) u105 105),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1146 u85 85),Z4763,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1998,Z5540,Z1998,Z1998⟩,⟨Z3006,(R Z6614 u119 119),Z3006,Z3006⟩⟩,⟨⟨(R Z348 u67 67),Z4067,(R (R (R Z7430 u21 21) u85 85) u119 119),(R Z348 u67 67)⟩,⟨(R u25 Z1376 25),Z4985,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨(R (R Z2239 u75 75) u105 105),Z5793,(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3184,Z6788,Z3184,Z3184⟩⟩,⟨⟨(R Z643 u9 9),Z4299,Z7611,(R Z643 u9 9)⟩,⟨(R u96 Z1558 96),(R Z5164 u127 127),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2432 112),(R Z6034 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3427,(R (R Z6947 u21 21) u85 85),Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4523,Z7811,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1854 100),(R Z5309 u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2770,Z6327,Z2770,Z2770⟩,⟨Z3620,(R (R Z7117 u21 21) u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3873,(R (R Z7313 u75 75) u105 105),(R u65 Z225 65)⟩,⟨(R u32 Z1206 32),(R Z4812 u127 127),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2038 48),(R Z5585 u127 127),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3054,Z6666,Z3054,Z3054⟩⟩,⟨⟨Z385,Z4123,Z7487,Z385⟩,⟨(R u32 Z1420 32),(R Z5050 u127 127),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2281 112),(R Z5837 u127 127),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3235,(R Z6814 u119 119),Z3235,Z3235⟩⟩,⟨⟨Z668,Z4355,(R (R Z7658 u21 21) u85 85),Z668⟩,⟨(R u96 Z1600 96),Z5202,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2481 112),Z6112,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3456,(R (R Z6981 u21 21) u85 85),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4614,(R Z7839 u119 119),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1887,(R Z5414 u127 127),Z1887,Z1887⟩,⟨Z2801,(R (R Z6404 u21 21) u85 85),Z2801,Z2801⟩,⟨Z3697,(R Z7168 u119 119),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3974,(R (R (R Z7338 u21 21) u75 75) u85 85),(R Z272 u2 2)⟩,⟨(R u96 Z1244 96),Z4906,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5661,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3099,(R Z6724 u105 105),Z3099,Z3099⟩⟩,⟨⟨Z518,Z4194,(R (R Z7511 u21 21) u85 85),Z518⟩,⟨(R u96 Z1458 96),Z5069,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2336,(R Z5867 u127 127),Z2336,Z2336⟩,⟨Z3324,Z6853,Z3324,Z3324⟩⟩,⟨⟨Z724,Z4406,(R (R (R Z7674 u21 21) u85 85) u119 119),Z724⟩,⟨(R u96 Z1647 96),Z5247,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),(R Z6204 u74 74),(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,⟨Z3501,(R Z7045 u74 74),Z3501,Z3501⟩⟩,⟨⟨Z1014,Z4678,Z1014,Z1014⟩,⟨(R Z1919 u97 97),Z5441,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2866,(R (R Z6463 u21 21) u85 85),Z2866,Z2866⟩,⟨Z3759,(R Z7201 u74 74),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z309,Z4023,(R (R Z7399 u21 21) u85 85),Z309⟩,⟨Z1327,Z4933,Z1327,Z1327⟩,⟨Z2193,(R Z5724 u127 127),Z2193,Z2193⟩,⟨Z3141,(R Z6758 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),(R Z4250 u127 127),(R Z7562 u119 119),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1520 32),(R Z5114 u127 127),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2363 48),Z5978,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3378,Z6887,Z3378,Z3378⟩⟩,⟨⟨Z770,Z4455,(R Z7772 u119 119),Z770⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5280,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2724 113),(R (R (R Z6247 u21 21) u75 75) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3560,(R Z7091 u119 119),Z3560,Z3560⟩⟩,⟨⟨Z1095,(R Z4727 u127 127),Z1095,Z1095⟩,⟨(R u98 Z1956 98),(R Z5502 u127 127),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2973,(R (R Z6486 u21 21) u85 85),Z2973,Z2973⟩,⟨Z3810,(R (R (R (R Z7231 u21 21) u74 74) u85 85) u105 105),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u100 Z185 100),Z3856,(R Z7284 u74 74),(R u100 Z185 100)⟩,⟨Z1167,Z4773,Z1167,Z1167⟩,⟨Z2007,Z5564,Z2007,Z2007⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6632 u105 105),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z353,Z4086,Z7455,Z353⟩,⟨Z1395,Z4998,Z1395,Z1395⟩,⟨(R u48 Z2243 48),(R Z5813 u127 127),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3202,Z6792,Z3202,Z3202⟩⟩,⟨⟨Z650,(R Z4311 u127 127),Z7621,Z650⟩,⟨Z1572,(R Z5182 u127 127),Z1572,Z1572⟩,⟨(R u48 Z2456 48),(R (R Z6054 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3433,(R (R Z6959 u21 21) u85 85),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4538,(R (R Z7819 u105 105) u119 119),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u100 (R u98 Z1859 98) 100),Z5332,(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,⟨Z2780,Z6350,Z2780,Z2780⟩,⟨Z3647,(R Z7145 u105 105),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3877,(R (R (R Z7320 u21 21) u75 75) u85 85),(R u65 Z238 65)⟩,⟨(R u32 Z1215 32),Z4854,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),Z5601,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3068,(R Z6676 u119 119),Z3068,Z3068⟩⟩,⟨⟨Z403,Z4138,Z7495,Z403⟩,⟨(R u32 Z1430 32),(R Z5055 u127 127),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2295,(R Z5849 u127 127),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6821 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z676,(R Z4366 u127 127),(R (R Z7662 u21 21) u85 85),Z676⟩,⟨(R u96 Z1606 96),Z5213,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2485 112),(R Z6142 u105 105),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3463,Z7011,Z3463,Z3463⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4634,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1894,Z5427,Z1894,Z1894⟩,⟨(R Z2808 u51 51),Z6426,(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3704,(R (R (R (R Z7176 u21 21) u74 74) u75 75) u85 85),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z288,Z3986,(R (R (R Z7342 u21 21) u75 75) u85 85),Z288⟩,⟨(R u25 Z1255 25),Z4915,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2140,(R Z5686 u127 127),Z2140,Z2140⟩,⟨Z3104,Z6735,Z3104,Z3104⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4210,Z7536,(R (R Z533 u3 3) u9 9)⟩,⟨(R u25 Z1479 25),Z5077,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R (R Z2343 u105 105) u110 110),(R Z5871 u127 127),(R (R Z2343 u105 105) u110 110),(R (R Z2343 u105 105) u110 110)⟩,⟨Z3328,Z6861,Z3328,Z3328⟩⟩,⟨⟨Z738,Z4414,(R (R (R Z7678 u21 21) u85 85) u119 119),Z738⟩,⟨(R u96 Z1651 96),Z5255,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u100 Z2673 100),(R Z6214 u74 74),(R u100 Z2673 100),(R u100 Z2673 100)⟩,⟨Z3510,(R (R (R Z7056 u21 21) u75 75) u85 85),Z3510,Z3510⟩⟩,⟨⟨Z1018,Z4694,Z1018,Z1018⟩,⟨Z1924,Z5451,Z1924,Z1924⟩,⟨Z2892,(R (R (R Z6468 u21 21) u85 85) u105 105),Z2892,Z2892⟩,⟨Z3763,(R (R Z7208 u74 74) u105 105),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4035,Z7410,(R Z323 u3 3)⟩,⟨(R (R Z1354 u74 74) u89 89),Z4946,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2202,Z5733,Z2202,Z2202⟩,⟨(R Z3154 u127 127),(R Z6762 u74 74),(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨Z620,Z4258,(R (R (R Z7571 u21 21) u85 85) u105 105),Z620⟩,⟨(R u32 Z1530 32),Z5132,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2403 48),Z5998,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3393,(R Z6902 u74 74),Z3393,Z3393⟩⟩,⟨⟨Z774,(R Z4467 u127 127),(R Z7787 u119 119),Z774⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),Z5287,(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,⟨Z2743,(R Z6276 u75 75),Z2743,Z2743⟩,⟨Z3572,(R Z7100 u105 105),Z3572,Z3572⟩⟩,⟨⟨Z1121,Z4736,Z1121,Z1121⟩,⟨Z1966,(R Z5507 u127 127),Z1966,Z1966⟩,⟨Z2982,(R (R Z6492 u21 21) u85 85),Z2982,Z2982⟩,⟨Z3823,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3829,(R Z7260 u74 74),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1139,Z4746,Z1139,Z1139⟩,⟨Z1980,(R Z5520 u127 127),Z1980,Z1980⟩,⟨(R Z2993 u114 114),Z6582,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z335,(R Z4046 u127 127),Z7421,Z335⟩,⟨(R Z1359 u74 74),Z4961,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2209,Z5745,Z2209,Z2209⟩,⟨Z3163,(R Z6773 u75 75),Z3163,Z3163⟩⟩,⟨⟨Z628,Z4278,(R (R Z7576 u21 21) u85 85),Z628⟩,⟨(R u32 Z1535 32),Z5143,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2408 48),Z6012,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3412,(R (R (R Z6920 u21 21) u75 75) u85 85),Z3412,Z3412⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4490,(R Z7797 u105 105),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u100 (R u98 Z1846 98) 100),Z5301,(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨(R Z2755 u50 50),Z6298,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3613,(R (R Z7110 u21 21) u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3862,(R Z7294 u75 75),(R u1 Z195 1)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4785,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2021,Z5577,Z2021,Z2021⟩,⟨Z3041,(R Z6646 u105 105),Z3041,Z3041⟩⟩,⟨⟨Z366,Z4106,(R (R Z7470 u105 105) u119 119),Z366⟩,⟨(R (R Z1410 u75 75) u89 89),Z5023,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u48 Z2261 48),Z5825,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3210 u110 110),(R Z6802 u119 119),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z656,Z4322,Z7632,Z656⟩,⟨(R u32 Z1577 32),(R Z5189 u127 127),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2467 48),(R Z6088 u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3445,(R (R Z6974 u21 21) u85 85),Z3445,Z3445⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),(R Z4551 u127 127),(R Z7825 u105 105),(R (R Z933 u66 66) u114 114)⟩,⟨Z1871,Z5371,Z1871,Z1871⟩,⟨(R Z2786 u114 114),Z6378,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3666,(R (R Z7154 u105 105) u119 119),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z255,Z3882,(R Z7329 u75 75),Z255⟩,⟨(R u96 Z1229 96),(R Z4888 u127 127),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 (R u100 Z2067 100) 112),Z5644,(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨Z3080,(R Z6693 u119 119),Z3080,Z3080⟩⟩,⟨⟨Z472,Z4166,(R (R Z7504 u21 21) u85 85),Z472⟩,⟨(R u96 Z1445 96),Z5061,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2312,(R Z5859 u127 127),Z2312,Z2312⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6826 u21 21) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z694,Z4386,(R (R (R Z7667 u21 21) u85 85) u105 105),Z694⟩,⟨(R u32 Z1636 32),Z5227,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2519 113),(R Z6182 u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3489,(R Z7020 u105 105),Z3489,Z3489⟩⟩,⟨⟨Z992,Z4650,Z992,Z992⟩,⟨Z1901,Z5434,Z1901,Z1901⟩,⟨Z2846,Z6444,Z2846,Z2846⟩,⟨Z3719,(R (R Z7187 u74 74) u75 75),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3998,(R Z7375 u75 75),(R Z296 u66 66)⟩,⟨(R u25 Z1309 25),Z4923,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R Z2158 u34 34),Z5700,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3115,(R Z6744 u119 119),Z3115,Z3115⟩⟩,⟨⟨Z569,Z4234,(R (R Z7548 u105 105) u119 119),Z569⟩,⟨(R (R Z1513 u85 85) u89 89),Z5094,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2350 48),Z5943,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3339,(R Z6868 u105 105),Z3339,Z3339⟩⟩,⟨⟨Z743,Z4426,(R (R (R Z7683 u21 21) u85 85) u119 119),Z743⟩,⟨(R u96 Z1656 96),Z5262,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u49 Z2686 49),(R Z6226 u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3531,Z7068,Z3531,Z3531⟩⟩,⟨⟨Z1035,Z4711,Z1035,Z1035⟩,⟨(R Z1945 u34 34),Z5478,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2958,(R (R Z6474 u21 21) u85 85),Z2958,Z2958⟩,⟨Z3771,(R (R Z7220 u74 74) u105 105),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3842,(R (R Z7268 u74 74) u119 119),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨(R Z1143 u85 85),Z4757,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1993,Z5529,Z1993,Z1993⟩,⟨(R Z2998 u114 114),(R Z6602 u105 105),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z342,Z4058,(R (R (R Z7427 u21 21) u85 85) u105 105),Z342⟩,⟨(R u25 Z1371 25),Z4973,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R Z2236 u105 105),Z5750,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3180,(R (R Z6781 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z638,Z4290,Z7602,Z638⟩,⟨(R u96 Z1549 96),(R Z5147 u127 127),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2428 112),Z6028,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3420,Z6932,Z3420,Z3420⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4506,(R Z7802 u105 105),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u100 Z1851 100),Z5305,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2762,Z6320,Z2762,Z2762⟩,⟨Z3617,(R (R (R Z7114 u21 21) u85 85) u119 119),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3868,(R (R (R Z7308 u21 21) u75 75) u85 85),(R u1 Z207 1)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4805,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R Z2028 u119 119),Z5582,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z3050 u115 115) u127 127),Z6656,(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨Z379,Z4114,Z7478,Z379⟩,⟨(R u32 Z1414 32),Z5043,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2275 112),Z5833,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3232,Z6809,Z3232,Z3232⟩⟩,⟨⟨Z665,Z4342,(R (R Z7655 u21 21) u85 85),Z665⟩,⟨(R u32 Z1581 32),Z5196,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2474 112),Z6098,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3452,(R (R (R Z6978 u21 21) u85 85) u119 119),Z3452,Z3452⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4607,(R Z7832 u105 105),(R (R Z958 u17 17) u51 51)⟩,⟨Z1880,(R Z5407 u127 127),Z1880,Z1880⟩,⟨Z2795,Z6394,Z2795,Z2795⟩,⟨Z3675,(R Z7163 u119 119),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z267,Z3886,(R (R (R Z7335 u21 21) u75 75) u85 85),Z267⟩,⟨(R u96 Z1238 96),(R Z4902 u127 127),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 (R u100 Z2074 100) 112),(R Z5649 u127 127),(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3088,Z6710,Z3088,Z3088⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4178,(R (R (R Z7508 u21 21) u85 85) u119 119),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z5066,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2318,Z5864,Z2318,Z2318⟩,⟨Z3321,(R Z6849 u105 105),Z3321,Z3321⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4398,(R (R (R Z7671 u21 21) u85 85) u105 105),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1644 96),Z5236,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R Z2649 u36 36) u50 50) u51 51),(R Z6198 u74 74),(R (R (R Z2649 u36 36) u50 50) u51 51),(R (R (R Z2649 u36 36) u50 50) u51 51)⟩,⟨Z3496,(R Z7033 u119 119),Z3496,Z3496⟩⟩,⟨⟨Z1001,Z4666,Z1001,Z1001⟩,⟨Z1911,Z5438,Z1911,Z1911⟩,⟨Z2861,(R (R Z6460 u21 21) u85 85),Z2861,Z2861⟩,⟨Z3741,(R Z7196 u74 74),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z302,Z4014,(R (R Z7393 u75 75) u119 119),Z302⟩,⟨(R u25 Z1316 25),Z4929,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u110 110),(R Z5706 u127 127),(R (R (R Z2185 u74 74) u105 105) u110 110),(R (R (R Z2185 u74 74) u105 105) u110 110)⟩,⟨(R Z3130 u57 57),(R Z6751 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z590,Z4242,Z7552,Z590⟩,⟨(R (R Z1517 u85 85) u89 89),Z5104,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2360 48),Z5956,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3355,Z6877,Z3355,Z3355⟩⟩,⟨⟨Z764,Z4446,(R (R Z7687 u21 21) u85 85),Z764⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5266,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2698 49),(R Z6244 u75 75),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3553,(R (R Z7083 u21 21) u85 85),Z3553,Z3553⟩⟩,⟨⟨Z1039,(R Z4719 u127 127),Z1039,Z1039⟩,⟨(R u98 Z1951 98),Z5495,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z6480 u21 21) u85 85) u119 119),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3794,(R Z7226 u74 74),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3852,(R (R (R Z7274 u74 74) u105 105) u119 119),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,⟨Z1147,(R Z4767 u127 127),Z1147,Z1147⟩,⟨Z1999,(R Z5541 u127 127),Z1999,Z1999⟩,⟨Z3009,(R Z6616 u119 119),Z3009,Z3009⟩⟩,⟨⟨(R Z349 u67 67),Z4070,(R (R Z7431 u21 21) u85 85),(R Z349 u67 67)⟩,⟨Z1377,Z4991,Z1377,Z1377⟩,⟨(R Z2240 u75 75),Z5804,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3189,(R Z6789 u119 119),Z3189,Z3189⟩⟩,⟨⟨Z645,Z4302,(R Z7616 u105 105),Z645⟩,⟨(R u96 Z1559 96),(R Z5171 u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2434 112),(R Z6035 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3428,(R Z6952 u105 105),Z3428,Z3428⟩⟩,⟨⟨Z883,Z4530,(R Z7812 u119 119),Z883⟩,⟨(R u100 (R u98 Z1856 98) 100),Z5310,(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,⟨Z2774,Z6332,Z2774,Z2774⟩,⟨Z3642,Z7137,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3874,(R Z7315 u75 75),(R u65 Z227 65)⟩,⟨(R u32 Z1209 32),Z4818,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2039 48),(R Z5586 u127 127),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3060,Z6668,Z3060,Z3060⟩⟩,⟨⟨Z391,Z4126,Z7488,Z391⟩,⟨(R u32 Z1424 32),Z5051,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 (R u100 Z2285 100) 112),(R Z5842 u127 127),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨Z3236,Z6815,Z3236,Z3236⟩⟩,⟨⟨Z669,Z4358,(R (R Z7659 u21 21) u85 85),Z669⟩,⟨(R u96 Z1601 96),Z5203,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2482 112),(R (R Z6122 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3458,(R Z7002 u105 105),Z3458,Z3458⟩⟩,⟨⟨Z967,(R Z4618 u127 127),(R Z7845 u119 119),Z967⟩,⟨Z1891,(R Z5416 u127 127),Z1891,Z1891⟩,⟨Z2802,Z6414,Z2802,Z2802⟩,⟨Z3699,Z7172,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z282,Z3975,(R (R (R (R Z7339 u21 21) u75 75) u85 85) u119 119),Z282⟩,⟨(R u96 Z1245 96),Z4909,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z5679 u127 127),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3100,Z6726,Z3100,Z3100⟩⟩,⟨⟨Z519,Z4198,(R Z7532 u105 105),Z519⟩,⟨Z1463,Z5070,Z1463,Z1463⟩,⟨Z2337,(R Z5868 u127 127),Z2337,Z2337⟩,⟨Z3325,(R Z6856 u105 105),Z3325,Z3325⟩⟩,⟨⟨Z735,Z4407,(R (R Z7675 u21 21) u85 85),Z735⟩,⟨(R u96 Z1648 96),Z5250,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2653 u36 36) u51 51),(R (R Z6206 u74 74) u105 105),(R (R Z2653 u36 36) u51 51),(R (R Z2653 u36 36) u51 51)⟩,⟨Z3503,(R (R Z7046 u74 74) u105 105),Z3503,Z3503⟩⟩,⟨⟨Z1015,Z4682,Z1015,Z1015⟩,⟨(R Z1920 u97 97),(R Z5442 u127 127),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R Z2887 u119 119),(R (R Z6464 u21 21) u85 85),(R Z2887 u119 119),(R Z2887 u119 119)⟩,⟨Z3760,(R Z7202 u74 74),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z310,Z4026,Z7403,Z310⟩,⟨Z1333,Z4935,Z1333,Z1333⟩,⟨Z2199,Z5727,Z2199,Z2199⟩,⟨Z3151,(R Z6759 u74 74),Z3151,Z3151⟩⟩,⟨⟨(R Z616 u75 75),(R Z4251 u127 127),Z7566,(R Z616 u75 75)⟩,⟨(R u32 Z1521 32),Z5116,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2364 48),(R (R Z5981 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3384,(R (R Z6889 u21 21) u85 85),Z3384,Z3384⟩⟩,⟨⟨(R Z771 u75 75),Z4458,Z7774,(R Z771 u75 75)⟩,⟨Z1765,Z5282,Z1765,Z1765⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R (R Z6248 u21 21) u75 75) u85 85),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3561,(R (R Z7095 u21 21) u85 85),Z3561,Z3561⟩⟩,⟨⟨Z1114,(R Z4730 u127 127),Z1114,Z1114⟩,⟨(R u98 Z1957 98),Z5503,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2975,(R (R Z6488 u21 21) u85 85),Z2975,Z2975⟩,⟨Z3813,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u100 Z186 100),Z3858,(R Z7286 u74 74),(R u100 Z186 100)⟩,⟨(R Z1172 u21 21),Z4775,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2010,Z5569,Z2010,Z2010⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6634 u105 105),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z354,Z4090,Z7458,Z354⟩,⟨Z1404,Z4999,Z1404,Z1404⟩,⟨(R u48 Z2248 48),Z5814,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3205 u110 110),Z6793,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z651,Z4314,(R Z7627 u119 119),Z651⟩,⟨(R u32 Z1573 32),Z5183,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2457 48),(R (R Z6056 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3434,(R Z6964 u105 105),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4539,(R Z7820 u105 105),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u100 (R u98 Z1860 98) 100),(R Z5339 u127 127),(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨(R Z2781 u114 114),(R (R Z6353 u21 21) u85 85),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3649,Z7146,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3878,(R Z7323 u75 75),(R Z244 u85 85)⟩,⟨(R u32 Z1216 32),(R Z4858 u127 127),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),Z5603,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3074,Z6680,Z3074,Z3074⟩⟩,⟨⟨Z404,Z4142,Z7496,Z404⟩,⟨(R u32 Z1431 32),(R Z5056 u127 127),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2300,Z5850,Z2300,Z2300⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z6822 u21 21) u85 85) u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z677,(R Z4367 u127 127),(R (R (R Z7663 u21 21) u85 85) u119 119),Z677⟩,⟨(R u32 Z1628 32),Z5217,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 (R Z2487 u110 110) 112),Z6152,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3464,(R Z7012 u119 119),Z3464,Z3464⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4635,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1896,Z5429,Z1896,Z1896⟩,⟨(R Z2810 u51 51),Z6428,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3706,(R (R Z7179 u74 74) u75 75),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z289,Z3987,(R Z7364 u75 75),Z289⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z4916,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2143,(R Z5692 u127 127),Z2143,Z2143⟩,⟨Z3105,(R (R Z6736 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4211,Z7537,(R (R Z534 u3 3) u9 9)⟩,⟨(R u25 Z1485 25),Z5083,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R (R Z2344 u105 105) u110 110),(R Z5872 u127 127),(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,⟨Z3331,(R Z6863 u105 105),Z3331,Z3331⟩⟩,⟨⟨Z739,Z4415,(R (R Z7679 u21 21) u85 85),Z739⟩,⟨(R u96 Z1652 96),Z5256,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u100 Z2674 100),(R Z6216 u74 74),(R u100 Z2674 100),(R u100 Z2674 100)⟩,⟨Z3512,(R Z7060 u75 75),Z3512,Z3512⟩⟩,⟨⟨Z1019,Z4695,Z1019,Z1019⟩,⟨Z1927,(R Z5453 u127 127),Z1927,Z1927⟩,⟨(R u113 Z2921 113),(R (R Z6469 u21 21) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3764,(R Z7209 u74 74),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4038,(R (R Z7411 u21 21) u85 85),(R Z326 u3 3)⟩,⟨(R Z1355 u89 89),(R Z4951 u127 127),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2203,Z5738,Z2203,Z2203⟩,⟨(R Z3155 u127 127),(R Z6763 u74 74),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨Z621,Z4259,(R (R Z7572 u21 21) u85 85),Z621⟩,⟨(R u32 Z1531 32),Z5133,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2404 48),Z6000,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3394,(R Z6903 u74 74),Z3394,Z3394⟩⟩,⟨⟨(R Z775 u75 75),Z4470,Z7789,(R Z775 u75 75)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5293,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2748,(R Z6284 u75 75),Z2748,Z2748⟩,⟨Z3589,Z7101,Z3589,Z3589⟩⟩,⟨⟨Z1133,Z4737,Z1133,Z1133⟩,⟨(R u98 Z1969 98),(R Z5508 u127 127),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2984,Z6570,Z2984,Z2984⟩,⟨Z3824,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R Z7262 u74 74),(R u65 Z28 65)⟩,⟨Z1140,(R Z4750 u127 127),Z1140,Z1140⟩,⟨Z1988,Z5524,Z1988,Z1988⟩,⟨(R Z2994 u114 114),Z6584,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z336,(R Z4047 u127 127),Z7422,Z336⟩,⟨Z1360,Z4962,Z1360,Z1360⟩,⟨Z2212,(R Z5746 u127 127),Z2212,Z2212⟩,⟨Z3175,(R (R Z6775 u75 75) u119 119),Z3175,Z3175⟩⟩,⟨⟨Z632,Z4279,(R (R Z7577 u21 21) u85 85),Z632⟩,⟨(R u96 Z1546 96),Z5144,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2409 48),(R Z6016 u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3413,(R Z6924 u75 75),Z3413,Z3413⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4494,(R Z7798 u105 105),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u100 (R u98 Z1847 98) 100),(R Z5302 u127 127),(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨(R Z2756 u50 50),(R (R Z6302 u21 21) u85 85),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3614,(R (R (R Z7111 u21 21) u85 85) u105 105),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3863,(R (R (R Z7295 u21 21) u75 75) u85 85),(R u1 Z199 1)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4791,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R Z2024 u119 119),Z5578,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z3046 u115 115) u127 127),(R Z6648 u105 105),(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨Z372,Z4107,(R Z7473 u105 105),Z372⟩,⟨(R Z1411 u75 75),Z5026,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2269 112),Z5826,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3222,Z6803,Z3222,Z3222⟩⟩,⟨⟨Z657,Z4334,(R (R Z7652 u21 21) u85 85),Z657⟩,⟨(R u32 Z1578 32),(R Z5191 u127 127),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2468 48),Z6092,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3446,(R (R (R Z6975 u21 21) u85 85) u105 105),Z3446,Z3446⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4590,(R (R Z7827 u105 105) u119 119),(R (R Z934 u66 66) u114 114)⟩,⟨Z1873,(R Z5372 u127 127),Z1873,Z1873⟩,⟨Z2789,Z6384,Z2789,Z2789⟩,⟨Z3668,(R Z7156 u105 105),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z261,Z3883,(R Z7330 u75 75),Z261⟩,⟨(R u96 Z1232 96),Z4898,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),Z5645,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3081,(R Z6694 u119 119),Z3081,Z3081⟩⟩,⟨⟨Z475,Z4170,(R (R (R Z7505 u21 21) u85 85) u105 105),Z475⟩,⟨(R u96 Z1446 96),Z5062,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2313,Z5860,Z2313,Z2313⟩,⟨Z3317,(R (R Z6827 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨Z695,Z4387,(R (R (R Z7668 u21 21) u85 85) u105 105),Z695⟩,⟨(R u32 Z1638 32),Z5229,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R Z6185 u21 21) u74 74) u85 85),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩,⟨Z3491,(R Z7021 u105 105),Z3491,Z3491⟩⟩,⟨⟨Z993,Z4654,Z993,Z993⟩,⟨Z1905,Z5435,Z1905,Z1905⟩,⟨Z2852,Z6448,Z2852,Z2852⟩,⟨Z3733,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3999,(R (R (R Z7379 u75 75) u105 105) u119 119),(R Z298 u66 66)⟩,⟨(R u25 Z1312 25),Z4924,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2159,Z5702,Z2159,Z2159⟩,⟨Z3120,Z6745,Z3120,Z3120⟩⟩,⟨⟨Z574,Z4235,(R Z7549 u105 105),Z574⟩,⟨(R (R Z1514 u85 85) u89 89),Z5097,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2351 48),Z5946,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3341,(R Z6870 u119 119),Z3341,Z3341⟩⟩,⟨⟨Z747,Z4434,(R (R (R Z7684 u21 21) u85 85) u119 119),Z747⟩,⟨(R u96 Z1657 96),Z5263,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u49 Z2687 49),(R Z6228 u74 74),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3533,(R (R Z7070 u21 21) u85 85),Z3533,Z3533⟩⟩,⟨⟨Z1036,Z4714,Z1036,Z1036⟩,⟨(R Z1946 u34 34),(R Z5480 u127 127),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2959,(R (R Z6475 u21 21) u85 85),Z2959,Z2959⟩,⟨Z3773,(R Z7221 u74 74),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3847,(R Z7270 u74 74),Z141⟩,⟨(R Z1144 u85 85),Z4760,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1996,Z5530,Z1996,Z1996⟩,⟨Z2999,Z6608,Z2999,Z2999⟩⟩,⟨⟨Z346,Z4062,(R (R Z7428 u21 21) u85 85),Z346⟩,⟨(R u25 Z1374 25),Z4974,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z5751 u127 127),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3181,Z6784,Z3181,Z3181⟩⟩,⟨⟨(R Z639 u9 9),Z4294,Z7603,(R Z639 u9 9)⟩,⟨(R u96 Z1556 96),Z5157,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2429 112),Z6030,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3422,(R (R Z6934 u21 21) u85 85),Z3422,Z3422⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4510 u127 127),(R Z7808 u119 119),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u100 Z1852 100),(R Z5306 u127 127),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2763,(R Z6324 u105 105),Z2763,Z2763⟩,⟨Z3618,(R (R Z7115 u21 21) u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3869,(R Z7311 u75 75),(R u1 Z212 1)⟩,⟨Z1201,Z4807,Z1201,Z1201⟩,⟨Z2030,(R Z5583 u127 127),Z2030,Z2030⟩,⟨(R (R Z3051 u115 115) u127 127),(R Z6658 u119 119),(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨Z380,(R Z4118 u127 127),Z7480,Z380⟩,⟨(R u32 Z1418 32),(R Z5046 u127 127),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 (R u100 Z2279 100) 112),(R Z5834 u127 127),(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨Z3233,(R Z6811 u105 105),Z3233,Z3233⟩⟩,⟨⟨Z666,Z4346,(R (R (R Z7656 u21 21) u85 85) u119 119),Z666⟩,⟨(R u32 Z1582 32),Z5197,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2475 112),(R Z6102 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3454,(R (R Z6979 u21 21) u85 85),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4610,(R Z7837 u119 119),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1885,Z5410,Z1885,Z1885⟩,⟨Z2796,(R (R Z6401 u21 21) u85 85),Z2796,Z2796⟩,⟨Z3677,Z7166,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3927,(R (R (R (R Z7336 u21 21) u75 75) u85 85) u105 105),(R Z268 u2 2)⟩,⟨(R u96 Z1241 96),(R Z4903 u127 127),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),(R Z5652 u127 127),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3093,Z6712,Z3093,Z3093⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z4186 u127 127),(R (R Z7509 u21 21) u85 85),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1456 96),Z5067,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2319,(R Z5865 u127 127),Z2319,Z2319⟩,⟨Z3322,Z6851,Z3322,Z3322⟩⟩,⟨⟨(R Z721 u110 110),Z4399,(R (R (R Z7672 u21 21) u85 85) u105 105),(R Z721 u110 110)⟩,⟨(R u96 Z1645 96),Z5241,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6200 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3498,Z7034,Z3498,Z3498⟩⟩,⟨⟨Z1005,(R Z4670 u127 127),Z1005,Z1005⟩,⟨Z1912,Z5439,Z1912,Z1912⟩,⟨Z2864,(R (R Z6461 u21 21) u85 85),Z2864,Z2864⟩,⟨Z3756,(R Z7199 u74 74),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z304,Z4018,(R Z7395 u75 75),Z304⟩,⟨(R u25 Z1317 25),Z4930,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨Z2189,(R Z5707 u127 127),Z2189,Z2189⟩,⟨Z3137,(R (R (R Z6752 u21 21) u74 74) u85 85),Z3137,Z3137⟩⟩,⟨⟨Z591,Z4243,(R Z7553 u119 119),Z591⟩,⟨(R (R Z1518 u85 85) u89 89),Z5107,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2361 48),(R Z5962 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3357,(R Z6878 u119 119),Z3357,Z3357⟩⟩,⟨⟨Z765,Z4450,(R Z7769 u105 105),Z765⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5267 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2712 113),(R (R (R Z6245 u21 21) u75 75) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3555,(R Z7088 u105 105),Z3555,Z3555⟩⟩,⟨⟨Z1040,Z4722,Z1040,Z1040⟩,⟨Z1953,(R Z5498 u127 127),Z1953,Z1953⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6482 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3799,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u36 36),Z3854,(R Z7280 u74 74),(R (R (R Z165 u2 2) u3 3) u36 36)⟩,⟨Z1148,Z4769,Z1148,Z1148⟩,⟨Z2001,Z5557,Z2001,Z2001⟩,⟨Z3018,Z6624,Z3018,Z3018⟩⟩,⟨⟨(R Z351 u67 67),Z4074,(R (R Z7432 u21 21) u85 85),(R Z351 u67 67)⟩,⟨Z1380,Z4994,Z1380,Z1380⟩,⟨(R (R Z2241 u75 75) u105 105),(R Z5810 u127 127),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3191,Z6790,Z3191,Z3191⟩⟩,⟨⟨Z647,Z4306,(R Z7617 u105 105),Z647⟩,⟨(R u96 Z1560 96),Z5173,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2436 112),(R Z6036 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3430,Z6954,Z3430,Z3430⟩⟩,⟨⟨Z894,Z4534,(R Z7813 u119 119),Z894⟩,⟨(R u100 (R u98 Z1857 98) 100),(R Z5312 u127 127),(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,⟨Z2775,(R Z6336 u119 119),Z2775,Z2775⟩,⟨Z3644,(R Z7138 u105 105),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3875,(R (R Z7316 u75 75) u119 119),(R u65 Z231 65)⟩,⟨(R u32 Z1210 32),(R Z4825 u127 127),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2044 48),Z5592,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3061,Z6670,Z3061,Z3061⟩⟩,⟨⟨Z400,Z4130,(R (R Z7489 u21 21) u85 85),Z400⟩,⟨(R u32 Z1425 32),(R Z5053 u127 127),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 (R u100 Z2286 100) 112),(R Z5846 u127 127),(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨Z3264,Z6816,Z3264,Z3264⟩⟩,⟨⟨Z670,Z4359,(R (R (R Z7660 u21 21) u85 85) u105 105),Z670⟩,⟨(R u96 Z1603 96),Z5209,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2483 112),(R (R Z6123 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3460,Z7007,Z3460,Z3460⟩⟩,⟨⟨(R Z984 u115 115),Z4626,Z7847,(R Z984 u115 115)⟩,⟨Z1892,(R Z5417 u127 127),Z1892,Z1892⟩,⟨Z2803,Z6420,Z2803,Z2803⟩,⟨Z3701,(R (R Z7174 u74 74) u75 75),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z283,Z3978,(R (R (R Z7340 u21 21) u75 75) u85 85),Z283⟩,⟨(R u96 Z1247 96),Z4910,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5681,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3101,(R Z6727 u119 119),Z3101,Z3101⟩⟩,⟨⟨Z522,Z4202,Z7533,Z522⟩,⟨Z1466,Z5071,Z1466,Z1466⟩,⟨Z2341,Z5869,Z2341,Z2341⟩,⟨Z3326,Z6858,Z3326,Z3326⟩⟩,⟨⟨Z736,Z4410,(R (R Z7676 u21 21) u85 85),Z736⟩,⟨(R u96 Z1649 96),Z5253,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u100 Z2671 100),(R (R Z6208 u74 74) u105 105),(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3505,(R (R Z7049 u74 74) u119 119),Z3505,Z3505⟩⟩,⟨⟨Z1016,Z4686,Z1016,Z1016⟩,⟨(R Z1922 u97 97),Z5448,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R Z2890 u119 119),(R (R (R Z6465 u21 21) u85 85) u105 105),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3761,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z320,Z4027,(R Z7404 u105 105),Z320⟩,⟨Z1348,(R Z4936 u127 127),Z1348,Z1348⟩,⟨Z2200,Z5730,Z2200,Z2200⟩,⟨(R Z3152 u127 127),(R (R Z6760 u74 74) u119 119),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨(R Z617 u74 74),Z4254,(R (R Z7569 u21 21) u85 85),(R Z617 u74 74)⟩,⟨(R u32 Z1522 32),Z5122,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2401,(R (R Z5982 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3385,Z6892,Z3385,Z3385⟩⟩,⟨⟨(R Z772 u75 75),Z4462,(R Z7776 u105 105),(R Z772 u75 75)⟩,⟨(R (R Z1786 u36 36) u51 51),(R Z5284 u127 127),(R (R Z1786 u36 36) u51 51),(R (R Z1786 u36 36) u51 51)⟩,⟨Z2734,(R (R Z6268 u75 75) u105 105),Z2734,Z2734⟩,⟨Z3564,Z7098,Z3564,Z3564⟩⟩,⟨⟨(R Z1116 u21 21),Z4733,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1960,(R Z5505 u127 127),Z1960,Z1960⟩,⟨Z2978,(R (R Z6490 u21 21) u85 85),Z2978,Z2978⟩,⟨Z3816,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3859,(R (R Z7288 u74 74) u119 119),(R u100 Z187 100)⟩,⟨Z1180,Z4778,Z1180,Z1180⟩,⟨Z2014,Z5570,Z2014,Z2014⟩,⟨Z3028,(R Z6636 u105 105),Z3028,Z3028⟩⟩,⟨⟨Z356,Z4094,Z7459,Z356⟩,⟨(R (R Z1407 u75 75) u89 89),Z5000,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u48 Z2249 48),(R Z5815 u127 127),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3206,(R (R Z6794 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z652,Z4315,(R Z7628 u119 119),Z652⟩,⟨(R u32 Z1574 32),Z5184,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2461 48),Z6066,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3436,Z6966,Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4546,(R Z7821 u105 105),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u100 Z1863 100),Z5357,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2782 u114 114),(R (R Z6354 u21 21) u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3651,(R Z7148 u119 119),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z247,Z3879,(R (R Z7325 u75 75) u105 105),Z247⟩,⟨(R u32 Z1218 32),Z4868,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 (R u100 Z2061 100) 112),Z5623,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z3075,Z6684,Z3075,Z3075⟩⟩,⟨⟨Z405,Z4147,(R Z7497 u119 119),Z405⟩,⟨(R u32 Z1432 32),Z5058,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2305,(R Z5851 u127 127),Z2305,Z2305⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6823 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z678,Z4370,(R (R Z7664 u21 21) u85 85),Z678⟩,⟨(R u32 Z1629 32),(R Z5221 u127 127),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6160,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3465,Z7014,Z3465,Z3465⟩⟩,⟨⟨Z989,Z4638,Z989,Z989⟩,⟨Z1897,(R Z5430 u127 127),Z1897,Z1897⟩,⟨(R Z2813 u51 51),Z6432,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3708,(R (R (R Z7184 u74 74) u75 75) u119 119),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z293,Z3990,(R (R Z7366 u75 75) u119 119),Z293⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R Z4920 u127 127),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2146,Z5694,Z2146,Z2146⟩,⟨Z3107,Z6739,Z3107,Z3107⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4222,(R Z7539 u105 105),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1490 u21 21),(R Z5087 u127 127),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R Z2345 u110 110),Z5879,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3333,(R Z6864 u105 105),Z3333,Z3333⟩⟩,⟨⟨Z740,(R Z4418 u127 127),(R (R Z7680 u21 21) u85 85),Z740⟩,⟨(R u96 Z1653 96),(R Z5257 u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z6220 u74 74) u119 119),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3514,(R (R Z7061 u75 75) u105 105),Z3514,Z3514⟩⟩,⟨⟨Z1028,Z4702,Z1028,Z1028⟩,⟨Z1932,Z5459,Z1932,Z1932⟩,⟨(R u113 Z2924 113),(R (R Z6470 u21 21) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3765,(R Z7212 u74 74),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z329,Z4039,Z7414,Z329⟩,⟨(R (R Z1356 u74 74) u89 89),Z4953,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2204,Z5741,Z2204,Z2204⟩,⟨Z3156,(R Z6765 u75 75),Z3156,Z3156⟩⟩,⟨⟨Z622,Z4262,(R (R Z7573 u21 21) u85 85),Z622⟩,⟨(R u32 Z1532 32),(R Z5137 u127 127),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2405 48),(R Z6002 u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3395,(R (R (R Z6905 u21 21) u74 74) u85 85),Z3395,Z3395⟩⟩,⟨⟨Z777,Z4478,(R Z7791 u119 119),Z777⟩,⟨(R u100 Z1796 100),(R Z5297 u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2749,(R Z6288 u75 75),Z2749,Z2749⟩,⟨Z3591,(R Z7103 u119 119),Z3591,Z3591⟩⟩,⟨⟨Z1134,Z4742,Z1134,Z1134⟩,⟨(R Z1974 u110 110),Z5514,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2985,Z6572,Z2985,Z2985⟩,⟨Z3826,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3831,(R (R Z7265 u74 74) u105 105),(R u65 Z29 65)⟩,⟨Z1141,Z4751,Z1141,Z1141⟩,⟨Z1989,Z5526,Z1989,Z1989⟩,⟨(R Z2996 u114 114),(R Z6586 u119 119),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z340,Z4050,(R (R Z7425 u21 21) u85 85),Z340⟩,⟨(R u25 Z1362 25),(R Z4965 u127 127),(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2223,Z5748,Z2223,Z2223⟩,⟨Z3176,(R Z6776 u75 75),Z3176,Z3176⟩⟩,⟨⟨Z633,Z4282,(R Z7598 u105 105),Z633⟩,⟨(R u96 Z1547 96),Z5145,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2410 48),Z6020,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3417,(R Z6926 u75 75),Z3417,Z3417⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4498,(R (R Z7799 u105 105) u119 119),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u100 (R u98 Z1848 98) 100),Z5303,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨(R Z2757 u50 50),(R (R Z6304 u21 21) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3615,(R (R Z7112 u21 21) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3864,(R Z7305 u75 75),(R u1 Z201 1)⟩,⟨(R (R Z1198 u85 85) u119 119),(R Z4798 u127 127),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2025,Z5579,Z2025,Z2025⟩,⟨(R (R Z3047 u115 115) u127 127),(R Z6650 u105 105),(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨Z377,Z4110,Z7476,Z377⟩,⟨(R (R Z1412 u75 75) u89 89),(R Z5028 u127 127),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u112 (R u100 Z2273 100) 112),(R Z5827 u127 127),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3226,Z6804,Z3226,Z3226⟩⟩,⟨⟨Z660,Z4338,(R (R (R Z7653 u21 21) u85 85) u105 105),Z660⟩,⟨(R u32 Z1579 32),(R Z5192 u127 127),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2471 48),Z6094,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3447,(R (R Z6976 u21 21) u85 85),Z3447,Z3447⟩⟩,⟨⟨Z936,Z4598,(R (R Z7828 u105 105) u119 119),Z936⟩,⟨Z1875,(R Z5389 u127 127),Z1875,Z1875⟩,⟨Z2790,Z6390,Z2790,Z2790⟩,⟨Z3670,(R Z7157 u105 105),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z262,Z3884,(R Z7331 u75 75),Z262⟩,⟨(R u96 Z1235 96),(R Z4900 u127 127),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),(R Z5646 u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3082,(R Z6698 u119 119),Z3082,Z3082⟩⟩,⟨⟨Z478,Z4171,(R (R Z7506 u21 21) u85 85),Z478⟩,⟨(R u96 Z1450 96),Z5064,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2314,(R Z5861 u127 127),Z2314,Z2314⟩,⟨Z3319,(R (R Z6828 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z697,Z4390,(R (R (R (R Z7669 u21 21) u85 85) u105 105) u119 119),Z697⟩,⟨(R u32 Z1642 32),Z5230,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2628,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2628,Z2628⟩,⟨Z3493,Z7029,Z3493,Z3493⟩⟩,⟨⟨Z995,Z4659,Z995,Z995⟩,⟨Z1906,Z5436,Z1906,Z1906⟩,⟨Z2853,(R (R Z6457 u21 21) u85 85),Z2853,Z2853⟩,⟨Z3735,(R Z7193 u74 74),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4002,(R (R Z7381 u75 75) u105 105),(R Z299 u66 66)⟩,⟨(R u25 Z1313 25),Z4926,(R u25 Z1313 25),(R u25 Z1313 25)⟩,⟨(R Z2162 u34 34),(R Z5704 u127 127),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3121,(R (R Z6748 u74 74) u75 75),Z3121,Z3121⟩⟩,⟨⟨Z586,Z4238,(R Z7550 u105 105),Z586⟩,⟨(R Z1515 u89 89),Z5100,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2352 48),Z5950,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3351,Z6872,Z3351,Z3351⟩⟩,⟨⟨Z748,Z4438,(R (R Z7685 u21 21) u85 85),Z748⟩,⟨(R u96 Z1658 96),Z5264,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u49 Z2692 49),(R Z6230 u74 74),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3540,(R Z7078 u119 119),Z3540,Z3540⟩⟩,⟨⟨Z1037,Z4715,Z1037,Z1037⟩,⟨Z1948,(R Z5487 u127 127),Z1948,Z1948⟩,⟨Z2962,(R (R Z6476 u21 21) u85 85),Z2962,Z2962⟩,⟨Z3774,(R Z7224 u74 74),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3848,(R (R Z7272 u74 74) u105 105),Z158⟩,⟨(R Z1145 u85 85),Z4762,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1997,Z5537,Z1997,Z1997⟩,⟨Z3005,Z6612,Z3005,Z3005⟩⟩,⟨⟨(R Z347 u67 67),Z4066,(R (R Z7429 u21 21) u85 85),(R Z347 u67 67)⟩,⟨(R u25 Z1375 25),Z4979,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R (R Z2238 u75 75) u105 105),(R Z5752 u127 127),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3182,Z6787,Z3182,Z3182⟩⟩,⟨⟨(R Z640 u9 9),Z4298,(R Z7605 u105 105),(R Z640 u9 9)⟩,⟨(R u96 Z1557 96),Z5160,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2431 112),Z6032,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3424,Z6943,Z3424,Z3424⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4522,Z7809,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1853 100),Z5307,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2769,Z6325,Z2769,Z2769⟩,⟨Z3619,(R (R Z7116 u21 21) u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3870,(R Z7312 u75 75),(R u65 Z221 65)⟩,⟨(R u32 Z1203 32),Z4811,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2032 48),Z5584,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3052,Z6664,Z3052,Z3052⟩⟩,⟨⟨Z382,(R Z4119 u127 127),(R Z7485 u119 119),Z382⟩,⟨(R u32 Z1419 32),Z5047,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2280 112),(R Z5836 u127 127),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3234,Z6812,Z3234,Z3234⟩⟩,⟨⟨Z667,Z4354,(R (R Z7657 u21 21) u85 85),Z667⟩,⟨(R u96 Z1599 96),Z5200,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2476 112),Z6110,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3455,(R (R Z6980 u21 21) u85 85),Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4611,(R Z7838 u119 119),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1886,(R Z5411 u127 127),Z1886,Z1886⟩,⟨Z2797,(R (R Z6402 u21 21) u85 85),Z2797,Z2797⟩,⟨Z3684,(R Z7167 u119 119),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3931,(R (R (R Z7337 u21 21) u75 75) u85 85),(R Z270 u2 2)⟩,⟨(R u96 Z1242 96),Z4904,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2084,Z5658,Z2084,Z2084⟩,⟨Z3094,(R (R Z6719 u21 21) u85 85),Z3094,Z3094⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4190,(R (R Z7510 u21 21) u85 85),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1457 96),Z5068,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2335,Z5866,Z2335,Z2335⟩,⟨Z3323,(R Z6852 u119 119),Z3323,Z3323⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4402,(R (R Z7673 u21 21) u85 85),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1646 96),Z5242,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),(R Z6202 u74 74),(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,⟨Z3500,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3500,Z3500⟩⟩,⟨⟨Z1008,Z4674,Z1008,Z1008⟩,⟨(R Z1918 u97 97),Z5440,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2865,(R (R Z6462 u21 21) u85 85),Z2865,Z2865⟩,⟨Z3758,(R Z7200 u74 74),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z308,Z4022,(R Z7397 u75 75),Z308⟩,⟨Z1324,Z4932,Z1324,Z1324⟩,⟨Z2192,Z5720,Z2192,Z2192⟩,⟨Z3139,(R Z6755 u74 74),Z3139,Z3139⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4246,Z7555,(R (R Z613 u74 74) u75 75)⟩,⟨Z1519,Z5110,Z1519,Z1519⟩,⟨(R u48 Z2362 48),Z5970,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3375,(R Z6879 u119 119),Z3375,Z3375⟩⟩,⟨⟨Z766,Z4454,Z7771,Z766⟩,⟨(R u100 (R u98 Z1749 98) 100),Z5279,(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨(R u113 Z2713 113),(R (R (R Z6246 u21 21) u75 75) u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3559,Z7089,Z3559,Z3559⟩⟩,⟨⟨Z1041,(R Z4726 u127 127),Z1041,Z1041⟩,⟨Z1954,Z5501,Z1954,Z1954⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6484 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3800,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z166 u3 3) u36 36),Z3855,(R Z7281 u74 74),(R (R Z166 u3 3) u36 36)⟩,⟨Z1165,Z4772,Z1165,Z1165⟩,⟨Z2004,Z5563,Z2004,Z2004⟩,⟨(R (R Z3021 u51 51) u57 57),Z6628,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z352 u67 67),Z4078,(R (R Z7433 u21 21) u85 85),(R Z352 u67 67)⟩,⟨Z1385,Z4996,Z1385,Z1385⟩,⟨Z2242,Z5811,Z2242,Z2242⟩,⟨Z3193,Z6791,Z3193,Z3193⟩⟩,⟨⟨Z648,(R Z4310 u127 127),(R Z7619 u119 119),Z648⟩,⟨(R u96 Z1561 96),(R Z5177 u127 127),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2453 u127 127),Z6052,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3432,Z6957,Z3432,Z3432⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4535,Z7815,(R (R Z905 u17 17) u50 50)⟩,⟨(R u100 (R u98 Z1858 98) 100),Z5314,(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,⟨Z2776,Z6348,Z2776,Z2776⟩,⟨Z3645,Z7143,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3876,(R Z7318 u75 75),(R u65 Z233 65)⟩,⟨(R u32 Z1212 32),(R Z4848 u127 127),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2045 48),(R Z5597 u127 127),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3067,Z6672,Z3067,Z3067⟩⟩,⟨⟨Z401,Z4134,(R Z7494 u105 105),Z401⟩,⟨(R u32 Z1426 32),Z5054,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2287 112),Z5848,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6820 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z671,Z4362,(R (R Z7661 u21 21) u85 85),Z671⟩,⟨(R u96 Z1604 96),Z5211,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2484 112),Z6134,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3462,(R Z7009 u105 105),Z3462,Z3462⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4630,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1893,Z5418,Z1893,Z1893⟩,⟨Z2807,(R Z6424 u105 105),Z2807,Z2807⟩,⟨Z3703,(R (R Z7175 u74 74) u75 75),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z287,Z3982,(R (R (R Z7341 u21 21) u75 75) u85 85),Z287⟩,⟨Z1250,Z4912,Z1250,Z1250⟩,⟨Z2136,Z5684,Z2136,Z2136⟩,⟨Z3103,Z6734,Z3103,Z3103⟩⟩,⟨⟨Z531,Z4206,(R Z7535 u119 119),Z531⟩,⟨(R u25 Z1473 25),(R Z5072 u127 127),(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R (R Z2342 u105 105) u110 110),(R Z5870 u127 127),(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,⟨Z3327,(R Z6859 u119 119),Z3327,Z3327⟩⟩,⟨⟨Z737,Z4411,(R (R Z7677 u21 21) u85 85),Z737⟩,⟨(R u96 Z1650 96),Z5254,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2672,(R Z6212 u74 74),Z2672,Z2672⟩,⟨Z3506,(R Z7050 u74 74),Z3506,Z3506⟩⟩,⟨⟨Z1017,(R Z4690 u127 127),Z1017,Z1017⟩,⟨(R Z1923 u97 97),Z5450,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2891 u119 119),(R (R (R Z6466 u21 21) u85 85) u105 105),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3762,(R Z7206 u74 74),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4034,Z7409,(R Z321 u3 3)⟩,⟨Z1351,Z4940,Z1351,Z1351⟩,⟨Z2201,(R Z5731 u127 127),Z2201,Z2201⟩,⟨(R Z3153 u127 127),(R Z6761 u74 74),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z618,Z4255,(R (R Z7570 u21 21) u85 85),Z618⟩,⟨(R u32 Z1523 32),Z5127,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2402 48),(R (R Z5984 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3392,(R Z6897 u119 119),Z3392,Z3392⟩⟩,⟨⟨(R Z773 u75 75),(R Z4466 u127 127),(R Z7777 u105 105),(R Z773 u75 75)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),Z5286,(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,⟨Z2736,(R Z6272 u75 75),Z2736,Z2736⟩,⟨Z3566,Z7099,Z3566,Z3566⟩⟩,⟨⟨(R Z1119 u21 21),Z4734,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u98 Z1963 98),Z5506,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2979,(R (R Z6491 u21 21) u85 85),Z2979,Z2979⟩,⟨Z3821,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3860,(R Z7290 u74 74),(R (R Z188 u66 66) u67 67)⟩,⟨Z1191,Z4779,Z1191,Z1191⟩,⟨Z2016,Z5574,Z2016,Z2016⟩,⟨Z3029,(R (R Z6638 u105 105) u119 119),Z3029,Z3029⟩⟩,⟨⟨Z357,Z4098,Z7460,Z357⟩,⟨(R Z1408 u89 89),(R Z5001 u127 127),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2254 48),(R Z5816 u127 127),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3207 u110 110),Z6797,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z653,Z4318,(R Z7629 u119 119),Z653⟩,⟨(R u32 Z1575 32),Z5185,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2462 48),(R Z6076 u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3437,Z6969,Z3437,Z3437⟩⟩,⟨⟨Z920,Z4547,(R Z7822 u105 105),Z920⟩,⟨(R u100 Z1864 100),(R Z5362 u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2783 u114 114),(R (R Z6356 u21 21) u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3663,Z7151,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z249,Z3880,(R Z7326 u75 75),Z249⟩,⟨(R u32 Z1219 32),Z4870,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),(R Z5624 u127 127),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3077,Z6686,Z3077,Z3077⟩⟩,⟨⟨(R (R (R (R Z455 u74 74) u75 75) u89 89) u105 105),Z4154,Z7499,(R (R (R (R Z455 u74 74) u75 75) u89 89) u105 105)⟩,⟨(R u96 Z1440 96),Z5059,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2306,(R Z5852 u127 127),Z2306,Z2306⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6824 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z679,Z4374,(R (R Z7665 u21 21) u85 85),Z679⟩,⟨(R u32 Z1632 32),Z5223,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2515 113),Z6162,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3467,(R Z7016 u105 105),Z3467,Z3467⟩⟩,⟨⟨Z990,Z4639,Z990,Z990⟩,⟨Z1899,Z5431,Z1899,Z1899⟩,⟨Z2840,(R Z6434 u119 119),Z2840,Z2840⟩,⟨Z3710,(R (R Z7185 u74 74) u75 75),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3994,(R (R Z7370 u75 75) u105 105),(R Z294 u66 66)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z4921,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2152,Z5695,Z2152,Z2152⟩,⟨Z3108,Z6740,Z3108,Z3108⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4226,(R Z7542 u119 119),(R (R Z538 u3 3) u9 9)⟩,⟨Z1502,Z5089,Z1502,Z1502⟩,⟨(R (R Z2346 u105 105) u110 110),(R Z5887 u74 74),(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,⟨Z3335,(R (R Z6865 u105 105) u119 119),Z3335,Z3335⟩⟩,⟨⟨Z741,(R Z4419 u127 127),(R (R Z7681 u21 21) u85 85),Z741⟩,⟨(R u96 Z1654 96),Z5259,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2681,(R Z6222 u74 74),Z2681,Z2681⟩,⟨Z3515,(R Z7062 u75 75),Z3515,Z3515⟩⟩,⟨⟨Z1030,(R Z4706 u127 127),Z1030,Z1030⟩,⟨Z1934,(R Z5463 u127 127),Z1934,Z1934⟩,⟨(R u113 Z2930 113),(R (R Z6471 u21 21) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3767,(R Z7213 u74 74),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z330,Z4042,Z7415,Z330⟩,⟨(R (R Z1357 u74 74) u89 89),Z4957,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2205,Z5743,Z2205,Z2205⟩,⟨(R Z3157 u127 127),(R Z6766 u75 75),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨Z626,Z4266,(R (R (R Z7574 u21 21) u85 85) u119 119),Z626⟩,⟨(R u32 Z1533 32),Z5139,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2406 48),(R Z6004 u105 105),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3397,(R Z6914 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4482,(R Z7792 u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5298,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2750,(R Z6290 u75 75),Z2750,Z2750⟩,⟨Z3594,Z7105,Z3594,Z3594⟩⟩,⟨⟨Z1137,Z4743,Z1137,Z1137⟩,⟨Z1977,Z5518,Z1977,Z1977⟩,⟨Z2988,(R Z6574 u105 105),Z2988,Z2988⟩,⟨Z3827,(R (R Z7258 u74 74) u105 105),Z3827,Z3827⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36831 ok36831)
