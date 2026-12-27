import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s39846 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3195219) (lf 9003074065242245660740) (lf 1204357)) (node (lf 103915460010125) (lf 963886879429279828) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 7748263089678137262088) (lf 59928820162629) (lf 59928820162629)) (node (lf 1597603) (lf 82466727739414) (lf 1597603) (lf 1597603))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925860) (lf 7600761203478323494936) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027448465) (lf 666609714020384780) (lf 14027448465) (lf 14027448465)) (node (lf 138555110105268) (lf 115454224154650) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 1252047979033067543) (lf 756694358199435294) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16778756283) (lf 7379508369780556333096) (lf 16778756283) (lf 16778756283)) (node (lf 135804250415255) (lf 9224434963340837355532) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067245757) (lf 1062939679261081636) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 999887088878010510) (lf 981880387217866798) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 9445588753034933305504) (lf 90170758299674) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1126021967331868874) (lf 738671705165348884) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3473693) (lf 129749620244522) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3408225) (lf 9224480033421971603530) (lf 1122313)) (node (lf 11879702671) (lf 1135039058432458864) (lf 11879702671) (lf 11879702671)) (node (lf 114912724033677) (lf 9002677715489687502856) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722466349) (lf 909809593067290646) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429036952849072140) (lf 963859940119330832) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93694038668630720082395158) (lf 7379454317788934766616) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 963886882651390098) (lf 1125976880844062732) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 140204310192311) (lf 111055640870938) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84628054144109948558278664) (lf 954852741804097566) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16980091067) (lf 74769609531400) (lf 16980091067) (lf 16980091067)) (node (lf 9076798001593970114710) (lf 78068681228302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114816759) (lf 9224281854147646013476) (lf 17114816759) (lf 17114816759))) (node (node (lf 160531650773029) (lf 1144013272338382900) (lf 160531650773029) (lf 160531650773029)) (node (lf 1630279) (lf 90162772344865) (lf 1630279) (lf 1630279)) (node (lf 14832804045) (lf 7453223277486374420500) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 945866977925742634) (lf 3260711) (lf 3260711)))) (node (node (node (lf 756688309946753156) (lf 3178869) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879702673) (lf 6346382602065745772560) (lf 11879702673) (lf 11879702673)) (node (lf 12322848423588720590862) (lf 1125974681820807176) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16174932143) (lf 7748515298953851863062) (lf 16174932143) (lf 16174932143))) (node (node (lf 14161191059) (lf 819744752580083736) (lf 14161191059) (lf 14161191059)) (node (lf 8120639541) (lf 6715425574329711493144) (lf 8120639541) (lf 8120639541)) (node (lf 121510330785941) (lf 1062926485121449996) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114361) (lf 1107994367903711258) (lf 16712114361) (lf 16712114361))) (node (node (lf 32437673631771) (lf 918826693899681832) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228243487) (lf 882782497342234636) (lf 4228243487) (lf 4228243487)) (node (lf 14564368585) (lf 1107963581577871374) (lf 14564368585) (lf 14564368585)) (node (lf 3318163) (lf 107756703334438) (lf 3318163) (lf 3318163))) (node (node (lf 26940786663461) (lf 927843788759089210) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166948361) (lf 135247849373729) (lf 48933166948361) (lf 48933166948361)) (node (lf 6375989279) (lf 909808493555695636) (lf 6375989279) (lf 6375989279)) (node (lf 3424565) (lf 1098986069003108402) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1946296333) (lf 3277179) (lf 1946296333) (lf 1946296333)) (node (lf 29140480991253) (lf 7527046280379342618640) (lf 29140480991253) (lf 29140480991253)) (node (lf 14966972559) (lf 1098953083654127624) (lf 14966972559) (lf 14966972559)) (node (lf 1974481) (lf 9224480004834669281302) (lf 1974481) (lf 1974481))) (node (node (lf 117108525703317) (lf 774708756574732316) (lf 117108525703317) (lf 117108525703317)) (node (lf 33539064487963) (lf 7379409283991684235292) (lf 33539064487963) (lf 33539064487963)) (node (lf 9003002018649834291348) (lf 7453367388276404027404) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139105067032763) (lf 891802890870767652) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 121506572181645) (lf 954857689941966892) (lf 121506572181645) (lf 121506572181645)) (node (lf 499745) (lf 1062927584633036814) (lf 499745) (lf 499745)) (node (lf 67626072629275) (lf 8707745986390446866446) (lf 67626072629275) (lf 67626072629275)) (node (lf 3277077) (lf 945866977925742630) (lf 3277077) (lf 3277077))) (node (node (lf 3154485291) (lf 1135017068199903304) (lf 3154485291) (lf 3154485291)) (node (lf 14027399305) (lf 135247849472033) (lf 14027399305) (lf 14027399305)) (node (lf 761889) (lf 7453376399873705295892) (lf 761889) (lf 761889)) (node (lf 3293509) (lf 1126015363751493682) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597587) (lf 3342675) (lf 9002920943954426413126) (lf 1597587)) (node (lf 846773498580074636) (lf 1135023665269669972) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344827939109294114947084) (lf 6051171642093026263048) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 581671) (lf 1125982378402201622) (lf 581671) (lf 581671))) (node (node (lf 43433863553039) (lf 734173610343907344) (lf 43433863553039) (lf 43433863553039)) (node (lf 1499191) (lf 6346391613663047041048) (lf 1499191) (lf 1499191)) (node (lf 16174948553) (lf 8707529812508821061644) (lf 16174948553) (lf 16174948553)) (node (lf 2023543) (lf 137447141064730) (lf 2023543) (lf 2023543))) (node (node (lf 118208171548823) (lf 783715955963707422) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124077) (lf 9297969755648862617644) (lf 4094124077) (lf 4094124077)) (node (lf 135804116164807) (lf 9002677718788222386190) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664395965) (lf 7453367401470543560740) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1318945) (lf 1144009973803499566) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 17247322138) (lf 1728707) (lf 1728707)) (node (lf 8389369947) (lf 882786895388688404) (lf 8389369947) (lf 8389369947)) (node (lf 3408159) (lf 891820483057057834) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 9224471044914414518380) (lf 40134926082057)) (node (lf 3288719405) (lf 1144052854756982908) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 675614713446580232) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639378441399271468) (lf 82466727870486) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 97316511015053) (lf 1134996725959720976) (lf 97316511015053) (lf 97316511015053)) (node (lf 104465954168982) (lf 7527046284777389129752) (lf 104465954168982) (lf 104465954168982)) (node (lf 48933972369477) (lf 7305649320498383061004) (lf 48933972369477) (lf 48933972369477)) (node (lf 139654554370230) (lf 135247849472026) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 84122774184073) (lf 981891931754414110) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684992669) (lf 725160913262510092) (lf 12684992669) (lf 12684992669)) (node (lf 8120901719) (lf 945833992576516110) (lf 8120901719) (lf 8120901719)) (node (lf 140204578693311) (lf 9003074047650059616292) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 95119098552453) (lf 927841589735833654) (lf 95119098552453) (lf 95119098552453)) (node (lf 5839118407) (lf 882795697723179044) (lf 5839118407) (lf 5839118407)) (node (lf 14832738461) (lf 9224110708565712601108) (lf 14832738461) (lf 14832738461)) (node (lf 3522857) (lf 1126010965704917034) (lf 3522857) (lf 3522857)))) (node (node (node (lf 900812294652559497) (lf 3342709) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686381) (lf 6420178585559972954128) (lf 16174686381) (lf 16174686381)) (node (lf 14027448519) (lf 9002749773083725561864) (lf 14027448519) (lf 14027448519)) (node (lf 16107815086) (lf 7748524306153106620438) (lf 16107815086) (lf 16107815086))) (node (node (lf 46731190542357) (lf 918823944382414872) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639157) (lf 7379517368183718068248) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 891789696731267084) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056315) (lf 1098989367538040858) (lf 2056315) (lf 2056315))) (node (node (lf 50031738724379) (lf 981877088682983464) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 945844441829752844) (lf 12819325103) (lf 12819325103)) (node (lf 14564270233) (lf 909805195020812302) (lf 14564270233) (lf 14564270233)) (node (lf 3514795) (lf 129749620244518) (lf 3514795) (lf 3514795))) (node (node (lf 31338833174537) (lf 981891933633462330) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614661) (lf 107756703268897) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114587355) (lf 1125981278890704916) (lf 17114587355) (lf 17114587355)) (node (lf 3350935) (lf 1062958370958917682) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42334217707533) (lf 3391869) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864357) (lf 9297933711458680799248) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465225) (lf 7453376393276635529224) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867093) (lf 891802890870751258) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6641530511650192507012) (lf 837759151358033948) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 67624193450035) (lf 7379517370382741323804) (lf 67624193450035) (lf 67624193450035)) (node (lf 65426781003847) (lf 9224254819355742208012) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144052860663316666) (lf 882795691481841700) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 990879889489035404) (lf 1116987276527599660) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564861) (lf 141297176625172) (lf 1564861) (lf 1564861)) (node (lf 121510733439179) (lf 9002920913168100835342) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211543) (lf 1126010965704917030) (lf 3211543) (lf 3211543))) (node (node (lf 1417261) (lf 981896879892283468) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 909835981346619425) (lf 50033081294923) (lf 50033081294923)) (node (lf 106390194915959185433296928) (lf 9002920916466635718676) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457353) (lf 1126034055449444402) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 11074084997) (lf 3424599) (lf 9224317901636362715206) (lf 11074084997)) (node (lf 1062952877763625100) (lf 1117010366271782998) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724082829) (lf 7748272096877392019464) (lf 114912724082829) (lf 114912724082829)) (node (lf 16711753897) (lf 7453223278585886048278) (lf 16711753897) (lf 16711753897))) (node (node (lf 113811198713999) (lf 783715955024183312) (lf 113811198713999) (lf 113811198713999)) (node (lf 34638307680295) (lf 7379409281792660979736) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728595) (lf 738667307118837772) (lf 1728595) (lf 1728595)) (node (lf 66528440148023) (lf 111055640805402) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 819742003801809042) (lf 819744752982736926) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4094074909) (lf 7822320306140008218676) (lf 4094074909) (lf 4094074909)) (node (lf 122609976533143) (lf 675618012249899022) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445872513900345000124) (lf 7453376408669798318116) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270353) (lf 918833290969448500) (lf 270353) (lf 270353)) (node (lf 178125984563269) (lf 108862456250394) (lf 178125984563269) (lf 178125984563269)) (node (lf 6241820701) (lf 1098959680723697684) (lf 6241820701) (lf 6241820701)) (node (lf 3522847) (lf 1098986069003108394) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92918464454789) (lf 3285391) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288703017) (lf 6420151563962208682000) (lf 3288703017) (lf 3288703017)) (node (lf 8707800064226900869260) (lf 7453160220494521352200) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127393965) (lf 1125982378402332694) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114910844559503) (lf 734173610880778264) (lf 114910844559503) (lf 114910844559503)) (node (lf 135252682399894) (lf 8043555118842196099096) (lf 135252682399894) (lf 135252682399894)) (node (lf 64327135043605) (lf 9002749775282748817420) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259286072) (lf 1062957271447273498) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 119309428007063) (lf 1135014319085289502) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564735) (lf 738667307118895116) (lf 1564735) (lf 1564735)) (node (lf 5973385241) (lf 738668406764765198) (lf 5973385241) (lf 5973385241)) (node (lf 1056895) (lf 107756703268902) (lf 1056895) (lf 1056895))) (node (node (lf 810740302977712260) (lf 963877534855512118) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 113263121064130) (lf 2818883617) (lf 113263121064130) (lf 113263121064130)) (node (lf 6376087639) (lf 891794094777745428) (lf 6376087639) (lf 6376087639)) (node (lf 3522863) (lf 1126015363751493674) (lf 3522863) (lf 3522863)))) (node (node (node (lf 614413) (lf 3424633) (lf 614413) (lf 614413)) (node (lf 32439284441139) (lf 7526983229984559317008) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893198023) (lf 909801896485896200) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200706640) (lf 9002920917566147346454) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 1243039678521868309) (lf 981874339165716504) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12416622761) (lf 7600896311467144855576) (lf 12416622761) (lf 12416622761)) (node (lf 121510330671253) (lf 1098955282677317644) (lf 121510330671253) (lf 121510330671253)) (node (lf 69827243499579) (lf 1098993765584617498) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 6107389979) (lf 1144006675268616232) (lf 6107389979) (lf 6107389979)) (node (lf 12819292319) (lf 725160913396727822) (lf 12819292319) (lf 12819292319)) (node (lf 67626206978123) (lf 1107963581577904142) (lf 67626206978123) (lf 67626206978123)) (node (lf 3293449) (lf 1062957271447273510) (lf 3293449) (lf 3293449))) (node (node (lf 97318121808009) (lf 1144016570873266234) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614601) (lf 111055640805409) (lf 114912455614601) (lf 114912455614601)) (node (lf 14967038111) (lf 945837291111596052) (lf 14967038111) (lf 14967038111)) (node (lf 3473729) (lf 945866977925742642) (lf 3473729) (lf 3473729)))) (node (node (node (lf 112711552868493) (lf 3506557) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337364) (lf 7896107262643771342864) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965261) (lf 639588115719241740) (lf 7583965261) (lf 7583965261)) (node (lf 1675407239156768820) (lf 1098968476816801818) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 7822230220957683957892) (lf 954852741669879836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 67623924949035) (lf 9298077833243826683932) (lf 67623924949035) (lf 67623924949035)) (node (lf 103366625961301253300994070) (lf 7748542315054057996300) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727732084845) (lf 1062939679261016100) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1302559) (lf 819750800632234030) (lf 1302559) (lf 1302559)) (node (lf 2105535) (lf 1098959680723755028) (lf 2105535) (lf 2105535)) (node (lf 138003676356819) (lf 6051207677487115059220) (lf 138003676356819) (lf 138003676356819)) (node (lf 3408153) (lf 1126015363751493670) (lf 3408153) (lf 3408153))) (node (node (lf 59926403964965) (lf 1144026466477916236) (lf 59926403964965) (lf 59926403964965)) (node (lf 113263389532354) (lf 1126015363751493665) (lf 113263389532354) (lf 113263389532354)) (node (lf 1826977) (lf 9002956945263654748180) (lf 1826977) (lf 1826977)) (node (lf 3391821) (lf 7748542345840383574084) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 13221601413) (lf 3391835) (lf 9076743951245441122378) (lf 13221601413)) (node (lf 34637770743847) (lf 1117012565295038554) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306960629963) (lf 666607514191822856) (lf 130306960629963) (lf 130306960629963)) (node (lf 16644636840) (lf 82466190966806) (lf 16644636840) (lf 16644636840))) (node (node (lf 113261375783055) (lf 900809545336029200) (lf 113261375783055) (lf 113261375783055)) (node (lf 65424633258023) (lf 8043492068447412797464) (lf 65424633258023) (lf 65424633258023)) (node (lf 185823505580115) (lf 882782497342177292) (lf 185823505580115) (lf 185823505580115)) (node (lf 7986667575) (lf 135247849406490) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 900827138461597726) (lf 1253401) (lf 1253401)) (node (lf 8389107741) (lf 725156514947497992) (lf 8389107741) (lf 8389107741)) (node (lf 8191327264458147414166) (lf 9076473702282449567758) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14093889002893577470014) (lf 7748542328248197529636) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1319057) (lf 981883685752750132) (lf 1319057) (lf 1319057)) (node (lf 7822338331541218279556) (lf 135250735710234) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832853205) (lf 738671705568083988) (lf 14832853205) (lf 14832853205)) (node (lf 3260709) (lf 1062958370958917674) (lf 3260709) (lf 3260709)))) (node (node (node (lf 92919001391241) (lf 3457393) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703081) (lf 7895891089861657165840) (lf 7583703081) (lf 7583703081)) (node (lf 1695823) (lf 9224047651573859532808) (lf 1695823) (lf 1695823)) (node (lf 138554371571884) (lf 945838390623223830) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 7674638256168252850316) (lf 878296495538143256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655833) (lf 6862972505321892069400) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771155) (lf 882782497342275596) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775554745) (lf 909835981346619418) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7969822190145161576596) (lf 810740302842593320) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523341883) (lf 76968632786956) (lf 8523341883) (lf 8523341883)) (node (lf 14564384981) (lf 9002749776382260445198) (lf 14564384981) (lf 14564384981)) (node (lf 2105599) (lf 129749620178982) (lf 2105599) (lf 2105599))) (node (node (lf 3691323431) (lf 1135007172595253302) (lf 3691323431) (lf 3691323431)) (node (lf 48933166964805) (lf 8657453094) (lf 48933166964805) (lf 48933166964805)) (node (lf 6376054863) (lf 1107966880112754708) (lf 6376054863) (lf 6376054863)) (node (lf 3277107) (lf 891820483057057842) (lf 3277107) (lf 3277107)))) (node (node (node (lf 352283) (lf 3539321) (lf 352283) (lf 352283)) (node (lf 1482805) (lf 9297870661063897497616) (lf 1482805) (lf 1482805)) (node (lf 13893197967) (lf 1125974681820905480) (lf 13893197967) (lf 13893197967)) (node (lf 13577380161132188794928) (lf 9076743922658138800150) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 86321931657363) (lf 1144003925751349272) (lf 86321931657363) (lf 86321931657363)) (node (lf 16711622825) (lf 7822320290746845429784) (lf 16711622825) (lf 16711622825)) (node (lf 8117540287063797563540) (lf 945832893065084940) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1702428837122097210) (lf 1126029657402867738) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 85837127663781805736280084) (lf 837764099630121004) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325151) (lf 88520215805966) (lf 17114325151) (lf 17114325151)) (node (lf 52232909840411) (lf 1062927584633176078) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457297) (lf 945864778902454310) (lf 3457297) (lf 3457297))) (node (node (lf 11879653513) (lf 963880282359513160) (lf 11879653513) (lf 11879653513)) (node (lf 114912455598217) (lf 129749620178977) (lf 114912455598217) (lf 114912455598217)) (node (lf 9371950412022486253726) (lf 1125981278890770452) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3178821) (lf 1126010965704917042) (lf 3178821) (lf 3178821)))) (node (node (node (lf 918820095555379332) (lf 3408255) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134702859460773) (lf 5829873772398985314328) (lf 134702859460773) (lf 134702859460773)) (node (lf 7583965201) (lf 666609712409772044) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028021) (lf 3355754522) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47830836387863) (lf 1080953531236483100) (lf 47830836387863) (lf 47830836387863)) (node (lf 94905178124558541550665754) (lf 6420241643651337650206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804250415315) (lf 9224281840953506480140) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852675792889672121417788) (lf 882795691481907236) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86441664369572614550765582) (lf 927837191689322542) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515697) (lf 882794047717539862) (lf 1515697) (lf 1515697)) (node (lf 999920078253867210) (lf 7305586274501646270484) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522841) (lf 107756703334442) (lf 3522841) (lf 3522841))) (node (node (lf 59926403915789) (lf 1080977171206242382) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921925) (lf 630578717172793352) (lf 44535388921925) (lf 44535388921925)) (node (lf 1777873) (lf 9076897043945958047764) (lf 1777873) (lf 1777873)) (node (lf 3359055) (lf 9224281871739832057924) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 1335429) (lf 3227987) (lf 9224434994127162933316) (lf 1335429)) (node (lf 130304812884133) (lf 981901277938794580) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 8707493781512778776584) (lf 44535388872717) (lf 44535388872717)) (node (lf 1589410) (lf 891795194289274902) (lf 1589410) (lf 1589410))) (node (node (lf 2080514063) (lf 734170311808974864) (lf 2080514063) (lf 2080514063)) (node (lf 1098981675520925844) (lf 7895909108658213191704) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14027432137) (lf 7231790286609372577804) (lf 14027432137) (lf 14027432137)) (node (lf 136355885252788) (lf 129749620146202) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 1252047979033116695) (lf 878294296917508126) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16778772667) (lf 7379517376979811090472) (lf 16778772667) (lf 16778772667)) (node (lf 122609976631495) (lf 9224470992137856385036) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067180253) (lf 1098968476816916516) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 999903581619609750) (lf 1080959579020197934) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1614019) (lf 10804838426) (lf 1614019) (lf 1614019)) (node (lf 1810525) (lf 81366410805268) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 134148203626538) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666230281) (lf 3440993) (lf 9003074072938827055186) (lf 22541666230281)) (node (lf 12819226767) (lf 1144046257687216240) (lf 12819226767) (lf 12819226767)) (node (lf 130306155323533) (lf 9076464691784659927048) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 945838390623125526) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907429036952849072136) (lf 981874338628845584) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93696104730989123407757334) (lf 6420241640352802766872) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 981901281160872082) (lf 738667307521572876) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 139654621749462) (lf 115454224252954) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 84628054252200188107210772) (lf 954870333990141982) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058221) (lf 88519813185544) (lf 12685058221) (lf 12685058221)) (node (lf 1777753) (lf 882783596853805070) (lf 1777753) (lf 1777753)) (node (lf 140204578889951) (lf 8707809048879858073636) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 160532187643941) (lf 837769597188259894) (lf 160532187643941) (lf 160532187643941)) (node (lf 47834058006599) (lf 90170758348836) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353237) (lf 7748371182666264117268) (lf 16980353237) (lf 16980353237)) (node (lf 3309863) (lf 1062960569982205994) (lf 3309863) (lf 3309863)))) (node (node (node (lf 900803498022609028) (lf 3228021) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16174686383) (lf 7379400270195359711248) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300615) (lf 738665108229881864) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114456239) (lf 9002893895968383074326) (lf 17114456239) (lf 17114456239))) (node (node (lf 14161207443) (lf 837759151089598488) (lf 14161207443) (lf 14161207443)) (node (lf 3825541145) (lf 6862999526919656341528) (lf 3825541145) (lf 3825541145)) (node (lf 134704470319301) (lf 1098955282677284876) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641107641) (lf 1126008766681628698) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 50029859676187) (lf 927833893154439208) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341871) (lf 882794047046451212) (lf 8523341871) (lf 8523341871)) (node (lf 16711885013) (lf 78068681359374) (lf 16711885013) (lf 16711885013)) (node (lf 3350935) (lf 108856349179942) (lf 3350935) (lf 3350935))) (node (node (lf 31338833174565) (lf 954865386523361338) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135164195684672269221896) (lf 3355787297) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8523603999) (lf 945837291111530516) (lf 8523603999) (lf 8523603999)) (node (lf 3359031) (lf 1126007667169984562) (lf 3359031) (lf 3359031)))) (node (node (node (lf 3020136461) (lf 3309947) (lf 3020136461) (lf 3020136461)) (node (lf 64324987412517) (lf 7822194185559232315408) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191291231262545068174) (lf 1107960283043086344) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974449) (lf 90162772344858) (lf 1974449) (lf 1974449))) (node (node (lf 117110136316053) (lf 783715955829489692) (lf 117110136316053) (lf 117110136316053)) (node (lf 67624059232299) (lf 7379454319987958022172) (lf 67624059232299) (lf 67624059232299)) (node (lf 1761367) (lf 7748515293456293724172) (lf 1761367) (lf 1761367)) (node (lf 140204578660539) (lf 1098968476816818212) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 121508719730837) (lf 963864889196724268) (lf 121508719730837) (lf 121508719730837)) (node (lf 466977) (lf 88520618360852) (lf 466977) (lf 466977)) (node (lf 104576584825608357357961290) (lf 7453376396575170412558) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293461) (lf 1062960569982205990) (lf 3293461) (lf 3293461))) (node (node (lf 3959791659) (lf 1144024267454660680) (lf 3959791659) (lf 3959791659)) (node (lf 14564270217) (lf 137447141163041) (lf 14564270217) (lf 14564270217)) (node (lf 729169) (lf 9002902902068126203924) (lf 729169) (lf 729169)) (node (lf 3342661) (lf 1099008059235991602) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 106663500726404) (lf 3391829) (lf 9076707920249398837318) (lf 106663500726404)) (node (lf 1062952877965025444) (lf 1144030864524427348) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 100344827939109294114897932) (lf 639585916427550728) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712081609) (lf 738672804811276310) (lf 16712081609) (lf 16712081609))) (node (node (lf 43433863667727) (lf 878288798419763216) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772796967) (lf 6420178589958019465240) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027399313) (lf 9002677717688710758412) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511255) (lf 3355787290) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118209782161559) (lf 878297595452440606) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124061) (lf 7527109346167288709164) (lf 4094124061) (lf 4094124061)) (node (lf 118211661586583) (lf 9076464695083194810382) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104127525053) (lf 7748515306650433257508) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 270367) (lf 819754099167117364) (lf 270367) (lf 270367)) (node (lf 1613893) (lf 8657453082) (lf 1613893) (lf 1613893)) (node (lf 6241869853) (lf 909808493555564564) (lf 6241869853) (lf 6241869853)) (node (lf 3440927) (lf 909834881834975274) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1188989886728896521) (lf 3539297) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3288719401) (lf 5756068777307456864272) (lf 3288719401) (lf 3288719401)) (node (lf 130306960629901) (lf 675614713715015688) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091597) (lf 882787994900447254) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 114908697059469) (lf 1144003925214478352) (lf 114908697059469) (lf 114908697059469)) (node (lf 135252682408119) (lf 7600833261072361553944) (lf 135252682408119) (lf 135252682408119)) (node (lf 64327135158341) (lf 7453223273088327909388) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 137447141163034) (lf 2039929) (lf 2039929))) (node (node (lf 101715094462613) (lf 1080953531370700830) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091053) (lf 725162012774154252) (lf 16980091053) (lf 16980091053)) (node (lf 5973401625) (lf 1062927584632979470) (lf 5973401625) (lf 5973401625)) (node (lf 17114783967) (lf 9224434976534976888868) (lf 17114783967) (lf 17114783967))) (node (node (lf 99517145063557) (lf 927848737836482614) (lf 99517145063557) (lf 99517145063557)) (node (lf 1468220762757857351) (lf 891802890870751265) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16980353181) (lf 81366679339028) (lf 16980353181) (lf 16980353181)) (node (lf 3244331) (lf 1062964968028782634) (lf 3244331) (lf 3244331)))) (node (node (node (lf 122893) (lf 3252619) (lf 122893) (lf 122893)) (node (lf 11879653521) (lf 6641539514444890226704) (lf 11879653521) (lf 11879653521)) (node (lf 114912858267791) (lf 74769609572360) (lf 114912858267791) (lf 114912858267791)) (node (lf 139654084542638) (lf 8707754997987748134934) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 46732801155093) (lf 927831143637172248) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639145) (lf 7896026202248525037592) (lf 12416639145) (lf 12416639145)) (node (lf 119311307415701) (lf 909804095509184524) (lf 119311307415701) (lf 119311307415701)) (node (lf 69827377979483) (lf 1107996566926999578) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 3959676955) (lf 1080956280485314600) (lf 3959676955) (lf 3959676955)) (node (lf 12819325087) (lf 1062926485121409036) (lf 12819325087) (lf 12819325087)) (node (lf 16711884953) (lf 945833992576647182) (lf 16711884953) (lf 16711884953)) (node (lf 3547567) (lf 134148203626534) (lf 3547567) (lf 3547567))) (node (node (lf 10920724719606218145828) (lf 1080966176089964602) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 119310502125765) (lf 107762944606250) (lf 119310502125765) (lf 119310502125765)) (node (lf 14967070879) (lf 882786895388885012) (lf 14967070879) (lf 14967070879)) (node (lf 3375425) (lf 1098987168514752562) (lf 3375425) (lf 3375425)))) (node (node (node (lf 42334217805837) (lf 3416479) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538661720085) (lf 7379508356586416799760) (lf 33538661720085) (lf 33538661720085)) (node (lf 7583965263) (lf 9224317867551502254088) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867061) (lf 909817289648668698) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7822122132367603810436) (lf 900809546141335580) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638576050203) (lf 8043681221830785957916) (lf 34638576050203) (lf 34638576050203)) (node (lf 47834326425623) (lf 7453376395475658784780) (lf 47834326425623) (lf 47834326425623)) (node (lf 138555311210682) (lf 891802890870800420) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 990895282853224596) (lf 1135001675037114412) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1564857) (lf 882786895388745748) (lf 1564857) (lf 1564857)) (node (lf 138003542139091) (lf 9224281842053018107918) (lf 138003542139091) (lf 138003542139091)) (node (lf 3293463) (lf 1062964968028782630) (lf 3293463) (lf 3293463))) (node (node (lf 26941055131685) (lf 1080976071694614604) (lf 26941055131685) (lf 26941055131685)) (node (lf 1486237360290627659) (lf 1098989367538040865) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1827037) (lf 9076707892761608142868) (lf 1827037) (lf 1827037)) (node (lf 3539273) (lf 7453376426261984362564) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 13221568645) (lf 3473751) (lf 9076897071433748742214) (lf 13221568645)) (node (lf 1433647) (lf 1135024764781297750) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 9002650693891923230728) (lf 121509793849541) (lf 121509793849541)) (node (lf 16644964552) (lf 7748371183765775745046) (lf 16644964552) (lf 16644964552))) (node (node (lf 113811198828687) (lf 810737552788455440) (lf 113811198828687) (lf 113811198828687)) (node (lf 34638307680279) (lf 7526983234382605828120) (lf 34638307680279) (lf 34638307680279)) (node (lf 50033618231379) (lf 76968364294156) (lf 50033618231379) (lf 50033618231379)) (node (lf 8523800663) (lf 115454224187418) (lf 8523800663) (lf 8523800663))) (node (node (lf 963857191877664914) (lf 837759151492251678) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8389107765) (lf 8043681238323460374586) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068439) (lf 675618012786769934) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445872513899808129212) (lf 8707755005684329529380) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319071) (lf 927840490224205876) (lf 1319071) (lf 1319071)) (node (lf 178126521434181) (lf 111061479538714) (lf 178126521434181) (lf 178126521434181)) (node (lf 8389369933) (lf 1107966880112656404) (lf 8389369933) (lf 8389369933)) (node (lf 3178789) (lf 1126007667169984554) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110510650499205) (lf 3375473) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288702993) (lf 6862873421732043227152) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132620) (lf 7748308125674411048968) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 138554573168844) (lf 882787994900512790) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 97316510998665) (lf 878288798956634136) (lf 97316510998665) (lf 97316510998665)) (node (lf 1515577) (lf 8855211858086892765208) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 9224110704167666089996) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13872528070710125068344) (lf 1098986069003108378) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 101715094446217) (lf 1144003926154002462) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228341815) (lf 738678858970333196) (lf 4228341815) (lf 4228341815)) (node (lf 8120901705) (lf 738668407033200654) (lf 8120901705) (lf 8120901705)) (node (lf 1056893) (lf 108856349114406) (lf 1056893) (lf 1056893))) (node (node (lf 810742502000967812) (lf 981884785264377910) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117661167575234) (lf 10804871206) (lf 117661167575234) (lf 117661167575234)) (node (lf 6376087631) (lf 945837291111497748) (lf 6376087631) (lf 6376087631)) (node (lf 3162419) (lf 1099008059235991594) (lf 3162419) (lf 3162419)))) (node (node (node (lf 221199) (lf 3449251) (lf 221199) (lf 221199)) (node (lf 168228903354419) (lf 7822131135164449013776) (lf 168228903354419) (lf 168228903354419)) (node (lf 113813078204559) (lf 945830694041731080) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657395039200706608) (lf 9076707893861119770646) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 10182981059645553180693) (lf 1080953530968047640) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 12416622745) (lf 7822257240352062128152) (lf 12416622745) (lf 12416622745)) (node (lf 134705007206549) (lf 1125976880844193804) (lf 134705007206549) (lf 134705007206549)) (node (lf 1702429936701104218) (lf 1108000964973576218) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1286173) (lf 783720904101576748) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 88520215707662) (lf 17114325175) (lf 17114325175)) (node (lf 51133398212635) (lf 1125977980355821582) (lf 51133398212635) (lf 51133398212635)) (node (lf 3375377) (lf 1098986069003108390) (lf 3375377) (lf 3375377))) (node (node (lf 11879653541) (lf 918844286085726280) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 111061479538730) (lf 14564270279) (lf 14564270279)) (node (lf 17114587343) (lf 1062930883168059412) (lf 17114587343) (lf 17114587343)) (node (lf 3506497) (lf 1062960569982206002) (lf 3506497) (lf 3506497)))) (node (node (node (lf 112711552835717) (lf 3539325) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593222676) (lf 8043681215233716191248) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436448785) (lf 639588116256112652) (lf 5436448785) (lf 5436448785)) (node (lf 1675405039931916340) (lf 1107975676205760538) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 7822230220957885309060) (lf 963859940924637212) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 67623924949019) (lf 8043735265026314502172) (lf 67623924949019) (lf 67623924949019)) (node (lf 103367511432038939215151126) (lf 8707773006888699510796) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672658419804) (lf 1098968476816850980) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 17044242358287) (lf 837765199141748782) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548473) (lf 1098959681596850196) (lf 1548473) (lf 1548473)) (node (lf 138003676356811) (lf 675621310516346900) (lf 138003676356811) (lf 138003676356811)) (node (lf 3424537) (lf 1099008059235991590) (lf 3424537) (lf 3424537))) (node (node (lf 59926403964941) (lf 954876381639639118) (lf 59926403964941) (lf 59926403964941)) (node (lf 119860459299010) (lf 5460866824533992112136) (lf 119860459299010) (lf 119860459299010)) (node (lf 1810649) (lf 9076743921558627172372) (lf 1810649) (lf 1810649)) (node (lf 3440973) (lf 8707773037675025088580) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 11074183301) (lf 3539291) (lf 9003074068540780544074) (lf 11074183301)) (node (lf 25841409253391) (lf 1135026963804553306) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793849485) (lf 666607514460258312) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 82466727837718) (lf 1941613) (lf 1941613))) (node (node (lf 113261375897743) (lf 918823943845543952) (lf 113261375897743) (lf 113261375897743)) (node (lf 65424633258007) (lf 9150296712871999160344) (lf 65424633258007) (lf 65424633258007)) (node (lf 185823505596499) (lf 909804095509053452) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204444672215) (lf 137447141097498) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 13745439023113) (lf 918823944785068062) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107381) (lf 630578723279699976) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061571222) (lf 9224047654872394416142) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 115457138711704186634616894) (lf 8707773020082839044132) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1351843) (lf 1080962877555081268) (lf 1351843) (lf 1351843)) (node (lf 918844288368394372) (lf 137447141023770) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 14832853197) (lf 738671706104954900) (lf 14832853197) (lf 14832853197)) (node (lf 3309861) (lf 1098987168514752554) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110511187435657) (lf 3482023) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703057) (lf 8043465042451602014224) (lf 7583703057) (lf 7583703057)) (node (lf 43435743043599) (lf 74769341038600) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135039063399170220) (lf 1098960780235522070) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 7674638256168252850312) (lf 783715955561054232) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639543) (lf 7379481339386699038744) (lf 8120639543) (lf 8120639543)) (node (lf 119311307530389) (lf 891789696731234316) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130777) (lf 945864778902454298) (lf 16712130777) (lf 16712130777))) (node (node (lf 7969822190145161576584) (lf 819747502097350696) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228309039) (lf 88520081621004) (lf 4228309039) (lf 4228309039)) (node (lf 14564384969) (lf 78068144455694) (lf 14564384969) (lf 14564384969)) (node (lf 2105597) (lf 134148203560998) (lf 2105597) (lf 2105597))) (node (node (lf 3691372583) (lf 1144014371850010678) (lf 3691372583) (lf 3691372583)) (node (lf 40136939708425) (lf 107756703236129) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523604055) (lf 81367216242708) (lf 8523604055) (lf 8523604055)) (node (lf 3309875) (lf 909834881834975282) (lf 3309875) (lf 3309875)))) (node (node (node (lf 614427) (lf 3187075) (lf 614427) (lf 614427)) (node (lf 33538661834789) (lf 7379454313390888255504) (lf 33538661834789) (lf 33538661834789)) (node (lf 14966972615) (lf 74770146476040) (lf 14966972615) (lf 14966972615)) (node (lf 1974509) (lf 9224317875248083648534) (lf 1974509) (lf 1974509))) (node (node (lf 99516339626131) (lf 734173611149213724) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622809) (lf 8043681219631762702360) (lf 16711622809) (lf 16711622809)) (node (lf 9003002018649834406036) (lf 1062926485121548300) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1702429936633724986) (lf 1126034055449444378) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 85837127663781805736280076) (lf 900814494413422636) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9371806279240076607646) (lf 78068144414734) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 67626072694859) (lf 1098956382189010958) (lf 67626072694859) (lf 67626072694859)) (node (lf 3490065) (lf 1062958370958917670) (lf 3490065) (lf 3490065))) (node (node (lf 12416524425) (lf 981894680869027912) (lf 12416524425) (lf 12416524425)) (node (lf 14564270277) (lf 134148203560993) (lf 14564270277) (lf 14564270277)) (node (lf 778333) (lf 7453367392674450538516) (lf 778333) (lf 778333)) (node (lf 3195205) (lf 1062964968028782642) (lf 3195205) (lf 3195205)))) (node (node (node (lf 918828891648401540) (lf 3441023) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702859460757) (lf 6346382606463792283672) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027448525) (lf 6051198665889813790732) (lf 14027448525) (lf 14027448525)) (node (lf 136905641074869) (lf 107756703236122) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47832447000599) (lf 1116982328255512604) (lf 47832447000599) (lf 47832447000599)) (node (lf 94905178124558541550600218) (lf 6862972508620426952734) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441748119) (lf 8707809035685718540300) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792886373586534460) (lf 891802890870865956) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 105014031999119) (lf 954858789453594670) (lf 105014031999119) (lf 105014031999119)) (node (lf 1515681) (lf 1107967979624341526) (lf 1515681) (lf 1515681)) (node (lf 1126021967399051474) (lf 7748308132271480815636) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3375389) (lf 108856349179946) (lf 3375389) (lf 3375389))) (node (node (lf 97318390243469) (lf 1117005968225271886) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710789) (lf 630578717441228808) (lf 59928551710789) (lf 59928551710789)) (node (lf 1777825) (lf 9224470996535902896148) (lf 1777825) (lf 1777825)) (node (lf 3457359) (lf 8707809066472044118084) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 1597573) (lf 3277139) (lf 9224480030123436720196) (lf 1597573)) (node (lf 130303739076749) (lf 1080980469741125716) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 5534662808028219293704) (lf 59928551661581) (lf 59928551661581)) (node (lf 974919) (lf 909809593067192342) (lf 974919) (lf 974919))) (node (node (lf 25840603766799) (lf 878285499884830736) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098979476296204436) (lf 8043483061248158040088) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16174948557) (lf 7305577262904345001996) (lf 16174948557) (lf 16174948557)) (node (lf 138554908508340) (lf 134148203528218) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 100615582834835) (lf 774708756708950046) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548349) (lf 7822320299542938452008) (lf 1548349) (lf 1548349)) (node (lf 135804653068499) (lf 666610812726706190) (lf 135804653068499) (lf 135804653068499)) (node (lf 139105067180221) (lf 1107975676205875236) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 999903581619609742) (lf 1116988376039227438) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1630403) (lf 2818842650) (lf 1630403) (lf 1630403)) (node (lf 6241869909) (lf 81366679240724) (lf 6241869909) (lf 6241869909)) (node (lf 3522845) (lf 135247849472042) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40133852274697) (lf 3473761) (lf 9076897078030818508882) (lf 40133852274697)) (node (lf 104465417232526) (lf 1135043456478969976) (lf 104465417232526) (lf 104465417232526)) (node (lf 130306960629957) (lf 675614712641273864) (lf 130306960629957) (lf 130306960629957)) (node (lf 1639378441600868428) (lf 1098960780235423766) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 82209907429036952849055752) (lf 1080953530431176720) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135802102669463) (lf 6641602569237720039448) (lf 135802102669463) (lf 135802102669463)) (node (lf 981902380672499858) (lf 738667308058443788) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139654621749430) (lf 129749620244506) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 84628054252200188107210760) (lf 963859941058854942) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685058205) (lf 882794046778015752) (lf 12685058205) (lf 12685058205)) (node (lf 5973401685) (lf 891790796242763790) (lf 5973401685) (lf 5973401685)) (node (lf 17114816735) (lf 9002956954059747770404) (lf 17114816735) (lf 17114816735))) (node (node (lf 160532187676709) (lf 900819991971561526) (lf 160532187676709) (lf 160532187676709)) (node (lf 5302198343) (lf 90163309215777) (lf 5302198343) (lf 5302198343)) (node (lf 14832803997) (lf 8707601874500905631764) (lf 14832803997) (lf 14832803997)) (node (lf 3424553) (lf 1098989367538040874) (lf 3424553) (lf 3424553)))) (node (node (node (lf 900812294115631236) (lf 3277173) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11879686313) (lf 6198817656675055681552) (lf 11879686313) (lf 11879686313)) (node (lf 14027448523) (lf 738665108498317320) (lf 14027448523) (lf 14027448523)) (node (lf 17047617742) (lf 9076680872263355498518) (lf 17047617742) (lf 17047617742))) (node (node (lf 1220629) (lf 878304192119652376) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 7379508360984463310872) (lf 8120639529) (lf 8120639529)) (node (lf 117112149942421) (lf 76969169731596) (lf 117112149942421) (lf 117112149942421)) (node (lf 16711884985) (lf 945866977925742618) (lf 16711884985) (lf 16711884985))) (node (node (lf 3959660571) (lf 954855490918711336) (lf 3959660571) (lf 3959660571)) (node (lf 8523341855) (lf 1157532865769537548) (lf 8523341855) (lf 8523341855)) (node (lf 14564368537) (lf 882783596853936142) (lf 14564368537) (lf 14564368537)) (node (lf 3449251) (lf 111055640870950) (lf 3449251) (lf 3449251))) (node (node (lf 22542605918217) (lf 963872585778118714) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460473106039095304) (lf 10804936746) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 14967070935) (lf 1062930883167993876) (lf 14967070935) (lf 14967070935)) (node (lf 3522871) (lf 909835981346619442) (lf 3522871) (lf 3522871)))) (node (node (node (lf 24740957921293) (lf 3342715) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412501) (lf 7895981161854204739600) (lf 64324987412501) (lf 64324987412501)) (node (lf 1712209) (lf 7305793433487435923464) (lf 1712209) (lf 1712209)) (node (lf 16175177937) (lf 90163309215770) (lf 16175177937) (lf 16175177937))) (node (node (lf 117110136348821) (lf 810737553593761820) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576115755) (lf 7379481341585722294300) (lf 34638576115755) (lf 34638576115755)) (node (lf 48934106488855) (lf 8707745985290935238668) (lf 48934106488855) (lf 48934106488855)) (node (lf 139654890217690) (lf 1107975676205776932) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 121508719730829) (lf 981879287706239020) (lf 121508719730829) (lf 121508719730829)) (node (lf 401441) (lf 81366679298068) (lf 401441) (lf 401441)) (node (lf 104576584825608357357961242) (lf 9076689875064563744782) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326229) (lf 1098989367538040870) (lf 3326229) (lf 3326229))) (node (node (lf 3959808043) (lf 927853684363739212) (lf 3959808043) (lf 3959808043)) (node (lf 7969930299079227113608) (lf 945863679390810145) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 729121) (lf 7748542319452104507412) (lf 729121) (lf 729121)) (node (lf 3342663) (lf 1126029657402867762) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 9463472261) (lf 3424597) (lf 9224281872839343685702) (lf 9463472261)) (node (lf 1062946280693858444) (lf 981902377450422358) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724082885) (lf 639585917232857096) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712081577) (lf 738672805616582678) (lf 16712081577) (lf 16712081577))) (node (node (lf 96217938927759) (lf 756694357259911184) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772796951) (lf 6641539518842936737816) (lf 31339772796951) (lf 31339772796951)) (node (lf 16174948497) (lf 9224038646573628030988) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511223) (lf 107756703268890) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 100615985488019) (lf 810737553727979550) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107771) (lf 7896026217641687826484) (lf 8389107771) (lf 8389107771)) (node (lf 135804116164759) (lf 675618011176157198) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345131228) (lf 8707745998485074772004) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270365) (lf 837768497676632116) (lf 270365) (lf 270365)) (node (lf 46734412161093) (lf 107762944606234) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820749) (lf 945837291111399444) (lf 6241820749) (lf 6241820749)) (node (lf 3473695) (lf 945863679390810154) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1188989886728962057) (lf 3244397) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3288719377) (lf 5829855753602429288464) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132676) (lf 675614714251886600) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091565) (lf 909809593067323414) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 97316511015049) (lf 734172511369134104) (lf 97316511015049) (lf 97316511015049)) (node (lf 135252279746710) (lf 7822194189957278826520) (lf 135252279746710) (lf 135252279746710)) (node (lf 46734814781461) (lf 7748371178268217606156) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259515480) (lf 909834881834975258) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 119307280507029) (lf 1116982328389730334) (lf 119307280507029) (lf 119307280507029)) (node (lf 16980091037) (lf 76968028749836) (lf 16980091037) (lf 16980091037)) (node (lf 5973385289) (lf 1107963581577773070) (lf 5973385289) (lf 5973385289)) (node (lf 17114783935) (lf 9224471005331995918372) (lf 17114783935) (lf 17114783935))) (node (node (lf 6641602578041397330052) (lf 954863187500105782) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118211393167559) (lf 1062939679260966945) (lf 118211393167559) (lf 118211393167559)) (node (lf 9298154428528259072156) (lf 81367216209940) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3359023) (lf 1098993765584617514) (lf 3359023) (lf 3359023)))) (node (node (node (lf 221197) (lf 3375481) (lf 221197) (lf 221197)) (node (lf 16174686377) (lf 6862900443329807499280) (lf 16174686377) (lf 16174686377)) (node (lf 14027448463) (lf 74770146443272) (lf 14027448463) (lf 14027448463)) (node (lf 17047339182) (lf 9076689879462610255894) (lf 17047339182) (lf 17047339182))) (node (node (lf 46732801187861) (lf 954852741401444376) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639129) (lf 7379535382582227583000) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771093) (lf 945832893065019404) (lf 134704738771093) (lf 134704738771093)) (node (lf 69827377979451) (lf 1126010965704917018) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 6107160603) (lf 1116985077504344104) (lf 6107160603) (lf 6107160603)) (node (lf 17114325179) (lf 1062926486531309580) (lf 17114325179) (lf 17114325179)) (node (lf 9150562459341049888920) (lf 1062927584633110542) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3178761) (lf 135247849472038) (lf 3178761) (lf 3178761))) (node (node (lf 10920724719606218145800) (lf 1116994973108994106) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490512069) (lf 108856349114401) (lf 13490512069) (lf 13490512069)) (node (lf 14967038159) (lf 891794094777843732) (lf 14967038159) (lf 14967038159)) (node (lf 3408193) (lf 1107994367903711282) (lf 3408193) (lf 3408193)))) (node (node (node (lf 95118293082253) (lf 3441021) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987297813) (lf 7379517363785671557136) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465169) (lf 6051171644292049518604) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 945846087204503578) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7822230220957885309074) (lf 918823944650850332) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 67624193450027) (lf 7822338307344378200092) (lf 67624193450027) (lf 67624193450027)) (node (lf 65426781003799) (lf 8707754992490189996044) (lf 65426781003799) (lf 65426781003799)) (node (lf 139654822838458) (lf 909817289648717860) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 990895282853224588) (lf 1144008874291871788) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564849) (lf 909808493555621908) (lf 1564849) (lf 1564849)) (node (lf 138003542139083) (lf 9002956941965119864846) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326231) (lf 1098993765584617510) (lf 3326231) (lf 3326231))) (node (node (lf 33538124898341) (lf 1117004868713644108) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410416455883) (lf 1098993765584617505) (lf 120410416455883) (lf 120410416455883)) (node (lf 1827033) (lf 9224281845351552991252) (lf 1827033) (lf 1827033)) (node (lf 3244363) (lf 9002902928456405270596) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 10000375941) (lf 3539287) (lf 9224480031222948347974) (lf 10000375941)) (node (lf 26941189349415) (lf 1144031964036055126) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886871749) (lf 666607513386516488) (lf 130305886871749) (lf 130305886871749)) (node (lf 16644964520) (lf 9002749780780306956310) (lf 16644964520) (lf 16644964520))) (node (node (lf 95668115996815) (lf 819744752043212816) (lf 95668115996815) (lf 95668115996815)) (node (lf 65425170161715) (lf 7600770210677578252312) (lf 65425170161715) (lf 65425170161715)) (node (lf 1522266157846528083) (lf 76968632729612) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 8523800631) (lf 129749620178970) (lf 8523800631) (lf 8523800631))) (node (node (lf 963870386017198226) (lf 878304192522305566) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4094009373) (lf 8043735291414593568844) (lf 4094009373) (lf 4094009373)) (node (lf 135804116066455) (lf 7305586271203111387150) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872510601273245884) (lf 9002902910864219226148) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319069) (lf 954862087988478004) (lf 1319069) (lf 1319069)) (node (lf 178126521466949) (lf 141300800765978) (lf 178126521466949) (lf 178126521466949)) (node (lf 6241755165) (lf 1125981278890573844) (lf 6241755165) (lf 6241755165)) (node (lf 3195173) (lf 909835981346619434) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110511187370117) (lf 3408241) (lf 110511187370117) (lf 110511187370117)) (node (lf 7583703085) (lf 7379382255796850196496) (lf 7583703085) (lf 7583703085)) (node (lf 8707854107422429315212) (lf 9002686722688942260232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 138554573168812) (lf 891795194289471510) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 114908697043081) (lf 756694357796782104) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825655861) (lf 9150359763266782461976) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400518164) (lf 76968632827916) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130805) (lf 1107993268392067098) (lf 16712130805) (lf 16712130805))) (node (node (lf 119307280490633) (lf 774711505823563816) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228341807) (lf 1157515273583230988) (lf 4228341807) (lf 4228341807)) (node (lf 5973286937) (lf 7305649321597894688782) (lf 5973286937) (lf 5973286937)) (node (lf 1056889) (lf 111055640805414) (lf 1056889) (lf 1056889))) (node (node (lf 30239724216359) (lf 1080963977066709046) (lf 30239724216359) (lf 30239724216359)) (node (lf 117661570228418) (lf 8657387558) (lf 117661570228418) (lf 117661570228418)) (node (lf 8523604059) (lf 1062930883167961108) (lf 8523604059) (lf 8523604059)) (node (lf 3195187) (lf 1126029657402867754) (lf 3195187) (lf 3195187)))) (node (node (node (lf 352271) (lf 3473785) (lf 352271) (lf 352271)) (node (lf 168229171789875) (lf 7895918111459421437968) (lf 168229171789875) (lf 168229171789875)) (node (lf 14966972619) (lf 1098953083654029320) (lf 14966972619) (lf 14966972619)) (node (lf 13577380161132188794928) (lf 9224281846451064619030) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1243039680132481045) (lf 1116982327987077144) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16711622837) (lf 7896044216647034552344) (lf 16711622837) (lf 16711622837)) (node (lf 134704470204565) (lf 882782497342373900) (lf 134704470204565) (lf 134704470204565)) (node (lf 1702429936701104186) (lf 1126015363751493658) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 15944730714125) (lf 810742501865848876) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819226783) (lf 78073982828558) (lf 12819226783) (lf 12819226783)) (node (lf 52232909905995) (lf 882783596854001678) (lf 52232909905995) (lf 52232909905995)) (node (lf 3408145) (lf 1107993268392067110) (lf 3408145) (lf 3408145))) (node (node (lf 12416524453) (lf 918844288233209928) (lf 12416524453) (lf 12416524453)) (node (lf 13490512009) (lf 141300800765994) (lf 13490512009) (lf 13490512009)) (node (lf 14966972575) (lf 1098959680723894292) (lf 14966972575) (lf 14966972575)) (node (lf 3522881) (lf 1098989367538040882) (lf 3522881) (lf 3522881)))) (node (node (node (lf 112711552966797) (lf 3359103) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025317) (lf 9150485859658302554128) (lf 134702591025317) (lf 134702591025317)) (node (lf 7583965257) (lf 8707502790911056789516) (lf 7583965257) (lf 7583965257)) (node (lf 1675407238955171892) (lf 1125990074983677978) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1237015) (lf 981874339434151964) (lf 1237015) (lf 1237015)) (node (lf 67623924883483) (lf 9298113862040845713436) (lf 67623924883483) (lf 67623924883483)) (node (lf 103367511432038939215052822) (lf 9002920912068589207564) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672658419772) (lf 1107975676205809700) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86441664369572614550798358) (lf 900815593925050414) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548465) (lf 738678859641421846) (lf 1548465) (lf 1548465)) (node (lf 138003407855819) (lf 675621311321653268) (lf 138003407855819) (lf 138003407855819)) (node (lf 3473689) (lf 1108015258624950310) (lf 3473689) (lf 3473689))) (node (node (lf 26941055082509) (lf 963883580894396494) (lf 26941055082509) (lf 26941055082509)) (node (lf 119860593516738) (lf 630578716367486984) (lf 119860593516738) (lf 119860593516738)) (node (lf 1810641) (lf 9003074038853966594068) (lf 1810641) (lf 1810641)) (node (lf 3457357) (lf 9002920942854914785348) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 13221666949) (lf 3318163) (lf 9076861044835752968266) (lf 13221666949)) (node (lf 11142112670088899674126) (lf 1144034163059310682) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 130305886871693) (lf 666607514997129224) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930637) (lf 882787994900414486) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1187857) (lf 927831143100301328) (lf 1187857) (lf 1187857)) (node (lf 65425170161703) (lf 9297870665461944008728) (lf 65425170161703) (lf 65425170161703)) (node (lf 120410953392339) (lf 945832893064888332) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672183) (lf 107756703334426) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 48929945329673) (lf 918841536971112478) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107373) (lf 88519813054472) (lf 12685107373) (lf 12685107373)) (node (lf 9076770979996205891734) (lf 78067875921934) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093889002893577273406) (lf 9002920925262728740900) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 29140078370853) (lf 1116991674574110772) (lf 29140078370853) (lf 29140078370853)) (node (lf 954873085387358340) (lf 137449758998554) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16980353243) (lf 7231862348601457147924) (lf 16980353243) (lf 16980353243)) (node (lf 3326245) (lf 1107994367903711274) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110512261177481) (lf 3506545) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702701) (lf 9297843639466133225488) (lf 11879702701) (lf 11879702701)) (node (lf 12322848423588720623686) (lf 74769609474056) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 17114734799) (lf 1107967979624480790) (lf 17114734799) (lf 17114734799))) (node (node (lf 7674638256168252833928) (lf 878297595049787416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825639465) (lf 7527055291976643887128) (lf 3825639465) (lf 3825639465)) (node (lf 121510330785989) (lf 909804095509151756) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130745) (lf 1062958370958917658) (lf 16712130745) (lf 16712130745))) (node (node (lf 7969822190145161560200) (lf 837761900606865448) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228309023) (lf 76974471331852) (lf 4228309023) (lf 4228309023)) (node (lf 16711885015) (lf 909805195020779534) (lf 16711885015) (lf 16711885015)) (node (lf 2105593) (lf 135247849406502) (lf 2105593) (lf 2105593))) (node (node (lf 1324087980348211239) (lf 900822190994817082) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 48933166964745) (lf 107762944606246) (lf 48933166964745) (lf 48933166964745)) (node (lf 6376054815) (lf 882786895388819476) (lf 6376054815) (lf 6376054815)) (node (lf 3326259) (lf 945863679390810162) (lf 3326259) (lf 3326259)))) (node (node (node (lf 614443) (lf 3219847) (lf 614443) (lf 614443)) (node (lf 33538661834773) (lf 6641602564839673528336) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609439662223) (lf 909801896485928968) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175177937) (lf 9076861016248450646038) (lf 16175177937) (lf 16175177937))) (node (node (lf 117110136283283) (lf 878288799225069596) (lf 117110136283283) (lf 117110136283283)) (node (lf 9150418326558640242840) (lf 9372062965723380514840) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9002984002601856041108) (lf 1098955282677383180) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204713140443) (lf 90162772361252) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 85837127663781805736230924) (lf 918828892922937388) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516145) (lf 88520215838734) (lf 516145) (lf 516145)) (node (lf 50033349713947) (lf 1107963581577969678) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522833) (lf 1098987168514752550) (lf 3522833) (lf 3522833))) (node (node (lf 828759099802157192) (lf 1080973872671359048) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 119310502109321) (lf 135247849406497) (lf 119310502109321) (lf 119310502109321)) (node (lf 778321) (lf 8707745989688981749780) (lf 778321) (lf 778321)) (node (lf 3227973) (lf 1098993765584617522) (lf 3227973) (lf 3227973)))) (node (node (node (lf 918828892453732493) (lf 3473791) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702322458773) (lf 6420169582758764707864) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027448521) (lf 666609713215078412) (lf 14027448521) (lf 14027448521)) (node (lf 139104664330421) (lf 108856349081626) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447049751) (lf 1134996726765027356) (lf 47832447049751) (lf 47832447049751)) (node (lf 12752224443) (lf 6715425577628246376478) (lf 12752224443) (lf 12752224443)) (node (lf 135804250415303) (lf 9003074034455920082956) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067245805) (lf 909817289648783396) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 122606218043535) (lf 954870335063883822) (lf 122606218043535) (lf 122606218043535)) (node (lf 1450145) (lf 1107967980363235350) (lf 1450145) (lf 1450145)) (node (lf 1126021967399051466) (lf 9002686729286012026900) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3391773) (lf 111055640870954) (lf 3391773) (lf 3391773))) (node (node (lf 130304007577765) (lf 1135020366734786638) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 630578717978099720) (lf 42336231399437) (lf 42336231399437)) (node (lf 1712289) (lf 82465922433046) (lf 1712289) (lf 1712289)) (node (lf 3539279) (lf 9076743947946906239044) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 1335443) (lf 3293523) (lf 7748542346939895201862) (lf 1335443)) (node (lf 130304812884109) (lf 1117009266760155220) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947140) (lf 639585915622244360) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974887) (lf 1107967979624284182) (lf 974887) (lf 974887))) (node (node (lf 43432789811215) (lf 734172510832263184) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098981675319459988) (lf 6198817661073102192664) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14027432081) (lf 7453151215494289850380) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982617780) (lf 135247849373722) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 100615985504407) (lf 878296495940796446) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124085) (lf 6862999537914772619308) (lf 4094124085) (lf 4094124085)) (node (lf 122609976631447) (lf 666610813532012558) (lf 122609976631447) (lf 122609976631447)) (node (lf 139104664527069) (lf 1125990074983792676) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8191210140627843072142) (lf 1135002774548742190) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1663171) (lf 10804871194) (lf 1663171) (lf 1663171)) (node (lf 6241869901) (lf 81367216111636) (lf 6241869901) (lf 6241869901)) (node (lf 3359007) (lf 137447141163050) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926016521) (lf 3490145) (lf 9224480037820018114642) (lf 40134926016521)) (node (lf 1450033) (lf 1144050655733727352) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 6051207670890045292552) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639371844329504812) (lf 1107967979624382486) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 79724190736521) (lf 1116982327450206224) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802505322647) (lf 7379472332187444281368) (lf 135802505322647) (lf 135802505322647)) (node (lf 1744981) (lf 7231862344203410636812) (lf 1744981) (lf 1744981)) (node (lf 136356019486902) (lf 134148203626522) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 84628054252200188107194376) (lf 981874339568369694) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091061) (lf 725157614727577612) (lf 16980091061) (lf 16980091061)) (node (lf 5973401673) (lf 909805195020681230) (lf 5973401673) (lf 5973401673)) (node (lf 17114816703) (lf 9224317882944665042980) (lf 17114816703) (lf 17114816703))) (node (node (lf 99517413531813) (lf 918834390481076278) (lf 99517413531813) (lf 99517413531813)) (node (lf 5839069255) (lf 882795691481792545) (lf 5839069255) (lf 5839069255)) (node (lf 16980353229) (lf 9002749779680795328532) (lf 16980353229) (lf 16980353229)) (node (lf 3457321) (lf 1107996566926999594) (lf 3457321) (lf 3457321)))) (node (node (node (lf 900812294652502148) (lf 3309941) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879686289) (lf 6346391609265000529936) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300559) (lf 738665109035188232) (lf 114912858300559) (lf 114912858300559)) (node (lf 17047617710) (lf 7453376400973216923670) (lf 17047617710) (lf 17047617710))) (node (node (lf 29139004497941) (lf 900809545872900120) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639513) (lf 7896017195049270280216) (lf 8120639513) (lf 8120639513)) (node (lf 134704470319253) (lf 882782497342308364) (lf 134704470319253) (lf 134704470319253)) (node (lf 9445854497302812229816) (lf 1062960569982205978) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107144219) (lf 963862690173468712) (lf 6107144219) (lf 6107144219)) (node (lf 12819325111) (lf 891801246301208588) (lf 12819325111) (lf 12819325111)) (node (lf 16711885001) (lf 891790796242894862) (lf 16711885001) (lf 16711885001)) (node (lf 3482023) (lf 115454224252966) (lf 3482023) (lf 3482023))) (node (node (lf 26940786663433) (lf 981886984287633466) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101460473106039078920) (lf 17247387690) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 14967070927) (lf 1098959680723828756) (lf 14967070927) (lf 14967070927)) (node (lf 3391803) (lf 945864778902454322) (lf 3391803) (lf 3391803)))) (node (node (node (lf 42333143965709) (lf 3375485) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638464533) (lf 8043555114444149587984) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436465229) (lf 7748515291257270468616) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 882795691481792538) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283269) (lf 819744752848519196) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576115739) (lf 7379508363183486566428) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232641470487) (lf 9002893890470824935436) (lf 52232641470487) (lf 52232641470487)) (node (lf 139654890217658) (lf 90163309264932) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 846764701413179532) (lf 1080958479508570156) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 96718788214909369626001440) (lf 88520618491924) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 104576584825608357357895706) (lf 7748542316153569624078) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162391) (lf 1107996566926999590) (lf 3162391) (lf 3162391))) (node (node (lf 1342104577880981547) (lf 954875282128011340) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1663051) (lf 1098986069003108385) (lf 1663051) (lf 1663051)) (node (lf 663585) (lf 8707773011286746021908) (lf 663585) (lf 663585)) (node (lf 3424585) (lf 1108019656671526962) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 10000343173) (lf 3359063) (lf 9076743949046417866822) (lf 10000343173)) (node (lf 1062952877965025420) (lf 1080981569252753494) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306155323595) (lf 7305550239107557474312) (lf 130306155323595) (lf 130306155323595)) (node (lf 16174882985) (lf 7305649325995941199894) (lf 16174882985) (lf 16174882985))) (node (node (lf 113810124972175) (lf 774708755769425936) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339772698647) (lf 6862900447727854010392) (lf 31339772698647) (lf 31339772698647)) (node (lf 8855378520966094717072) (lf 8707538819708075819020) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121147479) (lf 108856349114394) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782210711) (lf 878300893987373086) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 9297996781644673400884) (lf 4094074925) (lf 4094074925)) (node (lf 135804653068487) (lf 675618011981463566) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345131196) (lf 9002893903664964468772) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270361) (lf 900818892459933748) (lf 270361) (lf 270361)) (node (lf 1459212463857270853) (lf 108856349040666) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369941) (lf 1062930883167862804) (lf 8389369941) (lf 8389369941)) (node (lf 3490079) (lf 1062957271447273514) (lf 3490079) (lf 3490079)))) (node (node (node (lf 84122371432581) (lf 3309933) (lf 84122371432581) (lf 84122371432581)) (node (lf 7583703087) (lf 6346364587667236257808) (lf 7583703087) (lf 7583703087)) (node (lf 8117504253868195217548) (lf 7231799291609604079624) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057627309) (lf 1107967979624415254) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114908697059465) (lf 878287699444989976) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107989974287310998) (lf 7895981166252251250712) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 64327135158293) (lf 8707601870102859120652) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950812216) (lf 945863679390810138) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 119307280507017) (lf 1134996726899245086) (lf 119307280507017) (lf 119307280507017)) (node (lf 9298010295745849426076) (lf 88520081489932) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8120901717) (lf 1125977980355690510) (lf 8120901717) (lf 8120901717)) (node (lf 9445881521099733975230) (lf 3355787302) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 774711505958748292) (lf 963870386754863158) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 963883583378350274) (lf 1107975676205760545) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1826911) (lf 882786895388786708) (lf 1826911) (lf 1826911)) (node (lf 3457327) (lf 1108000964973576234) (lf 3457327) (lf 3457327)))) (node (node (node (lf 352269) (lf 3408249) (lf 352269) (lf 352269)) (node (lf 16174686353) (lf 7379409277394614468624) (lf 16174686353) (lf 16174686353)) (node (lf 122609439695047) (lf 882780298319020040) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974385) (lf 7748542320551616135190) (lf 1974385) (lf 1974385))) (node (node (lf 1243022086335823893) (lf 963859940656201752) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16711622839) (lf 7527109335172172431384) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206597) (lf 1062926485121482764) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727731871803) (lf 1062964968028782618) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 50031738740763) (lf 1134999476013858856) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292335) (lf 1098966829160628236) (lf 12819292335) (lf 12819292335)) (node (lf 1794139) (lf 1098956382188945422) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 945863679390810150) (lf 3211529) (lf 3211529))) (node (node (lf 10920724719606218129416) (lf 1135009371618508858) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027399367) (lf 108862456250410) (lf 14027399367) (lf 14027399367)) (node (lf 17114587351) (lf 909808493555761172) (lf 17114587351) (lf 17114587351)) (node (lf 3440961) (lf 1126008766681628722) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112710479126669) (lf 3473789) (lf 112710479126669) (lf 112710479126669)) (node (lf 93091568025198314593337380) (lf 7822320286348798918672) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448841) (lf 639588115450806284) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 1062939679260966938) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7822230218758660702340) (lf 927831143905607708) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 32439015923739) (lf 8043699236229295472668) (lf 32439015923739) (lf 32439015923739)) (node (lf 65426780905495) (lf 9002902897670079692812) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072701) (lf 945846087204552740) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615890572) (lf 810743601377476654) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564833) (lf 945837291111456788) (lf 1564833) (lf 1564833)) (node (lf 122610245066955) (lf 9224317870850037137422) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375385) (lf 1108000964973576230) (lf 3375385) (lf 3375385))) (node (node (lf 24741897609229) (lf 1135019267223158860) (lf 24741897609229) (lf 24741897609229)) (node (lf 981897982156300482) (lf 1108000964973576225) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1827025) (lf 8707809040083765051412) (lf 1827025) (lf 1827025)) (node (lf 3293515) (lf 9076689904751377694788) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 11074117765) (lf 3359067) (lf 8707809069770579001418) (lf 11074117765)) (node (lf 26941189349391) (lf 1080983768276009050) (lf 26941189349391) (lf 26941189349391)) (node (lf 112713566560397) (lf 6051198663690790535176) (lf 112713566560397) (lf 112713566560397)) (node (lf 16107765928) (lf 9076536757075279380502) (lf 16107765928) (lf 16107765928))) (node (node (lf 113260302041231) (lf 837759150552727568) (lf 113260302041231) (lf 113260302041231)) (node (lf 30239992635415) (lf 7822131139562495524888) (lf 30239992635415) (lf 30239992635415)) (node (lf 185823237144659) (lf 76969169600524) (lf 185823237144659) (lf 185823237144659)) (node (lf 69826975031351) (lf 134148203560986) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870386419851410) (lf 900809546275553310) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107757) (lf 9298113888429124780108) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061571270) (lf 7453160223793056235534) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089087) (lf 9076689887159191650340) (lf 2089087) (lf 2089087))) (node (node (lf 1319065) (lf 963869287243235380) (lf 1319065) (lf 1319065)) (node (lf 117111747322053) (lf 129753177489434) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369885) (lf 738671705299648532) (lf 8389369885) (lf 8389369885)) (node (lf 3227941) (lf 945864778902454314) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110512261111941) (lf 3441009) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288670225) (lf 7822104113566684741648) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898083468) (lf 9076473698983914684424) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131957301805228) (lf 909809593067388950) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 7674566190327676371080) (lf 774708756306296856) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825655849) (lf 9297933715856727310360) (lf 3825655849) (lf 3825655849)) (node (lf 119311307530437) (lf 76969169698828) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775554777) (lf 1126007667169984538) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6789122479188201341064) (lf 783718705078321192) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228341791) (lf 88520081588236) (lf 4228341791) (lf 4228341791)) (node (lf 8120901657) (lf 8707601871202370748430) (lf 8120901657) (lf 8120901657)) (node (lf 1056881) (lf 115454224187430) (lf 1056881) (lf 1056881))) (node (node (lf 3154452519) (lf 1116992774085738550) (lf 3154452519) (lf 3154452519)) (node (lf 1646665) (lf 3355754529) (lf 1646665) (lf 1646665)) (node (lf 6376087583) (lf 1098959680723795988) (lf 6376087583) (lf 6376087583)) (node (lf 3227955) (lf 1126034055449444394) (lf 3227955) (lf 3227955)))) (node (node (node (lf 614415) (lf 3506553) (lf 614415) (lf 614415)) (node (lf 168229171806259) (lf 8043492064049366286352) (lf 168229171806259) (lf 168229171806259)) (node (lf 122609439694991) (lf 1107960283042988040) (lf 122609439694991) (lf 122609439694991)) (node (lf 1657395039200477232) (lf 9002956946363166375958) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 1243039680132513813) (lf 1134996726496591896) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416524441) (lf 7527172385566955733016) (lf 12416524441) (lf 12416524441)) (node (lf 9003002018649834406084) (lf 909804095509250060) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13946306041455445753914) (lf 1099008059235991578) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 85835946946058649289785356) (lf 819749701120606252) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17114325167) (lf 738678859104550926) (lf 17114325167) (lf 17114325167)) (node (lf 67626341195859) (lf 891790796242960398) (lf 67626341195859) (lf 67626341195859)) (node (lf 3440913) (lf 909835981346619430) (lf 3440913) (lf 3440913))) (node (node (lf 11342749833) (lf 954873083104755784) (lf 11342749833) (lf 11342749833)) (node (lf 14027399365) (lf 115454224187425) (lf 14027399365) (lf 14027399365)) (node (lf 17114587295) (lf 1107966880112853012) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 1107996566926999602) (lf 3547567) (lf 3547567)))) (node (node (node (lf 774704907479523460) (lf 3383707) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 134702591025301) (lf 9298059812248247402512) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436416017) (lf 9076437672385918910476) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028053) (lf 2818883610) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 30238650343447) (lf 981891931620196380) (lf 30238650343447) (lf 30238650343447)) (node (lf 94905178124558541550665770) (lf 7379454321087469649950) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441748167) (lf 9076707888363561631756) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658288700) (lf 1125990074983727140) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614550798350) (lf 918829992434565166) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548449) (lf 82466190925846) (lf 1548449) (lf 1548449)) (node (lf 9224371956933029675210) (lf 7231799298206673846292) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490073) (lf 1108019656671526950) (lf 3490073) (lf 3490073))) (node (node (lf 59927477723173) (lf 981897979403911246) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679437) (lf 6051162634893771505672) (lf 1679437) (lf 1679437)) (node (lf 1810593) (lf 9224434967738883866644) (lf 1810593) (lf 1810593)) (node (lf 3490125) (lf 9076707919149887209540) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 13221798021) (lf 3375457) (lf 9076897073632771997770) (lf 13221798021)) (node (lf 11142112670088899641358) (lf 1117024659922944112) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 130306155323589) (lf 8707529810309797806088) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930605) (lf 891795194289373206) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907356971112272592904) (lf 954852740864573456) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 65424633159703) (lf 6862945483724127797272) (lf 65424633159703) (lf 65424633159703)) (node (lf 8043744303020015894674) (lf 1062926485121351692) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775308983) (lf 108856349179930) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 84626873552489231146975240) (lf 927831144039825438) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12685107357) (lf 738678858701897736) (lf 12685107357) (lf 12685107357)) (node (lf 9076798002144061472918) (lf 78068144357390) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093889002893308837950) (lf 9076707901557701165092) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1315079681447624741) (lf 1135006073083625524) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 954875284410613892) (lf 137447611514906) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14832853149) (lf 7305649324896429572116) (lf 14832853149) (lf 14832853149)) (node (lf 3162407) (lf 1126008766681628714) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110512261243017) (lf 3539313) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702697) (lf 5829873768000938803216) (lf 11879702697) (lf 11879702697)) (node (lf 12322848423588720623630) (lf 909801896485797896) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 17114734767) (lf 7453367393773962166294) (lf 17114734767) (lf 17114734767))) (node (node (lf 10134659219) (lf 810737553325326360) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 7822203197156533583896) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206611) (lf 945832893064986636) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114393) (lf 1098987168514752538) (lf 16712114393) (lf 16712114393))) (node (node (lf 2080612379) (lf 900812295390167080) (lf 2080612379) (lf 2080612379)) (node (lf 8523341879) (lf 88520081686540) (lf 8523341879) (lf 8523341879)) (node (lf 14564384921) (lf 1098956382188912654) (lf 14564384921) (lf 14564384921)) (node (lf 2105585) (lf 137447141097510) (lf 2105585) (lf 2105585))) (node (node (lf 1384489) (lf 918836589504331834) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 129749620146209) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523604047) (lf 891794094777778196) (lf 8523604047) (lf 8523604047)) (node (lf 3391797) (lf 1062957271447273522) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1155085) (lf 3244411) (lf 1155085) (lf 1155085)) (node (lf 64325524299827) (lf 6862963493724590800912) (lf 64325524299827) (lf 64325524299827)) (node (lf 13893165199) (lf 1125974681820938248) (lf 13893165199) (lf 13893165199)) (node (lf 16175177905) (lf 9076897045045469675542) (lf 16175177905) (lf 16175177905))) (node (node (lf 99516339658901) (lf 756694358065217564) (lf 99516339658901) (lf 99516339658901)) (node (lf 1531963) (lf 6862900449926877265948) (lf 1531963) (lf 1531963)) (node (lf 9003002017000365523092) (lf 1125976880844259340) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204713140411) (lf 90163309232164) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 103914386137229) (lf 927836092177694764) (lf 103914386137229) (lf 103914386137229)) (node (lf 516129) (lf 882783596853862414) (lf 516129) (lf 516129)) (node (lf 67626072694811) (lf 7453367389375915655182) (lf 67626072694811) (lf 67626072694811)) (node (lf 3178773) (lf 1107994367903711270) (lf 3178773) (lf 3178773))) (node (node (lf 32438747504683) (lf 1117002669690388552) (lf 32438747504683) (lf 32438747504683)) (node (lf 13490495625) (lf 137447141097505) (lf 13490495625) (lf 13490495625)) (node (lf 778273) (lf 9002893894868871446548) (lf 778273) (lf 778273)) (node (lf 3260741) (lf 1108000964973576242) (lf 3260741) (lf 3260741)))) (node (node (node (lf 918828892453707908) (lf 3506559) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 846777897163456660) (lf 7379400274593406222360) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16174948559) (lf 666609713483513868) (lf 16174948559) (lf 16174948559)) (node (lf 138555110105300) (lf 111055640772634) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 1252030385236410391) (lf 1144003926019784732) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 137451705696443) (lf 7896017198347805163550) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441649815) (lf 9076861010750892507148) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067245789) (lf 945846087204618276) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 855771900802154638) (lf 963865988708352046) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 2105521) (lf 90162369667098) (lf 2105521) (lf 2105521)) (node (lf 1126020867820241098) (lf 9076473705580984451092) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3440925) (lf 115454224252970) (lf 3440925) (lf 3440925))) (node (node (lf 130304007577741) (lf 1144027565989544014) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710733) (lf 7453115184498247565320) (lf 59928551710733) (lf 59928551710733)) (node (lf 9445732885817342951584) (lf 82466190868502) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3162451) (lf 9224317900536851087428) (lf 3162451) (lf 3162451)))))))
set_option maxRecDepth 524288 in
private def p39846 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x424e1c490daa11b0e0c846506d8a82424a831c73b20c51cf6168906c817b066405e40b7833202da05dc199017505ae0ca816a87370e0c1cd40b9833202e20b4c19502d1059e0ca816682db06540b643f1870e0fc20c3c193030d060e0c9818287330e0c1cc439f87060e7a250c3890941127e1c4849e87670e141d943b1870a0ec2251c389094512961c484a487eb0e1c1fa413d832e04f209cc19702710fbe1c383ee87e70e1c1f947158e761c52363c73d0d8d06be0cd81ae835b066c0d641b3833606ca0c0c193030106160c981848e5f1ce439747138e761c4a388c73b0e211c3e39d870e8e1b1cec386512583324492079c38301e544160cb9104a1030ca484047cf839a0d9c3e787a590a61e923e5c7cb06cd1f561b387d70fa944be22f83b4a25b029c03d512b814e02523d6c8770f59067e131819e90271fec41d881290c320c443047eb807a025a161c18d01920b0c0934779824e0f143f587788cb31cdc11c8658a253091c05c51278b9e145a099c13301dd4496246824f0175448e1968712a24300340078168a23f120c2cd85fe8caf1cdc32b511d891602e288dc67d0b461c420b7c19502dd4466123820ea18f0c6437c40f38026431a076c0f3000203b2882c10b059a441288bc5eb0bde10ca88ac53b0b9a11f42ff51138c16183402250d7871a11bc20550ab8bd2435c0bc47cd86261ccc114862321561f3488443c38a5a0e341e15111831a0c2c0a48158a21f14ac07c8122a21b0644033859502b9442e0c6831500ca0572884c7330b1e19bc37d4dcd84c609b46e651078712030426384a28eb30b1c29b85e90eb2048a882c53f0271440e20b80788fd71f5c3f551018192164486850ff801e410a87ec83d0eb720a43ad50fb847611e405050f98b2e437487a86fa8e93063c16385370e92048a87bc59706321bec0ac90f590e21e0e41487828f9b21a43e64791870a180a3a5c74b0f2143ce1799040873b0e141e6839c8efb06343be50f18a5e063416380c90efb049c3be8158a1df003c00550b78632165c37b90b70d5d1dde24e84d88e931ddc3a488570d6543b6160818d0a6e031c09147a790761e9a868c18f21a143ae1b381250f9e1dce4298772a1d31f3c1b350a5a14a0d9a873c18f024e02943abc77310a61d5a3e2c85905461d2c3e247c390ee1f0a842c18d028616dc842815aa1cb0b1c357812721c7215c870c8290eed437e1178658a1bb0c640ae50db8182128285cc66b217143662f480a10e8e209286bc787103d1d663b9885310451d1e3a38758a1ab20cc3c3c8770f0d434e1c1801d073d4346093877d02b9433e24b903fa07e094a3e0c7c104e1433609480bf022906c60cd81b0a197039433f50c9a1620e42863c3df073543161ca90b1a162068a3aec74b0eb9430e14482528efb1df4435877090731d1c41c50c190aa1fa641d87e8a17f005c00550bd801a002a073c0110015037606e80e700151ea63a587a8a17708ec23c8658a1730c4c37d50b7909e21a64358868a16b19a4297858f0d6612cc405884e871f0e3c859c7e30e860692858c79b0fc320743f047c18f82214c4364037806e002a3a6c79f10b61d32857c55b093142b639c85d30bfd42ae19d82b506cd42a62c585b12145429e1b386b1214b1d143e750938906424a851d08502b941fe2f4907f0969427e2f4909f0e3542862f49055213f21d440f5091832a167c848509d832a0c7c1a38380a1370d3c1545099894215e284bc379212b0dac1125093872e0f92848c5c70bfd423e2a084da87970e0c23e85c7211a0f2c2ff83ed0a820e7a5a2cb43168a0e02846c5990b360e7a845c7cd06cd0f2e23e83cb0bfd42261f68432a10f0e0c1ce5079a0f20d9a83dc19b03b90f2e1e584629b730a5c6dc4add8e621cd456e503b85e2095a428c33f20f51da681d87688e8b1d1442850858bd21df44358820a107419c0ab5081832a16a403a816ca0ff2084405c86b1015209e3a488270bd141f62f684628fef20a43fb507b856a1a5c1b3905520f31f2c43ac87710e941de1f68578a0eb21743b44f219e4e157479047bf90d61efa839c27306ce1efc43587cc966b0bcc7bc4a9b953a19ac54d4b33966a2ccc1c05071848a0c8c0d38208a0df214c3e0506d834e41ae1918280a0d30c8c1228380826f065c09b417f832605fa833c78306ce1d243e950658e4e1932831c5a70e292f1e5e38bc5070141861a382fca0bf0e1400547ed89361fb43b4505d8a8a04ea5b4cb6716d20e0209dc1970275416e0c9834b02fd414e18c90528e3f1cc42dd871e875f0e141d750598e42191282bc7310b7e1c7a82ac7310e3d414e399859706ce05743e6905190d61df2827c7370cae2f561b3883910761f4242fc84b10bd203e43b880e8ff321dc3fc43b5870a0ed2403c4990e83201c33a8741108d2e5613e81b297132e2402c805b17a92e265c4805d1729413600d800a8fdb217440047d990961fb23cec7d910b61eca3a1c7430f39412e1c38019082e0e7a824d02f0ffd1d7e42d875ea08f095481f8498a08b2074403480590622012821c0bf0015410624d8257207f201c40e87baa07b138c351503b90ba1ed281cc019001540de0aa80d6a06b1ecc3c9c85b0f2540ce06d800aa063098c12a47b990621ee23f7c81d0fdd40be42d87d8a05b029c04c47ab90961eaa815c0a70865) (ReplayFast.packedGroup 6 0x24405c5257895648da92ac3530e5d494e1d883b52483171492052518ba246ba927c5a902dd49362d08380a49706bc19181b0886b145408a4431886a17d42185249807204f2923c3bb072149162e385cd0949490e2ba84a4a48314ec848523f86a2043c2e88186a47b17542eb864ca477091418e8302a47312c41c95237a4620e5291ac4d7172a1362919c3f7072948c68248498a45f0fdc03c522d8c6a18dc193922b8b4e1c42914c5d10301489e23d92258a72488e2e68380a4431c84351521f8512045290ec6450122191a90dc69f2305483630f920ca43314e424e851aa42f030c28684a0a42b1ea43ea82910395484e19982b5211548462cb806b0c46056c87a86f8a41f041c09c520d846a1952905c5cf06a61a84397504d83364132904c41507e1481e2a582db0279481612780bca40714ec2a48114a403152c09c51ff801e00340b751fd82be005407451fb827204f407984dd09c2030c2868599094947e61ed8618a3ef15d41f951f58cb647c48f9c3570c8947c632d8648a33f166c2d084a2a2fb01fc03c8247017545ee215916f8cb618da719ce39095638ca1b8c371233d45461b8917ca27f0dc48bd511f86e244fa88ac37122a142761b8916ea1230dc488f4b8986e244521e5c37107951f261b890908e7f0dc43e445ff86e242721c0c3710bfd0c0e1b8838086030bc417a8d86850f0c041b48302850b0a1c1b982848e7323c4501814913850dc65c4873f0e720dc432351ef8fc2211a858d0b1072547b64a7894b0c3e24d284fc5c3068a427a8f5c3450e3947a625590dea3cf12742bc51e585fa1b9a8f1c0a7008547860ad90fb23bf1d1c3c051dd858e14dc35891db8cae20e442a51d98cae43f405151d7852e094a8eac7e10725474e28584a4a25b003489651d1858a1aca8e7c745104147363dc8252a3971e4c0d250f38abe43ca8e4c82b0c4d471e20b83f0a38b0094873437f84da068a1b8c73f0e720dfc1b8822508b219128e1c1bf03d2068224ac4ab09294706434881ea37f42ec87e90faa37b20e443e51bb883a0fc28dcc7fb10f946de0b4816d064a03ba8dac5a5063e05b28d9c5990af946c6194820ea35f0d540c251ad807e0b5c09e51ab869e46a616682aaa34f411424d51a590d2422a8d1c34b05f9468618d82fca33f0c8c11e8380a33b19f4375519b895619d28ccc29904a533561ff83fb19a9465e2558db6a32b151409c51938e8a1aca8b0c4ed22c1464683c871c84eb1924127809883ab075413a81b0a31f121c88e518d892e0edc27183b2a2bb0f7c8ae518b8fc20e528c4c3fb07291e763ce8254a30f00340235185864e1c528c1c2cf0d8d460622483cf076145fe14d8256a2fb000c0039087073e128c250853b22f90ac64d782ad85620dac156517d8ae2447a8bdc3cf07a645bc25284a30a0612fc2ff5179818213042515177853230b28bac0c7024d45ce30b861305b21b1a8b8c20b120945be2b585710bfd45b613b8682a2d707cc652516984b2094a8b3c32d0dd545963dc8254a2c70f7c8435161853e040a1e4c3c90761457e0e281a0a2bb004c843515ba0ea040a8acc78f06cd455e3fd8822a2ab0f341d9515384c606928a8c019210e0e6c29c85a10bfd453e29e86c6a29b04a40078046a297098c12951498c16191a8a3c20b12d945161559143859a044a8a0c8390cad44fe37686eb0e4e1c041c0513d84ca094a89dc54b01dd44e642788690ded44de1298673226b20943d95133884e0e7a898c7bd04a544a61fd8390a2430fec2568394a21f098487b50cf895e099486751018dfe1baa87cc4ad21bd43de12990f1a06a0692872c3830c05437e24b90dda0920e5286bc66f04a9431e0cd8602a173157424d50b78caa20e441150b58b3615ea3bcc5350ef1428e0c690a2a107063484150a9831a42a2842c733216d1d660c78758a0d3063487c50538e6a439243bc58b210921ae165909a90bb14c4880485b8b2243c2429c18d21ed212e39990b4908b063482942c38a620b0a099c00f02651d2639a8748878711bc1e14841831e443a41dc58d21ad20c639990c690531cd485c481d8e6e437a3ebc18d21b91f2616890688d671cd435946b18e6a1ac2356c7350d59056e0c6815a82b306340ac4157831a055a0aec18d02b91c6e398871a8e3b1cc438e47198e621c6204fc191013d1abe39a86ae8deb1ccc37a40a583220292050c1910141194e39b86528ca31cdc3284127831e049a090c18f0241048e0c78122823f063c08f4125831e049237bc7330ded1bee39986fa8de71ccc37946f98e661be232ac7370ca91ec63eb87b08f0b1f5c3c2478f90521e3a3dec7c90f791db63e4876c8ecb1f243b2476b903a1daa3b1c81d0ec51d4640e87508ff720ec3fd47f590761fd23d7c83b0f5d20464298810901b214c40647e790a61f9a40cc86b10311fc643587f08f8f21ac3e3481790ee205a416c83110891d8641887609057212c416474f90ba1d3a412c85b108117a641585e8904720942f44821904617a240fc8210bd11f4e40f85e886cf1f4c1b347d18fa20d9a81cc383207105d60c5817482ef062c0bb40a38322028a0bcc18b02f1196623a8658a2370654890473b8e76446a891c73b224544760cc9128a223066488e51038032440a884c31322112e5600d8b94a1f7064487d50db8b16444285dc7372175)) (q (ReplayFast.packedGroup 6 0x2c965f08263175d2c7e2cf816c9633043c2e881828bd3149c2dc85e8962302e48c380ba960b01d49274b038992133c1c04b01882a0fca57bc1f114692ba61d9847d07692b9e191827e95cb0cac11e820895c70fcc23d83f495c31bf43754adb841a257256cc4ad07261f7c4028aa095af175c3974ac9803244ca562c47b233e129491284a2896f12dc8434aa1895a1262548c1ef206e06943b0879894ef48242e383f280fb01f41058199032a005c03c4a7585be095224ac4ab20921252538c4ed208106ae53881aa94e71bc44034a71809e012c5ae4a6d89d629ae14b904094b706640c98a4388a6025a024c7d90332064c0ca8a5b1486012402c804f165e29b42fd8199032a0ddc2fe837d220629ac105841d00f249a400683e500022e34537cb9107762c72024ca5b14861f642fd8199032a0ddc2fe837d170e013459d9103179629bc535820b083a01e4934800d07ca01240004a6b8332064c0ca8a6b00f929be5c3804d167606640ca819314db005c03c8a6b87da025a52dc05300aa2e1a521cb5d00b22d4a51ad0f104a91f6e13082548fb31ddc5e9805917251dde02d850b80ba2e1a09fc6b50d01020e3ec83ea80932f3c1dd8b22803f05640ba87870ef500062fd8199032606542fb81970002007c0248017002a020c5218a35149e04fc06480c714de29ac270867b0cfa199c53a8a77058e14dc18c85970a161ddc539814302b6464c3bf450b8332064c5278197146a0654521811314e203e45ba8b790a161e7e0df8618827f020c024801516c606640c98a4f032a04fc521474d8ee643a2157c5c3068a05da041c049002a020c1bd837706fa0dbc5b4805916c506a618c86f68107007c0c98195032e06a453f8a91027e2e340cb819303522a440ca8a7f009204fc00b8b81032e064c0d48a91032a29fc024813f001a2c740cb819303522a440ca8a7f009204fc0418015002e0dec1bb82af07261f6c3f1874f0eca00b406a823706220674553807315ae1654239815b23be0282157c0cd04fe2b120d4c1a90092003459241a98092005c00a800d0352008c5918059163906a60d4837b032a0df42858ba883530dec0ca837d163e008c5d48b1f00460dec1be80c716020dec1bb827e8093064c024819503522b82024c199032a2a84536874d003e2d0c1bd837706fa0dbc1578049166e06a45748ae305122c640de80110f3e296c5994a6d9652003c5364aa18352290a536cb1903522b8a52dd02f0f260e4c06581a2809306640cb81bf0046012458c474d832a065c0d48a7e8a17032406390b083572c9c02a8b3a8353007c5a1800106f606640c9837706fa0dbc0cb8b370352012458c81ab1652006c59981c514b62bdc55082af0a1606f414480f702222caa285c195032e1e8c3cf87e10f260e4c0d184a704b203b2157c19903261d320d5c199032e06a40248b19166e007c5a185fb06f617dc1b780c5035629b42858ac9055e186435a8ae49593142c56481a90332065c0248b19166e007c06281ab14da2d0c000837b03260dbc089877715b212b45a4921705551dde2fd85f70eed2b260cb819315222b6c0a18b2e8a1706a40cc819700922c6459b801f018a06ac53680010bf6064c2fb80c902362cac0898ac900462c1430484d90a162d1a564c5fb06f606642fb836f14de136428682aa94db06640cb8b031592008c53641ab8002064c0cb81aa95cb13845a784b115b106a659b80010326065c5728b29035206ae144811116560a5c59f41a9837e06640c98197035228d454881ab0e9b084c0428095164d06ae00f8b4306f60ddc1be836f03562c640088b33037a1e8c3cf87e10f260e4c06681a2835700b43a681bc835306fc00f8b43000600042fd837b03260ddc2fb837d06de065c06480c721622ccc00881a903562c64588811b246a2cac089850b0c122d1a572c37b06fa006c00781dc95c7008400f8b4306f606640ca837d032e290c53f802315c62b941098ae90512077459b801b035606f45948ae70f46032c8ea4ae9832e065453f819315c200040888ae901ee2caa572c19503262b840cc8ae51485007e1bd8199032a0df40cb801f0026006458c8b45148629fc0118ba983ba2b8a572c095177a2b925a2c01300322c645d481bf16892ea60098019003a2ca400f837b06ee0df45d480c704fe2c060ee8b00977b02145934ba98032007400f8bbc968b006400f801d168a2ea45decb2906de0df41bd83771666065c13f8b3f04c22b125d4cb2906f606641bb80c7004609fc5354b4596520dec1bb819716892c961bd819506ee0df41b78197164a007c00c801d166607745948b19166e07145718b459542031c13f8b00964b0dec0c9819506ee0df41b78b45177a2c9400b8ba903ba07145718af7027e2e3292cc48124b149de00b82050365479e2cc85c523cd08461ea83b0841b08341ba8210a4eb0b240d85273808e010429d848b07011d5e11d84790cad14861638537024a1d5c051451d8a4217b428e52718a76145a937c085068205e2936c2c70d5d416e2eb81868a0f416c1a581850a0e172c25242038abe1262100c5410a720eca0fec20303fa0c0a0fdc1fb04020c0a935c497209341241c9473b864e1cea934c45307e1499e22c83f0a4cb13ac24b52638eca1f8a930c48b0175497e1ac85d7030949762ce8712a4b719ac71d52598482) (q (ReplayFast.packedGroup 6 0xfc26b4cd690956359a950d1ef0ce54a7e124824f00f54a7631e83b0a16b0fd41f885c521694a6e227911ea5330c8c105529785020c94075419985a614fc09d4195832a066403b529586360a02539c55b14e54a4e16980eaa5231bc436c528f82c203aa3cbc82b0f2d4a361dd90b0a517058403f4d4f80b2353a944c2ef15ed4a1e0f890f6a50b0c8417e5283868e0c0a88fc411223d4a061e88042a4ff0c7c0b5522387ea2b8c911527984a603ec06a4b0d8e421b9257ec3550c992b065868afd01f22b0257fc5cb03012b1e93c8aff01ee2b1a93ecd131a220bbc686527b859a04e293cc0fd01f62a3293ac079065201ea929c4a124a6129290ac16101e1065e0cb819501d1356e12080ba9a13485468482611ab5494e2cc84e0a48f068c8e6d1cd0f3144c689887e2a46b16743865225840e07fc181521b8e2e1a9290cc82d0ce54856131826d1a0d44d689a8674a42715741779046a4231c84352520f8fbe2014932520984c6125c2fd87ff0f2640bc0d286230729481619987cea403438c09351fb90121f8c24b83a7072547de2b683f2a3d70f4c27f83b2a3c71aac33951df8b3216841f951d78b9219128eac01501dd2b16222841107e100b60778119005915d62ba91f7158a0fd28e9c7930f6640c28e7c3b70eed46b602e805b1a3d0f561ea83b289bf098c8eb44dd89be17cc26e5187905a1e628acc3fb24ad44e61788af696a3065c0ca80ed16a144ce27182890d561a9a891c4e32441447e20d8380a207098c878c2f30abe411a875c53f075d42de3318224a14f17b42bd505d81d24174078509f87e20fd41fb854f246d01f62a7807ca0d311441f8905ba4a60fd2829c1e900fd412615b92149687063c5a148518e6221423aec18f0eb9083e0c8820e83cf06440f34931831e24c281bc54523f52f560c5909e8ef3063c3bc4a5f8666297a5a3c18f168d17a623485e8979f0c1c9094bcb8002447a3acc7350eb12ef618c9068973b063c8294a6988f629a253bc2cb24e9105620a8a7695b7066c56d4b99862e48425cbc00d23c5214e39988528f5714dc3d541a98b2e06a200ec01d09aa421a25bc3db096d2e5629b926c9727030c8e94b91859a483a5c6c5c5243120c62cb88308faf165c3eb4b1986a22c62582c32916092b5e1ac8ad697030d6482d4b638a7a486a5a9c48d24092cfe16d9200965f15248d64b1d8b56448a589c19b17292bae24080b895bf0cac2d1871294df196c30a4a6988fa0e6a2c0c36d06f20aa22bfc5810bd615fa533c5330d61299611e822494c7005c10281ae94c308bc32b4a5f860e0ad43e84a5d847e29061a7822491ef0de41ba827e903742f405c42a3824a0a8c3e1876e8fb311f41f847ab858e1ac20a2c127096a202c3b84001828a00023bbc51507651d7629b82c721d51d0633386b28de720e432a46298b121bca2fec299134517ee1318741092d17de32d8612800300045c345f18cb6191a2b2c5090949083e11d847917aa083a219c45907e90df63c7887f20a9083e11d865483cf08ec23c90b68003013c0008b2f0fb201ce20e83f2800306540a2820f000207a40cc8b97170e07c40398b80800300041bb837d041605140f384328a17205c3bd443397260dee1c390c683cf05142854001841e017c0008145032a23dc2fd85f10332065c5178a5f14ce290419b85b703ce162c185815b0d921dec3c3881702ea159407a80f90922299437687210a35083e0008145170e2e5c0cc83770bfa17dc1be8b2f041e07cc1bd8433167e29821bdc195028a00041be8377041e2e5c5c38b2f03e6066452f8a6703ce1b24520830b0b1623dc2db8197145e0dec1f3856710361e140ac80c5018e032452e8a63233a0a0a0f3c19906ee17dc3898b9d0d9e29a2000c14500021ddc5c9807d87ee0fca000c195028a2e5c5c38199000207a40f881f317022cbc039c01700ed00060a28b8716c606540a28b97170e23dc0cc837706fa0004107805f22062e340398b1d00fa16dc5de83e701022b7c52d8b91248e1f743d5882b03ce18a43138baf21f61d7440d407d828a06540398b1d172e06641be83770002083c8818b8d00be2e1c2fd85fd00aa2d4c52d8b9114de0f949238aeb0fba20ac31486270b2e47841858b1280e70df41bb8001041e082c03e80730332065c0eb80408327477c0524001828a2e1c5cc81990326065402f910300ee00340008a43177b01545a94001971a17ec2fe8a6f07ca000256fc19903262b7a5d7c5890d9e159a5d4c1d7035d01f60a28b8700fa2e660278b2e80fb06640ca837706fa01f25c1c6b50c252de635a861496eb0afc42e4b6380ba2e4a498c2c70a6e429a47bc93111ee05143908b990c0e2e0a498c6ed11ef064c0a28b9d11ee17dc1bb8713032624bc498860291ef23dc48a89130c0523de0c986cf11ed2b7e1098094828b2b7c0c98145029e05240ca88dd11b6180a56fc145032606545b1814715bd2da638e914110f92d8e0a68144969f170c8f54929a2721aca0a2c145138e272430148f7924e24a43014145828a065447b88f50c052d26410881109e52d1e39a82c70a6e473c3584b458e8e1f425a1c0f7057245640bc4b3f97262cbc1ff8b969677166c8804b378b3e05aa599c3b1076a0edc271926a96572cac6d384ad1e1d2cae25584af1b392ca62e28518964f0b4c07185450279) (ReplayFast.packedGroup 6 0x95c65487bb208a12642a783f30dca1bb4039832120c51b5e13193b705be1bb4373854f0dde201a24ac5cd0d51114622c86d68407080c22880591f511146248845109291b5e24c854f07e9125602c8f9e88a70bbc7cf420385e6157c22984950db21ad4179855f040643c4401880904b2217c3de813f04ae1bbc144921b0dad1b6625386d8892b2194248849509563d9414b90f309c644bc0298d68892b0bcc2af820300a620243de8257052e3d9469e845f225e0ec427183b7092934fe1db926a90cb0bcc80484ab040620243de8257052e3d5a229c2f30abe03d4248838b08a611441c38603050e271c35a86d9214e13342cc8b290af61724351445390ca0dec2294cbb870e180a229c49108a632ec0298d4e99770bcc101805310121ef412b82971a62440c69f4865870e0bcc2af800910ca32ec7258203209a4aba725c0f51006202442f87bd04ae0a5c72592911eb932ee9ac82f3040643c440482590f7a49dc12b8297009a32ea432c2f310ca0a5c12b87bb208a080c9acc4ab1eb5114e22990b526b1353e2558d4e90cb3b848818f5c8db34d2c99782590dde095443286d8a7830e1c00553358d6a4d2c35386a305924cd29dfc6fd0c714ef602d8f34a777016479953b980b23e529d9c1a50dde4eca9dbd3032061472e0f491caa76b120c1c053b383d218e2900d2010d65456e275829b258a05440a6915b22fd4b1627592c509354ec609a8380a75f181c80540d1831a063c06853ad8c1239fa9d5c5390d4d4ea67ca93a580a2332287cc18b031e03fa867c55b27492d1e3038f9c89cf12b413290cf21f244f427387bb0f661d8c3f0882501ae03541c986730b2a11bc5a353a780ba39fa981d3030f754e969189188a747014c6a953a180b63ea203ec7e3101201f29cfc6091e5d4e7643486faa737116486e539982fa025a997c6b50cfd3d6e02c8f9a9c973d6c72548618f72218412a932f0db129c614d8a70a72f196c319539588b2026a9c9c05d1d714e4602a8d24a71f15747d450a78b32429a9c6c55f2019429e85384d8a6d31bf4319535f80b24d7a5e2cf7d178a41a2599cb3308be4da29c5c65b0c2d1b6e43286daa7130154694476b89da1daa97fc2cb05551dae3b5904525fd48ce9198638a6df1a1434091df26dd4e1e02d8eeca70b1b943759383869a0bf286ec4ad07e20fd41fb854f21b94e0637e8684a6ff48a40c0844f0769437686e8aa0a6fb046c080537b80ba014465a537980b63a629bbc29726eb098412987bd26514b8e9718252a6e74b8c06a51ad80ae46b29b8c80f09e9440e25591029a97014c6a54f698aba3da29b7c54309b14db612392988c4f189c0d050a5a14a1aba9b5c0551acd4da602b8d42a6cf386414d8f3ca6cb095412982f31c620a5c79f536385364cca9b0ce9100ae347a9afc05d1d994d7614b829b1edd4d6e35a934b0d02168c26c51cda39a4b429acc45307694bfe97f9160a34f153c8d340ed82da03b29abd35300b64cda9aac0591e754d4e79a80591cfd43e625690f8a6a341549a7c1790e971d2c4404b33895a2cca9a6c54f07ee0fba986d30d1a4d4d2e35a8682a693015469353478c0e3f5a9a2c4d30d09114622890b507694d0e35a86a2a1f3099487c4adf8d6a06cc3418adf0d014d0634186810dfe136299fcecb0c0e39fa99ec0591e694cee02d80591f4d4ce61788e88a66f017473b533586a60aa2004c0070012180a999ce07052e3a1a997c6ef265d4cc617782f31ded4cbe12c8684a65b099478a532b8a2a44ba994c4ad2319430605983028857016473443c58d6243041e24423884610aa993c4b11b854c9608d80d4a647016c02c8fa4a64341a4228804907e94c7e271931d88a20ed298dc45d08960e0298cc45f1a754c5e1b6820aa62b0e04989c50f2623116c1da530fa1ea20c25abcb5720d14c3602a8e909eb70a5c7ad530b809e326a8e4d1c907294c260538078a5474a6c2b9856d25454c1e74f80591ef54c1602e8e8ea4f301746df50f9a1f20e543f187650f7a49e294dc3f525360fca82dc2250c91296e52d905aa31b20243f1918ca6071f84822807d872a01f424c530185e63e7a97fc14d09354bf61e984fd0765416e934845320b54bee2bc86eca5f312bc24c52f79dfa016c73252f58696060a8f4c4eb23d14bce8ad8256819f06340c780cea5e31eac8718124a5df1d143d552ed80b639ba975c80d09654ba62ea8182a5cf09b47f152e589564992971c75f0f6544460209111008d4b5625692d4a5c312b42558df4a06b40d412a52df84c2322a96ec4af24c94b6e0e687a9107d4b6613182611b8d4b5e79c81f919694b562558dc6a3f712b48fd52d380b23642968c26103454b3e1308dc4a59b3e4c75b82ef1f85456e8ad87b4a597029c03b52c986162172963c5012441482608c80d48f2f12ac90446278f2e189a962c801208241d4961c14b02054b0685686a2a57f12b413090c4a57b099406a48658f7a219291cc3bb24714aee1dd84ab241d4ae61dd84ad241f483c1c952b78962408a931c26d096203549318394a56b04dc02052b380b23b428e4d1c90fb94ac61208302a55f12ac2568de2a55b0d540c152ab848e082a09bc1370272152402252a98a721362953c5eb0be61462952c07700f616a40b5442b88560e028d9c5c7236546368c68392a547447c1c084438886)))) (q (q (ReplayFast.packedGroup 6 0x210c424831b0e56411441587bd0dce126431290310d9e3cfa3f2cf2f03363b7400190871e622d0c30287e514c23cf479d89d704c60e941d3899513e628045a88b57872a43143ef81bf105a478c30c4b518b9a3cec00190871e622ecc797819b1dba001c1fb8b511e721e5c1fd8f371e6a128c27c8569088a0e025a8c65b0c2e1cf431b4b439e660ec45d9906926322c8e02b8f3494e33cbc0cd8edd04c612ac3cb918d21be17ec79c874307ee4eca530c7cf03363b7400184a7210e3cc479780070c0a3cf43f28f3b04c612ac79b84a30a1a13e428288510c26185c355869b037e068c3cc87b9105a095433882df0dde1b9c432d3651ced214679d8bb3000e196c3308f39213a0e0479f92350ad2467c3788f3507f627ba3f2c6051e7a066c76e8bb31e5e4cbc5c1934b0d6a0c9c33182590c3206fc16881a306061e6439687b921861a923e7c003094e421c7988bb3000e12841d98f371e6612ac25686051e7636ac79e932f266a2e0c9a586b5064e198c13b86a7054e0c0a3bcc41707351db625593268db307e40d244e785e23102228c21118890dee0048387209904061bd8101000632ea080c60902010eae19e8b4285c316ec42842b1a5fa139a0f3c73703cd083e39b820e85271cc45ea41c98e662ef20e3c46b14c10406990810100e639a20cbc1c9038e41ca080c101032e0a4a0d5c54921d5065e14b81c5248e098412c8a5b032e01540d5918d094e1b620cbc009052e0714923826104b241a40cb8b66852701cc149939100e63a3a149c009052e04040e2924704c600841c3807301ea116400583f507e2153c14981ab101201f424d84e309da0eaa149c0f51f360a4c27184ed1f3a114435a906d0d4e18642c082cb20f506ae3a187bd22be078c12b410385a60a02080c101020606ac432805516ad06ae69a80551dd5040608182b1020206ac02a8b5883572ecc8344101a63e1db414b82e1094e12b4080829703561de412c90f703d20654834477980aa1b665a890688203002462e829700e61b6440487e30936153c1f983f707220edc1d983f5089e0fcc3bc825904a61ed43d990750f2604040d18119037e1864023853d17f62c8c94d47799d2e2e1c64a86830d7e447a36cc6d916ce41a23b6c05f035706ac83446d9852e1db43de81011ad2094a228cf9b266a3e72158c07327223a3a081c0f514b6040c27184ed05623c5c9338451094e12ac99a8f1488a30fdc1ca87df100a1142158ca5b056201cc73e42b198ba13b42718a5b00e603d4158807d0757129c75f93351d810ac662e829714b601cc3de82571d1e0bc475f8ec10db23b0a081c009070e002c52d80731cd2296c0398e7d14b601cc07a8491052e317475f810305610b8603e926b21be1db43de846f0202094c15f82610ef10a4e52d8eeb1e6631747cd8a5b1e660a5c07a849105260ac628e82b085273ccc081c29708b20fd41f8854f07ee126c86f8809094e1ef4081428d863a0bf20a8c6fd0dc9039e0cd80e6829b181479e4073829a01cc304915b1a790536039805b029a4cf4039814d14e213ac1d0838b00b2054462583bb257236ac90784a72696096413e8edd051a1f9440487e30756126c1c8843926990a3635a876d0e861ef40d18b5d037e0a245bc86190d4e122429d83e482a301cc5388059029a013465a80531a762ec45da838709d6002401090bd03363b740a884a72696096414688090936153c219428d8eda1d0c3de81a3034a2d7412a8231051a0a4c17087ce82a3029c00684eb24ca437c93587ff07ee0edc3c9912d238601120a6c4eb052e4b140a8814d25e529c603984eb174629c497292bb00b220044048d4f189535a612c811901dd2e8e039805b09d62e8c99192e500b220044048f351a9f41d43de829716b92e8e1c3804d14e213ac00492e523d2016440087ff10120fdc02990750f261ef45ae8297196a34ec89690bd03d2066c8a98edc96bb4b0c12b4a718c124d524d8c29721e51dae2ae902080e701cc4d88ba30ed62d7453882ef277929c63b58a710aba4cf25aec76b00a6296c5accb5920d11fb602c8f3e8ed713b43b587bb22fe2d740a887ec974703d41568d3d2676016414b838501ea180c52d937f1aa205cc48849b180e603d415684910a3a2e8c276829b136226bc3014d3d80b23cf262ec4ab2606137a5d1c0591f392d760a5916084070e148774103a2d24d2a039c05b040601cc0818b5c89cf460498a41039746124427393230206463499484a726960164776827d1b81139e1c2868900b2139a5e9c1d7002206c2273c0091e6a3bb414b84e7209a37025d1c49125fa2e8c8c684a709564c8c9a5932f04b21bfc02c8f3517a60a5c12987b30f26014c0d18d49038a4c6c1088c5c97471ef4081932309be40c41778f348207016402987bd0eda4bf41c58f3517a6352414b825704a6052c12c810326b64d2c27184d326360ed25aec20300e64ee2594c4ab04c619cc24b913304a51b6635a922080e71b640394865974641a236cca5b25fa1b62401c0531a751b66029805916ba4a8c0268c7080e703d424880730d6a1c8491086a50b021b6429c8b290a3211541fa46d98d6a1c8435282892442138c9a5932f04b20c9c164825320c22f2c8d387ba8daf094c87b87bb03d21f8491940738e420e1c301819b1eb612ac7ad86d71dc23bac14b82ef009a) (ReplayFast.packedGroup 6 0x211c7989087073616842538199005a066c76e8f3b1e5e098c5d980070766265c7998b43096e3cdc27584e91c323cf4530828904a61ecc3c988250ce61aac30c86a3037e42b496884cb1b5512de25284b70b8e0e02423c199005a066c76e8f3b1e5e098c5d980070006211c4ca88490766265c7998b4314e23cdc25285c70b320e042a288bf008e06fc923828901f6298470c4a7190920ecc79981991e5e066c76e8f3b04c6265c42389950716000c24884eb09ba386486681290512011c0df924690933cbc0cd8edd1e76098c0cc8847132a0e2c271853910923cdc26b8797092e168c2d08f390ffe472c31c48499e5e066c76e8f3b04c606644238995000612744248047037e068c862879907ee20b41f986731e6a1aac1fd86130cb63ce2424cf2f03363b7479d8263132a14e41c58007000604644248dab09c203542d2919f23be498c3b08f350f320ff4428c1a520a632d2424c539005a3cbc0cd8edd1e76098c5d984c102520e0428282ad26ce262a423cf2f03363b7479d82630332263c0168bb3000e000c25384ab09620e3479b8dab1322128425180ef233e17149d84199805a066c5d98003050a066479983b3076217343388f31108e2d6407187e4908f066c0018bb3005a066479983b3076217343388f3109c62d5c14083751e7641ec30c853d0d8e14245388f368333066c5ab828106ea0a1476e8f3b1e5e098c003800310a241ec30c86ab03323cc484384a701c613143398f37108e212482287bd24ca125c1298e1909c6487a0cccb5710a2066c140837520f618643558edd18960c941428f3b1e5e098c00380030776066407584a725420e4a5abc2d105aa18620ccc19b050a3cec00382d301c60a044eb8375095641ec79b8619094214f43639217033121460cd82851dba3cec7978263000e2d5c798885116b3066c1428f2f1dba3cec13180070006011c0df873d03b60a04192832701d6129c86283f700fe18e465a84051e712d5e001882f87360fdc417485185a604a409a80e316ae1e4c41281a3037e186430b86ab0d8e19cc2558f370942128c282885096af3cbc70c802d03363b7479d82631766001c3d987ff25ca3cdc251909d10c92d4631c8f389687263c4c983a3132d298608a81170a8a210e2ea83808ce3421c1cd8539249907de0fc895a805b00b479e81f7079e18963028f3283ef00b42fc866122e5018600183f707363cc41f88624805b000c0fb83f700c200b4309839b08fe199479883f11e7218961fd8f34805b018479d81f707ee066c76e8f2f04c6001c00183b708fa12241eb83e107e218547988c4b1e6a06fc1fd81a321623ce43ca84a7096218dc3a78dab0e7a00b2030c1f707ee066c76e8f3b1e5e098c355806108fa12241eb83f11e623cd41fd8f390c6e18cc0f486ef034a144e8c3867080c31af40fb83f700060e6c798806107e23cd41fd83fd1e7232d433286370c2e123c12380b520f501860cd8edd000607dc1fb839b1e621af43558f3b1e5e098c240847f0c2e06fc03081a3131e1e641c6921883ef3cec0fb86bd0c4a3ccc1e783b108f611fc28946259e7607dc35e8f2f03363b7413186610a26120c243847b0c2e01844c789930746265c34d864480c3066c76e80030e7a0a04192832700ee18d465a8f3903f22384030888e8a273cbc0cd8edd1e76098c4c889eb05020c8c193863712ba27bc30f8f3883ef066c76e8f2f04c619843098615076e0f5c0df90c91e61046e41786051e7a2ecc0cd86b50236129c9a5932f03ee144c312838108fa12241f086150c920b44415c23f03b918963028f3d0236129c9a582590d6a20bc1db8f2f07b614ec79886a707220a248984513800e169c2ce86ff094627a41f98f3f1e6e156c79a41f78e561a8c35285cd0a260b24312411b8c0a3cf435a882f1766210c0fb83db07ae046c26a90d326964cbc13b85a707021cac35186a50b9a144c312d09b0c99046e1eb83df07b61ad45d9819b1b56046c9a5932f13ce0c9c2d3827f07020b241c7c72b0d49046e6258bb3072e2c0c4c8872b164e1a8c4648513023638620fbc8430c0a3cf435a882f076e0e845d88bb51e5e066c76e8f31072a43141c787dd0fc606fc118882b0eca1ef430a8a6f0c9e198479c862503ee1bbc33f854107ca00845308dab01aa095412982b92409298641786051e7a1ad40cd8edd072a1f744158843218a06fc30a864f14de3ce431286ef0cfe15043308bb3098e134c79b838121be1cac81e48438c0a3cf435a882f076e2ecc797819b1dba0964130934b027e36ac2a085a3098e135479b8f3124d648dc271854f0d4648843958f3f0702156c5718f34905f181479e8f2f03363b7453088431706193c32d8f3916860964130813f1b561bbc00e86251e62462c4174b438c0a3cf442186b50c3206fc5c1866114c21f945d98f2f03363b748628f3116061cac3528289248d210e53087e517663cbc0cd8edd00063cec1318b571e620e6c42185a1131e0e941d38993244e265a421c00303363b745308f3b1e5e098c5ab8f3107361f943028f3d17660a1407184cb098a134479b884305a20a041ba832706360774021848707021cac3738f3f21e239da421cf2f03360a143f28edd14c23cec1318b571e62131479b84d10996181479e8bb30c32185c35586bd0c9e196c330867305023ce48c28381108e)) (q (ReplayFast.packedGroup 6 0x2d4414389c696a33cbc1798e76964f16842d480070782129479b88471e621f3c50184ad0b4e286c47a802d0cce214c02681c88f9f20bc79a83c10b42211c798802d0b4e1a1412c8f2f000e129479b83f70ab63cfc88082df04aa1eec3f08391072a0edc3e7482f8b4217cc2f580070782129479b8bb303363b7420c911f105d0f060168bb31e5e066c76e83c10bd617cc2d085a70d0a09640cc8f350832447c79c8cb5041a07e40d2896512d61e643a191648783138c1fb802d1e5e066c76e83c10fc63cdc5a882611b56007479883f7164d2d4679783f707821f8c79b84e3005a000c5a88f31003a421c6d584a7092e1ffc404875f0f7a035c12a82df1cee0bcc0a48f3f233a26625a8c3f707821f8c79b84e3164f437c530c4a70fc91f8e0168f2f03363b7400380030946441c25384c31b563cc41308395218a1f8c0df876501aa04640238c4b0052263c262c67b0c3110560a68f3287832ecc5c483f5077f3cd40ccc05b1ced00b65d98f2f03363b740018f3b03320efc27184151e62131479b83c1073e00b481887bb208a298479a90b91ced2986920841317120fd2016ca6117660efc0cc8003082a3cc41e0839f248214ec0168f2f03363b7479d826305be2c9c4cc8b5114361bac3348f3f14321b3416a8a1d0d361b1a5a8c5a7064e0e043888b298b9e1bb2593c2df17660efc0cc8003082a3cc41e0839f2482131479b853b005a2c9c2d383811712173c1fa86ed1e6a156c79f4b2797660efc0cc8003082a3cc41e0839f24821d0c16f84c51e6e14ec01686eb1e7e1b442ad8a291e6a173c20983808e870b7c377874294c32ecc1df81990006105479883c1073e490479784c51e6e138c79d819b1dba125c2fd8a0310121bbc3de903105be1d0e36786eb1e7d0f062628f37082a3cc41df84e30332129c1cb849707821ffa262c4151e620efc0cc8f2f03363b7479d82631766001c0018739072e127425e84c507e62e241428f35132626641f489908e730e7c92084a2882b06641df853b09c60edc0168f3b17663cbc0cd80070006105479b8739094e12c42518dab0b8a490484e83811e7e167c2ce80eb01e239dc14382d305e60a044e783230de22d4239cc19b1dba3cbc79d8199076e0efc27184151e6e098c1c987e30fbe1d0c3de882d034a19d45309031077e1bbc39c4a618dde07a41df81991766001c251924113ce18e43118f388e730b7c797849d0dd62d6220ac4ab24d50efe0cc83b703363b7479d8f2f04c60efc79884151e6e12ac93583930fc61f7c3de8805105a1ce43394415833610541428edd077e3cc40cc83b7005a3cec79782631766001c25084a5098212ec25380e3070242741c985cb0fc6044c73b87bd26c910560cd8edd077e3cc40cc83b7005a3cec79782631766001c4cb8415094e15041c987e30fbe1ef4402882d0ce61aac39c8f37094a16641c085c913421a8c3458f3c8e73066c76e8f2f04c62ca412986911e791056797819b1dba098c00384a1132a12ac79b43bf9e5e066c76e8f3b04c6001c1df84a11e6e10541428dab095e265220ac3bf0e723cbc0038199005a066c76e8f3b04c6000c20a899701e203bc2a487c9076a264c1d48f32882b0efc39c8847000e128479b819b082a0a0416482d505a6298408a86a71c3213b479e441580060e7c0cc802d17663cbc0cd8edd000e0c8c1928327063603ac2a483810b921b9c79f857f1cee105420b82f31e7232d40fc89588e73001c2508f371e5e066c76e8f3b04c61ce4593899910ca0a04193831b0dd6271c5acce7705e63cfa432cf2f000e0b2416a82d3022a21944d94b2789262c9a39ccf2f03363b7479d8263000e265439c828105920b54169811510ca26b239cc32506361ce473b4b279e5e066c76e8f3b04c6265c5308281064a0c6c47989c514e3052473b4a619e5e001c16482d505a626bc08a88658d4e4d9a424ccb503363b7479c820d03f2258a423c00709423cdc001839f03363b748468ac9084a20be65a820d1e7207e44b289610926258a1dfcf2f03363b7479d826300060efc84684d1097a477c1428f371e6a266425bc55d1ced0efe0cc8541005a2ecc1c083df03320e5c797819b1dba3cec13183c10f660efc14484b726ce1aa43918864896f001c08b81150baa172c593899307ea26644c883e91e690f06253819b1dba3cec797826300061e4c41281a50cea07a437786391e72188c0fc8991196a0a14072807e877f3cbc0cd914b1db90666016819b1dba3cec79782631766001c0018199131e211c62583bf0766265c7998b4307763cc4843839b094e168425b8f3709d613a470c8f3d078242b435486a305121aac89b43c18006421c003819b0a8a150c8fc81150c26093416581dc877f06640168f2f03363b7479d82631766001c001882f1e660ec42e686711e620efc4ca84ab09623cdc6d584a309ee1f2407843bf908e312c797819b1dba3cec1318199131e000c5d9802d105e3ccc1d885cd0ce23cc41e083bf176a14e41c085a50b4616848ef859911ca267c4c88f3513320c641fe8cb510ee45f403c808f121920be0cd8edd108e312c7978f3b04c606644c78003077620bc7984847833200b4797819b1dba3cec1318bb30006211c79890870736168442486710b9e17342e885c50762264c1fa8f331e6a10ec69d8645012e196c81548498006) (q (ReplayFast.packedGroup 6 0x16740788bb3163e066479a85750ae63cdc1c085ef07821244562857887d70f042a7802d1766129c2cc84d5098e13347988f37093248dc3ff83f7205e0e4c1db83eb1e721bf431c8633096e3cd41fe8cb5040e15e41e08f2f000e17142e485cb0dce39dc8308073022e386225bd09f0ae61f3a1f5c3c117660fec0308f350b8e0e0473b844710050f060168bb307820fcc79a83eb096e129c26487431b56134c26a84c7099a3cc479b855b1e7e1b4c12c86810dfa3ce41fd90df13da046c271868f1e660ed479e8ae925811b4e1e083f31e6a132401684b70e8636ac2638f370ab63cfc797819b1dba0fac36986810dd6039416f882f14691b4e1e083f31e6a132401684b70e8636ac2638f370ab63cfc26a8f310cfa1bf436989908e873cbc0cd8edd04c21d0c79f879d0ec61eec3ed8a750dd91f6e3ce87610f321d0c79f819b1dba3cbc13084c9096e0f041f98f35005a2ecc00187db05be467457089911e720fa41fd8993034a3cc42e9862107362c0c244899a8fb71e743b187bb03363b743ed8f2e8f3b066c76e8f2f04c212dc25380d70f3a40d401684b703363b74797826102a60f043f1867d10a30694417c19b1dba000c0f4807f0c724b5a3f1c7431e7e066c76e8f2f04c20fac1e083f31e6a00b4001868113221bf479c83ff10a11e7653884c88e87066c76e8f2f04c21d0c3dc8b5104a91d0e0cd8edd096e00b41e083f31e6a13242ad8f3709863cc479784a707d61e643ef92d1072606fc1db8618899312dc253802d1e5e066c76e84c91b5609843a18f3f0f3a3cc42618f3716a2411a3cec7431e7e00b425b819b1dba3cbc2648dab04c2266433e83c113d20fcc79a83fb1e7218e41918ae706d60bfc5a889c68e8700b425b819b1dba3cbc2648dab04c2266433e83c113d2129c1f98f351766000c8ce86e505be0c6c823827f1e6e0b4c43282d1097e130c25c88d10b9e49cc4a48f310702312c1fd80291e72276c244863289930f044f484b7094e0fcc79a802d09aa131c7988f3707f6126479c87ff205e0e4c1db83eb0bed12de1e083f31e6a001c2518f37005a0fac33f8003073e3cc425b83fb1e721bf479f855b16b112de1e08007094612dc79b43eb878200b4797800307d60edc264839f1e6220bc12c86790fc627a44f783910e861e723f1c82f005a19e400183c109920e7c79883eb07e61f8c79a4a6182c216b2417c0070992128c79b800307820e7c79883f31e6a00b47978685105e0fec79c86fd1e7e156c73b8287177920be00384c909463cdc1e084b787e63cd425b89e889930f041f98f35005a3cbc0cd8edd0cf613244f4899104c236ac26384b71e6d1326016867b0cee0fac1e083f31e6a13246d584d51e621f8e1fd8f390c1618ca264c4a707820fcc79a802d17663cbc0cd8edd000e09844cc899f07d21d0c4c984c91e6e156c2ae82550f761ecc3b1879301ae2e640d244c9894a12fc5c443eb87820fcc79a802d17663cbc0cd8edd000e000c1cd8f3107d614f42648f370946441c3f184bf0cee19ec6d583fb04c23ce44cc863307d2264c2e687cf88fe0e02264c3eb09c6132453084968da70fec79c44c98ffe40bc3f283c107e63cd4369855b1e7e132424883eb0a7a000c1cd8f31005a129c33b91890dca3ce4893929d0c651b4e79783eb09c6066c76e800307820e6c79883f31e6a00b4333849b13d2276c3ff838d07fa0fec3c98a03196a3ce433b867b0c72286c4cc81e904c206840e481bf11ea01b402288a3004e312a264c6b500590fae01683b31e66181435a8f3c878300b45d9800707ee0f042528f370f9e0fac79e88470da63cd42648bd517460e04574882e97ab1b4c79a83c1000e129479b83eb108e3cbc08b8113059a0aac1a983470dda39dc79f855d177b0bcc4e34ba38baa05f41da8d3b1e6610ec27489f48993132401646d38782001c2528f3707d6211c1fb802d0da6132635f8007099204549018b87825e04c4431c61910bf184c126907a8da70fd457187cf17661b4a264c7b7005a3cbc003819b0512094c3dd87e1099219fc34182c9064e09fc155812d06a2044a264c02d094e13245d148498d86152c3f7c11502261b561a882aa8da711541c043eb805a0f049a188490f9e001c1e084a51e6e0fdc5d987170daa2d7479a87211e7e1b4c2ad8863141a1fbc1f58439076a3ccc1d189db0e564ed2369c55b0da51b563908f3f16a21b523dbc02d1e5e066c76e825904c21a0c2668daa8dab0f0401686b70d4e0a2438b88491e5e095c3db885f0e421b5479f4b5d95c642b41fa48498dde212416f86eb16a23cfa593c6810cfe1a9c19282c901ca09fa424c6ef000e0f042528f3710921bac4e38f3f0abe39da424c6ef164e3cfc5ae86ef164e3cfc5c386e5069a1f3c00383c1094a3cdc0168bbd10920aac16482cf0d0121261a6802d000e066c08b81150bae2124340867f06360b4c071827e90933cf45d980030a960b6c1c08483090a121c57486171e6648ec274863500ee21225dec6ef164e2c3479f4ba3872a3cc25c3c6e5069a2d9e18f82fc96bb1b9400383c1094a3cdc39088479c323cbc79e82ad26ce211a593c6c9050d211e27689ae905f046c79947cf800e0f042528f37005a199c2c185a90b42169c4238f31105e1f3c50188f5143612b418c8b270c3610c402f815d0f0621c437b86c916b3) (ReplayFast.packedGroup 6 0xf2435382890dae3ce4030811a87d7046406b85f90bde0f0400e859907d613621e4c11901ae17bc1e0801d0b3212741f592a88347046479880d70bde0f0400e8599094e06640d183bf1e660f245a1849d1e6e4aa484f83eb87d615da1e4c1a3077e3ccc0cc899302323cc406b85f90bde0f045d990910912122c1f889911336224c79a83fb07fa10ec8df43bf829a046479880d7003a129c57485090762138c69f8f368347053406b802d08fa11fc5c1414d9e7a035c0a68ae90c49053608c8f3101ae17e42f783c1003a166425384e3093a145c79b92a921be0fac1fb84430aed046606b85f90bde00740168003098629a408c83c90a2e00b406b800307ae0e6c2428b8282330664797801d005a130c79b84d51b560f042a784a7093220243de825305121ffc3af80d50232001c08a879d108d035e00e84a703320f042a7802d17663cbc003812d01ae17242e5814d1e6213542618dab1e6e12643ff88090ebe1ef406a825302320a2408986a9108d053606b814d0782035c2b783be829b0e2c1e085c70bda00742cc84a71e6e13641f5909f0afd035e1e0801d0b32129c0cc854f005a2ec45da8bb31e5e066c76e8b0307023cc426684b9040236ac79b8f330932411c3ff88090ebe1e4c81787bd01aa035c0d281a30726094c15c830b04620eec902412d8b3214e42e28380803b0f042a78bb3003a04b427185c50cca3cdc24d87ff0f261f3c1c0859d02991f3e1e0854f025a138c3328f3709361ffc3c985c5003a0664016819b1dba1f3c0d181bf0c32185c35a847f0762145a3e7c3c10a9e04b427186651e6e126c3ff902f0f2606645d9819b1dba0edc920847d07ae12241f88f310f9e3cd48948f388ccb0f0409685c5003a2ecc332856907021f9492087d88ccb199473b47cf834a068c0f481bf0c6e490430b46659e6a04b41e085c50a9e00b479786651e7e15f4179859d10c21e640a646658006001c5d9812d0e723cc400e83c1005a42743328f3907f6046c3f2913f1e6519962e286650dfa18d434286332482108c83886168f6f12041d847438cfe0c9c13f47398e72421a0a6c1990782066c76e859f0b362142096c01d03320f042a7802d17663cbc0cd8edd000e128479b8743025a05347998ae907660e043e490910b3a20bc33f90f7034a1e6c822849b005a1ad434c8f3c829b04b43a18007094200741e0802d1766053435a932f0d46167436e8381088a15da096c00709423cdc016812d266a211a096c3b51e661d0c096800709423cdc00e83c10a9e00b45d980030f6e126c2748f3d0f9e42441cf83f11e622a846d5812907ca17d435a932f0aee1b7435147cf800e128479b83b51e660f042a787b7093613a479e812d033200b4001908716863cc41698aa10d6a2e0c30c8dab049a04a483d47b7876a3ccc0cc8f2f10121ef41298289029a00b43cec6b50d4d1d0e797800709423cdc0cc83c10a9e171c2e583b51e661e7479e884709d21d0c08b479d878217249a1802c825b3cbc00384a11e6e06641e0854f025a171c2e485cb076a044c7998e19108e13ac354874389360a2481f46b9890a184a347c47d08fe184a096cbb3003a0f040038003025a03ac2cf838109421f94848847d08630fc42bc412d800e128479b868f025a00741e08bb30336000c6d5827f15ce0da419283270d721d0c2cd90910702421c242848708f63cc431a807721ba10c23a1c003073e20bc79886d3895a258235cc3c1000e17242e58113108e0aa4354468f83320f04016800700061a140778995117e16746d580c911ca1326196816a825b001c2508f37005a04b434186b9059e1b4a096c00705920b543a1401d805a001c0cd84c90cfe0074341832704fe0b24169868f1e6e04b43a1c6a70da70454423412d805a1324341801d033619fc193812d04fd1a3e01684c90d0600740cd867f064e09fc00384a1025b14ec5ab401d8992148c01686671e5e001c062812d094213dc27c84fb0a7e14ec79982ad26ce007446089a5136e3cc416383bb240104b626481990782153c0cd8edd1e6e04b4271853b09361ffc3c9879f034504b679b802d0006001c25b8277099219fc2f685f3078204b435186dd0af504b60038847025a1fba264c02d000e14f435b88490942132225bd13b0d0506660168f2f03363b74003800304b209846d581990f6e133489d41998d1e1b4c0cd8edd1e5e09846d5825907822ecc0038003033242441f8847d07021f248ef80f083331a3c36984b71e62066479f819b1dba3cbc1308dab04b20f040168bb3000e000c73b828705e626f43a1868501e2270c2ce8b1d071a0e0420789be8e871664263857a8d1f066479f83c11e5e17b42e285c70d1e0ed473b82871e660bcc4e289bd07462702369c6d30332066c76e8f2f04c236ac1e0802d0e86166426385768e87066412c83c1005a1a142ce857c8da70f042e285c7076a3ccc2e4802d0c0a4d0c79e468f878217142e383b50bde066c76e84b71e623cbc1308dab0a9e00b41db83e50d1e129c263839324623cda347c19b1dba3cbc1308dab04b200b4003800301de12849a581290993211c79b44b79e5e06640cd8edd04c236ac12c83c1005a2ecc0038003003a1354341868501e20e7c2a38b1d212218ac2e391d6833300b412c819b1dba3cbc1308dab07d61a143418003000e03bc2a587010782))))) (q (q (q (ReplayFast.packedGroup 6 0x2004401c32900da1eec2fa816c900306440c5818f145a00dc54480ff151e077c545834f0fc7090411247bb80da44723bbc167236a003c07743c180de0f021eec0a701660f723b3c3510b96167c0c1911b00f91d8602082cb01b9126e343849f01a628da1eec35102fe061408685ef10350e561658a6e8723464c43641d1871a1ec208dc48d023504ce0c8818b0b52167c5288a57071a124c5f240e7a20a0b340b485f30b3e04e4082849e81a7034c5f28b6f09622fb2069c0d316d612bc5f340d3895612b45b840d1833a1e72067c88b0015030e082800a806f06440c580c317ae033c5bb8037094e00240688129020e2d942568bc90706004c843803b1112002a068c009031e062c073800f01a222c4459800a81a30a2406980e7006e129c004800f01de2f0c12c82530f761f8413e8ba104f60b24075818906a2037418180d11792491c0df804700820edc099824f07222ce41fb84050c6e2f62068c00f01d603441cf40e781862f5c0678b77006e129c004818f031a06245b284ad1792004c843839f07ba039c08780d11506124c54285cb212103460c781910b5246dc037888301a20102073c18f031a06440c58a79145a16a40378b05007a21240d78a89150e2a340ce8ba081a3063c0c881d0806f00dc5ee8607176101f6086800a806f01f406980cf16ee062414482a5054e2f0c5d880d116ca02fc09480e7006e04ce059813304f60c0a01bc18f0322220c02180370081039e0c48bb101a22d94094818f031a064459c80e704f60c0c0258b5b015a28dc0728a2a81cf062405f812901d2039c181832d027d039e05f81291672063c0c880e70496220c0e8c043006f221401b40e7808202b40258b5a81bb0ca4181824501cd034606e8ba101a2063c0c6818903221d8c3dd825304b218240d881b3179a07440fe81fb0eee46c401e886481bb098497180d080fb033c0618bd70042000c0028013001a200c5e48b3901a21d843b287df072a0ff403e8bd081a7033c0618bd7031e0a240108bdb01a6000c00288030fc62f0a069cbdb01862f5c06984a70956458c5e440d397b6033c5bb818f03160a245e180d316ca02fc09480dd04c62e8424d88b32099126e0678b7705122f6c5e180d316ca04a405f80dd04b203a41318ba114ee06241a8849b008207443b3449b81d2062424d876786060ca40d9449b848e092c0d64133a3fa430206ec0cf16ee0a245ed8bc301862f5c0698b650252094c3dd9045093202fc0c7818d026622bc07480eb115a037212bd25f0c9904ce1448bc304a61ecc41280ff0a9e2f6c5c2855d0abe2f445ef86eb0dde16ac196919b02da1c541f98429179103fe18f906081a7063c0c6913d04ca1eec3b180d281cf091c02040cf81862f5c14480cf16ca43e43b3875f01a2129c256915d1791033e00482891762033c5ed8bc321f241d43da825309be096407340cf851243e483a87b5019e09641298bc2819f030c5eb800f1786033c07884d5179201cc5c240cf8512030c5eb90f920ea20040c781890316033c07f84a709a61334070849724ca138c5e6820315d20ed442188b081ff0a2487c90750f6a095c16f80f50b0204cc5c282f317962f7a067c00f0a9e126424d84a709c613ac0778bcd026a2ba43e483b481872f0c43080cf018603fc5b280c1001e28fc5d0826317b6131c84982ad0a121da251fc86117a503fe13080e797a62e82061c0cf17860e2406180ff16ca09840738ba081ff030c067886117860e24007812901de131c5ed8263209a2e82067c2891786033c5b288610712063c07f8b77025222fc87f486197860a2412c8861019e2d92432c03f1455033e97180ce90c309645e18389031e06341448021018a219443080e5115a03fc401486185122f0c43282c904b2218407f8b7690c3003c0c7818b242e218436a88b090c3030443040ff831e062c07f486584b2063c0c5812901fe2dda430c389001521460c7818b15362a32424c32502dd211e25f84a2905f063c0c68191031629e40178a3e90072d945bb90ff16411fbe41c881c832b06541c0911f25151f9616492828fc712bc132937322791da626384a309424d2c2e284b70a3d03fe129876901fd1f7607480ef0b4a05b23edcac715811f6607181388f9f34a46b385611add1ec63d887cf0aba157c7fc47cf9ffe15847f847b19d6e3abc2ad8eac8f3b1e7473a8e6d0ab639aa3cecf210ac2157c78c46d78dae3dc474085611ec11b5e36b855f0ab639fa36bcf691d1100b68ef802c8ccb166c1f6857c8c4b39bc3788e708aef15dc7a78f53095e36ba2bbc577232e36ca2bbc4b1095a3db2221c51d0a3614ec1d84439812a4ba404c43bf860e0efa1f5c5ab02d90f263488e16878316a40b643bf857a1f2a0d1c0df02d506662ea808f030105363d888808237093c05c4119869e090c18140838cb6018631b86330656168c388402d8a72488a00ec02d0782153c00e84a701ae046479881a30cfa018421c847b08fe18cc79c84451e6a46241fd80830fb90186016801d034619f433d814d03363b7406b85f90bde0f045d98f2f02360f241f580610d4e2c9c2639091051236ac417910e8237066c76e81191e62035c2fc85ef003a129c0cc8bb307e2447c20783f7196a3ce41ca81f9216501861df8f33005a00740d1867d0cf605340cd8edd02323cc425381991e5e) (ReplayFast.packedGroup 6 0x63c01a81b081b303641b0802f064a063c0c8803701fe0d440c482c90606126c06e864a81b30c9416480358022003c13f400586c202cc0b3803503c6101c1b080b3005e0d4401b818f03220c7c19682a9021e001444288830ece002c87f80130022446c2d2849f100100162038361016600bc01b818f011a023c0d88003000a004c0088031223600cc2d285a9075e03643b383ef01cd03660c780d90ec22ae201ac40706c202cc0178351006e063c0c8803506ea0c7c520864b017217bc0c24035805e48fc0f1840706c202cc1a88037031e062458f8777060617940098011001e47fc92785a50b56127c40080cf049e18ec1b18aa315522adc01a8ab29003063c0c88a3b145e28cc51c8a37147a0d8c24980d30d9e2b845f845e5826606b4120849b847e01020f1c40706c202cc0178037031e06441bc8373059e0b2c58f81e3247e4444009800f23fe17d42d285ab0172126a0f1c77703c5059e0b3800f0fb9078e58f81e3011a023c0c785e5036304cc0d6c1ad0362002a2f2c18f0026004400791ff0066493c2d285ab07de1a1c40085e50ec22b34567838d15a520065588aa515562ad45538aa9155a0fa4336838d1fe91d860c785e503be2af455d838d157d078e0c78191145e078c519464b946228bc0ef8a32880f0d84059802f06a2062419483dd01ba02cc194800f02cd0f761bc8209002229da1b0c361005d0d8e1b18bad03de2d2a1b0c107059a09c61a882a8816700bc1a880b3059a041608382a8816700340178351031e064405980a7110a0104441800b021a060c2ea886b205902ce017810501fe01b4059800d06a200dc0c7817f021a290409981ad07ba06c645b81df117506b645c81df117904ce46188c500150416006802f06a200dc0c7818903221d840208a2f0596297451881df146617fc92f8185049a175432540e7831e2ac45558aaf15522a9c1f483a317d103660c781df159a2a7c5618ad515a2067406c40db8652082206cc3a31755033e1a792b08187121c21740ad848e082201ac61d108500be0c8818b100200d405680cf005e00340538095148e084c11e8329121500be01a80ad019e0b340c8818b02ce05a419485f3148e24144838139005e030a067c18b001e036406f8a4d019e0ca4123806d007206c410440ad806a200401b818f0322062c4598a2d151201b4056832902ce2c7c0b68209018a003c54c85a50b5629dc8268a97153a17fc06d8a8f04e22a3201ac801031e06440c581e9006a0c9407388b1116628b40538167001e40ca073c32501be068c0b385a9225900d6400818f0322062c01a800d014e28b404a80cf059a041406c886b026d00d620382cd006a05a40b6812906d20aa2067c191031622240674035880e00dc2d285a9006a03640b181ad06c100d62d485a50be6101c16680370322062c88280e7027204140d688891116294c52a800b002600d40998a4e835b07a40c5802f007200ec0d683990bca1784401838d1236247400548039246248400545e1922e24640054407900200dc0c78191031628b454680ad01fe2a3c0ef8a8b069e496440185e10b4a16a454b84071525178640081910316063c51680ad006e03fc54781df15160d3c92c880306e622cc458816921fe0aa2203c18b031e0cb454e88b31162188c884886710de205c3fa84072236158e004800a880f0fdc0c5818f065a2a7454a85e70bc2177c0b1859f07de2a641f486cf16da158c25684069007062c0c78a95032228b40c483c1163e05b41818a9307de2a642d285ab059e0fa4343885117d517965a081ef174d0d8e0f881f3166109ce436906f04e50d862f285e106c60d840c8818b02ce05b406280df01c216a42d58a4b14a6294452c86230cde4424436906f101a09cc25a819d071a291401f8a4e9003200c400881b007200bc43080df035a036401b818b149a28fc4818865121d28fe0c588031002206c017886101b2293401c80df035a04a41668037001624344808581033a17fc5bf8ba505de2452430c801103600bc40182cd006e062c43080b30bfe28fc524836902d617cc09c8105122a077c526c905120e002a48ac913122a002a524c1e1059a062c4828907001604141544a3f903621840598801005e200c0c5890b06d228fc1128af8947f206c4308801005e02cc4858369059a17fc01b818b044a078c57d490b859a06240c5816b060617cc1a7813912162424061486182ce05a41ba85f50171206e40082cd0322062c430881b220a059c0b48a5506ea0c7c19683250b4a167c5268a591496294c0738a570cde124c3678bf117962fb240dc8610322062c4018a47100200dc00780df01c228fc52e8a4903be293418f816d103616a45284a3f831606445258a47148a06b4432c19d00b22dfa430c1910316222c4448801001a21840c8818b10ca29442d4800d1006291c01b92a524fe0da41ba8a4d03be08945244865801a200c1fb807a903706440c58a5307ee00fc5278399071a2d7c10d8bba9007200416680370322062c19488031112222c40d800d10ca17cc0b080c3027121960c8818b111622240b5886181b2002a421cbbf04362d8240dc1910316059c58f816d018a037c0708a570b56292c5298a5904e2418452642718cde17841b183610bbe1b3c37b886710da205c837827105de2cb40288bae9003063c0c8818b145a)) (q (ReplayFast.packedGroup 6 0x16648ef825903360a54142867b120e12fc200840507fe376c0aa8eac8803066c200829d195510064b5861d12ce25941fd83e919c6257c2ad8400853b332c66b913915ee33e416f86ea852b169403188e10b4625ac18c87330b3225942d0895d000601fc8ef82590bea17ac0cd80c509a60f7426080e3116e0a543cb829d19551e5e4b5861d12ce25941fd83e919ce257c378840199d218f4372429d99ea33846788cd70f2e100429590a8852b066c20283ff1f763c247fa8f8b15ee1bc416f86eb1ff1018e00185a50b4201fc2cc85a323be129c12c85f50bd6160c0cd8295050a03141ee84c101c60a744878063033628b4517ccab00ba328a516c31503e200746658ccd198e331466883fb218a1e5c46481c3038a14ac868429d8c72000c03f829d11da28ae2fd89d5833624740f789ab9f460ff47c7491d9e1a0ff478d429d83360a140628639000601fc12c8315053a17ec03589e9119224747918f1b0aba156c9878158923b01ac18a81ef003a3e8c7c78fab218a15740e181c521be14ac3be45fb99e60174667429d862a06340cd89ef1436235c0358cf3169a339467d8caf19fa336c48583f90aaa17ec828852b103d0a562d185a10c72000c2d2807f0b32477c25382590b06199c26984bf123a0a54182831b22020a744d589ef1436273c0358149193d26ae0cd86fb10e21e0c485806b13d226fc491c79d0d9e24660f78fb4853b066c47a88fd11d21e743678df71f6a34045488ed8852b247433d84d30cce168c2d086390b4a160c0cd827f05660b4416982c9123223f447d88df115a239c39983170df608c40c7886d10e61f543a28b95053a0a547a449198336134c13f82c905a2247425f867b0cce168c2d086390006169403f859923be129c12c8583062a248c37d88710f06242c03589e9123227b2491c9ef129e26e403581b919812476269867b120e168c2d080030b4a01fc0cd890f123a27bc0358923063609fc1b582fc924716642d18a1b0b4227bc25f91df2202273c3d8814907f6326a48ec5a10b461694487831509a612fc33d8667000601fc2cc91df0b06066c31189e913da246418d9101137e1e74367814903f2328248cc19b04fe0dac15982d3119214dc49486c90d9e0bfc4df48f7833623da487c8fd0c4623b2485ccf319f6336c667921302b5241e2fa85eb00061ddc1cf85a70cfd240e1a591a091bb35f46db82971ba9231616286b0814708ec05148bda416193245cc3b515d2171c1c044d98226045c2a284d8817f02fc09481129167406c1318f1a899316ac26448af9116311c6248265182d222e4458c6104da3072445c26304c23082442c3d7073521962e6839b08f619c2428c4a1236612923e4c7070d091cfe1c486028333108439f400f8baa023c2408199030a46bc1b4836b06da0d441a580bb001e43321e8ced505e23a8a007c481017602e405f800f070a41341e8400f890202e405f80bb0252003c07a80c508c60e1c43090ff209a04b407580ef0f761f24140853d0cce21440d6c1ad02661d244e641ad90ca06b40ef874912d10f46094800f017e0f440b080e901d6134c140486591761d244c24861805a0fcc03780ea90a300743048d4700a63a3a3dbc9a91356002a1e8c129001e13fc1c083d10f6e4a02000c0010941210e23e848920b120be4e989d50c05206e562856d07011ce618d83028003000439c40cf8002033a338c0010ce10f7600083dc8237000408d411980020462016c0010059205e0008b5c90070004911412d800204b23f2c0010fc90ac600082b088470004211480180024c6a2bac0010ae91f66000911e8f8b0004912477780022c0a0fdc00103f507f600081fc8ecf00049394761800249023afc00124750dc600083708e9b00048a8473f80024452387c0012139192e00090908bcf00045c443cb80020f2a2f2c0012159177e000873e870300041c0430380020c0a2b1c731067e43a226cc2cd0279132e00993c0893f22540da88908937196c31a444180222ea20cac0150329101e1db85f68093098c9234001809200021f7c26123990dde255928c86df077430b400186ee0dbc17e800087bb132c2688380875f1f1435843658a8644ea1b1c75f26490d862a184a086bf1c3c92e88470e2509c629f85450941078e2a287d883c3092c05e41a7834e1a1208fc18b01ee0ae43a6811e83130bd40b3c2f11cc9046e29c85a3070104361b5836904fd04161a88115030103fe193871081cf0c541858b0a81bb04540c140d98d4e1cba059c2d301be04e203ec6df15ad00de1cd84d8805f00bc75c938d200d00be01790110ac23aea017c55d0ab63b0a002c02f059a00141a88104806b0e8c2204005800a20bc0c6818b11b623742b140338bce0d941af85df16d100c68de871c805f00140c7818d031629e41a8802f02fe0014017818d031e062c53c8031115a22bc03e4031831a063c0c88a2b001a00c4019811b0c2d00be0c6818f000a22b40c88a2b031629e44578037011e2a04017810d021e002c541803314fe0ebc1d18059171d00be0c6818f000a00bc53d81911456062c53c808d14fa078401b402f831a063c0c880051456029c017837307b900be0c6818f000a062c1388a78800b00bc1a880b3000a04340c185eb02da0dcc1544005805e0d44002832503120b2418180d9019e091c01b80ff06c2) (q (ReplayFast.packedGroup 6 0xaec19984930d222fbc87442c5858a1e664b0896912b214bc86d87978d5a1dfa162c2c502921d8e3b181f903de3a523b1cc9f03e23252356c7450c0e1ab2162c315137e27344e1806b0a5e05743bf87810e8a474449e824b049a08fc44b89cb12e611cc31087ee84ef259450c8a0313d223d418a852f00d606340ae877f0f021e0c3a2880d107212d41c689db058a0bfc13b89c6858b1cd4198836d0de6252411882c506cd1bce01f907a84ef0c0c1138277058a2524125824d047e228c50b898108e6188440e42778e6a0d9c35783330d120aac4d940e7800601fc1f9839f000e128c1b5837905660b4416982c904ee0bfc073896511a2280c4f488f5019201ac6438c89034b0fec64140e7800601fc0cd879d0dae039c47088fb11be22b447388e90e6a08c40e28333061224c414f875c81cf000c1cf87b10de602f401081a50eb21d8c4f688c901ce26fc0a4885a8ec701ac1fe8405116e03246f3475992c201ac4f341a5834a1d644e18149193e326c64e90cf19411d660038003019212b4099814919391bce36b819b0f3a000c02086f3111e226c44f8883111a0c5403581c510b91bce001839f0f621b5c0cd879d0802069437989c3119a25140a4802317e91bce06484ad116a0714600462993ce0324464440180ca019c4ae41a5990e32342b08c7881ab066c0d280d50b4e16ac3838798834b0c8c03180070006066c142906b06f20b4c947820881ab0c8c031819b0cfe0b5413f84010a9e0354530829481ab0c8c2f985eb0336035494c8423041103560d2875900c6066c191867f05aa09fc20080c50cce03541b68247048a1bcc31486168de722a43eb878310e206a436486cf05fe225a314c06301aa066c191867f05aa09fc06284010eb2069411e82450c52106c113836d031a001c2a784a30cce1bcc3eb87810f061d1c43881a90d921b3c17f89cb08f21e5c05246f380c6001c2a784a30cce17cc2f585831412288439b84790de6284c32483ad16f2145a314c245047a091c0c680070a9e128c33385830336083430d81c91412288445489870e6e11e43798a130c2e28842f985eb16f246fc28b8089075a27f20d2c7590b5210042a78667064617cc2f5819b0c52186c21180ad04120db411381a48c5316a43ac806303360c8c33f82d50802083494c841b06da08f412288e311be2de4155862911cd1d660cd82490c5e4a62200c4010eb216a42cd88f48eb3066c19180630cfe0b5413f80c50cce03542c1829502c217ec47888ed0c3618cc305875911d510060cd832300c619fc16a827f018a199c06a858302a6100450d8a090b3627bc14a85fb0c3618cc30589e10eb314b41c6883b096a20343f9429583360a54106440182a603542f5819b03921f5c30d8781041a4a643a385fb06da091c11e82490b36228c4c08a1721f602040428185124d035619185830336017c10680ad0412186c1b6822706f2092414086670e0e18cc2d4859b034a100450b8a1b11460c6423c80d50df51006191805f20e2066c056820d0c3608241b68227047a09241bc82810cce1c1c31985a90b3610640d2806311ee000c00380eb233e03140a38853129e28244c38401137218a60da86288de716c4249852525d62082314c007233e0bf459d86d68803261c45485810216041c5098095125e124c0428d28834b23d447e888711f21d6423c862901ab1bcc4374063833616842d180d5034a017c031820d06460a5631982490411069614a8599034a16942d185a123be066c20087630c72199c269867b15ce0c8c1b582b305a20b4c164890711ea23f445688fb0eb214dc1c88628923b008409249078cce160c483891d144a1cd417e89b9129e286c0c68583033644044e781470f3a1b5c185833302b60704833491d8cce17ac2c183190df621b443887450f06056c17e9101028e26cc50c8b950d121a343978a1c920f001c00188d111ae0c6437d88710f06056c0a4879b85fa04ca14ac5a50b42066c30d82950f3317ec106476383360a1407180c50b3206942d285a30b42477c0038003080218e4191906b0e7a0dac15982d505921d8c3cd879911a2235c3eb878310e220c436486cf0fc30bfc099479b943228943eb878310e220c436486cf05fe27323ccc5830a6e1e644a7879b05fa1baa3cdca1b03360bfc4e7879d0dae0c2c0e290d08f3317ac2c183190fae43443bf87830ee621c4091883101ea1b2417f81830f2e26cc07b89268f2f1b240cd86cf0f3a1b5c0e2893c8ec7160c47a88fd115a23ec47387590ec621b437c830d05fa23a23b1c5370be617ac3a28773024603d407d88f30a361a2435847598d921b3c17f88e8880316942d084010bf7000c0cd807926da01fa200d1df0bf50696003819b22f2211c14240d58bea17ac0cd877707ba0a12031c0630b4a23842d0895d00ce223c14a859912ca168c31c800300fe03541fe83e91ea23e3c4af925912a6086c6b0808f120a050c75840d58336477c2d185a10c720a54031895d123a16644b284a704b2160c7b18fd31fe6100c0d2879b0f321d8c3f090450f7220b41c980d5050a406c06284c101c6137c80b88b70ce61d642d8849681ab168c2d0863923be0a547e98f630b4a018c470896b0632129c12c85830cce134c33d86fb1bce25a443680d50a6646643a2926c852b169403188e10b4616844ae800300fe) (ReplayFast.packedGroup 6 0x6340a386eb0dce166c03f863904ee25ac50489ef139e01ac516815d0c421e0c510863f0e42261c15581df04520cd44dc801d167a3314145836684ef000c06a819b00c60a1400380eb05a60a0418d80e7028e1bac2cd807f0fe60c141ba8369018a17d42f5858304ee21c43c187d702b210042f4806b137e226c0a080bd07ca246a2f4c5f50bd625644478141017a24141f2c129030509de06a80e70336018c1428003000e03ac16982810636051c375859b0dce1b243f985f3106206a41f289610cd209dc4b443e58be6188c4f3866913da09de39086c6828f1fcc0a3819b00c60a14001800701d60b4c140831b060a0dd41b480c501ce03542c18277211a2b248698425143625944e38733148e228c032910b14621e0c51e8871147d09de3f9818d028e066c03182850006001c07582d305020c6c182837506d2031407380d50be617ac2c18a33233e166c50d89651406271c3998a4b00be108c03b815d0f0a0f94493814110ba212c312827709561bc475843e58bea17cc2f5858303060614047812902120ed44fb8a0d07ca17a44ed4a4b8e6603142f585830336291c45180650466442c3c188711476292c0a08927030604a408381dd1366252419982b71089292e64c84ab1939291e0c680c50bea17ac2c180bd025200e41548183129226cc493823106660adc0a0836714731e0c0ac4a338fe6066c03182850006001c07582d305020c6c07380d500fe28cc51c8a49148e01ac0fc81f313de3bcc3788ef6948f291c51e4a49939e188c4df4a478336290c522c1f105e23292521ccc505e6325251fc6f1147528f60cd8cb303e2334a51dc6f719a20bc466e4a3994660354073800300fe1fcc0cd8063050a001c07582d305020c141ba80c504b217d42c1895d12d6258430e8967146e05743bf874514720e344ad86f30c1624d44b4852f0cd2474251ccce70de233a251bc95d0336019c20283ff111e02e49338ff91f763e2c89c8f08946703540738639000601fc3f9819b00c60a1400380eb05a60a0418d83750bea28cc4ae896112b228c4033888f017a00ec4ad838d20063e3c1788fbe946703540738639000601fc03187f303360a1400380eb05a60a0418d837506d217cc51989bf138601ac67e8ce519b633043cc84ab0d8e33ec90b82a9191e0a5c4d14a338bea17ac518806500d6226c05e8931025205040c1891a9463340466d82f1199d1fce0a3819b00c60a14001800701d60b4c140831b060a0dd41b480e701aa238447a88fd11e223a42cd908d0e6601fc31c88ed121e28b43f98930945b000c846856b0ada275467e8ce5095633ea498c19b0ec639ba3f9c8ed0006001c07589310d5a23ac3f989d51a020bcc66d4931a0060bcc7df47f387ce23b42c186f311be08c43f988db03160cdc498812900760aa444388e708e601a415b84090fea1f42498c8db0bea17cc05e83e5110e290c034822518ea021447147f38bea17cc2f58183030a04a493483e4828f051c07380d509350e760a4881d09562172162ca091386436c367930e828f001c0cd8063050a000c07582d305020c6c2a780e70dd616b41ba836901aa17ac16287f3028e258450489c302921b3c42541478be60b4c363819b05020c6c073854f0dd6018c00384a301aa051c4b589cf0292217442584930da2284c34d8a28828f17cc16986c703360a0418d80e70a9e1bac0318007094603541ce8959028e066c42586cb0c4a274413b869b0de227142498ece873b001c2a784a30006052440e86cf10ba3a242558eb7073a104c483c609005d1fce003854f0dd6128c00180eb0336238447e88f111d21b3c425814f11b6060c094810903ba23cc46f84931ee23c9c0e28c6a858b001c0cd8063050a000c07582d30502031407382c50fe623ec47e866911e11fce03180e706361e642a786eb000e128c1b480d50bd6052486d877f0e8a1fcc4b58a25141214bc42586d114521cbc344885d0926284c90589b905761ac242ec3d11d25212e0cd8ed91cea07c474d47f383361b3c76c8e751d3607c44b0866912d11e664e789cd0cd2270a162c0070336018c142800301d60b4c140831b0a9e039c37585ad060a0dd41b480d50be617ac16287d90fe620744ac89cf139a270c399852f1096274436587989097153c1fa85f50bd6116431e80b9030a272c44b891308f2019443b481d82923b6c74b82f11d4d1fce2a786eb0336238447e88e90d9e1e668148f2d03f2340a162c0070a9e1bac251800301d6066c3ce8797058a238447e88e90d9e40a40f88fb6858b031400380030286052448a81830212041c16247979d923b442ad8eda858b273c4e689c3138a268c24982bb109509de76b81f11d2d039e03180070006066c19385ab01ce0a14949828081cf16742d383f300c6001c25185ab064e03542fa85830006066c33386790e0e1bfc073827f018a03ac13b82c506da000c03f839f03360a1c3ce86d70f621e643b1879711d21ab40a788eb11b61bcc1a8835511be239c0da88e28f2f0c540a489bf139a270c035852f0f2e05723ccc79911c11ab6478838d11d90b1603180070b3a128c00185a70dfe160c06a83270b56199c33c85f50e0e039c0cd827f018a03ac13b83f305fe1b5c3ce8303044e01fc2f582c511c223ec47888e90ec61cd42978309029e1ab446d8183020e042447388f30d4e)))) (q (q (ReplayFast.packedGroup 6 0xf0c18b821d0b36039c03181470cfe0b542f5858303360f94515819504fe0da451986cf0d9a249c50e833702821cbc0ad869b0d3a1dec50689b30f0e16f407e81749467066c0738063028e19fc16a83e51456065413f836907860c5c10e859b050e17ac2c189c712261b2c2db814313a2056c397877b0d121a6c34e880f138a268c24980fd0a4a13ca0cac00704ee08742cd82870786467c0738063028e19fc16a866701aa17d42f985eb0336031413d81c90c36187c51989c71226050c19a81950f3a07c451bce910ab63a4a519c0030d9e1b3450b8927143a050419a8077049e0c0c1ab863d1302026c4fb81df0116347a515c3e5043a166c0738063028e28cc36786cd14562872519c21d0b360a1c0738063028e271c36589d114574cbc56b43e587860c5c0038277043a166c143919f01ce018c0a3867f05aa199c06a85f30bd6160c0cd81a910ce21c4407878302b6057406280c904fe0da41f289c711a2050409e8927030a28ac516c7f319a528ae00192ca87cb001c0018149028604cc48a8b3f021203d44e285b10926149427886091ee10f0e10e859b04ee051c33380e701aa160c4b588e112ca0c641f283c3050e25640a486cf13b7056c406d0f503510f96073821d0b36051c59d86e506364e0a1e1c3c3050e25621e1c96511c20524367804f1d35087613b80e701aa018c12c85f500060e7c2d6807f0c720f9410e895d12d623844ac83c300ce223c40689db0c3a259c1278a3693b72034491c9231f023ed41798e949247248c7f282f51d49248e17882ef1db120362b6880d123226ac1778eb107fa3b1a48ccfbf07fa3f4a406c40507fe3e2c7dd82ef1d590f0e06a80e7043a25ac13b88e106320f944ac806312c2257431c800300fe051c33f82d50cce17cc2c182e90d921b9c0d4886d10e21f9c3c1815b02ba050436d80c50192241430e88b712ce2cfc09e81090c1618f4010896312b6257c1d183c285d30ba43f9c7f319be0bbc65047f385ea0bc464b42e99486334a10ec3e501aa039c31c800304ee01fc03185ad073e087447e89ef139e01ac17487ad0ada0cd451e87d785ea290a3d6c19b0bd207c466383fb199517a665383fb19550cd60cd876319210ba636d8930843b0f9406a80e70c72000c13b807f028e199c12c858303360c5c2f488ed137e087419a86fb146212cc43982e905e207bc78042e9831a0c5c399819b003a3bc47c081f505d218a63ea81c30516491a19ac21d07ca17a44df827701ce000c06a807f0c72066c19a81f903e63b9c228cef7087b0bcc7314335937e066c51e8a45137e28f40cd8ca3198a0bcc3b1421d87ca17a44df827711da160c03180e7028e199c00180d500fe18e421e83170cfe17cc36481a910ce21c43d68783066a187c4f5845102b605740a080c50c52246c5c8925f134e0204306863f066625044bb823103be0872228c19b080207e40f9889b003a2d4c30480211dd618f422843359262050448d925f01021b6c200889b011a25dc0ef8229066a087236dccdb05de333a2f4c0d501ce18e4001827700fe018c2d6839f0c4617a42b68a2a8bd3160c0a386670c46096403180e704ee000c06a807f0c7216b42a783e5087a1c5c3c285e911d201ac66d86db04a917a649882f305ea3e0221ec3170dce17a431186fb10e21e0c3c2843d11fe27440358a30887b188c18b86cd11d201ac21e815a8f0b12cc680806b11d117a60cd89bf13e21b342598a3d03f207cc77b44b3833628c448c8f2a887b016466743e5850e0c6c06a80e700c609dc2d681470cce1b2437182fd06960f944b588e112da24140d4886710ea2d3a1f2c31b01ce018c13b85ad05fa0d241b6833120c215b43648003000e066c0a3867f05aa09fc07580d50c7201fc1cf85f507ca10f44ea88ed13de269c4bb818d062a20c42008733045221cc44d87d5017a0adc01c8940887b243c0f9806b003a269c0dd897687cb0c6c073806304ee16b417e834b06621b8c2b686c90336051c33f82d504fe031406a8639000601fc3338583075a243c18a815d0ef61e0c43a887107ca06a44f743e58c4628a449785c30e390eb6498805b19e509de0738063028e19fc16a866701aa09642c1819b064a16a42cf827f018a058406f8277053b0bf4143834d0dc909de1f9863900060e7c3758277138e25644df8a491262275467985611a0109de00384a30c72000c1cf827712d617a414e42778c720fcc00384a300060e7c0cd8277053a0f944ea892313d109de18683f3000e128c001839f12ba259445b89610dae1ec43678531071a1bdc4ad886710da1fe440684b30926258c304802f075a257c2d9846707d210f20a3c0e701aa018c12c858303360a140628147064a16a42cf816101be0a0431c836b05660b5416882fd04ee25ac4b288b712c225644b486cf0a620c34312c669125109de37583f3000e128c001839f0336189414e85e904ee0f9443689d50ee6279c4f488c912821b5c3ce8531038a049a2f4c3f3033627bc50d89d503f21e7214ec3f3033628c451e85e913de286c3ce87b107f60a722f4c6230bd11896001839f137e29243cc89d519f909de1f9830904ee0f944ea86f90bd31b3c4f443e587e6066c0fc86230f3a27a213bc309146228ec3788a3c828f066c14280c501ce03540318583000e000c07582d305020da4182831b0fe6) (q (ReplayFast.packedGroup 6 0x1a140a385f304da267c4728939132a19a406484af0962267445f9207167e0b6c8ae86c7242e3ef47fd81f50372443a0fac5f30bd607a40f786390846338a0cac14700c606540fa893911be03344a241f580c6000c00380f10382070c0fa8277133e03345044277831a018c2f985830e660c6437d886710de21cc40788390faa0cc413b8261052226544c580c9117e44141668b9124f618244cb82ab121a03d42de85250d1213d213bc6851fc6196c329899b019a28120fac1c500c6000c00380f10d0a2394478826111163f8c8ae8fc1095a3f748cf9396832b018c001800701e21a140a385f30bd6066c5b88df51baa2dcc06a81c103860714610819511ca23f4478819d04b6442447088730faa0cc410c82e511c623a4532823d063a08242119308832b018c34281c5038607045b98dd51bea2dc42c1819b032a267c504819d04b625ac0fa81590efe1e0c3b9836705860cc4148821905ca235c4dc8987139e0b3411e831d0f8a08220fac2ef139e0c7417e9061069226e40da8986832b016442940d58336253c46f80d503920bbc02f81ef127a24d418e82fd06da08220a3c063028e24e44a788df032a2514066866f03e9065603181471272253c18988df0bea17ac2c191df0b4216644a08949032a1bec438878304ee09847a58f450eee12fc7a08f4707fa15740ad427780c6051c49c819500b203520cac26d032a098c73c414780c6051c13b826d133e23941e184a70b320b9c4cc8a9102920a844c643c38cce031403185f3132a19a4064899d117e2cfc90382db0d8e457490b857685cf018c4cf85a10b32266417383c30b420c7414a805f05410b9e001807f0c7225540f78cc084ef051c13b82e70b4216641f282611cf10f960318583133e23944cc83190df621c43c1815b00be07bc4aa8295063a0f0e375898d0d9e3a22173c0630d0a3a1213bc147018a018c2f985eb04ee098417788e5131a055414382a10d0a26547b98cc308462b242d6856b0aed0a8614380030b421664372834d05fa0c7403f8639198109de06280630b06000c5dc8f4b1e922edc3428681097e477c2d085991e8e3d1431c86330aba092447a8a1b13320c440aa8267018e1bec65b88d110ce21cc03c8b3f240e0b6c3e180f5014e1f1419887d5054208ac4d9821d948226020a3c059028d07d600380030d0a03c46db419580c6001c00181951e9236d413180f10982129c8ef8f6b24263d8a0cac063000e000c13b8639032a36b407891df00b63d120cac1e900c60bbc1318195131a017c073414780c6066c0a381f5043a083413b8295063a0b9c2cc86eb1d1239e4178826313190b9e0318007000603c46c142778cce018c00380030b42467c21280f10aee36b41318994843b018c10e81ef12aa25ac131866f1e9225842d08638843b018c0038003198231f431c85a101e107d6741805f0be617ac001842300fe07a473c819580c6160c131899f11ca0c640ae878310e220c41788a34828f360c0318007000603c42698e8481cf0c7414a40d5929e214c46f406381ce051c10e806316760c6c2cd93830dc9018e1e1821d0b3609dc0738063028e19fc16a80070006066c143819500be0f94399831701aa12cc0fa82e70d9e23d403288a30aae0bcc17a815502823b9c6dd892703f203ac92f8359011e02347c08a470cbe19222abc21d0b36018c1f281f505ce1b3c501827711ea065400383c3233e051c333819b10ba146c30d842510a612b474681ef1ccd146e02f819b0aad0b9e0fa8277043a166c1e18287032a0f9406a84b300be001c8cf80e700c6051c33f85eb0336271c4748065112e0b9c28d84190aaf24c43b181f31cc5146e0cd879d03de28da173c9c700be001c00185610abe05540a1891524be2b5c1ac808d011e1a6c34e818307ea192406e8de502522d4a0fac277043a166c1e18287032a0f9406a84b3000e467c001819b0a3607d44e388e900ca05540a18897122a497c425808f03de0fd43ce41f58b060f0c1f28317028e199c37b8873032a146c39982590336155c00e8bdf1f0e3bdc17381f50c5112ce47f8a1d13a20524367851a81ab0f9410e859b050e035436686cb138d03561e183e5062e1ccc0ca800704ee08742cd8287233e039c03181470cce03542c1800303361bdc433887310ea146c25989c711d201940aa8143112e245442581f303de1e7420c8f2a90973ec46e4855d001e0fd47d444b380be19fc0cd83390aae00745ef8ef703ea07e442587d50966070c31a860d1291212e19c85b50e39155e0cd81ef05de3c1a28dc19b0a350f960ca8277043a166c14383c301ce066c47e89cf143605241f28a290da2146e74d81ef1ce90f960738063141208742cd8a1b000e09dc143919f139e23f40a4885d0926284c1e1819500ca22a402f81470cfe0b542fa85f30bd6066c34d920b0e5e2b5c28d836906da044413f8129017906560038277043a166c14383c3233e039c03181470cfe17cc2f58583032a23f450489cf14360c540a4815b10ba0f943bd855709261b443c38a1314521a6c28d872f15ae03d41988175125d065610e859b050e018c42581951386280c0a486cf07c9212e0038277043a166c14383c3233e17cc2f5819b11d223d436783e5145a108c20d879d109628ae9c78fb090970bbc0f88fe487cb08741e185f30bd6212c2118ca0832b) (ReplayFast.packedGroup 6 0x23f4306860f11f623ac29981468343035403188e5000e000c2d185a705da03c403f88e10c5207bc14387f311d1051e16088290cd60e4206ac06311ca034c2f985eb000e066c06a88fd028e18cc31a85a1233e166c20c8423048a1a1447888f5041219bc18e86eb11d21e5c36782ef1fd1051e03188e501aa23f418988f901a6160c0ca91df0b421664476814711ea11c41ba837320f603cc328883510d21be437d86cf04c623a448c831d03e9065600380030d0a03c42ab414780c6239406a88fd062623e40698583000e000c0a380e901e2134c16b859911ea065414388e90d9e3f941319028832b23b423888fd0d921bac37286f9069a0654437414791f223b4238806311ca035447e831301a6160c2ab86670d0a1a0437d859905b221bc0a386eb0dca0d340cac303047e1fbc47141478b32477c14382a1036d035603188e501a6001c001859d0b46169c25183f311ea03c4478839f0c52035414387b1036e09842568fda81ab000c2d185a7073e018c00380f10b3a23d41f984a311ca06fc0cd870b0e0e18dc0f4824504121ec403c86ad034202744758795007a1d3c01588ae81a7018c0038003033603542ce85a30b4e128c1f980f1073e039c47288f111be23b447a8629033a0af4470832b050e23a436b83070382051c17688f90e6e083c0ca88871072091c3e8820b0e0e034a176c32b033618b4162c249041506562388654828f0b9416240e785da039c1b68375032a0bf40a3477d9bba4b846f741478b3a018c4cc85a3132a000c2d3839f000e03c44c68149028d06562ce80631332168c4ca80030b4e0e7c00380f107e6128c143898d0f6205240ca42ed80c6000c00385a301e218a414380630006001c2d180f105da18a637f87030aaf155c13092e68aaf374c1318df485db000c2d185a7073e16741f9800709460bb438383d108ce0c041f289c3138e1e5c6c484ab1b19119e6ec82631bf50f9618089c70ac2157c6f243d184c209b40668fd51fd23a9c2b08a0285db06dc13080cd1fca3a940e1c2f5138506de6c78de71bee158418089c681cf000c2d185a7073e018c00380f10b3a0fcc25189951332039c4c68149028e1ec40cac3d1073a12b43838d8e828f1bfc3818ed71d6212c46c740e780c6168c4ca8003000e03c42ce84a30b4e066c19082870dfe1c0c105807f12aa07bc6448cfd095e33ea06ac063028e06542cc81b701aa267c4728939063206340e081c3050e018c4cf87330b061b2437286f910de21cc41c87d5043225bc31f8653133503560db81950b3216848ef814701aa07040e1819d01ce18e44b588e112ba25940c682ed0dca0a1a176c3130e66160c17689670c7e18f44a9895f043608642d9846707d21f543fe843e85db0c4c2388653209e20d410c886912a61bec321826312be0fa47e940e78006066c18e829500f2091c9cb820a81ab035407381f5053b0c7414e41f5800618e403f8cda81cf017c0f780e7126906de0ca8599028e018c37581b71272253c46f893d129205243678eab01ab098413180d4836f166437585a100c6000c0e081c3036e18e403f81f5033a25ac470895912ca18a40a486cf04c23aaa0fac98d12aa07bc51841b7838607042cc80630b060bb40db899f11ca263418c855705ca0f920dbc2ed0b4216640e081c303ea1bac8ef85eb0c52273c47489c7137e0c4c3be8263036e361c7508eab0982156c75141b791d2001c0018143122a06143e181b712e51f0e001819b011a01e49cb820c8efb063439985f50b06001c00186fb0392214c439805f00ce050c3ea8897122a086488e808d12e518a62cc86eb0b060c1c1f2826305de0bc476d84d31b290f9637582c507ca1ccc2ab88f50d9e1be45f191a48aaf1ccc0c6908b10d2414441882f502b10f9647e8a1b031a052486d8b8b20cd0bb62d085990382070c0fa86eb23be018c176899f11fa273c50d826104da05247508eab103a156c25f8ea285db070c0e085990b42018c2c187330542063418c82ed131a26640a486cf10623aac43982e50fa90bb639981c30382098413686fb10ce21bc43987f910721f5410c82c5138e26fc4b98a650102194c4e58641138216cc175c46707d210fa162c2eb05da3aaa150c59923be018c47288e911ea098413686cf1fb23aac7f4855d097e3f820fac6eb00c6160c1988369052a017c0fa82a10e660b1447288e911ea0c4c130826d0d9e2f8c8d286fa858b1ccc0318583031a0c64845886920a21bec418815b04da0bd44c642a180c6160c4cf88fd139e286c1888261031a05245c5906702b507d6375806303ea267c47e89cf14360c440a49083173e0bc45c541f580c6160c399884511ca23a447a83130d9e1be443987d517c60bbc5cd4195828e018c003800301e206540fa82a111e225144ca819d04c625846e983e5058a280c2cd939689670cc442243e5863a0f0e83082fd135a0d240da897a854307d40ca80630006001c07882a11ba60b0c6e584ab1ba2128c2b582871bb20c044e7866f13190b0e0018425073d0a860fa819500c6000c00380f10d0a051c2f9858304c6267c47289390e660c6433481c1038607144ce82a113162d8c8c1869d132e26842928059031a018c2f9858302b21df43c188bf06ce2e441a2890c8543070c0e0818d06321ccc14883670f0601640ac41f5832a018c001800701e2))) (q (ReplayFast.packedGroup 6 0xc0db80d501e205840b185a90b3e16ac14a8991073e0fcc31c89ab199d035603181b7132a001c00181f501aa1a1438386ff0b4e1c246e2835f073e3eac2568f8e83eb018c0db89950bea17cc003800303ea128c000870f050e263410784b11b0a37241798dba841f3de47c982f31d1907d603181b7132a06ec1618fab095e37120ddc76d1f1a12bc6de41b780c6000c2d085a30b4a16644c888e501ce0a744aa863900fe01ac66740e7933223944cf898d0dd605243678e9a81ab001c7d980d51f5a467c0d084a30b4a039a0d0cf8300c617d42f9870f050e3edc74b82f31319039e03188e50b46166431c8999053a2634375881c81ab3ecc03180d523be16842d185991f4a18e44cc855b053a1bac7db40d580c6265416180d3a5aa3e4201ec0630b06001c001819b007a16942d4859f0b561a141cf84a307e6034c31986390492036c02f816100da03544ca899901ce4acc0d084ad1bd215746c841a19fea157475940e7807a16a403185830b4a167c2d5868501a618e40cd86330492036c02f816100da03544c8889308e6000c1cf8007094626542bb899f0cd2267430689390382071405287550fe220ec305898e81ab0fcc00384a300060e7c06a826d04c637446e58dcf1b0e15742558a0281ab0fcc00384a301ce051c06a8fdd04c237c206ac55d01a9051e6c882611d4d039e6f482611fa9035650d89e911460c4c37d847310de1fd402e840881a700f42d4859f07e6169400384a300060e7c03185ab0d0a066c069855702c208340d082631166408c67e8ed703de15744b240d3807a16a42cf83f30b4a001c2518003073e018c2d58685132a266406980d50efa4b8495b40d5807a16a42cf83f300c6066c0b0820d12aa07bc1d640d39ff63fcc2ae8eb0807b018c00380030336034c06a80e7028e06dc0fa80f1132a083c122820d04162b241b9831d20f606ec2cd899100f2099c01e88bf131e03241c68ddc841f018c0a381f5132a000c00380f101aa039c34281b7133e034c4aa81ef041e467c13b902319fa37d42568ac9200109de4ca80030cd2267430890870efa12c42578ffa841f000c1cf807f19ca33f42588c8883eb06dc06a80e700c6051c4cf831901a606fc2c1800323be16842cc8991133206ec16f829d12aa01fc0f781eb041e07d467e8cf307d2264c13b87810f0620e443888310ab61b2c67d89a1097a339431e83f90caa266a13bc15d23a60dfa107d1df094e0c642c18667097e1bec4388783121506ee4cc899f131a1bac0a486cf1db106de06a80e7036e16842cc8639053a018c0a380d501ce06dc2d086330c7207a42cc89991322477c4cf83190b06263437581490d9e0b9c76686f91d560fa443889930f0619040ac896f0376443a0dbc0d501ce018c0a380d30d0a0b0c4ca820f04ee06dc9cb8063000e467c2cd8419032909de0318995133e17cc2f5805f084618cc133860d04ed083e0318147132a0354073899f01a618d44aa820f0c1a07bc13bc8bf133a032433481c8836f066c12281b6841f018c0a380d30006001c0788b2f131e17cc16b813d0072224c23b8021132a0354073899f0632160c31a89550c1a07bc0f5899d014a19a49ce875483c3066c0dbc31d041106564cc898d0dd60e743d8414781aa039c06980630be617ac0cd8147032a18cc31a85a10b36108c20c824504121a1418e820f0dd60f420cac003000e018c0f080e901aa039c06985f50bd6066c0ca855723be16842cc86810eee0b6413b807f00f20914105907b063a029c88081b704c201546ac42778342098413b41e1828e035407380d300c617d42f581e105421a14269877723be1684319826704ef37746f3827719110a860f0814701aa039c06980630bea17ac0cd820f032a155c8ef85a107ba099c0d082631166400467e827783de0ff456d426785ae000c03f8079048a00e483d420f80c617cc2f580070006066c31986350b42467c2cd84230832091410480f1063a1bac233830107ca273c4e189c70cde1e5a0f0c0d305ae051c06a80e70be60314130826d04ce033409e803903c2155c7a586330b42282444f8a05047609da0f0c0d501ce018c2fa85eb00061a143bb91df0b4218cc03c81a199b607bc48c8ada828f035407380d300c6000c126814703420b5c379907b13c200e430688a9144a1a0423b853303c2098413680cd141216844f7807900ce33720f0c2c111520c442c1819b03c21acc427905102ba4434885805f13de25ac317820c83c31cd445483110b06000c131866d1412477c2d0859913de01e450d80671902335c85184c10aaa33620d0c0d501ce034c0318007000603a430686810cb6155a0a3c73301a6093406a831101ce018c2c1860d0c1e1a040a389df0342083c436886f10e21dcc3fa878303c227b42d08195140e18bc066896903de05720f0c783062206342fa858308de209c0f0840902b620ec2ac8a070b3228620f0c05f00ce229c0f080210072235415f9174841f44244188a070d9216641078a188343035406985f50bc6149c29685351422281c46a812d0b420b5c50c89ed20f6008401c88a7034220c4364820f8d9e0a1c4e641a180ce21bc3a38055013d051e1888583000620a4335814710e214cc29b852f0f06231c4eb82d70b4241ec4e9803900f22264033910d04c2337206ac0d300c6160c47280d50342) (q (ReplayFast.packedGroup 6 0x42343428995036e069496a838d131e182c4ce866903423eb20d2cf910de206ec2b58f92828f04fc01e806304c6051c15f835f04d60dfc0d28685036e058466841a586fe0d7c13582bf028e04fc130825b04c600f42fa85eb0b06129c2d283dd09a613047c881a51f590dfe1af826b057e051c09f826104b6098c01e80630b064b6434284cf097e129c2d28dbd1b8606961fd90cf00b627bc0d288ec86bf0afc0a3813f04c200f430d8063000e000c2d385a30b560b9c078816118fd0afe0a3813f04c2018c0038003057e169c2ce85a30b560fcc0788dc0857f051c09f826104c6018c003800304d60afc8ef83f30d0a167c07892d8857f018c6e093451f4909ae0a3813f00c6001c00185a90b4203c434292d8828f04fc130826300c6001c00181470b36169c2d485a101e21a1402e8de907ea015422c8d08834b20340ac414780ba00f430d81a505ce04fc13082630006066c0a385990b4a477c03f8079048e082c18e86eb04d616648ef84d3097e362c1f28dec84d701647644147807a186c0d282e7027e098c0318685036e01640a341b780c6001c0019214834b00f40f8813f04c2098c30d8063000e000c0cd820d15b606944b5861d12ce09ac0db839f0d0a0d7c2028ff5057e377a1afc063000e000c67a8c8b057f0fcc2cf80f0836f186c56d91df057e0e2c20281b709a633d215fc19b0c3608342d288e123be2b6c15f8401111e2d4c07981b709a63fd215fccf519c21354643426b833600f430d820d03e22b6c09f8261034a25ac30e896704b6098c031858302c20fec13585990b4a259447083e902ba257c3c1887103521b2c31e896c84d7000c1cf868519cd069601e8063000e000c2ce85a30b560fcc1cf80f1036e05840d241b7990e10146ed413f807a186c03180070006066c09f826b036e169c2ce85a30b560b9c1f980f1041a3df46e781f1038509ae09f803d0c36018c0038003033609ac2d385a90b420d7c342899501e207c44aa820d0836109c7dd8dcf09623f52135c13f007a186c031819b04d6167417383f3041a3df40f8895484d7018c4c8813f007a186c00380030336267c30e862313362554124820d04160dcc194831d11ca01e40fa8599211a1a144ca80f104d60dfc6e78dcb1baa0afc2b486f109563f821bfc19b007a186c0318955041a17cc06488bf027a029c01d898f071a01546aa426b9ef23e0c2588dba827f00f430d8063027e01741af899104d60ffc4aa8cc50c460b9c4cf435f80c6001c001919f0b4e16a42d08f7f0d0a26540788f83095e36ea135c19b0c36083403180070006264417383fb133e18744cd824904160ca418e81f50b324234342899501e2372c7e084af0de23ef42b58fc283eb2634472899f13321bac0a486cf1d5504fe01e861b000607d409f8161198a07c456d8cd5073e133c2688cdd04da32020b0c61b03f20ffc56d413f83ea00f430d80630006066c173816104d6031413685990b4a01fc03c824704160c74375835f00ba04fa1afcf83028e3fa4150c56105410b9e001819b0b5601fc03c832b255509ae0fa8003073e00f4031800702c21a141368fc107f6279c25680cd1fba23b42cf84a283eb00f430d80630b06001c0cd83f7233e169c2d485a102c21a14135826d1fba3e0c0f880550386083402f8071084e3f04256805b2392227c8f088f08387258406688e0836f0584136803d0c36018c2f985eb000e066c0db85a1233e1a147ee8f831faa07c420987d91f82083436941b782c209b4062803d0c36018c2fa85eb0006066c0db81f500f201fc123820b063a070c3428777097e4dbc2cc8fd11efa1bac7ec8ea10abe0a8617a89c6838709b40628f831faa477c82582bf07e63f047f485691fba051c25681c283eb018c2d2859f0d0a0fcc7ea41b782c209b4062803d0c36018c2fa85eb036e1a143bb84bf26de3df47dd8cd703e2101456d41b7807a186c0018f831faa33740f891df15b60e7c2028fc082c300f40318007000606dc34281f501e205840b185a90b3e0a541cf83f3054233547dd840519ad0a864f789e712ba19bc0f88f8283eb018c0db8685007a186c0cd8dbb1baa07c415086f10cde119c4b0820d03ea0afe2f985eb0fb247da150c0630d0a375430d8007033628244b5820d1592372c2558dd1233e128c4f7856907f6373a0dbd1df036e0a840fac1f51b750a862cc85a123be00f42fa85eb09a60f7426082a10de227bc50d82bf1fa2157c75042bf87f6156c7de42a19f823f547ee83fb0ab627a20fac05d1b9d06de0db859923be01747a281f51fb109a6955807883eb2c349a341b78b3200747c38607161a3e1201ec0630bea17ac0038003007a03540db91df0b42168c2d2859903ea031426983dd098203a415082631f023df47bc8f7f04d2157474542698c7218cc124826904c6007447a8a1b13d219ac1fe8a19198a183416d820712922f1c0e084b2854303147d28f911f5a0a847db855b13d20ff415f42a19f6618e437586e5063a4e0a0fac1b723be00f406a81f504c20a846e042bf91ea072450d42a180b636120fac1b70b4600f406a80631b7609b47c1813f803a181c09f8f84836f00f406a81b703ea083c96c82779f0609b46dd420f80c61f220fad2cf1f0106de01e80d500c6001c00180f102c2058c2d485ab052a1a1431c8f8104c63eca06ac063000e) (ReplayFast.packedGroup 6 0x169c0cd803d00060e7c03180070b5603c42ce84a301ce09a44f388f103d201ac03f81a481cf001c06d859d0946169c1f98003073e16ac01e819b0dfe083c1738287041a1e7447a89e912ca271c03587ad12621f5c3c240db81aa00f403180070006066c34280db01e2058c6d381550342070c073826915920b0c10640e781aa066c0318003000e036c0788685007a058c6d38155019a039c251856b050e062447441a182aa058c0318003000e036c0788685007a066c0f481a11e5218e4161919f04d1068606a819b00c6000c00380db01e21a1401e81631b4e055406680e703e6243c658919f159209a20aac0d5007a066c031868502c63c0c001800701b603c46d3825d01ce160c50488f102aa068479481f30c4632c44f3859b233e106c5018f251e3a156c2ae89da834305540f4819b00c61a1401e816301ce06dc31c4155834203540cd80630006001c06d80f10d0a00f40b18da711e2031c4668a091e06097477180e70b0625841358f290df618bc4388783040e32c40aa8e70840f23c402f820704ce056c4a282ef0786270a135c9610342193c06a819b00c6000c00380db01e21a1401e81631b4e23c406388cd01ce17cc30d820d032a015456483731a723c3c09e91c9014e48ba0d0c0d50336018c001800701b603c4342803d02c6369c4788a091e0609740738583140a06844b0826b0c361874106805513ce017c20d80711e3a227c02d91e084d700f4031868502c6066c0738f290c6606de20c805d1e3906860cd81e90c3e18d4794419583360b120b1c03d0342036c06a81b702c606542d6841b027e018c001800701e2066c3428ac904d228243358a070be61e74372834d05fa0dcc58686c6836f018c001800701b603c40cd803d03421a140ca8ac904d2035407381b7138606242b692f704ca0bbc6c041b7800606840ca80db0b3601fc031800701e206dc0cd803d0d0a2b2413480d5141219ac503831d028e18cc30683c3128906de06a803d03363b7c1328d968343039c06a803d000e128c2b582870312273c33789c28313066c0c4419581ce018c001800701b603c402781a082cb09947804163943619bc50140db81ce018c34280d5007a000c0cd85a9073e036c77c8f0f04ca36740db804f194d036e003859f0946000c2d4839f00c61a1401e819b032a036c0b1826913ce280c1fe8165034b068465841658b3e16a41f9803d0336059413541a181aa00f40cd8c7b04ca32920b1c19501b616a401e819b036e058c14a863925d9036e2cf85a907e6018c34280d5007a066c77e8f1d1e36099431986391b4209240db80da832b001c2cf84a30b520fcc001839f00c61a1406a803d0336065477e8f1d1e3209942558da113ce06dc20285e8832b001c2cf84a30b52018c34280d5007a066c1fd89ef13d2279c3378f250aba39c2073c0630d0a035401e80070006066c7738ef304ca366407885a90b3e398c1f9938681ab00f40318003033606940d080d501ce16a42cf85a513220e7c1f98ee907f63bb2073c1a503420354031899f007a001c001819b01ce1a144ca80f11de6366437884af06be3bdc777874d1dd1039e0d281a100c616640ca80e686bf06940d0803d00c6066c25384b10d0a3bca0d2c03d00c6001c001819b0b4e16742d185ab073e0fcc4cc84a3132a03c413486ff0f39068601e8063000e000c0cd81a10d0a26540d285a90b3e0e7c1f98999094609a40b1826ba70a1e720d2c06303422654342803d000e000c0cd80f1034a0a1c135908d0ad609a2135c1a1034a0a1c36480630006001c07888e5132a1a144cf803d0336266425185ad04d210942139087041a255415f80c9117e09ac48681430a363242135c03d00c617cc0cd8b9104d6262c15982db133a19a429790851dc60a6478142bf9b4a07cc63d426b807a018c2f9819b027204f4084803b132e224c2498065195906960318003000e068407889950d0a00f40cd898d034a4234134856b031306240fa426996563c2c79284b11b4507d60cd8f07266239d20d2c063131a23944cf803d0336266437581490d9e39d20d0c03d00c6066c2cc85a5032a26340fa86eb05de0bc473a419580c616842cc899f032a0a7431c419580c6169447285a1132200f4001819b028e255403f862300d632ba0a3c0030336083418e8268827f066c375879c807b018c001819b007a186c09f8147034a06840f88955041a06542cc85a10b4a477c4cc899100f2091c105831d131a1bac17782f11d9a3a241fd8eb7073612f41e68906832b066c01e861b028e018c0d281a103e2255410680070d0a2654564826b1322166c8cf85a9083623940ca831d04160db417e426b833600f430d814700c606940d081f112aa0834564899500be267c09f85830c3a266c124820b060a0ca418e88e5131a0bbc178815b0efe1e0c3f38871035219a44ce860d0c1624e44c7838d0a5a11bc1e381c51cf506960a3803d0c36018c001819b0b4e16742d182e713220fcc1cf820d12aa07e43d641a18bea035c0a3813f007a186c03180070006066c4cf81a11322166c8cf85a90b42039c342899501e20b7c0d286690376267421390870c22083449c8955038a07e48ae8bfa834b3eb496a82551f221ecc21387930db233420d0c063028e267c01e861b0006066c30e862313362554124820d04160ca418e80e70b32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb6c1b9836b0fde211c24586bd230206e43cd82511e9a18147a1479b8f36008c425479b800e000c3cd484b85fa225a423c2d91053198430b48219176008c44847ef918217cc011848b11291f763ee85f90bde1b0400382cf05b60dac35e86610fae45cc84b848b01ba025a3eec19b0d821e5445785e90d361f743038c628fbb001c16a82db000603bc2fc85ef0d8200f4167837306d61a6c39791810cc21f5c28b9173212e1274245808105fa1f74375805f0e2a186c3f78251139646fc44b47ef936a46fc44a47d78cc219223cacc4d18aa098c62145e98cc2191224ac6c105b20b5416782db12721af441487d705b212544a186bd0d8220a43ca82db116a063c16a8939059e24ec01e800703360acc1bc83810b5e1fbc305894b0e6e11ac3f88115128e17a42958781024a1a5c3b7877312a21e1c41085c90bae0fd44a489010ffa154c19e81748fe3173c32247ef8b5e22d449d80030336011c49f88af0fde14d406285cf0ba2049c4a889010fe21dbc19f80f716221e1c0408178892b20a416a82d912721b0416782db103a1252414c79505aa0b6449c86c100060b3c16d853d0a8e011c3f7481d88fa203e23f86168ffb394470882631c6d1fce24686448fe322340018041128622d449d80070222240404b80f7010e30123f7c8b5000e066c08a85e90fcf309c616826318691e5635e82d905b61e5436282d512720b3c36087d7916a063c49d837306d619844a591730e6e122c44682fd04761d5c49e883914bd1e5636282d505b224e416d88b5059e24ec360803d000e066c1c084950d7a1e541da8115128e17a43c0869712a2172425285710f930a643e1ce3509d238e23cac6c50d820b6416d82cf05aa24e424a803d070216bc45a893b0ba2173c2e2890112a2252407b833d0f2a24fc3cbc60b0c891e563988901128600840c783b70a6a00942348617111a449404081790f1a1e1c3c787fb0fa621fc5a78551087d125601e83810bca125445a893b007a001c0cd83810bca17542e68951022216b44a387858d2e1e0671e8e1704c6397a3bec025127d1db614d829718ad1d5601388c68e9f0fdc001819b03d20674034862300f618e4657474d9366266412889c68df718cc49c894f1282252c49a88df0c3a275437d474384c20a64611470b85e60bbc62f4709804600a444c4707987230c461582a118491c0e2e786e48dff14c429a89d68ad724e44c788e5132a00a42b546fb818e072236cd0970c911b4e14a83808d730504700462d926e06744a94629874600ba2fac297053235fa2f9c93b005226922f5c5d10a2d17a649d80fb128d178e4af83a312c516b62d689af01ee24922d6c0f901f624422d5c8eb11e60e8c47745a98196031c478401f800e000c46088bf1192233446788b1026622b42c6820f067a03f41858141003d16964dc899f11ae286c49789cf11fa162c19e80f706160504063801e8b3b024484b40d1833624ec2ac80d11365160e2e685cf0c9915c670f8e2709d2388a2b6c8b5036a22ea2b5c8bf259226322acc95700da239a0b1c8e111ca237c47a819d02c51556185831506222c1a281c2e50b86140a20dc2cb0835146e01e853f0cc20e02281c2ef05e2134e0ba874b0e3513462de85c31429133e29185450a9626b44db84c18cda0b0435744bf8336037c13f44bd868e46a2162c2c51c9912ce3048fcc88e701741be43fda16e19121bec37d07fa007430493111f390ff600e843d06fa0ff401e8ae907230f4c1c0437d88e60ff401e853b06fa0e041e7927086fb3e142398faf003a17141be855d0c123e74288839086fb0df402b8d5086fb17442e785af1f0a007404086091f3a14441568e2f052e24444dd82af068a0df2239c47307f90f2600383c888e7007401e86091f3a0a541e9829c88cf001c25d84a087fb0ff41fc8f9d00ae117c6a8443d8c123e72214c0070226109e1af81170c9a1096166841b86a60aaa209c4fb030510164d783a313490ff61d88f9d07f3182400e43e5847e08921e8c6dd0c650f262a0853b09410f0e2b8870f0c96197431986dd0c890eb601e83b3076217341cec44907010e461568e2f052e26ca1bfc429073d0d7e00381132356045a173c6091c990b163048e268587001c25085c509450a761e78380852b001c28183b50b8e1292135c05d1c5d099e0128023131e184449c420f819a032c45641c383862552103ca25141219b44cf41b783360a141698742834b001c00189c7028624520d0c4830d7105560038003026a03aa082c54905ae217a073c007022a066c5038a01119a26b407d83c881b7091483d40d593f60e8c4ef4063820a061201ec063033603548ef803d01b6014477640db809e035603185a101aa039c00185a500fe477c01e819b145d035603185a30b3200f40cd86eb01b605540d080d5054215847739331138d035600380630b32211c26091df01aa00f40cd8efd1b42099478e41a1800e018c2cc80db108e13042d186eb01aa00f40cd8f071b5209947964155800e018c2cc80db108e130406a803d0336399473882651b0104fe56b83590a1a060a073c0630b46166414e40db80c6477c2d18599007a066c375813f138e06240fa843d1dcd018e01e8063000e000c0cd80db0b4e16742d5839f07e6128c07880e704d2280c0aa896102c61c0c173820c82c7066c3ce415581b6) (ReplayFast.packedGroup 6 0x1af63b18c911cc607cc73746878d0e1af4576858515dd1af62c3858d15e51a1e2c885950b162c52260c52f0981195e24985b1169118ee2e090aa8be7096435584a70cda1a1c1c680cd1bbd0b6e16d854b0275169608385a18bae060a2cec5a10adb120c1c045598a960b6c36345558d2e1c6a01ac5b90069127e0c78537104d125634d914e814711e405143df892a0f7c7cc81f9199112567898ca903e63baa1efc1f103de33b21d5c63508f642221ccc2c10d650b661fb8623071a18ec1cc8ce4839f196c322401f85b20b5416782db000e1b0424a801f039e17bc2f685c70baa174c2e68629094a0eac24f88c10be6182c1ef449f8d52127c2d688b101fa233a24fc19b093e155401188bf11b21e144674555833622ac45087851125127e010803d03360de42ce80bb1002127c0e281b51c2e262434b897e893f066c2b88e0b1c363894131899687bf00841bc88c10046225490e80ba8757073c36082cf003e174c2e686a905b618a42ea800305b20b541d58041008e16748a443ab83360eac0e387950fb630a21d5c19b1182262c2d687e685ff151c23e838085c3203c1c041cf803e00f416c86c5103a0e020e6c7090eaa220a0b1c29b1b7103463958644803f03443cd84950d8200f4003800303360b6416a82cf05b60acc1bc86c50d7a0e041708629039a007c3058047017a071c460898b134a22bc29a80c501d2049c0a987750ab21e9c0ce8231039d007e0e682db059e1e6c01e86c5070218a417086bd01a2125436082d905aa007c0b181c7893e45dc61b416386f21e6c17082db059e0b5416c86c1092a034436286bd003e02ec05e803d07020acc1b988c1131626a44da81c7011a211a00fd173007a0e0431485af000e000c0cd82b306e60de41b583df0c92191484b85cf0b92175c3928081014e12941fa871105fe082426b842f01de05ac0b1801f0b4a15542d687330ada0eac4c589b3134e1ff41f489a88adb08e4118896687571fbc1d5892a838f066c4c589b512e208e40e3883d107e1e0c3d481cf033a255c104807100be15644d38311018e16540ae41cd81a21254360800303360b6416a82cf05b60acc2b6898b13521e54023860b136a08e423581cd0f4a20dc32b456d85c21e6c01e86c507021af406886c100060b6416a82cf05b60de42b6804707be182c3f8803d0702001c00186450b921c941fa84a509ae03bc36b8577140506c60038003036118a600381110ba204522b6c007017631343b68c2902fa0442170c79b007a1b141c086bd01a21254360800303360b6416a82cf05b601041708c4d0f2a262c425876d212e4e6461442e185b6000c16c80410f3600f436283810d7a034400382cf06e60dac170809704ce17442eb817d0b96182c1da82fd07ea12943768707093e26a44d289af0c5226ca24fc76d053e318a170c495059e425c24f82cf092a425c17082db05b2072c001804101a21b040cd82d505660dcc1bc846d0c92182c2b6898b12e202246098c0904c630322b6c2370336212c0da88af12ea031429a812721ce1dd402f87a7041218b40e742e1935206d44bc41cb8ada2302068c79b092a00f416d86c5070203440e58883004e231c30586d904cf025c2eb864483971e6c01e86c50702034413384950d820b3c16d87090d7a182c3f88023112a001c0cd83b5022a228407d87810d2e22ac2e485d7094a025c2b89097036a2082068c3790f36008405d8267092a001c00182d9059e0b6c159837306d6072c32780d11182232c23582e11162062c32287dd0e4a1f823eec23906660c1c82742e18bae1f72068c3790f36008405d81cb0c9e1fc424a8239017a099c360803d000e066c16c82cf05660dcc1b5818f108e175c2e5808d05fa0fd425286ed0e2217840688845141a0b8450e48458dae07143ce40d180be26ec4b889b901a20d0c0638844908f193c3f8849504721cdc2d7808100be1b0401e800705b20b3c159837306d6191439285c90e220bfc1fa84a50bc21fbc4d489af122226cc068846b0a5621da3f7c18f0e6e001c00183ab123e24542358333209d17861838313139d158e43f878f055d072e2d783790f36008405d808104ce1254360803d03360b6416782db05660dcc1b585e11182232c46987ef11b21cc419f87dd1162062c32d87150416235c45b8313033a08c42b187cb0f4a21d43c381cb20ae0a7c0bc47dd800e17442e5808d05fa0fd425288d10ada1bb436b45e18d7a0de43cd80210176099c24a86c105b20b3c16d818f00521f7430585f30bc203ec07b89d90ba2245a2f0c7ef13c60cfc39883b10b5e001c2f0809b12ea17440be85cb036a276425285708bc3020401e80070006066c159837306f2023432d85e10e2a082c0bc89e112b61e1c18982310f951fbe2eb863f01351f76003819b136a1fc41da8115141e03ec3c08697144617242528571038a0a64706426780421e6c24a803d05aa0b3c16d8379117e099c0148893131e02ec2a383810fba182c4cd47dd8b5e264c45f898b0c9e08e423587f1132e03ec3248081011a243432b833d21aa05e23cdc49505aa0b6c3ee879b117e099c01488930916263a3eec2d910520b6c16a82d90fde1f74167898b08ca125424584891126266c11b88471097224c4c9896f013206d40448c0a908f425c04091d88fdf000c020848b008d1e6e24a82d9059e)) (q (ReplayFast.packedGroup 6 0x1c3c17e837501a3198455740058d921a8c37386a9068e007c154828d000a0f1c0038113268603420ddc0971485034600f86e70dca0a342a5803d01a20f7417e8375155e1984305838113ae256c4f0898f0b8e0c7c47580cd00d6188c33781ba87bb066c94a40d1807a000c26b84db07360f5c1ee860b0b8e03421e3c01f033620bc48d895d13de0c5c55486670c224a5454d400580060edc1cd86a3003e1b9c37286a9068e0a3431c80070552044c2a58689007a1b2400286b515560c0c2ff87e5155e0c1403f860d0cc22a9454d870f08de0e3447e84d712420a4c505400580060edc1cd86a3003e1b9c37286a9068e0a3400382a90226152c01e86c926862aac18187e5060a2abc306866115360e0438785af09ae14b42ff854b007a135c2378007000623f40789207004200141e387e914c21cc44114a6183362544505896d14c22682296c52d0a4e2802557c03d0fc2416411285c7155b11341c04aab8cc6185c11f87e0955327c44f78b4f10f221a40d48b6711d92a961db83b303360ee429383df12c523f62c9859511f92a6e48d89f1128226444ae818b09a20d1415e8231107506960d281490282249a1b8c7370e6a287a03ac65b00e9072638e8b4f0b7624920ddc18d039228244f089fd13de06ec51442d586ae0d2437341a78b960d2c0c240758dfa18cc33f86bf034e2aac5549381154a01d416a861709060e04394837123e11ca637585c90dcd177e235865480eb1afc37e863306460b5430d86670bbe180c54d9071018a017c038842300ea1ca43738371155e0724471888711de2ab447c4aaf93fa28844548987155b02248df4aab807a180a554c47b127e17940a8481f868e0aaa1b8c34906e107f62dc886903f905c60b884e30b5a03f446047db91fe238c3ed88ee8e73170c9a7871883ff170c3c241a78cb6069a0fec1910a4e207a0d3c6fd270219fc16a8aa507060e1c31981ff034e07f45318617090610bc2cd8b3b069a05420ffc6fd0cfe1afc552938105aa1bf43198aa90f8a07fc21191f50b8e1ce2554c6fd0c660c8c104907106da08f430b864723e211f42f2828d16752a9e2cd85c507012a9637e849a8e73054457087290e712a8e2cd85c720ed2a7e2a58b3f022e172c1c04a9d9c9a394c21d8d1890a71a5c429871e9537431c13f4a998f5614dc871812283e731b40f98d36952f0bbc13191352061296652c826504c631ea54ac69d24a92a4e17f83b283c70b4c0f14a47814e10e21e6c3cd148d2a4604b92ad01312a3e79282651dfd2a0e6bc8a831afd2a265448d7d1c8612b472b4a89951235ec2588e40951b385470682651ae12a2e43d881109e92a2625784ab1aed1c7e34b871e950f2a1c5848309161d2a1e18b8313061a2c1a40fc477103d2a161d180871ac92a0e2748d7a95032a04541858f0b222bc2541ca8115da165c58b4a818b1a164c2ca8af494ff02349284a7d920e1b5a53cc191104d168e33b85a309ad169e2d38a7894f709841368e3a8cf30c9c33c4a798c5610b253bc18b0f0918b6316819d120a25b44af87db86821f6a53ac0c7019226520ddc4690e6216fc0dd4a71871a16340a2478588de16343c2483b8e6246420ddc58d0a5a208c3fa883a81a706ec0698fac94df37446ea84ab1b9529a66d18df104c6374238fc33f0e3d214e42984f294c306741344a5999624b7c66e4a579996295667981f11955294e39885bb0d2e428233cc2d50cf20a02406c3450e351e9e40687a694a3192c2b9911683331d842e28198949f14ec29e85f68a3317bc2fc8518949b12141c04a4b8c12007430145318b8e172c04d41938466064a0a2c5310289292623e848b012d0b7e37788050f721c8458686e70a9e0b7c86b8498948f0ecc43283b0948b291c522439d88b60e72523cb8500b64c845e848ab890222aa522cbcd0c122ec2521d0590c9a090c5204a3f89ee0e0251ec5c50af928ee6088c05181a01cc6034a358abe15847d04a339f2a28c602d8e8e945f017402c930a945b17e483e4a1d847a082c8dd82089437172c8d74599876a2ba42e3859904020e02501c30704a22f3c3e382f893b715dc0e2826893ab08c4187836693a70ae407d81229357050c0ac494f8466165c0c9494586921d7a120c03b04811f9618d87e4927f171c23d838084e719bc88480cd04e524e62e6867092631ad49a585a30d0124662a193aa9217105c93348f586d20dd411248df8012417a361c6c3099a45b2459c4a3094215a427c8380915702446ad488b84c607bc87b4877847e42540ee486d85920aac1b4828090a7204443d484fa52e03ba425c37506f20a02423c3bb038a4322422d1b701d500b601684a2906f14fc0754821815e025a400c3b515d21792076d1d501d91ba626384a08483090493045a186b216822cfc4c902d6167c37446c58b761b122aac5bb0aa91ff63c38174830f041c0c347ef849a0b2c1814193a21601940c947e7a18e08223f0c7210c8d00d62348034873319b41cc47dd8cb2009c96d47db8b86022c9a8414da0aa053410f47a985ae07723d3c5970632056a2fac33d0b8205e20b1c5f502c635ca3d2c3570e5d1e6e13082651ce11e563198ae50c6d059e0b38e6281471d5c87e80a28f0b14b41c6907e8f070f6c843476d8d760e023b1c04f02b51d5643f871c8e130cdc0bb46c58d161c6a360c6770d8d) (q (ReplayFast.packedGroup 6 0xc848b841c1855a244415a819b16f6389c70b825b0faa38bc10a81eb03822424482890105ae25120ddc925055a244434b819b052e13ac77281bb04c2098c0b184c703390f5649282ad12221a5c0038e3d1f0a16b44588545078e3f3427581bb248601747eb43c7807a2ba41da838108e6113c7eb4339924a1b24499800501be0ab4488833f0aaa220434b803312421cc4003800303361b9c48a83390b5a22c40f1890d060e0ad41288be11e9a3e1478287d5044e07ac0e0890512020bb43d48039125608ec4444397807a22e219cc0070006245471e8e2f06170bbc70340df806624844998731124a16ec002800700061b2407a835f022e044c4848289059a15141a1881f0dce1bb448a86c10a9e24b434585290d8a21ec4408745102213cc06f8f8503be241417cc2ed0c8d037e0cd849910121ef412982c1060e1abc59282630faa3b9410a8ef4806724cc4928005000e129c25080df00661bb4493849303760ab4139d143103d06ee4928007022e244434b8fdf032f3dbc14b8e5881bf24cc4928005000e1b24373892f032e007c40f811712220cfc34b855510f221ec434877301be199c33783dd1219037e40f8911125e1494253819b033a1a1418d81a904fe236c06280df13a622c20cbc92f094e2494003867f125a19a43458197033a12f408b419d9fce3ddc1568e5f052e24420cbc007022622c415685ad1cbd00ce00384a70942249429289330e6216ec00280030d921b8448a8339006624b434586c510f221ec43f905110161d143b984c1121a065c08988b1055a16b45ca82c71cb212bc0914197864e129c01e819b036e0b4c06280df0502236c33386fd031a0c2c2c8882702ba12d4232805f08060e2c21b891a806724cc00380030dc2245419c84a709421cc449280050336007c33c890d060e00cc34b8911055a0aac1af811306d20db448485590cce1bf4105890503be29140cb8129033a3dfc77782611b85067627481ba832f007400f819b03ba481c48080c5033a065c62241bb894e0f548ae81291f1212b46df4033833619e4486800700061b8448a84a7094224940028033022e24441288e3d1fbe16b427588b11f9a055e1ea82da80671b2449989250b76001c00186e1122a0ce438d887f0a4a1cc400282ad0226152c21485c7007a24fc1c0891b08ca12042c68a791111001601980050d46007c354803d0c02001c0ab834f0552044c2a581bb0b8e24fc17f838108fe111484c80070226007c33b90370c2e02fc11f907a83771aa40028157069e4a14376415780661a8c002801f0d5200f4003815706d20dd419082a90dda044c2e3854b01a20e020abc0050d4600f43f086b502a7196c38a40338d46001400f86a900661bb4190864d02324162019c6a900660d3c326403b92de24dc0dd82390462260c176895280670014370819b0d4619e400f86a90d121b2415480f5007600cc26881530aae055a0ddc973077e24da0abc689033627444ff89a111fe2544196905905da04644b68989013618b404581df1a65054e01980050d461aa4364815711fe0cb40a9415789a21aa400f82a901ea1a2401e8345101a21f443f88390f1e05e40408a5d0fb60cb418187ef044e092c35a87150c36194c452808713f100ce0cd86a3000a19e400f86a90d12001c00186c9122a249449988db121a0ce42dd832d0e360c0c43a80331202054e3f790588067089c3988339077e06440198889049e24aa01dc0070d521a8c00f82a9022603d400286e1033619e434480030d92054c0c6827302ae1cc429685bb05f2245419c871b10ea00ec0dd80f085f31a2436485568377038c308860b121a24044958239077d00ee903803b0375055e34480050dc21aa4351801f055203d43648273000e044c2a5893313fe1b844e88141066e1b2418586a90d46007c15480f5142a16f40ba87890f8e0be417d878d107241440ab89f10b2a1d8a0abc6a3003e055c1818227268600f438a860b0c36177c51141578dc22744185819b0e0a1c041938a511342017c3cd815684e709cc50a893313a227fc4f185bd066e05041d1852702ea13d4408878a84e70f1c2968273137a0e5c48b452d924a27141cbc14109a509ce00380030a4e09cc48a891f06720e8c545871a84e7149c269880d028221ec4e08811074613d2002c6a3003e1aa4344803d000e1b2437386e5068e0aa407a81130a96001449f827316ce0e5c1e385db0a5a2784509892f13fa149c1d18a8b1019176e46d88f3078e16ac475880d0a4e2a2a1e3c5db078d14b6139803d0dca1a8c00386a9003e1b9c1a382a90226152c002893f0d121b242cb83970a5a0f1e2ee85bb0b7e0f1c4ec452d8d461b9c37286a9068e001c00f82a90226152c002803d127e0e5c2cb818d04e61cc407a86890d9214b42abc345101a21fc3c781790102290a296c925123e14b448b4397807a24fc305905884e700f437286a3000e1aa400f86e7068e0aa4089854b000a24fc07a8689142a24cc51489ff0b7a062c39982fd051a0dd4182831b063e25b44d088ff0b2e14b44f184830de61c3c4a882bd033a155c1398a0b072e4d0c26b45578c3e182c511452d8a4e0e8c23493710fa5134e268834509a511be3108623144105960cd85571b4a059479443c793ea247c4ff852705250016351801f0dce1b943548347000e0aa4089854b000a) (ReplayFast.packedGroup 6 0x1e3c3aa426b93a226240ef896c825f09ac097868b13a2077c4c4412f939a077c4c240bf800a001c08b8113059a0aac1b68331103e0d7c07a814b007600cc268818b0336156443682af017e077416087310d1627344c2894d05de04ba160c18b13a22624513895105de1cd4097c22b0ffa0efa05fc03b000a001c0898559022e066c43682af059a0aac1b4803d103e1b9c38a86ed042a052c05f812f058213a4139c27304c2098c6f14273a65a367a097c0bf000e044c09782730e1d0b060cd8a69151e066c1308a68855f2684345899c84e7001c08982710942000c92984d907b2107c1cd414b807618140a5426b92da1a2c4b4414b829600ec0198005007a09ac156827307660ed4149828f05fe055c22781711c6e017471442938d161a444dd428f944e1a5c4db4273855a001c0018e35038213b40b889bb1f8e1a2c25089b703c615643b48b3e84d7052c01d8005000e066c1af811702260b3440f82ab0dce1bb41b4836d042a3dec77d826b13121a2c4c285590dfa3f2410581f112a509ae7a18f7b0436355c326845900ba3f120a5c03b000a001c0a5826b06be045c089897f059a207c37386ed138a08547bd81df05f2258a135ca15007a0ab44d7868d038228441d983b508b60bfa0e0ce35053e3d0a0cbc3b30a8e0e5a0acc0c50cce19dc33d80e11426265c47982b506261f040d4414b8c0a00ea06fc2d107b900ee01984d1000a001c364803b1e9a037c08b8e3d0b5a052c07e828f119e2854406887b0e8a05641e384b282b3148c2a586b11421052e01d80051d520014019803b01be001c08b8e3d0296134436489bb101a21ec3a289af02e205cc6ae815911ce050c4d986e1042a26e47e6859709d613941498fdf08ca09c43874159807a0c7c0d1816d05fa262c1b58349099e44ac09d414b935e05c400386e70dda268c10a8fcd09d63f7c2508ea90282239c07084c881bf001401d8007055a044c166881f0dda001c08982151f9a18247a6403b80660014003803b0296065c0e080070942134436482ad02b226ec4d689af02e2203443f878f01be0abc13584eb092626cc10a80551f3909ae02a8fae81bf016406f4197800e00ec2508033000a00f40018289022e065c13580f701fa0a5c467801d04e601cc0b98f551a820e7c84384830a9201741c08f670ae6115c2ec4273806613443648005000e0a2408b826b01fa2854406887f0f1e0a5c00e8055055d09ae13593328297001c019800502960a2408b9333037609ae02c8e2e837703f414b89c505de00720cec26b1ca5052e0a586e70dde1bb401d80050006066c0ce81bb04e63c7c16082530f66209417d901d0dfa407c445919b19ee0dfc7fb42fb83364a1c78f42c1833a00141398f6703363c7c01d86ed000e000c12c826104c637ac80f84b7072e1824805427380ba052a10ac3b30a920e5a0ddc00709423dbc304900f07660f4c1cb419d8296016402a86ed000a001c01d84a11da63a1c2a7803309a21b246968a5b1d820674384878f10fe20344dd82ad06be4e520cec9d114da134a0a5c0070066134400286c91d32037c07a811702260b34155814b06622744406887f0f1e014c0bc414b82963a6206fc2ad1c5e26bc0b9819c807700cc2688005000e1b2406f81bb0dce085408b89bb135e268c1a2880d10f221ec43f888110ea1f1c3a2878f04e605c40f1898b060e00ec0ce817305f500ee4d1827302e2078c4c58307068a1cc40c582ef055e020416082b305ae425c3ea821700750b060f1898b0a8a066c36089b70a520b0473982630d5d09ce2818e2e842b06ec376854f0dce037c2538033000a001c36482ad01ea0d7c08982cd0a8a0aac360839706620da41b6821504e610f417789d112e6086c39c42738dde066c00e8ee505de2a5c7bb86fd1eea082c0f88958842b13440c5819b09a605d450a898913a2289c3c4878b0f0e1cd429487c70e8a2044279849910121ef4129830705821f2c17d86af042a098c77241bb800a001c0dd81c184e6045a0ddc0df0066134400286c9055a26ec406887f0f1e05640dd82af00aa3a620ddc0df000a0ab401989af02e601640cec00706fa35447d3924314b63ebc2758f9c82b3134415689bb101a21fc3c783451c4e38bc0bc8081043605444b840df806613440c58005000e066c144833d022e056450a80fd1c4e2df47178e17051606740e0896d03d606ec0f687810f960d9c4d0878721c2037c10d8178837738bc0cd8e1703e207ac5be86c90cce06ec5148317234a1bd20e0ce2f1c4e066c18e828d06d60db41a48209131206d410d89511a3244ac83d41bb8336385c71783210dfa0bf472e836d03e2451a0cece2f06162742072c0e50509056626886c9101a21e4828819d094e066c07b80fd052e233c77281e3132e0984131825b02c63ddc26384d501c24d747aa88f300e6437c2ca8158833b38bc02c84d282a30d2447a82fc81bf066c18d81e305fa0dac1a4827f12fe22ec0628840806700140cd86c9124a24cc019892101be0ab4488833f0d2e155443d877306720f540a888b10b5a14ac15c89d3024a389c70b80c5038a0984480890d05a20c6c13f4151800a24cc019892101be0ce41ea89250d920ab4488833f0aaa220434b8731033615140f1890d056a070414b81bb003a3b945e08f5f04c6096c1cb819d0faa1b940a8822703d6)))) (q (q (ReplayFast.packedGroup 6 0x1401e8549055d03562b887c903390126002803d00920ecc1e988008093001405f81e300660414003811700920c2c024821701ce184c00280bf03c600cc0828007022e0c3c18680d51c3d0c3e10b80e70c26001405f8033020a001c08b80d51c690c3614c8e4d01ab18f406a430b8d220b12024c0bf1182085c4db803301ce269430c8613037e00140828007022e012431e89a88093066c1d18e351c1e01241f78748825f00f415740e7842e001405f81e3006604140038117007a000c3648171025e1b7437185c90702148c2a0878307c6039c46089b7135a26e44d182c7061a163c31240e78cfe15c418381c705f60c2c50380e714121a440e2866b1c9a0ddc722430b860e38cc25582991c890bee71d82991cbd04be01980bf020a00140f18007022e05c42b88217007a000c0cd82fb102e0fd41f985410f060f8c32183f7025e0c1c0e3830f0926234450c898105721a440da8e3d0616385a187ca0701ce233434882bb038a38f4185ca99257e3912097c571033624444d989ad025e124c12c8e131c9239044238c3285f715c401e819b033a1f0c14c891113660bec2f286430ba618f4231854107c6185404a812f05a2092c0ee43079cb20a6471c42fb8ae200f4001819b122226a439283810a821e0c1f189ad025e124c12c8e131c9e39247208c3307d2211a10bc005017e078c0198105000e045c01e8217055f1c941c04217803e001c001819b0a8e150c3c186bf076612844278a83050a2a244ca8a7b1519078e01e87230eda1a9a0b8c007094a0f24387410582e216b445840bf800a001c08282cd022602fa0a5c90901f222ea082c00506a600f400382a90556044c391869d070215245c340f3820a1862019c005000e00cc059c11706a6044c1668721055500ee30c84890c2900ce00287210066271400286c9055a26bc0798a1100761b74059814b02b20bbc1184159803a0a64717414b8d9200cc0798a11000a00ec36e80b31c7a181c70d40b3938a284c18682ad135e249407b88cf0ab2152c59f8667018a052c0ac8a010d0a163c05986f711e621c40a08a388297249415689af052e0a6c0dd8e8680770ab44d789c5124a283401d81e3055d03ce15689af029600cc4e28925000a085c07986dd141a00ec0f1c14f26c503ce35582ad135e271450981e3132e1a04128866b01e5078e5098925055a26bc07b88cf0d5627140f182fb140219fc479866902824d8c75342178d56052c01989c5124a001415786dd060e085c17d86b911e5085e50986ab042e265a183c2ad135e27144928251132e0bec479814104610bee0cd832504fe432c14042af855a26bc4e28925141a00ec0a782319bfa0a64703414b924a00cc4e2833703160014159801f1422052c4678231132e0b2416885ad128e0bec1578309061a258c50982ed0c290bee115823912fe18fc50742af8a6e1cd40cd83670faa438442c8123018a1d041424231800a02fc12c814b119e007c5088033138a00144d785ad0d4e094401d86dd1426085e340925a8297007c5088033138a001416682d3135e1a9c4cb825100761b7450986810cd638ec079cf4b053e3f9a01dc9c5124a28340a78ea91c020a7c73c4033800a1b7c509803b00660bec2d688cf01e6007c16982ae81e700ec00286df142600cc17d85ad119e199c492834d0dc628340a58007094a00f40cd83dd132e19bc3358a011422150c26b82db0ab203cc3918381051a107c21086bd12c500ce1838925000a0d343718a0d029616dc36f8a130b121b2410b8a11003e0aa44d7833d2342265c18982b50065085e183803b124a00141a686e3141a052c2db86df1426162436480bf135e16b419e82bb119e08c4019830506260c644cb84bf11e500ce399818b0dee219c43987870faa05dc1138081042e00ca118c73303160b4c16b8997128e0c4c37b886710e61e1c3ea8177045608c4040897f14ca258a183c03b124a00141a686e3141a052c36f8a130b121b24185830714220c3c4d7858105521f9415982cd132e233c189853712510c3e00e8289052e0a7c3538f84860f007400f82a9060d0c2e00e803b124a00141a686e3141a052c36f8a1305f60c1e4d782971d150bee15685810d3a1f94157ca110cd6265a01dc925000a0d343718a0d029637fc4928005069a1b8c506814b0dbe284c05f803b135d052e0a182fd063e23ca01dc33d0b6e1624364803a817f1c84156403b82ea1e2440c805d0acd00ce18188f512fd0016002803b017e00cc50a82ad0d2a26ba019c2fb006602fc50a83450296134400280070d9203d408b8113059a207c15789c485f70bec01d40bf807602fc17dc60700390b064c4868b1309055e4e8868b139902fe0a5803b000a02fc1608693055a0a4c147801f000e066c4dd82990536055c4d083dd0cf219ec37284a1032e15c20abc19b1c16001c001825904c2098c0b18e250dd20d942b88157032e455407785a30dc90b0601d8005017e0ab4149828f0296066c3738679058226ec4e8825113410b06349803a825f0ab44d6898b000e000c0b888c101de032c54140bf829600ec01984d1000a001c0cd86c901ea0d7c08b8113059a207c15586e706620da41b680bf0dfa082c097826b058219e4157898c858309ac0c582af12e62564114830f169e20ec43f82bd0f1e24f4937907b0072225a157c2ef02ea) (q (ReplayFast.packedGroup 6 0x136c02f806700d2038410488e0861b00141ac8033003e0de417bc2250c9211f4309412b800e000c0958115059203ba11ac09f01ca00cc002837306f218040cd823505ee25744f5820b0fce186c02f91bf0102497a17bc01f034108d641a8869000a0d640d4803f0066007c1b986c9034207a401e800313d601ec31b871513de187c18b88310df223b42c48b1f13d1027e072809f0eae283a04fc0e5006614a404f8757003e06844f5409f81ca00cc00f8371000a0d640d4803f06e60de4232803d00061b241fb809f05ee07a41198069046a01ec31b886f0e2a1d1c23780a12176333c6608081043608944c142f787ee0dcc1bc803d03360a3485d861d0c36082c38a896a851b0dcc1bc819b12ce285c1e8820a846b0fdc01e8003033607a4034807b0c6e1c5423790bb199e32bc51081ed0b261be204fc3f703222ba4232803d000e000c0cd854f0b62161c2528ae310461fd411a81e900d201ec31b83df0e2a027c237838b081508d601e819b046a186c105871504f7259c30e896a846b161c2fc8465007a180485d89670fce017c205840907160fa426b89f9140a11f41c689dc81cb00cc00283590bde06a401f837306f217e4232860103361b2445088a501ca223c10587e70c36108c319889b0dba228c2d88587046a20f43284235803e229c1b88465093e220c16b803a81cb007c45388a506e6119401e81e9046a039445487150c3618dc32a847b090620cc324889d11321fe484b8081006903960cd861f062e483441a88690dea20c43358669110e224c072889e835312341df403f800a00fc23f80fb8c7e026492f409f80d21eb4186407d83362284447889d11320e8c1ef403f8cce00cc00f82b306e60de4232819b007e1bf4105807d11422294453888f0a5208d404f40d581f6035204fd1db0d6501f60cd803306e60de401f86fd0416001c36e84a5000a01f400f83710cce0acc2fc86c90c2a184c16582d705a20f5c0d49341018a09ec50789c512c626bc04f899684f714a4359885510ae20e48708757136a274c469426f813e18840fec9bf090626f20d4c371136e287c4e68969133a027e184823b03220ccc1288a5f179e20e43df87c7217609bc0f882f6807f00cc00f868105a200ea019c5ef000a0d64574803d000e000c0cd86c9055619841df83c70cce168492f80dd01021134024830300660c14380809f24ce123c319861107c2481c13d86e90d0a15e40708bcb00f200fc14683390352226c443889d1146223c1f4806b14ad06a60fe8757106a21a437a81a90c3a23b20fec9eb1296259c3a7899a813f2ba4232803d0336120c30b81dd004204a40fe908102d20c9418f805f07b2028c04f8a0f13f227743a987f900690f6631a88a1112a2294454889d112e226444788930746187c1288fc883fb00fc0fe88a5110e22a444e88990e6e06342cb81a90b72149c8e041fd814623e451089f913ba165c0d4873303f90f5611e8245103a1f5a1e3c6610bf21b1c8b98615006611f411f8648878b1e9c0d4840110de450445243bf89020bac046864886cf19842fc819b0ab245cc30a847d10ee192219cc6370336288445489ef12d601a431083df061b33fc2748cfa85d712043f1864885b71d1c3fd8839014210fc1ff90ba858b0a445a240bf85d6161c8ab40b38042028a058c44d013212343244049889a08840588098807f283c4508a130eae23cc41a8869035100ce330819b0c2a184c1f081dc800b001401980490bf22ba405f80b3007e007c19c82ad0d8e0b1408282db167e008418683e10c2e00e40ec836706ae190c1be4367818a1194001819b0d921c9c3eb830308f60c14380827b0c661a140708079041a0d9c444892f11b6253c4824367831616f407e89b5134a269c4dc852706cd0df60cd823f03ba208411243678b261cdc30e91c10df10d961b28909011222221b2c08b010e22421a6ce210876343a186c48d0006444a157c003091a1224022403f800a1c841a6830d016602fc0248ae90bf200cc156810500760b5c09d8021007e00e415780fd134a2254309847f150a26a2157c2af122224b448b82bb0c26119423f891f07460f121a6c049000a2924189863f0c250ce63908004863b38bc713821b1a310c4e04a848101350c3e2428648861b012400280b3017e2ba439082c48167001400380b2855f14a429389de83831ccc4ce8995121a263c3348a7681cf163c2c989e6817f00140038689017e045c2128112817f1a240248ae90066001400382ad01ce124492184a509421b8c05f810509de0abc18681c11d3e24444d1814111cd0c3614d89111346239c0a093931d1d0abe0708b3706e6465205fc6890d3202fa097c47b08fe18ca05fc2ad1222268c05f89a90c8612044b88895012a021493e40bf92220cdc097927d011602fa097c9110b7a02045248179134a1e2c29383a3102213c2073c68900922ba41578032817f021c4b8889506ae1f8a024c033000e02fc08b804901ce0ecc097854b04e21a9c10b860702010c2e0038271055f181c10b41018a961a9c00382710766085c0018545210e066c0808e3d1c2e396472282af026a03ca157ca83036e12b413089948203000c2a29087000e09c4304900f1fde3e747e6810100ba402a10bc571042e3d7c2758f6e825f04bc002421789da13bc7ac41e385320a7c3e140e78092) (ReplayFast.packedGroup 6 0x42401e85e70ba214ec1c0848307e212240cd864506b20454142812b0cfe479c8d0919c8257066c00285d1007a14ec1c084830bce0fc406a8109091219141ac8115050a4164003867d0dba128c1e785ea822b001401e80070006211418f91e7233a461437540698336083445b88b5119201a4441410f881210a4472406980d21eb407240d5800a174401e853b070203541e7851e81e7008c44d40d5800a174401e80d4819b00142e8803d021e0ab406680d58a76210c1c040cd800a043c156835105520b2c34f86188067112c1d84005807a0014019812b02e20e04066854b01aa0d4435d82aa819b00cc01e8171070204ac00292210daa033420080d5026a03ca06ac4bd02e2001401e800700c6045406a4401897a00cc01e81710702001400385492406018c06ac5a125ea04c422c92fa819b001409592210daa12f4019803d02e20e04003819b08020a1406685490a82480c03180dd0b424bd424f813108b20da42cf80d48803001409592210daa12f4019803d02e20e04003819b080212fc38091a304fe1a0c2a28063022a11642d092fa897f001c0cd867f0d02151413f836901b90336002812b24421b54019803d02e20e040668401880204c62d08afd0305033625e8171000a00f406681310dce1bac92f84590af104c6002812b24421b54019803d02e20e04003834b25ea2e1c06e40cd800a132409883b3000a04ac91086d5006600f40b88381097e15345c380cc897f12f4019803d02e20e0400280070006151426e81150736168455186ec897b00cc01e8171070204ac0028007094209c41e484b90a86488436a811501ba168497a83690dce17dc38a427384e63f2c6e68efa863f001c00182fd063e0c6c07444b7940e23ec45389690b22442a25ac3590a961a7406e449f800a16840b892f50dda0604019803d07021804003820114b642620dbc0db0c31064e0cd828504fe1c0433f410191ce255c4d289ad112a11dc0648591004a064a079c54b01e50336019803d02e20e042a2854b036e04ac00286d502021a0c50889af11e628044cb80cd061719b446e410186160402237c19108dd126631e861288df063c441444f84ea0c0a107c63f01310596123823d01310356353816501aa083a13ac22104e910f62c286568853102453a88be8803001c08a92030a962e1a0b8c0050b96175c0b886e502630d2c942412b82560dcc1b58033000a00f48d18171070204c40c14395839a22343be88b482570dcc002836b000e468c0b880dd003e0e5409543ff932a2334478840906221d6486843ef803a15dc4e1896103be25ea17dc6fd0d01083e0038115142226bc50089970cda083c46e40d581aa26dc4c589ad0cda032c6f18d7d09de37e20b2c007022a1a9c46788d5117e233446082170cda1a44809902509d60bea095c36b000a001c0b283ef0bae04ac16580dc87df0dcc0198005007a0fbc264871523461b0c0b88380825700cc00f861902ca001401e85d7070215041b9803d02d604ac2d043db811e2c42186c30d12810f0e02e8bfe82cb0ffc16483c306e6007c0198005007a468c0b2868302e210041c041718b96175c3764165800a0dcc8d18003000e0ffc16480e90786066c1bc820b003e0acc019803d0d921c5439483810a4618641f183db02e215040b28425933a23944cf8a87132a1644312416586e600f438a819b06f2082c0b285e1115e107c4ed826901a607c449a441f803e0acc4788a09140e165c33589288813083c2d488cc87ff0dcc1b5800507fe0dac002800701b9100e00f86188803150430c43c386e600141b583c307ff172c2eb82fd0dd90f0e002800705960dac06e4033878611fc01985e887df0dcc1b591e48207066c08143c380660f0c00243d98ebe0914373832b060508d60cd8369262d027e11a809f12b90f460cd827b18fd0f0e3238645089a0d5423e8225047e185a149c35123510a3e149828f14210a4e1498a150d1a26ba1dfc35125fd00ce390803287170b1c54c41ad800e000c0d643398bc6256a18bc0230a41031e4708955018e22da186c94b0c4224d217bcc9f01ca1b6c49e409f846a027c470418d92ce255c4708959111e25544b2873704760ccc0c6814914050a3631b800300ee066c35e8235051a295415f855d19f607c465642bf93d2271c50b86210db50a366658cc5199a15743a64235851a019411a428d910e01a4476427b857e07bc0f88c88846b027c44d41a988de09ea072c19b198232bc0e28c02813f1004035888e807f223c01288b68073066c125803903b900ce330800506b200cc00f8379007e020417b403f8066007c01f8a1f01ca0dcc1bc86010336027c4b4820b0fce186c02f91be813f00cc00f803f143e039403381a113d9019e0348621237d00fe07281910066007c1b8800506b206a41b983790bf2119401e80070006066c04f883d10721d6c11a83f7061a0204226848f062e00fc29484a507861b74105807b02da23f41c5403f8066039404f883d0eb608d41868081062e0014058844d07ee20e40c8801f06e20d640d4803f06e60de457485f908ca000c033833900be01ec87d81e913f20a342dc80be86730fdc0c8803d03361e5410487150672164c1c5c8230b72257c4fc806921f50c5e1b983790336283c87d805f00d208244b14067807a066c29485370a5e283c4678a0121f6))) (q (ReplayFast.packedGroup 6 0xdc034804301ca031a050c03700d2000c02180e503360284063c6790c31028600285d1006e240c03480030086039437386eb24be185c050867f025a479c23f848507e1028601e853d070218fc0584075800601d201fc19b007d00de01b80c7000601a403ac0430336184c01fc01f06dd00de001800701d201a400285d1007a00fc29c838108fe12141f8839b006e479c27080750d021c048d180fb0dd901d600285d1007a14e41c0848508fe0fc48f380070cee1bac372820f0a0d00fe001800701d200fc0f480050ba200f408780a100ea1a0c1e8853d149a027a050c0a1007e07a4066806902020ae4001800701d2043c0b280c7008600f40cd812306d20dac1a5835903ba1b9c38a862b013e29642b54123821e000c00380e9007e07a400285d1007a048c1c08485013e19741e84123800a17440c180f5007e07a405080cd00d2040429e841309fe1e7c08782b90dfe048c3b8905103d212dc001800701d205948438043033604ac3a48c191b2e36c46d78db304c60dda063c069000a174401e836d030a031c1268243013211fc1c081cb8a7a1862063c0050ba20db40c28069007a184c29e804907010296001804310c500fe034803f014a09141248616807f028403480030086033400285d1007a001c4ab895b111e238401f82b90a6a11dc0e580c701ca24d411b826f018a21148738539013e0e04242861684df09640cd828504de0324262896084df066c60a8c1d182e306c9448c1e818f001c00180e9018e30540268bf28397000c0218007039a072c49a80e501d205c20e5c1cd0c36223c4ad84770a6a0ae401f8005007a001c001819b046e072c14280c5108a439c0938539013e1dd41c08839090a19644b341cd800a00f437e8075277e18d429c8a4c8397256c01f80030086001c0cd80e9018e25540b88c19183a305c17d86b50e850296034800300860014300819b041a1f9c0f083730e0a077437386eb014a063624a8618814b001403a8829025902860348003008611bc06680050ba218040cd86c91182231c44188ad014222dc106861b014a22fc15a8311031a1f9c0f083730e0a230c0ee88d7066622d43998831046e46920c6c227048a08f412488b503961f7446940a58336083400285d1007a0c8c8d1820906da212c11e88f70492061403a8ae126d20264266893e8143231c4418477115a000c021846f00ca028407288b5039a0adc05240e5807a001c001819b05a2217c0ee884b11ee19ec42240a1910622b4032823303d2231c23b8003008611bc00380e9117e03940e688b5031a41ec1b58373003e06148d188d50102230c39a80a10e8e297a0c6c375047e468c0d888c304a233120b8c0030086066c4ad8955007e22ba052cb1b014903960cd80e517ee09845f94165833632046cd81ef1b7504ae14b8299071504560cd801d188607bc5fc40e58336311c62d81ef17f9035614b829925e1029618a823300ca02945fc82c517f901a6204812b01ca00142e8803d0a760e04244806906e2045406a81090bce120c1f88465076e03340cd86c902ca468c37586ed06b2497c04080990f2a2b9438a809f031a199c34186bd14ae0a3415f84c302e209d41e1840106061eb415989a704de26420b2c5d1007a14ec1c0837506e6059483d803a881304ac072800501aa042401e83d702da46d48b343d7807a001c00191b6825703940348115000a0354084803d0bce174429d838109060fc42448007000604ac36e86330d020f5c8f391b687af066c106803d0bce0fc40038003013e03a409a839f021e0f446438c8319120fec4ae4135893a423a072c115000a0354084803d0bce174429d838109060fc42448007000601e403d832901ca18cc09a84c9234647548f386ec826b00142e8803d0a760e0424180e5091218cc30d805f00d20dc406a810908de11942f383590dba06140408135080246fc50f88d313f20f5c4f5440188de229c441889d11360f5e29b85b3017d0f0e0b891bf113a0fa444d417193f20fa44f54135914646fc50b40f394ca1922072c003000a174401e853b0702120c03d8079065212242f3819b01e501a606a803d000a179c2e8853b0702120c1f884890006066c034807900f60ca407280f3841608f432440e5803e00142e8803d26d21f148a784950696143497d4069800a00f42f385d10a760e042418489033601a43ca864880d301a4002803d0bce174429d83810912192402491ae80d3066c106801f022a001406a8109007a179c2e8853b0702120c1f8848902ca41ec095869b06b21254181866707ae4604380806924e21a142638169013e1bec07280f302e104ae00285d1007a14ec1c084890bce1912079c01f033600f400285d101aa04240b2907b041a179c29d838109060fc42448359092a0c0c1eb870101e601a208ac00501aa042401e85e70ba214ec1c0848307e21224001819b0256007c33c8633026a01ec08a828511ee212413f867b013e0c6c1cf816520f605c403482f701e747b40d480f282e30f0c5fd41658a760f841c04115800600142e8803d0a760e0424185e7025612240cd86790c6604d403d80d502120fc408a87270c8904d60cd8134825700142e8803d0a760e04241848902564da431b873d007504ae00285d1007a14ec1c084830bce000c0cd812b00f604d611a929902ca0612095c00501aa) (q (ReplayFast.packedGroup 6 0x66c0cf815d1b3a372c1318dde833f231c4758b7513ad0576356815d0ef61dfc3c38745033e24844bd89f31386022c2e081410e11067e1c6820a81b719040cf40ab8156036c0db8373003e17dc0ca40ab80ea01e40d388ab033e02ac002803d0c2e1864176853d02360e020d3c07903c200dc002803d0626026c2e681a70701082e1cc89ec83c3091c89280bb090219220dbc0db003e184a0d3c53d034d01e600280790a7614f4001853f0086069e07d8618833f299416a872703330bb432240fb8a7614f406d8a4f0c260dcc0ca407980ea07a401b8005007a066c03c86ef05da0cac0798199047a29941ab820b23ea0d2437e85e70b9a1bb41d686170c26206c0df86ab033e069c30481b700ba3dec07d8f9a836f402407d8fc4834f007402e8f6501f63d120cfc19b033e182400e80551a61067e0cd8f1100ba3baa0ccc005007a066c32486470fc2179c2f2917308f60f549b4820a81f7098c289819e81e7025c2308aac816f2d3c38c892d0d1a244203cc075007a000c0cd811b070202dc242929f00f20ca432e820a816f00f408d838100ea00dc05b823501f611ec04b80f2831b2d9c37340fb833601d408d80b7000601e4194820b007a0f541c040b7884618ca03ac037007a066c10680750c5e18c408d80fb016e0e0409780970c920b5453240fb816e03ea095c4fd0701048e338842e823700142e2870281f7066c10680750c6200f4123848703c21ca41c040b78336083403a862f016e001203ac19b041a196c0cd820d000a1e5403a85cd0c9103361b2891f113a02144bc4075800a00f403a8381016f14f429d861280eb066c10686010c660cac1ea87e680d3244c44b808512e500de002807500d200dc53f825680eb01a403a81a7006e00142e8803d000612041c080a9245229fc0c2925f001e13ec1b486e702d62a8c17c807e81530e0429f80b9016e092c3b3407580d200142e8818524be0d2c3764069800a01a403a853f0a762e5c054853d0a7200f430c810110be1a0c1b980ad949e1c52054c075000a1744034811b06b2104c29f8539006e023c01e8007000602a407580fb00de10c437540a9800a01a429e853f0a7601d45cb88630336001403485390a7a19fc14280a90a7e14ec2e8811b06b2104c00185f90ce2148c01b808d007a1b241b982b3015a03d40b582fd021e10942f0841f04d2034c5378263035902b60028069006e174408d83590826023c390844281530014034803700ea02a40cd80ad149e082a056c00500d214fc29e80750a762e5c1b9886280eb0014034819b00ea293c1064075800a01a429c853d015a19fc2e8811b06b2104c29d80030bf219c429f8037011e00f4003819b019a0dcc427828507ae043c197807502421b8c1fa80c30c7209ec56d895b12c225a447085f312a9033600280690a7214f4056867f0ba2046c1ac84130a76000c2fc86710a7e148c06680070d9202f407580a100ea048c45b895712d625844b488e112aa0ae4335857705324212091c00500d214e429d85d1000617e4338811b06b2104c29e80ad0cfe001c29f80bd01d6028403a810f024200dc01e819b04f618d41278b530606076c3b341218336366406992d9132902f601e816c80eb19fc003800301d6028403a40ad800a1744034811b06b2104c01b808f0a76000c2fc86710a7e14e405e8121015a113c0038003065a0c9c38080eb00eb043c03a40ad83360cac0564121817a00dc047811b06b20484193844e824300dc047811b0dba0fd436f80050ba201a41ac84130a76000c2fc86710a7e14f429c808d019a001c077868307ae1d3408785a101ea140432482ed07de04ac14c89b71182262c4d6866d0e9102f601b800500d214ec2e880030bf219c401e808f02361b741fa80c30dbe0d64209853f0a7a14e4291808d019a001c0cd837906e60acc05e80ad00421d9c16880ef0d060f5c1f7810f0d0e01d42d083ff0e9a03d428080d3036204843b8905102460a64095cd931bd615746f9412391ce436c4d1411b806e023c046864c80eb0594537896080d300dc04680050ba200f40588380806f00142e8803d006e14fc1c081092452113454840498d36147a01bc0050ba200f40cd803700ea0c94034801f0a7a19e41c089030dce0d6492f8049060501a60348003008601d4080cb5710c5031e6378c73053231da03ac03700ea0cb403480050ba200f40038003099203ec1f591d50236031c1ac86ed23ce039420886fd046a01ea063c0050ba201d40038037065a0fac26491d5023614e4034803d030a031c38a84230cba113424740c7800a174403a8007006e0cb41f584c923aa046c0348185006614e406684c70cee484428b4075806e01a40018043000a174401e819b00ea14e41c080c70d02007c07d86e724be01240ee882881f700f41a5831f24fd031e00285d1007a14e41c08003018e039437286eb06b20c7a072c53901c9031e0028539007a000c0b4927f09c21bac0cc839a80eb000c0218005007a001c0cd80ef0d0a05ac93f837506e61b9c0ee818c806f01a40018043000a174401e819b006e01e403b8075049218bc242820b07020dcc29e81b680eb01d412286168143001c001819b01d619fc142403780d200142e8803d000e000c0cd80371206028414288450a720e0406386eb01cb12748f384d7081a0e6a063c0030336) (ReplayFast.packedGroup 6 0xc457804300ee15d427b81690992291c0378103145a029446088d7119a23243e688ba814b032c49089ad13ae27cc4bd8a09067a03dc234808b01ce18ea03fc0050a72066c03580c5050a14fc087803d015a05aa035c06b00fe02b401f8037000a00f405280d1026a046c0a980da815b0da40c640a5800a00f405680050a7e14e403f806b007e00f400386e724fe037c076407f80d600fc01b8005007a001c00185cf0e4e1c8403f837906e60b5c16881a7070214e4077816a80ff0014390807f007e106c39385cf00d601d401b80070006066c05085390a7e14ec427885f050a029401083030c260c14196863f0206030c05792d31b8d02be05782070cd22672061c961124226b4466897b067a08a408f40a1807a0f1c1c0407f803e453a035c03f006e001400380a102a201ac2e787210dc6048c20d85390a7a14ec08884a300ef1264221406b814200fc01b800501d604d429e8077069201ac165816525fd01ae03b8005006e01d401f80a101be03a40a880eb026a14ec00185f90ce201ac1a487e3012214f40528539007a001c03c857505fa0dcc83d8b97149e030c03f824880ef028403b836b06e60bf203bc64d00ee1164002803700ea00fc05080df01d2054407581350a76000c2fc867100d614f40528539007a41ec5cb8a4f0186092403f881f068e059696382a880ff001c08886a502c901de3268005006e01d401f80a101be03a40a880eb026a14ec00185f90ce201ac29e80a5007a02e403f817106d2293c38a807682e3000c03a803f000a00dc05080eb026a14ec0a880e90a7a02942fc80df0ce201ac05c807f0c8e4494326803d03b60c0c1908a4f00ef1b941f6842c80d714ec29e85390bf200f4003800300ee010c0b8885f0596293c08886a5086e01ac0b289e6826b00f41c0819f026a09120cfc44d0fe603ca0a8c0e9014200fc01b8005007a14fc16b8123249203cc075851b0c8e04d61a483e481d700142e6820f03c204d2074c03f0142037c00280070006039407480eb024700fc01b8005007a173c3938721046a0e02075c00300ea00fc16b803900ee00f401b8007000a039407980eb024605442e286e1093a04b428d84d7108641641d5839a82a300f40a84123807a00dc0018007000a039401f82d7007203cc075812302a31b9419081510be21c52091cb8d025a04a41b340eb800e000c07580f105a60f72072c539106d0286002800700060284068853f01ca14e407540e5800a0284068853b0a7e14f437686e7000e00dc05a803f00ea00f400180e5014a08f41238111033e093c0918578849f00dc00280070aea0fb403c4247807a4bfc1b480ac847b001429d853f0a7a17e401f8075007a000c96384f9242221ac2bc82cb0c9a11641f6907b00fe02a402140d18dda02d401f8037000a00f41c0823d06d20dd406881a68247001c0018001007a17e429e84f709f213ec123819f0246169c90e8076833f0ab40cd8285000601fc0b2824f13850596001807f055a066c142819f00d6255c4b4830b12a901ae156819b050a05940b1898b11ce01ac52c424f92c226544d6825102c90926001807f12c223c44f3806b07a1091e2fc803d08c6193447a80ac814300dc05a803f000a00f43938721046a0e0429e853b0c26001405a803d006e00fc3938721046a0e0429c800725fe14fc088800301d618f431f809b048e028405542479a16181c68240a586f2092c0524235834e0de41e341a78bf24bfc01e8007078e0b5c0888247075a147a081c7330e6a289201fc0050336000c0038037007e0a140d3824905020c9c1ee86eb0dce1c84127853f06d2040c425803d048e08d2127c111171a213a124c03f0206066c4258037000a00f41b58b57048f179c29d81550702025c244905a8207066c14280050b9a173c05a820f0c9a040c1a4831e8417246c4f88563169d00fe002803d007e179c10585cf0236083c0e78714841700f4002803f0a760e042f38489108600dc5248649212e0f1a057c66f040d00fe01e803f06ea20a430b865f0e2a046c1c081cb000900fe002803f0a7e082c1078234808b000c02282af015e0baa105c005007e14fc01e840306061c9c12383810b9a082a123c727047a0d24122c64708fe193211ec075007a1b9c38a865d0c8a11ec31b420b816a07861a4864c807f00fc0f0820b0606001410781cb046b00f44148380841f046c19080b4831b0cb40c6420b803e0b7201fc20b0006011c01f861484171c9c1b481e1000a00f410586a50a7a19849c583810e2a046a105c36b000a453c30c41e1800a2d8c30c41c1875a13f427f82ac826b0bf405a40e5826a039409641b78b8605e20d3c0050336212c164886d0fca0a0435083270dcd068e486895511ca26640a18334833f066c1428991134e0c2c4f64085920a021444741998c120fba0aec3250345055629d848b070102d600285c5165101e629e853f0d4a04442214075800a00f403c80750bce14ec24583810b9e066408d40ab922226a404589708143058c6eb86071b5901d603a8079015602d4002803d0142184c29e81478702036e2e687f0814301d403c80ab014e036c00280b5007a0bb408d83810a7a18640ed853f00da14e4050810f0d0601c454081550a46008402f8037149e08d40ca814707b20c1431e815d132624344c8899f0b8207020aec0030736))))) (q (q (q (ReplayFast.packedGroup 6 0x184a0c6d267086611642cd809b02fa15ea0c3d1df0a820e020bac0050c0505c619982bb075d05be00693c082cb1744084818282c314fc55341538a7a121c55341518a4e294a038c071231d05362e08174828f0b2c415414588ae0e0209fc455070104f691481810baa0ed209ac1351fc215847e841358aba157c7ec412d84c240d496841298ad20e02093c5d500c5048e3318614806300c485d411f8686053208dc5250879040e15c82a281db039c11840eb8b76214a074c2bd13a9039e07a9362815f129c05740df8b1626aa06dc5d7027d03461a281b6818f0d440c340bd86a2169205bc5430d8102d600c8778815b15042ce40a58d6a19fc193934a809b01340278e7680f314640964075a66e39fa01fc059274d00de35486a5254e14642e8853d070100ce2e3866480430d541a78110800b008403c8005006614f429d80298c82184a010c079007e0014019853d0a7219fc380868300ea17b40e6853b000617e4338853f0a4600f4003819b006e254c4c288bb12ea0b1c0108977085a10dc1f6805f16ae09fc0628861112211dc11991c480430014019853b0a7214f401f868300422d5c0c94021800a00cc29c803712f6163429d8975071a14fc45d853d130a0b1c01f8667018a1b0c0a280210052217c49b403780f200fc00280330a7a14e433f8701006e14fc056868300ea17b40e6853b000617e433885230cce00f4003819b0d920294168827f10be031407280210086092c30983030c7a0cc405b80bd016a0d1c063895d123627b44f889bf04522d3c39a80da818f031c4f18a2701a2282a063c731018e245c4ad89df137a2d3c11480db858e0c2483c40c7818e24b449080d1858e29c2063c7310b862d3c3c2887b140e1d1416386b2817b02b445888c7119a2b7446c81ff119102de0378436816b02d4093876f21c221d442b80b70d66289a05ac2b9058e26da052c005006614ec0e5408583da1f5203cc03f000a00cc29e85390d0617b4001853f007a021403c8081014a02d43b391250c9102d60528005006600fc29e85390d0619fc380808505a2092c8328302814b0014019803f0a7a14e4341867f0e02021403c80810a760ec484b80cf2422015400e809f8c122d1a03cc005006e01d4019803f0bda073429e85390d0619fc38080850a760ec400185f90ce200f4300800703361b24309861916ae093413f830301ca1c9c3268119044601e4054857500de027c05280591496351a052cd231a4e0fec105409f9a9a016469540858a76000c29f853d00d7010c080403380661984035407f920a257c043888e80d700cc0358081000a00f41c080a5016900ce002803d028e031c1f0800300ea02142f7806b0102191439382eb018e120c03d83f120b200dc03f9097055623d401f81cd00660014003819b230249c428f80bd0222027c09e82fd05ee441c36e81a912ba27941ef843b14ad031e0198616810b00cc002803d010901ae0198005007a01ac042c5e70b9a0b82035c005007a021406384850702173c03540c7810a00cc002803d01b60e042418616810b00cc01b8005007a021407980c701b6055430b40c7806e021404d8223007a03cc2468381016a083c17e4085800a00f40428381016a036c052c583069242da042c03f00ea4efc1f8803d0006066c33090590c8a1924393909711ea1f8c155807b010a02844ab80c702da027a050c1f303de07c463a4085833634cc6a48d4d02c231c203fc649091a033203bc1ef03f23532019c037000a00f40cd803300ee173409a83810dce067c240847f08f61114323909710ee179c001807500f600fc38081cd000a00f40cd83ad0086184c5c186c10cf2147c094816f013e01fc3048cbd00b6324a03fc19b07be070c6424077806600f42f4838100d703ac05a4033806e001401e80070b9e1c9c390841b070201ac11f8643044a0df4524803305ae044428f406b807a00142e783810fae00dc01e80050b9e0e04189803f00ea0734390841b0e4e001c001819b0bce18f4240847b088a112403d91270a3e044416b806b0f520c0c094870100fe027c04283d114ae01dc371831b0346015c636826118e501de01b803f00ea00145e5849d00ed02164ab8953010a031a03fc03d02d101ae001807500f600f41ba816d06ea089c003803708360444001807500f600f400285cf0702119401f81cd0cce1b2404f82fd00d6131c88386dd00ee2414470895912d605041e24077866a01fc36d80770352246a03fc003137a270c4e782d9137d01de0a0890f0db501ae16b81d9027900fe002806b007e173c390807706f2028201fc07f00d600fc01b800501a219342e6813480ff01ac01f8037047e01dc06880eb026901de035803f006e001401e85cf0e4e1c840d3838080d7066c03580c5050a00fc002803d000614e429f853b021e01fc39380a50086092c03b8225014e05a203bc07500d6066c0628285000a14e429f80c3006e02b40528021021e00f403b830502d5030e4aa88b701962582056c18b031e22c2052c0050a7e00fc0cd806b018a0a1429c810f0a7614f401e885f06e605aa03bc07f0e4200fc39392ff000a14fc29e819b00d60314142803700ee24344c5899d117e25bc19e80f70e6a08a43ae4077800e00dc002853f00fe1c8401f872725fe04440cd806b018a0a1429c810f0a7614f429185ed007a) (ReplayFast.packedGroup 6 0x1a3475480591f090006002828700c2073c037803d0b8a15ec24e89c3000e000c00081350066179c22289bf137a0e041c684f71e8218247dc406f800a073c09a803d000e01bc0c485c7088a15ec1b08380831306240378797032d06de1068959036e3b9c8b58f00836f06dc7c081f9198906de0f881ef19b5065e0308005050e27044e281cf00de065c4de83a3260d06260e7806f032e00141438061138a25cc09a803d000e066c2e486430af60fc44e084a1015a150c4de81cb0fb20e8c1ef80f1841a2562037c005050e01844b981cf026a00f4003806f0b92190c31f857b07e21284056861280df00141438061138a25cc0e78135007a1a8c0ab806f0b8e11142bd8381079200a2037cf4d076a12ca030c1cf026a08f4037818900c20fc40fb85cb036e03c4351835f055a0a3c0df40f1826a0fc40fb85ef039e08f4002803d003e191430582470c5648d43898b1d0d6a0da415580f0848f0ed4002828704f200140ad82470d9a09bc5094247942a0e8c4f140f1803e073c11e803d000e000c0cd8679016e03c454f810f060236ea0dbc005031201841da815b12f20ea44bf4061831201bc0e7823d000a00f400385c7006615ec25081b713121b344c382470a8619dc1c0923508fe0182123c18912fe01bc11e86a3058206fe75482f51f0906de00281cf026a171c003803d0af612840c384450702150c0144189839e04d411e8005007a001c00185c50af6127400081b7031200cc2f38257088a0e0429e8028831300f40e785c5026a0624037800507e21d8412383810a7a0ec40ad83f70c02184c30c864f037e09cc20e89230c4e07c45254273807a073c2e28381000a15ec0038003093a00045278436848f0fc40a9c4850c8901be0e78135047a001401e8007000617242bd8247093a00040db827307e201bc3d282330d360682037c135039e091c11e803d000a17242bd80070006127400081b704e60fc406d809b1212054c7458d4302820334471848700de02a20a9c23d039e00f400285c90af6001c0018247093a00040db8273026a0fc43b083b102b625d41dd80db013625ec17a82e31a42033424380a902a601bc0b0898511c6216c45d4273807a00142e4857b093a00cc32185e704af25dc4bd838d12e9091e0e7803d000a17242bd8135000e12842cc815b03ee0fc4321897f030e0e9c4ba418788fa061a0fbc005039e00f42bd8007094216640ad8189026a066c1f680ad048e072c3ec81f712460ba410681f90bc5091e00281cf000e12842cc815b0336119c25c8285049a2d0a0fbc0050336072c3ec892305d208340fb41cf826a091c99081ce848f04d4016823d000a0a1c123860104ae271c17a8a4a84af157c3048f46839f04d4016823d000a0a1c74f815b1f8e157c4e3402d800e00b42524135847a00141438007039e09cc09a827704ae214413d8e9f05423dea13dc007094614e401e839c84af073c13b813504e608f4002828704ae271c0ad8449047a04d412b81cf04ee00f413d8273000a0a1c4e3815b054604ac303805b1d5109ee1398005050e073c13b89c702b609ec0ecc03d03b109ee0e78277026a09cc11e8005050e001c2e684a504ae271c22d815a84ef001401e85c70af904d61398005007a3f1409a82950afa0a7a139c28d039e00f4003800504e621442e6857d04f509ce002857f04f604d20e7c005039e15fc09a82a30c1209ca09ac0050afe0a1c7508277026a271a139c23d000a0a1c01e82a304ae271c0ad83b1076a0f3c095860708e5073e11e8005050e001c0e784a304e60a7c14e89c1138e15841f48e9f137e0a5405683b0853b001c25284a30a72001401e815b052a0a741d842a3847a00141438e790542007214fc005050e001c7a28fc504ee2e4c2b28e37055a3f5c14f89a2851b18247a24273839e09cc13b827b8c02292c11e8005050e0a841234277847a3a8417a8f7c84e7073c0028287138e182411e8f450ac239e20e7c005007a15f42e485c5052a0b0c0e78f450c123f120e7c23d000a0a1c0e78a15138a056c3668a1304ee4d0c3028472839f073c139426f800a0a1c4e789e10746056a0e7c23d000a0a1c9a1827704f2073c13789ce839f0014143823d04f20ea47e586f1039e3f2213cc9c113fe1b344fe4277800a00f40e7870c84e708f4002828708e609cc4e089ff0d9a1a5c34589fd135227ec16780b684e70ea43038f4284df0ea40ad426d807a000c843839f0a7615b2126c189047a09dc17a824d06010626002819b03123b9a134c19b050a001c001898d122a271409980f91aea29ec70642578ab61584751424f8c12056a126c26d1d4d09260cd8285000a0a1c0ad82731319091e3048e78848b001c13884fb00c6044a11ec0051d5601647c3423589120e02119c8b30ade128a0a2c447028908c62468098844f0fc41f984450251083e1c0853d06c1082e2438d5a82b7056c7bd93011d1d056e0ad81ff05ea3f3a0adce9f05e23b0a0a4c3190b1205245d7850b02b507fe17984528257143c09541f38832103c553880283db001439f41e189fe0e0201bcb81006d076657483910765073639782250c9904a62b7812883971064207838083874b340dbc1b705ea0bc474e41b7966a3a320d4cc2918a601cc61d4077814231c403b8d32834f0ec41da85110ad9068e13c8302824b0b1c09241938a7a)) (q (ReplayFast.packedGroup 6 0x245406489a301ee02ac02c80ef8002001c70280ed1a1a10ec2b28e02815700147168dff0ac238c2039c0bb0186011c0008005000e01cc2a7807b0156032406b801d052e26a4488814f1d22347c74d843b0da2056c4dd82950aca1e9206bc0070a9e129425185390002001401e82ef05e23b346978e89052e26a448883e90876021c4d3815b112a121c36940ab80f6153c0618001000a001c07782ef05e23b346978e89052e086c055897901ae0ab2077c07b000e153c25280c30002001400e829701de0bcc68f88bd015503be03d8001003a0a5c2a780c3000a001c7d48d531d3602ac0a782ad123e035e2b2843b02b501ee000800500f60bbc1798e3080f700040028dff05e23822039c0bb0186011c039927d00f6032c4fb8927010e228c06b808b1301035e06b91f30fc5035e84b88f500020014143819b04860464112874d021a441c14040cb800a00f451e407b817612440238005007a001c25283b50afa056c2e4864d11ea425c322811900f618241a6407b800e000c4fa87b713fe232c29580ea80e702ec06180470002001401e80730afa17bc14a85c90b8a056c06580d700f601ba066c14b12fd032e05d80c3008e000400282ef05e23b346978e89043610ec03789790193160452040738176030c0028007094a234449380f71366160490580728187001c57f9229094902ee023809924be2bf40bf4099800a15fc1438007000602644e38915015a01ac05a85610173157c9b540b5816a15746b781731cb502d66b581731ca901ae00282870afe271c056806b2712156c9a440ad800a02a451b8e9a815328d40028a2a813300142bf800100fe02641798fa91f6238c46a9855d02e6249a04cc07f00c200142bf800110ba3a6c6ff8e911a3e156c14b89f7124e26cc0458581043901fe000800505de0bc4035c0551a5d0186002857f00020a1c36b801d138e0bbc99c404780020014143803d000e0fd4030857b216a17242e583b5022601fc3548047003a085c4e289af05de03b2023c07f008e001403090b5000e0fd401e857b0b96044c000806f00d501fe0028061216a001c1fa803d0af6172c08985c900f71604039ca410c9901ae00290b5076a0fd401e857b0b92193447a90970c8a046430586a9051e0b9a023c00500c20fd401e857b0b9219141f8800300d6010c1fa803d000a01842bd85ef008e092c05c8417216a001c2e58113076a1724000860d0d460ab4147807b1eaa3dbc71380731d0d01ee0038113055a0004173806f8b5a0a5c0828aca80d7011c002806107ea00f42bd85c9033621dc3264047800a01841fa803d0af617241f88003008e01ac105864c80d7000c023800500c242d400383f5007a15ec2e58113076a17242a7819b072a186430b801f0cb601bc03580b5041a01ec03b8339181d01ee0cd820d076a033403f88f502320f7c08a86a9038e01ea037c3b5000200141438a3b0352033447a81190d52071c4d1807b02b501ae0008005038631946278c2f14da319a030c3f507e215bc030864b007a000c1c084870086066c242861710ee1f5a030c3f1007a001c00183c900c2119c07284bb108a475429e815f078201aa030c3f507e20014003819b00c212e4250853d0d0619fc193925d04fe18ac36c406187920ec400283f50ade0914030815b0bf20004003800303360a1403784a11686150c128807b055a1604351835305520b2c0238b11072a22ba03dc405135101be0cd828507ea15bc12280610792001424e84f900de043c59b836906ea0732037c2ad076200140ad800102c626a41d289a480c30f241d883f50002001414380070006066c4de8133138201841428249131a0e8c4e2849d09f2270c15680cb02c6268a030c5f90002001414380070972128411989c30a7a0ab433f89a30992058c06488e880030014143803d000e04d40e7800104260184037807b07e2192432684850b92497c1c0857b03ee09c42338245094212e4134407b800201bc03081cf026a0014143803d000e066c2e380330af6089c250827108ce12e41228063050a09a41268997117e243407c8e1b1c52086c689406f826a11640308007039e00f40028001042614c42bd84a1026a296c14383f1013207dc0568487137a27044e283810746119c25c824880c3000410981cf026a001401e85c50af601bc1f680610136036c3264061826a073c03783ed000200f400285c50af6018424e8213000e000c0cd86490c9a12140b08aa704661cbc1b4836b00f60a0413f867f01ca18ac58e407b8002073c003800301de2cdc0cb406f826a499c0e7803d000a17142bd8007000201bc1c0827107e2179c030849d0006184c30c86630152040407d80bb01de01ec0b48196815300141438135039e00f42e2857b093a001c000806f04660e0427d82ad0426499c0c083f10bce0184309863d06b6198c2fb8619000609c40ed8043060602a40d087bb02be0c940c480c31d16014c6a140c38186084c0ef81b11386032c4c641a1800e000c07285fb032f043c0c4cdbb1b5a086c683406f888a0fc2030c53d044e00f42e2853d0702084c1f6830e8003073c09a8005050e066c030806f0b8a00041f881890a7a07cc3ec81b6831301840028287039e01bc09a800107e227340c481a1154d06260e7806f007a00142e2857b050e01844b984f909f61e9415689d11346) (q (ReplayFast.packedGroup 6 0x161c1fb864313a20d142db9097008e00f4003806b04e22144251839d0bce26f40f38031077214cc3658ebd139a273c0418b83016d019e002803d0c36187438989ce808f00bc0008005050e00f40038003008e0bbc042807304ee021c4e3848108fa11ec4de839b137e02240d288e900ce01a447a816b01c2128c0e889c280cf0014143804700020bbc039802f04ee271c0428087090211fc4e5847d000611ec1cd89bf0112001c48a85b7034a23a42c3889704761cdc0c88465007a019c4ac832902d605b4070805f0946270c86c87b109521f3a044c02f010a01cc043847f24be46bc3234073810a00bc01e800700e609c4222838080e70214000804705de0014143803d0af601944e383810a4614fc2a2854b138a270c4e6849301120694474815d00e61a0c33680551ad902260428001008e0bbc002828724be060406389d101ea03aa042c047005e1154002828700020bbc01785c7138e00dc04282a1017102160178037000a0a1c00082ef0b8e271c02a8d6b0aba1f3a023c001005e00141438047010a09dc05489c705e646b47d44087807a0e04231853f0a920eca042c001000a021417993a2810b00bc023806500fa0014143803d138e04fc0238005050e14fc2a289c51386124c6a5407d8b8e0212032c005007a17bc2bd8ae2808f00bc002803d000e09c401b8381008e11142be4047805e00f40038271006e0e0423d8005050e066c57184a301860694032804700e61cec071815d05a62b9c09788e911c2243c4914073931a24340a7899880cb0004002828703364cc477b8eed0ac2271a023c00709460004002828704c2098c02382f3138e23a42b080e11b81011e0028dc9098e3eda01bc007248900be0008005007a066c023802f006e01cc043807d26620bbc17980650afe03ec161891f028223bc0ae80e1132609846e44087805e0014043815b006e0004044808b05e234bc21d8ecc8117347c21d8e908113001417782f31f5210ec6a9408780e600dc14a83b50ba2144404c4073806e00bc0238001000a00f4039807d05de0bcc7d48d53087607fc0d59181070101f601b936100fe00ba039c03d000a00dc2be802f13ee01cc03bc07f015901ce01e8005006e15f403289f7005e011c000800709461294138838100e63a6c6978e89043625e42f48047007a001401b857d0186001c252802f24161e9406b850d00f501ce002800700061b4436789ff13fa482c39d87b704a2264a032c9f7006e00bc023800105de053c05680c3123d00de1fa83f1005e011c002803702c202141da856f0b92172c0ad808b008b00040028287000e1aa408b807b008a26bc07681bb12490116000800509d613bc42e82ef1f5d00de1fa83f1005e011c002803d033617bc2fc8411090a121c20784830af6083417483b102b6192447a9097143619140b687a506ae0df4022813b0a1a01f42d58065067100be0238005050e066c4e0802f07e20fd401b897300ee021c0428411081e01cc0784087805e0fd401b80c4810b001401e80070af609c41c0407383d20ed41f8819b0822121c207848300e601f203bc19b02c214fc0f98411090e083444b895900e7022403b4037805e0fd41f88005050e2704023819b11ea28744ac80730c8a00dc242816080e7001c00282870006286c48a803d033617241ab857b0fc609c444b87d90396021c03b4037800a0a1c4e28007000600bc1fa8a1b122a062c0cd88f5143a256400089d100e61cc41a289a30d52045c07e86970e3e05647138e17110207ac1458084805f001414389c1008e00f40038003006e2454017857d019608542e489c513a2037c03989a30d52045c07e86971539037e017803d000a15f4062c5c90c9900be01b8047007a00bc29f80c50b9e0e0406f803d0a7e1f5c1c040df8b9e001484b87a506ae1a6c1be803a818b011c017853f000a0a1c4e389c1000e000c01b89150b8200f44e8864d068a23d484b80730c8a268c080887910fe41443c780ef013204e425180c5220e038c0708711131a23a42f080de8203001414389c70002001c38e90550d961a2414c868d139e1b5c4e680b7094503be07a909711ea0d140028287007a03440a680870286225c4748241224a00e48a6816a805f001c01b84a50132045c04580ef000e129401b8099022e1a740178a4114ba048a017c0ef008e001414389c1138a001c25289c7076a00bc1d189bd0a9200f4324872b046903be0238007006e12942138098806f001414389c1008e000407d80c300c203bc09e922902fe27141a889a3006e0a5c0f18a9c81df001414380fb138e011c06180ad24be27444e08109020e0ed44e286a9134600bc34b810101de1dac81341019a5a10ec76540ef8542157c80c40c3800e030c08484a4808f011c05d80ef0c9903ee002803d0b9615f2077c00700420ff205dc005000e497c089920b0221022e326807391ea425c08c8644808f011c0028287007a001c00180bb0922030c0398133122a022c4e3857d019617244e289d101f214ac32680c901d703ac4d1408b800e001414380c3000624544e080fb12e6022c0778d531a3e15846a440ef800a0a1c4e080070186000c48a80fb12e6022c2a784a5020204344d180f701de04561508d16821b001400388bd094904064e089730116001468d80f7117a268a07dc54f000e001414380c30006) (ReplayFast.packedGroup 6 0xeec06a402182063d541dd8f5e801f00141438043004200bc01e85e70b9a009422283810a7a003c0148972801f00141438043004200f401785cd004a11141c08539138614f42f3800312724c8401880070266003c9148915008e268c07b89bd0002014c28e831d005a0a640198e1d071a26fa029c9cd0d121a9431e89cb045e01aa023c031000a0a1c0018007008604cc017803d0042179c4de8535001e48a448a85cd004a482c06482ad0d3e27444b98689139a0d0c2e182c7088a41541c0887b0a721d144e186af0982199c3cc80ff1319010e0128001000a010c17780730c124c840ad4043804a001430093211496056a010c025005e11540128031005e0014143800700c6008402384a1030e010c4e28049137a014c00783a700aa3452029c00f1a22014c6ff40438062001c031800f00f6010c06480cd00ca001401083f902b50196000800505de01f2023c021000e00c40318005050e00f42bd80470092056c03284eb141a24940a7808280cb0004002885d05de0bcc7d84049800e000c0438132808f003c0178031000e018c01e802500ca0e0402380490b020324002857b07e60a1c0cd807b00ce105c5808aeb041a01a44ac80a11a21019e03386a30c7a1cb415482cb0c2901ae23a91dc80cf001c001819b003e150c35b89c3109e2a22024c6bb0d4d011e01e80050af60084003803100c6003c0008287055a010c03d89c7134627140768217060e0a642af8e60808716b408288ce80434c74012400f806200bc003807f005e00f400785e7101e003c01785cd0062001c0248111030a0db41b5803d0bce0e041ed853d008d003e01785cd0062001c0248111030a0db41b58369007a179c01080bb01ea00941f38001000a0a1c001819b03ba010c4328481001e2bac1c0827f02d6017c12285390a7a1a0c087857b0c2617dc38881210e9a065413581ad0b6a081c0578799029223c2024c02f007a179c012803100060124240847f00ca010c2868617059641ec1b692fe809300bc2e6803d0bce00841c0824509fe140429e804905961862024c025005e173401e80050af60fcc1c0853d0a72179c0018939050e001c0cd82ab06d20db402380710782039413f868303320922023c0310006066c02181dd0c3100860128031005e00f40039097088a008422a81850702044c088850105550096018802f000e011c02485ef235e00940338112804b00bc13b8031009211f400184810086011c0cd8877072a00940028287003a316461d82a118a1019e84b800700420444155869f0d1d009601780470092112423e848104ee00c40008005050e03240128297049e268a024c047005e190401e80490bce17340c983808093019c0308005005e011c321803100020a1c00380490baa044c064806f0d5201ec2fe819c8093019c030802f008e190c0188001007a001c231807700c60ecc1af82ad05fe01bc147819c808f00c4017803d000e011c0338061009201ac03fc127022501ae2e681e108c5019e0178005007a001c01b8851147e118a024c049008e00bc13b803100020014143803d00d60a5c044807f0bce1734231838109ee0704033407f800a0a1c0178031008e01240358001052e022413b800710a201fc05688d11366283415680f900ee17544934089800e000c09989a3055a01dc2e685d5010f271407c891480ef00f4231812b15261a8a035c02f04ee0014143807b12e6271c055821b1a2e34342b08d1a8093011c017827700620014143803d000e000c2f2925f017628b410084a300c2012403d891512e6271c03580ad016a086c08a4049805e09dc003803d008e17945168201094601840008005050e0a5c024920b1346019e03b89b2809300bc2e981d8808f00bc13b80310002001401e80070bde17e4240847d008e019c05d839d010e2a54012804910a201bc03040258006010c0028287000e01ec3838133137a009444b40878d1e00ba033c067005d01f60448072808f00bc23f925f0c8d00c601780310baa497c8d78047010e019e23f8646808f019c0178047011500c6023802f006201f4045c445007a04fc00e853f0a920ecc3048e8e80fb00c4033c055008e00bc0008005050e00f469782f108aa111403e8381005a271c29f85451a52271424989c28063011c0178005050e00f4003800304ee00c40458915138e25cc0c585b7068202646938d2f02ee2d542ad85510f0e1f3c01b885100ce021c2f38d2508ca120423f89bd0fa6225c4e583bd0145026604c8031000a0a1c0458973005e01a410d848100c200dc0434099800a0a1c01782770116271c01880471a3e02b403480370902021a045c04726c2001400082f126bd0226178821b1a5d00c6023802f000a00c4033815b01071824039c001000a4ce400e406788b611240434031805e1904002864311ea09dc143803d000e000c0cd8915138e27444e5818b0b6e0d14039808907ee161c23880670106225c01890bb0d9620f44e787f70e26102c02f879481130014143802f04ee271c4df847b010e00dc22d8085920e0182039c005050e00bc0038003122a011c03989bf08f6021c01b806a80e70014143802f0c8627441a2818b0c82272c13b89c70b0e11c40418073112d020e32189d1212e23d42408241019e021c4de89a30b9a05444e24073800a0a1c47a802f0c82272c0338277138e)))) (q (q (ReplayFast.packedGroup 6 0x10fc0bb83e70aa615f44e3402f800a0a1c01080230c861cac007803d0b42036c995857b216a02144e34023800a0a1c01689a300421a2400780070006274435486a50e62008c19f801f12e608841118303060a00bc04681650126225c09989c10c8a415c306893d08de0ae444082370fa900be002828713a2008c4b9802d00421a94354853d13460cfc344800f0102000401e800700062454079819f0b8602441c090551382141443f90b50f1e018414b85f4805b0084344800f010200141438007000600bc1ae802d139a00cc9058b1913a2245401185c312e64154111887b10fe1e3c06880f505520b349778132805b008400282870d3a00b44e84033805e008400282870d561a8c01986430c7a25cc11789ca8067008435586a30e5a00bc0078005050e00cc01482a901360b2c31f893d0472272a019c005050e270401086ab0d461cac4e28529005e1a240078081007a001c07a8043137a00cc0188113149215241c0403392e61924115860f127900c60078005050e18fc04689cb0476225a017c0210d1200141438007000600bc4e8920b0d3a27144e68031017a168409982a500660b1c0c785a101ea1cd429480210e5a1cac344800f01020014143803d12e602c41c08039138209d42dc8303060a010c4de83c90a8215ec0c689c3138e018424980ad09e608643ea8814808716e41d18035102613d201cc18f0b4203d439a80210d12003c002828708b218f404782771396225c4e3847900d6046c4de8541138500c60028287004200bc4e8869d139a482c4e28529001e1cb400380310552044c021809b012a18f401c861480870084344800f000a0a1c321863f1382025c4e5803908d624f48ed88c48063001c002828700062454010802f13a21a744e6873524162714344800f0102000415982cd059204cc024898d00620d044b980338c8618fc4e089cb08d64772018c5bd031605e43c587870ee61f2c12e8840805f0084344800f010200040028287000e000c38b8731004625cc111802d139a1a8c58c89150316170c1a2905510f621fc43a87450f1e034407a82a905660b3416487cb0266263412f8b94805b003c0028287004625cc11180210d1202040038003003e1a7c15489c501ea16ec016817d122a0d149a8402d8e2e003c002803d000e00b425284a10afa150c0a283f102a604a2016c00f225e0014143803d0af6271c2198a7c80471c5c0108689001e0014143803d04260d0c058864d08b2118413b8381138e16d482a887b0e8a1aec0028287001e00f4230838100421a240038003139a1a8c29f87ab026500860078001000a0a1c01e80070336008c56b89d1004225cc91e80b10c9a0d0c1c08459011e148c13b8897138e0644116802d13462c6436a89c510a20acc00f82c90f3a27340ab802f131900b6002828700462b5c4e880210c9a003c22c8277138e16d44b9803d247a02c41c085230686191c000802d05320a2c0da9055127a21ec30687450d622732016c005050e008c56b89d100421934007845904ee271c2da8973011e225c11680b1247a020401e8007023e0184346820f13990086011800f00020014143800706aa008407a82ad0306268c2e885cb052e271489784a5042d008600282870046003c04989c1011a225c2368081000e000c01082930daa0efc099801f127a273411b8316804300141438023001e024c4e0808d15ae2744040803d000e268c0168a9100620e0490189bd0042271438f91b900690086002828700462b5c4e8833f000e000c0848021026500c6002828700462b5c4e8833f001e024c4e0808d112e11b40c885bf0c8a1cc40408489090a26f41f889bf01f6271c2c380bf02a214d44e28109118500b6002828700462b5c4e8800f0ba2172c0be89c507ea1a5c0ce402380020014143803d000e000c48a802313a200c432187a506ae17b42e785c910022714016835f094a0fd44d1821701fa0a640ce4031800a0a1c01189d1000e000c48a800f000200f44b9809b012a0c4c22c84610c7a179413b92550e5e272c29189c713460dac1b6822f0b6e009407380f7037614fc4614025800a0a1c4d189730682003c0408001000e000c0cd81790f161e343b987af043e0a2c0da893d0072077448e81328047001c0028287000624540078081007a1c5c2e18345006200944d182ad01ea03443c6878f0f5e21fc38e802312e6026c189864708b2118413b8381138e1b2c4e782ed12b208a410f8033138a044c2a58156806700f4007846107020014143845904ee271c22f84fb120d008e0038005050e000c48a800f010200c401289a3055a03d4068878b0ee61e3c1a287310316066c1a7835f04420aac97f810b06e6007c164893d026627344c68537024a03a4876802312b223a444b806d041100960038005050e000c48a83450b861c5c0078081000200f414d86970d1a03444e289cd0f1e14f400f887f004a03cc0cf8091070217141fa81008063001c0028287000624541a285c3001e0204000905510fe1e3c068817701ea0ab44d1829700b20072017c73504c6096c852402d800e45141564029855a16841a886a3003e0aa2012c03d01360c4c2e68380804303d40008005050e00f429184ff0a0213ec29c853d0a7615ec13689cd137a271c34680210052009475a90050abe3ff2014cec1202a157c80740258572) (q (ReplayFast.packedGroup 6 0x11c51940818c124eba03ac60900e9014e02e805280c70e240314039a2f647ac01c40238cb645bc31a922d24560cb4011407f80b23a7a03ec05d1f2d01ee00c837e80f31ef4144803280ef4e8474d40759f2e01748034073814e003495a4071895e4af2037cac9265e0294389406d88422212035c05d18fd00e601c916e80d301546af4067a6f632f40278f3480cb4de47d3406381824132025c04b00aa32d2030c0590009015e02b805d1a89017e24e807880a7013c6754049805233aa021c0430056016c01240438c1200ac01280590056010c7ca404780b20092022c6091bc1010e1c28174807b18247bd40138706004a01dc90b0032105c8e383f307960e6a000c0150001004e009800a80730e740d34037a31247bc33a4025804a01d201ac4ad219d00ce13082528003000482140318002237a017c001099500b600093c08057000465d40298002417a013c0012071002e000800a804b000400287910c124c12010c0010e7d007e1b187fe801f05ec04a4005800a001e00090e4800b39fc007933f003e39ac0028ead000e002475080211b160984256937726ea4ca470282890eca482421a402180020024101400f801e39fc00fc0050012007c748400f800e3a8499f8c3f1d5a39fc73581c500423b24255826306ee003c8588eb9239e3812010ce6b1cfe3a8499f8c3f038a00849238259000a24c4158402386e64172010c6b505120a5c3538e050a2a001200fc385000242fc517401d80021e42003c007275a3ae2003cec5000e142499f400f838a0a5c9234007a25e4c32002c6091d71000e0b78001803a0084007802f003a00840028031006600740108005000207140138211004900060018023001e066c003800110d6051c0be87ea8003001c011823f0052000c0198213003a0084000862900f60a5c0de88c10f421ee426f802d003e0b444db898b0a6e09840158607173900ae00e80010042001c011823f0052000c314807b052e084c0de87a30ea20edc007860f00560274133402d8042001c011823f003a0014016907a80530b5c379400780060074010800f0102000400389430052240419b803505120a5c14c85f500f61e3c08b887f0b9e415c4a84035800600d42f6801d0042001401e893b006e01ec0d3824e806f0074010800501ea0ab4989824e80530074010800f000205f42e8807b00520a5c49d403592820fc44a180030bda00740108001000a00d401b82f3007100de00e8021000a00dc74840399f5200de1f4894901960e5c127403592820fc44a180030b5e008400780810002001417282ef05e23b341f48949019603ec2e4890112a21c243a581c880670084000800503364cc40b381f4804f008400080050e16139c61e4003803a0084002803d00060e048c0824e8007000c011800f0446009c0028021003a00c61d8824e804f00140cd85470c1e0f8c29d8645028e0362001c021000a00f4001801f007618641c083d30049000e011800f044608840108005007a000c0cd830300620234098803307021984414848324ea0ba43ca820d12460c3402780268067008c0078223000e00cc30c853d0d76152c15580dc8067001c2a392030a76185436a863f0d4500c6011800f044600f4003809700660e0401882ab0552140435d81130a921862019c48b105100c6011801d00420004018853d0d76152c1af806f00f500c60118021000a00f430a86190c7e0f4c0aa83c9008a056a016c211049d009e00e80210002001401e8027038a185430b854707020f843858c3c8047008c0188648804f0084000800503361142012c02702b5008e00e8021000a00c401183b5049d008e0078031004200b403d809b007a00940118381000a140456b864c80630084007801d005f001422f824e805b003c0118021000a00b4013845f02b500b607a800f0262026a013c609003b0084000801d05de01ca011c00f0042001401e85ed247a026c0a2845d006e008a012c47f0461008e12780608043003c0028287007a001c010802d00461cac396802701620e0401289cb0c7a026c2d08501096a0362012c005050e0084016803d00461cac007802701620e0448c89c30a46268c4b9833b0d12020400080070006193c117864908b209dc4e384a300c20a5c0da893d005e225c047824b122a16dc0bc80250f16007c1688745139a13044c6402f800a0a1c01689a30002003c013864f0c921164010803d00461cac05883811232001c13b84a300c20a5c4e3873713861cb4344809d032211e421c811b0a022712013c001000a0a1c01689a3001e088401080230e5a1cac01780d9003e0c0c18280350c7e272c39b80330062023444b8191010200e449e82b70fa20a4400e803d000e12d41c0819b0eae028c41e883f004e1d6c82489bd21f6120c02f81ef0f2a03c201cc0b320f500d60028287001e00cc0468897007a0084011872b005a1cb401780d9000e12d41c080310c8627044e285b90c7e272c23580810ff60b6c01a81fc8067001414380230c86270401789c50b720084395802d0e5a03644d1800f010200f40038003122a0cf407e81790f1a1fec01a89bd0a8e29241c0402f800a0a1c0118643138218fc4e5846b0e6e0084395802d13461a240078081007a001c001869b139a0aec0178915012e062c2e0833d02aa26f45338533109a215c3fc8787104e) (ReplayFast.packedGroup 5 0x3a22001c0090005006600c806c801700240054039807600fa013c009004d009602c802b004900de03d806e8063013c0058cb880534eec73e401b9e760164742400d84aa094c339811d02e1002e006800b00360e1c012805b070e4cf200dc01b000e0e1401e401b80860e241c283870afe009414380310052006c48389c880630e241c2838700e900a61438387071215fc1c2855d049e2722011cd3b00b2347200dc2ef05e63ea200bcf330023010c7cf400f80aa2c8a003c01d0c1201fa000c02b0002005c01880108003001c0078001190e013c6e04011800e0004022800f8022005c018800e8023001c028800100d5003e00380010c1249e2003c01d0022020401180110036005c3048fc51f2a075401486b506da1cb435286a305120d1c153834f09c6391c007900d02ea001c0f68bcb1fd6401c2a7805f095a41040f2897c801f006c00b802303aa00447e28f95000240ec02a87b51ac641d4007937d18d100a600b81d503f600a40d981d303450046304805d1461003e22081fb040a0044053800e8037182400d40238056011c01b8023002e00e201bc0470002182401b801d1b7d00de01180010092011c02b80530002034c304806100c600dc0118017006100de304809f1f363e647cb82652242433c01b87df05be3e7a031cf7b1f023dfc1c290cf02ea3e1a030cf8f1ef23e447c68f8904ca0e1453981751f25015e3048053008e00747bd8f891f363e640f684b104ca00dc3788f9e80a7011c01180170c12014c1e68f9480a71824023801d1461012693b8a63040a0b441418327093500a600b80848023075c0398010803f12bc00f92dc802300440eb844117a6492c014911905a604da020c55b25f100a60d7924b22320102011c609003a006e0298609003a006c7ca400180c6000200dc609003a4e92002cbc51ef500061bd80010092181c00280431626081413e801b15be1824303805d0062402a002c0431626081413e801b15be0192000c00100ba0184000c001003618240188f968003008c00080490086006c00480570052081493b82590c1201a4102801b000a3e6a034c55b0956495c40383f70dde18e2014c55b0c1200a40188f9a805300248ac80291f31015e00d80398c12021a011c04300ed0016220803900450006002805d000a012402180071f1a3e4c2ad86091f12015c0038f79070a010c000912f1c56070c2718a6a800b012402180071f163fc47fc86091fd63eec0348385000e00048978e3f000a138c4d840498c12022402e80090036013c024408980360024043805100523322043c00900523e5202bc00700ad02160fd81ae801f088c00740838c12))) (q (ReplayFast.packedGroup 4 0x1ef400492d0801b000c00e800d00a2003c2ad8aa100823fb40138cee801b000c00e800d00ba005a007c007003a000c02e8010801b001c00e800d002a000c02e855b013e3e246df86b5006a2b642038f98801b001c00e8003002a000402e83e70086027c6df86b52752006401b84a70eee42bc1c7807910110006001801d0002001a004c1b90065001e9ab93210052000e304802b0012000c0188f30800700840018609002a00246d583a1082a3cdc0159353077612b4003839300361f7c35a8805215e125c891803a8013182401e40078006001c132801f095e181430491fb24721d943de87df00e220b40064007800e1824797805500ba013c0119353121632da003c609002a36b401086091e8e1824003802f273d001e0038f30800718240048c4b0026008c00780030095004e0108609002a36ac79b800b00ce004c22c90dd1e61002630480090072013c5fc40398042182400480151832314c0178039189d00be304805d00aa4d4c9cd802280130084304801500ba013c02a9353004600bc005800918fa4e6c65f402d80a2001200ac01d002900060008eeb0c12000421540158056020c026803d196a005473b805b005a4d4a01ec02b007d00c60138066800f001c7a04009801200c2017c009005d00b6004802c80270024009403b8fda) (q (ReplayFast.packedGroup 2 0xc003800116660012004c02100023dfa003d3070003000c00e8015000200240158de080030024003804300060074000802b20190006004801d0002000c0158f94800300040048003003a001c178804f025a07140158ceb001631a2004c0210006007403e8003002a007493c8001000e00343ff88090f26) (ReplayFast.packedGroup 1 0x4a001400180011989000e0018001005900160138005002a00046dd4005800a00047bc40058012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39846 : (runProg 6 (evenMask 217) (s39846,get4 s39846 0) p39846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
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
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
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
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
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
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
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
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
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
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h77 h83 h85 h89 h114 h116 h117 h119 h121
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s39846 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3699,Z7760,(R u65 Z21 65)⟩,⟨Z1138,Z4650,Z1138,Z1138⟩,⟨Z1936,Z6724,Z1936,Z1936⟩,⟨(R u113 Z2520 113),(R (R Z7296 u77 77) u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨(R Z1355 u89 89),Z4913,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2065 112),(R Z6906 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7416 u77 77) u83 83),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4190,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5342,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2225,Z7030,Z2225,Z2225⟩,⟨Z3191,(R Z7517 u89 89),Z3191,Z3191⟩⟩,⟨⟨(R Z772 u77 77),Z4402,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1658 96),(R Z6294 u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2347 u77 77),(R Z7188 u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3455,(R (R Z7638 u85 85) u89 89),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3759,Z7817,Z141⟩,⟨(R u119 Z1184 119),Z4714,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1963,Z6761,Z1963,Z1963⟩,⟨Z2750,(R Z7324 u83 83),Z2750,Z2750⟩⟩,⟨⟨Z377,Z4026,Z377,Z377⟩,⟨Z1381,Z4942,Z1381,Z1381⟩,⟨(R Z2133 u121 121),(R Z6945 u77 77),(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨Z3044,(R (R Z7436 u77 77) u89 89),Z3044,Z3044⟩⟩,⟨⟨Z587,Z4226,Z587,Z587⟩,⟨(R u96 Z1549 96),(R Z5981 u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2241,(R (R Z7071 u77 77) u89 89),Z2241,Z2241⟩,⟨(R u119 Z3248 119),Z7545,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4466,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1765,(R Z6353 u85 85),Z1765,Z1765⟩,⟨(R u112 Z2385 112),Z7207,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3503,(R Z7660 u85 85),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3842,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1235 96),Z4753,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2002 u55 55),(R Z6792 u77 77),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2823 119),Z7355,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u65 Z441 65),Z4074,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1426 32),Z4979,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2169,(R Z6966 u83 83),Z2169,Z2169⟩,⟨(R u116 Z3093 116),(R Z7459 u77 77),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z621,Z4278,Z621,Z621⟩,⟨(R u32 Z1580 32),Z6061,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2279 112),(R Z7105 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3326,(R (R Z7578 u83 83) u89 89),Z3326,Z3326⟩⟩,⟨⟨Z990,Z4522,Z990,Z990⟩,⟨Z1833,(R Z6441 u83 83),Z1833,Z1833⟩,⟨(R u48 Z2410 48),(R Z7230 u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3566,(R Z7694 u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3870,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨Z1315,Z4804,Z1315,Z1315⟩,⟨(R u119 Z2023 119),(R Z6836 u89 89),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7397,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z498,Z4130,Z498,Z498⟩,⟨Z1472,Z5063,Z1472,Z1472⟩,⟨Z2188,Z6993,Z2188,Z2188⟩,⟨Z3141,(R Z7492 u83 83),Z3141,Z3141⟩⟩,⟨⟨Z715,Z4342,Z715,Z715⟩,⟨(R u32 Z1634 32),Z6149,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2315,Z7132,Z2315,Z2315⟩,⟨Z3417,(R Z7605 u83 83),Z3417,Z3417⟩⟩,⟨⟨(R u5 Z1045 5),Z4582,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨(R u116 Z1863 116),(R Z6525 u89 89),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u48 Z2464 48),Z7257,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3639,(R Z7717 u89 89),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3706,Z7773,(R u65 Z32 65)⟩,⟨(R Z1142 u85 85),Z4666,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1948,Z6734,Z1948,Z1948⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7306 u77 77),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z310,Z3982,Z310,Z310⟩,⟨Z1360,Z4922,Z1360,Z1360⟩,⟨(R u112 Z2073 112),Z6912,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2999,(R (R Z7422 u77 77) u83 83),Z2999,Z2999⟩⟩,⟨⟨Z545,Z4198,Z545,Z545⟩,⟨(R u32 Z1521 32),Z5441,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2229,Z7050,Z2229,Z2229⟩,⟨Z3203,Z7523,Z3203,Z3203⟩⟩,⟨⟨Z777,Z4418,Z777,Z777⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6304 u77 77) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2351 48),(R Z7192 u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3462,(R Z7643 u85 85),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z161,Z3763,Z7847,Z161⟩,⟨(R u32 Z1203 32),Z4730,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1969,(R Z6766 u83 83),Z1969,Z1969⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7332 u85 85) u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z382,Z4042,Z382,Z382⟩,⟨(R (R Z1407 u83 83) u89 89),Z4957,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2138,Z6950,Z2138,Z2138⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7442 u77 77) u89 89),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z593,Z4236,Z593,Z593⟩,⟨(R u96 Z1559 96),Z6034,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2248 48),(R Z7075 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3253,Z7558,Z3253,Z3253⟩⟩,⟨⟨Z921,Z4482,Z921,Z921⟩,⟨(R u51 Z1782 51),Z6362,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2389 112),Z7214,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3515,(R Z7666 u85 85),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3849,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1242 96),Z4770,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2009 119),Z6803,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7363,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z472,Z4086,Z472,Z472⟩,⟨(R u96 Z1440 96),Z4992,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2176,(R Z6973 u85 85),Z2176,Z2176⟩,⟨Z3105,(R Z7465 u77 77),Z3105,Z3105⟩⟩,⟨⟨Z628,Z4294,Z628,Z628⟩,⟨(R u96 Z1600 96),Z6074,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2286 112),(R Z7110 u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3337,(R (R Z7583 u83 83) u89 89),Z3337,Z3337⟩⟩,⟨⟨Z997,Z4536,Z997,Z997⟩,⟨Z1845,(R Z6453 u85 85),Z1845,Z1845⟩,⟨(R u112 Z2430 112),(R Z7237 u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3613,(R Z7700 u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z263,Z3874,Z263,Z263⟩,⟨Z1322,Z4811,Z1322,Z1322⟩,⟨(R u48 Z2035 48),Z6848,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2958,(R Z7402 u77 77),Z2958,Z2958⟩⟩,⟨⟨Z506,Z4146,Z506,Z506⟩,⟨Z1479,Z5128,Z1479,Z1479⟩,⟨Z2203,Z7000,Z2203,Z2203⟩,⟨(R Z3155 u117 117),(R Z7502 u85 85),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z719 u77 77),Z4358,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u96 Z1643 96),(R Z6188 u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2326,Z7149,Z2326,Z2326⟩,⟨Z3424,(R Z7611 u83 83),Z3424,Z3424⟩⟩,⟨⟨Z1095,Z4602,Z1095,Z1095⟩,⟨Z1873,Z6569,Z1873,Z1873⟩,⟨(R u48 Z2471 48),Z7269,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3656,(R Z7731 u89 89),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3719,Z7781,(R u65 Z64 65)⟩,⟨(R Z1146 u85 85),Z4682,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1954,Z6741,Z1954,Z1954⟩,⟨(R u116 Z2674 116),Z7312,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z336,Z3994,Z336,Z336⟩,⟨Z1371,Z4927,Z1371,Z1371⟩,⟨Z2083,(R Z6932 u77 77),Z2083,Z2083⟩,⟨Z3009,(R (R Z7426 u77 77) u85 85),Z3009,Z3009⟩⟩,⟨⟨(R Z559 u67 67),Z4206,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1531 32),Z5610,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2233,(R Z7056 u85 85),Z2233,Z2233⟩,⟨Z3207,Z7531,Z3207,Z3207⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4434,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6314 u77 77),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2361 48),(R Z7199 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3467,(R Z7649 u85 85),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z179,Z3823,Z179,Z179⟩,⟨(R u32 Z1212 32),Z4737,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1973,Z6771,Z1973,Z1973⟩,⟨Z2780,(R Z7342 u85 85),Z2780,Z2780⟩⟩,⟨⟨Z389,Z4054,Z389,Z389⟩,⟨(R (R Z1412 u83 83) u89 89),Z4961,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2156,Z6956,Z2156,Z2156⟩,⟨(R Z3077 u52 52),(R Z7448 u77 77),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z601,Z4248,Z601,Z601⟩,⟨Z1572,Z6045,Z1572,Z1572⟩,⟨(R u48 Z2255 48),(R Z7082 u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7568 u83 83) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z933 u114 114),Z4492,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z6401 u83 83) u85 85),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2402 48),(R Z7218 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3543,(R Z7672 u85 85),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3860,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1255,Z4775,Z1255,Z1255⟩,⟨(R u119 Z2015 119),(R Z6810 u83 83),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R (R Z2861 u52 52) u55 55),Z7374,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4102,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),Z5004,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2180,(R Z6979 u85 85),Z2180,Z2180⟩,⟨Z3121,(R Z7471 u77 77),Z3121,Z3121⟩⟩,⟨⟨(R u5 Z638 5),Z4310,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u96 Z1604 96),Z6102,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2303,(R Z7116 u85 85),Z2303,Z2303⟩,⟨Z3357,(R Z7592 u83 83),Z3357,Z3357⟩⟩,⟨⟨Z1027,Z4550,Z1027,Z1027⟩,⟨Z1851,(R Z6461 u85 85),Z1851,Z1851⟩,⟨(R u112 Z2434 112),(R Z7241 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3617,(R Z7705 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z289,Z3878,Z289,Z289⟩,⟨Z1330,Z4862,Z1330,Z1330⟩,⟨(R u48 Z2044 48),(R Z6889 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7408 u77 77),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z510,Z4162,Z510,Z510⟩,⟨Z1484,Z5163,Z1484,Z1484⟩,⟨Z2211,Z7009,Z2211,Z2211⟩,⟨Z3163,(R Z7507 u85 85),Z3163,Z3163⟩⟩,⟨⟨Z724,Z4374,Z724,Z724⟩,⟨(R u96 Z1647 96),Z6221,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2333,Z7174,Z2333,Z2333⟩,⟨Z3433,(R Z7617 u83 83),Z3433,Z3433⟩⟩,⟨⟨Z1102,Z4618,Z1102,Z1102⟩,⟨(R (R Z1920 u69 69) u117 117),Z6649,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u112 Z2476 112),Z7275,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3672,Z7741,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3735,Z7801,(R u65 Z68 65)⟩,⟨Z1159,Z4698,Z1159,Z1159⟩,⟨Z1958,(R Z6751 u83 83),Z1958,Z1958⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R Z7320 u83 83) u85 85),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4010,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1375,Z4932,Z1375,Z1375⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6936 u77 77),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3019 51),(R (R Z7432 u77 77) u85 85),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z565,Z4216,Z565,Z565⟩,⟨(R u32 Z1535 32),Z5954,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2237,Z7066,Z2237,Z2237⟩,⟨(R Z3233 u55 55),Z7539,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4450,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1760,(R Z6342 u77 77),Z1760,Z1760⟩,⟨(R u112 Z2375 112),(R Z7203 u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3493,(R Z7655 u85 85),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z184,Z3829,Z184,Z184⟩,⟨(R u32 Z1219 32),Z4745,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1977,Z6778,Z1977,Z1977⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7346 u89 89),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z403,Z4064,Z403,Z403⟩,⟨(R u32 Z1419 32),Z4968,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2165,(R Z6961 u83 83),Z2165,Z2165⟩,⟨Z3082,(R Z7453 u77 77),Z3082,Z3082⟩⟩,⟨⟨Z614,Z4262,Z614,Z614⟩,⟨(R u32 Z1576 32),(R Z6053 u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2269 112),Z7092,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7573 u83 83) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u51 Z945 51),Z4506,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1820,(R (R Z6407 u83 83) u89 89),Z1820,Z1820⟩,⟨(R u48 Z2406 48),(R Z7225 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3559,(R Z7688 u89 89),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z3864,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1307,Z4782,Z1307,Z1307⟩,⟨(R u119 Z2019 119),(R Z6817 u83 83),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z2866 u52 52),Z7381,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z486,Z4118,Z486,Z486⟩,⟨(R u96 Z1457 96),Z5014,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2184,(R Z6985 u89 89),Z2184,Z2184⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7482 u77 77),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z694,Z4326,Z694,Z694⟩,⟨(R u96 Z1608 96),(R Z6118 u83 83),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2310,(R Z7123 u89 89),Z2310,Z2310⟩,⟨Z3395,(R Z7598 u83 83),Z3395,Z3395⟩⟩,⟨⟨(R u116 Z1034 116),Z4566,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1857,(R Z6473 u85 85),Z1857,Z1857⟩,⟨Z2453,(R Z7247 u89 89),Z2453,Z2453⟩,⟨Z3632,(R Z7711 u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3882,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1351,Z4904,Z1351,Z1351⟩,⟨(R u48 Z2050 48),(R Z6902 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2985,(R (R (R Z7412 u77 77) u83 83) u89 89),Z2985,Z2985⟩⟩,⟨⟨Z519,Z4174,Z519,Z519⟩,⟨Z1489,Z5208,Z1489,Z1489⟩,⟨Z2218,Z7015,Z2218,Z2218⟩,⟨Z3182,(R Z7512 u89 89),Z3182,Z3182⟩⟩,⟨⟨Z749,Z4390,Z749,Z749⟩,⟨(R u96 Z1652 96),Z6254,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2343 u77 77),Z7179,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3439,(R (R Z7633 u85 85) u89 89),Z3439,Z3439⟩⟩,⟨⟨Z1114,Z4634,Z1114,Z1114⟩,⟨Z1925,(R Z6718 u83 83),Z1925,Z1925⟩,⟨(R u112 Z2481 112),Z7290,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3680,Z7747,Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3701,Z7762,(R u65 Z22 65)⟩,⟨Z1139,Z4654,Z1139,Z1139⟩,⟨Z1937,Z6726,Z1937,Z1937⟩,⟨(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),(R Z7298 u77 77),(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121)⟩⟩,⟨⟨(R u5 Z302 5),Z3974,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R Z1356 u89 89),Z4915,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u112 Z2067 112),Z6907,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7418 u77 77) u83 83),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4192,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5353,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2226,Z7035,Z2226,Z2226⟩,⟨Z3192,(R Z7519 u89 89),Z3192,Z3192⟩⟩,⟨⟨(R Z773 u77 77),Z4406,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6298 u77 77) u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2348,(R (R Z7189 u77 77) u83 83),Z2348,Z2348⟩,⟨Z3456,(R (R Z7640 u85 85) u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z158,Z3760,Z7824,Z158⟩,⟨(R u119 Z1194 119),Z4718,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1966,Z6762,Z1966,Z1966⟩,⟨Z2754,(R Z7325 u83 83),Z2754,Z2754⟩⟩,⟨⟨Z378,Z4030,Z378,Z378⟩,⟨Z1385,Z4952,Z1385,Z1385⟩,⟨(R Z2134 u121 121),(R Z6947 u85 85),(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7437 u77 77) u89 89),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z588,Z4228,Z588,Z588⟩,⟨(R u96 Z1556 96),(R Z5982 u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2242,(R Z7072 u77 77),Z2242,Z2242⟩,⟨Z3249,Z7547,Z3249,Z3249⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4470,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1770,(R Z6354 u85 85),Z1770,Z1770⟩,⟨(R u112 Z2386 112),Z7208,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3505,(R Z7662 u85 85),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3845,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1236 96),Z4758,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2004,(R Z6793 u83 83),Z2004,Z2004⟩,⟨(R u119 Z2833 119),Z7359,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u65 Z447 65),Z4078,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1430 32),Z4980,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2170,(R Z6968 u83 83),Z2170,Z2170⟩,⟨Z3094,(R Z7460 u77 77),Z3094,Z3094⟩⟩,⟨⟨Z622,Z4282,Z622,Z622⟩,⟨(R u32 Z1581 32),Z6062,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2280 112),(R (R Z7107 u85 85) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3328,(R (R Z7579 u83 83) u89 89),Z3328,Z3328⟩⟩,⟨⟨Z991,Z4526,Z991,Z991⟩,⟨Z1840,(R (R Z6449 u85 85) u89 89),Z1840,Z1840⟩,⟨(R u48 Z2411 48),(R Z7231 u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3572,(R Z7696 u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u5 Z255 5),Z3871,(R u5 Z255 5),(R u5 Z255 5)⟩,⟨Z1316,Z4806,Z1316,Z1316⟩,⟨Z2025,(R Z6837 u89 89),Z2025,Z2025⟩,⟨(R u119 (R u116 Z2873 116) 119),(R (R Z7399 u77 77) u85 85),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z501,Z4134,Z501,Z501⟩,⟨Z1475,Z5078,Z1475,Z1475⟩,⟨Z2189,Z6994,Z2189,Z2189⟩,⟨Z3147,(R Z7498 u83 83),Z3147,Z3147⟩⟩,⟨⟨Z716,Z4346,Z716,Z716⟩,⟨(R u32 Z1637 32),(R Z6174 u77 77),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2316,Z7137,Z2316,Z2316⟩,⟨Z3418,(R Z7607 u83 83),Z3418,Z3418⟩⟩,⟨⟨(R u5 Z1050 5),Z4586,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨(R u116 Z1864 116),(R Z6529 u89 89),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u48 Z2465 48),Z7262,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3641,(R Z7724 u89 89),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3708,Z7774,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1143 u85 85),Z4670,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1950,(R Z6735 u83 83),Z1950,Z1950⟩,⟨(R u116 Z2671 116),(R Z7307 u83 83),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z320,Z3984,Z320,Z320⟩,⟨Z1362,Z4923,Z1362,Z1362⟩,⟨(R u112 Z2074 112),Z6914,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3005,(R (R (R Z7423 u77 77) u85 85) u89 89),Z3005,Z3005⟩⟩,⟨⟨Z548,Z4200,Z548,Z548⟩,⟨(R u32 Z1522 32),Z5455,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2230,Z7051,Z2230,Z2230⟩,⟨Z3204,Z7524,Z3204,Z3204⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4422,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1712,(R (R Z6307 u77 77) u89 89),Z1712,Z1712⟩,⟨(R u48 Z2352 48),(R Z7194 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3463,(R Z7644 u85 85),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3764,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1206 32),Z4733,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1970,(R Z6767 u85 85),Z1970,Z1970⟩,⟨Z2774,(R Z7333 u85 85),Z2774,Z2774⟩⟩,⟨⟨Z383,Z4046,Z383,Z383⟩,⟨(R (R Z1408 u83 83) u89 89),Z4958,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2144,Z6951,Z2144,Z2144⟩,⟨Z3052,(R (R Z7443 u77 77) u89 89),Z3052,Z3052⟩⟩,⟨⟨Z594,Z4238,Z594,Z594⟩,⟨(R u96 Z1560 96),Z6038,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2249 48),(R Z7077 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u119 Z3254 119),Z7560,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z923,Z4484,Z923,Z923⟩,⟨(R (R Z1787 u3 3) u33 33),Z6365,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2390 112),(R (R Z7215 u83 83) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3521,(R Z7668 u85 85),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3854,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u96 Z1244 96),Z4771,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2010,(R (R Z6806 u83 83) u85 85),Z2010,Z2010⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7365,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z475,Z4090,Z475,Z475⟩,⟨(R u96 Z1444 96),Z4996,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2177,(R Z6974 u85 85),Z2177,Z2177⟩,⟨Z3108,(R Z7466 u77 77),Z3108,Z3108⟩⟩,⟨⟨(R u5 Z632 5),Z4298,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1601 96),Z6081,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2287 112),(R Z7111 u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3339,(R (R Z7585 u83 83) u89 89),Z3339,Z3339⟩⟩,⟨⟨(R Z1011 u52 52),Z4538,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1846,(R Z6454 u85 85),Z1846,Z1846⟩,⟨(R u112 Z2431 112),(R Z7238 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3614,(R Z7702 u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z267,Z3875,Z267,Z267⟩,⟨Z1324,Z4828,Z1324,Z1324⟩,⟨(R u48 Z2038 48),Z6868,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2959,(R Z7403 u77 77),Z2959,Z2959⟩⟩,⟨⟨Z507,Z4150,Z507,Z507⟩,⟨Z1480,Z5152,Z1480,Z1480⟩,⟨Z2204,Z7001,Z2204,Z2204⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7503 u85 85),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R Z720 u77 77),Z4362,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u96 Z1644 96),Z6193,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2327,Z7151,Z2327,Z2327⟩,⟨Z3428,(R Z7613 u83 83),Z3428,Z3428⟩⟩,⟨⟨Z1096,Z4606,Z1096,Z1096⟩,⟨(R (R Z1892 u33 33) u53 53),Z6617,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2472 112),Z7270,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3660,Z7733,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3721,Z7794,(R u65 Z65 65)⟩,⟨Z1148,Z4686,Z1148,Z1148⟩,⟨Z1955,Z6745,Z1955,Z1955⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z7313,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z346,Z3998,Z346,Z346⟩,⟨Z1372,Z4928,Z1372,Z1372⟩,⟨Z2084,(R (R Z6933 u77 77) u83 83),Z2084,Z2084⟩,⟨(R u51 Z3016 51),(R (R Z7427 u77 77) u85 85),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R Z560 u67 67),Z4210,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1532 32),Z5712,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2234,(R Z7057 u89 89),Z2234,Z2234⟩,⟨Z3208,Z7534,Z3208,Z3208⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4438,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6318 u77 77),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2362 48),(R Z7200 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3488,(R Z7651 u85 85),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z180,Z3826,Z180,Z180⟩,⟨(R u32 Z1215 32),Z4740,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1974,Z6772,Z1974,Z1974⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7343 u89 89),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z391,Z4056,Z391,Z391⟩,⟨Z1413,Z4962,Z1413,Z1413⟩,⟨Z2159,Z6958,Z2159,Z2159⟩,⟨(R Z3078 u52 52),(R Z7450 u77 77),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z605,Z4250,Z605,Z605⟩,⟨(R u32 Z1573 32),Z6046,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2259 48),(R Z7083 u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7569 u83 83) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z934 u114 114),Z4494,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6402 u83 83) u85 85),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2403 48),(R Z7220 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3553,(R Z7679 u85 85),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3861,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4777,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2016,(R Z6811 u83 83),Z2016,Z2016⟩,⟨(R (R Z2862 u52 52) u55 55),Z7375,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨(R Z482 u9 9),Z4106,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u96 Z1451 96),Z5005,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2181,(R Z6981 u85 85),Z2181,Z2181⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7472 u77 77),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z671,Z4314,Z671,Z671⟩,⟨(R u96 Z1605 96),(R Z6110 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2304,(R Z7117 u85 85),Z2304,Z2304⟩,⟨Z3392,(R Z7594 u83 83),Z3392,Z3392⟩⟩,⟨⟨(R u116 Z1028 116),Z4554,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1852 116),(R Z6462 u85 85),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2435 112),(R Z7243 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3618,(R Z7707 u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z292,Z3879,Z292,Z292⟩,⟨Z1333,Z4863,Z1333,Z1333⟩,⟨(R u48 Z2045 48),(R Z6890 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7409 u77 77),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z511,Z4166,Z511,Z511⟩,⟨Z1485,Z5173,Z1485,Z1485⟩,⟨Z2212,Z7011,Z2212,Z2212⟩,⟨Z3179,(R Z7509 u85 85),Z3179,Z3179⟩⟩,⟨⟨Z735,Z4378,Z735,Z735⟩,⟨(R u96 Z1648 96),Z6223,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2335,(R Z7175 u83 83),Z2335,Z2335⟩,⟨Z3434,(R Z7624 u83 83),Z3434,Z3434⟩⟩,⟨⟨Z1105,Z4622,Z1105,Z1105⟩,⟨(R (R Z1922 u69 69) u117 117),Z6714,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u112 Z2477 112),Z7276,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3674,Z7743,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3741,Z7809,(R u65 Z69 65)⟩,⟨Z1160,Z4702,Z1160,Z1160⟩,⟨Z1959,(R Z6752 u85 85),Z1959,Z1959⟩,⟨Z2734,(R (R Z7321 u83 83) u89 89),Z2734,Z2734⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4014,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1376,Z4934,Z1376,Z1376⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6938 u77 77),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3031,(R (R Z7433 u77 77) u85 85),Z3031,Z3031⟩⟩,⟨⟨Z567,Z4218,Z567,Z567⟩,⟨(R u96 Z1546 96),Z5955,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2238,Z7067,Z2238,Z2238⟩,⟨Z3234,Z7541,Z3234,Z3234⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4454,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1761 u114 114),(R Z6345 u77 77),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2376 112),(R Z7204 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3495,(R Z7657 u85 85),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z185,Z3830,Z185,Z185⟩,⟨(R u32 Z1221 32),Z4746,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1990,(R (R Z6780 u77 77) u83 83),Z1990,Z1990⟩,⟨(R Z2786 u114 114),(R Z7350 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z404,Z4066,Z404,Z404⟩,⟨(R u32 Z1420 32),Z4969,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2166,(R Z6962 u83 83),Z2166,Z2166⟩,⟨(R u116 Z3086 116),(R Z7454 u77 77),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z616,Z4266,Z616,Z616⟩,⟨(R u32 Z1577 32),(R Z6054 u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2273 112),(R (R Z7095 u83 83) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7575 u83 83) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u51 Z954 51),Z4510,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1822,(R Z6409 u83 83),Z1822,Z1822⟩,⟨(R u48 Z2407 48),(R (R Z7227 u85 85) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3560,(R Z7689 u89 89),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3866,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1312,Z4789,Z1312,Z1312⟩,⟨(R u119 Z2020 119),(R (R Z6818 u85 85) u89 89),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 (R u116 Z2867 116) 119),Z7382,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z491,Z4122,Z491,Z491⟩,⟨(R u96 Z1458 96),Z5016,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2185,(R Z6987 u89 89),Z2185,Z2185⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7487 u77 77),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z695,Z4330,Z695,Z695⟩,⟨Z1624,(R Z6121 u85 85),Z1624,Z1624⟩,⟨Z2312,(R Z7125 u89 89),Z2312,Z2312⟩,⟨Z3397,(R Z7600 u83 83),Z3397,Z3397⟩⟩,⟨⟨(R u116 Z1035 116),Z4570,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1858 116),(R Z6481 u85 85),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u48 Z2456 48),Z7249,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3633,(R Z7713 u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3883,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1352,Z4906,Z1352,Z1352⟩,⟨(R u112 Z2058 112),Z6903,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2988,(R (R Z7413 u77 77) u83 83),Z2988,Z2988⟩⟩,⟨⟨Z522,Z4178,Z522,Z522⟩,⟨Z1490,Z5224,Z1490,Z1490⟩,⟨Z2219,Z7017,Z2219,Z2219⟩,⟨Z3184,(R Z7513 u89 89),Z3184,Z3184⟩⟩,⟨⟨Z767,Z4394,Z767,Z767⟩,⟨(R u96 Z1653 96),Z6285,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2344 u77 77),Z7181,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3451,(R (R Z7634 u85 85) u89 89),Z3451,Z3451⟩⟩,⟨⟨Z1133,Z4638,Z1133,Z1133⟩,⟨Z1930,(R Z6719 u85 85),Z1930,Z1930⟩,⟨(R u112 Z2483 112),Z7291,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3684,Z7749,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3703,Z7768,(R u65 Z23 65)⟩,⟨Z1140,Z4658,Z1140,Z1140⟩,⟨Z1943,Z6732,Z1943,Z1943⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7299 u77 77),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z308,Z3976,Z308,Z308⟩,⟨(R Z1357 u89 89),Z4916,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u112 Z2070 112),Z6908,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7420 u77 77) u83 83),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z541,Z4194,Z541,Z541⟩,⟨Z1519,Z5375,Z1519,Z1519⟩,⟨Z2227,(R Z7040 u83 83),Z2227,Z2227⟩,⟨Z3193,(R Z7520 u89 89),Z3193,Z3193⟩⟩,⟨⟨(R Z774 u77 77),Z4410,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6301 u77 77) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2349 48),(R (R Z7190 u77 77) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3458,(R (R Z7641 u85 85) u89 89),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z159,Z3761,Z7830,Z159⟩,⟨(R (R Z1195 u83 83) u85 85),Z4722,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1967,(R Z6764 u77 77),Z1967,Z1967⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7329 u83 83),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z379,Z4034,Z379,Z379⟩,⟨Z1396,Z4953,Z1396,Z1396⟩,⟨(R Z2135 u121 121),(R Z6948 u89 89),(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7439 u77 77) u89 89),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z590,Z4230,Z590,Z590⟩,⟨(R u96 Z1557 96),Z5990,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2243 48),(R Z7073 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u119 Z3251 119),Z7549,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4474,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u51 Z1771 51),(R Z6357 u89 89),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2387 112),Z7210,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3510,(R Z7664 u85 85),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3847,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1238 96),Z4768,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2006 119),(R Z6794 u85 85),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7360,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z459,Z4080,Z459,Z459⟩,⟨(R u32 Z1431 32),Z4981,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2171,(R (R Z6971 u85 85) u89 89),Z2171,Z2171⟩,⟨(R u116 Z3098 116),(R Z7461 u77 77),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R u5 Z626 5),Z4286,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u32 Z1582 32),Z6064,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2281 112),(R Z7108 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3333,(R (R Z7580 u83 83) u89 89),Z3333,Z3333⟩⟩,⟨⟨Z992,Z4530,Z992,Z992⟩,⟨(R Z1843 u52 52),(R (R Z6450 u85 85) u89 89),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2428 112),(R Z7233 u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3579,(R Z7697 u89 89),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z261,Z3872,Z261,Z261⟩,⟨Z1317,Z4807,Z1317,Z1317⟩,⟨Z2030,Z6839,Z2030,Z2030⟩,⟨(R u116 Z2878 116),(R (R Z7400 u77 77) u89 89),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z504,Z4138,Z504,Z504⟩,⟨Z1477,Z5105,Z1477,Z1477⟩,⟨Z2198,Z6996,Z2198,Z2198⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7499 u83 83),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z717,Z4350,Z717,Z717⟩,⟨(R u32 Z1639 32),(R Z6185 u85 85),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2318,Z7143,Z2318,Z2318⟩,⟨Z3420,(R Z7609 u83 83),Z3420,Z3420⟩⟩,⟨⟨(R u5 Z1056 5),Z4590,(R u5 Z1056 5),(R u5 Z1056 5)⟩,⟨Z1866,Z6541,Z1866,Z1866⟩,⟨(R u48 Z2467 48),Z7265,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3651,(R Z7726 u89 89),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3710,Z7775,(R u65 Z62 65)⟩,⟨(R Z1144 u85 85),Z4674,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1951,(R Z6737 u89 89),Z1951,Z1951⟩,⟨(R u116 Z2672 116),(R Z7309 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z334,Z3986,Z334,Z334⟩,⟨Z1363,Z4924,Z1363,Z1363⟩,⟨(R u112 Z2076 112),Z6916,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3006,(R (R Z7424 u77 77) u85 85),Z3006,Z3006⟩⟩,⟨⟨Z550,Z4202,Z550,Z550⟩,⟨(R u32 Z1523 32),Z5592,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2231,(R Z7053 u77 77),Z2231,Z2231⟩,⟨Z3205,Z7526,Z3205,Z3205⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4426,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1723,(R Z6310 u77 77),Z1723,Z1723⟩,⟨(R u48 Z2359 48),(R Z7195 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3464,(R Z7645 u85 85),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3813,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1209 32),Z4734,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1971,(R Z6768 u89 89),Z1971,Z1971⟩,⟨Z2775,(R Z7335 u85 85),Z2775,Z2775⟩⟩,⟨⟨Z385,Z4050,Z385,Z385⟩,⟨(R (R Z1410 u83 83) u89 89),Z4959,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2145,Z6952,Z2145,Z2145⟩,⟨(R Z3073 u52 52),(R Z7445 u77 77),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z595,Z4242,Z595,Z595⟩,⟨(R u96 Z1561 96),(R Z6041 u77 77),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2253 48),(R Z7080 u77 77),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u119 Z3255 119),Z7565,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z930,Z4486,Z930,Z930⟩,⟨Z1796,Z6381,Z1796,Z1796⟩,⟨Z2399,(R (R Z7216 u83 83) u89 89),Z2399,Z2399⟩,⟨Z3536,(R Z7670 u85 85),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3858,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u96 Z1245 96),Z4773,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2013 119),(R (R Z6807 u83 83) u89 89),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z7368,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z478,Z4094,Z478,Z478⟩,⟨(R u96 Z1445 96),Z5002,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2178,(R Z6975 u85 85),Z2178,Z2178⟩,⟨Z3109,(R Z7467 u77 77),Z3109,Z3109⟩⟩,⟨⟨(R u5 Z633 5),Z4302,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1602 96),Z6083,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2292,(R Z7113 u85 85),Z2292,Z2292⟩,⟨Z3351,(R (R Z7586 u83 83) u89 89),Z3351,Z3351⟩⟩,⟨⟨(R Z1014 u52 52),Z4542,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1847 116),(R Z6457 u85 85),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2432 112),(R Z7239 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3615,(R Z7703 u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z287,Z3876,Z287,Z287⟩,⟨Z1327,Z4839,Z1327,Z1327⟩,⟨(R u48 Z2039 48),Z6887,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2962,(R Z7404 u77 77),Z2962,Z2962⟩⟩,⟨⟨Z508,Z4154,Z508,Z508⟩,⟨Z1481,Z5158,Z1481,Z1481⟩,⟨Z2205,Z7004,Z2205,Z2205⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7504 u85 85),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R Z721 u77 77),Z4366,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1645 96),Z6201,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2329,Z7155,Z2329,Z2329⟩,⟨Z3430,(R Z7615 u83 83),Z3430,Z3430⟩⟩,⟨⟨Z1100,Z4610,Z1100,Z1100⟩,⟨Z1899,Z6641,Z1899,Z1899⟩,⟨(R u112 Z2473 112),Z7271,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3665,Z7738,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3724,Z7796,(R u65 Z66 65)⟩,⟨Z1149,Z4690,Z1149,Z1149⟩,⟨Z1956,(R Z6749 u77 77),Z1956,Z1956⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z7317,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4002,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1373,Z4929,Z1373,Z1373⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6934 u77 77) u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u51 Z3017 51),(R (R Z7429 u77 77) u85 85),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R Z562 u67 67),Z4212,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1533 32),Z5797,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2235,Z7059,Z2235,Z2235⟩,⟨Z3210,Z7536,Z3210,Z3210⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4442,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6320 u77 77),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2363 48),(R Z7201 u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3489,(R Z7652 u85 85),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z182,Z3827,Z182,Z182⟩,⟨(R u32 Z1216 32),Z4741,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1975,Z6776,Z1975,Z1975⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7344 u89 89),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z392,Z4058,Z392,Z392⟩,⟨(R u32 Z1414 32),Z4963,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2162,(R (R Z6959 u83 83) u85 85),Z2162,Z2162⟩,⟨(R u116 Z3080 116),(R Z7451 u77 77),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z606,Z4254,Z606,Z606⟩,⟨(R u32 Z1574 32),Z6048,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2260 48),Z7086,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7570 u83 83) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z941,Z4498,Z941,Z941⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6403 u83 83) u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2404 48),(R Z7222 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3555,(R Z7681 u85 85),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z3862,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4778,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2017 119),(R Z6815 u83 83),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z2864 u55 55),Z7376,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4110,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z5006,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2182,(R Z6982 u89 89),Z2182,Z2182⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7473 u77 77),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z676,Z4318,Z676,Z676⟩,⟨(R u96 Z1606 96),(R Z6111 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2306,(R Z7118 u89 89),Z2306,Z2306⟩,⟨Z3393,(R Z7595 u83 83),Z3393,Z3393⟩⟩,⟨⟨(R u116 Z1030 116),Z4556,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 Z1854 116),(R Z6464 u85 85),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2436 112),(R Z7245 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3619,(R Z7709 u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z293,Z3880,Z293,Z293⟩,⟨Z1348,Z4865,Z1348,Z1348⟩,⟨(R u48 Z2047 48),Z6896,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7410 u77 77),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z512,Z4170,Z512,Z512⟩,⟨Z1486,Z5176,Z1486,Z1486⟩,⟨Z2214,Z7013,Z2214,Z2214⟩,⟨Z3180,(R Z7510 u85 85),Z3180,Z3180⟩⟩,⟨⟨Z747,Z4382,Z747,Z747⟩,⟨(R u96 Z1649 96),Z6238,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2338,(R Z7177 u89 89),Z2338,Z2338⟩,⟨Z3436,(R Z7625 u83 83),Z3436,Z3436⟩⟩,⟨⟨Z1107,Z4626,Z1107,Z1107⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6716 u77 77),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u112 Z2478 112),Z7284,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3675,Z7745,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3756,Z7810,(R u65 Z70 65)⟩,⟨(R Z1172 u55 55),Z4706,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1960,(R Z6753 u89 89),Z1960,Z1960⟩,⟨Z2748,(R Z7322 u83 83),Z2748,Z2748⟩⟩,⟨⟨Z353,Z4018,Z353,Z353⟩,⟨Z1378,Z4935,Z1378,Z1378⟩,⟨Z2110,(R Z6939 u77 77),Z2110,Z2110⟩,⟨Z3032,(R (R Z7434 u77 77) u89 89),Z3032,Z3032⟩⟩,⟨⟨Z580,Z4220,Z580,Z580⟩,⟨(R u96 Z1547 96),(R Z5970 u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2239,(R (R Z7069 u77 77) u83 83),Z2239,Z2239⟩,⟨(R Z3235 u55 55),Z7543,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z894,Z4458,Z894,Z894⟩,⟨(R Z1762 u114 114),(R Z6346 u77 77),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2377 112),Z7205,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3496,(R Z7658 u85 85),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z186,Z3831,Z186,Z186⟩,⟨(R u96 Z1229 96),Z4749,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1998 u55 55),(R (R Z6781 u77 77) u85 85),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 Z2821 119),(R Z7351 u89 89),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z405,Z4068,Z405,Z405⟩,⟨(R u32 Z1424 32),Z4970,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2167,(R Z6963 u83 83),Z2167,Z2167⟩,⟨(R u116 Z3087 116),(R Z7456 u77 77),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z617,Z4270,Z617,Z617⟩,⟨(R u32 Z1578 32),(R Z6055 u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2274 112),(R Z7099 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7576 u83 83) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4514,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1827,(R Z6410 u83 83),Z1827,Z1827⟩,⟨(R u48 Z2408 48),(R Z7228 u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3561,(R Z7690 u89 89),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z3868,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1313,Z4800,Z1313,Z1313⟩,⟨Z2021,(R Z6821 u85 85),Z2021,Z2021⟩,⟨(R u119 Z2869 119),Z7390,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z495,Z4124,Z495,Z495⟩,⟨Z1463,Z5055,Z1463,Z1463⟩,⟨Z2186,(R Z6989 u89 89),Z2186,Z2186⟩,⟨Z3134,(R (R Z7489 u83 83) u85 85),Z3134,Z3134⟩⟩,⟨⟨Z697,Z4334,Z697,Z697⟩,⟨(R u32 Z1629 32),(R Z6122 u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2313,(R Z7126 u89 89),Z2313,Z2313⟩,⟨Z3399,(R Z7602 u83 83),Z3399,Z3399⟩⟩,⟨⟨(R Z1036 u83 83),Z4574,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1859,(R Z6485 u85 85),Z1859,Z1859⟩,⟨(R u48 Z2458 48),Z7252,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3635,(R Z7715 u89 89),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3884,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1353,Z4907,Z1353,Z1353⟩,⟨(R u112 Z2061 112),(R Z6904 u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2991,(R (R Z7414 u77 77) u83 83),Z2991,Z2991⟩⟩,⟨⟨Z531,Z4182,Z531,Z531⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5235,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2223,Z7028,Z2223,Z2223⟩,⟨Z3189,(R Z7514 u89 89),Z3189,Z3189⟩⟩,⟨⟨Z768,Z4396,Z768,Z768⟩,⟨(R u96 Z1655 96),Z6287,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2345 u77 77),Z7185,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3452,(R (R Z7635 u85 85) u89 89),Z3452,Z3452⟩⟩,⟨⟨Z1134,Z4642,Z1134,Z1134⟩,⟨Z1931,(R Z6720 u89 89),Z1931,Z1931⟩,⟨(R u112 Z2485 112),(R (R Z7294 u77 77) u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3688,Z7752,Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3704,Z7769,(R u65 Z31 65)⟩,⟨Z1141,Z4662,Z1141,Z1141⟩,⟨Z1945,(R Z6733 u77 77),Z1945,Z1945⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7305 u77 77),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z309,Z3978,Z309,Z309⟩,⟨(R Z1358 u89 89),Z4921,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u112 Z2071 112),Z6909,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2998 u114 114),(R (R Z7421 u77 77) u83 83),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z544,Z4196,Z544,Z544⟩,⟨(R u32 Z1520 32),Z5432,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2228,(R Z7042 u89 89),Z2228,Z2228⟩,⟨Z3201,(R Z7521 u89 89),Z3201,Z3201⟩⟩,⟨⟨Z775,Z4414,Z775,Z775⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6302 u77 77) u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2350 48),(R (R Z7191 u77 77) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3460,(R (R Z7642 u85 85) u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z160,Z3762,Z7832,Z160⟩,⟨Z1201,Z4726,Z1201,Z1201⟩,⟨Z1968,Z6765,Z1968,Z1968⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7330 u83 83),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z380,Z4038,Z380,Z380⟩,⟨Z1405,Z4956,Z1405,Z1405⟩,⟨Z2136,Z6949,Z2136,Z2136⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7441 u77 77) u89 89),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z591,Z4234,Z591,Z591⟩,⟨(R u96 Z1558 96),Z6030,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2247 48),(R Z7074 u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u119 Z3252 119),Z7551,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z920,Z4478,Z920,Z920⟩,⟨(R u51 Z1773 51),Z6361,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2388 112),Z7212,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3512,(R Z7665 u85 85),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3848,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1241 96),Z4769,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2007,(R Z6795 u89 89),Z2007,Z2007⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z7362,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z471,Z4082,Z471,Z471⟩,⟨(R u32 Z1432 32),Z4985,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2172,(R Z6972 u85 85),Z2172,Z2172⟩,⟨Z3101,(R Z7463 u77 77),Z3101,Z3101⟩⟩,⟨⟨(R u5 Z627 5),Z4290,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u96 Z1599 96),Z6066,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2285 112),(R Z7109 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3335,(R (R Z7581 u83 83) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z995,Z4534,Z995,Z995⟩,⟨(R Z1844 u52 52),(R (R Z6452 u85 85) u89 89),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2429 112),(R Z7235 u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3591,(R Z7698 u89 89),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z262,Z3873,Z262,Z262⟩,⟨Z1321,Z4808,Z1321,Z1321⟩,⟨(R u48 Z2032 48),Z6841,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2946,(R Z7401 u77 77),Z2946,Z2946⟩⟩,⟨⟨Z505,Z4142,Z505,Z505⟩,⟨Z1478,Z5117,Z1478,Z1478⟩,⟨Z2202,Z6998,Z2202,Z2202⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7501 u85 85) u89 89),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R Z718 u77 77),Z4354,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u32 Z1642 32),(R Z6186 u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2319,Z7145,Z2319,Z2319⟩,⟨Z3422,(R Z7610 u83 83),Z3422,Z3422⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4594,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1871,Z6557,Z1871,Z1871⟩,⟨(R u48 Z2469 48),Z7267,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3654,(R Z7730 u89 89),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3716,Z7780,(R u65 Z63 65)⟩,⟨(R Z1145 u85 85),Z4678,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1953,Z6739,Z1953,Z1953⟩,⟨(R u116 Z2673 116),Z7311,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z335,Z3990,Z335,Z335⟩,⟨Z1368,Z4926,Z1368,Z1368⟩,⟨Z2079,Z6927,Z2079,Z2079⟩,⟨(R u51 Z3007 51),(R (R Z7425 u77 77) u85 85),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z557,Z4204,Z557,Z557⟩,⟨(R u32 Z1530 32),Z5606,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2232,(R Z7055 u83 83),Z2232,Z2232⟩,⟨Z3206,Z7528,Z3206,Z3206⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4430,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6313 u77 77),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2360 48),(R Z7197 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3465,(R Z7647 u85 85),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z178,Z3816,Z178,Z178⟩,⟨(R u32 Z1210 32),Z4736,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1972,Z6769,Z1972,Z1972⟩,⟨Z2776,(R Z7341 u85 85),Z2776,Z2776⟩⟩,⟨⟨Z386,Z4052,Z386,Z386⟩,⟨(R Z1411 u83 83),Z4960,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2146,Z6954,Z2146,Z2146⟩,⟨Z3075,(R Z7446 u77 77),Z3075,Z3075⟩⟩,⟨⟨Z600,Z4246,Z600,Z600⟩,⟨Z1570,(R Z6042 u77 77),Z1570,Z1570⟩,⟨(R u48 Z2254 48),(R Z7081 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3260,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3260,Z3260⟩⟩,⟨⟨(R Z932 u114 114),Z4490,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R Z1812 u115 115),Z6393,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2401,(R Z7217 u83 83),Z2401,Z2401⟩,⟨Z3540,(R Z7671 u85 85),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3859,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨(R u96 Z1247 96),Z4774,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2014,(R Z6808 u83 83),Z2014,Z2014⟩,⟨Z2840,Z7370,Z2840,Z2840⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4098,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1446 96),Z5003,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2179,(R Z6977 u85 85),Z2179,Z2179⟩,⟨Z3115,(R Z7469 u77 77),Z3115,Z3115⟩⟩,⟨⟨Z634,Z4306,Z634,Z634⟩,⟨(R u96 Z1603 96),Z6090,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2295,(R Z7115 u85 85),Z2295,Z2295⟩,⟨Z3352,(R Z7590 u83 83),Z3352,Z3352⟩⟩,⟨⟨(R Z1015 u52 52),Z4546,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1850 116),(R Z6458 u85 85),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2433 112),(R Z7240 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3616,(R Z7704 u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z288,Z3877,Z288,Z288⟩,⟨Z1329,Z4861,Z1329,Z1329⟩,⟨(R u48 Z2041 48),(R Z6888 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2965,(R Z7406 u77 77),Z2965,Z2965⟩⟩,⟨⟨Z509,Z4158,Z509,Z509⟩,⟨Z1483,Z5160,Z1483,Z1483⟩,⟨Z2209,Z7006,Z2209,Z2209⟩,⟨Z3158,(R Z7505 u85 85),Z3158,Z3158⟩⟩,⟨⟨Z723,Z4370,Z723,Z723⟩,⟨(R u96 Z1646 96),Z6205,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2332,Z7157,Z2332,Z2332⟩,⟨Z3432,(R Z7616 u83 83),Z3432,Z3432⟩⟩,⟨⟨Z1101,Z4614,Z1101,Z1101⟩,⟨(R Z1919 u69 69),Z6645,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u112 Z2474 112),Z7273,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3668,Z7739,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3733,Z7798,(R u65 Z67 65)⟩,⟨Z1151,Z4694,Z1151,Z1151⟩,⟨Z1957,Z6750,Z1957,Z1957⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z7318,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4006,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1374,Z4930,Z1374,Z1374⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6935 u77 77) u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3018,(R (R Z7431 u77 77) u85 85),Z3018,Z3018⟩⟩,⟨⟨(R Z564 u67 67),Z4214,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1534 32),Z5800,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2236,Z7060,Z2236,Z2236⟩,⟨Z3211,Z7537,Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4446,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1749,(R Z6330 u77 77),Z1749,Z1749⟩,⟨(R u48 Z2364 48),(R Z7202 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3491,(R Z7653 u85 85),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z183,Z3828,Z183,Z183⟩,⟨(R u32 Z1218 32),Z4744,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1976,Z6777,Z1976,Z1976⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7345 u89 89),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z401,Z4062,Z401,Z401⟩,⟨(R u32 Z1418 32),Z4964,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2164,(R (R Z6960 u83 83) u89 89),Z2164,Z2164⟩,⟨Z3081,(R Z7452 u77 77),Z3081,Z3081⟩⟩,⟨⟨Z612,Z4258,Z612,Z612⟩,⟨(R u32 Z1575 32),(R Z6050 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2261 48),Z7090,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7571 u83 83) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u51 Z943 51),Z4502,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1818,(R (R Z6405 u83 83) u89 89),Z1818,Z1818⟩,⟨(R u48 Z2405 48),(R Z7224 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3557,(R Z7686 u85 85),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3863,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4779,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2018,(R Z6816 u83 83),Z2018,Z2018⟩,⟨(R (R Z2865 u52 52) u55 55),Z7380,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4114,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1456 96),Z5012,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2183,(R Z6984 u89 89),Z2183,Z2183⟩,⟨(R Z3128 u57 57),(R Z7480 u77 77),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z692,Z4322,Z692,Z692⟩,⟨(R u96 Z1607 96),Z6114,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2307,(R Z7119 u89 89),Z2307,Z2307⟩,⟨Z3394,(R Z7597 u83 83),Z3394,Z3394⟩⟩,⟨⟨(R u116 Z1031 116),Z4562,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1856 116),(R Z6465 u85 85),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2437 112),(R Z7246 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3620,(R Z7710 u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3881,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1349,Z4866,Z1349,Z1349⟩,⟨(R u48 Z2048 48),Z6899,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2984,(R (R (R Z7411 u77 77) u83 83) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z518,Z4172,Z518,Z518⟩,⟨Z1488,Z5198,Z1488,Z1488⟩,⟨Z2217,Z7014,Z2217,Z2217⟩,⟨Z3181,(R Z7511 u85 85),Z3181,Z3181⟩⟩,⟨⟨Z748,Z4386,Z748,Z748⟩,⟨(R u96 Z1650 96),(R Z6245 u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2342,Z7178,Z2342,Z2342⟩,⟨Z3437,(R Z7630 u83 83),Z3437,Z3437⟩⟩,⟨⟨Z1113,Z4630,Z1113,Z1113⟩,⟨Z1924,Z6717,Z1924,Z1924⟩,⟨(R u112 Z2480 112),Z7286,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3677,Z7746,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3758,Z7815,(R u65 Z71 65)⟩,⟨(R Z1173 u55 55),Z4710,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1962,Z6759,Z1962,Z1962⟩,⟨Z2749,(R Z7323 u83 83),Z2749,Z2749⟩⟩,⟨⟨Z375,Z4022,Z375,Z375⟩,⟨Z1380,Z4941,Z1380,Z1380⟩,⟨Z2131,(R Z6941 u77 77),Z2131,Z2131⟩,⟨Z3035,(R (R Z7435 u77 77) u89 89),Z3035,Z3035⟩⟩,⟨⟨Z586,Z4222,Z586,Z586⟩,⟨(R u96 Z1548 96),Z5974,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2240,(R (R Z7070 u77 77) u85 85),Z2240,Z2240⟩,⟨(R Z3236 u55 55),Z7544,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4462,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1763 u114 114),(R Z6347 u77 77),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2378 112),Z7206,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3498,(R Z7659 u85 85),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z187,Z3832,Z187,Z187⟩,⟨(R u96 Z1232 96),Z4751,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2001 u55 55),(R Z6785 u77 77),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 Z2822 119),Z7354,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u65 Z434 65),Z4070,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1425 32),Z4972,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2168,(R Z6964 u83 83),Z2168,Z2168⟩,⟨(R u116 Z3092 116),(R Z7458 u77 77),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u5 Z620 5),Z4274,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u32 Z1579 32),(R Z6058 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2275 112),(R Z7104 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7577 u83 83) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z989,Z4518,Z989,Z989⟩,⟨Z1831,(R Z6429 u83 83),Z1831,Z1831⟩,⟨(R u48 Z2409 48),(R Z7229 u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3564,(R Z7692 u89 89),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z247,Z3869,Z247,Z247⟩,⟨Z1314,Z4802,Z1314,Z1314⟩,⟨(R u119 Z2022 119),(R Z6828 u85 85),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2870 119),Z7395,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z497,Z4126,Z497,Z497⟩,⟨Z1466,Z5062,Z1466,Z1466⟩,⟨Z2187,(R Z6991 u89 89),Z2187,Z2187⟩,⟨Z3135,(R (R Z7490 u83 83) u89 89),Z3135,Z3135⟩⟩,⟨⟨Z714,Z4338,Z714,Z714⟩,⟨(R u32 Z1630 32),Z6129,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2314,Z7129,Z2314,Z2314⟩,⟨Z3412,(R Z7603 u83 83),Z3412,Z3412⟩⟩,⟨⟨Z1044,Z4578,Z1044,Z1044⟩,⟨(R u116 Z1860 116),(R Z6489 u85 85),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u48 Z2460 48),Z7254,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3637,(R Z7716 u89 89),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3885,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1354 u89 89),Z4911,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u112 Z2064 112),(R Z6905 u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7415 u77 77) u83 83),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4186,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5241,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2224,Z7029,Z2224,Z2224⟩,⟨Z3190,(R Z7515 u89 89),Z3190,Z3190⟩⟩,⟨⟨(R Z771 u77 77),Z4398,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1656 96),(R Z6293 u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2346 u77 77),Z7186,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3454,(R (R Z7636 u85 85) u89 89),Z3454,Z3454⟩⟩,⟨⟨Z1137,Z4646,Z1137,Z1137⟩,⟨Z1934,Z6723,Z1934,Z1934⟩,⟨(R u112 Z2487 112),(R (R Z7295 u77 77) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3697,Z7753,Z3697,Z3697⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39846 ok39846)
