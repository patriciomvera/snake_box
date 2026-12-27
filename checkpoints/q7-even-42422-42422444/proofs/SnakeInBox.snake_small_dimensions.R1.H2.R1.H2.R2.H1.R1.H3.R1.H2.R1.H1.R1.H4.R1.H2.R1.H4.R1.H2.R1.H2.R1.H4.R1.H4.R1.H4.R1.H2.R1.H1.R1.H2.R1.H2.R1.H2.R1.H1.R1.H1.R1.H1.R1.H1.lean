import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s41306 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 111055640870948) (lf 57349)) (node (lf 855780697969082510) (lf 981902377450422358) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 5436448785) (lf 6863008549512073887796) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028083) (lf 134150351650836) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 87420906365067) (lf 1134996726496591896) (lf 1126035154961088550) (lf 87420906365067)) (node (lf 1107989974287310998) (lf 9150296712871999160344) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804653068499) (lf 294945) (lf 135804653068499) (lf 135804653068499)) (node (lf 2072701) (lf 134156257230956) (lf 2072701) (lf 2072701))) (node (node (lf 84628054144109948558278664) (lf 963862690173468712) (lf 1107994367903989830) (lf 84628054144109948558278664)) (node (lf 4228309023) (lf 7379472334386467536924) (lf 4228309023) (lf 4228309023)) (node (lf 6376087631) (lf 78074452492296) (lf 6376087631) (lf 6376087631)) (node (lf 3277079) (lf 81366410887188) (lf 3277079) (lf 3277079))) (node (node (lf 29140078370853) (lf 1144021519816441908) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125765) (lf 9371720700947792756776) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941739) (lf 945830694041731080) (lf 1941739) (lf 1941739)) (node (lf 3162443) (lf 945838390623109142) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 734173610343907344) (lf 115455700910116) (lf 10000343173)) (node (lf 11879686313) (lf 5829855753602429288464) (lf 11879686313) (lf 11879686313)) (node (lf 50033618231379) (lf 8043744285419708792884) (lf 50033618231379) (lf 50033618231379)) (node (lf 8523800663) (lf 16375513124) (lf 8523800663) (lf 8523800663))) (node (node (lf 114908697059465) (lf 954870333855924252) (lf 9076707904856236048426) (lf 114908697059465)) (node (lf 16711622839) (lf 7895981166252251250712) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 88520215805966) (lf 5973401685) (lf 5973401685)) (node (lf 1153060609204256956) (lf 6272568603073497448462) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 7969822190145161576596) (lf 900827139401121836) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 516129) (lf 7822257242551085383708) (lf 516129) (lf 516129)) (node (lf 17114587343) (lf 639585917232857096) (lf 17114587343) (lf 17114587343)) (node (lf 3490079) (lf 81370840088596) (lf 3490079) (lf 3490079))) (node (node (lf 57727112241189) (lf 918836589504331834) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416455883) (lf 7822320299542938452008) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639378441399271468) (lf 1062924286098292744) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3342675) (lf 9076563778673043652630) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40134926082057) (lf 981874338628845584) (lf 1062942977795899430) (lf 40134926082057)) (node (lf 64324987412501) (lf 8043492064049366286352) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 9371864823832450269238) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 111062083518506) (lf 2039929) (lf 2039929))) (node (node (lf 99516339658901) (lf 900809546275553310) (lf 111057654333490) (lf 99516339658901)) (node (lf 16845873339) (lf 9371765728147973521432) (lf 16845873339) (lf 16845873339)) (node (lf 14564368537) (lf 107756703219745) (lf 14564368537) (lf 14564368537)) (node (lf 1056895) (lf 1098956382188912654) (lf 1056895) (lf 1056895))) (node (node (lf 119859250970762) (lf 819750800632234030) (lf 119859250970762) (lf 119859250970762)) (node (lf 1663171) (lf 7600815249972386922526) (lf 1663171) (lf 1663171)) (node (lf 1826977) (lf 666607518621007880) (lf 1826977) (lf 1826977)) (node (lf 3506479) (lf 7305793440084505690132) (lf 3506479) (lf 3506479))) (node (node (lf 32438613270539) (lf 963880284506996808) (lf 32438613270539) (lf 32438613270539)) (node (lf 114362968260804) (lf 9372062974519473537064) (lf 114362968260804) (lf 114362968260804)) (node (lf 16174932143) (lf 9076707886164538376200) (lf 16174932143) (lf 16174932143)) (node (lf 3440993) (lf 9076689879462610255894) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2885804043) (lf 878300893584719896) (lf 1107993268392067110) (lf 2885804043)) (node (lf 65424767508519) (lf 7895909108658213191704) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098997070629994644) (lf 9298077857433082495048) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 69827377979451) (lf 115462009143366) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 47832447049751) (lf 774711505823563816) (lf 8707755023276515573828) (lf 47832447049751)) (node (lf 12685107373) (lf 6641539521041959993372) (lf 12685107373) (lf 12685107373)) (node (lf 14698569931) (lf 6979731489) (lf 14698569931) (lf 14698569931)) (node (lf 3449251) (lf 9002956941965119864846) (lf 3449251) (lf 3449251))) (node (node (lf 12819095703) (lf 878304193998700596) (lf 12819095703) (lf 12819095703)) (node (lf 47834058006599) (lf 6862999530218191224862) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676933) (lf 765686706262540296) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 945837292588253204) (lf 3375425) (lf 3375425))) (node (node (lf 130304812884139) (lf 1144026466477916236) (lf 130304812884139) (lf 130304812884139)) (node (lf 13893198023) (lf 7527172396562072010796) (lf 13893198023) (lf 13893198023)) (node (lf 1153054011597390000) (lf 111060204470286) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3277173) (lf 3355754532) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 134148203626532) (lf 1335429)) (node (lf 3288719377) (lf 1144031964036055126) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 9371765743541136310324) (lf 14027448525) (lf 14027448525)) (node (lf 136905641074869) (lf 115458787917846) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 113810124972175) (lf 878288799225069596) (lf 7453367404769078444074) (lf 113810124972175)) (node (lf 3825655849) (lf 6420223625954293252120) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164759) (lf 11408850977) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792889672658419772) (lf 137455329034356) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84122774184073) (lf 1116985077504344104) (lf 945866979402203210) (lf 84122774184073)) (node (lf 8523341855) (lf 9371720694350722990108) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 9127116808) (lf 8523604055) (lf 8523604055)) (node (lf 3473689) (lf 945837291111481364) (lf 3473689) (lf 3473689))) (node (node (lf 30239724216359) (lf 918834390481076278) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502109321) (lf 7527082322370501181480) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056427) (lf 1107960283042988040) (lf 2056427) (lf 2056427)) (node (lf 3391821) (lf 82466727837718) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1543577607) (lf 774708755769425936) (lf 135247849914404) (lf 1543577607)) (node (lf 16174686377) (lf 6641512492847125954576) (lf 16174686377) (lf 16174686377)) (node (lf 120410953392339) (lf 7527109351664846848054) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672243) (lf 409638) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 936836693155233928) (lf 1134996726765027356) (lf 1062942977796407338) (lf 936836693155233928)) (node (lf 12416524441) (lf 6715425574329711493144) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 945837291111456788) (lf 5973385289) (lf 5973385289)) (node (lf 14093889002893577470014) (lf 675618016410648590) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 12550660253) (lf 954857689941966892) (lf 12550660253) (lf 12550660253)) (node (lf 466977) (lf 7822338307344378200092) (lf 466977) (lf 466977)) (node (lf 778333) (lf 639585920856735752) (lf 778333) (lf 778333)) (node (lf 3260709) (lf 765693303869227028) (lf 3260709) (lf 3260709))) (node (node (lf 57727649128457) (lf 981886984287633466) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634058123378647646346) (lf 9371846801737359360040) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104396091565) (lf 7453367386077380771848) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408215) (lf 945838390623223830) (lf 3408215) (lf 3408215)))) (node (node (node (lf 110510650499205) (lf 1144003925214478352) (lf 115454224252966) (lf 110510650499205)) (node (lf 93091568025198314593337380) (lf 7895963147455695224848) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307530389) (lf 9371909859828724056118) (lf 119311307530389) (lf 119311307530389)) (node (lf 113643749955257345633878072) (lf 137450362978346) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 117108525670533) (lf 927831144039825438) (lf 1108000964973576242) (lf 117108525670533)) (node (lf 1548349) (lf 7527172385566955733016) (lf 1548349) (lf 1548349)) (node (lf 9150562459341049888920) (lf 129749620129825) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105599) (lf 1062927584633176078) (lf 2105599) (lf 2105599))) (node (node (lf 10478164998020239958036) (lf 918829992434565166) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1459212463857270853) (lf 7379472335485979164702) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1925349) (lf 675614713446580232) (lf 1925349) (lf 1925349)) (node (lf 3309875) (lf 8707745989688981749780) (lf 3309875) (lf 3309875))) (node (node (lf 102816082665643) (lf 1135017068199903304) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 7822230229749414133804) (lf 1695823) (lf 1695823)) (node (lf 131957100495022) (lf 1098953083654569992) (lf 131957100495022) (lf 131957100495022)) (node (lf 3539297) (lf 9002920917566147346454) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11476787339) (lf 878304192119652376) (lf 108858631045158) (lf 11476787339)) (node (lf 30239992635415) (lf 9371648634557661675544) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003799) (lf 8043735291414593568844) (lf 65426781003799) (lf 65426781003799)) (node (lf 1702429936633724986) (lf 135253218738246) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10256777044239291965446) (lf 878300894658461736) (lf 9076743947946906239044) (lf 10256777044239291965446)) (node (lf 12685058205) (lf 7822131141761518780444) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 945863679390810145) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 1107963581578412046) (lf 3326217) (lf 3326217))) (node (node (lf 14966841503) (lf 918841538447507508) (lf 14966841503) (lf 14966841503)) (node (lf 117661167575234) (lf 7379517371482252951582) (lf 117661167575234) (lf 117661167575234)) (node (lf 860199) (lf 909801896485879816) (lf 860199) (lf 860199)) (node (lf 3506497) (lf 1062930883168501780) (lf 3506497) (lf 3506497))) (node (node (lf 1062952877965025450) (lf 981897979403911246) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 14966972615) (lf 9371846803936382615596) (lf 14966972615) (lf 14966972615)) (node (lf 16846348531) (lf 134149948997646) (lf 16846348531) (lf 16846348531)) (node (lf 3375481) (lf 129749620146212) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 106663500660868) (lf 3408255) (lf 945863679390810148) (lf 106663500660868)) (node (lf 7583703085) (lf 1144034163059310682) (lf 7583703085) (lf 7583703085)) (node (lf 14027432137) (lf 7822320306140008218676) (lf 14027432137) (lf 14027432137)) (node (lf 9298276040563618382004) (lf 311332) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 927828394321764490) (lf 783715955829489692) (lf 9076680883258471776298) (lf 927828394321764490)) (node (lf 3825639449) (lf 7895963151853741735960) (lf 3825639449) (lf 3825639449)) (node (lf 135804116066455) (lf 13556596769) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067245805) (lf 666610813532012558) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 119307280507017) (lf 783720904101576748) (lf 1098993765584797778) (lf 119307280507017)) (node (lf 17114325179) (lf 7896017197248293535772) (lf 17114325179) (lf 17114325179)) (node (lf 8523603999) (lf 9127657480) (lf 8523603999) (lf 8523603999)) (node (lf 3391773) (lf 1107966880112738324) (lf 3391773) (lf 3391773))) (node (node (lf 3691372583) (lf 981884785264377910) (lf 3691372583) (lf 3691372583)) (node (lf 972891882211819656) (lf 6863008542915004121128) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16846250155) (lf 7305676339897124077576) (lf 16846250155) (lf 16846250155)) (node (lf 3440975) (lf 1062931982679588886) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2617368583) (lf 837759150552727568) (lf 1126034055449444388) (lf 2617368583)) (node (lf 168228903354419) (lf 6198817656675055681552) (lf 168228903354419) (lf 168228903354419)) (node (lf 1089990970954113218) (lf 7527172402059630149686) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140204444672183) (lf 14093533222) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1220629) (lf 774708756708950046) (lf 891820483057057842) (lf 1220629)) (node (lf 1531963) (lf 7822230218754297856024) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 1107966880112713748) (lf 5973286937) (lf 5973286937)) (node (lf 17114816759) (lf 765690004797423630) (lf 17114816759) (lf 17114816759))) (node (node (lf 14698373277) (lf 981879287706239020) (lf 14698373277) (lf 14698373277)) (node (lf 1564857) (lf 7896161312436369653788) (lf 1564857) (lf 1564857)) (node (lf 778273) (lf 9224011622776840503304) (lf 778273) (lf 778273)) (node (lf 3424553) (lf 9002776801278559600660) (lf 3424553) (lf 3424553))) (node (node (lf 101166882300040) (lf 1135009371618508858) (lf 101166882300040) (lf 101166882300040)) (node (lf 59928820162635) (lf 8043699242826365239336) (lf 59928820162635) (lf 59928820162635)) (node (lf 9298240007368016167084) (lf 9224254817156718952456) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3359067) (lf 7305793441184017317910) (lf 3359067) (lf 3359067)))) (node (node (node (lf 110512261177481) (lf 878288798956634136) (lf 135247849472038) (lf 110512261177481)) (node (lf 134702859460757) (lf 6346382606463792283672) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771141) (lf 7896125300132025040954) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641107641) (lf 16509747250) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 954848893111279748) (lf 963877533244899358) (lf 137447141605426) (lf 954848893111279748)) (node (lf 8389107771) (lf 9371846792941266337816) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357961290) (lf 93469293232166) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162371) (lf 9224254820455253835790) (lf 3162371) (lf 3162371))) (node (node (lf 103364831715476) (lf 981880387217866798) (lf 103364831715476) (lf 103364831715476)) (node (lf 117111747322053) (lf 7895981169550786134046) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 7305586267904576503816) (lf 1990891) (lf 1990891)) (node (lf 3424565) (lf 7748524305053594992660) (lf 3424565) (lf 3424565))) (node (node (lf 8633913990596238000266) (lf 954875282128011340) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12322848423588720590862) (lf 7527091331768779194412) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13577380161132188991536) (lf 9076897037348888281096) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3375473) (lf 9076743922658138800150) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13624500363) (lf 918841536568459288) (lf 1107996566926999590) (lf 13624500363)) (node (lf 65424633159703) (lf 6641539518842936737816) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215052822) (lf 74769206878216) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067229403) (lf 135253487173706) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 118209782210711) (lf 878304193193394216) (lf 909835983359918150) (lf 118209782210711)) (node (lf 16980091037) (lf 9371657643955939688476) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 1107993268392067105) (lf 6241820749) (lf 6241820749)) (node (lf 3408145) (lf 675621310516346900) (lf 3408145) (lf 3408145))) (node (node (lf 270365) (lf 963869287243235380) (lf 270365) (lf 270365)) (node (lf 57729259987013) (lf 7822257243650597011486) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121098345) (lf 1098953083654012936) (lf 8121098345) (lf 8121098345)) (node (lf 3227973) (lf 9003074038853966594068) (lf 3227973) (lf 3227973))) (node (node (lf 26941189349415) (lf 1144027565989544014) (lf 26941189349415) (lf 26941189349415)) (node (lf 8191291231262545068174) (lf 9371864818334892130348) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 93468420816916) (lf 2007157) (lf 2007157)) (node (lf 3473785) (lf 93461844148260) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 4630585349) (lf 3539327) (lf 108858631045156) (lf 4630585349)) (node (lf 11879702701) (lf 1135043456478969976) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 7896125296833490157620) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 13556596772) (lf 2023543) (lf 2023543))) (node (node (lf 10035389090458612408334) (lf 900809546141335580) (lf 891806191687614506) (lf 10035389090458612408334)) (node (lf 8120639513) (lf 7379472332187444281368) (lf 8120639513) (lf 8120639513)) (node (lf 9076770979996205891734) (lf 2105448) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609606975724) (lf 9076464695083194810382) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 119309428007061) (lf 878301994438541356) (lf 1099008059235991656) (lf 119309428007061)) (node (lf 12819226783) (lf 7527091322972686172188) (lf 12819226783) (lf 12819226783)) (node (lf 14967070879) (lf 5534662808028219293704) (lf 14967070879) (lf 14967070879)) (node (lf 3359007) (lf 882786895388786708) (lf 3359007) (lf 3359007))) (node (node (lf 1384489) (lf 1135007172595253302) (lf 1384489) (lf 1384489)) (node (lf 50032947060747) (lf 7379535391378320605224) (lf 50032947060747) (lf 50032947060747)) (node (lf 68727060930605) (lf 9002776794681489833992) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162451) (lf 765694403380854806) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1122313) (lf 918841536031588368) (lf 891806189405683750) (lf 1122313)) (node (lf 31339638579237) (lf 6862900443329807499280) (lf 31339638579237) (lf 31339638579237)) (node (lf 46734814781461) (lf 9371846809433940754486) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144050661371822262) (lf 16509747238) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 46732801155093) (lf 878300893987373086) (lf 1107993268392067122) (lf 46732801155093)) (node (lf 94905178124558541550665770) (lf 7527091320773662916632) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885015) (lf 1107967979624341526) (lf 16711885015) (lf 16711885015)) (node (lf 17114816703) (lf 882783596853903374) (lf 17114816703) (lf 17114816703))) (node (node (lf 102265185861770) (lf 1135001675037114412) (lf 102265185861770) (lf 102265185861770)) (node (lf 1515697) (lf 6346436652957855711262) (lf 1515697) (lf 1515697)) (node (lf 106390194915959185433296928) (lf 666607514997129224) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260715) (lf 81370840186900) (lf 3260715) (lf 3260715))) (node (node (lf 101166882300040) (lf 927851485340483656) (lf 101166882300040) (lf 101166882300040)) (node (lf 130306155323595) (lf 9371900844932887904296) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007367613317292) (lf 9076689871766028861448) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3539291) (lf 9076680872263355498518) (lf 3539291) (lf 3539291)))) (node (node (node (lf 900812294115631236) (lf 878296495538143256) (lf 945863679390810150) (lf 900812294115631236)) (node (lf 134153036538004) (lf 7379400274593406222360) (lf 134153036538004) (lf 134153036538004)) (node (lf 1098997070630109380) (lf 8043744288718243676218) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153058410315055288) (lf 129755526299716) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1237015) (lf 1134996726899245086) (lf 1126035154961088562) (lf 1237015)) (node (lf 4094009373) (lf 9371900836136794882072) (lf 4094009373) (lf 4094009373)) (node (lf 14967070931) (lf 137447141064737) (lf 14967070931) (lf 14967070931)) (node (lf 3318163) (lf 9076689875064563744782) (lf 3318163) (lf 3318163))) (node (node (lf 10551960982613844549654) (lf 1144009973803499566) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 8412634141899923931268) (lf 7379481342685233922078) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 9002686722688942260232) (lf 1990819) (lf 1990819)) (node (lf 3391803) (lf 9224263830953043476500) (lf 3391803) (lf 3391803))) (node (node (lf 33538124898341) (lf 981896882039767116) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448519) (lf 9371765739143089799212) (lf 14027448519) (lf 14027448519)) (node (lf 16175177937) (lf 9529753614) (lf 16175177937) (lf 16175177937)) (node (lf 3482023) (lf 9076897045045469675542) (lf 3482023) (lf 3482023)))) (node (node (node (lf 43433863553039) (lf 963859940656201752) (lf 135247849914406) (lf 43433863553039)) (node (lf 135802505322647) (lf 7600770210677578252312) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415303) (lf 1107960283781840904) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372081034555501134042) (lf 15838576744) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 117659959279767) (lf 918841537642201128) (lf 9076743949046417866822) (lf 117659959279767)) (node (lf 4228341807) (lf 7822176177757792567324) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 1107994367903711265) (lf 6241755165) (lf 6241755165)) (node (lf 3522833) (lf 7748308132271480815636) (lf 3522833) (lf 3522833))) (node (node (lf 1319069) (lf 1080962877555081268) (lf 1319069) (lf 1319069)) (node (lf 57729259970569) (lf 6715389554328785485864) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 74770146443272) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424585) (lf 765694402843934742) (lf 3424585) (lf 3424585))) (node (node (lf 11142112670088899674126) (lf 1117009266760155220) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 7583965263) (lf 8043744281021662281772) (lf 7583965263) (lf 7583965263)) (node (lf 68727329169461) (lf 111060607123476) (lf 68727329169461) (lf 68727329169461)) (node (lf 3244411) (lf 1098971775351734308) (lf 3244411) (lf 3244411)))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 115454224252964) (lf 90117)) (node (lf 1450033) (lf 1080981569252753494) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 7379517383576880857140) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028069) (lf 135249863294996) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 96216999387275) (lf 1144003925751349272) (lf 93465468092458) (lf 96216999387275)) (node (lf 135252682399894) (lf 9297870665461944008728) (lf 135252682399894) (lf 135252682399894)) (node (lf 122609976631447) (lf 1318948) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727732084845) (lf 135255768875116) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84628054252200188107210772) (lf 963877533915988008) (lf 1126008766681907270) (lf 84628054252200188107210772)) (node (lf 8523341879) (lf 7527046286976412385308) (lf 8523341879) (lf 8523341879)) (node (lf 8523604059) (lf 81372987424776) (lf 8523604059) (lf 8523604059)) (node (lf 3375385) (lf 765693303332306964) (lf 3375385) (lf 3375385))) (node (node (lf 1315075283132653572) (lf 837769597188259894) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 110514274869385) (lf 7379481348182792060968) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 74773770321928) (lf 16846266603) (lf 16846266603)) (node (lf 3244363) (lf 82470351699990) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221568645) (lf 878288798419763216) (lf 1098993765584617508) (lf 13221568645)) (node (lf 11879686289) (lf 6198790635077291409424) (lf 11879686289) (lf 11879686289)) (node (lf 185823237144659) (lf 9371909858729212428340) (lf 185823237144659) (lf 185823237144659)) (node (lf 8523800631) (lf 16509747236) (lf 8523800631) (lf 8523800631))) (node (node (lf 114910844559503) (lf 963859940924637212) (lf 945849387216158762) (lf 114910844559503)) (node (lf 12416622761) (lf 8043555118842196099096) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 88520216346638) (lf 5973401673) (lf 5973401673)) (node (lf 2089087) (lf 675618012786769934) (lf 2089087) (lf 2089087))) (node (node (lf 7969822190145161576584) (lf 918828892922937388) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1056831) (lf 9371783744745506291740) (lf 1056831) (lf 1056831)) (node (lf 14966972575) (lf 7231763262812585050120) (lf 14966972575) (lf 14966972575)) (node (lf 3522847) (lf 1098959680723795988) (lf 3522847) (lf 3522847))) (node (node (lf 57727112241161) (lf 927843788759089210) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478226456770) (lf 7896107275837910876200) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104396091627) (lf 1098953083654127624) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391829) (lf 9224137731262988501014) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760605869319544422404) (lf 1080953530431176720) (lf 1107978974740693030) (lf 79791760605869319544422404)) (node (lf 33538661720085) (lf 9297870661063897497616) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400518164) (lf 7896161326730020814902) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440393833) (lf 11409358890) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 117108525703317) (lf 900827138461597726) (lf 1107996566926999602) (lf 117108525703317)) (node (lf 16845889723) (lf 7822257240352062128152) (lf 16845889723) (lf 16845889723)) (node (lf 16711885001) (lf 108856349065249) (lf 16711885001) (lf 16711885001)) (node (lf 1056893) (lf 1107963581577871374) (lf 1056893) (lf 1056893))) (node (node (lf 1286173) (lf 837765199141748782) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 7895963155152276619294) (lf 1728707) (lf 1728707)) (node (lf 1777873) (lf 9002677715489687502856) (lf 1777873) (lf 1777873)) (node (lf 3162419) (lf 7453367392674450538516) (lf 3162419) (lf 3162419))) (node (node (lf 1342097980676988938) (lf 981894680869027912) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 129756332400842) (lf 6862999537914772619308) (lf 129756332400842) (lf 129756332400842)) (node (lf 17114456239) (lf 945830695518486536) (lf 17114456239) (lf 17114456239)) (node (lf 3473761) (lf 9224263832052555104278) (lf 3473761) (lf 3473761)))) (node (node (node (lf 5033287691) (lf 819744752580083736) (lf 1126007667169984550) (lf 5033287691)) (node (lf 34638307680295) (lf 8043483061248158040088) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761367) (lf 8855365006862502707272) (lf 1761367) (lf 1761367)) (node (lf 68727731871803) (lf 13288407110) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10256632915856673923078) (lf 783718705078321192) (lf 9076689904751377694788) (lf 10256632915856673923078)) (node (lf 12685107357) (lf 7379409283991684235292) (lf 12685107357) (lf 12685107357)) (node (lf 16846119123) (lf 135247849472033) (lf 16846119123) (lf 16846119123)) (node (lf 3482023) (lf 9076743918260092289038) (lf 3482023) (lf 3482023))) (node (node (lf 14966579351) (lf 900818892459933748) (lf 14966579351) (lf 14966579351)) (node (lf 5839118407) (lf 7379508364282998194206) (lf 5839118407) (lf 5839118407)) (node (lf 16443547845) (lf 74770146426888) (lf 16443547845) (lf 16443547845)) (node (lf 3408193) (lf 8707809040083765051412) (lf 3408193) (lf 3408193))) (node (node (lf 103365905588394) (lf 1144026468625399884) (lf 103365905588394) (lf 103365905588394)) (node (lf 113813078204559) (lf 7822320301741961707564) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 115458251046926) (lf 16577896691) (lf 16577896691)) (node (lf 3309941) (lf 107756703236132) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 135247849472036) (lf 1597573)) (node (lf 7583703087) (lf 1144031966183538774) (lf 7583703087) (lf 7583703087)) (node (lf 14027448521) (lf 7379535397975390371892) (lf 14027448521) (lf 14027448521)) (node (lf 139104664330421) (lf 10067181590) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 113811198713999) (lf 756694358065217564) (lf 7748515309948968140842) (lf 113811198713999)) (node (lf 3825655833) (lf 6715371531134182948888) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068487) (lf 1056818) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852675792889672658288700) (lf 137455463252086) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101715094462613) (lf 1134999476013858856) (lf 1107996566927245386) (lf 101715094462613)) (node (lf 12819325111) (lf 7379508363183486566428) (lf 12819325111) (lf 12819325111)) (node (lf 6376054815) (lf 9127215112) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 81370840072212) (lf 3490073) (lf 3490073))) (node (node (lf 3154452519) (lf 927841589735833654) (lf 3154452519) (lf 3154452519)) (node (lf 972891882211819716) (lf 7896017203845363302440) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1925323) (lf 1125974681820905480) (lf 1925323) (lf 1925323)) (node (lf 3457357) (lf 891795194289373206) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617319431) (lf 783715955024183312) (lf 137447141605412) (lf 2617319431)) (node (lf 16174686353) (lf 6862873421732043227152) (lf 16174686353) (lf 16174686353)) (node (lf 981902380739748034) (lf 7822257256844736544822) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136905775538391) (lf 13153894438) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 936845490254913678) (lf 1144003926019784732) (lf 1098971775352242218) (lf 936845490254913678)) (node (lf 16711622825) (lf 6862999526919656341528) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 81370840047636) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186634616894) (lf 9076473702282449567758) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14698143901) (lf 954870334929666092) (lf 14698143901) (lf 14698143901)) (node (lf 401441) (lf 8043699236229295472668) (lf 401441) (lf 401441)) (node (lf 778329) (lf 8707502788712033533960) (lf 778329) (lf 778329)) (node (lf 3309861) (lf 7231889370199221420052) (lf 3309861) (lf 3309861))) (node (node (lf 89462576903014139050622984) (lf 981891933633462330) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8634058124478159274122) (lf 7600977385056530694184) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057627309) (lf 7748515291257270468616) (lf 132507057627309) (lf 132507057627309)) (node (lf 3424599) (lf 82470351814678) (lf 3424599) (lf 3424599)))) (node (node (node (lf 92919001325701) (lf 734172511369134104) (lf 6979731494) (lf 92919001325701)) (node (lf 93091568025198314593337364) (lf 7527091316375616405520) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319301) (lf 9371927874227233570870) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554777) (lf 852018) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 117110136348821) (lf 954852741804097566) (lf 129749620686898) (lf 117110136348821)) (node (lf 4094124085) (lf 7822320290746845429784) (lf 4094124085) (lf 4094124085)) (node (lf 1794139) (lf 134148203511841) (lf 1794139) (lf 1794139)) (node (lf 2105597) (lf 1098956382189010958) (lf 2105597) (lf 2105597))) (node (node (lf 1279072875734892573) (lf 927837191689322542) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1459208065542299652) (lf 7527046288075924013086) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1990885) (lf 6272568599774962565128) (lf 1990885) (lf 1990885)) (node (lf 3326259) (lf 9002893894868871446548) (lf 3326259) (lf 3326259))) (node (node (lf 6862972516324592599178) (lf 1144024267454660680) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 43435743043599) (lf 7896017206044386557996) (lf 43435743043599) (lf 43435743043599)) (node (lf 139654084542638) (lf 1107960283043528712) (lf 139654084542638) (lf 139654084542638)) (node (lf 3244397) (lf 9076707893861119770646) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13624270987) (lf 900809545872900120) (lf 1062958370958917670) (lf 13624270987)) (node (lf 65424633258023) (lf 6198817661073102192664) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907527) (lf 9298113888429124780108) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204713140467) (lf 115462277578826) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 100615985504407) (lf 819747502097350696) (lf 1062957271447568452) (lf 100615985504407)) (node (lf 16980091061) (lf 7895918118056491204636) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 945863682545041476) (lf 6241869901) (lf 6241869901)) (node (lf 3260687) (lf 9224434964440348983310) (lf 3260687) (lf 3260687))) (node (node (lf 8191210140627843072142) (lf 927840490224205876) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117661570228418) (lf 7527091324072197799966) (lf 117661570228418) (lf 117661570228418)) (node (lf 974919) (lf 945830694041714696) (lf 974919) (lf 974919)) (node (lf 3522881) (lf 1098959680724336660) (lf 3522881) (lf 3522881))) (node (node (lf 129754989961386) (lf 1080977171206242382) (lf 129754989961386) (lf 129754989961386)) (node (lf 122609439662223) (lf 7822338316140471222316) (lf 122609439662223) (lf 122609439662223)) (node (lf 16577880275) (lf 135249460641806) (lf 16577880275) (lf 16577880275)) (node (lf 3408249) (lf 134148203528228) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1089541) (lf 3441023) (lf 107759119400996) (lf 1089541)) (node (lf 3288670225) (lf 1117024659922944112) (lf 3288670225) (lf 3288670225)) (node (lf 16174948557) (lf 7896107282434980642868) (lf 16174948557) (lf 16174948557)) (node (lf 9150688575524852891828) (lf 409636) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 927837190414786698) (lf 810737553593761820) (lf 9224254835848416624682) (lf 927837190414786698)) (node (lf 8120639541) (lf 9371702677753190219800) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571270) (lf 13557047370) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067245757) (lf 7748299121773691174926) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 119309428007063) (lf 878297596391964716) (lf 1108000964973756498) (lf 119309428007063)) (node (lf 12819292335) (lf 9371756723147742019612) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 129751499767816) (lf 14967070935) (lf 14967070935)) (node (lf 3440925) (lf 1125981278890655764) (lf 3440925) (lf 3440925))) (node (node (lf 3154436103) (lf 981891933365026870) (lf 3154436103) (lf 3154436103)) (node (lf 972891882211803272) (lf 7379517376979811090472) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15772246187) (lf 7453250292487068925960) (lf 15772246187) (lf 15772246187)) (node (lf 3457359) (lf 1098960780235423766) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2617434119) (lf 900809545336029200) (lf 1126035154961088548) (lf 2617434119)) (node (lf 168229171789875) (lf 6346391609265000529936) (lf 168229171789875) (lf 168229171789875)) (node (lf 1744981) (lf 7822320307239519846454) (lf 1744981) (lf 1744981)) (node (lf 136905775308983) (lf 852006) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 29139004497941) (lf 878296495940796446) (lf 945863679390810162) (lf 29139004497941)) (node (lf 33539064487979) (lf 7896017195049270280216) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901657) (lf 82465788272662) (lf 8120901657) (lf 8120901657)) (node (lf 140204578889951) (lf 78072305188878) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 12550660235) (lf 981891932693938220) (lf 12550660235) (lf 12550660235)) (node (lf 1564849) (lf 8043735265026314502172) (lf 1564849) (lf 1564849)) (node (lf 761889) (lf 5534689829625983565832) (lf 761889) (lf 761889)) (node (lf 3522857) (lf 882786895388885012) (lf 3522857) (lf 3522857))) (node (node (lf 12349472937) (lf 1144016570873266234) (lf 12349472937) (lf 12349472937)) (node (lf 51132458688581) (lf 9371864816135868874792) (lf 51132458688581) (lf 51132458688581)) (node (lf 8855504637150434525356) (lf 891787499989942280) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3391835) (lf 7748515298953851863062) (lf 3391835) (lf 3391835)))) (node (node (node (lf 110512261243017) (lf 756694357796782104) (lf 137447141163046) (lf 110512261243017)) (node (lf 103366442524820) (lf 6420169582758764707864) (lf 103366442524820) (lf 103366442524820)) (node (lf 119311307415701) (lf 9371864826031473524794) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153058410315284696) (lf 16778215474) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 954862087519273109) (lf 981874339568369694) (lf 1099008059235991602) (lf 954862087519273109)) (node (lf 4094074925) (lf 7822338305145354944536) (lf 4094074925) (lf 4094074925)) (node (lf 12765696389844770185298) (lf 3355754529) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3227907) (lf 7453376396575170412558) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 1080959579020197934) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 8855211861385427648542) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 7748308125674411048968) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 891794097059708948) (lf 3359031) (lf 3359031))) (node (node (lf 8633913991695749628042) (lf 963882481382768716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858300615) (lf 7822239236948668891180) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132188794928) (lf 9224470989938833129480) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3408241) (lf 1062931982680129558) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1171471) (lf 927831143637172248) (lf 1098993765584617510) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 6862900447727854010392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 74769341095944) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067229371) (lf 14093713490) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 100066162573463) (lf 900812295390167080) (lf 9002920943954426413126) (lf 100066162573463)) (node (lf 9298010295745849426076) (lf 6346436651858344083484) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8389369941) (lf 909835981346619425) (lf 8389369941) (lf 8389369941)) (node (lf 3440913) (lf 675621311321653268) (lf 3440913) (lf 3440913))) (node (node (lf 270361) (lf 963877534721294388) (lf 270361) (lf 270361)) (node (lf 40136939708425) (lf 9297996769550045495326) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161833) (lf 1107960283042971656) (lf 7584161833) (lf 7584161833)) (node (lf 3260741) (lf 9076897043945958047764) (lf 3260741) (lf 3260741))) (node (node (lf 26941189349391) (lf 963886879429279828) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 7896161321232462676012) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 9932521492) (lf 68727597867093) (lf 68727597867093)) (node (lf 3506553) (lf 882798990016725028) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 2483200005) (lf 734170311808974864) (lf 1098987168514752548) (lf 2483200005)) (node (lf 11879702697) (lf 1144050655733727352) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 9371864822732938641460) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511255) (lf 14093533220) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82209907429036952849072136) (lf 918823944650850332) (lf 9002902914162754109482) (lf 82209907429036952849072136)) (node (lf 12416639157) (lf 7527046284777389129752) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061472918) (lf 15838576673) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345131196) (lf 9224038647673139658766) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 119309428007049) (lf 837764099630121004) (lf 1108015258624950376) (lf 119309428007049)) (node (lf 17114325167) (lf 7822239228152575868956) (lf 17114325167) (lf 17114325167)) (node (lf 14967038159) (lf 639585916293333000) (lf 14967038159) (lf 14967038159)) (node (lf 3408159) (lf 891794094777745428) (lf 3408159) (lf 3408159))) (node (node (lf 26940786663461) (lf 1144014371850010678) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486230763086635018) (lf 7896044225443127574568) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 62129722466349) (lf 882780298319118344) (lf 62129722466349) (lf 62129722466349)) (node (lf 3227987) (lf 7305676347593705472022) (lf 3227987) (lf 3227987)))) (node (node (node (lf 22541666230281) (lf 927831143100301328) (lf 909820588183601190) (lf 22541666230281)) (node (lf 33538661834789) (lf 7526983229984559317008) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135158293) (lf 7600977392753112088630) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117028513516011702) (lf 16778215462) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 46732801187861) (lf 819744752982736926) (lf 108858631045170) (lf 46732801187861)) (node (lf 11585104751533025091634) (lf 7822239225953552613400) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564384921) (lf 2550431777) (lf 14564384921) (lf 14564384921)) (node (lf 17114783967) (lf 891790796242862094) (lf 17114783967) (lf 17114783967))) (node (node (lf 119857371906186) (lf 1144008874291871788) (lf 119857371906186) (lf 119857371906186)) (node (lf 9445588753034933305504) (lf 6420223629252828135454) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827033) (lf 7231790284410349322248) (lf 1827033) (lf 1827033)) (node (lf 3309867) (lf 1062930883168059412) (lf 3309867) (lf 3309867))) (node (node (lf 1400875) (lf 954873083104755784) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 8043744278822639026216) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175161551) (lf 9224263824355973709832) (lf 16175161551) (lf 16175161551)) (node (lf 3318163) (lf 9224254824853300346902) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900812294652502148) (lf 783715955561054232) (lf 107759119400998) (lf 900812294652502148)) (node (lf 1499191) (lf 7526974227183351070744) (lf 1499191) (lf 1499191)) (node (lf 972894631594852500) (lf 9371909862027747311674) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1153058410180837560) (lf 135253084520516) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 30238650343447) (lf 1135014319085289502) (lf 7453376426261984362564) (lf 30238650343447)) (node (lf 8389107757) (lf 9372062965723380514840) (lf 8389107757) (lf 8389107757)) (node (lf 14967070923) (lf 93469293740074) (lf 14967070923) (lf 14967070923)) (node (lf 3326211) (lf 9224263827654508593166) (lf 3326211) (lf 3326211))) (node (node (lf 10551960982613844549646) (lf 819754099167117364) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8412670170696942895236) (lf 7527055295275178770462) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1597603) (lf 9076473698983914684424) (lf 1597603) (lf 1597603)) (node (lf 3473723) (lf 909808495569223700) (lf 3473723) (lf 3473723))) (node (node (lf 59926403964965) (lf 1080976071694614604) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858267791) (lf 7379535393577343860780) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177905) (lf 9529769998) (lf 16175177905) (lf 16175177905)) (node (lf 3506545) (lf 9224470997635414523926) (lf 3506545) (lf 3506545)))) (node (node (node (lf 43433863667727) (lf 981874339165716504) (lf 137447141605414) (lf 43433863667727)) (node (lf 104465954168982) (lf 7822131139562495524888) (lf 104465954168982) (lf 104465954168982)) (node (lf 119311441649815) (lf 9529729038) (lf 119311441649815) (lf 119311441649815)) (node (lf 9372081034555501134010) (lf 16375513192) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1253401) (lf 927833893154439208) (lf 9224317901636362715206) (lf 1253401)) (node (lf 4228341791) (lf 7895963154052764991516) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 115455700910113) (lf 8389369885) (lf 8389369885)) (node (lf 3178773) (lf 9002686729286012026900) (lf 3178773) (lf 3178773))) (node (node (lf 1319065) (lf 1116991674574110772) (lf 1319065) (lf 1319065)) (node (lf 99135754527527676485877768) (lf 7527046293573482151976) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 882780298319020040) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457353) (lf 82466727821334) (lf 3457353) (lf 3457353))) (node (node (lf 11879702671) (lf 1135023665269669972) (lf 11879702671) (lf 11879702671)) (node (lf 5436465169) (lf 8855401020266358947884) (lf 5436465169) (lf 5436465169)) (node (lf 1675407239156768852) (lf 115458653700116) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3277179) (lf 1107978974740693028) (lf 3277179) (lf 3277179)))))) (node (node (node (node (node (lf 141837671120900) (lf 3441021) (lf 6979731492) (lf 141837671120900)) (node (lf 3288719405) (lf 1117010366271782998) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 7822239241346715402292) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028053) (lf 10066640918) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 113809185431691) (lf 1144021517937393688) (lf 1098971775351799850) (lf 113809185431691)) (node (lf 1515577) (lf 9371657641756916432920) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 1318950) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084797) (lf 137454792163436) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 84628054252200188107210760) (lf 981877088682983464) (lf 9076897071433748742214) (lf 84628054252200188107210760)) (node (lf 4228243487) (lf 7822194192156302082076) (lf 4228243487) (lf 4228243487)) (node (lf 6376087583) (lf 82472499068936) (lf 6376087583) (lf 6376087583)) (node (lf 3408153) (lf 882786895388770324) (lf 3408153) (lf 3408153))) (node (node (lf 1315079681179164676) (lf 900819991971561526) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 114912455614601) (lf 7527055300772736909352) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726091) (lf 1062924286098194440) (lf 15906726091) (lf 15906726091)) (node (lf 3293515) (lf 1098960780235407382) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221666949) (lf 756694357259911184) (lf 1108000964973576228) (lf 13221666949)) (node (lf 16174686381) (lf 6346364587667236257808) (lf 16174686381) (lf 16174686381)) (node (lf 185823505580115) (lf 9371927873127721943092) (lf 185823505580115) (lf 185823505580115)) (node (lf 69826975031351) (lf 16778215460) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 114910844559497) (lf 1080953531236483100) (lf 9002956957358282653738) (lf 114910844559497)) (node (lf 12416622745) (lf 8855211858086892765208) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 81366276644884) (lf 8120901719) (lf 8120901719)) (node (lf 69827243728991) (lf 7305586271203111387150) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 7969822190145161560200) (lf 918841537910636588) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 499769) (lf 7822320292945868685340) (lf 499769) (lf 499769)) (node (lf 17114587295) (lf 7305550239107557474312) (lf 17114587295) (lf 17114587295)) (node (lf 3178789) (lf 1107966880112754708) (lf 3178789) (lf 3178789))) (node (node (lf 26940786647049) (lf 954865386523361338) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043708269824413548682) (lf 8043681228427855724584) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104396091621) (lf 1107960283043086344) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424597) (lf 891795194289471510) (lf 3424597) (lf 3424597)))) (node (node (node (lf 84122371432581) (lf 1116982327450206224) (lf 107756703334438) (lf 84122371432581)) (node (lf 64324987297813) (lf 6420223621556246741008) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 9371900852629469298742) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955258445950812216) (lf 129753781469226) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 117108257235077) (lf 918823944785068062) (lf 115455700910130) (lf 117108257235077)) (node (lf 16845856939) (lf 7896044216647034552344) (lf 16845856939) (lf 16845856939)) (node (lf 14564270233) (lf 115454224138273) (lf 14564270233) (lf 14564270233)) (node (lf 1056889) (lf 765690008958222350) (lf 1056889) (lf 1056889))) (node (node (lf 1279055281669775380) (lf 900815593925050414) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 1613893) (lf 8043537107742221467678) (lf 1613893) (lf 1613893)) (node (lf 1777825) (lf 9076464691784659927048) (lf 1777825) (lf 1777825)) (node (lf 3227955) (lf 7748515297854340235284) (lf 3227955) (lf 3227955))) (node (node (lf 1342104577746755594) (lf 1080973872671359048) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 129756131049668) (lf 7379508371979579588652) (lf 129756131049668) (lf 129756131049668)) (node (lf 139654084772046) (lf 9076743914961557405704) (lf 139654084772046) (lf 139654084772046)) (node (lf 3490145) (lf 7748542320551616135190) (lf 3490145) (lf 3490145)))) (node (node (node (lf 5033517067) (lf 878301993096364056) (lf 909835981346619430) (lf 5033517067)) (node (lf 34638307680279) (lf 8855139800492854706200) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426781003847) (lf 7896161336625625464904) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243499579) (lf 129755660517446) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10256777031044749778950) (lf 878297596123529256) (lf 909834883848290372) (lf 10256777031044749778950)) (node (lf 16980091067) (lf 7526983236581629083676) (lf 16980091067) (lf 16980091067)) (node (lf 16846119115) (lf 891820483057057825) (lf 16846119115) (lf 16846119115)) (node (lf 3514795) (lf 1062927584633618446) (lf 3514795) (lf 3514795))) (node (node (lf 12819095695) (lf 900827139937992756) (lf 12819095695) (lf 12819095695)) (node (lf 963883583378350274) (lf 7600869293167915466782) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 974953) (lf 882780298319003656) (lf 974953) (lf 974953)) (node (lf 3440961) (lf 9002956945263654748180) (lf 3440961) (lf 3440961))) (node (node (lf 1062952877965025450) (lf 954876381639639118) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 14966972619) (lf 7896107278036934131756) (lf 14966972619) (lf 14966972619)) (node (lf 16846332147) (lf 9530310670) (lf 16846332147) (lf 16846332147)) (node (lf 3342709) (lf 108856349081636) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1335435) (lf 3359103) (lf 137447141163044) (lf 1335435)) (node (lf 3288703017) (lf 1080983768276009050) (lf 3288703017) (lf 3288703017)) (node (lf 16174948559) (lf 7896044232040197341236) (lf 16174948559) (lf 16174948559)) (node (lf 9298276040563618513108) (lf 129752439291926) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 113811198828687) (lf 878294296783290396) (lf 882798992432857130) (lf 113811198828687)) (node (lf 8120639543) (lf 7600815246673852039192) (lf 8120639543) (lf 8120639543)) (node (lf 122609976533143) (lf 13153894433) (lf 122609976533143) (lf 122609976533143)) (node (lf 114852675792889672121417788) (lf 5534689832924518449166) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 119307280507029) (lf 1144006675268616232) (lf 9076897073632771997770) (lf 119307280507029)) (node (lf 12819325103) (lf 7527082315773431414812) (lf 12819325103) (lf 12819325103)) (node (lf 8523604047) (lf 107761266884616) (lf 8523604047) (lf 8523604047)) (node (lf 3522841) (lf 1062930883167944724) (lf 3522841) (lf 3522841))) (node (node (lf 3691323431) (lf 954863187500105782) (lf 3691323431) (lf 3691323431)) (node (lf 936859236700815496) (lf 8043591156435308150824) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1925291) (lf 765686706799460360) (lf 1925291) (lf 1925291)) (node (lf 3359055) (lf 945838390623125526) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764803079) (lf 810737552788455440) (lf 1099008059235991588) (lf 4764803079)) (node (lf 8855234388183685070992) (lf 7379382255796850196496) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1089988771796639938) (lf 7896044233139708969014) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 136905775538359) (lf 13288128550) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7674638256168252850312) (lf 756694358199435294) (lf 1107978974741200938) (lf 7674638256168252850312)) (node (lf 16711622809) (lf 7379508360984463310872) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 1098959680723755028) (lf 5973385241) (lf 5973385241)) (node (lf 14093889002893577273406) (lf 9224047654872394416142) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 12550643851) (lf 963864889196724268) (lf 12550643851) (lf 12550643851)) (node (lf 96718788214909369626001440) (lf 9298077833243826683932) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778321) (lf 9002650693891923230728) (lf 778321) (lf 778321)) (node (lf 3326245) (lf 7748398204264028389396) (lf 3326245) (lf 3326245))) (node (node (lf 89464347826477860678582280) (lf 1080966176089964602) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1679437) (lf 7822338313941447966760) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 882780300735184904) (lf 139104127393965) (lf 139104127393965)) (node (lf 3473751) (lf 1098960780235522070) (lf 3473751) (lf 3473751)))) (node (node (node (lf 92919001391241) (lf 878287699444989976) (lf 129749620244518) (lf 92919001391241)) (node (lf 93091568025198314593222676) (lf 5829873772398985314328) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 117112149942421) (lf 7896107285733515526202) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775554745) (lf 15838576690) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 117110136283269) (lf 954870333990141982) (lf 134148204068914) (lf 117110136283269)) (node (lf 4094124077) (lf 7896107267041817853976) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978131) (lf 135247849357345) (lf 67626206978131) (lf 67626206978131)) (node (lf 2105593) (lf 882783599270068238) (lf 2105593) (lf 2105593))) (node (node (lf 10478164998020239958036) (lf 954858789453594670) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1459212463588810756) (lf 7600833264370896437278) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1876163) (lf 675614714251886600) (lf 1876163) (lf 1876163)) (node (lf 3375413) (lf 9224254823753788719124) (lf 3375413) (lf 3375413))) (node (node (lf 8633913991695816810658) (lf 1144024269602144328) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 52232104534031) (lf 9371756731943835041836) (lf 52232104534031) (lf 52232104534031)) (node (lf 139653681889454) (lf 1125974681821446152) (lf 139653681889454) (lf 139653681889454)) (node (lf 3309933) (lf 945838392099880982) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1400971) (lf 900827138058944536) (lf 1107994367903711270) (lf 1400971)) (node (lf 65424633258007) (lf 6346391613663047041048) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 9371900864724097204300) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204713140443) (lf 13556842570) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 118208171548823) (lf 878301994170105896) (lf 1107993268392362052) (lf 118208171548823)) (node (lf 12684992669) (lf 8855148809891132719132) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 1062957271447273505) (lf 8389369947) (lf 8389369947)) (node (lf 3293455) (lf 9076897040647423164430) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 954862087988478004) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 7379535385880762466334) (lf 1646665) (lf 1646665)) (node (lf 974887) (lf 74773770305544) (lf 974887) (lf 974887)) (node (lf 3547567) (lf 1107966880113295380) (lf 3547567) (lf 3547567))) (node (node (lf 129754989985965) (lf 1117005968225271886) (lf 129754989985965) (lf 129754989985965)) (node (lf 13893165199) (lf 7896125292435443646508) (lf 13893165199) (lf 13893165199)) (node (lf 16846315731) (lf 9932406804) (lf 16846315731) (lf 16846315731)) (node (lf 3424633) (lf 135247849373732) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1409359877) (lf 3473791) (lf 1098986069003108388) (lf 1409359877)) (node (lf 7583703081) (lf 1135039058432458864) (lf 7583703081) (lf 7583703081)) (node (lf 14027432081) (lf 9371846808334429126708) (lf 14027432081) (lf 14027432081)) (node (lf 9298262528114529304756) (lf 13153894436) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 927837191354310794) (lf 819744752848519196) (lf 7453376411968333201450) (lf 927837191354310794)) (node (lf 3825541145) (lf 6641602569237720039448) (lf 3825541145) (lf 3825541145)) (node (lf 8191327264458147414166) (lf 852001) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067180221) (lf 666610817155891214) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 101715094446217) (lf 810742501865848876) (lf 9076897078030818508882) (lf 101715094446217)) (node (lf 12819292319) (lf 6863008536317934354460) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 135249057988616) (lf 14967070927) (lf 14967070927)) (node (lf 3473693) (lf 765693303332323348) (lf 3473693) (lf 3473693))) (node (node (lf 3691307015) (lf 1080963977066709046) (lf 3691307015) (lf 3691307015)) (node (lf 1663051) (lf 7896026211044618059816) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 765686710423339016) (lf 1941613) (lf 1941613)) (node (lf 3490127) (lf 1107967979624382486) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4764917767) (lf 900827137522073616) (lf 93461844148262) (lf 4764917767)) (node (lf 168229171806259) (lf 6420178585559972954128) (lf 168229171806259) (lf 168229171806259)) (node (lf 48933972369477) (lf 7896107283534492270646) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204310192311) (lf 15838576678) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 46731190542357) (lf 783715955963707422) (lf 107759119401010) (lf 46731190542357)) (node (lf 34638576115755) (lf 9371756720948718764056) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384981) (lf 882787998994300950) (lf 14564384981) (lf 14564384981)) (node (lf 140204578889919) (lf 1098956382188896270) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 14698143883) (lf 1080958479508570156) (lf 14698143883) (lf 14698143883)) (node (lf 1548473) (lf 9298113862040845713436) (lf 1548473) (lf 1548473)) (node (lf 729121) (lf 666607514057605128) (lf 729121) (lf 729121)) (node (lf 3162411) (lf 891794094777843732) (lf 3162411) (lf 3162411))) (node (node (lf 11812544648) (lf 918844286085726280) (lf 11812544648) (lf 11812544648)) (node (lf 59928551710789) (lf 7896161319033439420456) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368015970476) (lf 8707754990291166740488) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3440987) (lf 882787997316579350) (lf 3440987) (lf 3440987)))) (node (node (node (lf 756688309946753156) (lf 878294296514854936) (lf 891820483057057830) (lf 756688309946753156)) (node (lf 134153036562613) (lf 6641530511643681980440) (lf 134153036562613) (lf 134153036562613)) (node (lf 134704738771093) (lf 7896161328929044070458) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153058410315284664) (lf 111063828348996) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 954862087250813060) (lf 1080953531370700830) (lf 1108019656671526962) (lf 954862087250813060)) (node (lf 4094074909) (lf 9371864807339775852568) (lf 4094074909) (lf 4094074909)) (node (lf 12765696389844770185290) (lf 6979633185) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3260675) (lf 7748524301755060109326) (lf 3260675) (lf 3260675))) (node (node (lf 10551816850933027094542) (lf 1116988376039227438) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 8412670172896167502018) (lf 9297933719155262193694) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 675614717875765256) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 9002902902068126203924) (lf 3424567) (lf 3424567))) (node (node (lf 1417261) (lf 963882483530252364) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 8043600165833586163756) (lf 14027448523) (lf 14027448523)) (node (lf 13577380161131920359472) (lf 81373390077966) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3441009) (lf 1107967979624923158) (lf 3441009) (lf 3441009)))) (node (node (node (lf 25840603766799) (lf 954852741401444376) (lf 1108000964973576230) (lf 25840603766799)) (node (lf 93696104730989123407757334) (lf 7379409281792660979736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415315) (lf 74775448043528) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067032763) (lf 129756465823826) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 117658348617879) (lf 900827139132686376) (lf 9076707920249398837318) (lf 117658348617879)) (node (lf 1564735) (lf 7379454319987958022172) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 108858631045153) (lf 6241820701) (lf 6241820701)) (node (lf 3457297) (lf 7231799298206673846292) (lf 3457297) (lf 3457297))) (node (node (lf 270353) (lf 981883685752750132) (lf 270353) (lf 270353)) (node (lf 57730333745223) (lf 7896107270340352737310) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032777) (lf 1125974681820889096) (lf 8121032777) (lf 8121032777)) (node (lf 3293509) (lf 9224470996535902896148) (lf 3293509) (lf 3293509))) (node (node (lf 34637770743847) (lf 963886881576763476) (lf 34637770743847) (lf 34637770743847)) (node (lf 5436465229) (lf 8043735273822407524396) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867061) (lf 107762072190996) (lf 68727597867061) (lf 68727597867061)) (node (lf 3539321) (lf 891806189405683748) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 4630683653) (lf 878285499884830736) (lf 1107994367903711268) (lf 4630683653)) (node (lf 11879702673) (lf 1144052854756982908) (lf 11879702673) (lf 11879702673)) (node (lf 8855378520966094717072) (lf 7896161325630509187124) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827109511223) (lf 852004) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10035389090458612408328) (lf 927831143905607708) (lf 9076689890457726533674) (lf 10035389090458612408328)) (node (lf 12416639145) (lf 7600833261072361553944) (lf 12416639145) (lf 12416639145)) (node (lf 9076798001593970114710) (lf 78067741761550) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975676) (lf 675618011847245838) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6789122479188201341064) (lf 878304193461829676) (lf 9224480056511715786868) (lf 6789122479188201341064)) (node (lf 17114325151) (lf 9371765730346996776988) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 639585916427550728) (lf 17114587351) (lf 17114587351)) (node (lf 3440927) (lf 909808493555662868) (lf 3440927) (lf 3440927))) (node (node (lf 31338833174565) (lf 900822190994817082) (lf 31338833174565) (lf 31338833174565)) (node (lf 1486237360156401674) (lf 9371783751342576058408) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 68726792233005) (lf 891787497708077064) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277139) (lf 7748398205363540017174) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40133852274697) (lf 954852740864573456) (lf 945849385739436070) (lf 40133852274697)) (node (lf 29140480991253) (lf 7822131135164449013776) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 7822338321638029361206) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050661371592886) (lf 107763548586026) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10182981059645284720644) (lf 837759151492251678) (lf 1098987168514752562) (lf 10182981059645284720644)) (node (lf 11585104751533025091626) (lf 7896026202248525037592) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14564368585) (lf 3355738145) (lf 14564368585) (lf 14564368585)) (node (lf 17114783935) (lf 945833992576614414) (lf 17114783935) (lf 17114783935))) (node (node (lf 119859250970780) (lf 1144021519279570988) (lf 119859250970780) (lf 119859250970780)) (node (lf 1614019) (lf 6862945487022662680606) (lf 1614019) (lf 1614019)) (node (lf 1827025) (lf 7305577260705321746440) (lf 1827025) (lf 1827025)) (node (lf 3326251) (lf 1098959680723894292) (lf 3326251) (lf 3326251))) (node (node (lf 32438747504683) (lf 954873085252239432) (lf 32438747504683) (lf 32438747504683)) (node (lf 130306155323589) (lf 9371909852132142661672) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114734799) (lf 909801898499457032) (lf 17114734799) (lf 17114734799)) (node (lf 3375457) (lf 7748524306153106620438) (lf 3375457) (lf 3375457)))) (node (node (node (lf 900812294652559497) (lf 878297595049787416) (lf 1062957271447273510) (lf 900812294652559497)) (node (lf 31339772796967) (lf 7600761203478323494936) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098997070630109332) (lf 9371927876426256826426) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056315) (lf 137452107808836) (lf 2056315) (lf 2056315))) (node (node (lf 47830836387863) (lf 1144003926154002462) (lf 7748524331441874059332) (lf 47830836387863)) (node (lf 8389107741) (lf 6198817663272125448220) (lf 8389107741) (lf 8389107741)) (node (lf 16846151899) (lf 93467146256426) (lf 16846151899) (lf 16846151899)) (node (lf 3350935) (lf 909805197034340366) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614550765582) (lf 878301994975412276) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8412670172895966150788) (lf 7822203200455068467230) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1089999767986520226) (lf 9224047651573859532808) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3522875) (lf 9002920916466635718676) (lf 3522875) (lf 3522875))) (node (node (lf 90673421238059478307651620) (lf 1117004868713644108) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027448463) (lf 7527109346167288709164) (lf 14027448463) (lf 14027448463)) (node (lf 16174948529) (lf 93468018163726) (lf 16174948529) (lf 16174948529)) (node (lf 3539313) (lf 9224480004834669281302) (lf 3539313) (lf 3539313)))) (node (node (node (lf 81604190059559036492267526) (lf 1080953530968047640) (lf 1108019656671526950) (lf 81604190059559036492267526)) (node (lf 135252682408119) (lf 7895918115857467949080) (lf 135252682408119) (lf 135252682408119)) (node (lf 135804250415255) (lf 9933168660) (lf 135804250415255) (lf 135804250415255)) (node (lf 9298289549712696230074) (lf 16509747304) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13745439023113) (lf 954855490918711336) (lf 1062958370959196230) (lf 13745439023113)) (node (lf 8523341883) (lf 9371702679952213475356) (lf 8523341883) (lf 8523341883)) (node (lf 1826911) (lf 1098993765584617505) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 9076473705580984451092) (lf 3277077) (lf 3277077))) (node (node (lf 1319057) (lf 1135006073083625524) (lf 1319057) (lf 1319057)) (node (lf 99135754527527676485861384) (lf 7822194198753371848744) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 891787497707978760) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490121) (lf 891795194289356822) (lf 3490121) (lf 3490121))) (node (node (lf 11745452175) (lf 1144030864524427348) (lf 11745452175) (lf 11745452175)) (node (lf 5436448841) (lf 9371909854331165917228) (lf 5436448841) (lf 5436448841)) (node (lf 1675405039931916340) (lf 9932963860) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3342715) (lf 107756703334436) (lf 3342715) (lf 3342715)))))) (node (node (node (node (node (lf 1138821) (lf 3473789) (lf 129749620244516) (lf 1138821)) (node (lf 3288719401) (lf 1135024764781297750) (lf 3288719401) (lf 3288719401)) (node (lf 7583965201) (lf 7896026217641687826484) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028021) (lf 108861718052886) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 96217938927759) (lf 734173611149213724) (lf 1107978974740758570) (lf 96217938927759)) (node (lf 3825655861) (lf 6346436649659320827928) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 2105382) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658419804) (lf 135256305746036) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 84628054252200188107194376) (lf 1080956280485314600) (lf 9224471024023693590598) (lf 84628054252200188107194376)) (node (lf 8523341871) (lf 7895981168451274506268) (lf 8523341871) (lf 8523341871)) (node (lf 6376054863) (lf 9127100424) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 891794094777729044) (lf 3424537) (lf 3424537))) (node (node (lf 1315079681447600132) (lf 900827140072210486) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 119310502125705) (lf 7379508369780556333096) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726059) (lf 1098953083654029320) (lf 15906726059) (lf 15906726059)) (node (lf 3342667) (lf 1107967979624366102) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1006706695) (lf 878294295977984016) (lf 129749620686884) (lf 1006706695)) (node (lf 11879653521) (lf 6420151563962208682000) (lf 11879653521) (lf 11879653521)) (node (lf 185823505596499) (lf 7379535399074901999670) (lf 185823505596499) (lf 185823505596499)) (node (lf 7986667575) (lf 11408850982) (lf 7986667575) (lf 7986667575))) (node (node (lf 792721505079378056) (lf 1116982328255512604) (lf 9076743933653255077930) (lf 792721505079378056)) (node (lf 16711622837) (lf 9371720692151699734552) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 882786895388745748) (lf 5973401625) (lf 5973401625)) (node (lf 14093889002893577470046) (lf 7748308128972945932302) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 10671595659) (lf 927836092177694764) (lf 10671595659) (lf 10671595659)) (node (lf 499745) (lf 9371846795140289593372) (lf 499745) (lf 499745)) (node (lf 9371950412022486253726) (lf 7453124191697502322696) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3227941) (lf 1125981278890672148) (lf 3227941) (lf 3227941))) (node (node (lf 57727112224777) (lf 963872585778118714) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634004080183119200394) (lf 9150485872852442087464) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104396091597) (lf 7305793433487435923464) (lf 139104396091597) (lf 139104396091597)) (node (lf 3359063) (lf 909809593067388950) (lf 3359063) (lf 3359063)))) (node (node (node (lf 92918464454789) (lf 1134996725959720976) (lf 108856349179942) (lf 92918464454789)) (node (lf 93089501971846011145191444) (lf 7600815242275805528080) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771155) (lf 8043744286519220420662) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955258445145505848) (lf 134151828045866) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 117110136316053) (lf 918841536971112478) (lf 1098993765584617522) (lf 117110136316053)) (node (lf 1126004373065261226) (lf 9371783742546483036184) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 16711884953) (lf 6979616801) (lf 16711884953) (lf 16711884953)) (node (lf 1056881) (lf 8707628892800135020558) (lf 1056881) (lf 1056881))) (node (node (lf 1279072873855819796) (lf 900827139535339566) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 46734412161093) (lf 9297915704756752678942) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153043564894748832) (lf 675614713312362504) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3277107) (lf 882786897804951572) (lf 3277107) (lf 3277107))) (node (node (lf 1342104577880973322) (lf 1117002669690388552) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 129756332400836) (lf 7527082324569524437036) (lf 129756332400836) (lf 129756332400836)) (node (lf 139654084772014) (lf 1062924286098735112) (lf 139654084772014) (lf 139654084772014)) (node (lf 3514795) (lf 909809595080851478) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1171595) (lf 837759151089598488) (lf 945864778902454310) (lf 1171595)) (node (lf 65425170161715) (lf 9150287705672744402968) (lf 65425170161715) (lf 65425170161715)) (node (lf 47834326425623) (lf 7896161338824648720460) (lf 47834326425623) (lf 47834326425623)) (node (lf 1702428837122097210) (lf 134153707094086) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 84023517546408279848181766) (lf 810740302842593320) (lf 945863680867319876) (lf 84023517546408279848181766)) (node (lf 12685058221) (lf 7600770212876601507868) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967331868874) (lf 891820487016497220) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3547567) (lf 1098956382189453326) (lf 3547567) (lf 3547567))) (node (node (lf 14966579343) (lf 918833290969448500) (lf 14966579343) (lf 14966579343)) (node (lf 113263121064130) (lf 7896017198347805163550) (lf 113263121064130) (lf 113263121064130)) (node (lf 860231) (lf 891787497707962376) (lf 860231) (lf 860231)) (node (lf 3473729) (lf 9224317874148572020756) (lf 3473729) (lf 3473729))) (node (node (lf 129754184655018) (lf 963883580894396494) (lf 129754184655018) (lf 129754184655018)) (node (lf 13893197967) (lf 8043681230626878980140) (lf 13893197967) (lf 13893197967)) (node (lf 16443662547) (lf 129751902421006) (lf 16443662547) (lf 16443662547)) (node (lf 3252619) (lf 6979633188) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597579) (lf 3383707) (lf 891820483057057828) (lf 1597579)) (node (lf 3288702993) (lf 1117012565295038554) (lf 3288702993) (lf 3288702993)) (node (lf 14027448465) (lf 9371783757939645825076) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040563618513076) (lf 135249997512726) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 783713206245908618) (lf 774708756574732316) (lf 9002893906963499352106) (lf 783713206245908618)) (node (lf 3825639465) (lf 7822176175558769311768) (lf 3825639465) (lf 3825639465)) (node (lf 135804653068439) (lf 13288128545) (lf 135804653068439) (lf 135804653068439)) (node (lf 114852675792886373586534460) (lf 666610812726706190) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 101715094462601) (lf 1144021519011135528) (lf 9224480033421971603530) (lf 101715094462601)) (node (lf 12819325087) (lf 7822230220953321111580) (lf 12819325087) (lf 12819325087)) (node (lf 6375989279) (lf 108860778528776) (lf 6375989279) (lf 6375989279)) (node (lf 3375389) (lf 1098959680723779604) (lf 3375389) (lf 3375389))) (node (node (lf 2751782919) (lf 963870386754863158) (lf 2751782919) (lf 2751782919)) (node (lf 972888033719779464) (lf 9371756729744811786280) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16846250187) (lf 7231889363602151653384) (lf 16846250187) (lf 16846250187)) (node (lf 3408207) (lf 82470351716374) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1543626759) (lf 819744752043212816) (lf 1108019656671526948) (lf 1543626759)) (node (lf 32439284441139) (lf 5829873768000938803216) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970819895490) (lf 8043618185729653817398) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 140204444672215) (lf 13556596774) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 936845490254913672) (lf 878294296917508126) (lf 9076897056040585953322) (lf 936845490254913672)) (node (lf 9150418326558640242840) (lf 7527082313574408159256) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901705) (lf 1098959681596850196) (lf 8120901705) (lf 8120901705)) (node (lf 14093889002893308837950) (lf 78067876003854) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 14698127499) (lf 963877534184423468) (lf 14698127499) (lf 14698127499)) (node (lf 1564861) (lf 9371864809538799108124) (lf 1564861) (lf 1564861)) (node (lf 1056863) (lf 9076437670186895654920) (lf 1056863) (lf 1056863)) (node (lf 3309863) (lf 765693307493105684) (lf 3309863) (lf 3309863))) (node (node (lf 89464347826477860678565896) (lf 1116994973108994106) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 44535388921925) (lf 7896125290236420390952) (lf 44535388921925) (lf 44535388921925)) (node (lf 9298240007368016167116) (lf 9076680864566774104072) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3490135) (lf 1107967979624480790) (lf 3490135) (lf 3490135)))) (node (node (node (lf 110511187435657) (lf 734173610880778264) (lf 134148203626534) (lf 110511187435657)) (node (lf 134702591025301) (lf 6198808653873847435288) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319253) (lf 9371846811632964010042) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775325369) (lf 16375513138) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 810733705035423876) (lf 963859941058854942) (lf 135247849914418) (lf 810733705035423876)) (node (lf 4094124061) (lf 8043681219631762702360) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694859) (lf 137447141048353) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105585) (lf 9076680867865308987406) (lf 2105585) (lf 2105585))) (node (node (lf 12684861589) (lf 963865988708352046) (lf 12684861589) (lf 12684861589)) (node (lf 1459212463857246212) (lf 7822194193255813709854) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1876131) (lf 7231799291609604079624) (lf 1876131) (lf 1876131)) (node (lf 3391797) (lf 7453376399873705295892) (lf 3391797) (lf 3391797))) (node (node (lf 8633859947400709554314) (lf 927853684363739212) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12322848423588720623630) (lf 7379517379178834346028) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1974385) (lf 9224434961141814099976) (lf 1974385) (lf 1974385)) (node (lf 3285391) (lf 9002956946363166375958) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1663115) (lf 918823944382414872) (lf 1126008766681628710) (lf 1663115)) (node (lf 65425170161703) (lf 6420178589958019465240) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151126) (lf 9127862280) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204713140411) (lf 129755928952906) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 118209782161559) (lf 837761900606865448) (lf 1126007667170279492) (lf 118209782161559)) (node (lf 16980091053) (lf 9150296715071022415900) (lf 16980091053) (lf 16980091053)) (node (lf 6241869853) (lf 1098986069003108385) (lf 6241869853) (lf 6241869853)) (node (lf 3375377) (lf 675621310382129172) (lf 3375377) (lf 3375377))) (node (node (lf 270367) (lf 954870335466537012) (lf 270367) (lf 270367)) (node (lf 48933166964805) (lf 7527109338470707314718) (lf 48933166964805) (lf 48933166964805)) (node (lf 581671) (lf 1062924286098178056) (lf 581671) (lf 581671)) (node (lf 3178821) (lf 1125981278891212820) (lf 3178821) (lf 3178821))) (node (node (lf 1433647) (lf 1135020366734786638) (lf 1433647) (lf 1433647)) (node (lf 14966972559) (lf 8043699245025388494892) (lf 14966972559) (lf 14966972559)) (node (lf 1126035163149394130) (lf 9932423188) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3449251) (lf 137447141064740) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 2483101701) (lf 3506559) (lf 945864778902454308) (lf 2483101701)) (node (lf 7583703057) (lf 1144046257687216240) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 7822338320538517733428) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040562678857908) (lf 13288128548) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10035244966473436872712) (lf 837759151358033948) (lf 7748524317148222898218) (lf 10035244966473436872712)) (node (lf 8120639529) (lf 6715389545532692463640) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571222) (lf 1319016) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664527037) (lf 9002677718788222386190) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 119307280490633) (lf 819749701120606252) (lf 9224480037820018114642) (lf 119307280490633)) (node (lf 17114325175) (lf 7379517370382741323804) (lf 17114325175) (lf 17114325175)) (node (lf 17114587355) (lf 5460875831733246869512) (lf 17114587355) (lf 17114587355)) (node (lf 3490077) (lf 81367216209940) (lf 3490077) (lf 3490077))) (node (node (lf 10846928735012546469894) (lf 1116992774085738550) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 50033081294923) (lf 9371765736944066543656) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 8707628889501600137224) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539279) (lf 1125982378402299926) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4765048839) (lf 918823943845543952) (lf 882798990016725030) (lf 4765048839)) (node (lf 1482805) (lf 6641539514444890226704) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 8043681236124437119030) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050661371822294) (lf 16375513126) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 29138736029701) (lf 810737553727979550) (lf 1098986069003108402) (lf 29138736029701)) (node (lf 67623924949035) (lf 6863008534118911098904) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384969) (lf 82470351675414) (lf 14564384969) (lf 14564384969)) (node (lf 17114816735) (lf 1107963581577854990) (lf 17114816735) (lf 17114816735))) (node (node (lf 14698373279) (lf 1116987276527599660) (lf 14698373279) (lf 14698373279)) (node (lf 1548465) (lf 9371900838335818137628) (lf 1548465) (lf 1548465)) (node (lf 663585) (lf 666607514191822856) (lf 663585) (lf 663585)) (node (lf 3244331) (lf 945837291111596052) (lf 3244331) (lf 3244331))) (node (node (lf 12349415560) (lf 918844288233209928) (lf 12349415560) (lf 12349415560)) (node (lf 12249124504285802504260) (lf 8043735271623384268840) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 9298226494919463764140) (lf 9002902895471056437256) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3490139) (lf 9002893895968383074326) (lf 3490139) (lf 3490139)))) (node (node (node (lf 900803498022609028) (lf 774708756306296856) (lf 909834881834975270) (lf 900803498022609028)) (node (lf 134152768102548) (lf 6862891440528599253016) (lf 134152768102548) (lf 134152768102548)) (node (lf 134704470204565) (lf 9371900854828492554298) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445854497302812229816) (lf 13154189380) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 954862087519248516) (lf 1116982328389730334) (lf 1126034055449444402) (lf 954862087519248516)) (node (lf 8389107765) (lf 7896161310237346398232) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356819) (lf 135247849373729) (lf 138003676356819) (lf 138003676356819)) (node (lf 3293443) (lf 891790798524825614) (lf 3293443) (lf 3293443))) (node (node (lf 10551960966121102950414) (lf 1135002774548742190) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 7822338331541218279556) (lf 6641611579735509680158) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 8707538817509052563464) (lf 1990851) (lf 1990851)) (node (lf 3359035) (lf 9076689878363098628116) (lf 3359035) (lf 3359035))) (node (node (lf 26941055131685) (lf 981896879892283468) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858300559) (lf 8855256905078282829868) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279994892218925104) (lf 82472901722126) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3457393) (lf 1125982378402840598) (lf 3457393) (lf 3457393)))) (node (node (node (lf 43432789811215) (lf 954870333587488792) (lf 129749620686886) (lf 43432789811215)) (node (lf 135802102669463) (lf 7526983234382605828120) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 74773770280968) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204578660539) (lf 135254024044626) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 117659959230615) (lf 918826693899681832) (lf 945864780378947654) (lf 117659959230615)) (node (lf 4228341815) (lf 7527028272577902870556) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 1062958370958917665) (lf 8389369933) (lf 8389369933)) (node (lf 3490065) (lf 7305586274501646270484) (lf 3490065) (lf 3490065))) (node (node (lf 1319071) (lf 981891933230809140) (lf 1319071) (lf 1319071)) (node (lf 57729259986953) (lf 6641602578033813061672) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032745) (lf 765686706262556680) (lf 8121032745) (lf 8121032745)) (node (lf 3342661) (lf 82465922514966) (lf 3342661) (lf 3342661))) (node (node (lf 25841409253391) (lf 1080980469741125716) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465225) (lf 9371900847131911159852) (lf 5436465225) (lf 5436465225)) (node (lf 66528305913909) (lf 108861583835156) (lf 66528305913909) (lf 66528305913909)) (node (lf 3187075) (lf 93465468026916) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 4630814725) (lf 734172510832263184) (lf 111057654333476) (lf 4630814725)) (node (lf 16174686383) (lf 5756068777307456864272) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 9371900851529957670964) (lf 1728595) (lf 1728595)) (node (lf 66528440148023) (lf 15838576676) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 97316511015049) (lf 954852741669879836) (lf 9224263843047671382058) (lf 97316511015049)) (node (lf 12416639129) (lf 7822194189957278826520) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 78073982910478) (lf 1777753) (lf 1777753)) (node (lf 1153060609606910140) (lf 675618011981463566) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 7969714099905612644488) (lf 900814494413422636) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9371806279240076607646) (lf 7379535384781250838556) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967038111) (lf 6272532570977943535624) (lf 14967038111) (lf 14967038111)) (node (lf 3473695) (lf 945837291111497748) (lf 3473695) (lf 3473695))) (node (node (lf 22542605918217) (lf 900827140340645946) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486237360290619402) (lf 7600959370658021179432) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1639378441600868396) (lf 74773770420232) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3293523) (lf 9002776802378071228438) (lf 3293523) (lf 3293523)))) (node (node (node (lf 40134926016521) (lf 963859940119330832) (lf 93465468026918) (lf 40134926016521)) (node (lf 64324987412517) (lf 7895918111459421437968) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 7896125297933001785398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144050111280234678) (lf 108863060230186) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10182981059645553156100) (lf 878304192522305566) (lf 1107994367903711282) (lf 10182981059645553156100)) (node (lf 12685107371) (lf 8043600154838469885976) (lf 12685107371) (lf 12685107371)) (node (lf 16711885013) (lf 8657453092) (lf 16711885013) (lf 16711885013)) (node (lf 9445881521099733975230) (lf 78072305205262) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 119859250954378) (lf 810743601377476654) (lf 119859250954378) (lf 119859250954378)) (node (lf 1630403) (lf 7379454321087469649950) (lf 1630403) (lf 1630403)) (node (lf 2105567) (lf 7748299118475156291592) (lf 2105567) (lf 2105567)) (node (lf 3440941) (lf 1107966880112853012) (lf 3440941) (lf 3440941))) (node (node (lf 25841543503883) (lf 963880282359513160) (lf 25841543503883) (lf 25841543503883)) (node (lf 1062963875027697860) (lf 9371927866530652176424) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114734767) (lf 9002920909869565952008) (lf 17114734767) (lf 17114734767)) (node (lf 3408225) (lf 891795196571336726) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1138699) (lf 810737553325326360) (lf 1098986069003108390) (lf 1138699)) (node (lf 31339772698647) (lf 7822122132363240767512) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 8855355999663247949896) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69827377979483) (lf 111063962566726) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 47832447000599) (lf 1144021518340046878) (lf 891820485338775620) (lf 47832447000599)) (node (lf 12685107381) (lf 6420178592157042720796) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855819) (lf 107756703334433) (lf 138003407855819) (lf 138003407855819)) (node (lf 3416479) (lf 9076707889463073259534) (lf 3416479) (lf 3416479))) (node (node (lf 10671546511) (lf 837768497676632116) (lf 10671546511) (lf 10671546511)) (node (lf 1630279) (lf 6715425577628246376478) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 74769341120520) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 9076707892761608142868) (lf 3350935) (lf 3350935))) (node (node (lf 130304007577771) (lf 1135019267223158860) (lf 130304007577771) (lf 130304007577771)) (node (lf 122609439695047) (lf 9371783753541599313964) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507057660081) (lf 9529868302) (lf 132507057660081) (lf 132507057660081)) (node (lf 3178869) (lf 93461307244580) (lf 3178869) (lf 3178869)))) (node (node (node (lf 81605370723245044522893318) (lf 1116982327987077144) (lf 1126034055449444390) (lf 81605370723245044522893318)) (node (lf 135252279746710) (lf 8855148807692109463576) (lf 135252279746710) (lf 135252279746710)) (node (lf 122609976631495) (lf 10067386390) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372076526007534436538) (lf 16778215528) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 84626873552489231146975240) (lf 954870334661230632) (lf 1098987168515031110) (lf 84626873552489231146975240)) (node (lf 4228309039) (lf 6715389547731715719196) (lf 4228309039) (lf 4228309039)) (node (lf 6376087639) (lf 1108019656671526945) (lf 6376087639) (lf 6376087639)) (node (lf 3293461) (lf 9224047658170929299476) (lf 3293461) (lf 3293461))) (node (node (lf 1400995) (lf 1144013272338382900) (lf 1400995) (lf 1400995)) (node (lf 114912455614661) (lf 7895981175048344272936) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 909801896485896200) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539273) (lf 909809593067274262) (lf 3539273) (lf 3539273))) (node (node (lf 12819226767) (lf 1144030866671910996) (lf 12819226767) (lf 12819226767)) (node (lf 7583965261) (lf 9371927868729675431980) (lf 7583965261) (lf 7583965261)) (node (lf 1675407238955171892) (lf 129752305074196) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3375485) (lf 108856349179940) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p41306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a8232dc6cd0cb5196636686588caf1b3432b46558d9a1952329c6cd0ca507460bf81d083a705fc0e941cf82fe073a35fc6c90d7d1a7e365869e8d3b1b2c34e469b8d961a6a34cc6cb0d310e3e0be838ea45f05ec91747318fde1cc28c8c5651c651dae196853923221daa3b0c7610659494e196876d0ed545ce11a81c70e8f45cc3a3525182be0242927c3ed06d549360af91d097c3019c5f0520982fe4822925c341075604dc04a46d58daa0012924c4290c191bb63dd86ec8f5b1e4c3ec87ac98c313841d547fb8f9e1fea268c4d10d561edc3e388168ff319a43fc842698bf057c07c473d8e7a19a43af87fc97c3057c04a477f98c22f842cc8c5e8e1b041c1bd877f0e19491e01e820f24014916064924385da07a22a2c6c7042a15f42eb41518a8a0ba40a85241844602aa91fc51d092548f608a80d4871f106c11580ac871b0e342a1838ea4770bc434f52398822151a2eac6c70ba948de20c80aaa46b182c34e41e982f205420e4c1c903d148ce16e868ca4631c64381522f81de0a7c910522d8ac20d62915c4b70a36102c2a352298b0217328edc34707fa0eda3dcc53923b60572391c15909a61ee4391414d82ea13e40a6522782e20b640a65225847e091479a52238bce0d0c227842ea44312ec090521f804a00421adc35706b615841e146f98df21dfe3b6877ea43b02d427a9204a4371f6c37bc7c70ded486610b84070131485e0b982990966040c8fd86488dcb13ec16e86e48e2f20243e38716a42b178c2ae52138ac61572373c6e70e4548462bd8297241f45442eb46df895605c414c80b50dbd48360f185b0a3c30b7427d868b23c21912905c071002148260348010a40f0b7427d814b82e2052a0a4c171029148160b986de8ecb0cb408287650e0f1fbc38352038eca0cb28e1d1c3065948060b98107013a47fe38387ef0de51d4e4078752a33346640a551fd8532191408391fb8fe61c2e3e3870aa3f316042e251f781de45b28f2c5f523c9476e38c87bc8deb14e438387ef0f811b8e37186f48f731b9c3dc46e58d1e2024372871702911c6640787188f4b476c3d251f5867a15848f9c02506b91d463a8824aa3e305fc00851ef804200428f6c4cf23a547ae065860ca3d31f5c1a551dd869e1f5e8ee81848e231c4440187048b731b8c3eb45b58b7215242da477b8fe2185e3ec877a8c23185c2a586108e671b9c39946df820e1c1436f87110291479e10b84070bad479616b868ea3c70b7427d86490d1e47863f58801900620028efc01f069e1ddc3968186a3bb1cac3bac7bb0ee91d463a891db8fde20128ecc6e70e19475e0368010a3ab018c1cd51d3856e44ea8e8c0670281473e16381408f3b109c002879d0f9e1b528e6c15f0275472e0338010a393133c21251c78d9214842a351c5865a191c8e1c6e10ec947068cc814ca37f04b400851978a72465c22151bd8d8213a433291b98a7246e435551bb8a7245648dcd1890f7904be0978010a36305e48d8474f8dbe1d3c12651b7843606e2406c80d101e1ffa8dac17905c60c2c19d518f85a6463a8d9c31304f5448619c8331224107a610c81e8a36314542a351af897a11728d0c5691bf9461619e840b0a2a46842a383a1097a0d72367c6cf2309150613682711c5114fe29f8541067546b61a883c08bc31b3c2f051ab8bd2458a8d4c6cd0986196a3b1c7630659468620591a10a8d469e1d083c2a34b15a472b51a3867a0d6a8c6d18d065946861c083f0a33f09a4792519d8bd218da56dc6c10d8a2b6a8cdc2b70469464637387c897831b043628bc08fdb0c0c8c846e18dc21fb28ccc5390e22200c3df443f89d210fa8bad175028910fe27f843e848f0bdc123443f8942108429c843f232f1efc3d1c8030f451f1637287c50a71465680e84672049464e29d83f0a3230a1c312918f865a45648c6c7612313203c406424785960a1c117832d2312091a8c5c8030e9d46263a788030ec5461e2618658a30b105c2f051838b0616da8c0ca830bea2a028bfc22105ce078a8bec7ef0ea145ee1738254a2f30b9c110833a823b05ec08e517788220d441c951758e2e0cb43728768a2e30aa48b851738f9e1ce28b8c4c122d944a689481c4a2df15842ae412382f61314091516d82f6048a8b5c7830f3545a62c8855ca2cf16342ae46af8d8214243574757901e1d5a8b2c33f07c20eaa8b1c5890ab94586358863e86cb0cfc1b2515f8d6216242e2515d8f161f6438a515b8d82143435751598d821aba8abc32d029a1d8c8aac8030e21454e36385d522a30cb43eb87d90ecd1fe63cd87a78fce1fe23cfc80f0f4d1e36407878c86d70cfc1b546d98f3e17fc36c87e28e031f3c380514fa25a0e7a369c6d300094536032839f2252071a8a5c06103ee071a36ec6dd0e79452639d86d7800a1b6436b47838fce1e0a8a3c01f030d1cb636e872c8e6b1c9439a51458ede1e62891c0052246061a37dc7f70df503360668010a28709ac232913aa28308cc89c8424a27f1eec3cf513d8f9e1e7289dc427046a44e63cf87bb0e9144de1358234a26b1d0c392c7f70e4944ce11f8232a2631f3c3a3512f873a44b600287830fce1b4a895c06507391e063c0834aa2531cec3c2c7bb0f091e063c0876f8fee1dba893c185224b0014891c7250fee1b4239bc7e70e6d44860bf8200a23f100c10a857d0ba9) (ReplayFast.packedGroup 6 0x496226bcc8709ad48e66439254a457321c91c51b5990e48aa8c2cc87230946c664391b08edb321c3b64547990e46d219dcc870a8d0966643833a84af096419a8256a673077c0e75337a27e1f8a3ebc01f0fae0d3299ac17f23ad4cce48589070b3223828dcc511061246e2998c3090d594cbe28883090ed54cb68c486aca657138c09d5329826219ea993c5550ab219e409b867aa64b164416281d0a647052c8f993218dc61c5298fc2990966191c98ec5d5193316e43f84c87993215a464352f9873e0f2497c836aa637082c20393198baa486c04d531784d208c2928c06724a14c562c892dea627121c21846f98df20dea979c01b25e54c4603481cea61f1b843de530d886e0d32985d131046144a6032912922554c268ac86ed902e1c840ac407f8dda01fa983c07103a14c1603881d2a60713842185301807a48028ccc2dd23314bfe0128358a5fb07a409c516982fe45a297dc17105b2466229cc1590dce14e297cc463084d4bde00f834ea5eb06cc02c52f3848a0612978d14508454bbe21484e6873701941cd52ed89c619e23c0c01f0f011b762af855c87371b741cd52eb8b021572974d149038d1cf639e81c6a5cf10a422c52e5809202ba971c8010ed14b862678426a5bf01b416281d2a5bb0e8427352db8cbe1fda953c345003e4a9a96cc5b910294b5e2c283a6a5ab0a8432c52d386264b4614f827ca59f025404892cd843a02ba965c2d10d1620043b152c980f2026a963c5e1066e1a82962c4e3250d4b0e1a191caa583138c33f52bf85ce086419d52bd8efa0cb295dc0270da54ae61358230a56f104c2f052b5886e3c8a3cdc3b51c550d261a487710f060e6c1e4879b06d54ace260812081d3054c07452b1a31a1ab2957c5c90456024a956c56d25150d261a4836d06d21e6e231879aa4d3108c908c36d08c60da236ec6dd0f0d1b4e36992690f064842955c235255344c436a52a7a54e006400a8f04a54f359400e8d34a54b0f6493c52a38cfe19e4950c2e50d414a7e17586a0a53b0a8432b529b89c617b4217527d86ce49f41b4529980460eb41ab4747838a1d1c119428387060da213fc283066209fa94bc44b23454a560fb8d1a8e47141439152938ac6112c1ae52918e761dd43c2834b242348441cd528f84d63532946c1e51161135e26b8546a51715ac2b29068a513158c1ac52878bda10c2942c24f0c251e6e211879b0f321e0c3b7839b24220d22934d26906954a0e1cf916b08494a0600a8d70a4ff16248ed527d87d2125a376c6ed0e751b7636e81c2a4f70a643b5527986fe0d9a90ec19f243909be390832c84c309bc130876aa4ef1e4c3df52758972195a939c7590ec549c6084926f8042016a936c01f002e35ea935c23f046149a63b78004a4cf09f4932c29f01e946462b69190a4c707dc0e151bda37a1ab2930c6430bf9497e38086d4a4bb1b5c3a48230a4b7057c04752558582495292cc5e50b1219fc33e86b90d260cea92bc24104614956161833aa497131c06a524785e207a2920c7eb10021a2a91ec7c10e8548ee0ed9232a46b11942348f7ca467069c90ec0170305485e1cf846307920daa909c3ed06cd479611e801b23c948461b683c906cd47f600f8e56a3cb08c48f1d135030d478600b8d10a3b70cf42f29212a37b1f1440b51b388ae158c8d6470d89621c32391c16f0e45461e10a9210a2f305c48e0517582e245d2630c2fd2379203e037924a90071014923435b867a0d6a3fbc6c323c11fbe36191e28fcf1b148fe47e1853a46ca3efc4ad24391b7e27a86de8dcb05c437247d980de31823e7c02124791f2e36292168f8f13c48ed47bb8d8648ca3dbc6c523c91db615191788c931b1432446478d8a191a0a2c1710289051e0b881468d571b0435546ad8d821ab2353c6c10d4d1aa636086a8812f05d404b46458d8a1912344c6c30d1102760ba809c813305d404c45d18d8e17422ebc6c70bad041e0b98106820305cc080410382e6040a07fc17301fd04160b981048d171b0c345468f8d861a3a343c6c30d0d1a36361868c8ba71b1c2e9475d8eda1d723d7c7c70f6d1e563e387ae8efb1f1c3ca475f8f8e1df2390c7c70e411b6e3af86da8e971d7c3a546e98ebe1ba237fc7bb0dfd1e4e3ec87928f171f643c547ab8fde1eaa3bcc7ef0ef11d563f787548f67200c3d9478990061e223acc8030eb11ec640787b08f931f3c3f046fd8f9e1bf23e1c7e70f951f063fb87de8a731f2429c47bf8f8614e23dec7c10a711da63df85388ecf1ef429c432d8ed20cb2368c7670659001636880048db71b6c00244d18d86140c32f84ed09a1055e0b7815682b305bc0ac415b82de056a0aac16f02a9026e0ba809a82bb05bc0ae454588061512365c6cb24691b363669186a46f1b2c91d522d82fa4902910c17d246d05ee0bd9220a4330cf491641c985c207228f9c1752431479e36391e6a35b0cf48f9511f882246b2057c17d015d02a60be80a8814f05f405340ad82fa02b21acc33d06b102ae0be80aa874f0d041d3416b82ee05aa0e6c17f0399072e0bf81ca86af0cf41ab435d867a0d72216c343085910ae1a1842a8d931b1c88f4355867a0d521b4c33f06d10d9e19f8366885f0d0c2174431868610c21d1c34107450eae1a083aa824b05ec092411f82f6047a090c17b02410e961a083a487530d041d446a18d96)) (q (ReplayFast.packedGroup 6 0x4daa9b3c3ab27964d9aa2ac54308c1514e3588678a8a30c642e6544f86c23a925afcc0716be0374554544d981a2d8406e8aaaa89351245b380db1565512e2ed85c4a893038406f8a70a88f0c640b55445843a02b23e0c7c11d2e08f47655443830a4c2e9858728a8831b9c3fa4e9183aa0ac498347c1847e0914748476f8e4a1dbc3e08185069a15fc2fe523da47a17faa1fc6b10c7150f61c28366a87712fc3295363a6c615b42b28ebea6c73b0c2b48ee8a57308fc95c44df89be4d8c9b483aa9dbb15a476e54398e4a1d0c899439987321092a1bc18d04614c5e11f93168e6b0adc39a543583420dc43eb473583b61cd49ea543388c6096c320863aa86309a48b954238ade508a770c373033e1f5a749ce93087a3b82a17c21f04014db61d383ab075a132c9b692f6a85b10dc21c8e96a853132ca14542b87c20e9c9c4d389075550a61d683a8a84f15bca12c5691dad508e2b38ebe82ef05cc0bb532f8d824cba9f4c17327d11fb636087ec888712b4221476582e61d92907c175241d47160b991c4a7eb05d49fa407f80c201fa8dcc16f23714bee27c92fa8e1b05cc38651878d8a461a630c50318c1503e17b940e84eb0a2413a540782ea501a3b1c2cb0ec54d2e038934aa4ab04f492a48038962200a3f3c1730fcd505e204941682f3085c0bc52df87764b7a0a3c4f9028d4d5e1489356a6234f64988535585b64d52372c6c30dc950863039412a81312cca0453ab89f64eaa9ebc58527ad06de2b1802508ae468a0dac1b7067206d29d2c4b327494d4614f9350a6bb144c9ae53638b1e4d8a8b0c5e922c14d962f493648fb30d0c3ec47bb89f61eea9e9c06927a505f6035817ca7830c749e053a3863a4e8aa0fc2ad24b14a7625c929ca83b106c9a1532580da4c9299fc2ad267d4e461889390a83700641bc834ca833103c05554178a86102c1ac83570ac61172a0ac333067209ea0bcc4070132486c0bc541385d61a72a08c219040119ce17286730d39503e16582870da1503610d940b862608023a9c339066e094a13ac307094e037c3128189020a09d43a98702a8130a643235407859a083c9294443816a041c22187a30e09501624883688ecb12cc14c8764a80716942ae5401880e05e2907c217080e483a36ec5810db91b6611f86d908454ffe358867ea4f7169c2e2475d8eba202a0bcc2170ba505de259927a827b05dc0bc813ca6434c8404e53fd89da198c26a53f5852a4fd28b5d16b07394fee0ea81d0a38b0a6425991c4a7f315c48a953318a224cc2920d2410c914fde3178658a7eb00ec10993afa75e041a9f9c76127e31d4c13953ef8f7a4fb63d5846ea7d71b8c36853e981b60a2c137815ca7cf1ac431c937d22c107b610c81eca7cb0d9c1b5836d08c645129f1d3e11e1e10e480a53e1886e10ec782539ba7a24e6a931c06124c52b8e0b8817502de28bc0278ae299ab0a940638c7789820492639ccd518ee06846394cd5833e069c66a53df8b1a17229eec2f1018607a29edcce3047e33329c1c59327054f6611180ae88a3114419d53d787760ea29eac1db276e07129e9c58d03fa074a9e8c36908160daa39ac735030d4f3e17382528b9748b4207841b0b951b762f186dca79b0bbc10c81e280ff01fc0e353cb875210241d553c98b061794348867ca78f008c1ab53c582fe079c49151cd800e47329e1d13d27754f0629286bea77f08f40c3823303aa0ac40e852a38b1e4a8a9dec38123454da620485ed250e4da421753bb887210929dcc48506d54b7e96b85150751325e2c881fd25bd321664b8569190905f60be817707c602429dbc00323c7478c11953b58bc217229d9c14902b21c6438753b182064ebe3839202a57f4afc0a453ad8a220c240ad53ab85ba1a2a9cac40f272907ae02a805b083248b20f3c1e7066e07aa9d4c05b00aa12dc20c833aa3ff085c20385d4893b0a64259810523fe026a24cc49d0a7612629d3c4b709250ece03a830502b90ebe1d783b30f7946de14e91b6a74b0a6432253a38a4a05aa9d0c4bd096a0da28a2c423228a0d32365c2eb0d954e7e03583e3074d4e762c583e7074d4e6e1c98368a733103c05753978bea3eb29cac21d011602aa9c9c5e10b8d4e4628b86770d7d4c162c9831b06224c129c7c3170d7d4e362e285cd2717087c2f0538986ce0dac8eac51323a94e1e14f827aa70b16340e750bba1760dcc85a538380e20e9a9c0c04d02494dfe31c863f26fb12e432d46e98dd21dda1cfc4cf073d4dee28a851b08614de628b86bea6ef16340e851d5896e48aa1cfc39f22d745ac213478385424b5432d862d0db91dc63b8878323a94dd618a80f10a3e05aa9b9c5230a4a1732983c593260d4dc611082e104b14dbe1a7936da28a10929b5c2c702714da625a93678a360cea9b2c6b10c6d4d8e26f83a8a62302bc054821d26214d862e2808b0b8d4a76319929ca69f16649a7535f897219629aec4b50852125a9adc4890bd610b29acc2ab0cb54d5e05984a702051d8e17b82870ec54d5627d859d26a7052c38b868ca6a303ac090534f8422174a9a6c51d062e18d435f534b8b26074c0e782e12693088c0f652d787764b5a9a3c2ef0b5a1a7a9a2c4c7055a04929a1c22b015d4d0625b84c501ed4cfe2638120a67b00840f4533b89220daa95fc71102054966263865a990f321c95f5255990e) (q (ReplayFast.packedGroup 6 0x4240f55449897647da5afd44916bd554628b833a818f031c0905491a46a119c80e52b5a32a3e1a3adc5b90eb541ce03694910271417e839905920be10ec78c5073a0e64ad478f5073887a10e4839554f8932125c25b83668fdf17d43f7554d85960a3c3b0554b845602aaaa4c5e7085d551e189821f04b155162618652aa87179430a860d09860a9c32c554188f60494079553f8b6616bc177869caa7b12d49b354538b12514aa9dc4b50a260ceaa9cc60d05d6094aa92d52523454f164ef93c50b32276aa9bd24b0c2554d622784e6aa6703d414f827d06160502a98c651098e03dc07a952f862a09f2a96c60f0c1a18ec174829b0196094aa95c4c7055a1962a94c2c7061e04eaa93c51d0cfd54961ae91d5085d451621b9144aa47258c4b5836112e1541e8d194bf896a0ceaa57c6bb0c71520609c8519027d51fe4a989110b32255aa15c437297d320e15b9140827b15bc09e801f1c2e01bc641942aa7d310dc1f1413d8ad215bc09e8e63000e328a09ec56f0279483e18093e88fdb14243f6444389ea110a8dcc6c7241d405636091b8901f520480a458f8b16203a26fc58f09bd4b7e2c292dea2cb01bca574cdb80de51fa668c06d2a0d328e642942a99430ac40a0479d854a09521f0c56d1cd104f603795231cc60f8409e8ca3068200442aa8ca1005e01848b2879c9947164c668942a827b0f8466d813d00c2328ca15413d806653243ce82b1099604f4a154cdb8b26336aa91c341002215540be8e62aa43136c1d5551f856e41baa8ec5691c39546e70e95198ad238429cfd39f1cc5545e0fb91728b270d042c950439afa15a46d9503fa086159481f510b8ad2442aa8ac6910cf1544e2b490ac99b715a466d942aaa2315a476253fb8ad242aa90ec2b127f6448a038c43700e13286650942aa417449490e459382fe482a038c59300e1533e19f91eea86700cca675429886e08fc2fe8423286608c21f1c7a10eee0f8a748c51b0c7d01c6038801f047e3a443d0877728511fee0bf87faaa1f0ff48bc417d80d605f28c1c6912305451600f9144a95f163ca57547f8b1e51faa6ac56d21e944e63ab82bca26f119489c9136a2cf12d431d40e382de05cc071512983b6133c1da91288ffb15a488146278b164852310c6270c421ff411a47fb8bc6459a333d1310ff608cca6a8666aa1b15bc7ab550b8ad63e2aa84c6910b5d541e2c381e1057e0742a82c4372505540e11380acaa0310641c947fd8ffa19a2a7fc0630dad53f62b49112a86f50dca3e54fb853a09f28b4c5e522d153e602d805729ef089c0d9545988f65162a7ac6910c2953ce2b48e72a9e315a473654ef8ad238daa64c03329914f96154916ca5074a0c9f25217899e1e1e36d879d0f0e485a934c43724d14aae03282b7255553b615b914ca9d71e7c238514980620adc0309148a9c310e4a709283899e0f2494154e9a3861912748c72d0e96061c7488232a9cf09a41369074a6174c2ca3e526380c2498a8ecd1d9103135d615b8d74a9cb4564a71c15d0dcf1b9c40c54e1803a10e49f254df8b1a074aa6ec45b0c25536e31b831704f5536630a860d29af0a9c9af542b8b1650aaa6ac681046e185280dc2412035534e248924ea4c700c493154d18a96124431d514b8f161c228a4d1492295533e134925ca99b15a47a954cb84e23cfaa64c2692555531e825856520a11dee323877b06f553162b491088387076c0e154c38ad24262a60d0f70ad2419aa5fc43d1e5952f619a812087c3118c1f0836aa9770fac1ed833aa973122c1f5836aa2cb132c8b254b78ad243daa55c01f295552d678085691e150e662b49018869f000c3ba913f07320d3aa59c33303c952c624583e906d552be27283a88aeb15d42fe52638dae498aa56c2ef0cf50d261da8348a9570fb49f2434980ca0d22a54c2010b914e7e2b48e2c87c74e7c1a7417d82fa0f8aa53c7a10eee49a2a14d2f7273f50a4212538988f251621f1d39f07c64e22a52c43b0849528e3c587bea76f4f4c0ea82b1276d3e8e7d191611f4152862b38f8ea93f50248fd8104a93b1b84a04475d8eba0af2a4dc55f1cf552662b48e30a92f395c2b18e7aa92b0db402d50d3848a434aa49c01d1bd9524617681d0a91f0154910805a901f4f4c0fe83e7101d520e21c9482a91b10e421b8f70901310e421b8f6a8f5f1ebc4045135a26a08caa45c23d1c01522636481ad290f1ccc3ee5485847e08f47985483886e3cc280acf4b00364052a40c01f003a3c3aa3fc4e5075551f600d823d030951be00b946ea8f708f46a05479847a448a931c73b24c551de00d823d0e69052e16c814aa77f006c9df52f1a5e24bdaa3ac47d26c951ce1b88d6ca8e340140d18fe0a3bb007c21c823d23b902f612080bc8ffb1d2c3fe52f38e5a4bcaa37c0292477449491d46e9843a0962021cf571b7210e400f81a7005203f41bc941b0dd2010aa36c6810cf14dbe1d583a709960eb49b7546b823a04842628058a8d31dd489f9269a4d20d32a33c1a1033e34a2a32c3b51a55518e12a82e901a1518615284bb22d9517e1bc81a70fad509625a8460a65f0b7c12a476f803e1dba3e1c16f265d1c9e0c385a10f861c9aa11d423284a3aea89cd139084551761b987d6a5534aa4119545b86160962749d42d1d25515e2a59456a8b30e1c1b4545788e64e84216536b82d6) (ReplayFast.packedGroup 6 0x15f4025837d0ebe1f6c364404b868a0d1caad8b4a808b491c025804f008a07ac917816f03d20cdc17681e116a22d545a4806701562ba4a0c841516a616d45a683651696165c1b08cf683d70a7caae804b009e0134022922f053e072c0b781e905c607ac5b18b6716c206f45ab93950e7e2d922a8c551068e1d020f5c2bf02de0b8c0f588d911b62d1c5b9812f030232946648cbd04820adc66593c9199d07ae171816f03d62cf40c08c8083d70b8c19782bf0a660c9c19081bd115e1a343ff8757057607ac0c08ca51992333c1208583199609f42af85e50c1e18c433d41eb82de2cfc59d8b43272a0d940f58b40915f05bc15b8663197a060445688af025e2d12025d22f039605d40b78a3f14ce28d40f4833705da0b8c17882e9146628e451b8a8109822a14011804b08b628c49628181199e0adc65e4a8582de05d41898823104206ec8e58200950305bc0ba8a371486208c4108533064e28f42fc8a85025e29043318a810f5f1ebc3454a8582de05d451b8a43147a17e4011804b057e32345188181194a332466584390abe33142f38614950314cc29886630842134a533c1cb02ea05bc0f482ed05c628cc0de8a38919b05bc01081e11166230e17688bf8446078a459c17502de2084411801086af05bc022804f06ae32343be87b7068e231446380108f6f233446580108efb230446180108eb72db40de8b588e832dc40de8b5c8aa32d6c0de8b6e857f076c64041f9900a45f412641e1916222cc00841dd917a22fc00841cb991201b42a88c890a6e0cac190853102e605c40ba875b03ba07844268a1f039601cc04380892412294c9a58a5d00460f1452d81f90e821df41e7839714c604dc9e941cb82e205cc0ba855103c2287c42681dd0eb632240bf937514c200440248a59057e072c20787b6857f05c40b98175143e0afc9a48a67272a4e12533c17102e6296453087b794ba1cfe1b281ea839702ac916821d039507ae1b08c8e83c307843ad8551191205b409481eb062a32dc10e808702fe4884008805b0aa60a7465441eb8eb607840b68c89062a04a499e83350b1a32a20f0cc890eb60784094937683c31d6c18a855102da077c02a829d24bd077e176933c83bb15440b981750eb60c5464481dd0b0e074c0e881e1043205b412c829d0542077c0f5881d0f6d07ae043922d0a7a07a40f5816a83bf08640b9817102ea287c04392210e7d07763ad855102e605c40ba8129143e05c40b9875b062a32240ee81df02da078412c829d0aa2293c1508a6728b6295442691f10042012452c857f198e32ac11e8ce08e7f05c40b98a67149e29642bf93752832298452e836515c1077664485870b2a1d6c18a855102fe0cac194832702e605c40b68039039e2a145408129109a2944668945b04b22954150829d14ce293c0c081dd0e7e1cc40d7857f14b201240084a818aa205cc0b8817515012a160b9817102ea0874540c129143d1d6e0b9855102e205bc526875b05c6214464487b782fe47bc0f4475d882a0f0a3adcc890b1a15440b781730eb605c45268c8902ea32b4510475b8eba05d42a8816f02e628840b68c8902e229346538cb714e614d42998329064e16542c381d119520a8414d829d150229ac3db865d0eb62a0c8c08cd924811ede0b7817314e22a040ba8a21272a05c452685350a660ca45428a8323021edc40286e10c9233662bd85bf14fd2a1617693470d3a4cf40f481412706035428b95348ebb05d42a8816f02e628840b68c8902e229346538a730a6e14d41958329150a337c2ca858703a232a417682a105360a745408a7114d61d7466c85a90d3a29fc2f8857b0bae32643244cd982de05cc14e8a6b05422a0414d85350a660ca41938a83230219849208ccf034233623aec17302de16545398533064e0c8432e875b15061d743db475b82e605bc2ca853706560c9c19085a914fe15ec2eb875b0579337e0b9816f0aa232240b88a4d02ea28842c68cad995a074265bc1d30396161c656c2ed2691329e189830b29bd1546644817f0aa2329c189830b00da074c2a991ee9953074c0e8821d05da0962653cc890aa204249c34551853e154451dc3150b2703ac13d455182fe05c40b785510b2628ec44491d695d3106caa54ae186c233d251dc17f03d201b417180110aa641ca2c9c17502de008c02580452aa628c492293dd1466290c99e955505c6334451b9307078a060451d859d19911546917817502de164c01180452aa628f45708ae5085a10ac2a881e9026241ca570d553000e4cf4aaa82ed05c60bc40e885490aa218522c9c16f0b26233499a459395c2164c0bf806d15d22b948d1804f2ab12ba61a1801095c301b45704ae595ca33a4654843d19f92b965728ca7087633ba572c437087232b2570c54d23e1184667a8cb708ce33ea2c9c17f0b2615348eb4593aaae164c308817102de2ba45728ae3068e3232308cae105d20bc430a86110bc6330626392d495c3164caab955f03d205c40b78ae315d22b945708347194e330411e8cdeaabf0a7c1294593aaae164aaaec2e904a5164e2c995592ab710541e0555982fe05d40b7882323ad555e0bf833d23ad497e17682590442088c02a40e3a4be038a8c0c17302de4604538555585d207a2aa9c17302e205d40b78a4d008a28baa24c29f289147de14f91f6a8b70a6ca2d41eb8042)))) (q (q (ReplayFast.packedGroup 6 0x19bc9e04133850e08bc12540ef8a121984355880d0d15038e22d928908b90216257803f0afe1be404d408388120f02040c39709d6012e3b480478f661352022c047053e28ec071804502e205d40b78a2f2aa62224443804b01060042025c171008a05bc0238175145e013456e80e30142027c4438ae31112554c03985370a6200e40998aed02da1e4402581350c32020407780848103221c444807307a20212025c29f009602045758ae7035b0d841e8413582de05c402280e32aa605d45178887111204d4042c08515cd04d60b68791102601140b8816f008e05d4517804d15ba038c57180730a6e14d419483210a6200e409a87f10c8e2bbc8ac83d115e218c407741358c2e0dec09a836122b22bac31a8af082db05bc0b880450072011c071955315c605d4517804d15ba14dc29a83290dc21de40d68ae702da04d457886190c622bbc2bf8646835b05c40b78887111205d45178085810a0042040c887111215fc040416d8ef21b84022817102de011c0ba8a2f009a2b740718ae300e60a7c29b853506520c842988039026a18648ac88150f260f441b08aeb009618cc3238aee826b03bc1bd857f19822bba077c36115d603bc13f413382e205bc56f832b065215f40b6818b0359038e0238045039605c40ba816f0072038c5178ae3009a2ba456e8aed0afa04cc573939515be04d40b6c7310faa1b2209ac32b065206b40fb8c7a826715f40b781710a6e14d40998af10d920c5c14f87db0ebe0dec1b08aeb01de18d414041338afa14dc1958329064214c42ea87d10fba462439991590ada06b2096c21f2815049e29b832b064214c42ea92d90d59038e193804681032bbc2f084c70b761e0a025c57f15de18cc9af4047808a012c0b8817302de29349ba8a61008e212c0ba8a1f109a00440408a51044602aca0c9221082a29741b28a5914b60d84037813519e60e5c531408182e605c4022884b109a05bc52681cb0096011c0088175143e038c20c80ab043a0202071c17302e20114425884d02de29340e5804b008e00440dd805b281a020652981bd0266295a023c17102e605d450f804700922ba45278a5914ca15f464a404b82e205cc022816f149a057c0b88173008a05bc526831504f605c40b98045053629540258a51053a293c0c08175143e05bc526808714a6072c0df80811096213412d80e30021012e0e581bb00960cd4215404b808a05c40b9816f149a0c5413d404586ae011418a81cb02e605b4025829b05d2096409481c10446049c096804b05d24cf20e0c1c106ae0114174817302ea072c094831502da0a6c12c855124be15120e0c2e905360084129404b808a0c540e0804b02be09ea025c1df06ae01140e581bb02e605d49ba8593066e0b8c178940b0a8a049c0958ae901564884a0c8415074a0d942da81af0095164e02281c103be0d5c18a81cb02e605b40948259024e4cf4096c07d025a08742a8c21b00a907060ef8357008a072c12d8339066a0a740e0933d291d0706094815f0382021c0408173267a04be03e812d825a04bc00841c182e605d45148a23144a28ac02a81810382038e0098cbb196600cc0714545944e28940de8a2a83bf0d5c0228315039606ec0b682ed0856077c92f442b8672078a1abc045064f0c5415fc29f0b2507ae0d687330fe906be15f8c9a825f215c0de885a825b21640de885c80fb219c4348010809705cc5518a9d15422a6c54c839706c233ca022c16f02e60114428884f039606ec02580e714da0afc03e81af029e0b8c17882e914e62a0c53881bd14de04b453581811992329409788af197a333c12093c9199504b6096940c835f072c022816f02e606ec02580e714da01f4428884f237e072c022816f02e606ec02580e714da01f40ba8a2110a2213c0b68a73037a29bc1be829d292a29d4910812d825e4742073c2ed03c501f60b7817302ea28840238a6b009229d40108023000e05b401c82bf191a4cf417182e914e6050453881bd030229bc65281af272a29fc53c841b00fa29eca9d8a7d06ca0d84661407d82ea05bc0b98a21068e10e453b8cc509c2556a025c17502de05cc0228a2103960cdc111821d14da29bc0de8a73267a05bc0b9804510a2213c8df4045853e0114084842b0396011403e81bb029e22fc025816d053e0df402780c3022e00840b785470eb607ac1ab8141082a46c404a80aa80fb0114060816f02ea28dc0738a43018628f42fc8823104204240a780210162072c0dd812d237e01f451981f98442078a096c1cb0a660ca4193817502de28c40968a33057e06040fc868e825b0a7c0e581bb0a89039e0228109029e0a7c0e581bb02ea05bc09680e7146615160f1842b866609ea073c175008a05bc0968823104200848df807d82ea0114061816f147a030451b88231042042401081cb02e6096c51c81bd038228d43f08a31030232cc459812f00ce290464e802f00fa1bac38080e708c610842158cc4835f0cac194857d0a8a521c0d7412d808a030c0a78021053e072c0dd816d02de013c45f804b06fa154409681eb0eb515460b6829f009e045c0848357082a0cec2a881410dd30c2c13d455189ba1a7426d81b72ab507ae0b7812d00de07ac646955b0aa10df618986e883d74f1c20a835a8097013c02680c3037614dc29a816f00722334037806715d22ce45a48b4f16a6) (q (ReplayFast.packedGroup 6 0x217c42b8879199e060478892351e11497e2aa838b02fa0f025e1c2cf05b20b545e1524b91fa214c221888aa473147c919c0f3093148b619a922d0822130c19d82a12a8a1a8434e86b30c7e169c28d85c4a45b1804aa285e90d3948ae5da84f1175d482e15a851124153dc614e8f70a43308a45c1520b856e47c60ac86e70d55475e2858511141147562fb82930c89328606082528737076c1cd47398e721454291851b1942475407c8ceea3ab0034a99827ea37f0c2c9684ca18e72148c28a90cd237e15bc8ea8ca107d242fa8eac1f707d23b628dfc3ef0e7344b40b3873906d644b4006809519fa33dc39c800d225a025467e827f03de46fc03984fd219a019413488bb22e60bec15882b702b61c8440b86ab1336471e28b8140a37f1ce41b591b48e7344b400685130a3e02540f78739194215a48675185801a0502650d0cd00ca00341348ca122e51ce6006912d0a3e02540f78091043a147428990cd00ca15642aa91850cfe19e4158830d05ca071c29f87390b8a44c4677848d237e096c2b78235217d33de67b8fc0a37f147c079810f283946d62b790bea30b147c289800d230705048b7c00d02fe0c34537512d801a15540bf912d0a26147c28e916f0b8a087c1009181861a05028b7d12d0a3a458e2aa85cca25b15bc1b58e68a1a750bc2e24f2b8ab23caa866c17f2a26389a847c559089210b2845c55520e703d467e80f90b9a401e14f8f71862e09f27b5c4b525353d8e4c7836113093d2610d82009e7719b42d74f2b897a12dc2164e498ab2155493d86789c4b0da41b3851b1ae30f6419d4cfd81ea4b4c07c4cfb8ade3f0267bc56f1f2933d62ac842d0a2610ba679c55908fe0dac28a843099df3e54674c5691fa9334601c803b19a1338620084f701321a3440086f099bf1084675843e99b300e40cf8cd1836a239a5bac17f16e9333e05d80b91095332e50c89fb0bee25f2664c5590a9e095c15295389983002408b80d099773c047828d351e160de40d188f2996f0e346568cb71aca359c1b88cb2996f32b40d18fe306f232ce4e3857b138932b648389090af223ca655c221036132a64f68361138d329e006817f02ce04ec04a813909ba0c34652c2e5058d2d9e0bf8b66993b09048034c9ba7c64044811843d1e111c5e38b8148992b09146f94c8fa856422c21d8f2a991b520c8474c878012153c1ae8e591d0210f46ff4c8182fe08846404c8582fe320617081e298f7393411f8e8097070aa40d94b758b56079a5b9c03903692d6e5ad823d048a43325adcb5b1ed52dc605c810696df0cdc5b6c33503652da6177817f0b522d9e11281e496cb0ffc2eb4b639e9252347b14b6196c208f48694b619e7608fc7b84b5d801a05fca9443cf87ea0e5c1e74b5b847e3ce25acc5590012153c30a80d71e452d5e1708adc96ab242c372888a96a7067c0d08d9496a307dca3f4b4f969204fa5a6c5db0b912d2e38b93aa969300340bf82df2a512d1e0bf8b4503b638f41da8e40968b38541da8e18967726844f0866116762ce25a1c00d02712d062ce86e4967f27844628949275a01cc03a80ab106d2cf60d09240967705fc71281db1c912ce60bf8e851c9a0adc72249b1936226bc2f989a495e3227c1a3889a95df014c0d84aed80a606d2575c01f0e4d2b9e4858847142a00244e48059007e2b8e2be8dc695c315542e44adf82fe079a56ec54f0aaa05fc0f385af044a078a551c19f11dd2a762808a8987ea0202542c56f1c2d2a0e32e82c695033bec79182691e7929fe2ac94db04fd29f66c18dcb04d6367a53cc04518e632ec0d18c7094ef0a5c2bd864694eb085c04d411d854a0472529c025089a294a539c36b27a2145419d4733801e1cca538c15f01e929be09d82e3058d29b60328e2e94d7042407a4a6794ce358c6b882411a69299e5338da3048a34e2533c23f047a350a532cdc91ada08fc6cf4a638bd216249ff4a5d8a360d642048a5094af00c40fb807e94a7294c2164a558816105c8af49b7936a26dc2ae44878a964c4c24388cc94a73214a92437d990a0df2528cc852a0d0dee642837a949f3214a5f4a4d990a551a522cc852a79290e642936694833214aa84a3f990a54ea51ecc8528b528e664294ba89bf321426f4451990a114251bcc85275128d664291d4946732149b44a2f990a4dc2515cc85190d135e64284d6944f321491c4a23990a48aa510cc852369287e642918491b732148e3476d990a1db219dcc85067509666428258919b32141b5851527a2515c19d48b380d64b7a457c06702ce4b3a444c0f5053e049242ec6610fed213624292c4800f15841dd92d7000e0d6240ac55f23052036035939c8f2344b489547838b060cf48b747798abe4baa3afc1d522451d6e0598aca82ab48c40aa47419706291401e8a888e7f007c0c24733801a458a37cc23d26151bae1dd92188c2f005c0cf91268b7710dca2e45b58af61f2a2c9c593186a03745b4459381be036c5ba45518012002c2ae4545804e449491945358056482a215c5e928a50f46086845501a10e9689f878525f10dee229833a82f70aa40bd4365897e492a1abc32702410cae32c935f065312fc2164327897613042164321889e035a063c4c1018d0a061998331082e196432d81df8dba17820e5c331065e094a0e0c63b0d7d06fe15280c1024105b633786be826b) (ReplayFast.packedGroup 6 0x4a4098865d03c60f0407992cf01021264552930aa8af05cc47588e711f623cc485882509620fdc36182d7007a041c382870723161ef409984ed11de04c448254538012035422780b106ce17c40bf83f30a7a124c07b81e307f14f8e47d88f306c22402571c03b008220ca1fcc36707f24f8c4b1952315c54f8e1b38cf3130a247c4df88330302037c01d8d4699e712c402081070e0a462c5718d3303020b4c1264ae38082359c6be81a10e190fe61b38ae2814f09d432686510012153c2aa817f05560a9c15082ad066a0ce419883f901aa033c22784570c0a54041b38cf3015e14f420d8415092616bc07b81e5014e2b8e47388f326924c2c99e40a786ce05fc2aa854f0b5e07949ce93e3014e26244c28917132a27942cd8ae2a7c70d9c4b1891512ce548c4bc80410b3636d2053c3670ab215549f1867d0252029a9f1c3670256029e0538aa5259e01cc985891f13922304169820d0d86483a679c86310a621aca2b80ae87f309d432686510ab20024006855502fe0aac15382a1055a0cd419883f919e60d9c94b93e310d6218c42f885328a61814a2b833b28b608bc03e82c7258a1364a2ec51d0cf1516e80290b126e1515e440854f0aaa106c20a887d10de16bc2cb857d2236432c1359076a8a733cc4358cf510ea0cec20d841510fa21bc2be834720b636b40cf9012a7c705fc19a833903c64f8aa15c4ad096226ea9ffc0b30dc94f8e1fc865104ea33cc94b83670c9a15642aa82ab054e0a84156833506624e7496284e32536181433c851d0676126c20d80f302be44842e4408182e625ac4b183f7096225d44be86c30102259a9cec17f058e4e744ad88e712be258c0208d7526e24ea40d093c784d6372a9d4c17f1c4e0adc6c5539da70623ac47988ef045e42ee8588d9b1b3a0dc46cf50b1a1760ddc1bc90b0a00b358c7ff837720094e0e9c1891b130626740c080411ac64e566b9826b1abd4e0e9c189e5008208bc48f818128e14e0e6ba8181122e4dde11793719af206846cf4d7582fe35846ba8d6299e710641c88cf306754a5e004854f252d4da6471818112213c66134826b1df92796475804113090fe613a83f9082a0ce405743ff8a2604ea1fcc2750c9a19442f885590012153c15582a705420ab4142833506620fe41ac836701c618541ff936701ee2794431885f10d621bc43a887910e60d1c1b08f191f6209a485853678a3e124a4f2c3670a9e00241ac80f713ca410c9a5ccbb12c5410e99e93490082410a4f2c3670a9e00241ac9523197627940f4889ca69323ac06f89009a67249c1b0892c9977261447989bf1376037c94480b91a6632ea1ffc1e907fd4c4e48f80b9030232ea985d31306c223ec9858926a6272404496930b808206046a352cf89322a9499e9312954b4d244c780db119d0ffe1b380f3093205fc9698aa507fe19d41634aa586ce03cc24c854f00120d649859313267a2d7c9a492cf15494d2606e80df11754cf67d88fbf06f23542989c4990b2623cc4df92891efa067c6a8530b86ce12642a7800906b2548c44e8bd713ca32ec2c988f3137e4a24699c19f1a654b4e006813aa49708bc77949e5a59e0d8447d89cf24962792967c90113e6274c925c041068e110a44ec89911460d8444e4bd7817202cc44f4aa58a9e00241ac889915e2227c6678f4087ff0024006886310be21bc43a8879109e01f442584f1199e0c0407082cf27650fe613a86510ab200242a7800d0aaa05fc19a833108320cec1c8839306d60d74289851f0a3a181496942758c9a19442f8800905560a9c15082ad050a0cd419c803900aa016c20c833b09fa492c3028275259e0e2c1a283510896115c91c80f726162f5c1fc8a071102242c06f84a7251204140c4870312ae1c64890808700e62364180815c87f3002402d833506720b5c1ff83f910de21cc27b83f5262605fc2ca85970b3a1b3c0f28aa487ff279c4e984f707ea0ffc989c68f100e2fee3c583b687ff05fc19a83390b2a165c2ce86cf03ca2fea1fcc17300720a1419a833901be129c08287050e0e20041fc84f709f607a444d43f98d861ef434785950d9e0ffc4e783f913b50ffe1fa83ff13d52f5e0bf8863131226644c7898b02e613dc1fa86c305ae129c3b488010d1e16542cb859d0d9e07945eb530b8ab200342aa817f066a0cc428a85230a424b4a983c08b22414b3e004805b00aa106419d833506720cc42ac800d0aaa05fc967851325f3147c28e92d38cf2473a967c36b07d6506213ac00900b6015420c833b00720a144ad885f11ce25f4967838b25a624fc97c836b12e2148413a897ea5f3155496cc51b0a3a1732969c4190a9e15540bf833506724484045817d249e078c88f851d0b6e4e32967c6c310be05cc4ad84fd00720d441c1844b12ce48e427b80f712e2037c25381050e0e4a243de818907ea0ffc49f896b0b8225e2944cf8b1f2a11947c6527b86760e2c679845aa4bf214c0c4885a9e333f8c78c823d2089492e15680090556016c02a84190ca2153c15082a70c9a492c1ae838b01aa0cec2ac8615066a0ce491081e907d6329a925c00901aa016c02a8419067633d401c85f102fe0a1419a83392442078c0f4925f068a0e0c925923901ee49ec4f9898d12da24a443a889f01be02cc0c08eeea4f703dc93d8443112a223c44988a30302333c06f8eeea4f7))) (q (ReplayFast.packedGroup 6 0x103c20583d9081a1024471882511e6241c1ac82ff041212c401e93130d8e29f4a39823d04764eba040c2750c9a19442f885590a9e0aac15382a1055a0a14198808109fa14a4295833b014e0f3447388fb0a1a141c280890d1202241435f93910cda1974477861512160b2c214935d0d16124c06c880524f21c1c22d80b102050f36328808109fa0cec298852f0a5219342f885590a9e0a9c150828506620f344ad896b0a1a141c280897f12e225d435f93910cda19744af861512fa0bdc16884290d16124c405836724a61064109882c879b0cc414282ad05420a9c15585f10c9a09d404080a70ca213f419d8bfb108214341e648418f5e00244c5822f1676268c0678131025227a428288c8879b09d415082ab0c9a020432884fd06760cc414282ad054e17c40538bfb0f5e14b4295800d0aaa05fc19a83390a0233cc20c8411108234e41d382130162041c38481e30dc6026c03983cd00f244849b48d6899e70204280850705420aac326865109fa0cec1988285055a0a9c2f88275014e2fec004833506720d9c6798d451676035422b94529a8b15642a789911336263c35f84930cda10a430a4cf386ce09d415082ab0c9a020432884fd06760cc414282ad054e17c40538bfb0f5e00242a7841b082a0d646798b3b130a2654989857d28f533ce328808109fa0cec20a841b06ce0cc414282ad05420a9c15585f10c9a09d4053852d0012153c2aa817f066a0ce405880d50c0a113c2d7849303ca33cc4df4bfb808200ec0d28bfb0a1a1404420841913ca272c4e1822f27222672420c82f10922104117939110612fee4dc841910751a3e0d1826b20510696a38819f034e412a053c5310a5e14a427e8009001a218c42f885310e61434280888310f61afc9c8866d0cba01f4440822f05ee0b2c3d7868b28e2202c0d29252810305fc156833506720204053868e8f8700fc43540a7855a0204053881b0d9e21bc1558853054e217c150886304ea193432885590a9e06043e1861522ee0d9c435803f272a40123e1c2ab055a020442982a710be060400483350c0a03543e18874967735143d747b19e02068c78546cf855a206c1558853054e217c150886304ea0024142833506720cc4367860501aa21d43d8885703021f0e0f48ccf1bd91ec6004800d02fe07945b485950d2221f4163807d045e0bdc16587af2372069ca3846cf82fe0cd419c888107261a3e0f1885687270eb42a7855503aa06042ce85b71c3d020605382750c9a19442f8817f05560a9c15082ad050a0cd419c80810d9e23ac47388fb104a0fec0f188e105a6083c1c988f70f621814485868f0b3a38d4726826b1d051ec6473800901aa23f40f484ad017213c44458c7d22f10e4e208833b07260e441a8836b11fa28d428f851d095a2414456890d09d21f0a347c595075a153c2aa85af0d1e242a367c7b10102029c15382a1066a0ce4198803b0d9e20ba347c2d709ee105c3478393100e0d145fd46cf905a15642a7817f03c620a40c09471045e20c41638cdb0d9e20dc208911f29ea0f0a367c829075a205436788430b36409c0d18fe88f63020413a864d0ca21564004854f001a15540bf82ab054e0a841568285066a0ce41988d3901620354067844f08ae18141c9838d0a7a104420b93d12a9e0e9c2d780d901e6079407f870302561ec4094867d0d7e49ec3d789a916764ff44c5896b045e268a59dc9231676277a9fec39725f126a64c88975045e26a297cce2f1b7a06846b4527b91f6242c47b890511de0e5c9fe4d3984ea193432882ab054e0a8419a833124f6181497c88eb11ce23f46a280b91a714be63d792f91a8a521c4c680b91a82068469a52f98f5e52344b68d37016a07a4449527b8be215642a7800d0aaa185497c844b24f6104420b83a70b5e07a4a4a87af27fe52344b38d7f0f3636129ffcd451312266444a93ff13295256473890b11ee241c44593ff8b2e4ffa97cd2f911d6239c53e8d450ad235e26a2d48704d635146b954879abe08f469b52f988b61ebc97c8391292a14f46c48d7d1abe34dc6c08493047a11944b852f98ab200342aa817f06d649e451f92f90675020605382750c9a00242a782ab054e0a841b380812346115ca5d898511e62b8ca438a7d292a52fe0d08d62a97752ec020803d104952ee1b39487292a36942b58d9ca92b52346b38d45047a23ac0d08d409acf15bc6b3548d92b6239c53e826b034235caa43c367278f36242b58d7c81030d9c05382750c9a0aac15382a101020fe49e3937711d6209401e931314fa51cc11e8d451a6d51ce6cd83711b39351611e826b1a894f1e4ad88e715c6516c9899457278e360aa2bc1a11af60dc46be537795c6516c989823d1a824dc60d08d36a627359ca398d6487f309d415582a705422614479896315c60fe44ce822f0f5f4dc46b143f9854e258c15588f304ea19440bf833506720cc416383f90c0a1a444dd81e526250fe632e89630be215642a786151392116c16b841f09c6270c27687af09a502061b38173014e09d432686510be200240bf82ab054e0a841568285066a0ce419880b101aa033c227860528a6515c5718081130a258c4dc89c910661b0c1fd821326ee267409481e301e612641fc5377a6ee091a040c33b06ce02042ac855502fe078c9ce948389ba19f2040c009019e0d9c0bf82c719b6) (q (ReplayFast.packedGroup 6 0x59c181915b109e3e9e40b87212759361e00685250b7e0252668c03904ca093404082a7055a0ce442f8cd1008220b44b180ad09860cec63ac4c30ca652e41c84265849a0a9c15682651b0e217c6688041105a10644b14265855a0aac77f8543049a0204004854f001a15541538c7512d63ed41b3896304ca106c20a8979074e0d644b3857d1b5a36cc6de83472a460e5c4b692e712e9099615682a705563bfc63a885f1f6a258c258896b0542256c2a183f3049a0204142882d1f4e084c89080730136194c3d786ef0de61bdc30c91890e0e1f6c08286c904ca25e48ad85bf12fd3ed615682a705563bfc63a885f0542256c2a1824d0102155420b85c50ca618bc07b897101be1b3a7d3c82d12d6003449f8093031201e468e4f7fa24201cc98c4eff8012015420c805a9b0f361c20c82ad05420aac1268d450a860204004800d02fe0cd41988653034a295411782c7106200ec03e4d87855a0a84155824d1a8a150c04083350662194c0d2822f02fe361c0208ae3133a106c8af82c69b0f0024006817f10d601f401f82c71036106c8af4d5990e601044dc4d4590c6279401d8419105d0fae1f58d7898eb02041268a650f5e0fac0d08d0687d7361c11f8d5e849b020412683eb0ca52fee28e85c487d72fec15382ab11ce020400482a1055a12e4261805b1a890d462a18652849b2fec15382ab11ce0ab4040800902fe0a8419a83390c9e0d44126840f081a102402a83ea86a3193c1558009001a05fc1568335066235647da805b08320cec63a864f1ab20ab400482ab1f6a016c20c833b11f60a9c4738853054223ac0408559001a1554486863f0916123c28f8513071622b41d5890501b63dfc1cb88f7245a0d44485867901aa23f432f80b91dfd3dfe7e48f7f047e3e9a7dacd5917f60a9c15588e701020a8415683391a8a18bc05785551ad3106c2e24d59855623ec3278bfb054e239c04080090a9e00342aa82a1055a01545338a6501aa35143178e911a8e147c19d8413082e0e9c47b835906ce23cc22c931328e610a411f8905072e36fa6a3c8250012015447d885311d6003407988ad0122036c03b8d189a8b214c07b934919b3351c6a6823f1ab12fee15582ad10a605cc15388e7054223ac142833506622fec66c8b3b11f6351430c8d690832104420b882511ee241c10b86c71d2218bc4809349094e3ed4477822f05ee0b2c9f94fb582fe0b1c33b865d153a2412748c5550b8935a64298b3b11f614f40b988eb0ab200242a7817f06ce23cc258803d104a106c20a890711ee0d6436390b1045e23bc163865d153a241433b813709c618fc07984949a8b2fec04086529a7309ac679cfa508ca3ea266ccbfb0102194c15682a105562fec19d84fd0072214c475833506720cc430c8cd9091618bc28f8391121a22b4479830301b600f441280ad00e6539266cc33b0ab200340bf863f18eb1acc28b8525239d093619d855911b63a441264bfb80720aac15688530012153c15084b9098612fc07b934911e60da48d1904304eb0dcc1bb8fb4849b214c475833b11b6148c28d890d01e62a944808625014f3ebc7c3823f1fb102062ac855502fe0aac15082ad066a0cc4328864d0102029c351824d11d6214c13a8b3b06761454291851b120a10c407988ad154a24043128fa11f5e3f44905842111de23f416386050cf12cee207840b0e1b20941fcc03d11e509d615582ad049a029c04082750c9a1944150870d07f20cea386c85311d6148c28d80f3154a24043128d5a87f30934155808104ea05fc19a8339081a10241f5c1e3079b23dc483854f0aaa23842d9859b1a25093605386a3010209d432686510be21564004854f0aaa05fc15582a705420ab4142833506720cc41e683eb07e614f4207840b081a10241fc8ae3049a1c3436780f313d22cec06a80cf0c0a16bc0f2812b025219e49c149e995c605fc4c289950afa35b40c081e3122d1c363d780d9100a126c4c2899506be15f43868841847a35b2126c40f08162b8c3d7854f001210241ac840d0a7a4f4407b845b0d9e08f411d8aa502d60234402898f094e0932402c26d04d236221f5c33b0a46146c07983eb10c6213c43c80e10e090fae19d851b0a462a9438286cf00762794417839107d602b2367c6cf1aa91c163478a7d0d9f351c0d08d488d1f06942978f770a63069c7c7452f833e1a3a1e6c95b10be0f3419d85230a3603cc5af89710c4a3e547c38cd91ab50f36207840b081a2b8c4b1852f12f1029e04082750c9a194415582a705420ab414280a70a62103c205840d07f20f34571896312f214bc4ad45318ab20cec46d85150a46146c441899b01e610c45528a0907d20e4494489cb00821ebc1358d5a879b1944040840b1c4a0f32297c57d14f90f3613a8285055a0a8415382ab0ca2193404080a7081e102c1fc8ae30f5e153c004840906b2116c11d83cd1396266ca2b8a7c88b735cc6af931304d626121fcc0810812103c15686cf10dd0f3632680810b86153c205800908120d64206840f04ea17c4150828515c60f3412680b116764ddc4c243cd8a9e0204205800908120d64207864d0ca214ac25384b1285626fc1fc844f247d093657181070e0a1c248c585b9049a0f344c286c913290f365718a7d28ae0684419894518ea0bfc9fa40a78012153c475885311ce24340b988db0b86) (ReplayFast.packedGroup 6 0x546864d3f9a7e36ac00a8f449a7f007400c8d3ea327150c8c95583890a10c4216836b27a214549d0833aab0308f48638439216d55fe165822f0ec61d6415d557da0be067c64d557b841a0b4c196435b898a13042a1835b07814ce614580df02051e9634587a50881161e2c39338aaf3083c27d9226a6af0c345174a3d85be28f28ccc6c307ea466216ac0b305aa1c449ab55778a2a102419d55758986195aab9c51b14a1459e25f91669b5f46446d755719c5a55be2b38e32aadb38ccab5c5651c714a161978337040119462f2865108aa4a12aafc51b2abd55a60a0813b2acf0b8c0f4544581165112ab2c21b03620cc41005563853609f41978254891b0d9c1b58381091a0ceaab0c08104ee18eaaafc02506b2468c204837aaab31cac39f555780b6015420c838aa8c7518c06a5555827649ec09f524580da4a6c2719325058a491409f5553866e0ce412a51e986e6067c8f45551a83e18eaaa5c379034e47a2aa3c1a10e7d54ee2a584e12a7610c2226c44d253554f6227929aaa77152c2a484e100de2914217553989760342a9ac0a1012123362a588cd086154ce1b593d111b554a60f781bd039a3fda388c71102914c062849300a41f1424907552581d605aa9d9c229053a0962990c2cf01ba4eca95fc0b509ea4afa913d321244d544e35885890b8d4b2e36182fb2595541e0278122835b0fdc0d655018bee4fcaa72c0892745537e36082cb0cca4ac20f5c57b03d629daa6dc51d02d952ee288807b29c952e615481b0a92b00f414584b10209523678c85cf1de1521e18d86bea79b16bc9e685b2a8f709ac92e47338e66328aa39c4b7067551c61728258a8a70d0c1a0942b8a2e139a900c405096200f414880b324014ffe0598d02a62b47fc90d8a748b2750043ed870b0206041c01e859283db07b498a81e68bcf179c227842ca7fb14341fb87c4a5c705c427d92e30f75465e2548347232d4fce1498648a7df085c2bc9152a7af45540a451bd8a0646f22d2c5a50bc14ebe302865aa72b1814a0f53838b4e17829bbc2fb02b54c661f383c2a603186c3554bc98c0a195a54acc69152a02d45e44c69817602cc54f4b3380ea082404d4b2b98d22ccc59484e916552cce27584f1166531a627a84f909de31a28eac0db05160412255c4ab23a94b9e21084ff27dd4a3e15684c722d949ee187816aa39b47348e5525f898e0ab432b520f8c4a1aaa0d6c507035938fe317927482db0c440b64a75880e29d270bce171c7e469e0ed8e6496e30a445b8435388120cec8d383a107820d4c22285b10b06139a8d3c409234d46c605c91b0a373037408251b1880a0a44980519f818604928bbc5eb090210c2821c4092361361e16f8cd9861a0962126d2d70ac24f5c50f86ea81ff006468340818542156404080ff049a14ec290851b0c7e194a5afd2891eee3e247c989e9847e25c21a8c3511b4a0fac5af8d4886a3218c4ad8aa519b1093607f82ab05420ab41a888630a5e2794126452f8986102c19d424d854e0a841a8895b055a218c07f824d0102002415583350672016c53383650676103c20689e886a303fc12680810012153c15582a705420ab4297833b07e6103c205840d08120d4477f83590f86361c4168979208615f44b150438426360c7bf8189127d361e3d7800907d6299c13480d50d9e116424480f698eb217c43e886b0afa29923e1cae30f86206a297c24d01021564004854f05560a9c15082ad0c9e12e426184bf06ca03dc02d91a3085a1c1413281a50a5e03f42e7c26d233d099640287ae81ff093415082ad04ca31d482180ff0f5e173c19d864f0972201407b86ce8b9f31d412680ff0f5e410c1328081054e0a84156853b200a361c367836704d20fac6be885f2a46036c28f88b681ff410c63a8265049a02042ac800902fe0aac15382a1055a0cd419c805500b6130caa2833b0c3213f491685cf0bc21aec914863f2242021c240807303c646e407f887313e2249c46486c105a6083490740ff850a03fc7da817301b645da7dac88310ae213c360830322b60b4c106816f231903fe039833b09fa0a147da817301fe45de46e88b10d820c0c8bb40ff8602057438e87210e0e205c07f915b016202e422e89fca373217c4b5897f116e0c0c8ad80db29c5410e63a8265049a020400482ab054e0a84156886312b605cc82191b907d5410e15682a110c605cc153895b04ca093404080090556410c8dcc05500b6130caa2833b237248b62aa86bb0b8946e630c898b02fe0a1419a83390bc21aec914899b2242021c36088bb03c60c2448b9177a2b60b4c106918ca0870a84153895b18ea02042b48a649b4b36949478d5aa04f08541068934825f0024006812ea00b03cc28f80f69b4b20141388da49f93262c0c4894a9977497c4314c7584ca093404082ad007232ec19d8c751f92206c01f8d8710d53f261328cbb067631d401c824d01022b8c6c3c6531ab30e44668c48b06d532ee6688039049a02042ac80090a9e0aac15382a1055a193c25c84c3097e0d941b580f7234610b42978041197514be0d2886310ea14bc82f4c7598ea173c29d80810aaa171435d865298eb14ec19c8265007202b4039824d0102002400682ab05420ab43298c750c3235647da804113ca27142f08d872452272c043830322b63e9c3be4fb580e6218c43e8d871106))))) (q (q (q (ReplayFast.packedGroup 6 0x2245744a5b89ea02ec357cab70d5d17ee2fd8a69165e296c58c80b90f7917ee5938b17163e17ec52c4a6989e20ff41a38a8714d22c7459180b9045e3cca543c6c10a1246ec17e83031629297e57282f105ca0b2452f8aa1152a306c55a8c09182a2a3c8a587c694bf30645888ab3182613c405a87c722ba05220dcc0d303722a1c60e41b983722c6c5988b3714be2c842fdc2870d5e0c0c06f822f10261d5413941b98bf606e40b88acb15b22b4c56183fd0d82142427c82fd237506e605981b918da1ef461e41b981660a4427c9205007206e22fdcc6715ae31946218c5509f20a44059822f240a3ce41bc8f328a6f0d5417880d305921a0429b8a9717e630745da8b3115ae0a3c0c085fa952f0bc41728a9b15322ebc5ca8afb17362e8c05d8a9695370bc41648b8b180e2c445598a9b182514de17880d305ca0b243408537150e2b9454f8aa196262c3458586c10a122b145634a9f952a2e3c55a8c09182a2a6e14480410fbd2a5627a86c10a122b148ac881122aa2a5405a8148952b2abc5808aac951f02d499c4a879562305c5878c05183e30440b984f906061b042848ac08a6f034c543853716362cdc57c8a5f16421abc18186c102e64624582820d2a9914de5728a9915ee2bf457a84f10d82142429b8ac0950f034c5438a8f017613d454c8a9517662e745cb8ba9152f08bc1a38f32952b142429b8abe951f2a545d68bb9151e2e8427c86c10a1202cca874a9582e2083414781810bf62b643f68aba8bf702cc37a8f131e163c3c78285fb0fc61dd489f941b084a13349024a8782e2034c5438a95152e2a8454ccc9b16b6068482f4a97952e2a9c54d8a9f15321b042848303158f13c4560c3fd23752afe8ac8ab7a7ae2042554c4210de92a865e987bd17ed2a1e5bb8b8116f22dfc5798a8716fa31a425087bd8d5e476499c46f59e123d9411f8f368d5f0c0c357469b8302299c70e81a31c2119ce710948b1c9d19c619b869c83bf077c33585a38b46500a335c5e1066e1a6a0efc43f0c06077c2ae83370b461a7a300ce411cde076c70c45338ad2390a21fd599087e1954300855d0b46178419b85892b2d10feacc86810c820ce419a8285055a0a9c15582a10bc2168c2d385a90aba1804aa28653093e12e425f869d0ce60d5432e866b0bda19c437a843f0a661ef46078b8f182a306c6128c09183e308c16682f7041a0ff4275834709fe1084675876a8f7b2a843de8c391882312c6228ac115163122550cbb3177e2ee45d48bbd15262a2e1fe83470172337a3dec20d03021ef462b8c4f18ba316c6298421068e40423dec22f05ee32fcabf453382e62b0455a8a93158e06041178cbc887f1ef45508533087e2a2c31293db19fd2a2e0b98a8b15762afc0c08421198910fe16985090d822aa410687ed159a30bc6148c2b156e0ff41a380b9087d2b3636082fd265a5532554c6c10a6e1ab440b881924a608145548aab955613ac2788bb695572ec42748bac95531b043e293fd07fa2eac2e08b848a6f0bf41818b908a6714243608ac50d5a205c2998aab171a2e2427583fd0f8914ce0b985330a6e2aa45578ab1157b0d1c5e34aab841a142456286ad10321b0492982cd1556010455e4ac585fa0c0c6004abd8a121b04356881310321c1c9298105059a037c6004aa18d822af41068aa1184230645598c0d0a0613ac1fe817305fa0b343b54abd8d822e545d7922b15222eec18183fd02e646f2550c2d3041a06045508c2d188e2af417e850302e6537a550c6c106062a8462c8c51158a140c27583fd02e61daa550c22f1ffa4024801843708464cdc2fd47bd8d821ef461a8c1318ca2b346268ba302e602e41068181048d1ef636085090f7a300c6058b87155a0c0c166820d02e64ac23dec7bd17322e4c5d08b0717491ef6169820d03022b3c3de8c3315422b2a567cc37159e2a860b987ec8f7b14242109025198a189461382fd29bd1bd65e286f516562bfc5818a95178605c43de8aa116fe010490247bd8d82142458483fd17aa1ef454f8b7d0e0e2f2e0208106978b2f645e68bff17fa2fc45ef8be917ee08bc210834721651bd637a8b03979e2f8c5e28be517b62c1c5f346f58d822c0c5508bf316fe2fb45fc8bcb02e6010427883fd0a061bd45b84b038d82142458483fd03d202c45818bd587fa1b041a384f1178e2a5c5ea8173087d2f1e28486c10606189467891ba96132fac5f78bd117ba2f1c583c4210c4a08bc8644b0397a62a7c5fa83030c4a05cc27591ba96030ff457287c709e2528a57fcaff16062c040698b0916562c1c582830307fa2b94acdc6c10a1218948dd55998c06169419c8654ab2f1a7434f86010ef1565633a869e8c0f0a9c3038254a40f0c243554b4b9696481aac9c53d0a861252a8ac48122be4bce209833aa4c3091493081a125e61f925d3c6430342194c0da8ba69b2336441a28d611c4e36540da838d034253d61b888f2916717942af94f48f0317942c1951487af22cc035845107ae4b5a1cec3b50f020e72913c20f244d56463a98a3cab1f102c20c8090ab1b15a46ca5567a39a559c926558b89b245da6b8c4c106750fa61f48d70aabf0a0caaf8366ab1301bc651558786d24f449a0833aa88b103ca22412d8b12457c09685cc81ff007c07f55858ace36d23a3cd87063204e2001c003056e1d1a6d5d2a71bea) (ReplayFast.packedGroup 6 0x134c210892d13a626fc3e3c181168a1f1a391c90d11fa24045558905115a238c18384210e45297e040800d0bb6151c0a04a598ab2003451692290bb6293452d863f061a2026289814082db05b449f47eda6d20604458893b124e05b618294ba812f034c04081ab16d200242a7809702da1fb425c84bf098e130c42f885710a60da48d1886b00b61cc23f6c0810fd905b6040816d0fdb196435d833a82db02040d58b690a7612e425f84c30fda239c47e8a590172192ca98816d04fe23bc9a4924b11d51fb607d80090986016c2a784bf234612e41b4824b137624a44b6873183022892125c0fb0012130c02d854f097e468c25c83690ab210b4040824b0caa54c413f873100824d2a398c27f0cd61ebc36780b9100a256a125c0fb0012130c02d854f097e468c2ac84b9085a18c432580f71532297c82f86cf12b609a43d7409781a602040d585590012153c125809701f61cc43f684bf0986192c21683692346016c52c8a5f14ce25b44b18c9b28ae36b44048dc294bf00242a791a3008255f44dd4a598012153c8d18559085a2da40bf88e111ce23f44798c9b037202e40ed871116c6169c47b47ed8ab2092c398863f01f602042aa865b0676296410f87ed282929662ac833b0c7e00342aa8a5b06260c2c514c3150b9a14540a0479595c619aa398c081001a12e432d833b0a36147c2898a2d0bb6296c8c092288e1b02cc05a896c8c5303ec3868d46812f034c1258629098e507c99f833b091e025a314c0d3049602040d58b690012217c42b8853030218a410f822b00aa1cc431980970cb6299c26187c28e63002402a8853010215649bf863f1976192c6af833b0f86122c1c8462981a6217c04081ab10a60a3c125861916d21564398862926fe18fc431864b0676146c28f8fb510e518a644186190c6618a428488788e63034c125817f0f2a18cc13c873114e208023cac0810ab240149bf864b06751cc62f085a704962da404085590012153c0bf863304f2025c12c865b05ca12fc097842d10ea0d740dc41ab845206ca04bc559049618fc30c8b690102192c302833b09fa18a406c827914b608ac10f8097105a25c44b6897f10be24fc2509351060e22dc1d994bb0e3a25ac3d5851508de10844ba409794b6087c114822b0406036419d84fd16d2003404b893b121a2564424888305a60604147817526a2023c46e8305076601d438c8c9f0ec1025e3608a5b045208ac10180d9067613f45b4809726d224444a788e3129a20ac42d82d309420a3c0ba9351024a22d401c8309065a480c3ca873108e215bc0d540978d82296c11583370406036419d84fd16d20c1c5149351024a00e40228097051e29648c788b1076620a252cc28f0d8205fc38c87212a9a205cabd86ab1506246a04bc2290456080c52c8825115a1c7c03a86e3012d296e2f0869704b129661158229104a0ecc4564a29867615543f6d37301e918a6040933f04f6505442f888310ae0bd4189831503661b04169885b109e214c102816f22b20a3c8c6424b96d202042ac952b0a6e4d7c32c86550d9a0cac29d849f2a6217c413f8a290b822924125887910be218c441885710b6189416982050fda3334671823d1961092e13f8b6902e6092c4c6892913e625b44fe894d05a608143f6424b82e609fc1b48b6914b22824496898f12e2253c169828b01720814314948d22fa092a52cc17304fe2da452c80df122e25044ad899b05a60814183829101721b04284832d0c561c2c4c487bd0b4e4adc11489e494b305cc13f928914b2245c4a0895b13360b4c1028307052202e436093b094b3292c05c897f0c4a33da525cf191de5292613f89cb1376258c4c2886b137e02e406f86251df928a613f85590a9e00342aa8a2d0b4e1a441d384e71452270c4db89bb130a26e443589bf072e108406f8fc4945300342aa8a2d0b4e0e9c1b480090a9e468c514887510f221ec4378873072e0d1c1b090da945b15549c64a2984fe0da45b486970d2228a4199822b045201749ce4a2984fe0da400481b304b248a402d8319259e2a949859522944b1d6c989837906e640623dec4ad16e11dae103803b25911d6e6b2901303463f8a338c1811a6a19c459280b914b119c605d875a8cd735049b88d348c5b341c68881a11a1118ae1fe84f1232d18a636083072405180e0ba8173145228945168181198e31c41bb8369198517ee27883fd23621f1c54987890d8214243b445a595222e2c8d88a488b471b0495845378c0a50ea21fc2ab03650d5636083070a121daa121c3fd095213c48cb82430ed5077e27884a90f7e1e2c3e341b9991e323485240d3887e034c2f481b9066e077c2d186a083bf034c21f8603235506e6069843f0b4a46aa069c43f0c321904a1081df0a96178c2f5862b0c5218b4a0f866b0b2a169c2d486710d3a0b2419a82e505e2196c24f84bf0986034c1aa85370372297c2fd87bd017602e453047bd8d5e1ef41178c4d0e2231423decc3f0e2230d2357cf371e7a10dc79945fb95ca17ec05d87bd0d5e1c461a38f331e963d1411f93e08d5f13d43578ad118721c4499c46af89ea14243578c2705fa2afa357c4f50d5d1ef605d8a5b14962b243de8c3094b72b546208c5305224ce406f82f7045e4fc43814a4b89ea02ec360850914b62f4455c8c2905220bf440191bb2642292c1fb8b6b1876)) (q (ReplayFast.packedGroup 6 0x1c8a016c2ab067621441c88341067a1e241a182ab110a1d3c438800f0aa616a40e8833f0716034c005802d00b208ac2f08691075e42d4809908d21de0adc48e8961030223c21d7c851055621c41c8800b067e0cf41c5802d00b208ac30386590d76296c0078553086a0c4c514402d8556181c32c88510be20e441a0833d0f120d0c442874f10e2003c2a985a903a20ebc2ab80d3067e0fac404825b0c6200b443288612625219627e833d067e21942b38da690cb0cf419f81a706ee23fc47488f919ca339c11e862a805b36b4809908d21ca437c00b802d00ca1b5c3a4919b21de137433f480987220d0419e878906860aac442874f10e20cfc21a905b0f6f15bc86f460790a20e441a0833d0f120d0c15588850e9e21c41d780d3067e002c15682a10c9a1edcaab80d51012181c21a8865047a3d1a428c39106820cf43c48343055622143a78871067e0e2c069800b283e196caab80d50542214421a896f11d255f46d648858c0a11623a7c2ab10e20ebc1c8833f067a0e2c00580d30b52216443487b70cb61d3c115805914491ede15682a10f6d1d3e15585e106761a4434b839101a60ebc43885a910d2003c2a9865914b61aec3a78a4d14511d3e438839101a60d0c2ab83410c0e10d431f901f204240ac28984cf0e9d16a611285a90bc121a642c8869030225bc1a3896890d324ac1a3892490b323fc1a388f8886b0e4406983af05560cec42c87b72a561aec21a4861867a0cfc1bb8379201d1ede005833d067e555c51287b711d12166155833b0722003c2a9886110b24dcc0a0485987220aac19d80d3075e21844348885246e16a4a298858910b003ca4048698aae154c35b867f0a2a1732430c3af07220aac069938b0b5216fc19d885980160cf419f84352a5614dcaab80d51012219443b88a1034e515a404c343067e48e221ac557001e10d431f474f92ee26ac11789928c0f0e4400583af067e0cf4155838b0aae003c1f5955700b20ab4a0f952b0456296c35e863f067610d628f880887d70cf419f90ba875f0e4419f833d05560e2c069800b133e25943038987045e0ebca0f93592aae23d40d28a65297e0faa1d7c391067e0cf4155838b01a625944cf8607130e08bc1658605137a21c42f8833f067a0e2c4b28987050e0d0c2ab854d0aa60d0447a81a50e9e17842d385a9136e248419d818109fa3ff465e82492006400465f843522fa0eba3a7c8f50016087c115894700b206246bc460787220cfc19e82ab0716034c4b2899f0596002c007855305424b5432d93af0c6218cc4de89cd13820bf4250887111ea181c3a78225043e08ac0e88921128e01640c081bd2a523f7c0d18d608e9f0e44069896510e223d41478633138218c44e685090be2186415085e114b616a413c892122b24cfc0c0881101621d3a303c33f067a0e2c47a89cd0d82154c43680b927ea20d411580ab14b607fc2e683ef06750aae1c880d3001612e425f84c709860d9430382ab10c221644de886d133e02e4434886d138203dc442898690b32184155860701a60e4400583650986131c25f84b90a760d0c19e834110e2016c43487b7118e17842d385a90d2221dc27388a118e6060442c892f124a2a2c49948c78f6e03dc112821f10ee22840c0891910b2244c49780df0172062477848a181ee240c478885511da02e4442c0df24951ede19e833f144a4c4c3db885490ef0cf419f892b0e6223fa430c2ab0c0e2184438c229087d21861c884c701a62184261896509720cf419f800b00b623a4020931310ca21a625c953104fd219643088e9008225cc19e833f01ee257406f94571aa90aae30380d30722002c1b284c3098e12fc25c8343067a195496382ab0542169c02d80f710a225944b9896f10c225a44ae88e9068e037cabe8d4e90a3002c02d833d067e299c3e390b10f6e219411788688f8f0d0c19e89bd153223d23dbc33d067e42c402088f1045e23b2303c3910986131c25f84b90c96193c30387b705e21f1a3dbc607258e14ec3db87c78d621a723dbc34306821a5427387b68c0f003c96385a70a760d0c1a086070d3a139c178813e8f73002c02d88a1137a21dc4b788ff00824ffa3dbc00f027d1b9e11e82451f59181e1a085570cba4dfc30c849f067e1a5452692292326176c0398a7104b20bd418a86e70c0d1df62ed82588dcf05bc0b988508c0f181c3738a0b0a16237a373c52d0a52405428488d08c0f002c00786e70efa1ee44fa87b713fe181c43b477d8016003c4e0877d139a181c43647b989e20cf41fe83470e46282c46f888501ba32d43dc47238d8246ea373c9d510e2231c4f1860781ba481c37381568723025c069c2eb0c0d025e06980810ab2002404b83650cb24ebc19d80d50d760e4428f8a3b0c7d0e46040800906ca196419d93af01ae1aec17884fd01aa196c2f880b10aaa52c41c8838b0e4625b44bf8963116e1b040b7862b12ce169c1df83e527190e4619d94b10012153c2aa91ad2346169c95b8391271a1a7c1998109144209ec8b047238676020432c94b10d760bc49d784fd0cb60e2c52c85c10a3614541f287230f13169c1df47238ab218fc1788619010206ac5b4800914be178434f822b282a197402c80d90e4629a43c48a8314c224c44eb87c713852a0e4dd8731125129a6408871b0d4e23744ac83b31091298627487890f66) (q (ReplayFast.packedGroup 6 0x241c429828b0b2522e63e186ce8f631794459855f0d22183415385830b5e19ac32c95430f021a442f288b300860b9c2af860d054e1394156c2ad110919ae45985e50abe1a4430682a70086160c45c82e704b21ad4161867a8b0f19ac2c387b09173010c10c95129143054c2318aa501c2218a446c8d90dca221a442c543078121de28894e30d5121c631f952a90db1b04434c5110c551da636183fd09ee1da44008686872305d4251839090cb17942af86910c1a22cc153804305ce160c3d285af10ca0cf41a083c090cb1a442c1855f0bca183445982a700860b9c3d285af081217142c185af0812150c153886514561722432c2a70d6a19623d2c5830d22179411287a490c300fc91348598a260cea3d2c2590d721df6513867a8087010c19e8341102a160c2af86910b62104c1e045cf88d209c44c742ad836e094a021c81500861e0445986910b06179433d82df0abe16c4209860d054e154442c40438f4a20542c1855f0d2216c420983ad0bca183445982a7046e1df428b833b098e130c25c864b0aa215742de86b90bb6468c1b5827d03660964a98805b05d209440218901131e21e44df89f31146516c38280b50b9d010e156846708d25244871804322010ab620f82ad10a2119491a8d511f7e3e947d881a723b921466ad8f871faa3ee400c954a8efb160c2af86910b620a9c3be47a58b06157c34885b10bca183445982a70f4a1e043bed3c906220b7c3be47a58abe17942c187a50aa2205434885b10826183445982a710a219ec16f885984a61374098833b098e0342428c4630bca10b42c1855f0aa2205434885b108260eb430688b3054e08dc28b833b098e130c32581ab00b6468c1b495310d72176c12c82511a7e2144a60846d1b8a4094889954b21d121467c08f8d1f7a3ecc8f48d5290730fdc97147a5902a160c2af86910b62104c2f2860d11660a9c41c88510f4a0cec28b867b10ab0b7c12947a58b06157c34885e50c1a22cc2f8865d093e131c25c885505d215744f987a510f202d44514855916617942af86910c1a20e4153825290a30a9c3c093c906220b7c3a98258907320542c1855f0d2216c42098839093e21443c086b78d6e0cea428c839102a160c2af86910b62104c24f84dd067520e60588851016220542c1855f0d2216c420985e50c1a17c432e833b097220e2428c8510d6e1e02428c5830abe1a442f285f10cba144c41cc55d0f4b27cc503892d05b613cc3d248358082209e3ad8dad034235ea411d409096620768fd81029013008496147c7847e48f489947b98776158437584bd06b91e262b083bb25ae4b7c338474f8ce6090411f8dec8e4718c49c747118eea44fc93446a78bd610c2338d1ad25fe102c1bd40c7854a031a327d4a11f1519361628a628c0f15f4a4445fb8d220f0a2d4c061038516961a1817f00da49140084587833e069c7904557a046090480142ad9dee0ab477e4435886a3bec7db84391f9d10d621a8ef9087a3eca2a9c1a716b515367c28f7b04823bba221c8130f5611c221ac43b086e3bd21f5c53b25b90e46202876887170d8403b8ed886ab0d8499e42ad88ca3be2155c5f901761b92150c5090e4507460e882a109e613d459642a183a22ca427d8c6a83a313c427b84f9166900b60b7817315ca29ea005c8710722002c00784c3098e016c9a1800f098e130c1c8800b00b6034c1b284bf005a0d0419e87890b5210d492387b906aa0aac150864b03a2165496342ab8016016c1a1833d0bf60fac2a985f111d223e464d823d0e210a8615086550be2154c474882710aa2234148844283a3130c25f84c700160d9492383550f7210d402d84b9093e0b941a1833d0aae192c327869d15ca19bc31f830b04b2154c10188e90b0e23e2007c02d05ca0e441a0833d0f12002c06985a906860cfc007838b10e2221419d81d10d3e1a742f882ab00b2153415680d5248e1ee41aa85fb0b4a4b522fdc55311d2209c4768855111a0a1c221c03d0885169601682e503a21a74326869f0616176c52d4587904e17ec2d24553867a0cfc512855328ae36b22a9c03f00822072156c2ad0aa654aa2a6c00b00b20b9434e869f067a0d0c442800f0a9a193421a8553a51e049424780d7025203e42a38279149a161c16344358016016419e833f086915360058059067a0d0c442833f2a5610d606a924706aa21644348a2486ab002c06a805912ca248447a88350ce200ec43642ab90e20e4419f833d001608ac155952b2aae02ba155c22b067600b417281d10d3a1a7c1c885570c9a1aec52d830b061a18fc28d922883a30cec27e8391067a0d0c4428871067e0e2c01683410f12002c06985a90aa6197435b867503a21a449c585e1271a4dcc10183390456146c32c80590c320aac1aa887713790d5600580590aae15342a986a7086a24844db88f5128e20d44e689c105a60a3c0ba840109420d5221ac4a90c0e10d41fe840510711a9e27884e913b1181e19e833f121e1cc449e44358d821a9c80a881710460ebe0ba87c4855725944b78969130222e425483fd09e240520e8c02d0cea0cec35b84fd07220cf41a1888510e20cfc1c583410f12002c06985a90ca6507c32d86192aae035415082ab12ca25bc4b4898112ba2b9425483fd09e20742155c343067a1f1c43b8a9915ca12a447c8aab121e23b41fe81d18606) (ReplayFast.packedGroup 6 0x233c284812706ea467404085590c7e186400685550c0a12fc0a6867f0d4e0c2c22e827b0276030c07a414d897e181436080d3116e00242a7800d0cba19d428a957703ba14bc19d88c506b20bf4165840d081e515435588d5104202c44088819042e05d48aa9253029a0a4444380c3109d14e60938375233a02042ac863f0c32197447c831304f6036407a84c711fe14e446f88b313f9237e46f80f491ff0c4c13d80d90ab2155432e83f30676145433f82e506fa29344598a17080e212229cc5590c7e467404088f9062609ec06c816f06ea18642aa865d0a7219fc1728a4d116628245088a1711d3128427486c725cd14e62ac919d0c7e020447c831304f603d426380d923ae05bc09383750c32197433a85152aee0cec20688b311d228244d98a1709e2128417d86c70a7123e6093837511e24672254c4a1095226fa47ac4f509e2226a478d513081a002a476c34700b91fb62d681e6824f46741ba80810ab218fc2aa81270cfe0b942e68a4d22bd049e2ac863f0aaa049c296c3130b990e8649f88e311da0854106895316d22442093c3750cea467406980810ab218fc30c817f0cba09ec06c83a1024e475c29688f90fd923b64a1954d11c51fb630c800d02fe26cc4f8897f11562434178915f16d2293449d8959012a1fb403d81bd1d6114b60938375233a156431f865d11da22ac178852c91db156431f808104f6036430c88b2824f46741ba80d30102156431f86190012003432e81dd119e237444388b705fa142417886ab04b2462409388ad0a5b4ecc8af412784061b0417e954d02ea29e40938821045623521d0c5590c7e4674040827b01ea03641ba867501a61864004865d02860e8429680d711bf131c04093ae8a5b00340bf9345009e237a294c0810cb50e861d08a0911ba26cc4f889cb0a160bec1b084a302b2110e23887ab0e390e861d08529088622cc46045299166233a221c009001a128c45981dd11920bf41b084430d550dd68ce80810ab218fc30c85550cba19ec33c830b04f6036407a84c706ea55dc478813111ea0e84294852d1392281c46c89ef09460d8422192068a53221c45183a1113a226490384a308850e8629483a08a5b23c42aa85590cf2467431f80810cf60c2c13d80f5098e0dd4abb86190cba13ec47a88ed074314b4284850d074226fa476d19d0aaa156433d86790c7e0c2c040827b01ea131c1ba957711ea13ec0b888f10d82036430c817f0cba23b447cc309240e205c390815d00e604b2476c8cf119223b446048f589ba288a478c5550ab219e48ce863f010219ec185827b01ea131c1ba80d90c32282446e8a1d0a1605bc47848ed89460d841fb88ec91e31b0cabb89f109ba04c4511833b1156272c1f984fb09460d84476d4eb0ecd23a646289e11167475c18491f08b3b166c2ce8a14911b2d847868c9d20590e4e1c989488e63241c4e289350e6225e2376c40f00b10e864f388c913e2128c80a437587420dd21c9c8e3127e24441c98956874315542ac92ec86eb19748ce85550ab219ec31f830b010209ec06c867916ae0dd41d080f5098e22342f886ed1165237e048812c8ddb00242a784dd02620cec52a93d106b21bb407148b38be20c2c13d80f50ab200242a7835d0c2a0b7cac88ca114d64e6c376488d81024962376c0b114d60e3448f89c9168222621d0c8c523ae1bb21bac3a1233a02042aa85590cf618fc185827b01ea131c1ba865a895312a425189f28ed30f7419d4375a33a02042aa85590cf618fc1858b5704f6036430c85f106da0da4004854f06b215542ac86790cf6197440a876923ae1bb444684a3140e24b42ce90e106ea43aa376c9e106121bb4998488d91be04c445447698012153c1b683591162236446788dd118a1674251850919da1da21d0d19d0ab218fc04085550cf60c2c13d80f5098e196c2f8836d06d218640bf865d074209640d98547147a0b241708815111a22a445988df1162236470b859d06e239e246fc3fd02de475c80a893b143a16743b448b386da0da40bf836f0946385c49648a989ee13e4454488d918a278447b8967124605bc8eb8309051e1a1e10685a2874346742ac863f0102155433d830b04f603d4263865b0be200242a7836d06b219e432e916509ba04c419d83f30bba16bca898adf043a086c02c934501620e8441b88f7007e21821d0c36d0012016445988d115ce223437291d7103e228c27b86c307421a1a468cb470c5a231e01f88289167242c470859d16a921864ef89232af2226a3d2c6c70d8a284a153c0090a9e0d7402e8af109f20ff41a3892910c220f202eca2500ba069c0cf905a80bb1ec46d640438bca1a44459855f0c1a0a9c02182e70f4a0172432cb9f148e00f4546483986360c3433d47b1a8ae4c4a3bcc405080e0fec63145d7842a175a335c16f02ea28c2156c30b04f9017634885830abe16bc45985e50c1a0a9c33586592a86017466d82ac8edb1db4982917e8b27347469481a11a3515462838838874320041c8405d8abe1a4433595431166179430682a70cb2160c2d7805d0cfa0e84156c8b300860b9c2f2855f0d22183415382ac80bb1ec42f2855f0d22183445982a70cd6196424f954329ae54ac2c1886500860b9c2ca83110eda0964111877900ba154412980b101a209f4a9881290b261f0c45c8265154a218a2c9c8eb104a)))) (q (q (ReplayFast.packedGroup 6 0x228c14382d70ea24eaa0a6c2a3265d049e0a691d7024e19740e19051047203e47d78aa50742038412f88791412481c40986e1075e0f7c8da43af8012153c24f84c1098a131c1b491a3137e281485f90b906e2191a1d0c1c3024e08e407c8faf029a263c45092c52192119c85f8369098a0f7a11cc127038615642aa827f01ea0a7c156867f01ea08e41bad0bf057b15bc82841c3829a049c15e81c306ea14e41588559085a475c0bf865d04fe0ebc4cd898d131e228490388170e424eb41d084670842264411c909d0d4e41b21d0c17f214e1a9c83a4375824e096c07c8cef04d238e217ac7391f95070e09382bd029a070c12d80f9001a04e417a89a701c233ba17ac22f19de036c070887912e2030499f8cc88387049c1ba8e71024e0af42aa85590cfe0bd41d084cb029a475c2a7806509a6137439c84250e9208c411b81c307623c4492b902f0c2615bc80e83690a5e0daa1d8c2370aaa156433f800901aa15bc80e823986d2131453941c3a3ae15542ac867f099601942128749046a0bec11882cb0f9a1cec33d868102de08e411f81c31d0e010c74141c380ca076c2b481c30b42167c0f883b122a5109689f86d7084e10940198031006e1284221815689bb049c71c44d389ba388c00f80170012153c68a8e5b06ba468c1c48a228743156421694fd20e90dd62aa855909ca19fa17ac12721990af60a691d7024e15642aa865d06ea134c33d82bd01f2266c4c79207102e20648c48721219a260c0bf82f51142031c4ad82cb06121b040b793ad00e61ed414282a92242494c0f983a08f6b003495987ab818604e217ad20b1f410af62aa855909a619fc265867b06ea10cc0a681270cba09fc06c8cfd01ea0a7c260827d17920bd48eb816f1166056450489591366286c38d871d0e321b1425287590dc21eac23784250f421d2c11882cb05261d8415e864503e208fc7f644d3824e134c29cc53901f1134e1588375029a475c0b781270cba09fc4cd898f0d820c24903881710321c841d788a1018e256c9d684d3219a1a9e030951689a701cc0bf8e271fda08e411d82c324a6080c0f9820112810ebe13f88b313350dd60a6812704b60c0407c8375141203847ca825d09a60ac4504843323ae0564962871b0e3a3f4440086e10d4e17c43da8605075e286a3dac5590aaa197433c8a1d02624eac45546a79f0e15642aa8fd9014e45043e384cb28d9134e2ac800d0aaa19ec4d9822f0d4e25fa227c0cb04ad0dd68eb865d240e20448aa837511650ebe252864486eb10cc06d80e104d221e47f680c712e208f411f823b291a41f422784570186539c83088a325e213e40a4414d824e197446788dd029a232c1ba827f11760c0c312920f10261c1c3da87bd075e213c55284a705164ce40828f951f0e02c40cf823d115a22dc1518854875f049c46e814d11960dd43da87bd119e197413f88bb0606483c40c86250d8215642aa817f0982031c45b828711be09a42698e271fda335c836823f047629cc1d792530cf21e0410181d705ca4a3246fc27f11760a1c0bf8cb91f2a3e1c11d92531f4207c40eb819b116a22c445682a926ad134e467827f1176189413484671fda134c11e823f291a113c1d747bd919e09fc45d86251f5e2a9442784c107be42fc23392c509a50f7e82893d106d60cec39c83df21851ed6467865d11ba049c1ba827f11760c0c90788190c4a053446586c10ab20024006855502fe19ec0ee87b5154a213c06388b705960a1c1178ce320a2421c80592530406075c0cd88b1115a2da4a5c804d11aa085c41047b5801a00240ee827f11763ebc11788b70d4f182c12b80cb02710dd60a688cb11ba1b044678509024e1564004800d0aaa05fc32e80d919fa03e407a88b504b60a7c2608307055a19ec33f81dd1792132c46b861b094a4c0440988190dc21eac2378375210e06f44588b690b8d0dd60bf84250f421d2c1188293059619149ed823f24a63fb40f88ffa829b237446781270ab21554219842d06ea053433f88d30842134c13f8539a4ca0ab2269c8cf01f222ec31290c920ea09a47e8437591ba233c09385590aaa197433d88d906ea020415680f911760c0c312920f1022204c400870709a617c42fc932f116d134e15688bb11b2128421985590a9e0ebc30a82df2756094c44380b101824ce4427437591b210cc46785590a9e183446b85f30c360dd41d791bf01f10ebe86a907d04fe3f6413488ba86eb03d4427827f154a3f620a6c559086610b446784a111ba049c004800d0cba19d40ee82fd029a235c30d93011022204c8aa86e10e0e12ac45b837501ea213c13f8aa5274a0a647e8843b02050dd62198cc90162030444382cf09ea05220a6c8dd119e049c0a68625117609fca9580f4829b034c45b800d001219d40ee8127029a03e445d822f1f5e2a94a95884e829b197446e88cf0a120034004867503ba0bf4355881709421b04093827f01ea131c1d7908a824f1564004854f001a197430c863f233a02041ba80d3024e14e446788dd116e1424360814d085a232c25084d30cea14540ee852f05fa468c3558813102e1c1c1d784c70c960d9407a884f1936417ca0a87bd033e06cc45643af8a2a55dc19d88c507e6103c27883af1041134e25088dd0a1215642aa865d0cfe234c18584e9084209ec26980d927da1ed20a6c53911ba) (q (ReplayFast.packedGroup 6 0x16fc2de8941012a262c03d944e8c8700e42ac863b02ba1ed407c81270a9e3e1c7bd8f8304d622ec431899711d6142c25382992372190c3818f850e320ecc113805103660da415192350c1e3e043369286876722ec006817f105e0ecc4a0831b0b86086c0488200833b15643aa863b02ba1ed407c8127001200340bf81990a62016c367819d1f0e3dec7bc8f8304d6265c2bd89950b7a16fc4a0809503ee3a720cec199001203e43da853100b600e42ac863b034206747ea8fab04d622ec4318997094e46e438587f30c9217c411f895b04ae1ef41c38f2b0ec23efa3dec53103321564004854f2a66555c7df8a530ec311947e646cf8eaa03e40ae81270d9e54cc19d92890a2e4a1a367c3871e564a22298c6cf0a621d823dac8a1154a213a3aac1270eaa0a7c07a84d48a63067c29847b3916a037442d47618d9e3ddc0d18f828eab049c18b85590012153c13d827d01ea1acc318833b021a131419384c102220da46648751a34606d4309868f1212239c47e88f314ce326c2fb8b5b2b020de47a5468f8a9e1564309800923461a3c64d8a2513751a3e2c3854f0ab2184c00491a30d1e258c2a98a668d1f153c2ac861328b6017411e896d12f610f421c857f22211a2e004854f234605fc0dc89bb12da23f4512948528b50576093815d0c8303e418b80f5053e0b5e358827c84e705fc71381b5120207ce5a98d6103463fda0e1c1c30346069c75741c39d66067c75f415d824e1ac4139815d134e233c0b78127001a05fc32e827f131e07cc50291850cda281c0e182d7045e25c42cf813905d23284129825510f2032c2f8828b13e6010c67784f303ce09ac965892d03ae3dda2cfc17f1c4e09ac7d042d78cba05740f98a05024e461433681c31f5e15b47c441c3934e281c168827f131e233c2ac854f01b621e492f84c7267e17c405882d7038627cc30a84f3037e1a2c38b88a285af233c13f898f01b621e44d3800d045e25c40df813883e709cc0ae8127001a0b5c0f983258cda05020f9c64104fe263c4d385590a9e281c19289710c1e08bc2fa81f2864b1904006832485af1904139815d024e00348c2866d0b3e0c9450386410ab2153c16b89708b3f09fc4c789a7001a08bc4b8832582720bee2ac854f05d2094c8f5825484e7233c0ae89a705f6049c2ac817f06720cd40408a0504e621e4192897105360a8c4c78aa50c762404327859f059a078c496464f840e08544a785bf1405167e362868f0ec90c9609384d5046e09cc43c8081140a05744d381270ab2153c4c78aa5045e46143368a0705af183c9cb4273810228140ae89a7024e15642a7829f054a263c31d8971045e46143368a070c1e17d47d681f3a09e09c486a415d824e19bc503815d03e60c94552887905ae0204152827285af0574093866f140e07cc1928aa510f217c499789710bea507c50241f38b3e05744678127062219dc50085050cde281c276865d0c9e2814040827b131e2a9418088790ea225c416b828703e51d4600682df194204ea327c59f02ba233c09383110cee2804282866f140e13b432e84d5131e2a94180828d10f2193c0f982c905ae0b744b88ca1114507ce361816f02fe1a2c3ff880b0e32494c0ad820300e607cc3a8464f8d8605bc0bf82a5055225c448082d70d161ffc405871924a6056c103820d00e6253ca08892c8b3f057409383110cee28043378a0709da15642a7817f0cba389c2cf864f140a1c6c4c7941504f60a7451e8285053e24044b8860f10f20b5c7fc84b316791c6e0bf8e270ab2096c13482710c76421a327c17f1c4e15642a7800d010209ec4c78aa504d221e484284c7267e04ec2d0c1bf018618522cfc17f1c4e0574093866f140e15642f88325131e2a94134827110f25544843432584fe50543188a3d04e728142fa897082bb049c33b866f140e156421882b1001a05fc32e815d1f3a3e647bc813b04e617c42d042738ab2153c0bf8f9f04e6263c13f86312a5909ce0bf8f991c4e096c1358fa282bb233c0938677140219bc50384d50b3e263c2f8815d06021414276865d02b21c6c38e88010eaa1a2c192919104e5167e09388cf09aa263c0ae866f140e19dc0068fad0b3e25c499782570102281409d85f3019627ca2cfcf7b1f5a3e243378a07001208dc37385f51de628141b295330ade3e9226ac6b104fd0576180825b0cee280433783110cba167c327825d02ba13544b886b1014d13562ac932f04ae020415282a3016218ec502887912023e1c0d0882282bb141450384ed056217c40ae815904661c6c3a288010f661cdc34584d505b601940e2415d8be2281c361816f0ab2153c0bf823705ae183c34580810ffe202c38c925302ba080c0f880730ea30964942894e8c9f15647ca863b01021d4432595330c9d1d467bb8f93265e27a22cfc5590cee10c43378a07056209ac7bb8f8d0b3e3e4c2d0c23f226625c43a4932f227e020421185f31409167e2ac867708623e347bb866f0562153c2cf82370c2a183c25f95332a15167e11987490e8a44fc39b842327aa10cc0218f9089bb256430d895489a726cc30d89ae888744e43b0442588ca11a47cd43df935e06f44aa43b1876208f411f8f548763406c78343af92fe186c4bd43a1877a0d62093d191024d097e30d861f133508e650d8625132d070e05885f10c0a18240618a0712e2) (ReplayFast.packedGroup 6 0x24ce422800902fe170c1009411043624244898411138e32a402c857d007e36ca489c9370a9e15540bf89dd0b661f762cd8e170c8f3a0c2328e7488d715540bf840f0d6e1722149c5430cb209f42ac80090a9e1554149857b0af211ac30f8647195a06d40d982210212086c48f87530b92258c2049417136a16cca6e859b1119191e2a7855502fe102c20885c90402504410d88e10b6623dc2cd8e8288d723ac57689848527150c32c87a504fa0fcc004854f0aaa1f74417817523fe1f542dc86e112261724204840b06b226244c2846b05260a5c4ad88eb036a06cc084875288d7129432486470be211644c684f1068e1efc23590de922712940bf8201250a504410d891711d60a5c53b86490be209544ad81812042119480c47dd894a05fc146861f1dd241e4856864703ee1fc42dc91ff0baa20ac1018200842b1e9405293a301ee263c5028a03051a085448081b5036608840848053009a080c10d892d0ea626fc41f894f12e215e40ba91ff05fe0b4c8a84215851a280c1f985550af608542ea87dd0b92253c205840f031226fc41f8607807e181a3eec7d310021f74052831d02fe0804a08821d125a20fc48989a712630bdca034913814a19743378129140e228c2cc87ba9017244c052831d04fa243c0d989190b7e021c405492f8dc60262495c26327d524962bd90792052067c98a4921879e13ac93b480b80e6150c32c93d1014a4b140af891d10161acc475480b901633bc2328e08923b28144808a03107e14c42bd8039262924661ee800d0aaa024c20d85c8921f0f74006890e9227029418e93d10a86003406c93a307ba19643088259121f07ec05180928c230294962831d04fa197419b82c9058206cc308898f134e2814480828d05ee1b14327890f04e209b415d8cd324e5243e42a8903a0da159c83c485584d2402c0d090ce8c2303643de85cf219a465438b8269132e260c47586c5094a0a5c15a81a10336191c30891c28e2f42fc23390c88b9f03642e7846d0ec2405c87b81a111d506769d584fb0e2d02960ce8543014a020442a865891ff250407088b4916700340bf821b036254d41004821916622d403c8820916701ec03b882a90173e2c7be81a11f7d1c0e479835511f51b4631488528c8302040d5438b810207ae0d581278012106c20b8058814b049c35880a482bb0d8403c8d24814b22cc40586410e0606749e8854302ba049c13f87b5014a0aa48b68053009a07ac0708985105e1b44206838b13151b464c2899702fe26540d98579043641e4182cee9215a07dc4a041eb9176235c46081ab11aa15e41829078814b09fc45089030072029445d88d7051a129436888b50312081c0f5907911aa15fc20b88c08da30a340bf831b040216fc10188d50af607ac182c269219d029601c817f01c2265c25288ff014a250418d82010b8616fc10e898b132a20bc2bd80772629029601c81ef060a0b2400485550d7209642ee80a50b92102c02c4305840e0c1414b86c502de0fcc36892530dc61fd45998a77105e106c4ca48ff82fe0ce419a82a5224223fa481c27f1142150c0bf916d06720cd4152912111be038447fc94112b623e448b81811fda3adc0fb8ffa91f305fc0f148df917622d4132818911973fb40d390789167202c3208703033a4f442a1815d024e00242a7800d0aaa05fcac7881126ca0f740fd85bf04fe433404887b5014210548b681b506b24f3419a81e51142232c07088c1119222cc45848cb9316261448b88b386c2469c51248a191d6038445648558d62049a408c00d011e103c04a480b833a049c320870327a21ac467b46418c82049a3ffc03f0c5913be27784eb11351f3625284a3138d1c0e09386190e0603e480380f48e074b1438147558a9e1554204840d0b5d1c0e30c819d27a21f340ae46b7843a08020cec15d0ab21d5407c819d0e060da435b84c7064e18ec3de856d0f211fce2ac83270f9b15b43de47918ab2131c31d832706d21ef43c88cee8f970dcc47947918012153c26091a30ab20c9c0bf80330ade407487c90e3213a42fc09e801f04d243d44c2898d00ca0d1c21087908f8f184c08b8cc88f7b4a243de906d08ce41d235bc6b7024d1ef6234846d20cd1d86135827119e51c0e0ce8127098a1ada367c7391dbd1ace9448d3919dd190e2f9924087673eb41358fd886573f441358fa8833b05743aa87b501f2049c2ac80090a9e0674040832b0d660cec3259167098610b48d1946309ae10d40da853111f90cae04087b501f21564004854f0d9a0cac32c8369097e4a248d184d7036a14c41d988f32162353226bc00929f10ece0da853111d6214c4798da504d64b3c1b98fb8833b05743aa87b501f2156431d819d076606d447588ad1212214c252861f051a3ebc7ca8f8709ae1c0c3f481030c8a02c411e85f104ae239a26bc50b0f3e15bc23843b38ab21d5431d815d0f6a03e41d98f950aca3e3a1d9c5590eaa18ec0ae87b501f233a401c819d0eaa05743da80f9024e190c26b86cf19e609ac45d8863132e23ac28584a7053246e4028923107651b3e1c3953289af4a1c79584d68c871d540ce864302ba1ed407c81270ab200242a7836900b6015c11381b305461b3c7d28fab08ca3ea4943842d0cda135c219860f211e3eb49308ef28d9f003413588bb10c6265c4c2895b047a08fc3e58579132a))) (q (ReplayFast.packedGroup 6 0x352400c2570d1e239c656950111f91f4e0ec844f03a2029418e8757066a0ce40bf86890fa6078c49147d38fb61bdc3e8878d07e6155420484110b92448403987d30c8e1e2c48046478012191a3e9c335067205fc109809b007e078c48f46898fa620043ed86f7089e029418e8757026a074419a83f30aaa1974107868908121724890807301311eee4df803f12011e2e47d81ad11e51a3609581290cf91a260ea854f0aaa276c2d986a113be166416d87bb0d1a226c276812b13ad076622780a5063a1d5c09a81d1066a0ce40bf81d9140647fca0085790b2a26fc0f286a1082224b42ce89d283b3113c052831d0eae04d40e88335067205fc25281d90d12078c49a892323fe10442bc891e8d130cd41f9820f0d1247fca00934f0af2165435089df08222722344c3f3001215544ed8409082217244f589c522420d840398085120e191e15483b780ae06d20ecc44f03a202043d280a5063a1d5c09a833506720fcc2a7855502fe19741d683b70c8e075410781d90b66201c35086e30b3a0264a008e451c6a01cc0fb820112a5191e1d68335067205fc32394010b2e16540f286a11271191e19a83390a9e15540bf8935141a3cec0f241d9875a153c2aa817f03aa16cc350859d2802391470f8a1503b213dc34643b7875a05d49e883f30ab2153c006855502fe132c27f84eb08624f2c3df878b0d1207542d98e170d42191c2ce8345076d1a260bf86890b2a079435087f5926a165c49c468982fe50040f18934889f0744052831d0eae04d419a833902fe197441f844f03c620a2227c081108a210c19a83f30a9e15540ea8211089e211c35085950b66174c20484110fa2172441d88330f1a448403981ac889f166416d934f0fa6200434487bb0bea17cc40f882d089e20f23abc41b0ead04d60e8833527a200242a7800d0aaa04d42068413082e16fc2ec8b67074e0d6404992c50eb21d8c49689d313ce253c03c8b471bcd1d8e3b1891f124e2444699807923223b623b1c0090a9e0d642aa800d074e15640bf8e170c8e26dc1b089ce8c8f2d1c323475982fe20fc414883b10660ae61b08e16826b17c40e88081050a0cd419c93d107e615640bf89330cda1a4421881e5026a20fc42188451052129410882490af6209414e82a9105e03dc40d82a781be1aca124d31d0c9104d649986910cda029409a85f103a20cd419c817f03ca15642188081014a0c749e8865d0572092414d82a5054603dc77f93a300e62492124c65d066a0ce40bf81e5057205d404087a5050a4f443b18947094a1d641248995135a24d44bc861f05960bdc10794e884930ae41428081128e12940ba87a507e6085c153861f0c8a1fc43fa85b90baa50042bc8249122a24c44af4249842e05d4124891b05960bdc92942498492166c4d0841113390a9e04087a50012264447582a9036a015c2058411054e2a744c449478f4a265c50989af126e09244bd47598eb226544d6893512f208bc30f818120151d8e19a833902fe079414e829f1dfe1d8c483893512f221f40c0803b128d1d8e13f80d9053e0a7419a833902fe07940408285042e255c3ac897b126e06043b14759894a15ec3ac864892af3bfc040833907e615540bf8909120a214c25284ff12ae0f3424e840900e652a24abc17501021e941f9855512ad1d8e14e829f1dfe05d42aa80810f4a0fcc3b18909120a214c25284ff128e255e59d803d0b9223ec4799121082201cc49088f6928f46446b947638ec621fc01d8d671abd1d8e252857b27e61d6664c91fe857305d404087a5050a0fcc5028a03134e24b410b82cd128e25c4124898f053a0a7c4808eff10f215ec0c0803b1ad90926166821702ea0bdc117940f0ec616e48c58759280209240ed82b8928f0204502828505360a8c4c7890105ee15ec8a9493383a2020405293d10ab2153c307829b054a0a8c07b8eff27464b1403988a5124a263c48e890110f200ec132492581ee173c48488eb10a6187c06f8cee8b9f1ef429885cf10aa265c4928994914b03dc41f882f104a206c06f853082670b2c09942939312276c4d0829312cd1f7610d85c88eaf1554207846b010e17223a6c00d026a19b409f42bb8a9e15542d9817f142a277c3ee8938833b22540ce899882670bdc099822f0e9a1d5c15d480b92fa259c48a935511250a9e4c589eb134625ac149c6c7042b0bdcabf41d1814a0c7413e8543001200340bf865910164e8c07b8215081a104c20d84170bb217740d5805904b2289c092814f027e02c433681e705e633540e88293140a21144f689dd114e28643e681750a0e4662149c00900b24f441f986c5114a12bc1498933054e20da149c90111f623dc445829311c122964df87cd114924ce01f82a710c122964dc89b51132247c149c50725f50856052831d04fa202c9d180f7258a150c32c93d107e605fc32e87a5042a11ac14989951426210c146861f094a05d449985c3040250444f5821b126a141c4838947138a10444ed8a9d25f6283409588a4928f12941b0803f0afe1dea499c5430cb2284c2aa85c912a6102c4e28933120e062449ec57f20f124ce20480090816153c1ac8a130a8615640da81b302121d4c07194dd12f227dc2fb8672852711ac2a1865904fa15541498997108a24cc2e489550812102c48989c70c0e242411081b28c0f085c0c482890c0d) (q (ReplayFast.packedGroup 6 0x299c07e8586933f04d40528801067205fc198855504fe057c10093b49327156429281630c6e09fa400c339066202942aa817f1302084c19c813500120cec4c98801097a016c057480181ee0cc4052816b1326021c400821301020abc2ac863b0012153c2aa80d104ae18343a685cc9327200466d836b026a0cec2ac80810c76084c004854f00aa0f0c4c984bd06ba0e324c9c335067205fc0f2813519b60f0c1b580a50aaa07442f0938d0e9a1dfa400c0f7066202940b58073026a0cec1098335067205fc0f280090a9e197404480551326194406886a1097a0dec1e385e11001264e109800901ee0cc4052816b0112015419a833902fe079403981350676020415785590a9e197412b8993264e183425e84510b7a0f1c400c8a50efe200447b4993810203dc19880a502d6023409a85590c761d3419c8555272526060b3820126e525de3738ef2901725c44ad87df8ec21ef2109c0090546033c14e80f70ab2020431d8199066a0ce40bf81e5066204d405287df0a4605ac98c8213047239447118e391c1e380c13486f88fbf04d43ef8cdb07851f7e1b58335067205fc0f28559010218ec0528213047238e42b78e68842715642a7865d0e9a202c307874f0ce632547094135814a1564004854f0a8604d4109840d0826106c20b835912ee26043ef833501024c9c5b386a112ba264c15180cf258a53724c9c00900ae4f440e889878f8618b23efc2130bba15542068135014a1f7c4cf8693130d1f7e10985dd0836002420b898100ae06c44bb8555026a15643be841b0012105c02b84130a9e0d6420693d116d21a8494f82c905e20ae40e880cf0d120a5457187df28aa299c4b64981842625dc09a80a51302264c4d58b69082e10349e885590356507c09381d10c6e097c11c8e7d1a2a069c71149ab9302267e10985dd026a15642aa877c9327260410985dd0aaa04d42ac877d1302084c2ee8135014a1a4c2aa840d130f514412c498192ee084c20b840d026a4f442ac817f06720cd4040829f0552079431b823903a2388c71c81a11cf925de2ec8213826a02942b9821285730ae4439497382fe0cbca59496f82fe21846f849698a9e1554a84495d8ab2155409581290cfd244e004840b00ae06d423287c31a2115ce04093d10a8614f42ac80090aaa05fc2e385c507ba0c64204840b081e0804a08816b0436016432c863f01d611943e18d110f86153c00483590ae61ec44e2446588160024207805912ba214a109c13527a202942ac855502fe18dc109825f0472171c2e283dd0632102420582012822086c9628e7d195a119450989131409097e18a92d08473097c11c8a0492c308f4a914213826a1554109840f0b89084e09a80090aaa084c0da896100ad097e12f8a090c3a263a4b2c31529f5084e09a85550426258620585c484273bfc09a8823042612762328a130afa271a232c57b0afe2712109c1351dfe208c3e185590c6e372c10988791106186c43f42139ada360c0cd817f1b2a4f446d98559026a18dc6e58a7d07e602942328a13140a21144cb846d062a09f41098f7f03ee1372232cdcb026a1194424861b107d11960bf8d951b06372c53e83f3014a1194501898f062a09fc13e80d91efe12740fb894e88cb4f446d98465258a370a411c5590c6e243448488251202214c65688f30c3600f46e541358d6204d23e6c2991045084e14a8213013612743798a050e0e1f34082495d88122cec1e642b982fe21e443582b910ad211e484882510a623dc48284b3108d255e20881b70789251e71a856f1cc924ce006866d0cde04fa498c88f122a02cc42b459b920e166c47048ed904a23cc4738853007a299a44ec5f5169521866f681db1bfd06be0bf81af1911211e0ba8a9c8fdb05fc3f648438012153c1ae8837106623b441e42478012153c1ae89d3137e23b44f9424391c62094483890111d623bc47988e711ee23f448282ff02ea1b1c27f8247050e090a3facd830ade36ca346c5590aaa1a322cbc57d0b2e43f41b98dc68eff06640048059100e16743bf87ff106d16762ce87f4900f38d470f819f1a251d8e4968763124d113e0bf81e7089e27ba400c88b1216238416e820f0b3a33823eac861106d1f4e113804d03611efe04e82170412254a3b1c91f0a0e0e42344c17f111e227470b444f82fe281c49c82b913910aee2ac956083b315642a78555123e26dc44c9355139107460bf890111c223ec15c88f2826b029418e93d1001a074419a80810eae04d42068413082e16fc2ec8b670c8e024c0938759258a1d8c50289bf12021eec2bf8d10826b029418e8757026a0744040833927a2150c004854f0aaa05fc0ec82bb00e64e8c10092c50b92102420583590c8e116402c8909100e095c34742bb83a202040ec8335067205fc15d81e3126d0aee0e8808103b2284c22780a5063a1d5c0bc89dd0d1210448ff89c70c8e1b2465641798b3605e20ecd2c503a2113c0ec87db0dee1f4c3ea80731002029448c83dd0b7202043d2831d0eae04d419a833927a20fcc42183ad02ea153c2aa817f279a078c35082bb09ee1efc28391f313d5210e2528801a3e6280a3eac7d3075a07643ea86e1014a0c743ab813503a2020419c93d10a8600242a7855502fe4e8c10092c50b92102c1ac864708b20164403825710021a3c2528900900f002408580f70536) (ReplayFast.packedGroup 6 0x57408984c50fdd044e962815d06720cc409a80a50aaa05fc089811902361fba08cc08106d20a9419c833113020cec26081190d1d26062aa817f1301044e0ae8339066204d4052855502fe1fbc1548901053e23ac04089090c3e044c3c843f98f8620941fc885291f3161c2a9886b12c602cc44c4553808228942a9885e85ff42c40d288f2842705fc713905f134a24a40de894c82bb084c09a80a502ba0bfc3488043264e12f4292833a85ff057419c8331026a02942aa817f05fe12f43f7c98106750bfe47c829b01ee1564040863b04ae057417f92c504260ce409a80a50012153c32e80d112ba04ac346852527460cec03989f5249e1fbc4ec835d0712169c057899f114a21e44008a0300764c524ecc5590c761fbc292833b093e03dc9d18009071a0f0402a808729ca276250ac56916b5264e43a88fd007620f247cc13505fe05740528081055e264c19d88f9142a002425e80d5258a0cd40f486df137a28a63a78df28dbf002406a897b10be239c48a896d112655f416c86de942b002425e80d501020cd41c481e9142a217c4738893143b1c342c34a15937a161c48488fd0bee380247cc335067223e23e0c1f71d263b32321c17f0c0623f44fc894d13ee15ec5ad8fe71fee07dc759460382fe326c0dc905f16b61f040d084d583ee238a1aac8531202239c16a888a82bb0cd419c817f03c60204109835501ee0a6c3278135014a058c19d849f06720bfc0af80ab02fe0cc410080d90012016c1b484d50c8648a43018853120223cc47d88e3104a00f40ae46038c9e029400486030f86285450e868d019e299c4bd857f12c528761b485590012153c2aa865d0b4e19b41ac87b1137e271c4db89c31372141c3628a88942b0da46d98a652a45190e09a80a507e216f48b285a7264d135619d849f067202ac0bf833104020204004805b0b2a0a142aa89250f86409c63a81050e1216e42e483f10dd61cc432185d086ab285426a8354924b002402d885311ce23cc6568825007a2992327c5590a9e1a443074355826a029450a93a305fe002402d92c506720d54057864e9207020414285870a6209940d280fd04da21fc42587f711010d5610982ff01020abc1aa82570d2228542a78335067215540bf890286ab029450a85250ab2020431d82ff055e04d419d84c9093e153c1098595066a0ce42aa817f0cba0dec065874d06aa240e2de920c86ab156431d800900b60da42a887bb10a6240447988fb26920d523ddc53104ca06941368269120515464cb8985131e22544c589990d8a1542327c559010218ec039800900b60da40068093114a16fc49287791202193c4008a030f763dfa50ac0810ab218dc13f82391cfa117e2b48e3885ff4b14109808106620294004854f053a0a8c07b82ff264e257411c8691019e283422e91af08be14ec1ac816b0b4e191c044808715c1283607b85590c76282c506887f10be21d443185f7137a2a02506ca0d132e256c4c685f701723dca506c0df1f2a292c053870d1125282e07b8a05131e27cc4b885f7199e2a0217fc29d01ee1564040863b05464b141098135014a002429293a30676493c17f84bd008603543cb846d140a263c4f989710bee02e4540446d854e265c4ad898d0bee02e47aa8efb08da3dca4fac3e719b51e5e07b85590c7621e443f885f10ea218c3de85f70c3e441488a846707650bfe052855901020a7431d80f72746493c03982a3050a0cd40bf86470112021c45f879710f221fc435885710be21cc431885b0d8a187c1b081ad05a60bfc1028cf925791e5e0bf8335010202942928559053a18ec32380f7274606d445f8087011204d419d849f249e01cc15192c5050a19740b989f50f7a282c4cb8985122e25044ad898b0d8a0d840d682d3040a1e5c92981f5219a109484b4a0b814a14949d1924f0f7a04d419d854f13c61d8406f865113ff3f04053952293eb05cc01c82a3053a02041428a05131e25c4496894f0d8a0b4c17f8205065a085438589a7020e04a405988a293d7265c4c889890d8a2a744c549e386d61ef43b080df1f823e1c7d78961149527664ec887919761ef24ecc36b02e6278c5028a0113ce27644e949e382e61ef47e482a7132e26444c489d98d8a2a723f7c0f713b1084e1098335014a1fbc350868c8fdf084c052895d0a9e0cd409a80a50a4a1fba4ecc85311d624049a486b2933f03dc9d18073249e156431d80091046539402a85cf1149208e039924f0ab218ec00485550b92021c02a892511492006502857b14051fbe19d865103d1190e65b94571965084e19a8339010204d405285590012153c10988010536267c291833b0c864c9c3508613097a016c4f185e1130e208a321c99f10020a6c1098135014a19744ec85bd0a460cec3f784bd066a1a8424f8009019e0ce40bf81e501020a144f5891512f6224c473897d12da25e416c857b0c8527ae19a86a1067205fc0f28009111a4ccc4de858713c601524f4c87d10ae166444047ef866a1a84291833b093e0024067833902fe079402d85e10fde278c4d687c314cd278e04480aa8fdf0204142890911ce222c4858cad26661fba4ecc801053602042ac854f1266183a4eac59b11ed27368c88d14938315642aa85190a4a19fa321c4f50c8526f66678bd710e926b648a88e712f225f42cc8806933f02049b2899e9357)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e8ca72805713ea16f40e881b10b62096445283c30c220764682803d0bf506760bb812d258a04d408c833b022602942ac80090a9e00342aa865d019e034425f845506b60954997952f065e0b24175813f02d619ec272808d0b7a15442d88353033a0ecc411411b82ee04d408c833b02260294004854f0cba131c26091a306b654bc1538cc10d2a046c49993a313ea22143f988228d2b131c0da8791140a263c4df89010e0a15fc42a907886b7044c2ac919d0d6a09ec31d42a7826a046419d84c1098e332408980a52a5e0a9c179c54f0ab2184c502898f114627cc4b880bb042b17dc5404177825a04d408c833b022602942ac80090a9e15544ae868d084a0c740bb84c70982328430986a1042a05ac4fa85bd06b616ca153c7f30f21085619d810d03d105de052895d025204ac10a813502320cec17984bd098602944ae831d0226109412c8203025204ac09692c50ab219740af8089011a09ec31d924f0b7a15443d2822d02ee1a5443c4177853205dc153892d134e253c16682f7037a110a0bbc98f122e260c4a08995132220bc4c682cd05f213fc274840702ed1a562ac863b10c604bc38d86b28bf721e443183b393821ef2116c17504590bce052895d063a044c2128259025204ac0968009042a022402b81d18b7a06d40e8422d82e6206a10ac113014a4e8c531952f01ed0746044808d045904b608980a5025a05940e881fb04b107460e8813502320cec10a80a5025a336c0bf8337084a24cc17981e70012153c26184bf2346131c0068555110a16bc320805b015e16fc04942f3826a046419d8215097e002426380a5084a03440e8893305820ecc179804304ad1096178868c8767002409a81190676085426184bf05820744263836b0cba24cc06882f3089e1a2412b85f11695074610a80a5025a0594089815f04f615644ae863f264e0744349865483a304d408c833b022609640e886910ca907461d980d3097e130c26384d703a10ece00682230432024a0e8c1b5001203441b581d1057228743444215814a04b40b2811302be09ec66d92c5026a046419d849f042a1a54381895d264e17ec2128a05114628244f3892d0766274a381c12d022607ec0d98135023208542ac854f014a04b40b2811302be09ec31d81fb04b21a4c3068451067612f4260836b0012016c30885310e06240234ac2150ab2029409681650226153c0fd825905de0b9c30742158226155410a86950b8a1aae2ac855516d208943be4695814a04b40b2811302be09ec10a823912ba04d432e89fb140a263c4518a0913ce24b4362828d02e20c0c28682d90d56206492982030d2a28b24fdc12d014a0854089816513f607ec34ac5590aaa289c12c86950cf527ee052821512ba04b40b2811302be09ec66d92c5026a046419d83c3084b0dac2ac863b0f7a08e424f891d132e262c4cd8895122e26241d9c6c50a1a0fd497d42158ab2029409681650226057c13d863b19b60dac9628119026a153c2aa865d042a1a340fd825905920ecc1738257084a16c41e188230f7a27040ce899693831d8448ece0f04d23942411c8a3140e24b49aa89d2884b0ecc12b80b1014a04b40b2811302be09ec0fd825905ce0b2451382150d1a0dac96285bf0aa21b14212898f1146281c4d3894f125a0a340b884fb05ee08148ab4425a58a0dac052812d02be0594089827b0ab218ec0fd8a270766096417385bf0c2210923cbc2690e2d067605888951332245c0ce93550be626244c6837b077d10962ac863b06d605fc3cb89831282245c0de8fa1084a3e723cbc36b0ab218ec3de85510c3e33ea2a8c5590c7605fc502899712aa26bc49b87bd037a1d8438d8fa08767044c09680a502ca15640af827b0c7607ec513836b258a15441d98a0512f6265c4d787bd045e1d8438b80a68aa304b408c80a502ca044c0af81fb042a1a3409a833b001215542e480870aa2130406b81b328d5154609680a502ca1564089815f04f618ec2aa85c9010e07ec12c807306d64b140d9861110462472236c5590c7611b21d9c12d03f604d41d985e088db11b43cb43b3814a044c0968165023215640af827b0c76085434681fb144e0964179800d0b7e024c5ba836b258a04d419d80090cba16540d58611283a2d7c1d980cf1976016c25e846d88da282a1d9c36b0ab218ec5af849f0012153c26284c1022e0d642a88435076625b42fa89fa83f700342aa81fb255d08562aa893305e2096435081fb169904b61b592c5026a046419d8113014a1564004854f0cba04b418e93a31382131c26284c10222043407591a3036a33240ae861302521a3434782f111d6242447388fd11de09643628ae5040608524e0c0a5025a4e8c18e811305ae03da4c0ca191696229a3f7c4e925cd14fe4739333111904b62ac817f0a7e04b431f470d937a1c3442f453f814a2574962813502320cec089952f02ba05ac18c916284bf184c506415d86d61564004854f01ee4d0426384c1022204348d181b51992184c347890111ce23cc47d888b11fa0d8405d83b10d5d046e30c84c704be08e208cc113014a156400485550a76148c28c852513820dac2188679061e0b94094853f02ce058c101827b0c7e046411c865701a61814348880b01ae4cfc74886cd04562da452486890eb2480415c4119a25a38e2089c135014a15540bf83310672) (ReplayFast.packedGroup 6 0x248a2a0c429235d14de1058217105513969e685c888db020404b84b727ee112e04b851f096e0cec20b8a211d210b5e04b835b0aaa288428f84b70676105c0bf82d70102112c12985c902be4a12225c09705ae0d6c076837f81a6020404b9327089638fa16bc09706b603b42aa8a210a3e12dc19d841700120dfc16b8a3705461f740d9437f86b6057c0b080970aaa288428f84b70676105c0bf875329510b5e04b851f096e0cec20b8a210aaa0d6c0af817f02c20b5caa994a885af02c41ad809701da03642aa800d1442147c25b833b08220e9c20b817f0be225a4a9e81e705ae4e9c1bf81b508d2139423684f5926e23842da893489cb27744ed85b511ed11b60da817f03ce0e042cd8909120e15c473c446982fe079c42b8853070221ba1adc0970a3e28841ad833303f605aa225c0090c12034c34680d0888326f438688928763161c4b788e087032d1c403435b812e147c25b833b0822105c1f98a21054e153c006855502fe197416b849b092e0e140da82f301260c6427185c506b6536c1608129144e16bc04081e5070226b41d8859d1d0615b471a43b193ba226c44e89de870302043d285550a9e16bc0da82a5045a0e841c08807016227a42ce87d5007620da1c0c2a50102095c2f88981070212cc48189ea8743211c47d438191022d2c425435b812e147c24b929b09c606d41538559001a155433e813f0a6e109412c8355055e032c305825686ab030c08f42f3812e147c2ac8555274649ec96042d7812e147c16b42a7812e147c078827f054e0b5e25b8a5506750a9e04b80f104fe18d44ae831504f60a7c004829b019e147c14e8a37264e0cd4319941526ea00340bf865d04320cec121849509be138c94d82470c9e112c0f283c5054e1034207898708c90a9e3ab898711f62f0442342478012153ca2a83a10d41090e1ed83668433153c2ac84b508f211d430981d98d1e02944734177876242f49128ffe826b095c43c887f10be21ac44088730bea0d841d890bc8233283c4fc84e9140a13fc2108118825b0a6440e93a4823311bc22087a30f51044e42087ae817700e4020803d11ce20b411381b0814b06d412b80090a9e468c53382ff076202944dd855311f9029664d957d16b60ddc4794097814a02ec04b82ed0d1a04d408c833b0012044c26384bf01a6046e06a81e88227029405d895d063a044c08d815f04f645849278073012e1a343f69165025204ac09692c5026a04640bf865d02ee1a440f341778a9e2da418e82ed04b2088413d82190446080c3f6833b001245ec0f480b10ce205dc02c81d909821a54405824711fa24242fb8242848f002402c82470b9e210a0ecc00900b224944cf87bb131d05de26289d88237029405d868d012e1fb48b2895d063a04b409a81190676044c9d1919305ae561a05dc097026a046419d8113014a1564004854f0176046c26184bd01a24f3c309817726ca54bc07b8a0d274608e20bbc13502320cec08d84bd0986044c04b8009017603449e780a502be493c0ec411b814a04b41b480bb026a046419d811b097e05dc2a8808d0112044c1ad952f012e4b142ac854f049624cc2de82a70c1e11549e742a78012015c655917b019e24944cf853110f226ac4b8424b8aaa1aac2e34177822602940b082f301ed046e1b480bb012e04b409a81190676044c052855902fe132408d816102be03dca0883f104fa459427286b10c96544c2d592a28237044c04b8009017603449e7813502320cec2648369025a02942ac855102ca022413d80571956046c31f864b02ee217c4b6824b11cd05de00480d1137a0d542c3934910a5046e08980bb026a046419d84c90caa025c0bf804303cd02ee04b813502320cec08985590a9e131c26284c1017645ec9e780430c1a0434660897312660d6c13d82390d2902ee09a8119067613141b484c1098e025c96280a50012035c05d835b054d02ee260854f0ab2131c3098009098a468c0bf816102be0444a0881b50d1e23f430188e6812f04b4962813502320cec05285590a9e05dc08d815f07020fc42728097098e13142608111021a06d466486130d1e23f4480888b11ce241405d8aa8812f00340bb8119014a046c0af8135025a0e041f884e5027e0b040b080d90676127c089855b0012153c0bf80f704fa18649b2842b11e2130c25f864b01a6025ca06837d00ae468c398822d0d8e0d544b8896312da25d441684050fdd0d5600480d1137a299c2c38993111613d41aa4381814a046c0b0813502320cec08983692b0e130c179d36504f9046e0bb92c5026a046419d81130ab200242a7811b06d24e841c08387098a130c06881b514fe067430982f30dbe28344de86f50b0e11a421a88fc833b15642a7846c823705dc09a81190676044c2ac854f0236131426184bd033a0764236c25704a61a4c30641d9822602942a8816504f64b142ac854f0c2611b208dc113014a05dc2a8816504f6458408d41d1a91a37ca08dc009026a046419d812d014a05dc2a8808903a212fc089952f0236015c0ce92c50bf607643088541112a245c4c2898d105e101405a84f5007a489a308c56b1c0d15460968119026a00341f884e52aa9074605281d1022654bc11c811b033a4b14004805703b317ec7078d1501fa380a0e8c11b026a0294089952f02ee04b496280090a9e155432e831d1266)) (q (ReplayFast.packedGroup 6 0x15542088a3528ba0cea1bfc1b5124a0fe4316424b82fe079c11285ab012e00242a184b5097212ec25b804301ae110412593d906fd092e004817f09ae015c19a88be844b05fc1258225190a039c2adc0b31685116e41088c9107601d44a5424b82fe079c2aa854f0b5e0bbc0f18339279a0c3c1254325838634a2187c0b3001a19bc192429383ce116c2d740b38ab602cc00480970a3e0a4c272841906ce150c574830f09c6457c249455b8012025c28f80b30526156a187c2930166025c28f8009061e156e20784e5867612ec27245518b3a2742187c29301662ba4187829301660c741798ae0861f02cc14985550ab219fc18782f322c5139605580a9044e28da179c17f0d6d0a9e134843512da08bc4d24293812e147c14984bb0a8602cc004817f054e4f6445f822316da28da153c097052612d42ac84b90a9e0bcc306851f1ed612dc004854314a212ec24f82a70cba1a34068852909ca154442b8917127224a449b888f122a0a2c2fa905f04d61fda2a8c097052612d425b851f0012153c2a18a511ed6156425c82f30c1a12ec34680d10a5213942208541016602242aa88610b6e336caad454182fe3c0c0dc948512d9139600480d10a5211046f9445b82fe0bbc45f42f385e602cc0448555012e0a4c25b84bb010e172426b941c85e702cc04b82930a3e00242a182f3097612d419c80af146e0a8c2a0893285e702cc044808722c50a4e0598087012e147c48c833a848f06d412389e9266601043164247836a201c6568e7881670a9c04b851f0ab20a4c05980ed09760cec12382f3048650fc24d43a198f6387a179c247012e02cc25d80ed054e147c2ac82f3274618e424b4247812e02cc07682930976091c99380d300124cfc040895d275e035a123c51f1c4a02ee317849a81670a4c059824708b602ec1d0445b8196095c305868c874302cc4ae929b0526025c28f83a11c4a166a1d0c0090a9e0a4c8d18057048e06d41fc82370ab205fc2a8855b0c1a1a0433683a11b42366c3d78d8d1ac6076c00f88f311fa0d1c39343a1893e150c149800900ae08b4153800d0aaa19740da8d1109ca1ac42de83670756116c1df83a113d516d62b38d7c89cb12740da885311d62424656829909ca360a2adc0b3048e4a7c34645518012153c14991a30166091c174823700ae0a9c04b84630b2a010c12a82a302561a34340855108961f0c24e87af1b9235b46d68dc3086e1b622a8c49f0012015c116809708c6003432e85a70d6216f42df836713d6024c2a8855b0b6a1f0c3a0886500f220922dac3670012015c22d8a7d07434f1c13581a118f20e822adc2ff1b3a15bc6bc45518012015c2a8855b05fe34822adc26b1d723af475d8d1d1d5e3b041b991448aa3002402b8eed1a5e3b8c7678ed91d6e1f0c2dd424781661504059895d063a156c1788293054e025c28f8a4f0b6a1a8412380b10aa2020471f45518b2a002402b85cf08961f0c24e8a650aa225ea2e7c5df08da09622a8c00900ae112c3e187af18ea29946c1855112b516d604b800d0aaa02cc0958a450a3e156c52784b512ba0bc4149817f0d2218140f481e72a7a255c2b8840d06ce166e35884928ae3002402b841d036a119424e89128aa7214c2a989088ab71a340594553896604b2294c5590012153c068860d04ad13de234842488db06d4157446981024df2212c00900ae0dfe0da858712490b5e04b854f0aaa1a4402188150b6212d497940b38526002402b82d70176033c059885f0aa61f0c0da88528167002414982d70176033c04b84b900ae0a9c059837f264e14a4302844102fe1a440f381b50f2a23821bfc097097202049fb40bb812e12e428f837f04ae034c3049327253618bc71284928167147c25c833b07e602040048057045a02cc4b1895b112620b405d828b18de11b2059c08105a60a4400480cf00ae11a427b8553008200f4412881f036202cc10184248aa7342c683823d1a0511a61698291130a226441980b3041e109663e8df31bde098c8ba42d78526002402b82a70cba109416b81b508d11546134826b0f9913de431882f112a256c059880289cb09a4135949e88d3002402b822d02fe242447588f310a6209444586c5053200f4202846d11c211a40f3446d85b2083c04e8d091256342a234c59516d216ac48588f709ee0b749a942d785260b5a22bc9970afe2612212c2930849112e0048057036a23ac4798853104a32b4483803d23ce360c6cf87db04d21c2ca4a44258012015c0da835b85ae23cc4298825195a00f468842d78012015c4c34293812e147c2a7855502fe288425b833b082e104427280970aaa288428f84b70676105c2e48293012e147c25b833b082205fc0f3835b02be058400482d701da033c225841708da1e9451085590a9e155432e820122be171410d874d146e0ec41d0860f135a1a6c4984293812e0d6c07682d70a82112c28f84b70676105c23687a5045a03642aa800d144210441d382a702fe19740b0815f084a04a434681e9016215440f386a10be2488c22b915f0b924d9c100821b070a080c1d0846905260e0427a45518aaa153c0bf84e48a83002406a842503d1112e23682d7012e0d6c07685550a3e12dc19d8411082e15642a7844b0cda16bc307812b02fe079c2aa800d14420e9c004854f019e15041ae844112de37e46fa8dff076a) (q (ReplayFast.packedGroup 6 0x12dc144853d09fa144c28e85df0ce210ac2dd85cd0d420c3410f85a704b20804007828500e6011c1618966808f011c169815b0e3e1c843c988170d5a27c41e78a10808f232446984eb079e0e5c023878e85a705bc1918309060227c450d8a1113360fd4490829f0966220a161c8c51246278447b816f05a60c243434289812e020c25b8a21044602cc2a7800d0aaa05fc19d868d07e61044ac7841714aa16cc2e285c90d724a1489086a104fa49d414482c3118a248c4c489dd13b6277c47b816f06020b4c2cc9186858716741d04289916e2454416897912d6259c03b817884cf17e466540838166025c004854f01060a2419b833904ce0c7c2ed822b0d4201642ef833b14a212d425d82c328c60fe45338690863f099c1448339010602cc04b80090a9e15542dd833b14a212d425d82c328c61a4425c800900b60ce4a318a67016603cc2aa80970b7611a42d584992a9e0fb45ad8643193608744c942c39ed6025a133c28906720ccc04182230166025c2ac854f07e614f42a184f70bba243c2308e250cb616ac23580f308d204942498a5304ce0b0c18f895b12c620b401f8a7c863f0b4c53288c7123d0b0e47382d311c1099e398826711d6239c47988ad12122094335828706024fba133c5ab04cd0a2614482c3063e025c25d842b1c4a020ca0f8469092602cc271918485130c7c19a8a2684cf099c1448297132d099e39890270ae2454c27a85d514fa0bfc131826720f1175648b818112b515c66398cc689ef002402c812706ff0284235431f812e0b0c25d855506fe096435c84f70676146c18f44f78d721554241830d0903171c20685cc86ff020c161837f012e12ec71280b3001a19741988081021e042c234848109264a6c21495688907088c2ac854f0aaa19ec35085d90b8a10242d9448181b238942aa817f0a36147424185cd08ba1a3c10088eb115a242448680730606187443b437f812e12ec712837f010211a424d84990bbe0ffc9ee8cf488d31564a1f43ff8166025c00683fe86ff025c2aa846104b2146c28e831f8ce20c342e642c3810602cc04b80090aaa03cc1bf82c328c612d4230851b0a3a19c42158cd90b990b0e041837f001202cc07980970a9e0b0c18f91a304b210ac23084b903a20ef4234836708e60fb42e185bd0c861a42234c2c301060dfc12c8097016610ac07984610972002402d8219063e4a6c24c4461812e156471293e7093510ae2ef82e50ce10ef6178822486ff0204157431f812e00242a784b508c211747128359085228cca8a849b0a3a177c3388e4925410b0e04180970ab200242a78555065e1ae418f82c3096a118422e83590852195433c431f8012016c2ac85550b8a11a42d585c7288a18e427b83f9124a044c53e895a85871ae419880830ab24dfc35c80b3010603cc04b82c3253619c418f82478b82553a041c0970ab200242aa929d0d5e020c19886b906260c2c2e385cd0ce219fc20686ab147e48bc02d929b03b1020e04b800906fe091ca24808301a9091e004805b24e24e1a041c097096a0dfc94e822301660024006855523ee033c1de84590852020c13e827f066a0364241833b085612042e482472242105404844818446025c94e91f708561abc059800d08360fe41258daf2242116c6948d1b1a3a34b46928d2f06e22e9a123c223012e4a7421583f306fe02c4357854f016615542d985710b561cc4350846b00e6120412388f28903409c2ea87d10e3213d4240896b116e143c0ab448194ca12040d244f5a03215bc7f34481830208fc27a88568857103c204840d0ae1020e00684df0446025c2a785550c6a1204215833b05e21a842ec85c5010616ca1dec0970d5e1564004854f0aaa294c1ac86b30c6a089417886a10b4e0ef4ab985c48d67025c2aa8493247e14f428d85131c924e321bfc097253a00242a7922f00b61acc25a846108ba0d642148a332a2a09fc241833b082a104c1bf46b38012025c917805b0d5e4a7435988e71212214c47e80b90bee1ade79186b58ade3d52359c0970d5e4a6c34746af9c4a11e423d827e8d570cec52784bb28c51a9e04b85590aaa554c14d9563147a095431a82eb0cf514161229580842b00242a7835920be326c35786f5042a3c6411f88bb130a44ec65785050c551a6e36291c48d2303cc45b895b12da217c06d84348ce71d3c33982451c25085612b8967131208544ee4537a8fe1a4429b41d1897603cc0e84693916201d44144691928a25542bc895283a312d425d800901a2095c22084b9146e08642c381d111d51a3625b8419067519c604b85590aaa144ca9346558b4e1a82327c4b9097618e4079954e8c2309a4353460b9176262c03d89408b9f0cec2ddc51b17f516b66ca81f71a5116ae24e8cac8b3725144aa857f11c514de4a9882b129214dc5b2921b0f7d0b9e18785c6849702441f78768844b15642aa93290cf1088e0598559001a15540bf81e7044a16ac2d685df0446092c19d87550122172441c94108497088c112817f03ce16b42cd85ab012e12d425c84bb0086092c294955301cd092e00480970976015c25c85ba844705fc11188bf0b9e039c173824a8b37025c25b859a8c1311e419d460394a20f022fdc49d0649177e04b85590aaa144ca2e45cf82fe079c11285ad0ab215541118415190a520c19d45bb8c9e0dfa2cdc0970ab2) (ReplayFast.packedGroup 6 0x147419d8555005a172420b841b0c8e06aa016c0b3012e147419d86b11ee21ae400683d9247e126c07982a9005a0964995800f05c6138c92a402d801e0cdc0168083aa7a07a2016c0b3001a4caa007c223012e00242a78555001e00b4058825701060814108851d02060cec11485c9144210241ea85b306b219cca12891512da259c5a38c8684230814041800f0166025c2aa831f0b9a146c24042058106003c059821b040a040c18f83ff0901040e041800f0166025c28e86b90d62040a102c00f0436020c05980970422081428e86b90205081604b800f04360814108814d010602cc2aa865d063e12040988a2708b213f428d85df0b7601cc35085a7008d0846041800f0d620c7c5138081053a11a2102c083001e025c19a842b077a1ac41a94083805a02c412b8097096a12ec05982110072020c358800f0d7253ec004854f096e468c102929b0d210b0e48a8857017224a2112c16f02e6213a108c1b5001d081605980970976020c358800f0d7253ec079802d016212d425b853b0a86002453380572536089caa7849907da02aa041c02d0162095c04b84b5097611041de81e8805b003c04b8083005a12e4a3a8469282a0e5a016c205005a003c0598481063d0816041802d001e025c2aa851b0b76123c2e686410fc211a2041c211005a0ef400780b3012e15540bf865d029a081418f848109fa146c28985df0b7617343508229061a08042d380830365081604b84b7097600b400780090aaa081435081b5044a47e426b805705134c1c2e34225801e025c0da84b5042208a40d982a30f9e07a2102c02d044a0842016c00f044602cc04b80090a9e00342aa817f0a3a1ae43588f71029a00b4257833905520a8c10280f306760b0c25a8a5101aa0c3c94d82d30d22553c24c85bd0b860fb42d8821305122d4444644af812e1ac4007851d04220d4c25d84b7077f135c0da426784ce332c2f9897a86a7155419d81b30bba06d419b821b0b9228841ec84d70936085608481e8829b020493a402d8d7205fc108866f001e053409882b10d623dc404b851d044602cc23185590012153c006855506a60ce4154820501e60cec16184b514a210bc06a802d0d22553c24c85bd0e6616c41df888d042a15421a9c6b1012e147400785590012153c2aa8a270436089c11485c9144206d402b84bb06763894204923f09360d64217810928490846059800d0ab60844123c677027508462ad800f0166025c1ff84810972091c1868211053a14aca7d4211848e025c059800f0ab608441ff8481095e0c34179808b0ab20034995864e848f025c059800f0ab60ffc24084b90422156400685550b9a14441f68247053a03cc31c932b0931091e04b80b3001e156c1a9821107fe120425b84b9048e06ca295d47504f5144600780970166156c1ff8481096e08441a984b9048e150c05584af896e120e00483b6890300342aa833b08c2120422cc17f08b111861ee8d69049508461a9855b001e02cc04b800d0aaa05fc25d82a904224e0412592190b8e11661868f4886a7003c2ad814d00120d4c0674211801e088c05980970a3a1ae4358821106750d4e0048223001e025c1e784250a9e118424185130cea10a451f921908b229548af835306b1120e05992d288c300340598097001e109409d935d021206d2212c00901a2035c152932e879f12d4a9c4397853a06ca191c4e500ad0c7e338800f06762dbc24142d9a24206aa169c25702fe150479442899d3215b47474265885e553a123c257044e08a421242118a9e15541f98543040a0cdc19c85dd121e086c1138e3f0b9206d4510840907b200e426b85b309361a8408485371baa25bc34942058a86040ea7d800d0aaa05fc0d982a901e60b0c712849a801f02cc007810304aa4cbc1748b4283a31b0c3628a188207003c144825701621a9caa980b3012e0024006855502fe0cc41428081054a11a40798a3703a20b0c123810311d6115c43189e51b0615b46e5410382de088c180826511e623844848853095e1b1406d81030e16081419682db059a242c33788ee840b084410289070b7e238a132c53104ca036c0d2887f10d609b4134893c848f0a9407988ad048e22ea161ca21096e1a3419d8091082e52a2123c2a5109e2304298804104c90746004800f0512025c1528a3701661a9c079808108d20a1412b80b10cba07442958247115a235c46e88bb109e187428683030d5223244098a210e0e2f2c4604247854a1444486899b1106036c38241d18012003c1448097054a28dc05986a701e6020423482850662095c05895530a9e15540bf865d048e0b0c16980730402171c2e6838f14421034ab983f90676178425a81d1044a169c59f8d09197636944758985131a0d1c41a42d38cba003c353825701620a1404082a505a6091e004800f0512025c1528a3701661a9c079808108d20a1412b80b10446156432e88b1115a235c46e88bb109e083430e830302e612cc2d1915905b60b3416c881311b222f444386e10e0e19d40658a77020610bc46a824711bd0b4e161815b275a0c044cd42c38e3a1c8438388172662286c4cd888301b612cc0814289aaa602cc04b855502fe197427e851b0a2614742ef86710b76173494f80d31b0e0c3410085a7010701cc023c047118a27847d39330801f088c05980970aaa05fc32e80831442)))) (q (q (ReplayFast.packedGroup 6 0xf8a2b8d49b1cf10d5626083548ab70c34a3845518946566a2a0c8e511c6004229bc2a9009a45b2287c3672b25056e287815a894f12c42538ba28a57019c04a45119d8e0adc76444ed80c250ca257d3c128560502254c3e5067500be0178033095100be0178e9f00563462017c031005e12ba26fc49129a2507c07b44af804e3522254c02f00523472250c3832809000e0ed80030e69125e267873c8927068400d912528f9072e13481ca891f0ac42658a6288f312f452040e38852038a236d41724f111ae199874685a312843f740ef85a203ba234c4552a6d1196206846488c309c442a442b861221da1ffc4ad257d0fee0cc8d4487d714f44574085880a0212133c43304cd0ef61fd876a87630e0caaf43418682189a140c4c305010e1621984a887030facabb436f862a54921a9c01f06990c7e172959485af17acac1405188320144a814223867a487a0e5c26d20c1067631f86392b26147c04bc4b90675020e267912e808f0c6418980f2807f15a42b28d7d08f23622016c25708d9003e0bf854f0012156404b800f005a14ec25a84b9097612dc3098047010600fc3a981cb033a170410082a3260e16ac1f68a3707f21fd201fc083008e003c04b802d0972153c111853b05ae12dc2a184bb0ca2135ca2281b507f206d401f4083801e156404b802d0972153c25a84bb0c2612dc04182a3077d0c3e112884f10d621d456d888310d221ba173c28b0532265a041c083061e00b404b84b90a9e156400784b50c1a155417342498b5623cc48489070532100c124430f805a025c23c847b04fe088c25c84b7001212ec29d8a37001e0b5c2a185e1045608461fc80b39a1234446d2845711d5020e04b802d0972011c00782230a760b5c25d85430166003404185e10456023c8c984df042211a4919421186720ccc04b802d09725054a3a827c8107025c01684b90a9e156400784b50c26183425d80b30aaa171ca8986b90cda552424c80f3053609f2023c009012e00b42a180b30446003c29d82d7008e020c03984e4820715bc2b6909c8107025c0598223005a003c29d82d70972153c2ac84b50c2618343408047096e150c25d82370012153c5288083146e0a8c26b408386ce00340da8083012a4e2c2d5810321fa15bc83b4103836a0d9c08188e1123e24a402e8a25068e2baa081c36709ea05fc0ed8e270ade4262041c1b502fe0e3c0e185ab1d8a3b940ed8eb2808f12dc1b3853b0012153c2a18a51097600340bf809100ae06d41fc804708b6070c6958d1f03b6346a023c4b7097206d42a1803fa71616ac688402d801e088c05980090a9e00342aa817f005a011c01f808302060e9c40a82110836049c20b836706b2091c70b82430c02201c1e588fa848f22c449380771051090e2aa800d074e05fc70b8b470c020f2c4e742118106011c03980970aaa0cec33892d9035f05fc18f4103810600fc00780970826216419d851d0f0228b2041c0970aaa173c01f804700e602cc04b800d02fe14f4081915f250a08440d7838501064e9a0d7c211082200fc29e915f008e01cc0598103224215542e286b904fa05fc942800f012e1564004854f0d9a090c18784972a8203cc0d7803f0aaa1714059800d048e04e2187c03f001a011c03980b3020605fc9428083a656020c0074243871a4a4c9d34211807e14f48af804700e615542e286b908d6003c11182d7012e00341b3841d0926137c94b83c4835f32840618612807f00b40078223012e288428d833b05ae00242a7840906b21034207805907b20f540d788e1123e20a449a8923007e15f44688dc6835f002402c817f1c2e06bc004805911e60f342b783771c6506be0bf8e170012153c1ac81af070226d20d7c05d06e60dc46884047805a003c11180970012153c0238a210a360cec16b840f081201641ac83d907ba0b62023c00f0166025c006855502fe011c0d784130676216428e867125b2290c3c0830d0eba087c1258200835f011c01680b3012e00342aa85bb22be0cec208841506ce092c1a985ab1dae15ac7744047805a02cc04b800d0aaa084412580470b76457c2e2833b0d1a0fcc12180a1092606bc1a9830f001e025c2ac854f0aaa492433e435381024d7a0d7c54f00120d640078223102a02cc2ac866f0cee10bc9118433035e16741a988e1123e24d449c859700b90d4e111817f1c2e273472683b11c3e396471a823d1dc106be2a7800906b215642aa817f124623dc4e789db118a26dc4eb89df1c2e06bc36386c90a1e017427687db06de1f12023c00d0166084404a81ff049607ec04b865d083616fc19d84fd0a2610ac12c8081008d084601680970aaa05fc108833b0ce216ec96c831f861a50ba108c00f044620542aa80b302fe0fcc18f915f0b8a172435c912105e6080413e820304220b4c45889271052245c287892f06021c7c0ad42d385a6376218fc0090a9e049c20b836706b20b661088dd903860b4e0ed8de68387238448f832503861ec2114c8e312220e044a4421182fe3772102cd911b1d040e2aa85c90836116a016c0b3012e00342aa802d0206146c19d8461081a171c10d91210365040e016800f0166025c2aa81030676144c3c0938c820715542e285cd001a118416c402d8166025c006817f0a3a1ae43588f71067600b410d85c3040222ccac78243055203cc24d402d812e) (q (ReplayFast.packedGroup 6 0xcec393840d0812103c0b281370252254c41582c712a2224427782c92645092e004800d011a022c02b84bb049509c61ee873f0a36003c2aa817f067612ec3ad827102fa11cc3a184e70e8e251442d89411b4a010401e88e31056089c0d8875d86620cd41634747801e02348b742718a360cec25d873f0ed609c44a1898301161d1a138c5590a360cec25a875b093210bc25d84b90a9e0024ab9873f02620f3c0da827101161df2138c94510b6250499e82710cd91d6e28d833b097612e42a780092ae61cfc2ac86090c72170c4a289410eb64cf239fc27f289218cc3ae86090e7d1d7620683db0eb91dae15887430ed609fca0a863301420e5c39f840d0ebb103c0da83f90eb91cfe1cb941504fe18cc050800f269a146c19d849f015e1dd439f877d87f217043ae477584fe1864006894512aa216c047882b05320594202803d04f61dec14e859a872f50540508009072e016a050c51b001212eca24829f0676028497a476b8a361dac3b7c4bb0ed11dae28d876905621d0c3a6800909721d6c4a0898510c6022c02b882f0b8206d401e875d8b5636ca3adc7470116022442d80db11691d36007817f1f4a3e6c15b8fc28e8f002402b8747036a0fe23a3cd9d04d235423a1c51b001e00242aa817d14720f6c239860909ce12ec13f91d1011a0224337894510b62504415803d1b491d061548aee8e7f156431b863908fa1f8239ec2eb05d214a239ac55526e511c62838361035a1eb4238473389820434664423b8d8a08fc11d94e88e53499c13f4727801a0254408851b067503761a389a480fb002400680dd00f9100e2018579263d1c860048081097e192c4d2946308691c7e2ac80090a9e459c31d80810a5e192c8d184d728c6095c38dc0a50d211c4e55287b510f11c46199833103651c362d587f48e17110435440dd934e03740ee47058ab24dea381c17f250a448412941e180120034496891701c2078237ac5170b991b662e680478aaa05fc02390d28d934d3407946b98b9a15540bf9285224229342e246af82fe1aba359c7b3129d1abea0a940a8d5b502c2e646aba7861b52354c5871a8234f4a7a8d3a8d4f0fe468c46939ec6262a161c2c303de06f4097868d934a02e44af46878012015c0da85ab07f2367a340c00d0aaa0f541d3432986520cea33fc61d1f5d19f64a4894d068e25121aec0090a9e468c1ae84b7144519e62b78f34838f01940e3467782c60cea254cd811b8606846b543a38b160e8c1ea84a8800f103420b80068ceb1614a9f4673911203e2338cd271afe07dc6c9466f8112015a336cdb901fa3d5a304c48b0c1119ae1ae8a35234519562c283b910b2290a328c5130a360e8a31ad34d278203ca10ed1cb00ce2f84048821d25c906769d1819c8a6b005c29a4601904e1d6c30081a720b5189e2b48e948c471afc10085cc8c230adc3084557848a155a310ce15002e3432300c19f0eb516ee6c68d2103ee35e22bac19f0e7d0b4e1698ddc8ae3019400b923a87af0eec3dc835d07ae11722b2c4cf056e188415b84cf23da188c3fc455fa4de02ba2a5ce471c42076c74044b3853204120d4c4b30292481438981a92939117e83184cf20b101c622f8070890f121c1f0c56f07c1121e9458e38806f074c01b85691c51117e2b2845e830b089c02b40378ae2158401b81850c02007c2434185830a15c401b8561090f15a47154185830a15c401b855f29dd06163008037047e189c0c281a1090e49ac3a1876f086e38b471885bb2ad5121e2b880370c0206140d08627047e157c2a585750ede10cc21b8487085a38c22bac627006e18040c281a104b638b42a587430f3215d41368e390b7638c438887e3285115d63138571006e18040c281a10aca157c71c8e0509be38b20c2c575086606122bac5710c02189c11f94430a96157c2ba841f090e10b22bac571006e1804313863506da08fca21855f030a10dc730848706d106162b880370c02189c31a823f030a1ca43e485748c6b157c11f9443030a1cac3ba930d0fae10cc2a58487085a5262243c48704d209b47168e31090a38e2243c25b090e39847188e0904d6137c73b44878c6a121c9ad8e2d04d639a231ace051c0e09ac242891c8c4f159c01b4601aa3200da2b8c5711c69173e0f792e88ae315a473c45498ada39f20e9c0371c9501c673e856d1c6500de01b81d30ae2387493581951c6500de70e8e790ac2395c00f8571047e1d0c89887250e7e00dc0388e6d00ca1b540c78e3280e300dc3008de51cf2158472b8e1d0ae21d2c00f854900d618d201bce1d0ae239e42b08e571c8600dc0388e6c806f390c70e8571047e39e42b08e570e861c948a381d50e92007c2a480370dae017c0318655039d00de70e8e790ac2395c00f8571006e398c7198711006639cc2438e0a83a7387473c85611cae007c2b8823f0a9208cc15886270e561b5c02f86511c86074c2e78e6d00c619560fe8de48b9f39e42b08e571c3a15c4038c0710b9d194673c85611cae387400f872b0dae017c39685710a9201947368635aa764fa473946278ae23874935823f1cf215843138e568c03387473c85611cae007c2b8823f00c2180436b925d0e56189e39f818d1c6518060188e328bd715bc73145df801e46aa001c23f0005173ea9d8e728b7712144664037806e38ca2d1d135228d165e2a483e38872) (ReplayFast.packedGroup 6 0x126424a808109da062c2a184090cb20d64277859d02fa09ec18a86b300fa16ec2b493a88b3b156431f93a30e2513be1fc800900b622e46a894f51a9d13b604085590a76148401f8659093705f431f418b8012016c02283f9092a12640168369001e15642aa833b097e171c21693a30e461c7c1cb81f0808b00b41b4800f001a15540bf840f288a02b41c78333066e5054163803f06760fc40b585c702821afc270871e807f003428a8523028100b6004851b005a062c272802d008a002428d818b067612ec02d83f9092a159c01f4495801e05fc6948d83092a367a24cc3f90012016c007817f0d0e16ac6948d83092b37346ca86111aa9062e022802d0012146c007800d02fe150c2068409081e016424a83f9031612640f3875505de078c199936a87a70ed46e341138f5e4a9c2c381130ad205fc7138d1d1abe0184a3c411382fe34a46c18d95022613b20c5c045081e146c2a7800914ba00b42a1840d08120f4c24a83f900b2003c006855502fe12640f380e705da16543aa93cd066650540f4816b058e0504273842901aa034c22585ab0c02062c33e44998c5a119224ac00900b2153c0078559001a15540bf916d251e51841988339066a1d0c0b5813906aa078c30985b30d3a0b0a022c02d0a9e146c007800d0aaa05fc02284bb05520cec206840903660ccc19b822102d60b1c2d98139246e0b0e1ed82c2861f0aa48b6803908121034090817f061e06fc0a781f9001e15642a785550b6648dc201c615283d0f4e28d833b001a15541e98a4309c212521edc5550a9e16cc2ce93c48587003c0bf82c2861f102420683f301620aa43e9800f001205fc06b80d322fe1d543ea859d05873a147268de71c8a38d43088e0c84eb0f4c27340458012146c022833b081e0eda050c2c3025e253405c893e808b150c01680090a360c8c0da403d8ade05da016c00f0012003401e81ef005a09fca0a934d0c6605f430c80a104ea0a740d8827b00720114337832f0e4e474409c849f096a11d41c081e90162518c2f8830f0fce286c46b89c713f221b44ee4275805a09fc3199415014200f40f7851b001a0f7419d8219053609ec197816504a6157c0474219896a002402d80d5043109c609787e7010b0f7c49b402d810a00b428d83dd067612ec26b40858a36021425c876883e32614475857d132902163ad80850c3200f40f7855902fe18e40da82710b7a16ac6c18d9f1b2a35540f88cbb04d226144cb84031329062e0c58d8284e3153c0da875b010a00f40f7800914ba0fe4045840f0112182408d827111e622b406d8275267909c6020853101b6230208dc86b10fe32ec429857f20b60dcc8344085810a09c2045c9e510c50216016851b01160cec25c811b036a12ec01e80730a9e002452e808907f20f6c1af839711d6081c04243979b4a0e5c6bc4085930a265c4758085105d0f6e25c81b5096a12ec2ac8009093210bc09583cf0d52110412982eb0a5109c608d851b011600f40f7800f001a155404782710d7e50742e34271866602ba08dc51b01160cec25d84d7005b00f40f7851b0012003419a8743005a09c4045833b097612d4337805b02720a8c08d42718a36003c004891907ce0cec25d84750cde139c8e8402d805a06d4138402d81021d6c016887f10c61d0c4338331007a07bc28d800f0ab2153c35f808b11060cec30e84b510ea0f6c151885f0c2608bc2fb90d487b732ec42988cb1b1100b63ad8743067200f40f7851b0ab2002400681b504e200b4045833b096a0e7c1e7855f011e04ac21783ed09310e7e2c388ef11d6092c0bd408b8a36150c1ed849a805b06d413880810a9e1d6c01e851b001202c4016808b252e505cab9427181021d6c3a1803d03de146c23183c9001e15640bf86390b7a24641f385ab067611d427391d101120fe46de8dcd1b2a370c032839e8117022c05887430662003c35f8271072e260c475818b02f50e5e6d288051a9109c6040874307f2279407e80890a62167c45688ef1212243430e920a811702c404083310ab2022c1808639072e06944f2827112110e5e6d287af11d50c0604085bd07da16ac17f8d9e84e302c4045800f0d7e369448680fd0cfd092e78c94cb149505ee045817f1c4e003c9d482b71f2e03f4793408b9f1235e407e8f16807b022c01e817b0eb6216c0da89450a36002400685410496010425c833b081a254c2be8d8284972514004800d0a82166c0208d8282fb1d0c374417b811625140398009007205ec337885b116a12c40aa83971281055618080db02aa47520bdc039011601cc28d8009097613bc19d8943072e1034204840f1282254c4a4882b00b21b1c10b8a7502ea05ec37886e301624554a078147127e0304448403d8ade00f2045c03d0ade05f4265808b0792003c0bf8e2704961d6c0da83f91af24ea48a683e71afd00f6138803d02fa0f9c265817f1c4e146c1e4800f09ce11cc823906f29da4192239c473147105f6046874723a100f6138894502fa1cfc4a0875b10b60fb47c58d7d01b600f445a808910551d6e28d876e82fb05fc1388e27001e05f425d84ef1472250ca8f904682fb09c428d80090a9e19bc40887272ae638b425a800f0012153c2aa817d08e6180c273867d12a2117e22f905684e309c43b5824b128613bc26b8743801e05fc3ae44ef80e6146c007817f0976))) (q (ReplayFast.packedGroup 6 0x1f4c1b480090a9e0d64073814708660e14216817109e209841078833105e0ff455e42618f7a266c4e58761068e42e41348fb8841f0e1413089830606083a130c38505fa083e200817509e2156431f952b04720a820b8c07d0ab200b41808433085a0e1401f804505660aa43e9800f0a9e15544db8989106e26844f084050c4a05d4630879113ae0cec34084e6828f039c2a7800906b200fc03e8559005a0c0431f804505660aa43e983690aaa051c4db8989106e26844e889e1080a189418181750982031c19d8967081a08bc14382cb13b642e485f821706e2454a0a3c0e7008a0acc15487d300fa051c4198849106220f425183fd0d82142406392b3018620b4058881f059605c427c91c0828f00fc180804505660aa403e8175028e266c4fe89b30982031c95980c305ee0cec4bf80b1115610341178287059613e450b8c8b041d051e073807d0ab200b4180863f008a0acc1548369001e051c27c82ab0c4a1e44090830f112e22a444f82610d9608bc449430f8182030c4d2896d045e0982155c98d112a030c959414781ce14243608301008a0acc15482ab130a26341c892b301864554058814711290aae073840102ea01f42ac802d060218fc02282b306d218941818791055615444ce42ab85520484130822f05560304061896c85570aa409080b122da00e4200817f0556031c8bf8929244e227a155c5090d8210044b1889309460b3c8bc42618c4a0dd2073c03f00fa156401683010c7e011415982a90fa620fc4c78a0913a6269c0ba86c10606039c4f984c1018e4acc19d89710162030c20682870596228c50184f9041f085c8ab40e7907e26fc20289d30a9e00241ac817f070a13c41a3820f125a08840f3917f03c6039c177859512e2228c1558a06841f1b040ba800f041e0b3472d8e2b1cba1a941304301856601f401685590aaa09fc3f086370c82171a159c07d008a00b400481e5060205f414f803f05650c06180807d0ab200b431f952b00890c0603e8559005a18fc02281e506d208e4180916d0e8600fc19d840d0b5644042b79078860300b4022807d03ca003c004800d02fe0164207833b0a2a148c01f813b05c60b1c19983ef015507962ac80090a9e131c19384c10c6e468c13f82390d2a1e4408b8901140a26fc4f98cc90afe184c4b890290a0a3db203ec045005a0034290807d05120cbc1988333063a0c4409c8ca10602131c2a784c10a42003c00681410ab20c9c27383810b8615540bf85bd0b56184c1f3869d0b5e07941ed8393215241dc0fb8ee4860300b4022852100fa0a24198800905670cec376916c8513003c2ac8289270e0702144c4c7251e13dc19d407d8a420114016800f0ab20aa403e88db098e062c13d81c080fb0114154807d03170ccc0d9407d808a0aa42a1812100fa003c2e18521005a1564006827b038224640b587ab061d01f602282a9001e170c290802d0ab2153c2aa817f02fa0c4451781c10b7a0b1c26382e5067616c4204891905850116022807d29ee062a103c2f51f29062e241804480fb0114323818b0e86011403e81b515d200fc0078009001a19bc103418b805a02043a1803f008a0a7400783310ab218ec35f85550512191a03ec045056601f4089c40f0c8d01f60c58559005a0114159829d0c760a8c03e843109c210b4382836907e20cec847844706020e5c08943018e860cd4004800d0cde4bf2159c3bf0089062e03e8045005a0da400780090a9e15540408641020e10242078057036232ac19b85b30d3e0f6c6c2856f1b6901f65b980458012016c03e9415008a4e641fc4045831601f4022802d06520acc040810704f60c4c40842b3805a15640c5842d00fa05f401f827f008a002402d800f02fe0f7431b833b0d7a16f48478445088e09ec2d5830104ae0aca194c02d0ab2062c216843100fa05f401f827f008a002402d800f02fe0594044812b04f6020414d83dd0c6e033c19d85bd088e16ac34382b394ce37346ca82b712bd062e03e817d04fe0114004805b005a0da42ac82b3031647440b2827b010218dc2de870c8317011403e817d007e003c0c542b3807e003c00683f90112081e0a0818b87ce139a03ec04500e6002402d802d06d2156403e840f01121c4c298885311d622b42538155031618ec31f84ed020e1c7c46d418b805a240447983690316187c48481070fbd062e7ea83771f81041e2ac8705065101f61fc804500e6002402d802d0ab20034452807d011e05940b381070c7618fc04085bd12320cec8b3864b28c6095c533895b11ce258c49f860712f1041e1fc822d0012016c007817f072e4f044758941130a266c43187af040e0a5425884050d820c1c04d86f30dee1c1c1968107059202c416389831aea0acc5a9817a80fb0114004805b005a15642e1808d0b8218fc389839703e23552022c00900b600b42ac804507f201f42e186af0b8218fc1cb81f10929044e533895a80fb044c03e840d0012016c02283f9005a0da42a784950316167438983970a4623ac22b8985067612fc8d187b083170fe4004805b02fe22e46a58d4909aa3462089c07d081a002402d804507f200bc01683690ab2153c13f817d007e0cec2de8637010212fc325827b092a468c216946304ae299c18a84ef0d165134473893f037a044c300407d8012016c02283f9005a0da4007854f02fe) (q (ReplayFast.packedGroup 6 0x1fc443e85b90af617420a3c00f02fe0b7c1634045944200b49a084c514e203d40b080b91e5612f400785590012153c2aa817f01aa184c022874302520b1c156844105c20b9431b85bd0b6214fc2c383890c861b7a05cc5590b86448431b827c808b153c25e85590c2600b451084c501ea4d0412d8a71001e01142de86372a5e0cd434e8053017203be1338ccb0bea27e205cc5590c6e153c309800901aa038407780a7017213744a740ef8ab218dc2a78613001203544d384d310ce1a347b940e182fe3cc4842823d1ff102e60de80b9209e07dc76540b9801e0adc81891e51ee9029e007817f21aa447415b90ae80a725c44af896d127e0ebc4bf897d04ce0be427980ee808b153c25e85590c26002426280d5005a28845388f2b093e03643d2804500a6190c49f896d02fe326c82f81b903421f02029c4bd0012131406a802d144229c42a7800d143e0e2409f858700ea490c050404591de23f4483885311c6239c105817305220be416580b9276100b62ac802d1442102c022827f02fa186401f852f067618dc26284bd0b860c5c2de827b0f4a0a1414e829b00a623bc48488fd120e214c47188e7041605cc17c82cb238612aa029c04504fe15640168a2102fa00fc2978637062e09ec19a840b067612f414d8009098a0354029808d83d2110203ac17f03e6389a029c04504fe15640168a2102fa00fc2978637062e09ec19a840b067612f414d8009098a035414e800d0b0e0154a7292fc808b00b45108559008a18fc31d85210a5d01160168a21001e002400680530332011403a853b098a3cac26182390d7e4f0419983110e2612bc29883e7291d01d6022802d0816288446d8170808b00b40a38053008a00b403a808d1e56023c0ef838708c2232c1cb408f9f2a3e1c0d08fd4811b01d4029802d0816288419d8523011a1c4c0c68f94811b05fc016840b067600fc007800d0a46145409d82e3058e0ccc3a1916f00ea01142ac854f024206fc0618613190a023447f80a7127d02360298045005a2884677818901c207847f68181116d01d6022802d0816003c006808d03520cec28a85230e0a00fc0c58991027645bc45d8743009e050c4a0808f105e0aac03a84211dc506a60298199008a00b4004853b098a3cac1c380550f7a33ec02287bd00a600b4510817f0f6a465404481a1288e0c12046c053132e0a5c3628045005a102c510800f011a218c0b9818b067612f4795898d041e1ed49e0899b0476260c17e825f13220e0409588f5112a02d416781a922ad097e3328421222d08ee00785590012153c09b81291692034412f420f9f2a3e1c0cf8d5a831700b451085230e2633ba046c02d08161314091833b0e8600fa029c02d081628840c588eb028e083c11c8cef011a0cec291803f0e261d0c0298122811b00b4510818b11d6051c107823919de266c0228997094a14ec2628f2b0e22218c3da817305ce05ac0398089011a20bc4a08209060e06d401c83870f7a465438b823b12b60a8c0d589950ad24c6a107c00f0a421c4435f418b808a00b42058a21001e062c29193c1067605c46778f2b098a037c42981df070e06d20efc7970f79062e022802d1442003c006817f03161454290803f02760b8c163833303be05c467741df8e261d04450418b808a00b42058a21001e14bc19d84c50f6a33bc11c861f0d7e1c444844045805a102c510800f0ab2263c0228a090a42170c46d852f129e131431d81c110f216f49e0833106662a940c581b31201062e0c488011f1d01160168a210ab21a8c31f804502e3051c11c4045805a28840b88901008a1564351863f131e102c007800d0316039c262833b007e148c3a1916f119e541c4a7883f011e062403a8ec283172804007800d027e2d245ae897105c20b944968a070302197c8194171808a15640168a210d4618fc03e81470472039c262805327c9051e04086cc81cf28042ac86a30c7e263c00780e7134e199486c908104d23f72073ca010a06263c18181290e264c24467407d801e003409f8b5d0e860cdc0d940458ab200b451086a30c7e263c20580090a2a14bc19d8239098a12f443c89f3008a034445180b51e7e3c6479240458ab21a8c31f817f026204ac4d38713119e3e849058fae805b00242a7802d008a01f415982a90fa60c040738c81028e0d640b889bf107e28244e9892d08021b040c58515026e04c446788a323ae4bec24f848083170aa43e9883f13a61b042008175001a15541d48a01168e140c27581df13e645c495980c3007202c491388a282e332042ac863f06d205c44cd89e1139624ec1fe84a3031610c41d9418b826e04c446e88ab0a16038463f92fa82e332042ac863f05521f4c0b88625123a38e20b8c5090d82153c0048359001a15544c2882f1312245c25183fd02ea4bec44a82ab0262077c1d48b46828f0acc07380450552003c006817f0812051c19d95770a4604ec171818b058d051e180804505660aa43e9807d005a003c2ac849f098e0c9c26081b5022e08e41c08cc90f2226fc41f8a09140a27cc4b88a01080a05d436084ab09d2140c98740e781ce00fc180804505660aa43e9807d005a003c2ac80090a9e102419d849f098e0c9c26081b5022e08e41c091a319921e445008613137e20fc50489a713e62b942028c6081cf01f42ac802d060218fc02282b30552) (ReplayFast.packedGroup 6 0x34c12993cf0eaa0b7c1ed81391c8a2ce405c8e3480a30da402284c702fe4d14096805101a603040c4833b081a10243aa81b983ce0f6c4a34189805a00340c4412d808a4d14263802d001a030c096833b0313058c28a813a825b0114007817f081a102402e81e7128e0f6c30286988173054c0af8a571bcd0176204840d008a003c2a785550eaa1814a9f4051808a4d14263802d001e1564004854f001a15540bf80d7029e014430a869f013a0cec2068409081e01749e6925a813b00b4007817f02c600fc07c807f86160b1a02ec045268a002406b814f001e153c2ac80510c2a1a7c2f880b1010200b406c855502fe0fcc2068409081e16cc9e68cab03c60ccca9582c70c320174644827300ea23cc47e890711ee01f4363862b0256142c456405d86d21024206805d0c32103c29e83f30ab210b4022802d01b2003c2aa807f03ee0f542e384e70c6201f40c481f1064901f603e890480bb00242a791a3001a25142a0867d00b901fe30c840f081a14f41f98559085a0114007855507aa171c273863100fe35e46c58d811afe133c4d4407f8a9e00248d18369005a036417f89a900fa38cc0d38e1080fb23f44128907120205d44744051a83e0116022805100fa12ec1b4807e80fb0274028853b0a86011401680090172016c03e829d01e603dc0af84e480fb02e4004804500b601f404e822b036503be13380ef12d902e604e941d00f902760288045001202e425d8057036a0272089c17f12da257c49f8915037a06e204ec02d00a202e403e8045001212ec02b847b0a9e297424f80d907f2170404e87f50f6215dc4e3409d87f223cc4848853104a238c259840504121c24371809c81bb153c2ac80090c2603540ec40b980fa014424f8543008a00b406c8559001200341b4807f00ae29c407a80f70992464c0b0825b017210cc2de863712ca54bc1fc83390e860a6c2f0824d260602262ac863706d2003c0bf80891b0637346cf8db31b9636546e182b7226d02260bf859b0b76022468d8d5f03ee3582044c369001e02243d881a127522672044c9011212214c473890d0df208fc30d812c80ff0144022802d0ab200242a78111064e130408687330ea101f60288045005a1564004854f01ba16ac044805900fe0da403e83270982043439991a30c261a3c47e88e716b6326a03ec07f0112011401683c914e203d40a9807c80ff011400480dd0112153c028802d14ba11f423d92ad00fd0226028802d001e044c04484bb08fa18d2044c11300a214ec016800f01124e3c9e080f8811301141b481130b8603740288543005a1564004863b04f202240f0805b015107862a785590012044419384c1021a1ccc8d186130d1e190c47340898a7600b40078559001a05fc0448a7107ce0c9c2738a6f0281044e2aa936100a200b42aa81e10222044a0f0c04500a2042c2aa84d7022751142e3410b8a860ce405540dd808a0144016800f001215540da811100ae135c983829d01e603dc23e93c10b8d0146022802d0792003c2ac80090a9e01440a9816102be058c19d840d0812103c1ac807d01da03ac1b481c10c7608e403f82a9005a153c022805102c60cec20683c902a6057c207807d001210241ac80ed06d21564075863b02c2003c0e0823900fe06cc2aa821b0b8d01fe00485ab00b240a483c90ed2202372c0cf87ca80fb003c004817f00ae1a1c0da85ab07f2360c6e68d951a5216b415b803100fd0146022802d001a014419a8743007e04e40a0833b20861034207811301ba042c0f44051808a00b4004800d00a200fc09c81410676410c206840f00fa016406e8125029e078206ec00900b216ac2a78359001a0504265800f02fe03d4079868707f2118c12d8dcd1b2a36b48e982b71b8626744d0842901b90786022800900a200fc19d840f001a04e42a7840d00fa01642d581412086003c2ac81251942030c309869d0eaa2b740d4c3db1cf101f6022802d036a06cc26b833704290146022800f02fe014428d833b081a1024207807d036606661998337058d01f600485ab00b201f20c5c2e302620b1c8b783110b8d01f6007817f00fa0b840b8cc8506660b1a03ec54f0aaa16cc6888e331c3a39e40cf89d480a30114016800f0ab2153c0bf80f906160ab416381470c6e0cdc17082e511b616f43aa860f0812103c0d983db0efe0e844734045805a1564510840b008a236c19d863702c614e401f4045944200b406c800f0ab2127c26284bd1e564d0453880f502c202e4022829d29f6014430c8637045a16f408c818b232601f4502887f13f205c41c08137025623d40cc88a70eda0b544bd407d805a28842628a71008a036424f84bd01ea4d0414e805102c253ec30c85590c6e16f408c80b90a9e06a403e8137036608843a981990c2625b42208a2883531e9425e84c50252490c0cc89f7134a253443a892904160be41668b730ec9066679584bd098a127c00785590a9e05fc0da8039071206cc19b87530c261a740dc8267014209c20c5d459036904663d2822d001202c40689463025617c40b8812d10f221f443d88750232206a0b8c7a5140a27e45098a0f108a046620382d0808b00b451084c501ea05849a084bd093e036400785590012153c022829b04fa186431b85bd0e7a09641298255040602c406885f12a5a04ac2a992370b2a046414b8645025a))))) (q (q (q (ReplayFast.packedGroup 6 0x534047833b03e607c40c5c55901ea18dc13f818a83e7003428b8311028107c628981410ab648a20f0c95912aa18744a041d984da06f611e895a83171564a57900500a21c4c11c820683130c448b1408f820e053404784b501ea003c197869d08aa0ccc198800b005a156400681e90272156c1858311012a459c38982390156116c755408f829a041c007832f0d3a17c434f83330662002c01685590012153c30982530162023c26481890156015c0d883f903160c6c9a6845b0b261b420c5c3310666002402b81b107f200b40c5855901e618e40594189829a00b40b8c1ff0a55023e01685591e5612dc38880f502e214ac189831b0c7e1c4c11c808f0aa505c607a802d06d60ccc0078559001200340bf80ab291e05c418d83170622116c389863b02823ab47528e9f1d563a847538ea309960adc8a1417181ea156431b827f0e2608e41078552829b003c197869f005a0c7418c9228820f003c197869d0016041c18e816902c20cec25d84c5025a06d40f24107801e0cbc34e869f0662002c016800d020e04b419d817103124acc0a681410a26145c07c818b862648a20a6c331001e0cbc34f8333005a05320c4c171001e0cbc34f8333066200b400680c3027205362ad814c82e3003c197869d0d3e0cc401685590a9e00343098cc9018211ac09c814d862248a2096c5590a9e13043e3410786660cc42ac854f001a06c4083833b0976130426286130e66332406081e5062204e2083c333066215642a7800d0a7645b409280e30c26030c09c813b0a260c2c07c40e3801a030409c813b147a038a05cc163001e00340bf81068017002c04080b90d99041e163827d0282038e28980f8807f00b4916400b805a00fc263833b001654ac01f40d38f7a014439c8e7080a300b400685552a4101160168367072e1a4c6a8403f81a6002401f860501aa01140f48050817300fc016864b0676002e005922c813b00b40068167012101460698009007e181406a854f234600b41b3808108820144325833b09ae06d465386a900bb02a41fc405181a600fc30284410102196400480d5010200b42ac84b92a6210b426b81b50b0e09fc480885313c623aa022c03f0c0a034c0408009001a0bc417280d7027204fc28c833b098612e4263864b088254c4a9784d7036a161c1cf8852807f034c040800f0012153c006869d066e0bc41728139027e146419d84c3098e12fc1b291a3088200b41b384d7036a02bc05c402d801e15540bf802d008a020401f805100ba062404e8107067612e40718a7101ea03dc34e92852a5e18c400585c6820f041c01f805100120174022809d01a6033c040800f0a9e15542068409081e16cc02b86990d3e181419b844103620fe46814107807e0144004805d008a027406980cf03120204016800f0a9e0bbc9a3869d06b2181422080e30676103c02b81b507f21964a0286a881c7011401684b90c9654c204ec05d031200fc0288045010200b4004854f02fe027456f8755067612e425f836914e203d407b91a301a20584a978631279e504422085cb09ae06d405cc3f90d51027605c8755013902e602e8189007e01440228081005a002419d849f097212fc1b480f501ee041c068952f0c96135c0da80a504ae258c42f891512fa224c4b688e708820a5402082db09e6481204ec03f00a20114040802d0792003c004817f081a1024207805707b61dfc59c8e451c6a119405c81b101ea03cc199863329f5017602e809d0a36011425c833b081210342a7855505da0bc42d980e280bb027428d804509720cec204840d001e05fc096805d246e079c071412d83d200fc0288009013a146c02284b90676102420680d501a62b743aa80e387b600fc0288009081e015c0da83f908ca36146b781a11b8d027601f8051008a0204016800f0ab200242a7800d0aaa0da407a80f702c604a4095952f0c6210c430c809d072a4f2c19d84bf0c96468c07184d728c6029412a869d036a25c44b1895f12fa25d44b688e712fe1a2ca2d82b508421342071c009007e153c022802d00a203d40b1812b001a155404e93cb067612fc8d1808101ee54bc3258559086204a4538836902fe0cdc0a782ed05d24a14a0c8057014a044a04ec045010200fc028802d01ea03dca97863102c629c41b483f1081a15ca01fc045144200fc2974051808a131c016800f0a9e00342aa817f00a2146c076833b081a102404e813901c61d542d982e502e1038e006802d00a203b404e813b02720114263851b06761024207840d0102003c56f831f07b61dfc0718109029a10a413a812c829b02c400480d7084a051c2f8833303622d52071c0090a360cec204840d0a9e0114016855901c606f40dc8615280a053204ec045098e014428d833b081210342a78555013a062c0a782ed05e20ba41ed85b303b1062e007818b246e01140408ca10a9e15640f480c30805062e02284c700a2146c19d8409081a153c2aa817f279a54ac31785c6813b011426380510a360cec206802d01da003c2aa817f0315014602284c700a20cec01fc03f013a0b8c0c441d9801e387c7268b391bfe08f44af4051801201442078059081210342a7855502fe07643aa85b305de07e20ecc051001210242078059081a0da4022800f03721a7c19b843e837305fc0dc41bd801a10242068045010200b41e4800f02fe) (q (ReplayFast.packedGroup 6 0x491a083c02d11f6242447989010c8a06b43c987f08167002c0478035007a0cec00786bf05e21a7491b849f0ab2153c309810708fa12dc08c82590166054208cc00b005a0ce40fd85db09ae06d40548498820f186401685590aaa18ec14d827b04a6096406c8a7101ea176c08c85c88083003c01a808f007a1afc30c833b093e0534005802d001a15540208107027e0bc491b869d0be2046c365815b1942094c12c81fb0bb605ac2e480d908fa0466179811882b7003c35f8619093e00b42ac8009050a0a8c152829b03820d7425b8a370c0223ec484885311fa23cc48283f70d8a19140b984e90a024c3a08dc00f011e05340068107027e0bc434e8035007a0cec2ac80090a9e11a492341078236023c01a803d001e041c273411b8016023c01a803d0676003c35f80410ab23cac23a8327211e0224264863b0d3a504c2228337066a09ec0d984d702be02ac30088ec820f002c0478035007a0cec00786bf008215640838337066a0bac08d815f04f6070425b84bb02ab06cc10c411b820e0cdc006802d0aaa0e9c047817f04024e0c2e44107801e023c01a803d001a328c0168555074e002c19d86bf008204ac2ac80090a9e05fc34f869d0f72169c2e4810702d60804179912108fa0f443a9821b0c76184c1b7847909ae046a083c02d001e023c01a803d0aaa172434f85950d3a002c19d86bf00821564004854f02be07ec0438259020e184c8b3847909821f8402b811b87f216ac6d6410780120a8c152829b00aa0e34300844a81671564004854f049e11a2020c14d005a003c2ac80090a9e0034083813905e21a7404484e7008207a40fd8469049e0962044c5591e5611d419384470991010600782f10d3a17c491b849f005a1564004854f001a15540bf83a7194609342d381e90b9211a410082f30182080c10d8055071a18041248852807b149428b8106806b023c005802d0aaa0104044815502b6147c19d84b7097600d40af86d8806b00b41b3851f06ba156431c814d00121554aa7816b0fb210bc265812b01a200d408d803d02f6016c059808b04d60bfa01ec00901a200b41b385590c72153c3098441049600f44ad411b801203440168367023605ec220856b1e3505ee39e82a304a5046e01683670ab218e4004805b0166022c1fc820b010e05ec08d4035801203440168367001e077401a8f25282611020eec02d06ce00240688cf703ba07e4a8641dd801e05fc8058ffb2066077415b898283f3002406884410e7a094c151805b016603f40cf885282b705542ac800b011218e4020808f029a10b411c815b03c207e402881f105e907e60ad8089001608e40aa8559085a00b41b586390082023c0a6800f0a9e0cec0fc81ff0c26083c0958cef01ce077c4c1899b131a097c4c840e781ce2822107c00f0e7a1a7c016800d0aaa04fc27383a70b4e47e20ffc00f00121a74a0982f101aa28320fcc2390ab218e400781f9098a1a745b781e482b705542ac842d01120104005802d001e153c0b180f706761ccc0ae861305e21a720aac089008205540ad81631ae203da0adc089001601040aa82390ab218e46778089001601040aa8239005a0dac00786cb0ab218e4047814d001207c419d815b097a130434e82f1019e042c0ac952303fe41447f6823f20f907fe125826921aa091480541f1801e15640bf80510a32059c21881e10d9e1ce486190a10c22443a0f0c02d06d6003c0bf8e270f7a414484082b7134d056e016836b0ab200242a7833b08d212f422384c101ee042c0ac9523057a00b41b5948d045e08f495a89a682b33f048368269217d042e016836b12b61a4c7ab90bf047a4072044c041011e0534005802d001e1564004825b00f60cd414e829f053601dc34e843302aa18dc13f80d902c6057c023833b08a2127c25e844700b6042c1fc808882ab147c527407b8ab209f413d80f10c6d01de00785590a9e0cd414d86130d390106047814d0016003c2ac854f001a04e4178869d03e20cec0ac8a4f0c26010414d827d08fa09ea020c00f001a053409c82f10d3a15640ac835d097612dc24f85f1246e00b42aa864f01e61f640ff80770416055402089ed0c3a27c2020c02d0aaa05fc020807300f60784a25820082ab235c30e88dc80830bdc0aa815b28820102105c9af0c3a26ca0aac9c70c3a272a020c02d06ce082c43f8155007201040da89088417187414686491106036c0aa83770e9901de112800f001a053409c82f10d3a17c491b802d1316218c4cb8983133622ec4c689850a1a0b9c36283f700ee4ddc38e87190dc21d9c32484f10af2082a03bc8bb005a262c03980770c160bcc41741ff81e6156431c800f001a053409c82f10d3a00b41b385f1020e132c01a81ff1316218c4cb898313364e9417e87e92312456a105c9890b4e265201ac00f0ab2153c0bf8e271f2a41447f6908120e241b483082b700ca00d400f86670da907fe0168367236a07761348cfa82b317c4016800f0ab20024006817f0c6e1ca407c823903f21c4c7ee8fa11f5e3e5415b89af10ce269c4c181dd13464e942838263288205620fcc4c5025a1a520f8c00f001a023c0a6813905e21a74083800b0ab2153c29d85130c6e062c39480f9037e4f74309414d801e05fc6524107801e00340bf813b02820bc4163408f801600b4007800d065e0cc4199869f020e) (ReplayFast.packedGroup 6 0x153c0208513147e19ac054833b0c1a0d9c12b80ef01e604042208131025a11f423b924301420c4ca7d805b01b9028612b811301420382096c0350a9e15640058041147e183412b80090152144c19d80f3005a003413f941504321f840da80950156015a080c02d06ce1ada079c041147e002c01a854f0ab2183412b80ef005a02a41b386b7001600d40208a3f0a260cec08080f30a9e156430680090cd6095c077802d001e00342aa8441026204f4096847509ce1a441d380e1248602842df85b1078d04b612b80a7025a15b4097c17f02a2389a080c0f30a9e1564306825701de003c0bf86390202046409e812f1c4e41fc0a8c2b7209d04f63468866825f15b4053412d801e435c7ed81d9206104662ac86390a9e183412b800f0232092c4cb89991306266c4ad85f50cc23dd208cc54f0ab21834007817f1c4e3c8c78b8f27056e26c2080c2570262110412b8def1be61d3c125895a808300d42ac80f500821c4c31d81010472383a080c5590c76003c00693910a2e04e40e0832f03d101062ac800d0081035612b802d06d6239c9f18176811f00b434995230a9a25dc373948c80f700b41b589fe808305f413f81390c6e07a418b833504f500d6005800f0ab200242a78035008204ac03d808f0c1a0354a31829b066203cc05487130c76383c9bc82388153144ca39408f80f600d4020812b097a28fc23c818b067501ee01a80410256002c01685590012153c006807b24de022404883f91a02116c89082fb01aa183c51f80f50d5e18ec1a84089805a02a4966852a80f700d4020812b001600b42ac80090a9e120c11380ab0a5601ec51f860d01aa0a8ca31407b801e156407a87e10e2618ec70782390a2e521a020c089006a053c005800f0ab200242a7800d028201ec9e08525063a0cec047816b08fa54b415d825928c612f40208185036901060168089001a0504007807b27820c74292808f02d64cec19d847d0ab2002c01a854f2a5a002415d9463097a053c2aa83ab06f60f0456e85b7089e0ae417d80d9093e1864058926f01521d641fc803d02021c242dc811927160e4c13880412b0a1a0c69881f71b15046601683cd0b561cc41ed87790bad023e007807b011200340a08525063a0cec9e08555005a0eac01a814f00161564004854f02fe07ec12c81e3011e18ec8b384b701aa180c15185b7146e157c1fc85e10b560f6c6e3408f806a05fc0a7802d001e01ec044800d0282149418e81fb03c60964039833b0aaa0eac00580090a9e4d3414e829b06d603541bd84bd078249bc2af83f90b6e17843ac85ab262a1cc203dc089001a05042ac808f025a046431b86390a3e01ec19d829d053612dc10c412d81124934016811d8aaa1b6208cc089006a002c016827f01660cec083836b211e08e4073827f001e383c0ef89991306266c3308e8a820f00b42ac84b504c902ce13f800d0282155401683ab0a3e08e40f88206811f00d4005855900120cc4199816902ca0c540b082fb067602ac31c80d5097a015c0da8210811300d40a7802d001e15540bf812902620b1c8b780858622173201ac00f0012033c01a833b00ee051c5a4831102d2144c0c54077801a520201ac00901a210cc0678237016200b40078559001a155429d83cf274212f422a844908a600d4ab1815d00ee0cc43a182a3038204fc937823909ce07841d38085075a214203bd563046e003c2ac800d04aa4cbc197813f0382132c273823903c201dc0428fdd1f5e320c7e84085805a021485c90e303961a4a042ce51005a09a409e869321f101de0bf8fa1210e429c09e9090806b554c25e93a1093e14ec2198237001607440078559001a05fc31b9167062e28f414d8139027e09ec12a917b09ce03640af82c9250a00d2020c12f0f9a021201ac00d005a15541d383ad0b92135c0d98ae9045a0fe4688859b007a00d494a8d5e807b05fc10240359a22166c09781010e0e00d468483df03ae07d414c9202806b247c8ef883511c1002e0078009001a002c047814d006a00f419d86bf016604e408c8041019e1b2c06840418016023c01a803d0676003c35f800d029a02cc09c81190c32127c2ac800900ee459c52784bd008205aca0a827b00e60cd4142829d0d3a016c2f88107015e261a020c08f006a00f419d8077097a4e84527800f0d7e1b2c005800d029a02cc09c8119027e01041a2802d0aaa0aec0af811d0112139c1d3812d0d3e169c26b80a9036a0fe434385ab0d5236cc4b08d6c825b003c006802d0aaa023c01a803d029a02cc005833b0d7e010409c811900ee4e8425e8a4f0576057c08e817f066e4a1434b93b4823b10cc016800f0aaa05fc34e8337250a172426b81b3071e0fe46848d071a22299ca1a8d0e80ef002c0478035007a0cec00786bf001a05340598139023204fc01685590a9e15540bf807726b611f415d815f09ce0e9c08d86130d3a1a6494285a70b91046e39e825280ef002c0478035007a0cec00786bf001a05340598139023204fc01685590012153c2aa816b03f6046c19a80770d3e1a740e080890c2612dc273817b074e28dc2d380af06b5046e007803d0d7e156412c827b05d6070425b81548233156425d82bf0c7502ce0478035007a0cec005800f0ab2153c178869d0166130409686130e66030408e40b3811e00d401e833b001e0bc434e80b308aa))) (q (ReplayFast.packedGroup 6 0x20432b8053005a156451f851701ea18fc13d831322c5014eac5802d19a21564029407b81964cbc03b405382c605a40b3827b0339010602085f1006a0204005800f001205fca31808d04ae01ec4be885f12da05cc25684f301163d9c78f8f2d1e6e1a1415b895f01b601fc44981490e1e1e7c05b8053051609a41ff40b7805a25ac040929d02fa0ab44b880d90c32141c237407f84ae003c0bf812905c601fc348408b8be2095c4b68081005a00242a7843701163ccc78b91a3098655d419d8cd10cf1022e2f8825712da10dc045817f016e37c2045c081001e00242a7808b1e9902de2f8825712da10dc005897d09e600b44b580090a9e00342aa82b704661d243a28785227e1cdc3d380b701c20eac26d84cb0676109c261836306ce468c7a040e1810200b4004854f1e863c748d1856f098655d47a78cd1067502de15b84cf25c215940e3912b0cd20c1c1fa82a080f700d404085f10012518c02085f1296a08fc50a8f16808317c401a800b005a003c006855502fe02c412b803d0082014c046807b10ea25b405b8241048a3f847f8900d2006036c7fe936f200201948e487a1032a1b6a06dc0810012153c045d1a9234501ee01a85f1016200f4046800b04ae0104029843d0876155c01a808d010201ec0458656811b156421784d9012e10b2045c85f006a156403d833b0116144c28b863e81171864016896b0102003c006808b0a3e38fc0a088b712fe45bc06d816c8117156435d863e80f700b4004854f098612e41b391a32a464372020c5f1006a0204016929d008203d40af952f0c620472029c95b133217e44c6403d810212fc01e833b08ba45dc32b4041806a0204016855504fe09ec318852c807b12fc19d84d908b900d6005802d0ab200242a780350082014c18a803d02fa09fc13d8619066a0a7414d860f00f6059c19d849f011a03bc25a84bd2742016c06a81350b0e14c407e89ab12f6258c2bf808a811b127c2a785590c1e1864016800901c2023425a84bd2742016c06a81350a6203f44d595231b6d0386007817f1e7a3cc47918f751e1e0adc4d7886711de067c3f340a98152040400780e701e603846e940e7805a0dac7d690bd218e368c23380fd10f10386054810102fe03cc15b8d988153003c0bf900920620adc7fc407b84fe15649ba93a30c6d00f6029825b008200d4005802d0ab2153c006855502be03c41b5807b04ee00f4306811b01de03840548441025604a41d5813d0202039c00d92808203003c097907e81cf02a401680e7020208f4079896b1a5a36dc1e58dbe8203003c0bf8eb5206245247fc40f3833e1be2073c56f217902a6007817f1e7a350c7988f231e1e005c05440e180a601ec13b8041062a057c01680090aaa03842e481ab15d20152070c00902fe0bcca06805481533dd48a48e96807b0104029816301e201ec13b833b005a0dac0af80350aaa12f405482570e0611442e484d7036a0e3c1fc8d011a2200f42cd81f71a1102a6029807b04ee186402081630676127c01680f106d6057c18a803500161564004854f02fe183c09a80a9250a0bcc526940d00ae0fe42d58a67011502a60168053008203c41b580350016153c2ac860f026a058c19d849f02be036400485550b9202a402d80d5071e0a543e1810514ce1c244b5893f105a1b8c1de40a980a601ec13b81aa811700b4a91896b12f6258c14c83f70ef501ee020815f005a003c2aa807a80a70104016800f0aaa014c0b1815f01ee0cec23e807ba7821b62029c041006a002c00785590a9e05fc02984cb0256146419d808b0c1e01ec31d916708ea118c07784411e623dd45408f3d23a63d9203dc08b0082014c28c833b025604dc01a800b001e4f0403d8a3f0882046203dc54f0ab2183c016836b0472283425e813500f6042c06f89a7140a281c050c9710bea029a045c04100a6146419d849f025604dc01a800b005a003c2ac800d0aaa095c29485f108a2111c2198a3f2742459c27393c10472078404580a106563ee49b68f868143078400781df04d2269c5038a090cc24362045c863132e26644cd8983112a0b9c42e4053808200d4005800f0ab2153c006805304ae1834050833b088e12d425e93a122ce4f0411c8cf7169e08e400480e705f6077c1518997130a016c04588eb0afe372a050c55902d21494a5781470165014e0208035001615642a7860f00a614ec292851f295e10c411c80b308ba08ea029c04100a6002c2ac802d006a003c19d9447010e03849e0810701420dac21882390252039c0548cef097a077c38b9195037a0462070c559001218ec25b83b70431014e005854f0ab2183c2aa802d001a0eac020803502fe014c09f82b10e6a0cec050863b22ce03bc1ae8441101e2d647988f3d1eba3bec03294c88143127c2a785590c1e00b400793c1020e0dac2188239141a46bc09a80a905ce28145038a09114625c450085f525b5014e02085590252014c29294af0165014e02081290016153c2ac860f006a00b4006833b00a618e431d91670c1211d49d180ef06ba024c06e80a10d6a084a06ec17f1185014e094802d001e15649e0810706d610c411c80e7015233bc25e8717232a014c11e8118815300b41b5854f0ab2183c09a89e302150106016800f001a15540bf8041027605048b7808585c602141634041806a002c01685590012) (q (ReplayFast.packedGroup 6 0x9fc02283310e860a94154808701de08e46e8902f014e2a8c83e405d808a15642168035005a003c006855500ba131419d805102c633f407c829f055a12bc2e6405d808a1564216802d06d600d4005854f00ba0ccc19b833901720cec263807b8e6604340da805b8c1a016a02ec045007a00b42aa907300ab00b4007855502fe058c0b08622809f00b400785550b9217149e08cfc808b00d4016800f001a155425d833b0a3e144c28e814122de173201ec035005a003c006803d09760cec28f8513230614aa01ec035005a00f4262833b013a013c1f5403d806a002c01685590a9e003401e807f0102131c19d84fd00ee059c04e81410a561f4c28b804524be33f42d0933e808b00b429580dd00e6156430c863f06260df413d82c905d2036402a86c300ba01ec02288c113962674330842a80ff00f401a802d0ab201fc31d8637053e0c5c13d924d02be494428b833b0222022203fc02d001a022c03f8165012901fe0458313063601fa045c03d006a021c03f829f2a5e1ca203fc23900fd021e007800d2782471c35f407f8016317c03f803d006a15642a78087134e281404580c70c1a27cc2f980a6811728142ac854f0c1e0282043cc5f007a00b41b58035001a1e4419d805100ee059c04e820701ba06fc0a0853709b222840ef85d5232901fe016836b13de281c4e489990116286201ec02d06d6002c2ac803d00fe021c0be89ef140e27244cc8a190c76022e1b0861f02b1021e01e803f0e8600d4005802d0ab2153c2aa807f02fa18ec04385cd0472361c307808b02ce0cec26080ef1d0d022e0bf800f005a15542ac803d00fe05f431d80870b9a0c3416382e3007e1d0c6c382390b8a0dac01a800d012245bc3e981e5067604849c584d9016216540698a05114625c42fa86e4810f00b400793c1272245bc295407f807a00fc3a1802d06d600d4005800f0ab2153c62f815f17c233f49288a3d22de18dc3e9860f0a2e0cec19384c1021a044402dc68f01a900f601f874300e600d4005802d001e05fc263833b09fa023c0b386410a560c342df8d87058e0b24170803d02fa0ab406c861900aa1b0c02e807b008a258c46089cb11e6016c48f407b805a27c4464896b11f6016c493405d919e28244b8892d1202016e0b7815706120a3c106826e80ab00b44f789c9140e01162518470807b00d42ac8870806b00d4040807b007a06cc01fc00f02fe066201ec07b007a00d4040800b005a00242a7800d00aa0d9c02d803f067612e425f808d2346017403f80f5012a05f4022864b265e518c38d407f80ba002402d800f061a45bc0a3813101150176004805b001e04a409b8b490115011601a803f067612e403d8081055a03dc004805500b649ec389805d008900fe01a80810a76196403d8035010200b4007855900a600fc295808f22de16fc03f80f5093500fe01a808100a6002402a805b00f600b401f81af071e0fe422d8d0080ab00d402a8086811f00b4007800d0aaa059c048852b22de145c9b0408789860cec040802d1ab2196202ac07b005a002402a8087011e0c441869162811f003c0bf82c7066e4882043c0350102130c19d865900a6196c028807b001600b400785590a9e1554295809f1b0e45bc64286150a2e4e3488f85b680f700d4040800d00f60504043808f0676014c32c408f8102130c26b4087806a020404386410362086c0168ae0810f003403d8141005a00d4040800f010e0cec0b1816902ce149428f805304f60dac04786cd071e0fe41cb899b1322260c34986651b75023e0168e90810f003403d8141027e155401683ab007a00d4040800b001e1564004854f098612e425f84312346021c0479463029e192c1e093c115ba16dc516408f8102557400484c30a9e12fc8d1802d06ce12e400785590c2a035404b93c104fe2924052817714ce1a4c0478373039642da052c27f0012153c8d1802d06ce25b442f880b2a4619b421a4097805a130c1b384bf0972025c052858710be257c4b880df0151021e25c802d0a76003c2aa924d01ee1c8c35c407b807a00d4040800b005a002403f807b0256146419d84c3097e0234068808702ba54bc325825709ae06d4045408780f604ac01a8519067601fc01e800b010d022e00480d10ab2153c30a844101160354791819f1e1d021e00484bf01a2130c2a791a3005a0dac0078555010e17342e493c10c82192c02d825701aa23e43854087801212fc06884c30a9e468c040802d0632511c043827b03f6015c0d883f90116095c32583970d52218c4c680b51129022e00480d10ab2153c30a84411a8501ee01a807f010200b42ac80090aaa03d4045827b0156145c31f85cd0b8a190410f86cd00b60fac03d40ab806a01fc07a8081011609ec389803d005a003c2aa833b098612fc04680970d7e17342e28641043e135c29880af0da1022e0168171066600d403f80f5005a00242aa808b0a2e0c5c18d833b0e26130c2e486410156016c22d86a6812f0024261854f097e468c007817f0c961c847ed8f9f056e3eb2045c333006a01fc07a802d0aaa0104189807b0b8901fe289809680f700d432080810ab2002431f87130d9a02ac02d83f9008901060169162807b00d40408041097e0cec2f8865700a600f4004807b019e053c016800f001a05fc03f814122de0624163407f806a010425f833b0be2) (ReplayFast.packedGroup 6 0x2c01a841b007a002420b8057005a4944006855508260e9c0da83f902fe011c02086710bb2153c1ac83670c021ec44dc8833136a01e4a32404d808e01040058035083600f420b800900ae06d41fc802d24a205fc2d68d82808f00b400580350836494401e85bf008d01060058035083600f420b800900ae06d41fc85d9001a00b42aa8413074e153c1ac836710b6238c4a48945106a4be43d883d2807f002c20a854f0aaa05fc1494035801614f4016800f0a9e15540bf85c50b92521c18d933b007e01040af9285282200d2022c857105200ec4704041805a003c005853d0aaa17142e49487267600f4004817f0822105492880572aca0fe402080f70e461c32020c00b082a00f4208817f005a49442aa85c90012015cab283f90b8a003c29e9487267618bc386403f807a003c36480f4807b002c01680090aaa00f401f810f00821044209841500b217142e4831b1165010601e803f021e0104006810900160114ac7802d001e00342aa817f0b8a1724942831b058e4bf2022c02d0aaa002c20e804d0b8a172418d84f6808307ac005403f807a002c29e802d001e00342aa817f008200fc20d841301220e9c022848909ce050409d81af01090116006802d0aaa002c20983a7008a106c048854f0012105c1ac853d001e15640bf85d90bba4864311952b065e25cc34f94d90f3a03bc027854b048d013e016836705b10116005853d001e4bbc0058543001a050409d8743233d00fe020803d001614f4016800f001a15542e285c906361afc244803f24a210541d384e7230500fe01685550b8a003c2e4831b001614f435f862f0a8615642a7800d02fe44841009565024a00fc0a0813909ce030406183a70caa184c20892370b5603bc73d4041807a002c2a1853d005a003c2ac854f001a15540bf836b01f219cc020958f0822105c1d385c9281600fc1c6814114a6139a020c03d01f20104016836b001600340bf85dd083652e4048940b08b605fc2a780090016104c1ac85d903ce0b4c0e14041807a03e414f800b0a8619cc016836b0a7a003c2ac80090a9e00342aa817f009e17142e482790e4646dc2d5804528164a14a0882f3008200fc20e8247028204e406080c3085a184c8d184e70d3a1cc41dc844f01de166488c4045805a15542e4800b0a9e00340bf890f24a2096420a814f279a04e409d81c9063e06a2020c5ab005a0dac2fd93e31dad00f606c800b0a86057c075816101da00f40208337067200fc2ee8125009e002c016800f0ab2153c2aa817f0c3218ec3ab85c903de5594a088045082216cc34f83db00a23bac1698511123501462aa854f0b66003401683a706d6003c0bf8051027e132c7378e65167239141e5914c80a315542a785b300160fcc061812b100e01f2022c0b1005a0dac00583f3283e17c42f381b7008a0304061812b0e6201f4363805100ea20cc418882f105a516c15b813280a305d43ff800b07e626fc4e182d113750116016800b083a0dac29e800f001a04fc27383b90d3e1a243ac844f05ba1b0c37284fb2666052403a91550ec6076c2cc8a251389010601e802d01da0dac0b080eb02be002c1f98559001200342aa817f29720804020863b05764d1412c87570b9202c4164814f082e1764209941f036e0e9c2f8825103ce1d6406b8689045208249ca8145089e1c548aa86c30dca13ec371876304860262020c15f00a900f6076816101d6057c2ac803d0c7e0154005802d0aaa17742e2403d805a0dac005853d001e15642a7855502fe07041c585c9250a0804a08821b09ee104401ac5b30d3e06e2005c035008a016c02e800b01f2044433b400b80ba011401e8035001e15640068051267e18ec00593a300821afc197831125f9010629d94bd00f5002e02080450ab2017401a8051267e18ec01e800b001e00242a791210e06048495983570c1e14ec26280ef290e07948d1823908b2078408582a721a9014602d803d006a00b42aa817f022a045c19d8053250a014429283190b8a087c12c4051807a05fc029928500b600d408b833b00a20174022800b005a15642a7855500f618fc29385c509b206bc03b80c10186185492f823901de078439c910c80a7016c01a8117067600b4006855500a601fc37a813a80ff016c01a81170e6a0cea029c05b006a045c19d8115001615642a780c1029e030c30a807f02521494029851924be02ca03fc02d0aaa173403dc00f001a05fc0f98517239d017601e802d0aaa1ae401a829f00b6003418b827b022203ac19d8517028204ec01f854680b7011401a855900ba016c94786370c760c5c9c3405b80ba00b4022803d001a155415d805b00f60cec02980f90282145c35c407b808a156403f842d005a0dac01a800b0a9e131c262807a80b701142ac807f085a00b41b580350016153c01f94b901020cec26384c50e66043402d4081807e01fc022805d057600d4004853b00a6049407c80e30a8e035a03fc04500ba0aec016803d006a00342aa817f098231dc19d80c300a601dc09d80f9007e145c356405d808a00d402e84c1067601fc0b180f90ce60a7c15680c300ed01fe260835522da1d0c03b405d805a011401e80350016003c2ac854f00ba09fc947860d00fe45b4091853b0d2a06d411c82892782521c197833304aa02b4077845b1bd101fe2a78559001600d402e928f0c1a)))) (q (q (ReplayFast.packedGroup 6 0x12e01880b701c2012c031849301ca038c72b40e5816e00c4070804b00c6124c01a872b047a03948a381d5264a14ca072c0e52119012e05b80e1047a00c405c804b00c21b5c72a872b2a8e39b2025c65d0a6639546498c910b2201b42d28e6b012210e43d087772776108c97b835309fe13ac25183fd009503963af932481c302dc05c80e129e24694071c1f700c200c401a926325d21cbc0238181045e065a070d1a1017214cc03693250ad2075473680630a6a344403b85ea81bf370c03b90f681bb4c940ea853481b715a42a440d18b1217a435894ad01a1026e19e809a81b33d1c7a980411a81035e2ef8ee881ab08f4a1940d38ad2367a068c6b10bd21624350867a819f15842ef40cd8ada442a063c33f00aa031a065ce7b1c9602a468840c7a196446495c931722363f4c04385de807b17a401e400f8762003a061c23d008d0306783801d201d02ee2b794b6817315bcac480aa816f15a472540b5a77e3db2059c6d70e9208fc90e9132815f15a46f240ad83ee16a2055c5691cc502a611f808a814f50e40c3405b9b66016c7a940a58e561d249df406b80d61e241eb40a180d207f49c2409f859a110a04ec4cf00c6453a04dc0230021017619f805c8133133c8a74097804e0256031878681231cb43a593be811f0cf4046c56300e9022e0158616811308f411840878922501426f936504ee46a2004c00904390216004822281030024404407f8012559a03ec009239901ee004834080f3002414040778012533a03ac009242901ce00486dc80bb0024975405b801247ba02cc0092585015e00491ca80ab00248ed405380120332008c00900210146004855c809f011c026c18f032a510a023c01f008b449c0c6925c8083008c141838314ba0d9a01fc00924fd00f6004878280770ac40ea81cc806b00c4a7f402d886e007c11f94692ab1003e011838306d211b42458a50801b005c0cf82692885002e19d83e92879002601d800900160034208841500b2104c01685550fba002c006803b0822002420a805717060162006c03b006a002c29e802d001e00240068555074e00fc020803d0b2a01140fd8adf07b61a7c17592370d320b9419a813f0366139c77f832128d5011601e8595005a00fc2aa85c90b8a0c6c007817f250a504434f83da808300b401f85550b92171418d803b06fe002a01ec02d007e15542e4854f02fe011c01f802d001a15541d3803d006a003c2a7817f0b6639347228e0d167239bc71a8065286100fe020803b801600ec20d8413036a105c2ac854f0aaa00fc41b88f70ffe26da01fc03f0012002c01d841b001a104c2ec8adf036a105c2a78359005a15541d38b47123e2344470403f8012002c01d84130bb22b7c0bf802d036a105c2a7835906ce013201dc1b5005a15542e285c90636002c004854f02fe00ec3ab8419082a0d9c1ac803f279a01141ed804d900e23cc4708d131c2e0dcc72c4045801e003491b814d027100ee007800b0a7a00b42aa85c90b8a521c01a85430ab205fc01d916d251e0ce419a82850e860a9414f863b008a078c02784110a1e1f64026404f801e153c2aa85b30d3e0f6c403404d806a00ec947800b0a8645b41428743054a0a7c08f802d0aaa172489080450a620034048815301f6003c29e85c5290e156431d846300ea18b401480e50e02153c9dc8a530c020e3400c85ab0daa0194736404580160fcc483882511d623bc48488e702ea085c17b82cb27f100ee01685550b8a172418d8035001614f40bf803b288e1abca08804d008a214c31484110799013601685550b9200d4005817f0b8a0c6c00792852822153c1fc84110b661a7c1614045805a15542e285c9063605fc01d9411250a00d4005800f0a9e013420885b30d3e0f6c6958da11aae365c6e786111b0900ee005802d001a1554022803b074e10441fc804c80770114005804f07f2104401685550b8a172418d8035001e153c0bf80750a620694028826900a60adc01d82c7029a0b842d783db1c69014e007805280a3069401a800b005a003c1fd934d02fa0dac028803b056e014e83d81a71fdd00ee418803b10cd01460cf81a309e9013e022800f001614f401685550b921714a4386a3006a4be403a85310f5e0194028836b090a118c254805304d2013c8f68dcc80a7019401e800f2752125c6c540518f5e00d429880750fea014413485b480a300f4007804f275245ca027c03d001e06846ba9172809b00b42aa85c5006a0d9c29887f5005a0d9c01a800b0a8614f4007849d009a02ec391887d132a037c501404d805a0d9c01a800b0a8614f4007849d0afa02ec391886b130a037c4df4045801601cc01685550b8a172401a85430a7a0fcc4838825042e011498a809b0dde1bdc3c687db0ba61654026841106ce16ac3c580bb1201013656f83cc808b2094483800b0a9e15540bf83f9082223dc0bc8045008f4f3456f403d801607bc48c81ef005a155401e85c90083002c00484170836049c90c8056807b07bc01e81b5006a002c2a1802d0012153c2aa817f0b9217642ee85cd082e106c20993a307f20d6422d916d009e0cd40f1403d83de002c01685550b92105c0168367006a12542b485b4806b002c01680090a9e00f401a84170836104c1b3835900ae49440da83f9008e0104026805111e6209447d80791a4a0dc46914051809a) (q (ReplayFast.packedGroup 6 0x30e9e980c5014102f680c8005220502ae7fa8005213d02a615b91288147028c71a408d867e023204fc0d10ad2562486080d12a3a15a404f80a9002e00ac00280650f0e133c86840a980a6431204fc0d12b12002c069406180ca018476940858ff60f82040d2a71b524a9c00a8f4280ef00c40158d1680cf15bca66400980ce0022019c02b00663572034c07700d2422203cc4cf294900260af833f24260fb4004407780ca395203ac031005634c2037c065056e020415b806525560644974405d80ee002a025c5690f6d00960318de48007000c003c0052a35000e001805301a1000e04f8003004a001c025806e800f000c0038581011e01c2003c05d000e033a02ec0072a36002cac685690109001e0018561004a0cf402e858507761ee402586eb23ea46cc33a9589000e0dec32883e50746176c28b83e10b9a502c10080790c790176a7980030ac20cf42c0805d00ea01c202ec0030152158402e80d08153000c0548561067a160403a80da8153546c00180c329e215bc05480ab0ac2009405e80cd005e15a48f0921681531ff474480cd0ad243440548dcc81ab15bca6a4003800603462b780aa800756240018532810b420c85580850151000ea8d85691cf215a404280032366255c1e1408580be0212001c00b1cfe392c0ed80030a6a372202ed24f00ba4a9430485ee817b4a9405e93a12779033e2b794c280fb005c2a2406b80fa01aa061c061018503361ca800a803b00742cb40cb8996193202cc01f00b101be037824c8193075415885a2818b075415891e28033358400c8ff2818701946f0407780de01da05ec3e9091902e600f801b1e8101fe1da807e8167562400540b1887602f2057c00f1c4d02b601480271bb6024ea698e0480ff007c03192ba80771cbc0cb81ef007501260298e730ad2026a005c00b016e002c714402380c6377a005c00b29e2002c7174021887251a2005c00b07060084a0280708043002c1c192a524260a0c30480230706014c141809306cd002e00580b1009201fc05780b3004200740568e1c80430cfc6f280211bf902ce70e801f01c501fe03f800a809302cc058800b0a6601b403b8569009238740568dfc816702c400580b300da01dc05c800f00a6378a05cc03100c6014c70d80c31bf502ce0578053214502c672b80af8ad2002e005956c814701cc71b40938a3649f42a1809280174e24a58800a8137014c718409389760c8a040c195032645ca03fc05329e501f60328e2680d729b481d406980ca38f202dc05b047a01a201dc72b0e92060c01d823480d309047f5405b9e0208fc79140599b1e005c7f9405787920db43b8834a80a70b5c038404b8ac201aa024c01f292500d607f8620801f163400740218042015a007c33f24120fb4909806903fa4f7c04981cf082e01249ec40058ad2001400d801f006a39cc72b844d1bf900160028569001e1694721400f800a15a401a800f192e428a002c56f000a15a405c90f1006a44242f69583019900162b78569006a003c0028067009600ac01980df0686138c94d808100fa3552025c00f000a15a401a804b1ce60d0c271807d2535012e002800f00ce02c40328569016e00d473983430bda138c962929b2a7a020425a81b500960164ac1847f08e6014c06280c904fe194c19d932b027e0abc0b282b10582096405185cf0125012e02d80a921fd00162b48035001e0014739834300950016032856900fe0014019856d0135001605b856900ca01fc007806700ca37f436a8701000a1bec94d8433258a118c11e947b017e02bc04dcfbf109a3f5203fc569016e00d47e680d51ec1013e5ad91268097138c94d807d00fd0026ac78008806b15bc2b4800f0096013c034809b0b2200d4731404f8ad2012c05c8e6d009e0cf47218065019601c42b185de809f003c059804b8096003c64b85691cae15bc05b80d11c86013c11f80ad00ca398c0078dfd1cf617940678d110a6a076c05a40cf80ce01da063c23d0872517a05ace631cf200dc02e403580d207f41f692a5006902ce033809a80fb015c064807c815f050c13480e9265500260af8008809f019402740ad847a013407040a781ca0382043c23f0099015611f80a6806b4c44049400f815e15bc0078055006a006c2b68087089a53ca043cdf71bf62134701400f8ade021c20f8055006a02e40fb8017003653c42b4856d1cfa398c6fe8d11001e0e0c141836703a6122c1e483d907360dec94c408780aa00d419e801b0026021c299809f80da0212043d3351be1015601a804b8ad247f201ac055006a012c05b94270ada027c0328087005600cc6f58dd709423402043c33d0dae1d242b4936301ae162404780871dce4c5c754409f817200d476e4055806a15b4a888569264a0b142c880350096015477440358ade012c01a809f00c200c436b873b0e9215b42b480ad1cfa00f42c480c6813f15b40308031067a1b5c39d8569015a43f40679100806b03440318031009602dc01a872b0e9215b404f859100da0b1499285690166037407380b500ab00f402a40b58b22372c03b80b481cf0cf487f856322d1027e03180350e9200c432e8c89007e4fec11f926b2246449c12e819b0342337404f40d1817253c202ac05501a103960ca818f0df1012e02580ae81c310e411e80c3069e1cac3a49436813f08c41198263013d) (ReplayFast.packedGroup 6 0x546c0018007001a01240538003000a00042b48f6f00a6000c003800d0092000406692a7004200540388345067e15a40378023001e163401780090052299c21a942d033e09a4a7f803a805301cc7b48e9500c60142011c56900023cba010c007009252ac0104009808e018c00440218006001c00680050002033495380490ad2008403192831edd00860008626802b00340388005000203349538049280a0db400a94d3004201dca53834d0db61dcc031913d23923a6a010c021047e0054006807126760f240028001019a4a9c024833f0ad2534c03b802300e63da474a807f1a81008e744809d2859008600a8001001a01c42b4804d008e018ca698e94802b0034038940506da000406692a700420122006d51b002a56240058001068a02042b6800d1ebe370411e8022801b0034ac48569000250141b68f5b2a360054ac4800b00020d140408021847a10e401087d70e920092006d51b2b12002c2b480291f8e08f42b4800d1b7900a62b480011eb500960c68088804715d4010872a802b562402994c4800f0124003958929e2000a004c0011d1a003468b40078006546c0388005019a15a400080071b9a3dbc11e800d01163f5ca698014800f001c001951b00e203342b48001001235042c3802b002e01bc797800f0b1a3a540468063009d0026a8d8569003601bc0048015001e390a00ac5690049002602b951a800f000ca8d80cd0ad200046d5800700de42347a38601001e039411e912700c63b32003c0cd000236ac03880051b623d34004819f047a449c00680631f76534c7684003800638ac01195710072001c71d80152ae20194a708048804700447134015800237ba003c0011bde0264001957100b238bc0088037000e41040148fde800f55c400a809900b2002c01b8e2f000e0d246c28fe9018e41da00ac099000655c402c8e2f1fc600a401b905c800f014c04c8003000255c402c8e2f0086001c82e80291fc5001e21c8dee800701b4716951b00025624717800b0092001c001805b1c6e01c406d8619002a448c89386d70daa497495482cd0b0e08343f186fd05ee10ec2fe80b10aee1a6a00ad58900e2002c0568d088007014c00080030ac601b478d80411a6e3c7c0088f151e02005cac4803f1c5e38ec032803d00e1000e001806d002a008c243833d00e641aca3b8fe4802b008c2b1833d00e201cc0208049002a01f46af4015ab1238bc00380150079008e2b1801100da40e40208d77002a00fc71d803900a601b40089039000e01046bb903d242e02b481f4007872a00440354003807e38ea000d51b000e00640018001003e00142b494f100de39fa000c0010a66000e02980071c22007c0008013000638c402e8d091c525624717806b00e200a471a8037010d0066ac48012800f000c71580030026001cac48e54800f0e540018013000201240058023000e424c00c8d8f099e00ac1ca80690f0d008e0098395001615a4001803500de404c0028e5c8003014c0098003002215a400090e72b120044a8d85690006003c01691fd004500b600880311d99008e008856900064394008951b000a15a40018023099e43ba011c095001e00442b480031d99000600980490002004cac494f1002100060099589001e0044a8d85690002001403880251bca00c473d835f0bc639fc02880b48003002c00f8011000a008c11f8001008e018ca33802c8047008ca828e5280270344ab840038006024c71680b30025024e001956e8027004ca8d40879c7600f60569216802701c404380031a1238cc2b38e2d000602b4ac48e2f0022389c5368017002615c471a4013800600f4009408780060262029c053273e15bc043407da8ee3612036c56f2add0046ab780108027485c71d4011aa3638b419f809300da004403e8013013501f6036809900b238bc26584cf1c764c94162807d029e04fa049c06d013e38ec99282c5012e132c049813e812f01647178e2d0132003c6ed80630b1a002c19f80110026025a04fc0591c5e38b404c800f1bb6018c2c6800b067e004400984cf012f025c1d28d79014a34da04dc0591c5a002c04c8e2f1a12025c0694099810e38c2049c2ed00f9021e029957080b355bc062401980b20062041c0b9018101f601b81ec80eb452404f40018002021a026c0010099015e00d80e5242d00e6ac48e2e805316541ca800b00e249b401c81bb00ca1e6c0ed81e7078a06d45bd860101524a4406e80291b16123c0e240398072015c03f80af1bb5015e0388395001649b4029835f206e032404b80cb08bd00a6038807f0da6376c0148092807301c41ca800b24da35dc6bd800f076a376c0318057005e1b4a013c039002e019401380751c65009e02994d3267641348248ddb0792009c04c803720a501d604d8e05002e0cfc03280290db61ddc03a9045209a00f490b905280eb005c1bc930d014500e60ed803900ca412c03a807d29a6376a03acf891af251bc8254051803e0ed4041403780a20d7c003803680a301d4ab780378b061654716833f00e217a401b805081bb0ed48b592110739015e99d80572809036e00d80171a6d035e2b795892135034e0078dda80df01bc04f40a1a76e0282021c4330086417a064d055001e3ae2062d5891c59030e11f80c280eb00145424033814203249e940098012562400580748013562400580090065))) (q (ReplayFast.packedGroup 4 0x8f4002806d000e000c00f801d001a033c2c7858d00660354879808f21b5003600e8017001a002411e800f00be006c002806d000e000ca3b8e5f0b16203473283e30776012a00ec0150dfe44fc00b87e5003e0034004823d001e017c00d800500da001c001801d0042018484a40218b160f8c025802100ea508a010c58b0206023c06b40178012000c3968016802b0024001872b0e92005200ec00d001208f4007805f000a01b400380030ad2163404880a50f421f9437f8487003e0084878801d292d008672f807b1ccd007e0068009047a006c00185690ada10eca5280b1017e17f42ff84cd2812198c3f5805522aa052a006c0530006001c05d400580a6000c004800500da0004003800d1ea243ec00d823d001e01bc031909701423b52006c00100da001c00694cd000500360048003001a1e643d08725002f1d2c00ac02528f900360368007001a005403c8e66802b01b40038001000605dc00480051eb2441c00d800f00ca018c05580c31db5003e004801b00060134022400d800601b40038569017a00240038003099e003400780010006001c0368083001215a4067806721be039411e86ab0066018ca11400f8006001c004800d0ac60cf404280ce801b15a4036800100de02e400f80170036158c06c400980da001c1cc8002800f) (q (ReplayFast.packedGroup 1 0x546c00880050006006471780130016531c0138d78800b000c81a400180da00040018569000e3d4c001806d000e15a405e80170fca005489f86ff0012) (ReplayFast.packedGroup 0 0x1016e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41306 : (runProg 6 (evenMask 217) (s41306,get4 s41306 0) p41306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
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
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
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
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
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
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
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
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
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
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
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
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h6 h9 h50 h51 h57 h67 h70 h73 h77 h82 h83 h89 h110 h116 h119
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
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
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s41306 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R (R Z7514 u82 82) u89 89),(R u1 Z3 1)⟩,⟨(R Z1195 u83 83),Z4674,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R u48 Z2045 48),Z5587,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2973,(R (R Z6914 u6 6) u70 70),Z2973,Z2973⟩⟩,⟨⟨Z328,Z4114,(R Z7632 u83 83),Z328⟩,⟨(R Z1411 u83 83),Z4934,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2227,(R (R (R Z6045 u6 6) u70 70) u82 82),Z2227,Z2227⟩,⟨Z3158,(R (R Z7028 u6 6) u70 70),Z3158,Z3158⟩⟩,⟨⟨Z587,Z4290,(R Z7785 u116 116),Z587⟩,⟨(R u32 Z1578 32),Z5092,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2403 48),(R (R Z6713 u6 6) u70 70),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3427,(R (R Z7202 u82 82) u83 83),Z3427,Z3427⟩⟩,⟨⟨Z894,Z4468,Z894,Z894⟩,⟨Z1846,Z5326,Z1846,Z1846⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z6811 u83 83),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3661,(R Z7313 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3982,(R (R Z7546 u82 82) u116 116),(R u65 Z63 65)⟩,⟨(R u96 Z1238 96),Z4734,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2084,Z5638,Z2084,Z2084⟩,⟨(R u51 Z3016 51),(R (R (R Z6956 u6 6) u70 70) u82 82),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z386,Z4164,Z7665,Z386⟩,⟨(R u96 Z1446 96),Z4960,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),(R Z6118 u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3210 u110 110),Z7056,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z614,Z4332,Z614,Z614⟩,⟨(R u32 Z1630 32),Z5141,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2435 112),(R Z6737 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3465,(R (R Z7221 u83 83) u116 116),Z3465,Z3465⟩⟩,⟨⟨Z993,Z4518,Z993,Z993⟩,⟨Z1899,Z5375,Z1899,Z1899⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6834 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3706,Z7341,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z161,Z4030,(R Z7573 u83 83),Z161⟩,⟨Z1317,Z4779,Z1317,Z1317⟩,⟨Z2159,Z5679,Z2159,Z2159⟩,⟨Z3052,(R (R Z6974 u6 6) u70 70),Z3052,Z3052⟩⟩,⟨⟨Z497,Z4214,(R (R Z7706 u89 89) u116 116),Z497⟩,⟨(R u77 Z1502 77),Z5001,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2281 112),(R Z6361 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7104 u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4374,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5200,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2476 112),(R Z6758 u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3542,Z7248,Z3542,Z3542⟩⟩,⟨⟨Z1050,Z4568,Z1050,Z1050⟩,⟨(R (R Z1972 u70 70) u110 110),Z5416,(R (R Z1972 u70 70) u110 110),(R (R Z1972 u70 70) u110 110)⟩,⟨(R u119 Z2823 119),Z6861,(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3760,Z7368,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4072,(R Z7595 u83 83),(R u1 Z206 1)⟩,⟨Z1369,Z4915,Z1369,Z1369⟩,⟨(R Z2188 u110 110),Z5759,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3109,(R (R Z7002 u6 6) u70 70),Z3109,Z3109⟩⟩,⟨⟨Z531,Z4254,Z7736,Z531⟩,⟨(R u96 Z1547 96),Z5060,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u77 Z2339 77),(R (R Z6509 u89 89) u116 116),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3333,Z7155,Z3333,Z3333⟩⟩,⟨⟨(R u77 Z762 77),Z4428,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨Z1770,Z5236,Z1770,Z1770⟩,⟨(R u113 Z2554 113),(R Z6794 u82 82),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3614,(R Z7272 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z1130,Z4618,Z1130,Z1130⟩,⟨(R u119 Z2015 119),Z5464,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z2892 u116 116),(R (R Z6893 u6 6) u70 70),(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z3847,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R (R Z7519 u82 82) u89 89),(R u65 Z22 65)⟩,⟨(R u32 Z1209 32),Z4690,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),Z5597,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2988,(R (R Z6925 u6 6) u70 70),Z2988,Z2988⟩⟩,⟨⟨Z335,Z4124,Z7644,Z335⟩,⟨(R u32 Z1418 32),Z4938,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2231,(R (R Z6053 u6 6) u70 70),Z2231,Z2231⟩,⟨Z3180,(R (R Z7035 u6 6) u70 70),Z3180,Z3180⟩⟩,⟨⟨Z593,Z4302,(R Z7797 u116 116),Z593⟩,⟨(R u32 Z1582 32),Z5101,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2407 48),(R (R (R Z6718 u6 6) u70 70) u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3436,(R Z7208 u82 82),Z3436,Z3436⟩⟩,⟨⟨Z941,Z4478,Z941,Z941⟩,⟨Z1859,Z5343,Z1859,Z1859⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z6816 u83 83),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3672,(R (R Z7321 u83 83) u89 89),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3990,(R (R Z7555 u82 82) u116 116),(R u1 Z90 1)⟩,⟨(R u96 Z1245 96),Z4738,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2110,Z5654,Z2110,Z2110⟩,⟨Z3026,(R (R (R (R Z6960 u6 6) u70 70) u83 83) u89 89),Z3026,Z3026⟩⟩,⟨⟨(R Z401 u70 70),Z4182,(R Z7673 u116 116),(R Z401 u70 70)⟩,⟨(R u96 Z1456 96),Z4979,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2253 48),Z6205,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3233 u55 55),(R Z7062 u116 116),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u77 Z647 77),Z4342,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1637 32),Z5158,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2456 48),(R Z6742 u116 116),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3493,(R Z7227 u89 89),Z3493,Z3493⟩⟩,⟨⟨Z1008,Z4534,Z1008,Z1008⟩,⟨Z1922,Z5381,Z1922,Z1922⟩,⟨Z2775,Z6840,Z2775,Z2775⟩,⟨Z3718,(R Z7346 u89 89),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z180,Z4046,(R (R Z7581 u83 83) u89 89),Z180⟩,⟨Z1329,Z4793,Z1329,Z1329⟩,⟨Z2166,Z5697,Z2166,Z2166⟩,⟨Z3078,(R (R Z6981 u6 6) u70 70),Z3078,Z3078⟩⟩,⟨⟨Z503,Z4222,(R Z7716 u89 89),Z503⟩,⟨Z1519,Z5012,Z1519,Z1519⟩,⟨Z2292,(R Z6381 u82 82),Z2292,Z2292⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7123 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z694 u13 13),Z4386,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5212,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2507 113),(R Z6766 u83 83),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3560,Z7252,Z3560,Z3560⟩⟩,⟨⟨Z1070,Z4582,Z1070,Z1070⟩,⟨Z1977,Z5436,Z1977,Z1977⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z6871 u116 116),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,⟨Z3764,Z7374,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4080,(R (R Z7599 u83 83) u116 116),(R u65 Z232 65)⟩,⟨Z1374,Z4920,Z1374,Z1374⟩,⟨Z2205,Z5797,Z2205,Z2205⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7007 u6 6) u70 70),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z538 u9 9),Z4264,Z7752,(R Z538 u9 9)⟩,⟨(R u96 Z1557 96),Z5066,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),Z6541,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3359,(R Z7161 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u77 Z766 77),Z4436,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5248,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z6798 u82 82),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3618,(R Z7278 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R Z1145 u70 70),Z4630,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u119 Z2020 119),Z5472,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2930 113),(R (R Z6898 u6 6) u70 70),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3858,(R (R Z7496 u82 82) u83 83),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3882,(R Z7524 u82 82),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u32 Z1216 32),Z4706,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2067 112),Z5610,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2995,(R (R (R (R Z6946 u6 6) u70 70) u82 82) u83 83),Z2995,Z2995⟩⟩,⟨⟨(R Z348 u67 67),Z4134,Z7650,(R Z348 u67 67)⟩,⟨(R u32 Z1425 32),Z4946,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2235,(R (R Z6069 u6 6) u70 70),Z2235,Z2235⟩,⟨Z3189,(R Z7042 u89 89),Z3189,Z3189⟩⟩,⟨⟨Z600,Z4314,(R Z7820 u116 116),Z600⟩,⟨(R u96 Z1602 96),Z5121,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z6725 u6 6) u70 70) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3452,(R Z7213 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u51 Z954 51),Z4494,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R Z1869 u116 116),Z5352,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2725 113),Z6820,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3683,(R Z7327 u83 83),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4006,(R Z7565 u82 82),(R u1 Z100 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4768,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2135 u73 73),Z5663,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3032,(R (R (R Z6964 u6 6) u70 70) u83 83),Z3032,Z3032⟩⟩,⟨⟨Z459,Z4194,(R Z7688 u89 89),Z459⟩,⟨Z1466,Z4984,Z1466,Z1466⟩,⟨(R u48 Z2260 48),Z6225,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u119 Z3248 119),(R Z7083 u82 82),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u77 Z654 77),Z4350,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1644 96),Z5172,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2460 48),Z6747,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3510,Z7235,Z3510,Z3510⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4546,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1927,Z5385,Z1927,Z1927⟩,⟨Z2782,Z6847,Z2782,Z2782⟩,⟨Z3733,Z7353,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z186,Z4056,(R (R Z7586 u83 83) u89 89),Z186⟩,⟨Z1352,Z4906,Z1352,Z1352⟩,⟨Z2176,Z5719,Z2176,Z2176⟩,⟨Z3094,(R (R (R Z6990 u6 6) u70 70) u89 89),Z3094,Z3094⟩⟩,⟨⟨(R Z507 u73 73),Z4232,(R (R Z7722 u89 89) u116 116),(R Z507 u73 73)⟩,⟨(R u32 Z1523 32),Z5020,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2316,(R Z6402 u83 83),Z2316,Z2316⟩,⟨Z3317,Z7136,Z3317,Z3317⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4402,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1749,Z5216,Z1749,Z1749⟩,⟨(R u113 Z2515 113),Z6770,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3566,Z7258,Z3566,Z3566⟩⟩,⟨⟨Z1093,Z4594,Z1093,Z1093⟩,⟨(R Z2002 u55 55),Z5445,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2862 u55 55),Z6881,(R Z2862 u55 55),(R Z2862 u55 55)⟩,⟨Z3826,Z7381,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4088,(R Z7610 u83 83),(R u65 Z239 65)⟩,⟨Z1380,Z4924,Z1380,Z1380⟩,⟨Z2214,(R Z5973 u82 82),Z2214,Z2214⟩,⟨Z3137,(R (R Z7014 u6 6) u70 70),Z3137,Z3137⟩⟩,⟨⟨Z557,Z4272,(R Z7770 u116 116),Z557⟩,⟨(R u96 Z1561 96),Z5072,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2359 48),Z6561,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3393,(R Z7175 u83 83),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4446,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1821,Z5261,Z1821,Z1821⟩,⟨(R u51 Z2633 51),(R Z6803 u82 82),(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3635,Z7284,Z3635,Z3635⟩⟩,⟨⟨Z1149,Z4646,Z1149,Z1149⟩,⟨Z2025,Z5480,Z2025,Z2025⟩,⟨Z2946,(R (R Z6905 u6 6) u70 70),Z2946,Z2946⟩,⟨Z3862,(R (R Z7501 u82 82) u89 89),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3886,(R (R Z7533 u82 82) u116 116),(R u1 Z39 1)⟩,⟨(R u96 Z1229 96),Z4722,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2074 112),Z5619,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2999,(R (R (R Z6951 u6 6) u70 70) u82 82),Z2999,Z2999⟩⟩,⟨⟨(R Z377 u6 6),Z4150,(R Z7654 u116 116),(R Z377 u6 6)⟩,⟨(R u32 Z1432 32),Z4956,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2239,(R (R (R Z6080 u6 6) u70 70) u116 116),Z2239,Z2239⟩,⟨(R Z3205 u110 110),Z7051,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z607,Z4324,(R Z7834 u116 116),Z607⟩,⟨(R u96 Z1606 96),Z5129,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2431 112),Z6732,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3460,(R Z7217 u83 83),Z3460,Z3460⟩⟩,⟨⟨Z989,Z4506,Z989,Z989⟩,⟨Z1880,Z5363,Z1880,Z1880⟩,⟨Z2749,Z6826,Z2749,Z2749⟩,⟨Z3697,(R Z7332 u89 89),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z141,Z4016,(R Z7569 u83 83),Z141⟩,⟨Z1309,Z4773,Z1309,Z1309⟩,⟨Z2145,Z5671,Z2145,Z2145⟩,⟨(R Z3047 u115 115),(R (R (R Z6969 u6 6) u70 70) u83 83),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z475,Z4204,(R Z7695 u89 89),Z475⟩,⟨Z1488,Z4993,Z1488,Z1488⟩,⟨(R u112 Z2274 112),Z6285,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u119 Z3252 119),(R Z7097 u83 83),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4362,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1652 96),Z5193,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2471 48),(R Z6753 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3522,(R (R Z7242 u89 89) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z4558,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z1953,Z5402,Z1953,Z1953⟩,⟨Z2786,Z6854,Z2786,Z2786⟩,⟨Z3741,Z7360,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4064,(R Z7590 u83 83),(R Z190 u67 67)⟩,⟨(R (R Z1358 u82 82) u89 89),Z4911,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R Z2183 u110 110),Z5738,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3103 u116 116),(R (R Z6996 u6 6) u70 70),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z512,Z4246,(R Z7732 u89 89),Z512⟩,⟨(R u32 Z1533 32),Z5041,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u77 Z2334 77),(R Z6445 u83 83),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3326,Z7143,Z3326,Z3326⟩⟩,⟨⟨(R Z747 u13 13),Z4418,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1761,Z5225,Z1761,Z1761⟩,⟨(R u113 Z2519 113),Z6776,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3591,Z7264,Z3591,Z3591⟩⟩,⟨⟨Z1100,Z4604,Z1100,Z1100⟩,⟨(R u119 Z2009 119),Z5453,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2869 119),(R (R (R Z6887 u6 6) u70 70) u82 82),(R u119 Z2869 119),(R u119 Z2869 119)⟩,⟨Z3830,Z7395,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z310,Z4098,(R (R Z7621 u83 83) u116 116),Z310⟩,⟨Z1405,Z4929,Z1405,Z1405⟩,⟨Z2223,Z6023,Z2223,Z2223⟩,⟨Z3152,(R (R (R Z7022 u6 6) u70 70) u116 116),Z3152,Z3152⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4280,Z7780,(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1574 32),Z5081,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2363 48),Z6593,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3399,Z7181,Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4454,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1834,Z5315,Z1834,Z1834⟩,⟨Z2645,(R (R Z6807 u83 83) u89 89),Z2645,Z2645⟩,⟨Z3654,(R Z7308 u82 82),Z3654,Z3654⟩⟩,⟨⟨(R Z1172 u55 55),Z4662,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u48 Z2038 48),Z5494,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2965,(R (R Z6909 u6 6) u70 70),Z2965,Z2965⟩,⟨Z3869,(R Z7509 u82 82),Z3869,Z3869⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R (R Z7515 u82 82) u89 89),(R u1 Z4 1)⟩,⟨Z1201,Z4678,Z1201,Z1201⟩,⟨(R u48 Z2047 48),Z5588,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2983,(R (R Z6915 u6 6) u70 70),Z2983,Z2983⟩⟩,⟨⟨Z329,Z4118,(R (R Z7637 u89 89) u116 116),Z329⟩,⟨(R (R Z1412 u83 83) u89 89),Z4935,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2228,(R (R (R Z6046 u6 6) u70 70) u82 82),Z2228,Z2228⟩,⟨Z3163,(R (R Z7029 u6 6) u70 70),Z3163,Z3163⟩⟩,⟨⟨Z588,Z4292,(R Z7786 u116 116),Z588⟩,⟨(R u32 Z1579 32),Z5093,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2404 48),(R (R Z6714 u6 6) u70 70),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3432,(R Z7203 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4470,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1848,Z5330,Z1848,Z1848⟩,⟨(R u113 Z2712 113),(R (R Z6812 u83 83) u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3665,(R (R Z7314 u82 82) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3984,(R Z7549 u82 82),(R u65 Z65 65)⟩,⟨(R u96 Z1241 96),Z4735,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5642,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3017 51),(R (R (R Z6957 u6 6) u70 70) u82 82),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z389,Z4166,(R Z7667 u116 116),Z389⟩,⟨(R u96 Z1450 96),Z4961,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2247 48),(R Z6146 u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3211,(R Z7057 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z616,Z4334,Z616,Z616⟩,⟨(R u32 Z1631 32),Z5147,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2436 112),Z6738,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3467,(R Z7224 u83 83),Z3467,Z3467⟩⟩,⟨⟨Z999,Z4522,Z999,Z999⟩,⟨Z1918,Z5376,Z1918,Z1918⟩,⟨Z2762,(R Z6836 u89 89),Z2762,Z2762⟩,⟨Z3708,Z7342,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z165,Z4034,(R Z7576 u83 83),Z165⟩,⟨Z1324,Z4782,Z1324,Z1324⟩,⟨Z2162,Z5687,Z2162,Z2162⟩,⟨Z3054,(R (R (R Z6976 u6 6) u70 70) u116 116),Z3054,Z3054⟩⟩,⟨⟨Z498,Z4216,(R Z7710 u89 89),Z498⟩,⟨(R u77 Z1508 77),Z5005,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2285 112),(R Z6365 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7105 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z671,Z4378,Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5202,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2481 112),Z6761,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3553,Z7249,Z3553,Z3553⟩⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z4570,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R (R Z1974 u70 70) u110 110),Z5432,(R (R Z1974 u70 70) u110 110),(R (R Z1974 u70 70) u110 110)⟩,⟨(R u119 Z2833 119),(R Z6863 u116 116),(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3761,Z7369,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4074,(R Z7596 u83 83),(R u1 Z207 1)⟩,⟨Z1371,Z4916,Z1371,Z1371⟩,⟨Z2189,Z5764,Z2189,Z2189⟩,⟨Z3115,(R (R (R Z7003 u6 6) u70 70) u116 116),Z3115,Z3115⟩⟩,⟨⟨(R Z533 u9 9),Z4258,Z7739,(R Z533 u9 9)⟩,⟨(R u96 Z1548 96),Z5063,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u77 Z2340 77),(R Z6525 u89 89),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3335,Z7156,Z3335,Z3335⟩⟩,⟨⟨(R u77 Z763 77),Z4430,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u51 Z1782 51),Z5237,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u113 Z2556 113),(R (R Z6795 u82 82) u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3615,Z7273,Z3615,Z3615⟩⟩,⟨⟨(R (R Z1142 u70 70) u82 82),Z4620,(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨Z2016,Z5466,Z2016,Z2016⟩,⟨(R u113 Z2921 113),(R (R Z6894 u6 6) u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3848,(R (R Z7491 u82 82) u83 83),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R (R Z7520 u82 82) u89 89),(R u65 Z23 65)⟩,⟨(R u32 Z1210 32),Z4692,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2061 112),Z5598,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2991,(R (R (R Z6926 u6 6) u70 70) u116 116),Z2991,Z2991⟩⟩,⟨⟨Z336,Z4126,Z7645,Z336⟩,⟨(R u32 Z1419 32),Z4940,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2232,(R (R (R Z6059 u6 6) u70 70) u89 89),Z2232,Z2232⟩,⟨Z3181,(R (R Z7036 u6 6) u70 70),Z3181,Z3181⟩⟩,⟨⟨Z594,Z4306,(R Z7806 u116 116),Z594⟩,⟨(R u96 Z1599 96),Z5117,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z6720 u6 6) u70 70) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3437,(R (R Z7209 u82 82) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u51 Z943 51),Z4482,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R Z1865 u116 116),Z5346,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6817 u83 83),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3675,(R Z7323 u83 83),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3994,(R (R Z7556 u82 82) u116 116),(R u1 Z91 1)⟩,⟨(R u96 Z1247 96),Z4740,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2131 u73 73),Z5656,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3028,(R (R (R Z6961 u6 6) u70 70) u83 83),Z3028,Z3028⟩⟩,⟨⟨(R Z403 u70 70),Z4186,(R Z7675 u116 116),(R Z403 u70 70)⟩,⟨(R u96 Z1457 96),Z4980,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),(R Z6209 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3234,Z7066,Z3234,Z3234⟩⟩,⟨⟨(R u77 Z648 77),Z4344,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1639 32),Z5160,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2457 48),Z6743,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3495,Z7228,Z3495,Z3495⟩⟩,⟨⟨Z1010,Z4536,Z1010,Z1010⟩,⟨Z1923,Z5382,Z1923,Z1923⟩,⟨Z2776,Z6841,Z2776,Z2776⟩,⟨Z3719,(R (R Z7347 u89 89) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z181,Z4050,(R (R (R Z7582 u83 83) u89 89) u116 116),Z181⟩,⟨Z1330,Z4840,Z1330,Z1330⟩,⟨Z2170,Z5701,Z2170,Z2170⟩,⟨Z3081,(R (R (R (R Z6986 u6 6) u70 70) u89 89) u116 116),Z3081,Z3081⟩⟩,⟨⟨Z504,Z4226,(R (R Z7718 u89 89) u116 116),Z504⟩,⟨(R u32 Z1520 32),Z5014,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2295,(R Z6389 u82 82),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7125 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z695 u6 6) u13 13),Z4390,(R (R Z695 u6 6) u13 13),(R (R Z695 u6 6) u13 13)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5213,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u113 Z2508 113),Z6767,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3561,Z7254,Z3561,Z3561⟩⟩,⟨⟨Z1089,Z4586,Z1089,Z1089⟩,⟨Z1990,Z5437,Z1990,Z1990⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z6872 u116 116),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,⟨Z3813,Z7375,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4082,(R Z7600 u83 83),(R u65 Z233 65)⟩,⟨Z1375,Z4921,Z1375,Z1375⟩,⟨Z2206,Z5800,Z2206,Z2206⟩,⟨Z3132,(R (R Z7009 u6 6) u70 70),Z3132,Z3132⟩⟩,⟨⟨Z544,Z4266,(R Z7754 u116 116),Z544⟩,⟨(R u96 Z1558 96),Z5067,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),Z6543,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3386,Z7166,Z3386,Z3386⟩⟩,⟨⟨Z775,Z4438,Z775,Z775⟩,⟨(R (R Z1817 u67 67) u115 115),Z5249,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6799 u82 82),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3619,(R Z7280 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R (R Z1146 u70 70) u82 82),Z4634,(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨Z2021,Z5474,Z2021,Z2021⟩,⟨(R u113 Z2933 113),(R (R Z6899 u6 6) u70 70),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3859,(R (R Z7498 u82 82) u83 83),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3883,(R (R Z7525 u82 82) u116 116),Z35⟩,⟨(R u32 Z1218 32),Z4710,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2070 112),Z5611,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2996,(R (R (R (R Z6948 u6 6) u70 70) u82 82) u89 89),Z2996,Z2996⟩⟩,⟨⟨(R Z349 u67 67),Z4138,Z7651,(R Z349 u67 67)⟩,⟨(R u32 Z1426 32),Z4951,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2236,(R (R Z6071 u6 6) u70 70),Z2236,Z2236⟩,⟨Z3191,Z7046,Z3191,Z3191⟩⟩,⟨⟨Z601,Z4316,(R Z7821 u116 116),Z601⟩,⟨(R u96 Z1603 96),Z5126,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2428 112),(R (R Z6726 u6 6) u70 70),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3454,(R Z7214 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u51 Z955 51),Z4496,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R Z1870 u116 116),Z5353,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2726 113),Z6821,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3684,(R Z7329 u83 83),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4010,(R Z7566 u82 82),(R u1 Z102 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4769,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2136,Z5665,Z2136,Z2136⟩,⟨Z3035,(R (R (R (R Z6965 u6 6) u70 70) u83 83) u116 116),Z3035,Z3035⟩⟩,⟨⟨Z471,Z4196,(R Z7690 u89 89),Z471⟩,⟨Z1471,Z4985,Z1471,Z1471⟩,⟨(R u48 Z2261 48),(R Z6237 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3249,(R (R Z7089 u82 82) u116 116),Z3249,Z3249⟩⟩,⟨⟨(R u77 Z658 77),Z4352,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1645 96),Z5173,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2464 48),Z6748,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3515,(R Z7238 u89 89),Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z4550,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨Z1929,Z5389,Z1929,Z1929⟩,⟨Z2783,(R Z6850 u116 116),Z2783,Z2783⟩,⟨Z3735,Z7355,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z187,Z4058,(R (R Z7587 u83 83) u89 89),Z187⟩,⟨(R (R Z1354 u82 82) u89 89),Z4907,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2177,Z5724,Z2177,Z2177⟩,⟨(R Z3099 u116 116),(R (R (R Z6991 u6 6) u70 70) u89 89),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R Z508 u73 73),Z4234,(R Z7724 u89 89),(R Z508 u73 73)⟩,⟨(R u32 Z1530 32),Z5022,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2318 u13 13),(R (R Z6405 u83 83) u89 89),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3321,Z7137,Z3321,Z3321⟩⟩,⟨⟨Z724,Z4406,Z724,Z724⟩,⟨Z1755,Z5218,Z1755,Z1755⟩,⟨(R u113 Z2516 113),Z6772,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3572,(R Z7259 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z1094,Z4598,Z1094,Z1094⟩,⟨Z2004,Z5447,Z2004,Z2004⟩,⟨(R Z2864 u55 55),Z6882,(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3827,(R Z7383 u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z300,Z4090,(R Z7615 u83 83),Z300⟩,⟨Z1383,Z4926,Z1383,Z1383⟩,⟨Z2217,(R Z5977 u83 83),Z2217,Z2217⟩,⟨Z3138,(R (R (R Z7016 u6 6) u70 70) u116 116),Z3138,Z3138⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4274,Z7773,(R (R Z559 u67 67) u73 73)⟩,⟨Z1570,Z5073,Z1570,Z1570⟩,⟨(R u48 Z2360 48),Z6569,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3394,(R Z7177 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4448,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1822,Z5266,Z1822,Z1822⟩,⟨(R u51 Z2635 51),(R Z6804 u82 82),(R u51 Z2635 51),(R u51 Z2635 51)⟩,⟨Z3637,Z7290,Z3637,Z3637⟩⟩,⟨⟨Z1151,Z4650,Z1151,Z1151⟩,⟨Z2030,Z5488,Z2030,Z2030⟩,⟨Z2958,(R (R (R Z6906 u6 6) u70 70) u89 89),Z2958,Z2958⟩,⟨Z3863,(R Z7502 u82 82),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3974,(R Z7536 u82 82),(R u1 Z43 1)⟩,⟨(R u96 Z1232 96),Z4726,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),Z5624,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3005,(R (R (R Z6952 u6 6) u70 70) u82 82),Z3005,Z3005⟩⟩,⟨⟨Z378,Z4154,Z7657,Z378⟩,⟨(R u96 Z1440 96),Z4957,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2240,(R (R Z6081 u6 6) u70 70),Z2240,Z2240⟩,⟨Z3206,Z7052,Z3206,Z3206⟩⟩,⟨⟨Z611,Z4326,(R Z7835 u116 116),Z611⟩,⟨(R u96 Z1607 96),Z5131,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2432 112),(R Z6734 u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3462,(R Z7218 u83 83),Z3462,Z3462⟩⟩,⟨⟨Z990,Z4510,Z990,Z990⟩,⟨(R (R Z1894 u33 33) u53 53),Z5367,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2750,(R Z6829 u89 89),Z2750,Z2750⟩,⟨Z3701,Z7334,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z158,Z4018,(R Z7570 u83 83),Z158⟩,⟨Z1312,Z4775,Z1312,Z1312⟩,⟨Z2146,Z5672,Z2146,Z2146⟩,⟨(R Z3049 u115 115),(R (R (R Z6970 u6 6) u70 70) u83 83),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z478,Z4206,(R (R Z7699 u89 89) u116 116),Z478⟩,⟨(R Z1489 u13 13),Z4995,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2275 112),(R (R Z6349 u82 82) u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u119 Z3254 119),(R Z7098 u83 83),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4366,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1658 96),Z5194,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2473 112),Z6754,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3524,(R Z7243 u89 89),Z3524,Z3524⟩⟩,⟨⟨Z1042,Z4562,Z1042,Z1042⟩,⟨Z1956,Z5403,Z1956,Z1956⟩,⟨(R u119 Z2816 119),Z6855,(R u119 Z2816 119),(R u119 Z2816 119)⟩,⟨Z3756,Z7361,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4066,(R (R Z7591 u83 83) u116 116),(R Z191 u67 67)⟩,⟨Z1360,Z4912,Z1360,Z1360⟩,⟨(R Z2184 u110 110),Z5742,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z3104 u116 116),(R (R Z6999 u6 6) u70 70),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z518,Z4248,Z7733,Z518⟩,⟨(R u32 Z1534 32),Z5055,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u77 Z2336 77),(R Z6470 u116 116),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3327,Z7144,Z3327,Z3327⟩⟩,⟨⟨(R Z748 u13 13),Z4422,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1762,Z5226,Z1762,Z1762⟩,⟨(R u113 Z2520 113),Z6777,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3594,(R Z7266 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z1102,Z4606,Z1102,Z1102⟩,⟨Z2010,Z5454,Z2010,Z2010⟩,⟨(R u119 Z2870 119),(R (R (R Z6888 u6 6) u70 70) u83 83),(R u119 Z2870 119),(R u119 Z2870 119)⟩,⟨Z3831,Z7396,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z320,Z4102,(R (R Z7622 u83 83) u116 116),Z320⟩,⟨(R (R Z1407 u83 83) u89 89),Z4930,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2224,(R (R Z6029 u6 6) u70 70),Z2224,Z2224⟩,⟨Z3153,(R (R (R Z7024 u6 6) u70 70) u116 116),Z3153,Z3153⟩⟩,⟨⟨Z565,Z4282,Z7781,Z565⟩,⟨(R u32 Z1575 32),Z5082,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),(R Z6629 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3412,Z7185,Z3412,Z3412⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4458,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1843,Z5318,Z1843,Z1843⟩,⟨Z2646,(R Z6808 u83 83),Z2646,Z2646⟩,⟨Z3656,(R (R Z7309 u82 82) u89 89),Z3656,Z3656⟩⟩,⟨⟨(R u119 Z1184 119),Z4666,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2039 48),Z5495,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6910 u6 6) u70 70),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3870,(R Z7510 u82 82),Z3870,Z3870⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3876,(R (R (R Z7516 u82 82) u89 89) u116 116),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1203 32),Z4682,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2048 48),Z5591,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2984,(R (R (R Z6919 u6 6) u70 70) u83 83),Z2984,Z2984⟩⟩,⟨⟨Z330,Z4120,(R Z7640 u89 89),Z330⟩,⟨Z1413,Z4936,Z1413,Z1413⟩,⟨Z2229,(R (R (R Z6050 u6 6) u70 70) u83 83),Z2229,Z2229⟩,⟨Z3165,(R (R Z7030 u6 6) u70 70),Z3165,Z3165⟩⟩,⟨⟨Z590,Z4294,Z7794,Z590⟩,⟨(R u32 Z1580 32),Z5095,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2405 48),(R (R Z6715 u6 6) u70 70),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3433,(R Z7205 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4474,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1851,Z5331,Z1851,Z1851⟩,⟨(R u113 Z2713 113),(R Z6813 u83 83),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3668,(R Z7317 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3986,(R Z7550 u82 82),(R u65 Z70 65)⟩,⟨(R u96 Z1242 96),Z4736,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5646,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3018,(R (R (R Z6958 u6 6) u70 70) u82 82),Z3018,Z3018⟩⟩,⟨⟨Z398,Z4174,Z7670,Z398⟩,⟨(R u96 Z1451 96),Z4962,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),(R Z6177 u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3223,Z7059,Z3223,Z3223⟩⟩,⟨⟨Z617,Z4336,Z617,Z617⟩,⟨(R u32 Z1632 32),Z5150,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2437 112),Z6739,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3488,(R Z7225 u83 83),Z3488,Z3488⟩⟩,⟨⟨Z1001,Z4526,Z1001,Z1001⟩,⟨Z1919,Z5377,Z1919,Z1919⟩,⟨Z2771,(R Z6837 u89 89),Z2771,Z2771⟩,⟨Z3710,(R Z7344 u89 89),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z178,Z4038,(R (R Z7578 u83 83) u89 89),Z178⟩,⟨Z1327,Z4785,Z1327,Z1327⟩,⟨Z2164,Z5692,Z2164,Z2164⟩,⟨Z3075,(R (R Z6977 u6 6) u70 70),Z3075,Z3075⟩⟩,⟨⟨Z500,Z4218,(R (R Z7712 u89 89) u116 116),Z500⟩,⟨(R u77 Z1512 77),Z5006,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u112 Z2286 112),(R Z6373 u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7112 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z692 u6 6) u13 13),Z4382,(R (R Z692 u6 6) u13 13),(R (R Z692 u6 6) u13 13)⟩,⟨Z1712,Z5203,Z1712,Z1712⟩,⟨(R u112 Z2483 112),Z6762,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3557,Z7250,Z3557,Z3557⟩⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z4574,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R (R Z1975 u70 70) u110 110),Z5433,(R (R Z1975 u70 70) u110 110),(R (R Z1975 u70 70) u110 110)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z6867,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,⟨Z3762,Z7370,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4076,(R Z7597 u83 83),(R u1 Z213 1)⟩,⟨Z1372,Z4917,Z1372,Z1372⟩,⟨Z2203,Z5768,Z2203,Z2203⟩,⟨Z3121,(R (R Z7004 u6 6) u70 70),Z3121,Z3121⟩⟩,⟨⟨(R Z534 u9 9),Z4260,(R Z7742 u116 116),(R Z534 u9 9)⟩,⟨(R u96 Z1549 96),Z5064,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u77 Z2341 77),Z6533,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3337,(R Z7158 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u77 Z764 77),Z4432,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R Z1812 u115 115),Z5239,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z6796 u82 82),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3616,Z7275,Z3616,Z3616⟩⟩,⟨⟨(R Z1143 u82 82),Z4622,(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨(R u119 Z2017 119),Z5467,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u113 Z2924 113),(R (R (R Z6895 u6 6) u70 70) u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3849,(R (R Z7492 u82 82) u83 83),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3880,(R (R Z7521 u82 82) u89 89),(R u65 Z29 65)⟩,⟨(R u32 Z1212 32),Z4694,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2064 112),Z5602,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2993,(R (R Z6927 u6 6) u70 70),Z2993,Z2993⟩⟩,⟨⟨Z346,Z4128,(R Z7646 u116 116),Z346⟩,⟨(R u32 Z1420 32),Z4944,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2233,(R (R Z6061 u6 6) u70 70),Z2233,Z2233⟩,⟨Z3182,Z7037,Z3182,Z3182⟩⟩,⟨⟨Z595,Z4310,Z7815,Z595⟩,⟨(R u96 Z1600 96),Z5118,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2409 48),(R (R Z6721 u6 6) u70 70),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3439,(R Z7210 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u51 Z945 51),Z4486,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R Z1867 u116 116),Z5347,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z6818 u89 89),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,⟨Z3680,(R Z7325 u83 83),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3998,(R Z7558 u82 82),(R u1 Z92 1)⟩,⟨Z1250,Z4741,Z1250,Z1250⟩,⟨(R Z2133 u73 73),Z5657,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3029,(R (R (R Z6962 u6 6) u70 70) u83 83),Z3029,Z3029⟩⟩,⟨⟨Z404,Z4190,(R Z7676 u116 116),Z404⟩,⟨(R u96 Z1458 96),Z4981,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),Z6221,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3235 u55 55),Z7067,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u77 Z652 77),Z4346,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u32 Z1642 32),Z5163,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2458 48),Z6745,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3496,Z7231,Z3496,Z3496⟩⟩,⟨⟨Z1014,Z4538,Z1014,Z1014⟩,⟨Z1924,Z5383,Z1924,Z1924⟩,⟨Z2780,(R Z6842 u116 116),Z2780,Z2780⟩,⟨Z3721,(R Z7350 u89 89),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z184,Z4052,(R (R Z7583 u83 83) u89 89),Z184⟩,⟨Z1333,Z4904,Z1333,Z1333⟩,⟨Z2171,Z5711,Z2171,Z2171⟩,⟨Z3082,(R (R (R Z6987 u6 6) u70 70) u89 89),Z3082,Z3082⟩⟩,⟨⟨Z505,Z4228,(R (R Z7720 u89 89) u116 116),Z505⟩,⟨(R u32 Z1521 32),Z5015,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2301,(R Z6393 u82 82),Z2301,Z2301⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7131 u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z697 u6 6),Z4394,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5214,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u113 Z2509 113),(R Z6768 u89 89),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3563,Z7256,Z3563,Z3563⟩⟩,⟨⟨Z1090,Z4588,Z1090,Z1090⟩,⟨Z1992,Z5442,Z1992,Z1992⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z6873 u116 116),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,⟨Z3816,(R Z7377 u116 116),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4084,(R Z7603 u83 83),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1376,Z4922,Z1376,Z1376⟩,⟨Z2209,Z5801,Z2209,Z2209⟩,⟨Z3134,(R (R (R Z7010 u6 6) u70 70) u116 116),Z3134,Z3134⟩⟩,⟨⟨Z545,Z4268,(R Z7757 u116 116),Z545⟩,⟨(R u96 Z1559 96),Z5069,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),Z6549,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3388,Z7170,Z3388,Z3388⟩⟩,⟨⟨Z777,Z4442,Z777,Z777⟩,⟨Z1818,Z5258,Z1818,Z1818⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z6800 u82 82) u116 116),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3620,(R Z7281 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z4638,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u119 Z2022 119),Z5475,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2936 113),(R (R (R Z6903 u6 6) u70 70) u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3860,(R (R Z7499 u82 82) u83 83),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3884,(R Z7528 u82 82),(R u1 Z37 1)⟩,⟨(R u32 Z1219 32),Z4714,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2071 112),Z5616,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2997,(R (R (R Z6949 u6 6) u70 70) u82 82),Z2997,Z2997⟩⟩,⟨⟨(R Z352 u67 67),Z4142,Z7652,(R Z352 u67 67)⟩,⟨(R u32 Z1430 32),Z4953,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2237,(R (R (R Z6077 u6 6) u70 70) u116 116),Z2237,Z2237⟩,⟨Z3193,(R Z7047 u116 116),Z3193,Z3193⟩⟩,⟨⟨Z605,Z4318,Z7830,Z605⟩,⟨(R u96 Z1604 96),Z5127,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2429 112),(R (R Z6729 u6 6) u70 70),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3455,(R Z7215 u83 83),Z3455,Z3455⟩⟩,⟨⟨(R u51 Z956 51),Z4498,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1871,Z5357,Z1871,Z1871⟩,⟨Z2734,(R Z6823 u116 116),Z2734,Z2734⟩,⟨Z3686,(R Z7330 u83 83),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4012,(R (R Z7567 u83 83) u89 89),(R u1 Z103 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4770,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2138,Z5666,Z2138,Z2138⟩,⟨Z3044,(R (R (R Z6966 u6 6) u70 70) u83 83),Z3044,Z3044⟩⟩,⟨⟨Z472,Z4198,(R (R Z7691 u89 89) u116 116),Z472⟩,⟨Z1477,Z4990,Z1477,Z1477⟩,⟨(R u112 Z2269 112),Z6255,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3250,(R Z7092 u82 82),Z3250,Z3250⟩⟩,⟨⟨(R u77 Z659 77),Z4354,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1648 96),Z5176,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2467 48),(R Z6750 u82 82),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3517,(R Z7239 u89 89),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z4554,(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨Z1930,Z5397,Z1930,Z1930⟩,⟨Z2784,Z6851,Z2784,Z2784⟩,⟨Z3737,(R Z7356 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4060,(R Z7588 u83 83),(R Z188 u67 67)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4908,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2178,Z5732,Z2178,Z2178⟩,⟨(R Z3100 u116 116),(R (R Z6993 u6 6) u70 70),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z509 u73 73),Z4238,(R Z7730 u89 89),(R Z509 u73 73)⟩,⟨(R u32 Z1531 32),Z5028,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2319 u13 13),(R (R Z6425 u83 83) u116 116),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3323,Z7138,Z3323,Z3323⟩⟩,⟨⟨(R Z745 u13 13),Z4410,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1759,Z5220,Z1759,Z1759⟩,⟨(R u113 Z2517 113),(R Z6773 u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3575,Z7262,Z3575,Z3575⟩⟩,⟨⟨Z1095,Z4600,Z1095,Z1095⟩,⟨(R u119 Z2006 119),Z5449,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z2865 u55 55),(R (R Z6884 u6 6) u70 70),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3828,(R Z7386 u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z308,Z4094,(R Z7616 u83 83),Z308⟩,⟨Z1385,Z4927,Z1385,Z1385⟩,⟨Z2218,(R Z5979 u83 83),Z2218,Z2218⟩,⟨Z3141,(R (R Z7017 u6 6) u70 70),Z3141,Z3141⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4276,Z7774,(R (R Z560 u67 67) u73 73)⟩,⟨Z1572,Z5078,Z1572,Z1572⟩,⟨(R u48 Z2361 48),(R Z6577 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3395,Z7178,Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4450,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1826,Z5271,Z1826,Z1826⟩,⟨(R u51 Z2636 51),(R Z6805 u82 82),(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3639,Z7291,Z3639,Z3639⟩⟩,⟨⟨Z1159,Z4652,Z1159,Z1159⟩,⟨(R u48 Z2032 48),Z5489,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2959,(R (R Z6907 u6 6) u70 70),Z2959,Z2959⟩,⟨Z3864,(R Z7503 u82 82),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3976,(R Z7537 u82 82),(R u1 Z44 1)⟩,⟨(R u96 Z1235 96),Z4730,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2079,Z5632,Z2079,Z2079⟩,⟨Z3006,(R (R (R (R Z6953 u6 6) u70 70) u82 82) u116 116),Z3006,Z3006⟩⟩,⟨⟨(R Z379 u6 6),Z4158,Z7658,(R Z379 u6 6)⟩,⟨(R u96 Z1444 96),Z4958,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2241,(R Z6113 u82 82),Z2241,Z2241⟩,⟨(R Z3207 u110 110),(R Z7054 u82 82),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z612,Z4328,Z7852,Z612⟩,⟨(R u96 Z1608 96),Z5137,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2433 112),(R Z6735 u83 83),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3463,(R Z7219 u83 83),Z3463,Z3463⟩⟩,⟨⟨Z991,Z4514,Z991,Z991⟩,⟨(R (R Z1896 u33 33) u53 53),Z5372,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2754,(R Z6830 u89 89),Z2754,Z2754⟩,⟨Z3703,Z7336,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z159,Z4022,(R Z7571 u83 83),Z159⟩,⟨Z1315,Z4777,Z1315,Z1315⟩,⟨Z2156,Z5673,Z2156,Z2156⟩,⟨(R Z3050 u115 115),(R (R Z6972 u6 6) u70 70),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z483 u9 9),Z4210,(R Z7702 u89 89),(R Z483 u9 9)⟩,⟨(R Z1490 u13 13),Z4996,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u112 Z2279 112),(R (R Z6357 u82 82) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u119 Z3255 119),(R Z7100 u83 83),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4368,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5197,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2474 112),Z6755,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3525,(R Z7245 u89 89),Z3525,Z3525⟩⟩,⟨⟨Z1044,Z4564,Z1044,Z1044⟩,⟨Z1962,Z5407,Z1962,Z1962⟩,⟨(R u119 Z2821 119),(R Z6857 u116 116),(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3758,Z7363,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4068,(R Z7592 u83 83),(R Z192 u67 67)⟩,⟨Z1362,Z4913,Z1362,Z1362⟩,⟨(R Z2185 u110 110),Z5746,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3105,(R (R Z7000 u6 6) u70 70),Z3105,Z3105⟩⟩,⟨⟨Z519,Z4250,Z7734,Z519⟩,⟨(R u32 Z1535 32),Z5057,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u77 Z2337 77),(R Z6471 u116 116),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3328,(R Z7146 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z749,Z4424,Z749,Z749⟩,⟨Z1763,Z5228,Z1763,Z1763⟩,⟨(R (R u113 Z2521 113) u115 115),Z6778,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3596,Z7269,Z3596,Z3596⟩⟩,⟨⟨Z1117,Z4610,Z1117,Z1117⟩,⟨(R u119 Z2013 119),Z5455,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2876 119),(R (R Z6889 u6 6) u70 70),(R u119 Z2876 119),(R u119 Z2876 119)⟩,⟨Z3832,Z7397,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z321,Z4106,(R Z7630 u83 83),Z321⟩,⟨(R (R Z1408 u83 83) u89 89),Z4931,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2225,(R (R Z6035 u6 6) u70 70),Z2225,Z2225⟩,⟨Z3156,(R (R (R Z7025 u6 6) u70 70) u116 116),Z3156,Z3156⟩⟩,⟨⟨Z567,Z4286,(R Z7782 u116 116),Z567⟩,⟨(R u32 Z1576 32),Z5087,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2401,Z6641,Z2401,Z2401⟩,⟨Z3417,Z7186,Z3417,Z3417⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4462,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1844,Z5320,Z1844,Z1844⟩,⟨Z2647,(R Z6809 u83 83),Z2647,Z2647⟩,⟨Z3658,(R Z7311 u82 82),Z3658,Z3658⟩⟩,⟨⟨(R u119 Z1190 119),Z4670,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u48 Z2041 48),Z5498,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z6911 u6 6) u70 70) u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3872,(R (R Z7512 u82 82) u89 89),Z3872,Z3872⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R (R Z7517 u82 82) u89 89),(R u65 Z20 65)⟩,⟨(R u32 Z1206 32),Z4686,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2050 48),Z5592,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2985,(R (R Z6923 u6 6) u70 70),Z2985,Z2985⟩⟩,⟨⟨Z334,Z4122,(R Z7641 u89 89),Z334⟩,⟨(R u32 Z1414 32),Z4937,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2230,(R (R (R Z6052 u6 6) u70 70) u83 83),Z2230,Z2230⟩,⟨Z3179,(R (R Z7034 u6 6) u70 70),Z3179,Z3179⟩⟩,⟨⟨Z591,Z4298,Z7795,Z591⟩,⟨(R u32 Z1581 32),Z5096,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2406 48),(R (R (R Z6717 u6 6) u70 70) u82 82),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3434,(R Z7206 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4476,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1853,Z5342,Z1853,Z1853⟩,⟨(R u113 Z2714 113),(R Z6815 u83 83),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3670,(R Z7318 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3988,(R (R Z7552 u82 82) u116 116),(R u1 Z89 1)⟩,⟨(R u96 Z1244 96),Z4737,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5653,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3019 51),(R (R (R Z6959 u6 6) u70 70) u83 83),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R Z400 u70 70),Z4178,Z7671,(R Z400 u70 70)⟩,⟨(R u96 Z1452 96),Z4965,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),Z6193,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3232 u55 55),Z7061,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R u77 Z646 77),Z4338,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u32 Z1634 32),Z5156,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2453,Z6740,Z2453,Z2453⟩,⟨Z3491,(R Z7226 u83 83),Z3491,Z3491⟩⟩,⟨⟨Z1005,Z4530,Z1005,Z1005⟩,⟨Z1920,Z5379,Z1920,Z1920⟩,⟨Z2774,Z6839,Z2774,Z2774⟩,⟨Z3716,(R Z7345 u89 89),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z179,Z4042,(R (R Z7579 u83 83) u89 89),Z179⟩,⟨Z1328,Z4791,Z1328,Z1328⟩,⟨Z2165,Z5693,Z2165,Z2165⟩,⟨Z3077,(R (R Z6979 u6 6) u70 70),Z3077,Z3077⟩⟩,⟨⟨Z501,Z4220,(R Z7715 u89 89),Z501⟩,⟨(R Z1514 u89 89),Z5011,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2287 112),(R (R Z6377 u82 82) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7113,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z693 u6 6) u13 13),Z4384,(R (R Z693 u6 6) u13 13),(R (R Z693 u6 6) u13 13)⟩,⟨Z1723,Z5206,Z1723,Z1723⟩,⟨(R u112 (R Z2487 u110 110) 112),(R Z6765 u82 82),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3559,(R Z7251 u116 116),Z3559,Z3559⟩⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z4578,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R (R Z1976 u70 70) u110 110),Z5434,(R (R Z1976 u70 70) u110 110),(R (R Z1976 u70 70) u110 110)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z6869 u116 116),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,⟨Z3763,(R Z7371 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4078,(R Z7598 u83 83),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1373,Z4918,Z1373,Z1373⟩,⟨Z2204,Z5796,Z2204,Z2204⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7006 u6 6) u70 70),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z537,Z4262,(R Z7748 u116 116),Z537⟩,⟨(R u96 Z1556 96),Z5065,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2342 u110 110),Z6535,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3339,(R Z7160 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u77 Z765 77),Z4434,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5241,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z6797 u82 82),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3617,Z7277,Z3617,Z3617⟩⟩,⟨⟨(R (R Z1144 u70 70) u82 82),Z4626,(R (R Z1144 u70 70) u82 82),(R (R Z1144 u70 70) u82 82)⟩,⟨(R u119 Z2019 119),Z5468,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2927 113),(R (R Z6896 u6 6) u70 70),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3854,(R (R (R Z7495 u82 82) u83 83) u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3881,(R Z7522 u82 82),(R u65 Z30 65)⟩,⟨(R u32 Z1215 32),Z4698,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2065 112),Z5607,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2994,(R (R Z6930 u6 6) u70 70),Z2994,Z2994⟩⟩,⟨⟨(R Z347 u67 67),Z4130,Z7649,(R Z347 u67 67)⟩,⟨(R u32 Z1424 32),Z4945,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2234,(R (R Z6065 u6 6) u70 70),Z2234,Z2234⟩,⟨Z3184,(R Z7040 u83 83),Z3184,Z3184⟩⟩,⟨⟨Z599,Z4312,Z7817,Z599⟩,⟨(R u96 Z1601 96),Z5120,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2410 48),(R (R Z6722 u6 6) u70 70),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3451,(R Z7212 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u51 Z946 51),Z4490,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R Z1868 u116 116),Z5351,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2724 113),Z6819,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3682,(R (R Z7326 u83 83) u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4002,(R Z7564 u82 82),(R u1 Z99 1)⟩,⟨Z1255,Z4751,Z1255,Z1255⟩,⟨(R Z2134 u73 73),Z5658,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3031,(R (R (R Z6963 u6 6) u70 70) u83 83),Z3031,Z3031⟩⟩,⟨⟨(R Z405 u70 70),Z4192,Z7685,(R Z405 u70 70)⟩,⟨Z1463,Z4982,Z1463,Z1463⟩,⟨(R u48 Z2259 48),Z6223,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3236 u55 55),(R (R Z7082 u82 82) u83 83),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u77 Z653 77),Z4348,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1643 96),Z5164,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2459 48),Z6746,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3505,(R Z7232 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z1015,Z4542,Z1015,Z1015⟩,⟨Z1925,Z5384,Z1925,Z1925⟩,⟨Z2781,Z6846,Z2781,Z2781⟩,⟨Z3722,(R Z7351 u89 89),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z185,Z4054,(R (R Z7585 u83 83) u89 89),Z185⟩,⟨Z1349,Z4905,Z1349,Z1349⟩,⟨Z2172,Z5716,Z2172,Z2172⟩,⟨Z3088,(R (R (R Z6989 u6 6) u70 70) u89 89),Z3088,Z3088⟩⟩,⟨⟨(R Z506 u73 73),Z4230,(R (R Z7721 u89 89) u116 116),(R Z506 u73 73)⟩,⟨(R u32 Z1522 32),Z5016,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2312,(R Z6397 u82 82),Z2312,Z2312⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7135,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u77 Z703 77),Z4398,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5215,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u113 Z2510 113),Z6769,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3564,Z7257,Z3564,Z3564⟩⟩,⟨⟨Z1091,Z4590,Z1091,Z1091⟩,⟨(R Z2001 u55 55),Z5444,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2840,Z6877,Z2840,Z2840⟩,⟨Z3823,Z7380,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4086,(R Z7604 u83 83),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1378,Z4923,Z1378,Z1378⟩,⟨Z2212,(R (R Z5955 u6 6) u70 70),Z2212,Z2212⟩,⟨Z3135,(R (R Z7011 u6 6) u70 70),Z3135,Z3135⟩⟩,⟨⟨Z548,Z4270,(R Z7758 u116 116),Z548⟩,⟨(R u96 Z1560 96),Z5070,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2352 48),Z6557,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3392,(R Z7174 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4444,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1820,Z5259,Z1820,Z1820⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6801 u82 82),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3632,(R Z7282 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z1148,Z4642,Z1148,Z1148⟩,⟨(R u119 Z2023 119),Z5476,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2942 u89 89),(R (R (R Z6904 u6 6) u70 70) u83 83),(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3861,(R (R Z7500 u82 82) u83 83),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3885,(R Z7532 u82 82),(R u1 Z38 1)⟩,⟨(R u32 Z1221 32),Z4718,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),Z5618,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2998,(R (R (R Z6950 u6 6) u70 70) u82 82),Z2998,Z2998⟩⟩,⟨⟨(R Z374 u6 6),Z4146,Z7653,(R Z374 u6 6)⟩,⟨(R u32 Z1431 32),Z4954,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2238,(R (R (R Z6078 u6 6) u70 70) u116 116),Z2238,Z2238⟩,⟨Z3202,Z7050,Z3202,Z3202⟩⟩,⟨⟨Z606,Z4322,Z7832,Z606⟩,⟨(R u96 Z1605 96),Z5128,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2430 112),Z6731,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3456,(R (R Z7216 u83 83) u89 89),Z3456,Z3456⟩⟩,⟨⟨(R Z957 u17 17),Z4502,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1873,Z5362,Z1873,Z1873⟩,⟨Z2748,Z6824,Z2748,Z2748⟩,⟨Z3688,(R Z7331 u83 83),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4014,(R Z7568 u83 83),(R u1 Z104 1)⟩,⟨Z1307,Z4771,Z1307,Z1307⟩,⟨Z2144,Z5667,Z2144,Z2144⟩,⟨(R Z3046 u115 115),(R (R (R Z6968 u6 6) u70 70) u83 83),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z473,Z4202,(R Z7694 u89 89),Z473⟩,⟨Z1484,Z4991,Z1484,Z1484⟩,⟨(R u112 Z2273 112),(R Z6269 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u119 Z3251 119),(R Z7093 u82 82),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u77 Z660 77),Z4358,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1649 96),Z5177,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2469 48),(R Z6751 u83 83),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3521,(R Z7241 u89 89),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z4556,(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨(R Z1950 u6 6),Z5398,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2785,Z6853,Z2785,Z2785⟩,⟨Z3739,Z7359,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4062,(R Z7589 u83 83),(R Z189 u67 67)⟩,⟨(R (R Z1357 u82 82) u89 89),Z4910,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2182,Z5737,Z2182,Z2182⟩,⟨Z3101,(R (R (R Z6995 u6 6) u70 70) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R Z510 u73 73),Z4242,(R Z7731 u89 89),(R Z510 u73 73)⟩,⟨(R u32 Z1532 32),Z5036,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2333,(R Z6441 u83 83),Z2333,Z2333⟩,⟨Z3325,(R Z7139 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z746 u13 13),Z4414,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨Z1760,Z5222,Z1760,Z1760⟩,⟨(R u113 Z2518 113),Z6774,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3589,Z7263,Z3589,Z3589⟩⟩,⟨⟨Z1096,Z4602,Z1096,Z1096⟩,⟨Z2007,Z5450,Z2007,Z2007⟩,⟨Z2866,(R (R Z6885 u6 6) u70 70),Z2866,Z2866⟩,⟨Z3829,(R Z7387 u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z309,Z4096,(R (R Z7618 u83 83) u116 116),Z309⟩,⟨Z1396,Z4928,Z1396,Z1396⟩,⟨Z2219,(R Z6005 u116 116),Z2219,Z2219⟩,⟨Z3147,(R (R Z7020 u6 6) u70 70),Z3147,Z3147⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4278,(R Z7776 u116 116),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1573 32),Z5079,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),Z6581,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3397,Z7179,Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4452,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1828,Z5314,Z1828,Z1828⟩,⟨(R u51 Z2637 51),(R Z6806 u83 83),(R u51 Z2637 51),(R u51 Z2637 51)⟩,⟨Z3641,(R (R Z7307 u82 82) u83 83),Z3641,Z3641⟩⟩,⟨⟨Z1160,Z4658,Z1160,Z1160⟩,⟨(R u48 Z2035 48),Z5493,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2962,(R (R Z6908 u6 6) u70 70),Z2962,Z2962⟩,⟨Z3866,(R (R Z7506 u82 82) u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3978,(R (R Z7540 u82 82) u116 116),(R u1 Z45 1)⟩,⟨(R u96 Z1236 96),Z4733,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2083,Z5637,Z2083,Z2083⟩,⟨Z3009,(R (R (R Z6954 u6 6) u70 70) u82 82),Z3009,Z3009⟩⟩,⟨⟨Z385,Z4162,Z7659,Z385⟩,⟨(R u96 Z1445 96),Z4959,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2242,(R Z6115 u82 82),Z2242,Z2242⟩,⟨(R Z3208 u110 110),(R Z7055 u83 83),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z613,Z4330,Z613,Z613⟩,⟨Z1624,Z5138,Z1624,Z1624⟩,⟨(R u112 Z2434 112),Z6736,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3464,(R Z7220 u83 83),Z3464,Z3464⟩⟩,⟨⟨Z992,Z4516,Z992,Z992⟩,⟨(R (R Z1897 u33 33) u53 53),Z5374,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6833 u89 89) u116 116),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3704,Z7340,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z160,Z4026,(R (R Z7572 u83 83) u116 116),Z160⟩,⟨Z1316,Z4778,Z1316,Z1316⟩,⟨Z2158,Z5674,Z2158,Z2158⟩,⟨(R Z3051 u115 115),(R (R Z6973 u6 6) u70 70),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z484 u9 9),Z4212,(R Z7703 u89 89),(R Z484 u9 9)⟩,⟨(R u77 Z1500 77),Z4997,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u112 Z2280 112),(R (R Z6359 u82 82) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3260,(R (R Z7101 u83 83) u116 116),Z3260,Z3260⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4370,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5198,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2475 112),Z6757,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3530,(R Z7246 u89 89),Z3530,Z3530⟩⟩,⟨⟨Z1045,Z4566,Z1045,Z1045⟩,⟨(R Z1971 u110 110),Z5411,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u119 Z2822 119),Z6860,(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3759,(R Z7364 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z194,Z4070,(R Z7594 u83 83),Z194⟩,⟨Z1368,Z4914,Z1368,Z1368⟩,⟨(R Z2187 u110 110),Z5757,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3108,(R (R Z7001 u6 6) u70 70),Z3108,Z3108⟩⟩,⟨⟨Z522,Z4252,(R Z7735 u116 116),Z522⟩,⟨(R u96 Z1546 96),Z5059,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2338,(R Z6493 u89 89),Z2338,Z2338⟩,⟨Z3331,Z7150,Z3331,Z3331⟩⟩,⟨⟨(R u77 Z761 77),Z4426,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1765,Z5235,Z1765,Z1765⟩,⟨(R u113 Z2553 113),(R (R Z6793 u82 82) u83 83),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3613,Z7270,Z3613,Z3613⟩⟩,⟨⟨Z1125,Z4614,Z1125,Z1125⟩,⟨Z2014,Z5463,Z2014,Z2014⟩,⟨Z2882,(R (R (R Z6890 u6 6) u70 70) u89 89),Z2882,Z2882⟩,⟨Z3842,(R (R Z7489 u82 82) u83 83),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z326,Z4110,(R Z7631 u83 83),Z326⟩,⟨(R (R Z1410 u83 83) u89 89),Z4933,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2226,(R (R Z6039 u6 6) u70 70),Z2226,Z2226⟩,⟨Z3157,(R (R (R Z7026 u6 6) u70 70) u116 116),Z3157,Z3157⟩⟩,⟨⟨Z586,Z4288,(R Z7784 u116 116),Z586⟩,⟨(R u32 Z1577 32),Z5090,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2402 48),Z6701,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3418,Z7187,Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4466,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1845,Z5321,Z1845,Z1845⟩,⟨Z2648,(R Z6810 u83 83),Z2648,Z2648⟩,⟨Z3660,(R Z7312 u82 82),Z3660,Z3660⟩⟩,⟨⟨(R u119 Z1194 119),Z4672,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2044 48),Z5502,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6912 u6 6) u70 70),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3873,(R (R Z7513 u82 82) u89 89),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41306 ok41306)
