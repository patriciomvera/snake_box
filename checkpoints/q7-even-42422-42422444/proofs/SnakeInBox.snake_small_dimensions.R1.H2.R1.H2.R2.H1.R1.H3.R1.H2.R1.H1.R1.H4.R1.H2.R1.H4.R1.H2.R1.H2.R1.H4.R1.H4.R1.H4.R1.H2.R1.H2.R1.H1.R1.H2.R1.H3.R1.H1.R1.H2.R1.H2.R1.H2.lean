import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s23205 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 108856348950548) (lf 1106053) (lf 1106053)) (lf 16577454263) (lf 8389533773) (lf 639588115115261964)) (node (node (lf 7600842271574581174410) (lf 909811792090447894) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1614019) (lf 2039929) (lf 6125012661583527231496)) (node (node (lf 12751986842) (lf 7748515301152875118618) (lf 12751986842) (lf 12751986842)) (lf 5167947789) (lf 3522845) (lf 137448348876812)) (node (node (lf 19998916652) (lf 7748524331441874059332) (lf 19998916652) (lf 19998916652)) (lf 16510542022) (lf 3211625) (lf 1098956382188765198))) (node (node (node (lf 11208351879) (lf 137449288450068) (lf 11208351879) (lf 11208351879)) (lf 4094124059) (lf 925801) (lf 945847186716147745)) (node (node (lf 188437) (lf 891803990382395414) (lf 188437) (lf 188437)) (lf 1468220762757857351) (lf 138004481663163) (lf 7748515291257270468616)) (node (node (lf 1026919682631073957) (lf 9076843004048964386842) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 113813011087502) (lf 3195179) (lf 7453178237092054122508)) (node (node (lf 401455) (lf 1126027463345635396) (lf 401455) (lf 401455)) (lf 8389369941) (lf 3252619) (lf 7231817309306648477710))) (node (node (node (lf 7379454317793767399558) (lf 137450093854740) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 12685107357) (lf 136905641074869) (lf 1125976881783472136)) (node (node (lf 12349284488) (lf 1044943972181000214) (lf 12349284488) (lf 12349284488)) (lf 57730333745223) (lf 14093889002893308837950) (lf 8560235080896750436360)) (node (node (lf 1035927981531652230) (lf 9076680879959936892964) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 63228026216531) (lf 3227973) (lf 7748380185467472363532)) (node (node (lf 11879702697) (lf 9002956974950468698186) (lf 11879702697) (lf 11879702697)) (lf 1925315) (lf 7379481334988652527632) (lf 7748380186566983991310))) (node (node (node (lf 112711552966797) (lf 1107996566926999572) (lf 112711552966797) (lf 112711552966797)) (lf 17114325179) (lf 65428660084791) (lf 882780298318872584)) (node (node (lf 981886983952629915) (lf 137455463219222) (lf 981886983952629915) (lf 981886983952629915)) (lf 1663051) (lf 3547567) (lf 7748272099076415275020)) (node (node (lf 128105521160359) (lf 9002893904764476096550) (lf 128105521160359) (lf 128105521160359)) (lf 102762974726248130400518164) (lf 3490133) (lf 1126010966912876556)) (node (node (lf 1482805) (lf 1126035162343063656) (lf 1482805) (lf 1482805)) (lf 1908841) (lf 7600842277067709333544) (lf 9002920913168100835342)))) (node (node (node (node (lf 1597575) (lf 134148203397140) (lf 1597575) (lf 1597575)) (lf 3825639465) (lf 200119438671916) (lf 738675003700289562)) (node (node (lf 9346855575561) (lf 1107970178647539734) (lf 9346855575561) (lf 9346855575561)) (lf 1613893) (lf 136905775554793) (lf 8559982879317617229832)) (node (node (lf 270365) (lf 1126007669317468186) (lf 270365) (lf 270365)) (lf 13758931085) (lf 3195173) (lf 882782497342144524)) (node (node (lf 3020201997) (lf 1126008771647684676) (lf 3020201997) (lf 3020201997)) (lf 1794139) (lf 3244397) (lf 738668406630432782))) (node (node (node (lf 1122313) (lf 909817289648668692) (lf 1122313) (lf 1122313)) (lf 12819325083) (lf 7852679251) (lf 891820483057057825)) (node (node (lf 679959) (lf 1098969576328445974) (lf 679959) (lf 679959)) (lf 179226167328839) (lf 1135045110511911098) (lf 1126007668109508616)) (node (node (lf 1368103) (lf 1126035157108572186) (lf 1368103) (lf 1368103)) (lf 1695889) (lf 3424565) (lf 9076491715581447454732)) (node (node (lf 385039) (lf 8560199086184591867974) (lf 385039) (lf 385039)) (lf 6376087583) (lf 3219847) (lf 9002704740385986658318))) (node (node (node (lf 13624254603) (lf 1044942872669356052) (lf 13624254603) (lf 13624254603)) (lf 16980091061) (lf 134705544077493) (lf 7231763262812585050120)) (node (node (lf 2080612379) (lf 1044946171204288534) (lf 2080612379) (lf 2080612379)) (lf 12101460469257547055112) (lf 17114775742) (lf 9003056017858387312648)) (node (node (lf 57727112241161) (lf 9002902910864219226148) (lf 57727112241161) (lf 57727112241161)) (lf 12470512453668972429395) (lf 3211591) (lf 7453367388276404027404)) (node (node (lf 11879686289) (lf 1126027463748288586) (lf 11879686289) (lf 11879686289)) (lf 15638241445) (lf 7379481339386699038744) (lf 7453367389375915655182))) (node (node (node (lf 7527046286980976582794) (lf 1108000964973576212) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 12819226783) (lf 13798705064518622036022) (lf 1098953083653881864)) (node (node (lf 15944730714125) (lf 7748371185964799000602) (lf 15944730714125) (lf 15944730714125)) (lf 181425459019851) (lf 3326217) (lf 1125977981563551756)) (node (node (lf 101716168319113) (lf 8560181054193896308774) (lf 101716168319113) (lf 101716168319113)) (lf 16376307908) (lf 3318163) (lf 1126027459587538956)) (node (lf 16443187381) (lf 1621361844068098120) (lf 8855364991469339918380) (lf 9076743918260092289038)))) (node (node (node (node (lf 13221568645) (lf 747682203089190932) (lf 13221568645) (lf 13221568645)) (lf 12416639129) (lf 8523751471) (lf 1107970179386490906)) (node (node (lf 97316511015053) (lf 891802890870751254) (lf 97316511015053) (lf 97316511015053)) (lf 178126521466949) (lf 136905708437688) (lf 7231862342004387381256)) (node (node (lf 1315079681447624741) (lf 9076689881661633511450) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 43435743043599) (lf 3162407) (lf 1044912086343401484)) (node (node (lf 3020201997) (lf 9076707919149887209540) (lf 3020201997) (lf 3020201997)) (lf 12765570287955625000986) (lf 3244399) (lf 909805195020648462))) (node (node (node (lf 40134926082057) (lf 137449959620628) (lf 40134926082057) (lf 40134926082057)) (lf 4094124085) (lf 68727329415253) (lf 630578715964833800)) (node (node (lf 5704491029) (lf 909834881834975254) (lf 5704491029) (lf 5704491029)) (lf 7896134315035445444742) (lf 14020102025498824769596) (lf 9002902895471056437256)) (node (node (lf 161631833538599) (lf 7748380198661611896868) (lf 161631833538599) (lf 161631833538599)) (lf 1974473) (lf 3350935) (lf 7305649320498383061004)) (node (node (lf 104465417232550) (lf 1126015368851767366) (lf 104465417232550) (lf 104465417232550)) (lf 729121) (lf 3441021) (lf 7231862345302922264590))) (node (node (node (lf 1155085) (lf 909835981346619412) (lf 1155085) (lf 1155085)) (lf 4228341807) (lf 1135041811574325428) (lf 8559928836122088685576)) (node (node (lf 3959676955) (lf 1044950569250865174) (lf 3959676955) (lf 3959676955)) (lf 15638012103) (lf 1056881) (lf 639588114242846732)) (node (node (lf 57728185999369) (lf 9003056033251550101540) (lf 57728185999369) (lf 57728185999369)) (lf 119861130453186) (lf 3457353) (lf 1126007668377944076)) (node (node (lf 16174686353) (lf 9003056058540317540434) (lf 16174686353) (lf 16174686353)) (lf 1099005867796758692) (lf 7896134288639582126104) (lf 1126007668512161806))) (node (node (node (lf 1215997190170869775) (lf 137454523580436) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 96718788214909369626001440) (lf 140204310323415) (lf 747672307484508168)) (node (node (lf 10537353356) (lf 7231871359099246788634) (lf 10537353356) (lf 10537353356)) (lf 8634004080183119200394) (lf 3211535) (lf 747674506507747340)) (node (node (lf 6789194545579406164104) (lf 9002956955159259398182) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 65426781003847) (lf 3539297) (lf 693632409685622798)) (node (lf 1098981675520925860) (lf 9150666052579048063176) (lf 9298086850338686091310) (lf 1126027459721756686)))) (node (node (node (node (lf 882795696314450053) (lf 945840589646282772) (lf 882795696314450053) (lf 882795696314450053)) (lf 16711622837) (lf 201219084517422) (lf 945846090358997028)) (node (node (lf 11879456911) (lf 1098968476816801814) (lf 11879456911) (lf 11879456911)) (lf 8412670170696942895236) (lf 139105067032763) (lf 7748380183268449107976)) (node (node (lf 99517413531813) (lf 9002956948562189631514) (lf 99517413531813) (lf 99517413531813)) (lf 13893198023) (lf 3326247) (lf 6051225687487578062860)) (node (node (lf 103365905588364) (lf 9076743947946906239044) (lf 103365905588364) (lf 103365905588364)) (lf 138003407790235) (lf 3482023) (lf 1107963581577740302))) (node (node (node (lf 6198790635083801870468) (lf 945847186716147732) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8389107765) (lf 13724936103172250681428) (lf 7305541231908302716936)) (node (node (lf 5838675991) (lf 1107993268392067094) (lf 5838675991) (lf 5838675991)) (lf 1646665) (lf 16980541628) (lf 8560199052099731406856)) (node (node (lf 819750800968704134) (lf 7305793448880598712356) (lf 819750800968704134) (lf 819750800968704134)) (lf 50033618231379) (lf 3522881) (lf 1125990076191637516)) (node (node (lf 3288719401) (lf 9076897071433748742214) (lf 3288719401) (lf 3288719401)) (lf 1925349) (lf 1117010368419266646) (lf 9076536752677232869390))) (node (node (node (lf 112711552835723) (lf 137452241600532) (lf 112711552835723) (lf 112711552835723)) (lf 8523341855) (lf 69827109511255) (lf 74768267247624)) (node (node (lf 120409073885339) (lf 1108013059601661974) (lf 120409073885339) (lf 120409073885339)) (lf 13490495625) (lf 3318163) (lf 6124958620587021942796)) (node (node (lf 92919941079177) (lf 7305793449980110340134) (lf 92919941079177) (lf 92919941079177)) (lf 64327135158293) (lf 3293515) (lf 9002902897670079692812)) (node (node (lf 12483739828) (lf 1126034061355024466) (lf 12483739828) (lf 12483739828)) (lf 16577781959) (lf 6420241643651337650206) (lf 9076689875064563744782))) (node (node (node (lf 113810124955783) (lf 738675003700232214) (lf 113810124955783) (lf 113810124955783)) (lf 1548473) (lf 1144050661371723958) (lf 945830694041600008)) (node (node (lf 1302559) (lf 9002758790178584969242) (lf 1302559) (lf 1302559)) (lf 5167996997) (lf 3457297) (lf 945832893064839180)) (node (node (lf 8560118009301034107016) (lf 9076897053841562697766) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 103367511432038939215151126) (lf 3260771) (lf 891790796242714638)) (node (lf 65424633159703) (lf 9150666052579047833768) (lf 8855401038958056620110) (lf 84664140349460))))) (node (node (node (node (node (lf 1138821) (lf 111055640641556) (lf 1138821) (lf 1138821)) (lf 16577388711) (lf 7583932461) (lf 738667307118895116)) (node (node (lf 7600842271574581174406) (lf 945840589646282774) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1630403) (lf 66528440393833) (lf 7231817306008113594376)) (node (node (lf 104464276209806) (lf 8560172040397571784730) (lf 104464276209806) (lf 104464276209806)) (lf 13758980293) (lf 3490079) (lf 693631310174011404)) (node (node (lf 19998916654) (lf 8560181070686570725444) (lf 19998916654) (lf 19998916654)) (lf 135254360342726) (lf 3309929) (lf 1107963581577723918))) (node (node (node (lf 13355835527) (lf 747687700647411732) (lf 13355835527) (lf 13355835527)) (lf 1414164371881811994) (lf 925745) (lf 945847189870624806)) (node (node (lf 221205) (lf 909818389160312854) (lf 221205) (lf 221205)) (lf 1468220762757857351) (lf 1144052860663447770) (lf 8560172030501967134728)) (node (node (lf 1026915284316102788) (lf 1126027460527063066) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1695949) (lf 3244331) (lf 7748326142271943819276)) (node (node (lf 3154436111) (lf 1126034060415500356) (lf 3154436111) (lf 3154436111)) (lf 6241820701) (lf 3277175) (lf 7305604285601620901902))) (node (node (node (lf 7379454317793767399556) (lf 891820483057057812) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 16980091067) (lf 139104664461525) (lf 639585915219591176)) (node (node (lf 1507481) (lf 1107994367903711254) (lf 1507481) (lf 1507481)) (lf 57729259986953) (lf 140204578889919) (lf 9002956938666584981512)) (node (node (lf 1384489) (lf 1126007669988556836) (lf 1384489) (lf 1384489)) (lf 6107619411) (lf 3293509) (lf 9076545758776975998988)) (node (node (lf 11879702673) (lf 9076743951245441122378) (lf 11879702673) (lf 11879702673)) (lf 128658297356482) (lf 7600842263873569800208) (lf 9076545759876487626766))) (node (node (node (lf 6346382602072256233604) (lf 137452510068756) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12819292335) (lf 69826975031351) (lf 891787497707831304)) (node (node (lf 981886983818403978) (lf 6125057707475405668378) (lf 981886983818403978) (lf 981886983818403978)) (lf 50033081294923) (lf 3178761) (lf 8559928838321111941132)) (node (node (lf 128104447402121) (lf 9076680881059448520742) (lf 128104447402121) (lf 128104447402121)) (lf 134704470319301) (lf 3539285) (lf 8560235083095773691916)) (node (node (lf 64324987297813) (lf 1126035163148370036) (lf 64324987297813) (lf 64324987297813)) (lf 66528037642313) (lf 8043564137036567134252) (lf 1126010967047094286)))) (node (node (node (node (lf 106661890015364) (lf 135247849242644) (lf 106661890015364) (lf 106661890015364)) (lf 8120639529) (lf 200118633070636) (lf 882790193923629082)) (node (node (lf 10035244966473436872712) (lf 137449288450070) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 1459212463857270853) (lf 136905641238713) (lf 9002704737087451774984)) (node (node (lf 270361) (lf 7748524308352129875994) (lf 270361) (lf 270361)) (lf 112713499443340) (lf 3227941) (lf 891789696731103244)) (node (node (lf 368677) (lf 7748542345840383574084) (lf 368677) (lf 368677)) (lf 51133398278219) (lf 3309933) (lf 747675606019391502))) (node (node (node (lf 22541666230281) (lf 945846087204503572) (lf 22541666230281) (lf 22541666230281)) (lf 16845889723) (lf 7986896979) (lf 891820487016497220)) (node (node (lf 679963) (lf 1107976775717404694) (lf 679963) (lf 679963)) (lf 118211393167559) (lf 1144052309766652090) (lf 7453376393276635529224)) (node (node (lf 1324087980348211239) (lf 7231871364596804927524) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 1679561) (lf 3359035) (lf 1125984578633416716)) (node (node (lf 3154436111) (lf 9002920943954426413126) (lf 3154436111) (lf 3154436111)) (lf 6376054815) (lf 3375485) (lf 9076491716680959082510))) (node (node (node (lf 10403045515) (lf 1098986069003108372) (lf 10403045515) (lf 10403045515)) (lf 12684992669) (lf 1135043461982748884) (lf 7305550239107557474312)) (node (node (lf 50029859676187) (lf 1098989367538040854) (lf 50029859676187) (lf 50029859676187)) (lf 13490512069) (lf 1056895) (lf 9076897037348888281096)) (node (node (lf 57727649128485) (lf 9076689887159191650340) (lf 57727649128485) (lf 57727649128485)) (lf 120410953392339) (lf 3227975) (lf 7748515293456293724172)) (node (node (lf 16174686381) (lf 9076897073632771997770) (lf 16174686381) (lf 16174686381)) (lf 16443547845) (lf 7600842268271616311320) (lf 7748515294555805351950))) (node (node (node (lf 7527046286980775231620) (lf 137453047005204) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 17114325167) (lf 13798732086116386258998) (lf 137448080441352)) (node (node (lf 33537051025421) (lf 8560027925209495666714) (lf 33537051025421) (lf 33537051025421)) (lf 129206509478091) (lf 3244301) (lf 76967290503180)) (node (node (lf 128105521160357) (lf 9076689888258703278118) (lf 128105521160357) (lf 128105521160357)) (lf 1761367) (lf 3440993) (lf 1126034056657403916)) (node (lf 12685058213) (lf 1621361844068098088) (lf 8855401020266358947884) (lf 1126015365093670926)))) (node (node (node (node (lf 11074117765) (lf 882790193923571732) (lf 11074117765) (lf 11074117765)) (lf 16711622839) (lf 7583948847) (lf 747687700647411745)) (node (node (lf 9731956877) (lf 909817289648668694) (lf 9731956877) (lf 9731956877)) (lf 8412670172896167502018) (lf 136905708339384) (lf 1125990075923202056)) (node (node (lf 160531650773029) (lf 1126008768829112346) (lf 160531650773029) (lf 160531650773029)) (lf 6375989323) (lf 3211559) (lf 1098955282677153804)) (node (node (lf 97318390243469) (lf 1126010970670972996) (lf 97318390243469) (lf 97318390243469)) (lf 138003407855819) (lf 3285391) (lf 945833992576483342))) (node (node (node (lf 1188989885655154697) (lf 882796790993436692) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 4094124077) (lf 68727329415221) (lf 630578716099051528)) (node (node (lf 5704687637) (lf 945863679390810134) (lf 5704687637) (lf 5704687637)) (lf 8486430125394151096454) (lf 139105067245757) (lf 9076689871766028861448)) (node (node (lf 100617059377319) (lf 8560036937906308562980) (lf 100617059377319) (lf 100617059377319)) (lf 1646737) (lf 3375425) (lf 7748371178268217606156)) (node (node (lf 96768768655502) (lf 9003056051943247773766) (lf 96768768655502) (lf 96768768655502)) (lf 12987084340327049003040) (lf 3506557) (lf 7305649321597894688782))) (node (node (node (lf 1206988891270283277) (lf 945864778902454292) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 4228341791) (lf 2023543) (lf 9002650693891923230728)) (node (node (lf 6107160603) (lf 1098993765584617494) (lf 6107160603) (lf 6107160603)) (lf 13490512009) (lf 3187075) (lf 639588114377064460)) (node (node (lf 89464347826477860678582280) (lf 1126027461198151716) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1744981) (lf 3162443) (lf 7453376395475658784780)) (node (node (lf 8855234388183685070992) (lf 9076843034835289964626) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 16577798375) (lf 6420241642551826022428) (lf 7748524301755060109326))) (node (node (node (lf 1216014783430656015) (lf 1108019656671526932) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 1564861) (lf 140204310192311) (lf 882780298318888968)) (node (node (lf 12617752730) (lf 7305658335394219212826) (lf 12617752730) (lf 12617752730)) (lf 8634058123378647646346) (lf 3244303) (lf 882782497342128140)) (node (node (lf 8560081976655523119240) (lf 9076743931454231822374) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 47834326425623) (lf 3162467) (lf 738668406630416398)) (node (lf 1499191) (lf 9150666052579048063144) (lf 9371873826633658515502) (lf 9076897040647423164430)))) (node (node (node (node (lf 9597689991) (lf 1044919782924828692) (lf 9597689991) (lf 9597689991)) (lf 16711622825) (lf 201218144714798) (lf 1044925280483049505)) (node (node (lf 97316510998665) (lf 1107975676205760534) (lf 97316510998665) (lf 97316510998665)) (lf 8412670172895966150788) (lf 140204578791643) (lf 9076545756577952743432)) (node (node (lf 99517145063557) (lf 9076743924857162055706) (lf 99517145063557) (lf 99517145063557)) (lf 13893197967) (lf 3424553) (lf 6125012663782550487052)) (node (node (lf 103365704188044) (lf 1126015368717549636) (lf 103365704188044) (lf 103365704188044)) (lf 137453652033738) (lf 3178869) (lf 137448483110926))) (node (node (node (lf 7379382255801213173892) (lf 1044926379994693652) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8389107741) (lf 13724936103172250681396) (lf 7748263089678137262088)) (node (node (lf 5838725143) (lf 137452107366422) (lf 5838725143) (lf 5838725143)) (lf 48933166964805) (lf 2089087) (lf 9002920909869565952008)) (node (node (lf 1035927981531660455) (lf 7748515306650433257508) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 63227757764691) (lf 3547567) (lf 7231871351402665394188)) (node (node (lf 3288719377) (lf 1126034060549718086) (lf 3288719377) (lf 3288719377)) (lf 1876163) (lf 6420151563962208682000) (lf 1125990076325855246))) (node (node (node (lf 95118293082253) (lf 945866977925742612) (lf 95118293082253) (lf 95118293082253)) (lf 12819325111) (lf 69827109511223) (lf 693629111150739464)) (node (node (lf 120409073901723) (lf 137454523580438) (lf 120409073901723) (lf 120409073901723)) (lf 128106595131529) (lf 3350935) (lf 7231763265011608305676)) (node (node (lf 128104447402149) (lf 7453367402570055188518) (lf 128104447402149) (lf 128104447402149)) (lf 64327672045637) (lf 3342667) (lf 9076689873965052117004)) (node (node (lf 1491124) (lf 1126035160866668626) (lf 1491124) (lf 1491124)) (lf 16577781927) (lf 7600842271570151194654) (lf 1126008768023805966))) (node (node (node (lf 6420178585566483398790) (lf 747682203089190934) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1548465) (lf 1144050661371592886) (lf 1044909887320145928)) (node (node (lf 17044242358287) (lf 9076545766473557393434) (lf 17044242358287) (lf 17044242358287)) (lf 42336231399437) (lf 3490065) (lf 1044912086343385100)) (node (node (lf 3959808045) (lf 1126034058402234406) (lf 3959808045) (lf 3959808045)) (lf 135804116164807) (lf 3309923) (lf 909805195020632078)) (node (lf 12416639143) (lf 9150666052578913616040) (lf 9298276037806919712880) (lf 90162369576980))))) (node (node (node (node (node (lf 1597573) (lf 115454224023572) (lf 1597573) (lf 1597573)) (lf 1107989974287311014) (lf 8389238829) (lf 882782497342234636)) (node (node (lf 7600842271574514024582) (lf 1044919782924828694) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1663171) (lf 66528440295513) (lf 7305604282303086018568)) (node (node (lf 12751986830) (lf 9002893898167406329882) (lf 12751986830) (lf 12751986830)) (lf 13758980237) (lf 3522847) (lf 738667307118805004)) (node (node (lf 1417261) (lf 9002902928456405270596) (lf 1417261) (lf 1417261)) (lf 8120901705) (lf 3342697) (lf 137448483094542))) (node (node (node (lf 13356032135) (lf 882795691481792532) (lf 13356032135) (lf 13356032135)) (lf 12685107355) (lf 16175136944) (lf 1107976775717404705)) (node (node (lf 679957) (lf 945847186716147734) (lf 679957) (lf 679957)) (lf 179225630408775) (lf 1144052860663447738) (lf 9002893888271801679880)) (node (node (lf 1026919682362613892) (lf 9076897047244492931098) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1695945) (lf 3309867) (lf 8559982881516640485388)) (node (node (lf 385063) (lf 1126035159927144516) (lf 385063) (lf 385063)) (lf 8389369933) (lf 3449251) (lf 7748326143371455447054))) (node (node (node (lf 9597722763) (lf 909834881834975252) (lf 9597722763) (lf 9597722763)) (lf 12685058221) (lf 139104664461493) (lf 639585915353808904)) (node (node (lf 12349284488) (lf 137452241600534) (lf 12349284488) (lf 12349284488)) (lf 57729259970569) (lf 17114808566) (lf 9076743914961557405704)) (node (node (lf 22542605918217) (lf 7748524313849688014884) (lf 22542605918217) (lf 22542605918217)) (lf 7718232147) (lf 3342661) (lf 1125991175703281676)) (node (node (lf 16174686383) (lf 9003056054142271029322) (lf 16174686383) (lf 16174686383)) (lf 16443580645) (lf 6420223625954293252120) (lf 1125991175837499406))) (node (node (node (lf 7526974222789667537028) (lf 1044950569250865172) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 12819292319) (lf 13798732086666477846614) (lf 945830694041583624)) (node (node (lf 981886983952621706) (lf 7231862351899992031258) (lf 981886983952621706) (lf 981886983952621706)) (lf 181424653697099) (lf 3211529) (lf 9002650696090946486284)) (node (node (lf 97318121808009) (lf 1126007670122774566) (lf 97318121808009) (lf 97318121808009)) (lf 14295908548) (lf 3539287) (lf 9002956940865608237068)) (node (lf 11363464596172608667668) (lf 62129453998121) (lf 8855355984270085161004) (lf 8560235084195285319694)))) (node (node (node (node (lf 9463472261) (lf 16777396244) (lf 9463472261) (lf 9463472261)) (lf 12416639157) (lf 200119438377004) (lf 882790198017556506)) (node (node (lf 10035244966473436856328) (lf 747687700647411734) (lf 10035244966473436856328) (lf 10035244966473436856328)) (lf 178125984563269) (lf 136905708437736) (lf 9076491713382424199176)) (node (node (lf 270353) (lf 8560181047596826542106) (lf 270353) (lf 270353)) (lf 1695823) (lf 3309861) (lf 909804095509020684)) (node (node (lf 499757) (lf 8560199085085080240196) (lf 499757) (lf 499757)) (lf 52232909905995) (lf 3342701) (lf 882783596853772302))) (node (node (node (lf 40133852274697) (lf 1044925280483049492) (lf 40133852274697) (lf 40133852274697)) (lf 16845856923) (lf 2007157) (lf 945863679390810145)) (node (node (lf 1946361877) (lf 137450093854742) (lf 1946361877) (lf 1946361877)) (lf 127008023060679) (lf 2072701) (lf 7748524298456525225992)) (node (node (lf 161631296618535) (lf 7305658340891777351716) (lf 161631296618535) (lf 161631296618535)) (lf 1974477) (lf 3440955) (lf 6125057699778824273932)) (node (node (lf 97318524477583) (lf 9076707920249398837318) (lf 97318524477583) (lf 97318524477583)) (lf 8523604047) (lf 3391869) (lf 1125984578767634446))) (node (node (node (lf 13624270987) (lf 1107993268392067092) (lf 13624270987) (lf 13624270987)) (lf 16980091053) (lf 1135043461982748852) (lf 7453124191697502322696)) (node (node (lf 3959660571) (lf 1107996566926999574) (lf 3959660571) (lf 3959660571)) (lf 128106595147973) (lf 1056893) (lf 1126034056388968456)) (node (node (lf 57728185999397) (lf 1126008769500200996) (lf 57728185999397) (lf 57728185999397)) (lf 117661972979906) (lf 3293511) (lf 8560172032700990390284)) (node (node (lf 11879653521) (lf 1126034060818153546) (lf 11879653521) (lf 11879653521)) (lf 16443547813) (lf 7527172385566955733016) (lf 8560172033800502018062))) (node (node (node (lf 7527046286980976582788) (lf 1099005860212703252) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 17114325151) (lf 136905775440055) (lf 693629111150755848)) (node (node (lf 85837127663781805736280084) (lf 9076536759274302636058) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8634058124478226456770) (lf 3293453) (lf 693631310173995020)) (node (node (lf 128104447385737) (lf 1126010968657707046) (lf 128104447385737) (lf 128104447385737)) (lf 65426915254355) (lf 3473761) (lf 1126035156169048076)) (node (lf 16443220149) (lf 1621357445551554600) (lf 8855364992568851546158) (lf 9003056021156922195982)))) (node (node (node (node (lf 13221601413) (lf 891797393312530452) (lf 13221601413) (lf 13221601413)) (lf 12416622761) (lf 8523472943) (lf 747687706754334756)) (node (node (lf 97316511015049) (lf 945846087204503574) (lf 97316511015049) (lf 97316511015049)) (lf 7822338331541218279556) (lf 136905574121656) (lf 7231871349203642138632)) (node (node (lf 160532187643941) (lf 7748542322750639390746) (lf 160532187643941) (lf 160532187643941)) (lf 5302214671) (lf 3227943) (lf 1107962482066112524)) (node (node (lf 103915460010125) (lf 8560235113882099269700) (lf 103915460010125) (lf 103915460010125)) (lf 120410684874907) (lf 3309935) (lf 1044913185855029262))) (node (node (node (lf 1188989886728962057) (lf 891803990382395412) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 4094124061) (lf 64329148440629) (lf 5682227753418909384712)) (node (node (lf 46732801155093) (lf 1044942872669356054) (lf 46732801155093) (lf 46732801155093)) (lf 8486466154191170060422) (lf 16980590836) (lf 1126008767621152776)) (node (node (lf 100616656707719) (lf 9076545771971115532324) (lf 100616656707719) (lf 100616656707719)) (lf 1974417) (lf 3408193) (lf 8560027917512914272268)) (node (node (lf 104465417232526) (lf 9076843028238220197958) (lf 104465417232526) (lf 104465417232526)) (lf 2900082) (lf 3383707) (lf 7748371179367729233934))) (node (node (node (lf 1207006484530069517) (lf 1098987168514752532) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 4228309023) (lf 66528440377431) (lf 9076437670186895654920)) (node (node (lf 6107389979) (lf 1108000964973576214) (lf 6107389979) (lf 6107389979)) (lf 128106595147913) (lf 3219847) (lf 5682236762817187397644)) (node (node (lf 97318121824421) (lf 1126034058268016676) (lf 97318121824421) (lf 97318121824421)) (lf 64327135158341) (lf 3195211) (lf 7748524300655548481548)) (node (node (lf 12550856885) (lf 1126027464285159506) (lf 12550856885) (lf 12550856885)) (lf 15638257863) (lf 7527046286976412385308) (lf 8560181040999756775438))) (node (node (node (lf 1216014783430770703) (lf 137455328985108) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 1564857) (lf 135805189939383) (lf 891787497707847688)) (node (node (lf 103364630364300) (lf 7748380193164053757978) (lf 103364630364300) (lf 103364630364300)) (lf 8634058124478159274122) (lf 3293455) (lf 891789696731086860)) (node (node (lf 8560118005452542083208) (lf 1126015366704283686) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 65426781003799) (lf 3195235) (lf 747675606019375118)) (node (lf 65424767508519) (lf 8855486620552901755048) (lf 7896134307331279798330) (lf 1126034056791621646)))) (node (node (node (node (lf 11208302727) (lf 1098962979258581012) (lf 11208302727) (lf 11208302727)) (lf 16711622809) (lf 201219084238894) (lf 1098968476816801825)) (node (node (lf 9731940489) (lf 137449959620630) (lf 9731940489) (lf 9731940489)) (lf 1630279) (lf 140204578791611) (lf 7305793433487435923464)) (node (node (lf 125906229469349) (lf 1126015365898977306) (lf 125906229469349) (lf 125906229469349)) (lf 13893165199) (lf 3522857) (lf 7231817308207136849932)) (node (node (lf 846773498580074636) (lf 9003056050843736145988) (lf 846773498580074636) (lf 846773498580074636)) (lf 137453651968154) (lf 3277173) (lf 6051225688587089690638))) (node (node (node (lf 7379454313395251101828) (lf 1098969576328445972) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12685107381) (lf 13724918087124272185396) (lf 8559919828922833928200)) (node (node (lf 13745439023113) (lf 909835981346619414) (lf 13745439023113) (lf 13745439023113)) (lf 57729259987013) (lf 8523800671) (lf 9076707886164538376200)) (node (node (lf 1035923583082487942) (lf 8560172045895129923620) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 6107603027) (lf 3178821) (lf 7305658327697637818380)) (node (node (lf 7583703057) (lf 1126035160061362246) (lf 7583703057) (lf 7583703057)) (lf 1925351) (lf 7895891089861657165840) (lf 7231871352502177021966))) (node (node (node (lf 112710479093893) (lf 1044946171204288532) (lf 112710479093893) (lf 112710479093893)) (lf 12819325103) (lf 69826975260759) (lf 738665108095533064)) (node (node (lf 837756402579759242) (lf 1108019656671526934) (lf 837756402579759242) (lf 837756402579759242)) (lf 15638012041) (lf 3482023) (lf 7305550241306580729868)) (node (node (lf 97318121824393) (lf 7748515307749944885286) (lf 97318121824393) (lf 97318121824393)) (lf 64327135043605) (lf 3293523) (lf 1126008767889588236)) (node (node (lf 1523892) (lf 9076897090125446414440) (lf 1523892) (lf 1523892)) (lf 15503777959) (lf 6420241649148895789096) (lf 7748542316153569624078))) (node (node (node (lf 7600770206283894702214) (lf 882790193923571734) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1515697) (lf 1117028512710705334) (lf 1107960283042856968)) (node (node (lf 86441664369572614550798358) (lf 1125991176642805786) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 6241755211) (lf 3424537) (lf 1098955282677137420)) (node (node (lf 163831125229612) (lf 1126035157913878566) (lf 163831125229612) (lf 163831125229612)) (lf 14430126278) (lf 3342691) (lf 945833992576466958)) (node (lf 16577405111) (lf 16846250187) (lf 747672307484598280) (lf 91262015422484))))) (node (node (node (node (node (lf 1138823) (lf 127550328324116) (lf 1138823) (lf 1138823)) (lf 3825655849) (lf 200119438671948) (lf 90162369667092)) (node (node (lf 1187857) (lf 1098962979258581014) (lf 1187857) (lf 1187857)) (lf 1728707) (lf 66528440295481) (lf 7748326140072920563720)) (node (node (lf 270367) (lf 9076680874462378754074) (lf 270367) (lf 270367)) (lf 112713566560397) (lf 3178789) (lf 747674506507763724)) (node (node (lf 401453) (lf 9076689904751377694788) (lf 401453) (lf 401453)) (lf 5973286937) (lf 3178861) (lf 693632409685639182))) (node (node (node (lf 891803995215036551) (lf 891802890870751252) (lf 891803995215036551) (lf 891803995215036551)) (lf 16845873339) (lf 7986913395) (lf 1107976776456257574)) (node (node (lf 221207) (lf 1044926379994693654) (lf 221207) (lf 221207)) (lf 179226167279687) (lf 1144052860663316666) (lf 9076680864566774104072)) (node (node (lf 1026919682631049348) (lf 1126034057596928026) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1974479) (lf 3326251) (lf 9002704739286475030540)) (node (node (lf 516143) (lf 7748542346939895201862) (lf 516143) (lf 516143)) (lf 8389369885) (lf 3187075) (lf 8559982882616152113166))) (node (node (node (lf 10403029131) (lf 945863679390810132) (lf 10403029131) (lf 10403029131)) (lf 12685058205) (lf 139104664330421) (lf 6051171642093026263048)) (node (node (lf 1269787) (lf 945866977925742614) (lf 1269787) (lf 1269787)) (lf 57730333745161) (lf 17114808510) (lf 1126015364691017736)) (node (node (lf 57727112241189) (lf 8560181053094384680996) (lf 57727112241189) (lf 57727112241189)) (lf 7718264915) (lf 3162439) (lf 7305793435686459179020)) (node (node (lf 11879686313) (lf 9076843030437243453514) (lf 11879686313) (lf 11879686313)) (lf 15638241477) (lf 7895963151853741735960) (lf 7305793436785970806798))) (node (node (node (lf 7527046280383705464964) (lf 1098993765584617492) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 17114325175) (lf 13798732086666477846582) (lf 1044909887320129544)) (node (node (lf 1286173) (lf 7305649328194964455450) (lf 1286173) (lf 1286173)) (lf 181425459003467) (lf 3293449) (lf 9076437672385918910476)) (node (node (lf 128104984289445) (lf 7748524314949199642662) (lf 128104984289445) (lf 128104984289445)) (lf 16376307922) (lf 3539291) (lf 9076743917160580661260)) (node (lf 12416622757) (lf 66527500509225) (lf 7896134299634698403884) (lf 9002956941965119864846)))) (node (node (node (node (lf 11074084997) (lf 738675003700232212) (lf 11074084997) (lf 11074084997)) (lf 12416639145) (lf 8523751503) (lf 1107970178647597082)) (node (node (lf 79724190736521) (lf 882795691481792534) (lf 79724190736521) (lf 79724190736521)) (lf 178126521434181) (lf 1121531563521933496) (lf 1125984578364981256)) (node (node (lf 1351717) (lf 9002902905366661087258) (lf 1351717) (lf 1351717)) (lf 5302214727) (lf 3326245) (lf 945832893064855564)) (node (node (lf 368653) (lf 9002920942854914785348) (lf 368653) (lf 368653)) (lf 50033349713947) (lf 3211631) (lf 891790796242731022))) (node (node (node (lf 40134926016521) (lf 1107975676205760532) (lf 40134926016521) (lf 40134926016521)) (lf 1126004373065261210) (lf 66528306159669) (lf 945863682545041476)) (node (node (lf 5704458261) (lf 891820483057057814) (lf 5704458261) (lf 5704458261)) (lf 8486466157489772093634) (lf 8389566525) (lf 8560181037701221892104)) (node (node (lf 161631833489447) (lf 7453232293481722200100) (lf 161631833489447) (lf 161631833489447)) (lf 1679505) (lf 3506491) (lf 7231862344203410636812)) (node (node (lf 105015105872015) (lf 8560235114981610897478) (lf 105015105872015) (lf 105015105872015)) (lf 8523603999) (lf 3416479) (lf 6125057700878335901710))) (node (node (node (lf 13624369291) (lf 137452107366420) (lf 13624369291) (lf 13624369291)) (lf 16980091037) (lf 1117027413064843444) (lf 7748272096877392019464)) (node (node (lf 50031738724379) (lf 137452510068758) (lf 50031738724379) (lf 50031738724379)) (lf 110514274869385) (lf 1056889) (lf 1126035155900612616)) (node (node (lf 57727112224777) (lf 8560235096289913225252) (lf 57727112224777) (lf 57727112224777)) (lf 119860996235458) (lf 3342663) (lf 9076680866765797359628)) (node (node (lf 16174686377) (lf 1126035160329797706) (lf 16174686377) (lf 16174686377)) (lf 15369543845) (lf 7896107267041817853976) (lf 9076680867865308987406))) (node (node (node (lf 1171471) (lf 1108013059601661972) (lf 1171471) (lf 1171471)) (lf 9371806279240076607646) (lf 136905775308983) (lf 738665108095549448)) (node (node (lf 103914386186381) (lf 1125990077131161626) (lf 103914386186381) (lf 103914386186381)) (lf 8043708269824413548682) (lf 3326221) (lf 738667307118788620)) (node (node (lf 128104984289417) (lf 8560235097389424853030) (lf 128104984289417) (lf 128104984289417)) (lf 65427317907539) (lf 3514795) (lf 78066802130958)) (node (lf 16443154597) (lf 1621361843598065704) (lf 9150512897748741242926) (lf 9076842997451894620174)))) (node (node (node (node (lf 13221798021) (lf 909811792090447892) (lf 13221798021) (lf 13221798021)) (lf 12416622745) (lf 201219084517454) (lf 945846087204503585)) (node (node (lf 9731956873) (lf 1044925280483049494) (lf 9731956873) (lf 9731956873)) (lf 8412634141899923931268) (lf 139105067163835) (lf 7305658325498614562824)) (node (node (lf 160532187676709) (lf 8560235090792355086362) (lf 160532187676709) (lf 160532187676709)) (lf 5302181903) (lf 3309863) (lf 137448348893196)) (node (node (lf 96768634421388) (lf 9002956971651933814852) (lf 96768634421388) (lf 96768634421388)) (lf 138003407855771) (lf 3342703) (lf 1098956382188781582))) (node (node (node (lf 92918464454791) (lf 909818389160312852) (lf 92918464454791) (lf 92918464454791)) (lf 8389107771) (lf 68727597867061) (lf 6051162634893771505672)) (node (node (lf 2080579607) (lf 1098986069003108374) (lf 2080579607) (lf 2080579607)) (lf 8486466157489704943750) (lf 16980590780) (lf 7748542312855034740744)) (node (node (lf 127005875314855) (lf 1125991177313894436) (lf 127005875314855) (lf 127005875314855)) (lf 1728595) (lf 3440961) (lf 9002749775282748817420)) (node (node (lf 104465350049934) (lf 1126027463479853126) (lf 104465350049934) (lf 104465350049934)) (lf 1892581) (lf 3473791) (lf 8560027918612425900046))) (node (node (node (lf 1207006484530167821) (lf 1107994367903711252) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 8523341879) (lf 66528440377399) (lf 1125977981295116296)) (node (node (lf 120407194837147) (lf 137453047005206) (lf 120407194837147) (lf 120407194837147)) (lf 15638012101) (lf 3252619) (lf 6051171644292049518604)) (node (node (lf 101716168335525) (lf 1126035157779660836) (lf 101716168335525) (lf 101716168335525)) (lf 46734814781461) (lf 3244363) (lf 8560181039900245147660)) (node (node (lf 12483739828) (lf 9076897078030818508882) (lf 12483739828) (lf 12483739828)) (lf 15638257831) (lf 7600842270470639566876) (lf 9002902898769591320590))) (node (node (node (lf 113809185431687) (lf 137455463219220) (lf 113809185431687) (lf 113809185431687)) (lf 1564849) (lf 1144050661371723990) (lf 909801896485765128)) (node (node (lf 12617752716) (lf 8560036932408750424090) (lf 12617752716) (lf 12617752716)) (lf 1679437) (lf 3326223) (lf 909804095509004300)) (node (node (lf 8560118009301034123400) (lf 1126027461332369446) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 65426780905495) (lf 3228003) (lf 882783596853755918)) (node (lf 65425170161703) (lf 9150634525732254580904) (lf 8855365006862502707272) (lf 1126035156303265806)))) (node (node (node (node (lf 13355786375) (lf 1107970178647539732) (lf 13355786375) (lf 13355786375)) (lf 1531963) (lf 1974385) (lf 1098968477689872420)) (node (node (lf 11879456905) (lf 882796790993436694) (lf 11879456905) (lf 11879456905)) (lf 47834058006599) (lf 140204578660539) (lf 7453367386077380771848)) (node (node (lf 810742502202318980) (lf 9003056027753991962650) (lf 810742502202318980) (lf 810742502202318980)) (lf 113813078204559) (lf 3162411) (lf 7305604284502109274124)) (node (node (lf 1433647) (lf 9076843027138708570180) (lf 1433647) (lf 1433647)) (lf 6241869901) (lf 3211639) (lf 6125012664882062114830))) (node (node (node (lf 7379454317793297612932) (lf 1107976775717404692) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12685107373) (lf 13724936101522781667380) (lf 9076428662987640897544)) (node (node (lf 84628054252200188107194376) (lf 945864778902454294) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 40136939708425) (lf 8523800639) (lf 1126010966644441096)) (node (node (lf 1035927981128999046) (lf 9002893903664964468772) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 7718215763) (lf 3195205) (lf 7453232280287582666764)) (node (node (lf 11879702701) (lf 8560235117180634153034) (lf 11879702701) (lf 11879702701)) (lf 1892547) (lf 6420223621556246741008) (lf 7305658328797149446158))) (node (node (node (lf 112711552835717) (lf 1098989367538040852) (lf 112711552835717) (lf 112711552835717)) (lf 12819325087) (lf 69826975260727) (lf 747672307484491784)) (node (node (lf 981871590655615114) (lf 137455328985110) (lf 981871590655615114) (lf 981871590655615114)) (lf 1044945627757707400) (lf 3514795) (lf 7453124193896525578252)) (node (node (lf 128104984289447) (lf 8560172046994641551398) (lf 128104984289447) (lf 128104984289447)) (lf 102762974726248130400632852) (lf 3424597) (lf 9002920912068589207564)) (node (node (lf 1523894) (lf 1126034062831419496) (lf 1523894) (lf 1523894)) (lf 1108013067185733798) (lf 7379481348182792060968) (lf 8560199055398266290190))) (node (node (node (lf 7600842263877932630150) (lf 891797393312530454) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 104466222612656) (lf 1144050110474928310) (lf 137448080457736)) (node (node (lf 104464276209806) (lf 7305793443383040573466) (lf 104464276209806) (lf 104464276209806)) (lf 5167996941) (lf 3490077) (lf 1107962482066096140)) (node (node (lf 19998818348) (lf 7453376426261984362564) (lf 19998818348) (lf 19998818348)) (lf 16510542034) (lf 3178857) (lf 1044913185855012878)) (node (lf 12819292327) (lf 16779141322) (lf 747672313591545864) (lf 107756703105044))))))
set_option maxRecDepth 524288 in
private def p23205 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x50c0bf8b1f94a2044a58ec50d0a4a2c5a58dc5410b02103258cc4db162f044c0bf8b158286067c09e4b13808e0054588c281001516661408598961f120c586c5750b3e11a2585c0a910f52c2605588f294ff0f3c14d45a983de16822d3c3cf002e0a6a19cc33905cd10e61ac843c8803120c21c840107d1169618682e48b4308b40ee459d802e049a2cdc2a10b270b9415c82f7052d15be17f82e48ad3004c54b453b815623da298c1dd03c22a72260c20d04090e460f081dc82130c441544107820e0e42076c10901d9043626584c0811b043404640bf821602fa258c4cd0961140629d85008a0715bc28144ef8a6213ba274c53109d113b62b484ec89cf15a427345898b2616722c0c5a10b1113ae2d084ea8aff16a42c044e58b5213922bdc5a70b3515b62d3857e876b15ec1da43b38ada0eca293c2810a4d03f608380fc811704340454299802e0a6229bc23f1519146e1408a7e852f0a0414b42f1850a0bc214ac28105290a6e140829a869b0a1c1a6429385020a4a15ac28305690ac614182b085670a0c159434f850e0d3a176c28505d90bd614282f485df0a1417742f3850a0bca282c2810a0909c60a982710a6e169428d4571895a12a229cc271076615c429c49f586ea2232299c53304e116460a3812e836f0ed44fa8590836706cc13b81b6960f0be41464b058a921422503c507022515ce2b983b489b313641748389140e0d461438350940f0dac5034b038b5e0a9a514ca2905d12aae55582a4960316bc1464aff85ee0b9257ec00d152d2bee15e8af986aa0a3a57bc2bd05152bd60f9836b159d13de29884f68b6b16d409844f58ad213d2579c37705512bc60a4812e8b47164c2d14aef803e002a576c01d00152bae1548ae98a92148254ec1170a0f0ed454e850695cf2b842a54ae5802e048a571cad90a952b862d0859095bf169c283811295bb27b429f4adb8a7a0a4256cc5a10b22107256bc52305512b360d28acc8af315e41da4ad5949a04ba0bec17d15a7087c0ef4ad18aaa10742c7c5a90b1d2b3e52e8130959b2934098457d8afa0ed22bac57507692b2e1df83b7002a0a5a564c1a902fd156618a82e90ab215a42928ac78352060a562c2bd051928160ac812280870ed450282a48083010c00080408887110c1e14ac388360b942caca350b292ae60e481988a0b00441e38ab889c30844061439181fa0e4427085048ac30b342b043fb87f60a3a27dc56f09f52b061e285b387a60f0a2d8c28300220b3c14b44ff8b6615bc27f459987960f0a2b5c04b145d0a661e782988acf01340054561878e0fc226fc4df0ac113f6026859889f30ecc27e85a50ad5137626e84f889c313842b3455f8b62157a2cfc5a90b3d2afe1e6844c957b01240054abb879a049255cc2db052d2a8e5518114956f00340054ab5940a0ed2520c3b514820b92559c04b0b33008400543fb9546044a1fcc3fb076e0fe22a8c5990aa11476270851c956305b40914aaf809e002a02cc05900152ab61538aab851e16be51185468b5b16bc2d64aa993f20602553caa70521134e2698507022d2a9e2a2850f022d2a96534812e954714342a1c5690a852a861ee83c28b6316942d84a9f851a14f61da853d153b169c2b94a9b845a077a54cc04b01c92a5e023800a94730bec51c4a5b8a22138e2d384e28a33146452d82a6952b012c00542b785060ada549c04700cd2a461208a8f84b609fa546c1bf033114d629a827093ef0ed44fb817e9517108420d4a8985020a62543c11902f12a1627f822309be14ba541c3ff07852a0602380628ae313842b84a7f878e0a620ecc22b03fe076253ec27704e6066253dc22b03fe077a294c5a50a5129e61eb83c294ef00940054a37946e060207fc25f01fd13c627885a90aa9144e1da8513025929d603a8a7389e6152a2dac0750a2a13ce2d084f28a5716d429542af85060aba538c4cd09a21022537c3cd0785295628f85878b4e161a2a6ca550549148e2b4854c89af135c2914a6d8346060a535c12d022a29a652285108a4f011452344db89b6149a533c527051a136c2a24a6585d228dc0c14a6394520a92530c13114bf136c28c4a5d8a320aa452dc4db0a9d29662d484f094af003c0914a558a9a15a428b4a118022284251dca3b0769155e2d085568a1f136c2874a53850a0054183829a94a3291428f455d8ad21572527c1a502fd29361da85138a2616a42ba4a4b828e0452524c1ab0261291e00a800a948b169c2834a4389b20b9a520c9f50aad28fe047801b147b011403f4a3b8af6282651a82e88aef15dc5044a3985ce28941464a378a4a28d62b4855894670be417344d98ab20ed426c857a943b28740ef4a31808a28be011800a945b0c3c1748a2b855228a62a48554944f0b9c1488a258aa6288e2d3853c94430114047807e943f050c09644d589aa144c50ec1f30261286e187841a93d706944f58a198a421354289812c942f064417f8a1581d2015a509c0451423006c0054a0f808a002a506c2f90521282e0c581169413109c1da4a07876a0aa4502c5750a9316a42a445238a460602501c3b513ee060a500c5a10a4527fe291842709ae27f62bb83b493e306944f849fb93d627e61da89f78a4627d62d0857693e727ac4f8c13113df14844f6c5a90a2527ae0d2818293d3069409849e7861e0ba24f2c3db08f1) (q (ReplayFast.packedGroup 6 0x943da8945167622525ddc3110b25135e26b850a9773245c05388d08b27164c1524ba985f22ea25dbc54317512ed61a7829307120bdc1734bb38286052431b8011012e00f25d8c2f9175f27f41da85570a862eb61738bab87122ea61a783530521041e1d48106974f20b40508896974b0f1c1668296964b2ddc1da830d0a862c925d1c397069d2e860508822973f0f2c1b1829a97131e54050877e8eeb1e2c05087749143228405088348c130dac3044aff861a2bfc14b44a9895212e413984c8970f29144fa4b7986c60d3259fc2e90c130e241a8415182a20ed4304854313fa155c5b34b3793fa0ed42ab854316cd2ca619e8290962b02440314951815221e230fc2b9056505460a88b8f170d18265c781511711169601283dd053a0be420889fd0aea28042ab858115c215fc2cf838d0b4a1214243415182a22e3c30489510c3e05445c78609166e25461eb8025059a0acc18689511481291e19383f092a30f1c17b82ff052e005405286ee8c132e3c3048b370c3f0ed42918b93171518263048151004a0f745c789fd0aae0b9418682b305722ca42ba857f0842101c58a83ec8c13187c0a8802507ba0a741448281171e0bfc4fe85750822155c2bf859f071a02ac05488970b4a133c24283b10c12291c301441193fa15d450085570b02167c0bf8181033e087c0a081f308d612ec20a841116f20ba230fc151004a0f741b582b7061a27f42ab8b3e8c3b254430e861f07612e7629182a6971702a44484b7f81521e3a5bcc389094e12b42044b7588420fb230dc0a9115d181e0af813c8a670f141e144df814a19820fbca01168d07d627a852482a32dd40a884df0c3606945bc80ab0aea0ed44fe858f0b3e28d4500858105ce0b940bf81830712061c0c6821f040e1344207846b03ee07d4111852b0a6602943034b7986ea2e2c1da4b7589be054430d82f903ca0be41ba888e8c37062c5cc84df96ea05440c583b513fa28d4500858102fe137c5c8452d86e22de226fc2f908b70294419425589de15120a8c1511736095422d84df034a15d41da89ed146a0b9418785299702224226fc28903c9116e12a8b36880f10842ba83b513fa163c51a8a010b0210641738183080e12ec1c4821f095a129a1d8c57513fa15fc2c78a010b02121a1b7c4db02fd0d8600882cf15110bf616582b284ab09540d282890aea0ed44fe858f0b3e28d450085810306087c0f282e505ce0c3418a8389040e1084207846b03f22e3444b82c987aa0b341594207880e106425684bb094d07960d289fd140205fc0c6818703060ed42ae80ab0ae615ec2ba858f13da0bf4201840508360b2420c82e309960d2405285130262088c103845b0a5e14b429584df0a5214cc0f283b108760d8212ac37506d606942ba83b513fa27b42c78a35140205fc0c18187031a0dbc1ea82cd0aa20abc5c6830d04a90dbe1b7836d173a134421084030c362dfc1734b9d8832118c0984b9b83162e664fe8a01149d27d60a2811282a305444fa8b7496fb2ad45c949f5831627d42ba854916fa2e4c5cbc0a911412df61b88375114127d601180a90f16184e0d489f682a32e3c0a886131259146e008851a8c270c3c1da8a3505ca02ac17f861311c51856191829682a32e3c4fa829d05120ed451a80ab11c6054449983d5059a0acc18682e505fe184e589872c82a30ed451a838d0156238c4fe8581140215d42cf858f0afe1854309842105922df40d08487030e0634173838b02a10e361c6831305d12df62428b2f08d115461ea8b7c890f10840d082c9030e06341d9c2fd02a10b260d384bf08310686210818102fe1024205825103420e9411b81518a720ecc243855107d20fac0a882c8972b05fc1b881a90f7e149c39e82ff17212e4e18782a885430c3c1504b9185ca104c2054b8f831627f450085318302087c2984b8d80461e225bfc38b16fe04c25c5ca35111e0be41a182e697130be45c3c0a9111d2e16011878c9707068c5c0c1f9026109561da8a3505d20e3c12a450393de05fa12ac575076a29644f68a3500ea04c4174825503f20e3407ec22301fa140c2974b7f83ee07d429c4b7d859a0ad25bdcab5054d2de65bb82a912b12dde17c8a408437086c2484b75815222325b9ca5102fd2dc614083c70785289651282e496df062c5954b6d828a144a5b5c21f16d307cc0ef4b6785220cf41734b65953608b40f9846b09760294255838905ce0be44244571831e0bfc2b88b6387120b9a5b0c1a302fd2d7e00b82f705c629fc1a9834896bb092425c4b5b85860a9a2b8c181081a087c2b84b5985ca2d5e1868b5585660ae45834401802e0f3c17b8a7f052e0d4c15c840096a70b143424b51815623fa5a7c483087928ae1888a2b05c92d3611381dc9693260c48682f9071e290a596c37113062d241da8543146a2cb22cec3cf0b392d2e54d85a103f607fc0f5827e96930bfc17c87571626260a127c24f01ed2d1e10f8180968b055409e4b4383c2047a5a0c26502092cfe1a182e8967b062c5994b3b86222bca59cc2bf054d2cde1b883751121169623481f3027e050c1f783eb0572100c2d282b2966b0be41ab82909667053c0894b3183e60502597c1f315352cb619c82909657060408b821f07212ca60548896964f13b42924a47808e291a592c2b305720a32591c24d09712c860a0813f033e) (ReplayFast.packedGroup 6 0x15fc2c08557140205fc5c882ff06da16b40228bf101561d8c200894503de1d925f8c59b128a10040f787268b5b27f42c08557140205fc5c88bef0ae615ec2ba857f02a216b4300c0ab014a1dc22d6c7e5080225140f787e686db27f4500817f034a011c1b645358b5a14d222cc42107d2116420b459b8dc6012c392436d93fa16042ab8a0102fe2e4417f8a7117de0ed42ae852305120544025836d0dc21b8c36c8601053a0f740d0436d85fe012c2cd86e0834327f42ab838d0aea15fc2c08a0103420db42084bef95c2155c500831503522fb6301817e977b0d4c5de4beb83462eca067c2e7019e015a5f4c4b9179529fe1b5843f86a60d32202c3cf030a049c0f082f7080a29fc1a9843e97cf0e5c1a846f38de602843844be58e7601143de4be3814e227a5f0c1c703312eb617c8bac952f0a1c54b4bdf850e2a525eec245037e09fa5edc6f906ba1d9230bc3b50a86185c4ca4bb58026003c3b1863b129e1d2a5a1cb5d09491bd60098747166a1bd221cc9830e8e26140098483023e210c0f084388877061417c84050806260c3a389850026120c1f5843b02862d0a5d9c9fd0aea28044f68ba982fe061450fca1f024527de0c789f6971b0d5441e4b6984c6077a5b3c1eb169928761eb8a1c96bf2ddc174838f11fd251600b83cf1289288651086ac96af0c441724b3b94421a62583ca970ec52b2e15f868886730ed42a18b490e3e23fc5bb830d1442253c342428b876a150c4fe855716ee0a2c18682c50cea2884385428b85f20ce41454a338f461f1c1c78a32947b28f43e3459b8502005c5658b5f0b352bfe1b882a68b37005c1e782811596166c5bf4acb86e22a5c36e4a47864e0aca51ec2f916cd28760ad813c929f0b145834945824e07740c28b46926708540bb47b583de076a2b4c5690db51ece07380568b270bfc17c873b0f7a15460098a0e8a530d7450643b1831e01520a8c3b1171e05444fe83b50aea28042ab8ae10a4627b42a88bdb0c3a05fc30183150b261ecc01085291259164e2c98b81171918760d281a90b261ecc010892c8b27009401187ae8aa32cec4988469834a04c45b5818286df0dbc2ad43b18aa20ed42a189fd0aae0ec42348b8f0b260b94173830f07122ea449c45938aa20ed429189fd0aae0ec42348b8f05f22f6c49c455193fa2b842ab8a0107622e3c2a8817f031e164c301c2e50806106a2a8c9fd0b02155c1d88b8f0352180c1728b91061e063c2a8460385fe06a41da852313fa155c1d88469171e180c2938bdb0e61180e5ed87b28b270c3c18a85518f66149c39843b18c0615442c983dd171e27f42ba8a010aae1604570859f0306087c1d882e505ce0c341c482b7040e0dac20787b48c07164c1ee819f028207cc4fe85750aae167c30e8551171e0ec617c8824870b0be42ba857f13fa2b8414e842116ea0fac15c838505660ec418684bd082d15465c789fd1402155c2a8817f031e24cc1728407061a0c541648602926727f4500855102fe2b842c983dd0806106c18682fc8aa315d42cf89fd0aae164c1ee819f028207cc2a8861d85ca18661868415056e0dac235455188a611a42c983dd13fa155c0cf813d0282050c0d485750afe2b84144829d171e0bfc2a883e108422dd41f582b9070a120c159830d05d2105c1c484bd069e0d8c30e45518c060f1c166855105922ed41a583dd069e0d441b182ab1782180c1e38a468c071edc29387348b2711a45c789fd0aea28042ab858115c2167c2c9860305ca0b9c1c486190306087c103840f06a20dac3dacb6908d518664fe855705ce0e241da8543034a2ea449546038b2615d44f68b8f05f224ac0d28b81111d164e2ba89ed13fa155c5008b8f0c32060c10f859305ca101c18682c9143a24ca2c9c9fd140218640bf818f15c22e3c17b8403083610641868313062a132c2c987b505922e3c2938735171e149c30182890aea15fc14e83b1090a0fac1658bb292770edc15947b58dae0b2c56582b28b2727f45708619140205fc201841b062a2e3c2c987ae8c3327f42c08557171e067c0d281a90f5e164c1728b91061a063c39680931479164e17f85270e5911a65c7815108d225141878b77127627f41da855715c2148c17282ff0e6600542c9894f0842106c0d487b488d32e3c0a88bdd12620f741da854308d224ec30bcb5716ed11a62ba857f13fa2b842ab8a01171e05445ee893107ba0a7430b8619051211a40bf818f0e66005457f894f0842101c20d830d06260acc1d882b9090a0fa2234c2890aea167c2bf89fd0aae2e3c0a88bdd12620f7414e86170c32067c09e8141028607cc5ef836b082211a4235818f082a12f439982e5002a2bfc4a7848507612f7e2a882b5129e0ae45ba4bdd834a2e3c0a883b50a862f7449d82f916ee101c186894f16ab0f545aa4bdd971e05440d289f902fe063c3998183043e15d44f68bdd0f6b149c3da4bdd96d229225edc30f17b30ba45ebc38906a20dac5c94bd593020c3c57988b297a7259c1878af311492f461a98a0c8a370b6c28d4b2585f22c925e7c0a711212f36053888e904b2094050888e80db0284337406980da000c0344bcb894a099c2644bc9814e23fa5e3c4ab0946090c25c4bc591fe2f0e05388ae909702844254bc1842612425dfc2e9177b0e241a74593878e164a57fc3c7059a2bfc1594b3b8042))) (q (ReplayFast.packedGroup 6 0x103c4fe8bef02a2043c0f28592831b15d42cf83b50a4627f45f78557030e0a840a881a5031a0c3c4ac83d50c3207cc0558a9b11e106360c6895903430dc4154418d850625120c3c2a1030e06840d382f916ee0c3c0c68407051506365bb830f061a0be42ba859f076a150c4fe8bef0b02155c0cf8b91031e0a2c4a7818d0fa628843aa428b935e0f7430b41a783420a840c385750afe27f4570858114022654317862d0842069c20d8407061a0c3c1898487130212141ee861f07d1069e316862f076a148c5ea819f0aea167c4fe855707ba050409e81f3028618641c282e483430a840c383b50a8627f45f785810aae28040d381a105f22ddc173830d0516101c0c180d5122d06862ba857f076a150c4fe8bef15c216045008151132a18bc316895d0f9610840d284190836101c0bf84bd061e0bdc17f8487030a1d2c5da8485008a06820d3c2a1030e0ed42a189fd17de16042ab82c7034e0be45bb830d061e0a2c20389ae834f27f4570899512ba069c21081a514350b1e1508187076a150c4fe8bef0b02155c5008151053a0a0c0d382f916ee0c34145840702fe063c5da8b0685170be40cf81a517221f044b7818f129e2cec3a041a78aea15fc1da854313fa2fbc5708581140205444ca862f0c5a25743e58421034a012c20d840702fe0c4c17b82ff090e06143a58bb5090a068603383eb011e0524350418d87ba18640cf8b30830f0a840a889fd076a155c29185430a5a061c0d3800f031a0a2c17282e7061e0e3c5a48685129e23fa0c6c151054214b40c381a7002627f4570855708a60f740d082c70319069e4fe8bef0aae069c0c783b3071a0b94173830f071e28cc5a48339033e101a1c6c3b50a4627f42ab840105f20e32200c57116bd0ece0d3818f13fa2fbc570855705060f741638603061a0adc1b580ab0766101c3928a0f0f4d0ece17c89030c1618342d242c787ba15d42cf89fd0aae067c09e8141028607cc30c82e508060be44fe8ae10aae0ba420b838f0996240c3058384834f27f42ab83b50a461604500817f17220be40d382c7071b0c3c5a842c796be0ba4579838f10f9069e4fe85810aae28040bf8b9105f215d42bf8ae107ba10441b582b7056a0c3415c82e908b20e3c48141878a5a0ed42a1852313fa16042ab8a01054205440c381a707660a2e17f85710de9069e0a882a10a5a061c00989fd15c2155c22983dd0342168408d813d033e0636301830d06fe0ada0c3c5730af615d42cf857f13fa2fbc570855702a210042b4818f030e180c187838d080e2cb43ea8b6500960f040054187880215a40c6818f030e06142b9857b0aea15fc1da852313fa2fbc570855702a2067c0d382c705ca0c34187841508722cbc2ba859f13fa2fbc0a8846b08ce0dd4596848305161b6221cc7c70b52012c03f8b4b039a10e2163c2c7061e0e362d4843a858f100c1c682e9082e0e2425d82c7077a08b425542c7827a050c0ac82c70ae30dc45c94569876a148c4fe8ae10b02155c500817f030228f45c8821f077a02a417c8b35061e22ba200c5750b3e27f45f78ae10b02155c500815105060f742b8818f0802060c301821f061a0adc1b58569081f0b9c1c48207081e2cbc235456985f2002c0258568880315c40c783dd050615d42bf89fd17de05440cf840102790ece172830f0dea063c5c8817e83430f7414e89fd0b02155c500817f14e22e4417f82f90e9a18140d042c785f2100c31589830c521a745ba82c707652cd61748389095612ec20b842113062bcc45a4a3d93fa16042ab8a0102fe10445c8837106ea0be4457457187ba15d42bf89fd0b02155c500817f0822067c5c8836b06ea04f417c82b502860ae45ba88b48a5b15d44f689fd14020a842968469076a150c05588f1166a2042296c57513da0a840a8852d000a004c2b881a5165e04c22b8c3b50a8627f45f785570b260b9c5ca818f16521cea296c57513da0ed42a189fd17de2b842ab8a010542054429681a502fe0614301830f0ae228f40258bd30246050c597812a97a70eec005457193fa155c0d28ae1140205fc301830d02a22ecc1db82b708a60dfa296c3b50a8615c4296830f12b22cd441a452d876a148c5bb852d12b115c62ba857f13fa2fbc0a882830ae22e540c2818f024610060a1840100152e564fe8bef0b02155c500817f0b262e422b8c15113fa155c5f78283128a0c341da85430b0228041db83b9056615c415c800b0b260a345f249458b260b92372c30f05c91b662d487d68b5b04941228a8c8b3709a403e436d89de156a150c36d13fa2fbc0a88017079e0a04005859b054206140c781230286056c2d685130e8201143e045ad8156144c38d80450f3d0a8600b82810016166c4fe83b50a4616042ab8a01079e05fc0cf81a51722287417b829705720b345e98b9501560a84479459b93fa2fbc2c085571402005c1e780470096166c0c2818f0246050c0ad86d90a270694289459b82fe067c0d28b91143a0bfc36c436d93fa2fbc2ba857f02a2005c1e7828100160db40c2818f024e048c0a184010b5a01142cd80ab0ec610841f581ef09061d922cdc59b03de10841f584830e4d16b62d680ab0fca10841f581ef09061f9a2d6c7a703de10841f584830f51100606380470096166c21083eb0b52120c372436d82a2005c140800b13fa2fbc2b9857b0aea) (q (ReplayFast.packedGroup 6 0x76a3cfc79f014e1e2a64bc1a50c2d32563ce8c93814e1e22648c2bf051d2dfe5bf87d2991f1e4c052876e991b1e6405387aa990b323464287e6991b0d541ae877c99170af41534c89851e16bc57f4c87857e2ab2623c0a90f312cee1c98c4716753216054879699072d1c0ee4c818a862832521c33d148531fe1b98b7a98fb0be456d4c7b857a11aa63cc18b14e131de3c780a70f4507f60fe81da98eb02a43cd41e5834a0792202c0170809308612d8c2098b30f645f6462b82b218aa61bc3cd186d2d3e2138b4e852b0c8c14a4103841e040a61fc3d318b1309e1d38c2682eb0f3461f417382ea09f40b94c39809230e259dc3fd16752fd600e8bf497f30f245fc4c73831e05fa5a8c3c916a131861308c6098e309940804c1d87aa3072637c26d02090e361e7838c98db0b141474c6b849a12da550c283154131a660b81da852b0c9414b829507960d9a633c31703562b3a632c377054d318e3ea830f0fbd318624f84c698bf062454e4c5d86f60d4262dc363069d31661e2848907e5315e0ef847306a1315605180ab1055314e11281dc98a306240894c4f80362a525bdc2bd16f531360d4841a98970864220849489e30c540d584f0856f0ad419282b698930bcc623c32305e931160f581dc9887063c17f8a36988315fc2844c3f83de114261ec39506a130ee0ee820d03bd30e618382ee986f096c0938b9115750a661408298986b08ac10081de942700345094c3387a62dc2618c1fd03d2075a617c9fd15c22a2a1fac3d5059a0f1c1fa4c2d83de2aea615ca69022530a6244844c85430a842064a37946e0b9a613c23b096130961e2848907ed02d65118a45051e02d408a4c23844e129260bc215041a04fa041c35d058a120c1478c1707dd0206040800701053086112827e983f03dc06e4c1d85aa007c159403f80720ccc01f4c1b83b6066e11e81de832f065c13d819a820709f413c820d0332047a07fc10301fe077a081c265020506560f6827e8327064c0ca827e9833099c23984c8982f150c2c14c15809a0c7c1784c1387ae0fd2608c3db0785303e0ad83d7066a0ccc1fa4c0d87ae04fa605c159001e00741e483d7143a04943148c09827e098c1068bdc97e70f3c092462b803a003c315821704222fcc092462b80720ccc315411b8002046c09e4c07827a0edc0914c05896e11425fbc3d702b60f2410c821317ee0492601c26b09913006210840a94370bec50d4bff801e05a40924bfd858a0a325a4c38106a114e60128b48875b003c0ac8bfa84af0eb412b853897f7048c122812497f3056c1eb812317ef000409f4bf58c5205645f9c3b7027d2fc6123812697db125423c42418482018a274c4e90a892f9615f828c86270f741894bd5817a00d25e9c24d04fd2ed61c983509767058c2084b95862a0ba206cc24101b203ca5c8c20f16bd2dde18a84f185d213c403a4b6584be04125afc1c7047e09fa5aac35d051d2d460ad83d707ed2d2e17b829096930f741594b3b87260bca59ac2f905c92cc612f80db02012cbe0f781d6965b092c0794b27847e077222cc08300fe099422c421d843a031258fc18f07622c9c0bf4b0f87920482583c393069d2ade57482a495470bdc18682f0823304640ed41b7836e1072538c4d7022d134e0f084d294c72a8c1474a4d829204b2520c00d152d28f61ff8b708c1b0a043064a3383c2282a512c5870aa528860798068943728945064a0f85f62902502c025027d27ce2b6857292df0f9408949458b02102a3aaca4d14911d3600d8bde81f703ec37ac18303ea01d236cc049060e0bc22fbc421061e17da317c5210b1e2a2a316c427161d18ae00e800f02b200fa314c00f1409187e1a5837e8c3315ec2b94617828e04b2306c0170015182e21383b48b0b297c2c2460583e607840ed436f86de0b92301c01f156d169607d80748b3f06240bf4593835604b21a4c42906aa0d222b4c01f15f914b60d2812c89972c7c0c0446b8a7a0a3a02fc05f08d512f65048524890f10a4566405f8b4615e202cc05f00b11216552811288cf15d42bf83ee88b3012c080443b861e298c172443989d2153a20fc0210a4d105e0ac8411803a04f2200c2bd0801103e2d782a488032c0415243b38426124a07ac24101e90e3600b8296870b092c0cc4313804a05020dac1b3036a00940e0813e858f108420582a18b0227f2103c31503520ce20c6c48307d5061e0a882a1030e0f240c683d702b628740cf82c705f227f41da8a010aae1604570854303060b9c10f8389040e107c14682b907e90b1e50e819f06720c3c18982c713010ce64fe8a010aae2b845f6431382b628740cf83c9058e27f41da8a010aae2b842a1817f030a063c3018123061e1bd2163c3d7143a067c4fe8a010aae2b840bf8603061a0a2e16882b283cb07740ed81a7843e07cc4f9418d82a2061c1e489fd076a28042a1818d034e2ddc186830f051606940bf818f16aa07943aa428b96aa259a0d3c18d13fa28040a8818707920a844ae81a502fe063c0f2874a831b063417c8b36831b0ed42a189fd15c2155c5008151030e0f24150818d02fe063c301830f034e256437a8bb2834f27f42ab818d15c228040bf8603061a063c0a8818707920a8414183d5056e0dac05581a711e21c740f2c0131765069e4fe855715c228040bf86030306087c2ba859f0b02) (ReplayFast.packedGroup 6 0x99c0ef406b800e00040354d998316063c39847c183521f026a3c23d04ba09fa659c19105fe10846594d01802e00941ee813d140a2fcc6a382631a012c5e0a78b171679299618781a514c9365e2158ab515fd140e28181309a630d8c698482d904605244164d95828e197a1b7c18b06dd364e3fd80a9105513fe27f80ec9b2306145cc4d8f88522e6210bc217018136361ee82b68c2b0c9430a4d8b8312045a6c4c3231b0f0b5c14b4d85873a0d426c1c36305350b5616a801f007936061fe8bd494bb29740964d7f83be076c652823d04fd35f65a181dc9af70edc15b493b860624ec00182f092770b2c18182f1052e001c49d4c1185020f2c6084ae5879e2b926bcc37b17cd35de00885669aeb001c01d4d69956a0dca558c00f15612c0658082a689af062426b8c5094e3087c53840c98192014a1c6c2f70719177e0a281148a33146409845c5862a344a2dfc5df0b7e00b42e24a6d9ad229b26b9c5550ab627b46b8c4db1adf29245b58a6c9adb0f5c5b845f7858617da09dc15b07ae04ea6b5cb611ad327bc52445bb806200bc2dd4d6793da2e0a25ec4bd02fd33860d18ce09acb0c5c1544567850a159a6b1cb7313e935860d2830f06dd29de1418a769a330f2468c45678036159a6afc261045d35760f381da97a7005c5f9812702aa2f4a134c13f028209a413f4d5b83de0f342274d45879e005c0b28d450081356615e8aac9aaf0bec513425f84be34da5afc01717e62d7c093419b8406066c64c4cb987b632e26aac3db040604fa6a9c381194535462498c9903de125209fc13f038205026a7c01d004a0b7a208c15d035a10426a6c21703b5301e0e48c0693cb33144f24ab187922ac26a5c21701852abe1428aae9a9309941024abb8a5612c22d5cabb0971070e13181c28a5716ac29582229a8f0f3c0914385838e0e126a2c1c90245350e0708211848e03da062c21101892a3e1068a8e943f000450f4cf380420f6c5a2c1ad168930ae679817e94b72bc40a48a5b185535064678d3f8142218a041c149010529ae0a28a6a9a7b07fc0804bf3802e2fca69dc95b06021cfa69cc1e703f92e360f783cd024125c610183db08fd13060ef84c103b925864b8895d12c20d64419497192e22e3441c497186ba0d5c4b840dd81ba34de13281de9a6b040403d4d33804204e261bc00109c707bc0ed8c3703b902d62718145016a00d2698c0011a5f0f2c14d4d2d84c6071413f4d2b86520192694c3bd18910a6e14d8a889a4f0bec1734d25841a084c226429b86560a6a523c2d1148e0fc2691c307052d01e603c80e480bb017407b4c098026302267dc28519f5105e00e841696770ff459d4c0f8792303a68bc3c91a2d30a61e28c2885e7013c1794cd9809e3362690c2850046159a68fc0750712087c07c80e494630a0c518424d838e09340cc4d1d95ba31b2331c827001e198a68dc14709092cbe1e48b2e9a3305b400781249a2f00140048b2e97ab0c7c0118bd489fb0a1427e4d1595162b9c15242f387fa0bca66cc3fd19b130360ad8c0c98130494093815703252cbe1eb8c0882d307bc616812702d2064c1158201165d344e1c782e884db09b42644d1194be292248ec92908562472687c8d71a1b10ac4704cb39966044a685c1a519dd2f565ea82b29a13109423b4d078aea27b40d28b8085eb0ff417a4d0583521bd2681c2f705dd3056244844e97ab0cac60a44e9858a052463684e917a92ea60d28ba898d7122423b462998d6113220bc3ad082e0564314813f024a06fc1318c1704fd302650e815b024a30240914d01982e2f7267fc261099133f615c82b099f70ff41e14cf983c62d3a4b7c301032225ba67bc427030d33d61ae8c6c99e729542054cf18ac62c72677c18b02fd30ae1628bd4962f31045ba456385f22c5a280c5010ac52d662868b178a8628d45ac42f387320bca252c18b162d111622284a4928b25141484ac3866e10ac0c34a17862a2b0a23ec147034a30aa212c47d04ce131a0e8c2c3017a052401a41cf884a0cc40e881cf00790db617f8a1706da0b9a676c213092933ae1888a29021133a60c7818099cf22541e688d284ab095402b4ce58602064402b4271837209c2671c18f142933860a38c2b9856185a2d7c3570b5d336e66d857299bf0d5c1aa86fc8833108420c44f986022b1205fc4f9017d33760bb811e99b7288c56240fb862e06a407d4cd987320bd2207c2bf081d2c760c58b1c881f103c5f24cd7857e0a924b7c3b513fa15cc2a18581148a25bc1464cb39966102a66ac2bf16a9334e0618038928b25142a04cd1857e2aaa0e1c1c304fd333e1ab814f017a0b1463684e9006925be4b7840a86e70dcc1544ccd84d20402665c357057a16be14785af1995100e15e8a45144615b40898ac508060fb2665c373054d018e079806299931dec05087908ca3051c0a286508c070eec3014cc780c60cbc0354cc584321252531c2c514c5330e3bc80a10f1d330629e8c6c94c7053c5314c9f857a327a65fc79b197b02843c24cbb86d20d3a65cc203027532de51a8bac996b045c2068cb38b02142a658c7ad195f029c3cd4cad814e1e52655c77d01421e4a654c78101421e5a653c4c9094506d60da8312994b096c12e8312948300745204ca386d20d32650c19f0275327e15f8650993b0e3c1734c9b814a02a43b74c998406)))) (q (q (ReplayFast.packedGroup 6 0x62459549f585f62d6462840c9801a2af2038c189011227d40d185090a1a296427680c900e1389e0a1819f1bd5389652f850f1bd9388e01081409c4315145d64e1f876e375a10ac20f042a076a0b8c20f02e12d2e1a98b4a951709dc5454abd850a2af2707c18f185531a61db8e0e827f009409f8c691afd387618b8af299c70bfc6714e1b969a076c0fd827e9c330c3c579416f82de09fa2ccc3fd0b31385e0a4852c83eb07d40394a8b839a34d22cac5951515172605088ae8b83062c31745bf862a18ba2ddc32d07e100ae2df85bb0b8200ac2e447bd83521ef2212c489084a31aa70ac3b30899384e0d58a169c230f64707c0251932351e1018d469bab05145524171838204cc0b84db99baa077261fc489078a0f4c61f8d8d86620fda6c4c02507ba004414a82fc95ef0af457b8a7f054d35460a7811494f3083c53c4ad1862a2b424f2c20313c92f4e1e78bd29a57001c6954169879a05a227fc23b09fd278e13a89e29a4700946c640dd84520372653cd5d1aa12d7e1e78b5e950f0854543410d875e04322fbc4290bed30560108db897670f1c6c44b4580422d12590c0151a45105e0078416944f0f1460a425984860962506c3d7176514d60c58b2082d3004c0b444b189120f142258249182910e6161814908722d6a1c5cd9b194d06e617c818b144e28341c585410a8a28042c0850f030205fc2068113022e09440dc82370962082429a46d783161b5a58fc301163d1ef60d287bc8f7f06943df4e0d828e3822705c1451c1306246f3474f831e1d3a27fcc27074e13fa6f1c09900f52f763b780a30f0d097612e8bdc950f071c543463d8c7a03a43444d95905621940a78664905b36546f1882c9c0f028c43e4e05900a380e05188829c032354053891a8abf0e842af46a38d221a8c0a386949bff0f641bd82ae96df156c26d8553148a2dba6fecc9904060f6c6a341e983b60d441a6847b08fe0f4c625419583d206526fdc00d146137e61cb8ba30b4208b454d8447094e099c62b84c885db0ff41c982ec8daf063c36b4df785fe0b1a5c4c1a9171137d643d80a30ff937ce13f819302ca047a0fec1e903f937c614388a51bdf02943fe453f8a8a143c29f89ed1bdb04bc5b0c605022928660d18a1916c137ae01283dd027937a61ca804f06320bba6f3c52d13de293a633c37703f2319a1c6c2b90719333603e8ccd00fd37960018d838796360a317c1a90c5e2b226f1c145029e20ea6efc8011bbe202a6f0cde1101222dc1ab88d29bc33784402835d116537861ac83550ffd377e1b888049aeb000c6ba46918d2224f40a4892a9b2b199c6ca865c9bbb19c4054869889331ec40a2864884b3126425b410d84b2043202ec24700b9376e19282969b47368c2aa42b1863a008c16582b096ab0af45aa4dd9828e2a9223dc1df18c211ea6ebc1db1a8f05040ef493b863224ea60bc47904c2131a0a0c13f0282305c6a34b1b8602064458d8290969f013459d4619884e18645a74dd59722076a596c065165a019a6e4c2031535371e00a829a9a5f0d8c00a8d2e9b8b2d04072444f876e113a6aac325066601f26a7c3b5062e2b5a5dbc2bd176e322a15ac37f056931de1dc82f0980707740ed821f03e629b25c4c3171a292bfe15e8afe962b011458a4ae784fe064c0b3812294f308140aa827e93c709dc0ff817693b327642fbc42b13c509ae13584c71b8e31841358dc5093a17dc53c8d55180529e60038c488bef09ac6e38dc5035a08b410f84bb0bee2b9c0128a7918ed2b9e6e3826b1b8a35542644a79833e00946eb841d062a214405088bc8bef371c1358dc5038a372424e81c115ca2e3453c81ad18c2087c0cf84bb1baa13241a8834f1aaa0dac1a9801d1a9e17dc18b841d15ce0aa22fbc29d06422e243e487cd0bee19225c4cd591711375e2cb84db158d37566eb83171ba9375e6eb87e10fba060c21489f89baf0c3c6eac41d0b2e136c0c14dc784d6371c0ef4dd39026028443e47f9815202943fc49159236246467b89149ba3029c05588be988b311413f4dcf8156028c05388049b9b21fc6e5c0a1102937261358d5d032614dc5ee81d71b8f080c2644dc5844e09fc0d88d5d83f635726e1c1e717b92b465688b94807b058c01e4dc1800236fe1ec837b056d36f61bd8ca28abf12c42af835e951f08f45474d17878e00446c48c1c8c2b0b341ea83c706f60ad415780010c2929e61e48d1714f136ee0248b3a9723096c0938b91024931ae1e98c6a807b007416d80110a0a0cbc01e4db9835a04e26a6c0c309c235326dbc42702a136d6180818f08192ade5648317156d2f961808be488cf109c24184669b670c5417d82e4979707545e54a0587ba2812021c2c300851006187840096a7063c3874439887200d2565cb53057a2b2a5a9cb53121936c61808ada9b5f24041e788e8954b2a9408a4baf85f62eba5b2c0df16ca038a6d5cdab076936b618884d898830b140a7811518820fba65bc543196d36ae2918543054e2ede1b5843f051d28de51b818107122edc2924da9861e0be42004043861e010a551c5230a860a94551828c9b4f06a45014da5812601926d1c549172510f630c843c9b4323341bd88bc96070af45818ac4973b0b0c5ce4d9f87720e540278c489b3b0af458184f888070b140a784030a8e0a9a222c3b903aa11126cdc22b0956) (q (ReplayFast.packedGroup 6 0xa7c1a44ee78f42284c38e472b94261caa05ac2bf0169292e5228a4a9107220c40cc0a110313b5e0a381a5061e325c52e8b3f8a2e0dac51a8b3e9ac7062c0d18d628ac33b5c74f43f582922b5210dc3f5043615826ecc1f31bb13b960f98a709d873b0c3464ee386a61862770c2c308cd3b7e0fc8d1a9dbb245c76dc1471da53b66731891a9daf3b246e14ed5828a3b4e0d2852d1da327bc6774ec9831606947648a709d9f29445274ecd869e0d34765c38906d628b2764c1f30a053b1e70c887c9d8b096c117827904093b0e50987289d830be45ab4ebf9c32220a577c00d15dd3af63c38703142619b275dcc1b1d753a7e74f887a847b076c0ef823d1d7708bc13a81f0924f109c4934eb987fe14ca75bc88b104302844104eb583f221e26ecc1e11bb13ace3d1868514261c7a752c427110e028440e4ded828e37b2521c4971c290cfe7528e6283730be40dc833f14853ac6054887e9d5f04c4567851508ba2b625e8c2f90dca094c2a9836b14462f441a6488180462202756cb0b11e92df61b8842b16f92b1617c81470a7e2b12475c8eb1b52239a538c1db03be07845384eab86a20dac1294ea99112028440f4ea783b6077c0f0821f18f131f61aa842918f93a9675088169d4736dc4824bb1884e2ec2750c42b02a12b4e5698a029d3f02844084563834a158c2928cee9bab07846ea410b85f2062c0854e9d9c3e0f0a62cc31304d6316274dca7b1c6d06560ca81dc9d33005c2714e97828a15d42b989ed148a3a5609786050bbd0b6e1e485b282db34646a5816d0a0a0b6c197804098c30f340f787b503ba096470a453782b607bc2718c37171a07740098537143914f629e8cd483d30d440ef8c6103d12fd600784e284bb056400e8bf504ba04e26afc13b04ba2fe221cc0bd087129860d28a60893b11e424e8d5e9a3b0f2c1b18a8898db3474578442f98da2b7452643ef885e0fba440c31d0565205e44080a1102d2bbe1418aee9d270b141f64ae397260c3c571449b8786126c23b4e9186d62de2747c95111d125c61a889710699203e050880e89970c3c0d284ca9b87203c050887888af153c52f85470ada0524578845707dd33b613f815f0409318e6318317062a26a22a6c1891c55132e161854d1499033e17f818f0226143426584ed146a033a23fc0a310c511de23b8ced08fd2da65b48dc2967b33bc5288b3c9d1b00545964c77962209dc1174243848612da61cc3cb06c60c941494245809209145968333065231dc14b4245872a367c6ed8c38833b09140f8827d03393a2e000800305e20ef415947c1834a1f023dfc04d03521efa744c8cd1192120c4654c059d0e124c13c821918093a1e22782498492112a742c25f02010fb621083ec9d0710843f24249849212da588c245033128860088b10927710843ab42cb863224ec1dc830312760ef41658a2105f91cce0c7818b0e653a0600a8abc9cff004c55e4e7d809a008c6668333056500ee008801b05b2025c01d4a2180020a5a0e3c27b038e288267fc18b143131be0c78de687db29342c283ec86cf0d9c5444bc798de129a544c2cb15120a4c000832305f912a65e38cff095139ee21089d285db0c0c6ed82ec9cf314942768a149cb707e45364e21834a108461545018a0203b26d1c2d9052d16d61248bca87530d4c14d42539b461b92119c55b1c4103f60d18503149229b42da82330a2e094c51a82e9075203f26b8c37b1a4534a652f8d7092bf013c1ca8d288d4702ac40e46918d461a4472d814f12bd39de052880a9ceb02a445d4e73814e22ea738c0a9014a1ffa533c30114cd39be05088649cdb028441c4bfd95ba2ff2735c6871cd3028c3324e679b9e2062701c0a11c053996215842710cd21ce214887284ab0c040c780e904aa0a32731c0a5103d299e5338c729cc3029c4594e5f815202ac43e4e5d9166029c4804e5b828a1a421f6c14907d9351e33980a70d05320e0c7818b0e5d2d8e0aa815704fd2c660c4850f163128de43587378142235a2fdc0a110d5103617c840c870f0a44553854103c22804641410b821607840ee821f146d042e08b8aa70a1a0d4c51a8b63069d02fe0038d46805b0e1c085802d017d134618480151525133e0c58736899b134426684cf0bf539661b38a88888b0ee40ef84451685395e1b881089cab109c215899693b3109c4ec4e5381561fe2728c0951a6905be10a816e9c9f02a43814e359c6a1c3a088c18b0221393609e81430316132a725c18b16e72dcc08b4e35814e1c8a576c01d1c3e07ec57680c31c692d8629b81dc8b232d842c84e498152029437547218e1a029c3904e478e2e029c3954ded8ae615f45228a5f1bd9391660c84aa9c8707740ef84c1041a09cc0f84b05960a2d6a644c3551911390638980a10df938fe05086fe9c7b00746fe40b9817200d24b8c34b18c225c271dc6f101421c1a71cc3b9178d2bb61dd800f15d938d60ac8e34955b0d4c5564e25828e389429f8bb78a9e2eda71bc1951c3538d60038003007d10961e984249c67077c60c84a685e712e41248b4c80bb000c11685a105e60e6402e80e29c63008c5ef4e2f83ba08440714e2d862e2bac5634ceb96f2316c1b5838919d538ae0d28502940f062c5034c4f8776313a6a1c1df03ba2d046a14e29872631726bdc37b1af5069e0d381dc96b31c4405086fa9657) (ReplayFast.packedGroup 6 0xf7447d47719cc60f6475846818c6a07a4340863511d203f476e468191ea0f744854571902e07a431a86810ee215c41ed88f511e61a3c43d4571902e18d43b887a10ae2244434788888ae3205c31a87710f4215d42a485711d611e862ba854912363afc48547718d0207a41ee87198c6a3ab2344c68717ae1e92340c6810d0718d474746819bda0ea231ac0431d6d160e07e8043124515ee17d8bab1a4d113e1ed83d911e50d861868cfd08d5010e6e180fd03d2205c1b0804307b61a2476b8e9e875303f4344404386c2370c07e81e9102e38dc344844f1d4a010c2b983b513fa15ec2918a3514021a041d48531831214c21d4c3b7077e0ea4008829b17760d4c2c1863514261bb467c87268c6b1dc467c87a887530edc345868d0cb618d40f1801507521862340c3b50a463b1c483444f876e1a241df87190e361a0474d827d0926374c1b18ceb089e112c34181e1095a062c17f8cb48e370b0c58b46838d06360c00880150c691a0e77386828e330a7409483de8d0323c451086808d13206c308c0a1110916c60c482fb070d0d866e180fd03d20d841ed83d911e63b6c48643619b8603f40f483b7102e0d84488890d021623fc40a85b11dee243c0f1861918be0d4c6e3871e8b63360c00880150d0a184438f45118a22185a1b0cdc301fa07a41db881707ba16c447d88f7021623c4408836111f2109c0f1861918be0d4c6e38e3a86c3360c1b080150d021c6c308c14f196516c640b81e91b8603f41db86111c6e1a244828719076e11f41c881891de63bf418485b08e332484213891e8d133b6c344436186c60d82344c90306c6360c1b080150d12382c3924511949614421c8c1a5028a293428889eb148a087c1c885de8c2315d44f68151192e2482307c30f1e01146e1a98a1a88c72de47658c5a88bf0c3c0dcc523146a2f6207ec1e907ae205c07e845f11fa0f4c49483d3123a118c0dc445f81fa205c0f483d507a60f5c22f88fb0c1e23ca22fc1e907a603f476c845f102e0c3c0d28eaf08c5117e40b81e907aa03f4750890a81fb03f40f483d3102e117c49481e907ae3a7c40b81e901fa117c40b83d512263b341b1892708c5117e1e98ea907ae117c74f4463834a0c3c56683b5036e148c2318b9288bf0f5c1e983d50c22146c0d28ee908be062c281451b91e6146c77b87188a370d8c685851b0a3e062c5c386848e330544488461191c6239c18781a511da3ad40988b3f159d06e61ea891281fb205c0f483d507a61c643d080fd120e23fc5be890081fb205c1e983d70372283c3088a0f07a603f43d5891b1a52153c2ad857d17260d045ca40fd941e0f5c1878ae308561e943e08c6701f92b8e1da857d0a4615c469487a4941f0f541e983d711e6244448587a3085635a20dcc81700de2b8c1e983d70372184647d860f96fa23d20dcc81700de2b8c18783d31d66183c308891b141e10a40dc4a0f87a60efc74b8a0f1d853ace0378ae3061e3acc0d28eaf88be3aba759c30f077e3a5c1da8a0f0a4615c43438bd794261c8a571c3d507a60f5c1df88f31222242c2158e971d662e623d0c7191d1d03f607e845f88c2117c5714719902e07a438c8bd702161e8277ac0a10ee11e861ea83d711e223fc38e87a09d7b1eac21387a89ad334a42be4bd787aa0f5c47188e70f3a1c766948d690a9e2f5a38cc1e907aa0f4c1eb83bf102e3bd450987191d7a23c4483887d0e3a07e42a64ebd877e0f5403780291df2284c1878ebd1e03286c1a98ecc9d7b3af4472c0a10dd91c6647288ed11ce1c6443c825385f6094a77fc427175d3bf639384270e513bee2a681891dc93be608588fe9deb205c77a81e89def2444213890e9deb0f546e68dd3061e3bd419f4905920a241a77ac2bf177d3bce34684270d151fe61bb862c8ac312445e0821903b502e627385230586053c05c8b5a83d307a46e185610cdb062c1018a7086730c3c19c41e983d23ada19fc65b014219b20f4c33f03d2205c3fc88831de23a947794b05960a2cca752cea51d513bce0a88ea89de30e045bc47f98ac207a444180251a46375c1b581f30ff2347477680a11ddf207c40d862d10393bb644488850c5a221a3fcc0250592057c193821a8c0f00840d6860683d31fe40f4888298d331a45504eb383123aca1b7c48903e107a62b0836f1c6e080c6fe81e903be35c4010836b043e23fc71687a09c6f38dc6e14ea38c120ba2475c4db04650dbe4418eb706de3aa22c1c72914261eaa1f7c14f0a1a160c1f78d5086df0dbc4754905884e2412475c8170ac23a8c4758e371ba523ae47588e49d4700946918dd706d607cc6e18a0d120618b40c589051d3611642df87a088b3009418e81ad01321162678c37716f52c960498ccc941b0094678436f9d6e2c946e18561102e3a8c480890b061e0be42078687141a067c1b74ea3902e3a8c08589069d47205c71b88ff10fa0ddc5168389169138de0858816964b370c2b08817004a38dc751891b120224642138b249d473bb40858ea29ddb009467889069c6f15840afc3c514f60b4429c83271826057c71b4eeb85a22202129c37704a53ba618784d89bab0c3c15e8bbf854a2aac2a583530aae2efa510cd311bca28826b4c311182f35cc1744af983e63752395c309052d1a3e1878d688abb1eb4395868e8693305c0ef429f876a150c2ae8af91476))) (q (ReplayFast.packedGroup 6 0x16c62d88bbd0aa5247602e80fd123a029c48fc18b14e207cc24281450ced247602e80fd0f4224746fd8efb123d03ae075855e923f029c386491d80ba1e8447c89a7050e284c77d8752920f0a045084905958622e2480c0a71199154e69385530ab6291426d8b2a91f3017447bc0ab01f9015617d805491e30454534812a8f8326bc2d081e10f82011c57787710d8123b672b842b156903d607a8b8291d32f9c1cb8df90fe708b41798e3288f30f4c23c47a180ba1fcc07e85a103c2062c3d040f593de03d2473c31505c910fe1b5843f1921239615f8883861e2efa3f9c4b90fe521ee085878c8fe7028c053876e8fcf1e543cc862d0f2d1efe08586728f4f0f541e3861515120d8c10d832d064e2e9400082c88f4b029c05188008f47028c401479d8146029c3ff47879a52109c2be4445888a0772391c31508d11b6e05186d5814e200a301ca35086511e62448c6b15ea11e22efca0115911646214898e80f3050c03c44e58852272a255c1470a1a145c2c844698346174c27a8a3500ea034c17442d587a630920cec09b00c501e6006809d05a901de05388c680e310ac21487f280bb01745a7807700ba01c459d804f0f3a017459d804f00e20674473805d072601e20cec07100ba2cec027839307fa04a462e887911da07e45368d9b043e130203bc071192601741c9807700f30d441b586e080ef01dc02e839318ba0d3c1fe838b03ca111c288407780e22f3a02ec07700e201e42ef805d11d101de03880790bbe1b6c474407188d201742348b4f08d201c403c83fd033a240425580770e4512ae70481451aee1a1a0cec07100f211a4026806f07fa0a1477d8723033a242c2728688833b180c0ce89170d0e128e0d28e9288d311a46dd807100f212e436d87a488930f5422444698db601c403c84a308d212ac77d86d4895712ac394c8e50e05128e23484a30f461b540c4844908fa0f543d344a387260ff409484a30e3e1c0c62e8d9b09821ca4340c21f1cb511a639184a30f490e6602e86da80f301e402e86db00f31a044a8807908d21a0405484b90f0d01e61cc805d00f11b660c78a4e87331b6c03cc0790d02254203cc6d91ca601761cc8cd9009a0a1402e822d00f22a523b8c5a115f22a6a399c47d11811b8618b8ad70ba51b6636c86db809e0e6454d822d1b891b663408e4f0c02128e0c484a28d030cdc2ef463f86d6322a30bc2bf1545180e1ea8bd48bc706945668b6b1405177e0388c548ba7145c2928d6e8b27050c296446980920ff418d830505e101c60388dbb1b9d01de02483070db2149c03b8e8c8867149428b846880e301c4055843289cb0ff40a282bf1546126628685171d2910ce5a780a3086505be1c98c5a80e301c40b7849901461b4224cc18908fa32b20b7c07102de126225cc18b0945126605181a30df60d06768861682df01c41a080a3014e201a065c0a7116901c625c83fd015601c40b780cb186612a424c86e089530ff41c98c5b09511266705864e81971b6c24c8e0880e302ac065816f0346139403885d3028a3b442c945d9940233ba2e9c3fd186618fc633863280e301c42d9c0a3014e1962272c4b90196029c384818900e21a845da836b062e2bac52744d386021b8225cc4d3019612e405580a70c8a05142cb8e090dc100d6272803489a7032c05580a309a6165c2d944e589ca14242ef45b380e21be22cbcbb5160e0dac1a98c8689a7032c25c80ab0146199431884ab976a0c5c0d5818906d612aa25cc0cb015605bc25c80a71db6234225cc39306a20d3c05180a706d60d4c6ac880689572b3c15481f30a8e134c0ed443586d60d4c6ac416f815610d414283fd0b662b042558393186a0d4459d8e390006001c62b8c19044e076c0b78d4b007d12ae39980a70f26128e7728d6a886b02ac06580a7086a1e4c5da829d070110d606583fd086a0e4c5da836b1b3611d626484ab08e3087c71644358156032c0d1831703ca34a40f0854f0b2e15f43d582a9083a11743b344339df61be2065c0ab019503d60d18cee8197373c065839307fa31246dd8d9b169e031c07f8129036610cc3df843507a6132425580f5032e1dc221ac12907260ff46248351069e000c1db83df08ea11c417681db0946111c1b4443387fa0e4c094834f1b360f64260838b044e12e422381e48197032c67d419d803e0322065c0cb033a1b7414283fd0a6636041e381a508660124301843503c2079221aca6b1cd110ce3998b990f42078460187e70f961b8421a84331635032e14283fd033a14cc094839316e22d3c59d8b071b7614443df83531b321a040cb81290366178c6b581f3018e03fc60d85d901ee032c2e9451187260ff462e84a8833b06742888edb135d144667d8d810a223b6c3f245118a2207846014511834a1eac43d80490c0629ac28886c090f71d8c3e3c14719fd1f063b187ab83121e867678116833b0674224c39318ba2c1c1fe82850716110c179419d99f62cec6dd8b07169e0e4c09487bf025206cc06380ff03ca112406380f1033a1dc66cc85d30bc6032c2ec46dd814e22fa340c6dd0f8e0c041c34571831212121a0c18919c103f62b8863503d2220c07e80a506820f6c58543418856207a07ec571102e03f431a868111061a0c052830f1036051c0d28c9714ba145c1a08a088d0315c40f4868108561dc2227c44f1222) (q (ReplayFast.packedGroup 6 0x18b4571c0a110e92b5e051880b0c5a2022567c0a310152b1605080a71ddd2b0645c862d116d204631688de8f17283c3c58d7915151e2e5078ac1141e23a4408878a954f0784771478b8f162a9c1034ac19bf22a2a553c8ab084e22a247ec1a916ed086e10d88fc9477011c57786710142197a1b0c361147525ee4bd842712f92a8e08182049083063c2df47f391322c64389416180262a5a062c0c502c22a2c42087f317cd2a2e6fa88118142029c40847f38b520e5c3f94841818a0584456884102c30f240128b2f1b8214dc0b08a3c95131854536cdc109c636f2534c01309c503161f0802b018a35c45348a6d141a226c0af8db7113129b63d388b902be36dc45b4a6985c20f540538a68818b0f8401587a707aa29b405380c5111929b61708a6991d207a252ec20318b129360088da2941b0f74506420f841e33b20e3c1cd038d091600a824494970edc743448d83822a2a0b0c161091912d617984b4948f2da40ee4a3d87aa291a09fc3dd027d28be53d8e1a88f711ec1a84a1b800234aa05fc3db017d276622989d880170a1c005437d850e29ba1a5c34b06f90036087800c941f22b4420c0a110810456050883e805704540158695914e160e050883a8057045401582af97422232015c2e1022a00ac2c1821b814e22b2062c10b17c500ae1ea81150056031415b800105c20a1c5d98eb91945031608a802b06f60b841ea8327055e086c06242af850e3ae2062c11502162592015c3d505c228f406282e107aa0a1c75c802a818b0f5416882ae805730741bd82d10056076c0f0810b0f7a392a015c561018a00ac10282291c8500ae10783f9066a042c0d986950f7a00aa504c0a711390b2605388da822b045447883dd1ae20b8414382c9073a0d3c75c8368940b0d74213846a878b1e64123c0a10f05045608a895305160f740128dd703fe07ec6918d71061a0aac193824703fe07ec1e24247968215841fc8ced044a314c12380e107120ba42ab890713fa24fe2138954920f226c050882e85170f74012828a822b0454478c8db10930284438482d916a028442442fd804a0f7417e47c187a20ffc550411587ba009414583dd004a375c0ff81fb1a462d046b882ab064e04545e083c5878a304c67681ed18a50456186832707f2050c676822518a60784123811501c214341c48a088f43029c44642c9804a0f74164416189222f040b08a0485930b2419183271872086a3b8c2bd1a291cce316893e8b0b20b456a4553863a0bf2296c1a507d912ae296858516e90036006855300ba029c255400d8aa6003402e870b91d2035605380fc801b154c00680d51cdd154e385855301aa017447480fd0e66028c76b88028e6706e4464470b8aa6003406a87a100ba231c46881471c121c3c0228ac51166241c76a86788cb30ccc666455380ba154c07e88e900ba154c07e800d01aa06942d08a9b03c207cc3e0814711e1154e76d80d50677028c403400d815200342a980d50f42017405580fd0096241c3b8867a801b0cec006855380ba154a006c0d50f42017438880ab01fa168454d822d18761dc40f081f30cf62a9400d800d011e050c669433b80ba0cec2a9c0ab095703f42d08dd915350cee19d80d50aa622d219dc65900ba1c2c0a388b1057a12ac2918543054e0a3c19d8a068e17035402e88c88cb3196406a87a100ba286c38580230a4e1ccc76d87108e67062402e81a5149e0bfc725852503c228d42d08c9d01f91c2e02e87a101aa0a04399870b1426283c33a473383121cca50dcedb119128460258906939727f42b98a01148a2caa32cc0a50ffe272c50885530f42200432c8dfb0dd5154e17d85630aa6150c5944a1180ba283e3b888f693970174401420d861e0d0a06ac0d511d20832493c3d51dd5083610689270f420354025820d120e272a493c7a101aa012c483892693df2c5413f4951815219da106c951041a03544e5c771131f1994050867892a3083406a89278ee2247605280a90cb11ece0f085a08c070a0c51743438aea28ec2a483430551083630180d50f421ecc48e87a101aa2a6c0f985a103c22a940a1820d124e1be248ec7a101aa180c3d987a101aa2a6c0f985a103c22a940a1820d1c911ece025891d123e08b417d87b2924f0284387491f908e028445947b38312154c2b1838909da1ecc071491d9ce216840f082fb0312154c19e8aa6841b023c0068a9b0b42083447cc01b19a5180e02e86030e1b231c36ec0a110b5180e02e82e5814a02a440140d585ca035402e80fd03721b6a172c2e501aa01743d387a501f914160c48e790b3d035617288f900ba03f436e80a7118e1414051830f086628d417480d513d6051433245058a0a0bdc30186e48dbb0b9447c805d01fa028c3868d170db91c3676a86648ac714942868b2a8933033402b42e589320b942b181b9861e06e4219449980ba03f4053870d123d10fe24c85230a8610fc59c4499828a1262386c05d01fa1e8417280a7050e284c77d870c8f7f399443442e580ba03f447c8e6100ba03f447c856300ee10cc18782f9146a0b922b1c563124e017407e891d1daa029c3df456392a2017407e891d11f239843d083d50046158a4a8c92700ba03f476a80a70ce9249e3d08929124e01745e180fc924f1e844938929863a3072493c05d01fa247447c87a1014e1b741438a130e16) (ReplayFast.packedGroup 6 0x1a0402e87ba8d0303d4145809f0f5e1dcc3dd428b85161fd404f80f50fa21a043d683951bd20d3c17b8353034a1e6c1488add17011a0607a87f5195d0a2e04f80f50fea1f141758cb081eb027c07a828b0d021fec1ca8de9069e317417b835312820a442a185d2901f029c40746818516027c02e80f50f8e1fec1ca804f01ca1a0444e47fb81ea027c145805d08911f1e12f81048517027c07a87c7051624da3e3c09f01ea0a2c1758449941223ba145c3990ee6086e44680a711c503d604f821b07aa1124168828b01ea358c445867f1df6028c00f80c90dd503d607a87548517027c10d83d508921f1c14588ac89172b3c44443d585a20f541ca8de9009e367c1758b6506560c142dd82111c5e158424581db04520812168c31905a237fa3e3c449073f029c410428b86320a2a10dc8370fea027c10d839f0f8e21021cfc39518ba0e7a3e3c0a70f8d086e41b87fb0fea027c4be8c5d072a086a41bc09f0fea1fec41b8849108321043fd87f5115921264248b830a2e150c05387c7072a37a45a5834e8f8f1f1c491484984360e546f4834f05ee0d4c0c58386906f1fec3fa89650f8e26823fdc7f5013e0bac3fd87fd8676222a3fdc0a705d620823fac09f073200343b98a8a8f131c8c451447f805611fc4674723814220da23fc02b1a7d027e015809f11d2233c015847e8a73109c4e6447f91d234fa04fc02b0c6a027c0538892813f18d404f802b08fe00ac0afc0a70e45027e015829d1a46027c0538da0813f027c0158cc8813f00ac04f80a70352233c0af88cb13fe33ba04fc3dd1a460dac0128dd703e6029c46481a90c5a233c4658d4d013e2cf433b42eb9b3e37a455082eb065614e23bbc49107e51dce1c983fd05060f740128aa11af62c1c1c584430a211c8e449800d114512561ee80251bae34040ff8b6288ef077c5a080e0820f3b1475d81da80871fec00687fc8057010c015810708ed00ae39184950056010c3cc87770f2e1dcc3c687a7079e005c14d8795154e36e23bbcdf917b91dce015849517621e62391c02b0f36125624a88e90056126e0538ef4892b00ac65e44258f6a07bc1e681dd04b610920dbc1b70fed11a628b8525175100ae24a802a820f37041bd83d905060d442718a6d0f4e0f3c24d402b8056041c3b988e908d21c8c4444469820e23a43b9804300560c543bb84c708d2081c21388868eef0c546948469046621f23b9c10711d21d5401581f914922fbc28a44c7802e2e7c1b1832b0531041e021810708ef37042718a8908ed041e021802b020e1ed40f781dd04b60f340948425840a09e425b8d24820f00ac0218107084a23841e784c6884b10943f347558142029c40f461581420e12274ce070ffd131e00b8425018a2faa212c0a103f20e143aa43b3876622e21c2c42710e901e60928385024d010e0158079001a010c2128788808701e447482e100561c8c021442585c21c2c03cc02b00f20dec6df834d003e0d4c263842508ee2de430a87770f6e1e2432384e90ee51dde6df801f00561ddc3ca83910c891dde01580a11db61dfa30ac77701422e12263c079092b31741c4802b062a305a23bc37b07b2342423b849504ea131a212c0790c2a36f41bd842480f301e43cd8079197906de21387f480f301e40158569036e21063e388da836f1f1c424407989ee06dc1ea8d1d00f215a643d889c80f300ac17083d5050601e445d880d1ac635cc6d980a30cfe1c5c2b481e880f307e46b18c031ad607840c480a1154a1c0403c866a8f1734a41194787814e2b3a0dbc1b709ef1f9c47041b7805606dc27b878712a913de27b81f9018a35a227bc78b0f8e277a25fc3d115050e7e3e389e0836f1e9c083c02b1082238419b80c50afa0ed427b8a35062a06ac0db8b9511ce01d425f839f01a6041a420c7e7005607e43c581f913463444119478b884e1d521d9c0a11099058647080c5884e237a015c0c50f160f740128d711bae0ecc015816106fa07bc0ee8abf092e090a0b0c78b005635340b08841013f3a6c0ae82d3013e0102575c0a70c6921ee05088308f83028433541618f160f740158d1d05c2210447480fd02c21f04575887b0f112bae575888f0ce62bbe0d48b3c95d7042c56bc0a30ff51f063e088418f160f740158d1d108222ec085889c90831e2c1ee802b1a3a2104427c0a1109d210601283dd014232dc58e88308fe7029c19dc0a3101900ae3c5802507ba375c01588e903e6348c1b58d71018a0cec3f98ad71dd91fce3c5802507ba375c01588e903e6348c1b58d71018a2b1219dc78b004a0f746eb802b11d207cc691836b1ae20314562833b1dd916d60fd81ff145e16d413f47c191d20b8406a4715831616fa123cdd703e61fcc316889b0b621c520b0c0c5014e22d4085889680571e2c01283dd1bae07cc691836b1ae203144788247018a1e2c6b883dd1a460dac0128dd703e62b143c58d23004a0f746eb81f306d635c406288f1048e1e2c1ee80251a460dac6eb81f3005605840628d7111e21f043f3c0a110ed1f063168aef10821daa123c81111c100ae015878b018a091c170802507ba348c6eb8d710f820bf418681f306d61f9c40885c11135091e3c582e1004a03141ee8d231bae35c43e082fd061a00ac0f9836b15d6091c577c62d0fe92bae1ee80251bae07cc691836b1ae22bac2e0890695d7))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc15980e911e231b433f40e9814223c4636866a80db015409482b3008606c40748ca306d601b41be81290362057a074c00b0566010c02a812903620bd40748817014e19dc46488030106232a074c04300aa04a40d882b30056008c1418551055600ac01180e906d60d441a6838906a60d846ab84270e2503a607482d101463bfc44342d19dfe2022155c04300aa04a40d8824704670dac65140878142021a0d8c2ab0849002e005804282bf00ac01182830aa2091c0628baf01d31c4437587130a220d743028618810f1bec31686fc80ab00ac493802b008603a411980550a0a228c282872280ab010c015802301d208cc141855111d20acc02a897b010e02845d78706810f2ebc37840558056008c14180430aa203a4474823300960acc0f787b503ba314c12d821f14f208145c6827d030a06c418e807f010e060429284ed00aa1d12074c04301d20e440af842519461e24036c02b0046013418f8d2100da33341978e8a82bf348c0af836b05a10e4607482e11b0a0dac54582d1808600ac01183dd1bae07cc16888f10c5a2b8c40840e98056010c0748a8a855700ac07482aa85d70e5465d42b3856622ec42782b391d20ab627480a1014e204a155c02b004623a427181ef0f6a000c0ee825b18e20c74102808504fa06c2123c1f91589002e00784e305660edc6dc81e70186328c007802b0046002c15680971ae903d607a88b08467008c1ee8d5d1bae2d1461081ff188903a65b38d5d14f609fc1ee8b44813f03a4672406d85560baa021c4d70086027c1198247072201b444e81f91062296c4a94391813e08cc22c84bf01420e4446d44bf872221c222cc04304660e1e3e0867e848f209404f804305a608cc427824685a719cc0508660848f0e4445a4233813e003417a88e902e718d40a7c0a715ad01b6036865c820f15f46838a5f1c2e225a04fc4d7013d039e30a80c4813f039c04f856881cf027c17a88e90c6a1e8417a88e90c6a027c015802307ba348c0738dd706d607cc0838173084e053a0b9c0a71131053e01588e905a60114691836b01ce0f7417a80231bae07cc47486350afa2c340538e89048e225a083c7331279027e282809e81b7041c721409f846615bc04f80430056008c5458bdf003228ec015804b00460c74049807f00fa097c26081b101b609f41a7820506a6076c0f08a6312ed027e015802307ba348c6eb836b03e612fc0b984bf0056008c1ee804308b20e1c04f88f1029e1c5c4fa88ce897f0f7414184bf15d61166015802307ba375c0ff81fb08b206566108194813f00ac011866b0c6a0e1c32086bf07ba027a2b7c23306f7213c45d423391d208cc385837b0216228a1bdc02b00460f7469180e705a6375c1b5804503e614442d8837b13951446388862d0e250e1e015804500460c7459242eb8056008c32c42d38056008c1ee8a7b0202355444042338056008c38588b5113e0f7469180e71bae0dac0f98ac081cf00ac01183dd01ce375a0afc02b063e0f741758e7c81cf116474d404389ae039c169856f008615a4015802303120c04085838706a60d3c0af804d063e0e54288415f93923b7c467404382520bd44748635031e057c1808129046613bc0538a15008515be16980e70ade250c0c488bb1dbe26822b7c02b1bf600344478c8303f238aa169c0e7005637ec169856f0e72042c28287608adf0bd400688e90d06029c38242d38e5e00343a840e781ce24a401540f196de15ba073c0e70c8e14140158dfb00461cfc497895b1a76063c1c3835312da2e8c5388c71063a025c16984e11aea01f2073c02b1bf60b8432380f10baa187417d8233031e13bc26d805701ce179450a863501ba2d1c26045e58216208a2eac2e10baa18d4474896481e3191c0158dfb0046000c02580f08bab24ac39d883319c613b42b140f185c218d41858197039e03c430e82fb046613bc0c78a150bca108441d40f185c218d418581970e7620cc64182ff01d203c42ea464787ba0aca30ec10b0e5917765fe8af08a23025c66645058a221412194c32900f516ae0a18a5685eb00ac026831f07260bd2288c02b12be37a419588808a0b1444282455382ca295a288c3bd0056008c026831f05e20cbc666450580560c7c73e44d7924e00aa23fc2c5162d0fee0c78df68633008c2a942b380560b4c440409f85f627d471385048057027c159802b111600ac41082b38fe600ae0158e2907f61442108cc2f1341027e0158d9f009e257c6f48395013e0c145b2831906560acc0008079842201e21fdc02b072636ec1fe809f079a2cec0018b07071612cc22385ab049a049a1eac0a3102d00ae015847e81eb0284422402b805603d447487a3102d03d601588e901e90df636d881686f7109c46542d187fe0df207ac0a7102d027e07a82cb013d06ce0d9889285170f2c68e8363180906ce050882882e7204447840f5853a027c07a828b02e61ee43d8837b1ae236fc168834d0f5e007c30e87b706a610bc32341738d020a2c07a809f0f8e05cc1ca8de9009e0f5462e80e50fde087c0a3830509ae1b9a0b9c6810252027c0d980f5051632341bd8dc11b7e0b441a68007003e0d4c0b98651063237fc15c833306562cb436b819707f61ef42ee4681851603d404f8681072a0bac62e87c28d0303d43408d710f3d1a0614580f519190a2e04f80f50516) (q (ReplayFast.packedGroup 6 0x846fe8e9b089206b42c288f70316168402581e1022e0dcc186807f012a15a21b9c50d146a14242a48373119a2cd445c45859d3611240108dfd1ca628442b4c0a90ad115be2158b8e8ad3236438d867c8ab313641cc8e528a4f01341cc81ad0042123409e451b81f62e2a166c02105990b8e6008a250dc90a7e305829f0a860d0c1718b28841b0d1c1064511966a28d458e4347868a0d1c5164505847e34b20d1c04b01c6068c54c44f7822e06243b18d510c7513c6051891889d313a41da86170c7625bc36044e98d421c6c4ca44e1916623446f08c7a89bb231c4c589c319e226fa26cc43b146d135e1da85230142386443444bf814a216224fcdd11215122e24f80a90915127e40080a5117d125645f848b8142214a23cc0a110d110d6050843488c7234438d867888b327644ed444987ae181a21dc0a50152203221acd95140d10be2e4884285bb0b7404b84e10081109615e82bf0d71106e05488b881bf039454880de86fb253c17c85410aae0b9a19cc00b07210c7607d8245001609b2166c0a906390ad601283dd059a0ad218ec8931586226a17ec2bf055f0bec21d42538612361a0dec3551b6106e6098847905fa14520d9c0071bf905ce15f8daa81f705cc12281b304a606f418782e111d218d40dc8bd1111e24ac3d881a901f6169410f84f303be152c1018e1d128106f612981b3048a05cc0de87bb0e3a0aba0dec30f0f7606a4412831d1c7a080c0ef821f1c5a1bd405d81bc863b20940d4830f05c222744ab8e1d06ee152c51584f31402155c17d85a50e720c7431a40d381a603442ac4253836609140b9833904a60a1c50982e111d218d45e682e111d218d418780a71d9a146c3824253850e284c129837d084a0284157841b0ddd1096446870508370e2c17d83891d550df612981b91255094e1438a13104a0f7c44e80a1105e094c3774339904a06f405088e50cb906f6472866e836706cc12281bd0672106c1fe8393176a0dac1be8c94883706f412284490673013c1ca88e906a20dac19c87ba86fb38b410f8e4503bd0ce6716821f1b8a077a0dec339048a05cc1be81bc87bf00846fe437d853a0e541a783df072238f40d8837d06d10f7e1ca835106d60d3c1a98b4f07bd0fb614882a905ee0c3417743df990e1a4a1c8c39516910df61ca895f1b3e0134244831b05de0cac2dd434b86d62ab219cc17310490c7e55a8cd684b7000c0008e85010905ce122825b02e6091418f833908c60e441c4835106d60d2c1be804b008e087c6a14391855e0e2e18782e90aaa27b45328b6b13d10d2e766829d06d60d2c1be821f03ba30ec71780e301de07c21becb930a9628040c181a5055d0ce612288e9063e118c1be8c9903360f6c101833886fb241c18f824508c623a4187893f09b10d866fe8c9903360f6c1018d3106730d2410c81f0863f096c0d941159402155c08a431d808e0452039ca7300e50c660d2833885fb12ec56c425b84b609166c980a50489096e12d81bc83430c5c0d042f5862e3132168c9e5093e312212dc04f072a06ac12d42b1869e10d41a84213857a084a127c3b50a46150c57b421384262dea0d8c24f03620ac2167c0ab102d0ac60528828836306c4158824e8567029433142b180ba029441842ab834a0b0c1f6424f849e06ca145c1a5085e385c1a98517069a148c31f424f837a06c4123824f04db22440508826849f0e541a8836b069e0d4c127826d05161b843db428b8dc235643d8426d809e0e5412dc2331c5e089407b8b64849f2e9c0d5839506a20dac1a783531ab220920d5c395009e0c0c0d5424790560916050889484670c1c122421b87be0f0a109ca7f08d506f64078ad710f106c6497821b073224da0d5c31b05dd068e127826d094d057e0058a0d108d04565ca83150352347c56341078602041a086c9fd0aea28044f68ba8820f068c0c78a6718560f9450c40e985f62cda073cd07118d036e052886081970b3c00f800b056903160c48180811b1084707406d8b2a344a02ac38f0b8a0c540d584f115a215540868a590b1e16dc039841b09ba06f404640438842384a015c0a71149008e0658902801700ac0118dbf00161e9c0218017005638c402a800b0f4e010c06d83cf002e0a6c6dc81e106a600ac6c18e3100da0cec06240db80160f3c00b829b02be0ef46dc8d8300560ac430f8b5d071503164438619110901b600587a700860f3c00b8db903d612540158d831c620ac41b582471515010e036802b0046002c293831d05fa010c455889b1db62362021c043022901b6036800b01d206c406d88e90516039c062867f1d2e041a073c1f901ce02842c240db836203a400582cb0c6a036c0a7c00d029d06c6074802b0046002c29381b111d20a2c4bd8e431c7615f410f84db19d1036e005828b01b506c60748a8a82bf0c6401540e98056002c043c3dd063101b6015800b0077353401d400b8016015447484f680ab1d5424540439c7e02844378e0d105d002e015892700160154159806d11d2141407480430a7215cc5118d070cee23244018cf51195010e074806d0016010c01582830046154447480550566021c062857d14be2ebc3198e170e21021e03688e901d208cc159802b00460a0c021855100aa07e404380a1070a2eba074c04300da002c3da8055025207bc0ee825b040a084c6ad88e906a6) (ReplayFast.packedGroup 6 0xff46b683430962193a1a1c3fd1ada0e641a180a7082307d433c4343835210420d0c0a9086900c601880c91c7a00f40d0844f002200740e780ab01fa2c4c36b819709ed068671e803d089e13a423183b50a4602a41a181a089d300f4283842b09d20bd44e345078afa143c05580fd14661682227c01d089e0044557860089ef0a741c180a90f321e5421083710bd5113e71e844e88c710ac27b444f80220074557803d171e10ac055818b0a0e24821fbc42b0fed07a61cc86008063032401881e918ea372430041e983d2080c10e80a905a20d1c46742d183522b4a10ecdc911ed07a60f4821d078e0f6c67d8c74843b02a43ca871b0c8907a61ed81e9078e33ec10e41e983d2087605481f50cfd07a610183db05020ff42cc8e9d000e076c16881de80630324231844f07a207a41e3850907ae10ac1b8829d1b2e0ae45038143006200bc1fb8c13043a0cd41c185bc8a131934750865688c703242318c470a120f5c1e38cfb03ea1b3a284c0ab09ee0e640fa868c89ef0c5c2e089e088c7118c64d41e9815207a2231c3d10191113e62380a909d223321e8c42b06e2353a0f4cd970c8a0b0c3ca40c981922dfc06481e8869731d465542cb81521e320f4c1e919550ad6050877c83d33844054856f0f31032e214842b0d95032606580c91362032c06484be819700946fe80cb01920ad44cd80c901960ad473a41519ce62422065c0c90196266c0648e7501970f7470880cb02a2275457786c682a338440548d0d08050326165815101920f441eb834b1166029c0d481e908371ecc725434b804a02a44588905040614d2064c34b083622fc0d480a70192392a20dc0a90156106c2ca434b9c220ad20a8c2cb02a20d2c4ca871513150d2e05488b10e2a22d20a8c151069602a445e871511810d2e4d7834b134d106e6e480fc82a336240a8841b11a21c54463441b87ba009405381e90b422c4c0f0841a82a30f7470880ab03d216840a881e10316045c5f7850a8837062c20d84f6886b10a421588dc85970ff41cc82cb1ada2f141eb828507fa35b42998c69086a26640c58e550c250f4630d898085970b2c1e883991cba10d61cc8e5e87a30ff41cc81290b3230441ee818b07a210d424f43d190ae028c22742cb87fa0b2c1e88aa1130a26040c5846285970b2c1cc849f08470e640558eb0875715145db4379937e0bd618b85c082a715cc4fe8cdb1446155c5d683010dbd045627981148227062c18b81a90b822b2455b85210a3e0aec2a48a590b1e2914154807505ea107408b811301760eac211845d04120de40a9851d0ac9141e18b862e89d30d1c1a1c311068512c638d87e48897122422584b1096d06860d088cc89cb0bdc54940d183520c5c71682a901a229d224cc4ed093107d60c58ac9156e07d428f802f15bd07d618b81a903ea2b2226ec6bf057e264a26cc3cb06c6294a26bcd6d0fc9118e2148612811b0c0404644358856184a046c1a901190d2e1a585c08837177c2854411922e2cf434344038316184a122c3d704890d2e18a87d2848f013412342cd86a20d2c1a74247872a0c6c18282ee848b0a1c299415f969e021e0108dfd010d0256050815e810f091c122808709b202541ee8d81059a283448f42cd9316270c2d28e9b089210444df847f0d6d091e1238245812a091404382cd09b23a84506841a859b0b3426c809507ba360420882451d362e3c1b9c42b09c90b3626c809507ba3604043824506e60b345c7842b132223344308ccf138d0dce1ee8d810ade1af2166c44909b202541ee80211bae142474d83b9178228f2122c09509b20f746c082cc83470244031415d9cde2342043c087012905462b780da819307842d080fc812b02541b98494812b00846fe8373048a136404a80c913860c3c0a880f10ece107c4cc82f90a22035420783bf15fa263a0a8c373004237f404a88d4819300846fe83991c0102561b980211bfa091426c84d708c60ddc06481a302a210d474d8403035a10440ae8095077e284c0cb81d3064e073c246c00300fd10d62138e55138236a44e844038142263c423840310c905460a884dc834703241bb841f004237f426c80d5045a068c1c48a2d0e1903261bb84d709b229ec0108399009a10d4246842709d203242838e9b1caa1d946ce89d08a0f00840d68e5089d3109c26c84e91caa1b0c20189d089d3013427e8399004229ec74d81ad1a6a024400c448d89b2135c2468a2f09c30784283448d809a0e641fe802114f606b42468d350b0a0244274443586ee135c6bb818b086a109c27086c3160a2742270c04d09b20e6453d80211d3606b404c8d3488c70dcc12284d708c6138446888c71b5222ca270c41f118e1c3c18780f088c70dcc12284d70a36118c469842709c1141e2838a0a88c70dcc122804d09b20e641fe84d700423a6c0d6848d0b0a118a28dc4d71aee118a26bc0211bfa136422485091d360ff428d85a509ae02843df44d79bfa135a2d2c9c10a4f109c5c7451b91a636dc463437389b20dcc28d8527004237f42d24527885600846fe842913723a6c09483990a4e02ac22745a58152165645e8ea11185146e5c7851a8b0b00846fe8a7b1a6634d404a85b48ad30af464443738a360dcc2b780211bfa2e3c21480a911b9156621480ab124914260108dfd07ae11242da8dd686e7136428d85590ade))) (q (ReplayFast.packedGroup 6 0x1344031406180260f3c6dc81eb04ee24cc572806101e60d12030c25f008a0f3c00980dd0452016c0308a471bb6020219dc01309c60cec23d848189020862253c4270d9d12760db871d04391206050816088f7004c1e7810c88f30c24526447584fe064c2a94471884e26f2231c00b10b2002c05088c488c308a40ef445f831e0bfc710445d8dc61d343924459802e09ba22bc1491dc1114e0018b3a889f06940c78a67163e00bc6f3423f84f608fc66e444787fe111a01cc12317f62ae401c4447850e0b6a0fcc79b03f21fda220ca5f131a0dbc5788a130d3d108e2c8898a8837194c213865488230614715440188021d8c0c78d6081ab0af406a845708c22ce2201c2fb057a2c0c3048a3887a3150c51a857a873f26fc15e84aa85c70bfc17140d581aa2bc21c6c8eb18e50e1622f846886f30a0c2b54073862e01ca1b7cd290f910d9e0c9812286c3069418784bc868b01141848da484df0f3c18784690a4628d4152838d0dc904b6097812d03e6067c1374343814e231219dc3ff18650bd63ca81f90fdd0bce4608e170ce906f621481bc85970ef424e429d9aba2972136c00b06cd087629c89ce817702ec0ed4219870a21da106c5f708b107a63158094822f021c4984113981e0252018c10f0061021e043809481e308b46be40db98e629546da407399ae022403940d594be0eaa069c0fb04d902fe30583771739025618e80318cda00c405f88e901b6025406a833901e21f443c885b111ca044c36940bf812a02fc069879a817f00c404a80db01a602fc3c6810b0f2102fe05f80308227290432240db812a035406d879a81e3002c3c740db812a036c06a803100161e3c3cc8791061e36dc07887971a5e1b4a06dc0db01ab025465e803101aa1c2a06dc09500620ce45ee40d580620ce4069c0950935032630a87e681770d34625847a812b00c406488e9017602540698339022e0dac1a883890352233c7748ad108ba2382064c0950062034c05d80d501fa0cec04a80d501fa00c405d80c881a3109c6d640c994f6132419b8129062e0324068836b069a0d4c55582bf02262e3a064c0c901a222c4466836b16f2232c2138dad0f45035601880bb017e1ff205dc095006202ec069c20301a6077c1b584708177036c04a803101aa23a40f4836b06a20e241bb89cf017623f20f4c095022f06a42588d6481ab035406dc0950062002c1c880db06ee1d5206dc39f14f60e4c1fe847481a7080c4b881de812b034c04a81e881a7083404ac031012a0b844748635022e080c0ef821f01a6036a08bc2e111d2045a106c0310016066e0508858822f29ec26486350193034c06440db862a3412064c315035223f437a8389043e0d3c0ee84a7088e0bca04ac031041a036c10680950062002c0648117135a32640cd83db040638f41a481e10d56120410c8c4106de26a208bc0c9041a025414480310016045c4af839516920d3c64c8203069211041b440c9841a0324018420d8062083410e81b306890876106800b08a602fc45e420d91d203540d9cb3b036602fe00583931691025605f809503d300c406dc00b118902fe04a803101b6114c64c8345017e2cea06dc00b117a002c25488ae812b00c4005809501b607a44bf8361135907a601881e9022f029c08b41e992be0e541a783391932066c1018349043211040f8417b80162d2208bc00b0cda244206dc031012a0326064800b01422142064c45300160e4405380b78016244a04ac8e9012a02dc64c80bf16762baa05bc00b130e12a44d6409591d2114c575800b09522f22018c0c900621e4c01880c9056900c601880c9012a02dc2318478816f02dc018c095019207a401888c705ea0f5c1888411003a144205bc0c90bf6032404a81e91c3a152c2798547148a029c07e829d08a60e0c1bb83210b4208b40f081170142216c18885f502f601d405b8d4b0ba10256064809511ae025406485fa812b03240f48031012a22fc50688c6812b07a406486dd012a029c0d4841b12150256064803105120252064cc9b043a083410e8343019207a406d421d843a02a41658dfd004a231210ec1e9043a00c40648379015228344614379819207a40548345917a00946fe88cc83d307a41a2837903d2235a1bcc3991c090d160f485fb03d20e6405388188687080c0ef821f068907a621d8343073207a410181df043e18041a2ce2d068a369a0f4c34303d20e6405480ab07a222221a1c3431bfa009425f8dfd004a108a1a1cc9b059702a473b80c98856100a018c031123e00c416580c90062397c6e48e74819303240188343015222c447688b8868700c41a1899b073239721a1c0311cea0e640188e5e83eb270c21389c0839f1d9c21387648063032401881f51c7a0d0c01e8e83003a00440e7829d0fd20de419087dd061e1e4c14e8377070617e21bcc18b1d061e4c3f4829d06ee0e0c2f58e81032d0d0e71e803d003a00440e78281053a113c19082f506f20c4414e8383014e03f457e818b032e17a41a185e6889f00f400e8011155e113c05382f585ea2342227c2f5122d0d0e1bb8e7a83eb00c4064834303ea0ffc227864f0e36135a0faccab082207d46e480d483eb0c5c0d481f515e612c62ec854a868700c406483430fd603240188343089d118e10181df043e0c5c0d48e2d01761bd20fac1f50d89113e0fa86c68687) (q (ReplayFast.packedGroup 6 0x32ea04dc07300d62fd46e980d90136035c40b409b801e016404e86ed0806026c40d409d8e3a0164007809d023a100c308411d9baa117206cceb700e7094c03587f30f3a028c0398bf50daa035e1c98cba80e7183c039409d801e026e1e4838480e7016404d80a30dee10cc5a78bb50a4601cc368409b996e10ca039c36b1ac901ae04e809b013a01ac6e980d701b20afc08e807309c6114c157881680e70afc0d282af00e6205c5a787a8823b0164041872681b3020c34540d780d602746e98059067e0afc06b836b1672151c5118cd5051e0a34376835305f62c1c40b40d7976a220c40b409d84a601ac02c879d0b66029c05188e5013a165c37b409d857e165c16683891472200a04dc00b1b99020e0d287b503de069a035c7f31d6d01a60538dca80cb113c3ff4063833224cc09140598026138c02c823305d601640098dbb09c60a1c0318a1300ca01ac0ef81f3013601a46b4406b8026138c02c8dbb0466018c06b8065157a05ec06c821f050e284c0058083030a01ac17b809d00d235a404d82f5049e1f6a04ec1290f7a060c501852102c206dc6b389a480cb01240098d3900ca077c0ee820103d6064c0ce827e80cb34e40248dbb002602740328193048208ba032c04904e603cc182806481af34640f580f30092004c182809d00c9018e094805900c6004c2718dbb01ae077c0f982a481af36ec10f806913f5020e5548069838e0862031c013157a36ec271800b1a72018c034808303ba07ac0d18026810708bc0f5823e80d30124139820101e6076c0ef8cc5060a0b2c50d82f080c701240098abd00160f246dc81eb01e6009c1828da480b3020c031801309c6016403483c4813706dc56640698026138c65d80471a72030c06a819301ae07740f5847504fe047404d806900cd035e11280d904fe026c54040d584021182034c32b0081018e02c841b010634e406180691a722d9c61a806280d30cec2238069050e020c50980d480c7064c0098df308ea09fc08e809b007e001c03140d59b0a0dac6588d290e3a153c64589c880d334e406182870106284c02c801301aa2d9c61a8df301e611d413f8193023a026c020832b00d103563e889930e3a0cea041c0d711d20da406b8b6705e60d14005801309c607dc06a811f010621443c587788107002c0418d6901463bda041c7d50c961f5c04187d881ab07dc06b8b6705e60d1400984e306d2047c10a80d51a521c741d5885c81ab327c3bf87830c8603546d54215842a1c741ea4215993e36ac0518ebc823f07dc06b8b6705e6004c09481a3042a079c26081db023e087c0f9818513e206020fbc36901ae2d9c1798345001607dc129890d0d0a2b2c296425380161e920fbc0d716ce0bcc1a28d39034601641b481f703e60c241b5835107120a2c05080a704a50a2e1458d731a523b041d588c885171914145879483ef06940fb436980b2002c21780590026138c1e2805901ae2d9c1798345025234e40d187bd03ee07cc184836b06a203d41c4838a83ef002c0ef80bb043e0dac0c18ae903ed0d1600983c91b72079c57342f381ae004c2718059186a0f12129c65b10360df440b40d781ae0a1c22083ff05b5071e05080a3111505de00583811b0903be21389a481af0a1c00580590026138c0e3855105e60d141298389088234e40c9836903e6024417b832f1502328c06b8473033e05dc0988517146a0b9c4e4897f1d261aaa048c06b152603bc048827e86d3077c60d80d913dd05de1a284411a72064c02c81c702ee0edc17982530712011400984e317da07cc1b4834d06d6024c0338a8105ee035c0cf85190262145c51a82e709b9110602c841b8026138c1e2c00b1aa50d1602c82f30026138c11481df03e60804152c4811599094e00984e3197505de0e380590026138c6dc81eb03ce094c0bb819304fe048c0488b150382035e022806706d20d3c19180d7010105de12980131b72079c0e3804500160164271812904ee097c06e822902ee077c072812303e60804131838900b6020418682a509020ed451a82e913520fd435542a5850e12041da857d0a4628d415282e9084a110210dc3ff0435094e0098db903ce07ac0e3800b00b204a46c2836b034609dc0bb8123030a0e0410081df043e0604290854913da094c15382a9061e13721a1c84b116d068e02280130326068c13f42f385e6004c27183688677002c1a189128613002c0fb8a610a9d071e02c8129038d0bce1ce834e84a7244c05382f28337066c46241f7854e0aa463182bd16b6192418a869e838f004c271800b06d20d3c23d839c80b3004c1e781c700b20b6439541c780260f3c129405980b2004c1e78db903d623a4079834500b204a4009800b079e36e40f0829b06a6138c0e38277186a08ac49981df15ca07cc0c28d6b06760c245cc841b03ee05243f641c780b2004c47483cf1b7207ac0f3827f0326071c572433b8faa1f5c30c87d886130c243f6865309961f82184c51303ef109c1e24059879e11e402c40618fee18643f8405980260f3c6dc81e703d604a419d806100b209fc0c98ae50952071e18481c680b304a419d806108c60f3c0098db904ee24cc5728129095206140058287004e016414b82b9073a0d440bd836b04020a9c0ef81f70a9512a6005847b804e2a5a030c013079e36e40f381eb008a018413f81930122) (ReplayFast.packedGroup 6 0xdc02c80dd04bd039e432845f0df10196032842709e10196051891a806f016401b870c80c707d407389c2806f036454d81f3004e079c0f5806500c611d4023827704ca099c01b80de80c7036454d81f300c62b5458885aa80cb036454d81f3045a009c0f381eb00ca11d4023826504ce039401bc0f107120f0457e800f034a38ac09881850a2e295c51a803709ca0b9a032c065004d043645f83790f25019606c8a9b03e6079c0f5805900c62c4413f8a570402050c63781ce80c710442a9402780ca04540318013004e043421486a2822b04bc0318013004e036454d81f300ca0524214811510bd052656a857d0286136c0a48122822b011c43684cb1c2e215428a8a31022a1e020a4c185149d04be013812f00ca02ac32d412f804e036454d81f300ca121c3344065814a009a031c02700c60b3c0138063014a02ac40d881d0dda10a41fd406381b2009c0318951153607cc052885f039a2172031c0d9004e04a40a48063025e02a40528064832710ac439406580ca1baa0a4c027032605220e6c42907e9064e05280a91002132c4034149804e04be052866708be18c2013c0270105037671a80dd025b117c48b40dd80b2373a048c0a310d21efc0c34027804e0164048801314621c3400980d9153607cc06e89e301ef104409140dd808e004c06c8a9b03e608b40f381eb032609fc0918143039a04bc033851705ee2d7451a82e707122f1c072409181b22a6c0f980590252016c031806b138226fc42d8091131501ae06e844f04a5018e54d81e703d6005c035806281bb265422f874a80d70f64136405b8d6e1b0422f863a804f0164035802700b6037407b89bf134e05241cf40f7893e132c5dc40dd80b203744df82ab134d037602c8e5d00b2127c009826e80b70164735402780d6016406c8a9b03e6009c4c7805b138226fc42d809186ba31b202dc28901b22a6c0f9805900b6093c096405b81b22a6c0f9801303ce07ac02c8201032609fc0918143039a04bc549851705ee09f2013c06b0026016407b8027132a2604265898a804f0364035805903ce04a45898091004e011c1168a9b0026081406e89e304c62b9402d82950435024658980d9153607cc009805902520804013819315ca02440a182f7025e145c273827d137e216c4d381d1118d09f651a86e5092903de02c86a10d5a09bc35b406b80b2036403580f71cd6097c71a82fd093d04b64e889d310ca109c09640f7953607cc386825305f6100422786ac80d701640358e5d00b2097c02c8459093d01ae02c81eb00d603dc4cb899513021a8422b899881ef07ac03580d91536079c094801700c7018c13b820480d70164386806b132a260426586a080d7016406c870d045a03dc0358389002e11a451a89e7092909060f787b5079a090212fc077102d094e31d8763049f0be42ee4241896e385211fcc8509a62b6a10dcd370101085616b8e58834f284c0d3420f885221d20fbc00f0acd069e05481a39ad21dba0cec0a11bc105ae0f38bfe82a70f240f3816b024904b64d7853d1329047642e80a11191036621d80d8820f0294054880681c702ac40a40d980b228da05dca130f25020e02c8e6700b2380a03cc017079e01e2035c1df01c60384100804b0209016602c806b016e020c11683971c5e03dc083408388c601ac04183cf002e02ec1ca804f06060a5c19282ee817704a4143800b0176020c1e7821b098a0f3c00b84e30ac236e40f3806b016e016407b82d7052e0cb41fc814302ce09fc12f822901ba04b402589ed093a15d205dc06b0106353406c83ff186602ea06cc0b7079e005c6dc81e701aa09fc16c8d448177016405d81f3034a27a428a8a0118e60362083c04b08ed036638b80a10e0102ee0ef80bb043e0dac06c838719d214842a48b5b11e1036632087690e2e10e4380408380d6002c041839100d602dc25b839506a203643da81ef08de2afa06cc2eb00d5020e041810700b203644d1811d043a178a08ec60f0ed5041e03580b7020e1ed40f78152820f047406c8447020d047606c811c82a70f3414384b707fe2afc23683c2820f01640358153001e1d340ce89c50ebe041c3f0419d8e3a32a20a9c15310be0284465415382a60af41588389147239020a9c8e50d910476041834281b301ac21682eb085a036403580c700b204741bd819d001e1d3424e83b51ad2150c51a8152833b10b4240819c82a7054c22e857b0fbd06761da854302e636ac15e84250a52199a08ec37b00d634e406180d900b20474007874d033a068c4e481070fc5068e38e8cbe833b1d8438e86e8823b0c2c00582df023a0c040ce84250d7e218c46780bd0b9906764728386823f028433f411d8c8223943b040d9885a01ac17580d9088e047c007811d0bc5047e22380d9079210b4035811f0e9a2ac424e8d90823f043408ec427134a113c36740d980b20a1c1ff82db0bc6035e213876c819b083c1028b0f04fa066205bc1eb18a501ae035800b1b9a01ac12940738eae18643ad406b80d6005c1e780b705da01cc1c28816816f01cc75b409d89de136c04dc057019a33a2039c06b00e6028c00b83cf05da116436a407380b2028c380818f00d6005c1e78db903d601646f38e2b028607cc5728c7703bd01ae0358bf500e6026c04e881701ae02da04ec00b11fe2fd4487881506ba016438f8d570712)))) (q (q (ReplayFast.packedGroup 6 0x16402d81450ae1010601b8287008201ac0478a13001a01c2047c06b001a01b40d28b6d0d5101b607789a2808300dc00280410c6a053c0028635047a07cc56680a30431018e23889ba80b7035c3b54059894e1b32020c077142223a41c3804102c23a5a020c0c91d2d00de02d81fd006e018c143807700b2284c06182ad003601341ca80d51c5e089418d827f05de025c195807f0382010202cc0591da5016e01b806300b601ac002828714260174175823d03e615343a8405b806e018c03b800500ba016a035c00500d9018e035836309b20f2c002805d16f2316c6bb806280d735dc002805d035608cc002823d03e6034c2a6800501a601ac394408381421c0a01bc037001a01de00280d280e33bec3a84037806e0dea036c0fb127100de01b8a211b06005462d8b7906c60f2c0314037806e005400881a5000a034c03681890f56293c0f0852109aa076a036c00501a6069438080a10c661c4c0f18a6a80d73b54033c0a70cfd019605386ea806f0ffc61980370e9a0a1c50980050c6a034c0c5806508fa2722032cea703e601940678147059101960c58d1b038e1bea01bc00501a600dc5c740638712112c1b58063043e096422881e118f2001409481b100ca310c31b40659886001437787310e0a10e439a406383be0774237824880b30014094805880b73b54354403780b600140c58ea7006e07cc68d88da80b7062c75381f31a3612140a286c880b3050c61f86908087063c2674037814221c43358859106202e416183ee805301241838b210666019a013c3110a9e156c7518108803f0f3c1764005800a03641cc8e53000a03641cc8082800f004c1b34005800e036402c8027003e30dc2d48005014a02ac40b8ac3103d007e013801f0052000c00980d90252394c5b380628053009c172801f004e00dc72980d9016e00a41e080430ad602a405284350345010e05480a5086a202c4048801053e1ffa01bc00700b2016a00fc01f1ca6009a00fc007004e0b9400f801701b22a6c0f98059034a04c405480a50a2e1ffc6f08c80804f016406c8007004e00140f7812909c61ed40ee8b67002608ac066400583de0f246148a2707a6001401b84b30886125c618836504fe059c5f9402781b2009c02c80430002019448a809100ed019606c804316ce004c00180270252018e54d85a1045a307c0f38d488087020c013805900c6016406c800702a62d9c0138029077a011413f8a9b04ca0f24021804701be0e242348a35172a0ba41878495021a180c15a405b87920852022c3c902ce048c0e587768087016406c8a9b03e6001c01383c902522a8c53e812302860694715812b16a614540508a0118e61be2013c08300b2009c00980d9153607cc0d2850316a602840c786f8804f001c041801f82a60f2406c80b7153607cc100827f02ce03da003c0d9000e16a40218027003e0b3c0f783cd0f6a385425681dd043e01140c28b8d028627aa022c1810a3e161c206401f800e2fd402c80d9000e16a412f800703de007c27140278086036400385a91ca6036400383cd03de01641448045004e26fc25186b68087036400385a900b6010c72f405b80b2036400385a900863972022c1ef079a003c0b48c2d024e09341b2817480873a640034029953608b45f44007800e0f3c1dd8059008a00a4021805b014a217c21481bd1ad21bdc509877a80b70eec211805b034a27dc509874880b7108c1b7857c808700a402280071ca6003c1dc80d9153603c462781f3097602940d281310a2a27b45708575083a10a418a87808053016438680450052001c1e783bb00b2043c02d806501462194073884714260be4021877c80cb0eec6d78917025a0be4021868880b70f3c1dc80d900b2043c54d80f103e612ec0d281310a2a2b8402d841910c9016e09885170a86028467385291165011602c80d9000e0f3c02282e5079e029405487ff18fa2022022c045137e1adc251898a808b011402ace031ccd011654d81f3131e011405088650946211a022c8b3049e2342003c00703c900de115820103ad009e6dc801f80b2005c00981db00b607cc0354005800a36e2003c0d903c207ac0f38027006e001c23a811500ca007c1b98817120201540228d071005015668388ca808b0dcc1ac843d01523a2200fc0d903d6079c013800708ea019408a803701b2003c02c8045014a2fac02a801f030e28c43c1405581c60372022c051005210ac214892513ba01540d2807100da006c022808f061a166c51f406581b2079c01381eb000e11d408a80371536099c07883c1034202940d34007806e001c0a4806506e615f426d83d50db21bda032c149000e00dc01380d900ca04bc00f8ac2825f0294071cb7d01c501960528065025d05260038037004e003c0f381eb01b2045413f81650aa6061455c81cd02920b3a0e6c01f19a505260528d8f103a21541c78360800f00dc01381e703d6036400380a50326178a097c86f07f61bfa003c22d1536003c100827f02ca154c55c88f919a6001c5a08c1e81bb02ac40f40658856156201bc1e701b2009c0f580dd08ea045401b805900c6036402c806510d21efc18c8187003e214a032c05901b201942ba83b50af227b42a18589025e06945cc8185143e061a097c05901b2275c4e98529034a2e644cc8405080d0456115820109862fb41de8b4281bb) (q (ReplayFast.packedGroup 6 0x377208fc27304ca09a208dc8e9151504565fb83f28227182c2918c6480bf0ef45a28021079e005c53d8dd716ce107c53c805e81c70d8c00580e3069a131c1c083df0129038e0288a0f00a20d8c5d180e302260ae414c80951515044e071816f0236038c08a80e300ce044c17b83631746002c08f808e8227038c033816f06c62e8c0058b9f16f2316c2d3801506d60e2407e80950f12044c1888a290545047e5ab83110aaa152474882a282371e2408ac4c70129038e1b18ba31bca34c407183250cb1044e39e883506da24b2071c3cb1bca0d8c149832f1a620c8c5d18ccc81bb0d542148ada81b3388c04a40c1857a365a05fc83d014222a205ec18f180101160228a12810703ec4964045850e011402880831be20a1c0228e6c81070a1c02280a91be101161dd83bf082e021a000c09501b22dfc6478115008a32640718001079a0f2405f8ca88003011404a80830002049409a81da810702540228c991aba020c1eb815b01ba2c3c3bb8c0d143a14140ee4083822a02540228c9901c6193c647877d017a357406080d916fe1fa41bb8383017e1f9465482c301060b7c2e740e38152323a041cc3701ba0f346ae8493010611340ec8bd2808b045464780d916fe02546ae81ef03d632a407181ff040629e413f811f07ae0f240228777038a046a071c09503de32a408a8c8f042e03645bf8071070602a4327877d0fd202fc05e860b06ee044c0ad85bd0b8e148c01782a680e307ac0f7807113ca038c0ef411f815202fe32787e5017e1fa208ac095007f357401f410d9aba07fc0e18c0704fd040e1bf82b681b303641a540dd83de056c50e8b0f14d22d8206cc02507ba025406e8ca901b2040c3f48427030e1f7467d83cf1cfe08fc3e54103812a037406c8ca9004a10a4052810d027e27e4081410d87fa1dec0c38782820702540ff80dd01b22d9c5b18be91bd6087c0cf818281bb00941ee8283012a07bc53781d901ba040c10181b4820707bc1e681dd14861ed206ec3cd03de0764604815b143a2c3c5b38a8c81b301c414e406193e6063202fcbfb020609fa006c06100be003404a807182b6036202fc07100c20374086877500ce06dc00585750a9227b43ed87f703f21e6c098837715e6105402f410d9816025206ec10d01ba1dd2086c061012a3574038810987ae056c1e480f78eee1244073c33116a103760338071036e001418e8e9700ce195a030c00d00ce0254653806107b6080c1a44061812a037400b83cf1b720a6c1a981e100e232a4033806081bb019c07b8775012a35740388ca9021204340ed81df1836097406e8c9f01ce06dc0b9846b06ba190a086c10901ee1dd40388ca903e6080c08687cd0f1a1fe43e7410d80ce1fc407b877500e2019c10181b70aea15240848573144632a415e8b550ede31943c141098016330a07bc0670fa2001418e806700161f6c71287f080e3019c07880710ee903c604a853703de329c0ee8243157d03be629853704060902073c9e501c709ac1308b631971037e115822716c5037603387d0801b1dd4005800c80cf23a403340d99aba37f41018c99197230dc0ef826b1abe279206ac421031e0c044a2401f803e2d3c04a401f88a6007a067c10f02be00c205ac0b512e903360f4803f801e056400e803e8177021c00784fc8173005c27e403f818600fa05ac0a91159020e1e78082816702a433840af885610a44bc4097815237ba048cb2316ba1672047c835014623ca041c6290b3901de052883e80df20e4035c0a1114901a605588fa80cb064417140519d920142006c00d00d501760348801014621fa028c00506390106280835e801b01dc0068b9a806b337c5ed400d806e01dc006804100a200d4032800500ba01bc28b85d301060fdc3c2879b000a017466585af0fe20ae42c982d48107001402e87ea80df3b54002805d0876148c002805d00de020c68780a10efa3874434408380ca001402e8285034a0d040ae848907a60d240f981b9062e1df405080ba80df001402e86c6806b00dc0068077008201441428a13000a017401a8ed50cd50196002805d0122001402e808e80a3014403284b900cf126c5ee406580ca145c29281a513d2062c0f9817c80a301441428a13048e10fc002805d00de0a14033855c808300dc03b800d00823bec041800500ba025a041cefb000a017404185d30dd1020e032800500ba391a032c5430a46013c1ca8351069e0dac1a983ec808310cc2a180af00823bec04180650dd9020e0518082815f001402e8efb012f1c0405080a50e1d00d601a80a5131d01060268395069e0d4c18d8d03052100360208077001a3502020c077173600dc03b80b500820d1c04b4041806e01dc0528040806b051415f853f051e02bc05980348083010405ac43f0b621c74143800d016a1c043c28a130cd502d638e800d016a02843cd40b5816a0a1c00680b91426047a05ac145057e02d429f8547051e29fc59c40b98b6200340508716812f00344354091841e21aa047c0a50e6d01de00280fa806f00dc038800509720c72038c005063a003465f406b800a0c74006819a80b702a433e4041801a1cda01bc037008101567298054808301dc006843b001a28da01bc041006e3bc4035800d06f5010601b804100b6001402e806d0bc5016e020803700ee001402e8d77035608f40f98233159a) (ReplayFast.packedGroup 6 0x6a4005808d071a26a40d989b6804f001c0058027130626243a3818f169e23a44bf88ff05fe30042c584ed19c6210a013c02300e2001c005802f007200ec5a78391136e05f406a818f0602009c2498353058e3004031858d18c2292c28784db0062253201dc02300e2001c00589a9135a057c0c7830106a60b1c600834f084e16344d5850f09b6318459580d28073002c1e882fb0b1600e405e89b68073002c016402f80161d74016c8e900b9009e038817a8047001c00580511141007617c8a16800f027401180950016009c03381a9062e00740718017079e007c190809100e223a453d8d5d194e2d9c6a680ff02ca13245b1827f000e2b940e481bf019a06140e585c30bb617c42f785f30bc2175c2f685cb156e13341f183af041600bc1d3863d0059007604e8071003a10b4011809d012a29a45fa80c2803b008c0138067008200ec00e842701a2353c1b58377176a22c200ec023013a0254020899d013605a400e80388077008c0338317013a0254020899f01361d3c3174027813a01c404e802301e20274011809500820a1c02183cf00760b841ff83c3001a009c26d8ac71592087c0c281df026e2b92021c06d001a06a418b8210807702740118095079e0a1c01d800d1aba08cc0d483ff043a2b4c1e181ff026e001a01dc09d004602540068017079e36e40f581a90076010c0b08ad30c2607fc0c28a7915c9010e06480a71a9e0dac1bb80a1187a207a01dc21d13fa1d845008c7280470274038802102f6010c0ee81db166207ec011804b044a30840a98de280470274038802301c600ec02181dd043e05ec1ce84fd0636096c0cf84811405010e0f0809d0046107c01d808101c603ec038817b0712026427e81ab0636096c0cf804300ca035c5c7404380862dca04cc099061e2dbc1744099843a317c3b0408180e20a1c00b84fd156605da01dc09d00460084038813514f6132402f80fb00760edc1dc8e1f088a308c0fd821f02a63932032cd8b14a2167a01dc09d0046017c07d80e31d4e07ec1438065026e0f0c04081f104f600ec0bc408180e20774250817a80cb008c04e8a7b11d2017c07d8ea703f60084080841f032e01c409a8065169a28bc0a9809901020c9c0e9406581f607845e583bd027a067c725405f94f604d40388d5d002e0f3c5b3805f1b7209fc5b18bcb1829008e04e80710082002c05180fb0046011406388e9072226843a880651325031e0a88023008a033c07e80a70e1222c403288b48047031c4748022818f268438d86a88047008c38d8d46814702740108041050e052401c80a30187010404e80c705a6030c37940c780e20eca061c18f0186087c0c0852109b620b42a4857f08420b0c2be8b5b08aa0fa2061c1dd03de0d0a051c0a300e2109c1d940a380e23ba40bd80f5169e0e540a840399aba003c0ac8aed018600e204ec0510093046c507404180a2012434a80410092027407d80a31b7623c2051c10b023902760208a690512016204dca6900b301c41e24041809201045ac40498082012402c8da90ec223a439040598082012415e80c7169e0b341ca8e468093016453480fb1c4a026c6dd8a0f00b2026c534812b012a0274024831b1649027603883388137016415e8a6900a203ec0c5810b025e1e2404a80450cee029c16680fd072e1afa02cc09b00b2001405f8287029232a418b80a280b303ec04e8095008a084c04e807100b2033c0c5810b025e1aea02cc0eb00b1027671280be8137026c07d8da901b6389404e878881b7025403880450426109c06d80eb831604ba06dc059019e1af204dc09b018f0af45c4800c814706a43b8409d9b76283a04dc287029200146d4814e81170af45024041831e0104180809b0146027414889450a8213ac50085810762015c6398ce91b6a06ec11d8251044614bc27d8ac90116104c207409d831e0c04218835b06ba036c6da858b0b1a13b426d805719d208d404e40a3831e0c04020809b0afa2aa46d882a109de136c1ad835d095e015c639809d81da094454240418602026c0c7809d0082015c276858b1b6a0e842928c7319d2094411b8aba80830274180809b066e028c6da858b0b1a150c26d828d19d20aec11a8040814702c427f404181620e8c020409d831e0c0404d82910a8213ac500858100ae31cc6748db504a208ec2958c268137063c180809d052215042758a01013502760638301066e0d4c1a6836b1602060c180818f057602742c68db501d613b42928ce90442028c2af40eb942a03ac02b409d831e02720c1c301031e109c30584991551031e06380710f0d031e02880c71515045608a869a82fb09d413c822f187505d620f809480e701cc3ac4173966205ea038cdfd04063264038812a825f2ccc28783aa806f0a240058337006e04ba0b7cb63000d05a665486a5062e0b0c0d48d1482cf04ec5fc819f030a05fa0b2c0f304962fc20afc0d513510216194808482a706b40d7827e829f1e245a78a0e829300842a8414789be1a82084c0ab0751039e5478b90805304241e4802917ee039a06ec2fb01b9045602287428053055c1eb8114802b0054014414586e607d209fc1930f7d047e13a811e826b038c25a4001801a0002018c031094904c6214829e825f045c005892c825b275c4cc86c50a7a21a2018c021006104ae010809482530bec31c4123800a))) (q (ReplayFast.packedGroup 6 0xf7400b8ca501ce05045af4027804a0f7408f8104803f001c0078086803b025c003806e8023008c02686170021006e003805480130efc1dd8009003207fc6eb40199aba30240f5816e8027357453d8b6702dd003e74c8071005100360038051001a021c04b8010801b00340088051001e004c0598bf5015e02fc1da85430032006c508806880372bec016401997ea02fc2b480a5015620cc5088b0a80270074028800f0f12004434b8045003e2844584400f821e0034008801d0032006c00786b30856009c00b86630d3a0d5c56d80130251009e6ae86b300420f8427186b1091e120c00386b3070619d41ba80ab0b722a54342401b801e1aaa00cc00d0022007400c800f0d7a10ac1678021009619dc3068c7f0d3d0066010800d0022003c00c80ab0d1a002c025867d0196183463f86a680332df4008400d8036003c00d800d0022014400c8a1102da14ea00cc01d00a21e24006801b008a004400f8027022a00644b1402797ea02fc098845a803f1cf44ac801997ea037405f400d80360074008800d14220422006c007003a014404387890022007c49a86270c4a04544b182fb001a006200fc007010e014400e801101561c6400380110856021c028801b008a007400f872d000e021c49580e90f11007e00880510856283c27085a080370044028801b000e021c059401b802201440598011003a0084087801b0d5e0acc597401b80b6254421580210036001c0c3867e803710ac3474011800e014400e898f000e0114008800f12e61e243a0895d05f6006c08b81890ac613b42a18057052202c441c401b800e25745fa80bf084e258456d400f800e021c576800f004d0046003801b0022007c0158e99079e009c4b9878919ee02fa015c0071422021c38c80070055007e008801f079e283c013c16b003605641d68cd302a6043409c401f800e021c507401d803a007c0288007005e25cc01386c4805f00bc0fb805a805f001c0438076803f007c00e8051005e00c4052842b0152001c04380830ce227f450080450a621bc2018c0310072029401b40398ace02ca01bc00f0cbd00c61e483d71816029467d866a805f001c4c7800707c201142b3800f010e045c31186210e8220e400c84ed016a0e6404f88f4804f302c0434023800e122a00fc051000e007c0118d77008a159c00780871256257439d842b1395008e0038147000e37740038022803f001c028801f0d4e1a6c011c0b9010d007e0038d770ace258c0078086803b007400f8023004e00bc028869a805f0b840d880510d2e001c34c842b0af2168c1da852313fa16041b885fd0bfe365c15482c10316281c54e814b029a0f941f3840b08122c342328239074a095a013c007003a007c1708023036235dc0228027005e00c402889728063007400f82e1004606c46bb8045004e00bc01882bd00a220fc08a8357051e150c2b1403180a225aa017c051000e00bc4b387410ac6150c27c402f81822e5a013c00700a2009c4ae402d80a2258a013c05108b5008e0fb80070245007e003804d050a021c01084fd0c1a0524007801f0cca1b14356863b0d420af404586c300160954343401f800e021c007810f0566016c21583b50a462bfc26f401d80a200742c18007010e13f400780a10ccd007600388a7017619ea00cc5250a1a31446c580c50b3e0824118825104e100362a18a3505220cf4693400b800e021c3da81ef0b5203ba003c007001a077c0ed809d07ae002a006c0510092001c03881fb001a02540958449004607745178173003a038c122801f0031007600e8058804707fc0fd800700e2003404a844904fe07b4011801d80e207ec2488007001a025409583d7078e00f400e402380e207ec0ff8007001a0254224827f03da0f1200fc00702c60b7200cc3ff09fa013418d8019012601f200ec01d02e2001c1e382d70b760fc414b8327066a123200ecd8d0eed003600383d70792056c29b80f6801703640f38d5e800f002c0038051114200740718007001601c4006802d00c500360038023001a01c400e801f002e0f3c14d83531b720784071800b004e01cc1198031005e081c4d54031803a007c0058007002e0f3c6dc81e101c601c414d8353004e01cc1198023001a081c4d4402f803a007c0058007002e0f3c6dc81e101c601c414d8353004e01cc1198023001a186410389ac804f008c006818f0c25008e00f801d00be020200fc0510016001c00e80e3003e25a44d9894700e2149c4da401f8046009c0a1801d01c6001c0058071025605d46cc802f00c629ec00f84c9006200dc28f858718020bfc4d58427135900de0c0817f043e067c6be83bd027900c63ac84270eb500be0058b8f01a5009e028800b000e0074013802f141e23a4047402f81c6002c038817500c6007c017842712921d6465989aa805f252c3ad8cb31359009e003801d00a2038c00585730afa291426d8027017e25240ba8b2b0eb1009e21085730ada0fac2c38a4500160184013803700e2252a013c18b022210dc204401d80460074013809b0129009e013800b004600740038287008a0524069810b005e2d3c35a847f136d00be4d4847f0d55009e0058007085d007601180070016009c006801d13061d1c0c785bf131206cc4bf401d8016008c0038027001a00bc49d81a90eba06cc00e8752805f008c0138007001a) (q (ReplayFast.packedGroup 5 0x140378001800e021c74c8007010e0f3c0048001000e021c0388013041900060038087002e004453b8023001a002420f801f00160f3c1da857d09ea136c00c80130002003c139801b0042331c00a80f3073608a407281a901f20c5c03a4021830a2a1c650817e8037001c005808717e604642ce4011800e00240238054801b001c04383cf07b6002420f800b0026000410682d08013001c043803f000e002c04383cf0012008c01581de8013001c0058009001a0152004c0070012002c04380a90afa136c0b3807100210026003800b010e005c1e7800902b62fe42d6813a8013001c02a800b00120036003807115360832004c007010e005c1408ab3001600241898023076a00b401d852316b601c40008ddf014a0032004c0090017001c04382810016005c559801a8017001c04383cf001634040aa815703fe006413f802700f22d9c00d8007010e005c53b83cf0056013c1cd80e08017002c00fc007007e021a005c0070046021c1e7807103fe000474c8019003e002c00680118076001c01680a10586219c0898868801b001c46a88d10cf22014469870f0aee0b0c3058089031e13ac2738033015a014a005c007004602a421a83b50a4600b401d80a51bbe2d6a001c31d005e00c4001800d000e008c01f80710002002c008802d057e0ed423585231bc202a4632812c8023001c01f8023001601c409f8011028a0c440168007033a3342008c007001601c4008820c8017002c00d40118732006a006c02f000e00941ee8071020500260cf8ad2800700c418e802f1aba000c0048007004201c43da8c1b03be08340a980df02710026017831d0062000c6ae800907ba2d146bf4009805e0c740188003001201c400380230f6a003415f857308d6288c5f280348007000c0f78007000600246ae802100e207fc0ea81eb02a62d8c09e8deb077a00445f4820c8023001c0068023057e11ac01a8de1153e0ed405480a105f6004442d4003800601c429b80288007001c01b8d5d007e000c13280390242050c0aa810100e20654517820d005a00ec00382c5007a02a4050886708ce21a201ec0071bc2330201dc007020e057201cc00304ca35741db8b4504fe001c05b80548007001c01b8d5d00060edc5a281dd18420152001c0210242049c0998003010900de593800700123574010815303322ae45f08deb19e62d1401183b7024a000c03f830d006e002c2d0800d041a0c7a01bcd5d02a600840048ab917c206645a283b7024a000c69e807a801300240a440319ce2001c48f402f863a00bc18e8005012d00be00380051072001c002806a805b001c48e898e805734040ab8155004a) (ReplayFast.packedGroup 0 0xa200740008007010d00060878003063a00140008097000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23205 : (runProg 6 (evenMask 217) (s23205,get4 s23205 0) p23205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h54 h55 h61 h74 h75 h85 h89 h104 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u40 := (R u104 Z2030 104)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u104 Z2474 104) 112)
  have u110 := (R u112 (R u104 Z2478 104) 112)
  have u108 := (R u112 (R u104 Z2481 104) 112)
  have u128 := (R u112 (R u104 Z2484 104) 112)
  have u80 := (R u112 (R u104 Z2485 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s23205 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7179 u74 74) u75 75),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u89 Z1399 89),(R u54 Z2748 54),Z6029⟩,⟨⟨Z350,(R Z7299 u75 75),Z350,Z350⟩,(R u113 (R u65 Z1695 65) 113),Z3052,Z6780⟩,⟨⟨(R (R (R Z773 u75 75) u80 80) u111 111),Z7446,(R (R (R Z773 u75 75) u80 80) u111 111),(R (R (R Z773 u75 75) u80 80) u111 111)⟩,(R u54 Z1943 54),Z3458,(R (R Z6916 u61 61) u74 74)⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z7734,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,(R (R (R Z2240 u75 75) u108 108) u111 111),Z3794,(R Z7050 u74 74)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7201 u61 61) u74 74),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1474 21),(R u55 (R u54 Z2841 54) 55),Z6421⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R Z7323 u75 75),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,(R (R Z1786 u33 33) u51 51),Z3151,Z6841⟩,⟨⟨(R Z931 u81 81),Z7477,(R Z931 u81 81),(R Z931 u81 81)⟩,(R (R Z2029 u111 111) u119 119),Z3519,Z6938⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),(R Z7758 u61 61),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,(R u48 Z2360 48),Z3854,Z7072⟩⟩,⟨⟨⟨Z192,(R (R Z7226 u61 61) u74 74),Z192,Z192⟩,(R u96 Z1548 96),Z2988,(R Z6730 u61 61)⟩,⟨⟨(R (R (R Z612 u74 74) u75 75) u80 80),(R Z7364 u75 75),(R (R (R Z612 u74 74) u75 75) u80 80),(R (R (R Z612 u74 74) u75 75) u80 80)⟩,Z1826,(R Z3234 u61 61),Z6863⟩,⟨⟨(R Z988 u81 81),Z7529,(R Z988 u81 81),(R Z988 u81 81)⟩,Z2095,Z3635,Z6964⟩,⟨⟨(R u96 Z1232 96),Z7800,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u113 Z2516 113),Z4816,Z7100⟩⟩,⟨⟨⟨Z293,(R Z7270 u74 74),Z293,Z293⟩,(R u96 Z1602 96),Z3015,(R Z6754 u74 74)⟩,⟨⟨(R Z667 u73 73),(R (R Z7397 u61 61) u75 75),(R Z667 u73 73),(R Z667 u73 73)⟩,Z1871,Z3339,Z6894⟩,⟨⟨Z1024,Z7594,Z1024,Z1024⟩,Z2162,Z3713,(R Z7015 u61 61)⟩,⟨⟨Z1307,(R Z7842 u61 61),Z1307,Z1307⟩,Z2628,Z5332,Z7149⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7185 u74 74) u75 75),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1424 32),(R u54 (R (R Z2756 u50 50) u53 53) 54),Z6293⟩,⟨⟨Z354,(R Z7305 u75 75),Z354,Z354⟩,Z1712,Z3080,Z6787⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7452 u61 61),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u104 Z1963 104),Z3489,(R Z6922 u75 75)⟩,⟨⟨(R u21 Z1101 21),(R Z7740 u61 61),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2295,Z3813,(R Z7054 u75 75)⟩⟩,⟨⟨⟨Z141,(R Z7207 u74 74),Z141,Z141⟩,(R u89 Z1504 89),(R u49 Z2901 49),Z6533⟩,⟨⟨(R u9 (R u1 Z421 1) 9),(R Z7329 u75 75),(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z3156 u121 121),(R Z6847 u61 61)⟩,⟨⟨Z936,(R Z7488 u61 61),Z936,Z936⟩,(R u112 (R u104 Z2065 104) 112),Z3566,Z6944⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z7770,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,(R u48 Z2405 48),Z3868,Z7079⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7251 u74 74),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1558 96),Z2992,Z6738⟩,⟨⟨(R u9 Z619 9),(R Z7371 u75 75),(R u9 Z619 9),(R u9 Z619 9)⟩,(R Z1840 u40 40),(R (R (R Z3262 u111 111) u119 119) u128 128),Z6871⟩,⟨⟨Z999,Z7536,Z999,Z999⟩,(R Z2104 u33 33),Z3644,Z6993⟩,⟨⟨(R u96 Z1241 96),(R Z7807 u61 61),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u113 Z2552 113),Z4969,Z7129⟩⟩,⟨⟨⟨Z297,(R Z7276 u74 74),Z297,Z297⟩,(R u96 Z1606 96),(R Z3023 u51 51),(R Z6761 u74 74)⟩,⟨⟨Z676,Z7404,Z676,Z676⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3359,(R Z6900 u61 61)⟩,⟨⟨Z1029,Z7599,Z1029,Z1029⟩,(R (R (R Z2188 u74 74) u108 108) u110 110),Z3756,(R Z7026 u61 61)⟩,⟨(R u89 Z1337 89),(R (R Z2649 u50 50) u51 51),Z5484,Z7156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z7189 u74 74),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 Z1445 96),(R u55 Z2796 55),Z6343⟩,⟨⟨Z382,(R Z7311 u75 75),Z382,Z382⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z3101 u108 108) u128 128),Z6796⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z7459,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,Z1990,Z3498,(R Z6926 u75 75)⟩,⟨⟨(R u54 Z1114 54),Z7746,(R u54 Z1114 54),(R u54 Z1114 54)⟩,(R Z2318 u61 61),Z3821,(R Z7060 u75 75)⟩⟩,⟨⟨⟨Z161,(R (R Z7214 u61 61) u74 74),Z161,Z161⟩,(R u32 Z1520 32),Z2952,(R Z6714 u74 74)⟩,⟨⟨(R u9 Z466 9),(R Z7354 u75 75),(R u9 Z466 9),(R u9 Z466 9)⟩,Z1813,(R Z3181 u61 61),Z6853⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z7494,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u112 (R u104 Z2073 104) 112),Z3613,Z6950⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R Z7781 u61 61),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,(R u48 Z2467 48),Z3876,Z7085⟩⟩,⟨⟨⟨Z247,(R Z7257 u74 74),Z247,Z247⟩,(R u32 Z1574 32),(R Z2997 u121 121),Z6742⟩,⟨⟨(R u9 Z630 9),(R Z7377 u75 75),(R u9 Z630 9),(R u9 Z630 9)⟩,(R u104 Z1850 104),(R u48 (R u32 Z3284 32) 48),(R Z6884 u74 74)⟩,⟨⟨Z1009,Z7554,Z1009,Z1009⟩,(R (R Z2135 u73 73) u121 121),Z3656,(R Z7000 u61 61)⟩,⟨⟨(R u96 Z1247 96),Z7820,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R Z2574 u118 118),Z5030,(R Z7136 u61 61)⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R (R Z7282 u61 61) u74 74),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,(R u32 Z1642 32),Z3042,(R Z6766 u75 75)⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z7413,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,Z1920,Z3384,(R Z6904 u74 74)⟩,⟨⟨Z1036,Z7615,Z1036,Z1036⟩,Z2203,Z3764,(R Z7038 u74 74)⟩,⟨(R Z1359 u74 74),Z2675,Z5564,(R Z7162 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),(R Z7195 u74 74),(R Z87 u74 74),(R Z87 u74 74)⟩,(R u96 Z1452 96),(R u55 (R (R Z2809 u51 51) u53 53) 55),Z6375⟩,⟨⟨(R u104 Z389 104),(R Z7317 u75 75),(R u104 Z389 104),(R u104 Z389 104)⟩,Z1762,Z3141,Z6811⟩,⟨⟨Z920,Z7471,Z920,Z920⟩,(R u104 Z2004 104),Z3506,Z6932⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z7752,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,Z2341,Z3830,(R Z7066 u75 75)⟩⟩,⟨⟨⟨Z188,(R Z7220 u74 74),Z188,Z188⟩,(R u32 Z1532 32),(R Z2967 u50 50),Z6722⟩,⟨⟨(R u9 Z516 9),(R Z7360 u75 75),(R u9 Z516 9),(R u9 Z516 9)⟩,Z1818,(R (R (R Z3210 u110 110) u118 118) u128 128),Z6857⟩,⟨⟨(R Z983 u81 81),Z7522,(R Z983 u81 81),(R Z983 u81 81)⟩,Z2084,Z3619,(R Z6958 u61 61)⟩,⟨⟨(R u32 Z1206 32),Z7794,(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u113 Z2507 113),Z4684,Z7093⟩⟩,⟨⟨⟨Z283,(R (R Z7264 u61 61) u74 74),Z283,Z283⟩,(R u32 Z1582 32),Z3005,(R (R Z6748 u74 74) u75 75)⟩,⟨⟨Z654,(R Z7386 u75 75),Z654,Z654⟩,(R u104 Z1857 104),Z3326,Z6888⟩,⟨⟨Z1018,Z7588,Z1018,Z1018⟩,Z2146,Z3668,Z7006⟩,⟨⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R Z7831 u61 61),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,(R u113 Z2615 113),Z5208,Z7143⟩⟩,⟨⟨⟨Z344,(R Z7293 u75 75),Z344,Z344⟩,(R u96 Z1648 96),(R Z3047 u121 121),(R Z6772 u75 75)⟩,⟨⟨Z724,Z7420,Z724,Z724⟩,(R u54 Z1930 54),Z3395,(R Z6910 u74 74)⟩,⟨⟨Z1041,Z7630,Z1041,Z1041⟩,Z2212,Z3771,(R Z7044 u74 74)⟩,⟨Z1380,Z2679,Z5824,(R (R Z7173 u74 74) u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7180 u74 74) u75 75),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u89 Z1401 89),(R u54 Z2750 54),Z6045⟩,⟨⟨Z351,(R Z7300 u75 75),Z351,Z351⟩,(R u113 (R u65 Z1701 65) 113),Z3054,Z6783⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z7447,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R u104 Z1951 104),Z3465,(R Z6917 u75 75)⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z7735,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,(R (R Z2241 u75 75) u111 111),Z3799,(R Z7051 u74 74)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7202 u74 74),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1489 u25 25) u61 61),(R u55 (R u54 Z2844 54) 55),Z6423⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R Z7324 u75 75),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,(R (R Z1787 u3 3) u33 33),(R Z3152 u121 121),Z6842⟩,⟨⟨(R Z932 u81 81),(R Z7478 u61 61),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u112 (R u104 Z2058 104) 112),Z3521,Z6939⟩,⟨⟨(R u21 Z1160 21),(R Z7767 u61 61),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u48 Z2361 48),Z3855,Z7073⟩⟩,⟨⟨⟨Z193,(R Z7248 u74 74),Z193,Z193⟩,(R u96 Z1549 96),Z2989,(R Z6731 u74 74)⟩,⟨⟨(R (R (R (R Z614 u74 74) u75 75) u80 80) u108 108),(R Z7368 u75 75),(R (R (R (R Z614 u74 74) u75 75) u80 80) u108 108),(R (R (R (R Z614 u74 74) u75 75) u80 80) u108 108)⟩,Z1828,Z3250,Z6866⟩,⟨⟨Z989,(R Z7530 u61 61),Z989,Z989⟩,(R u9 Z2096 9),Z3639,Z6969⟩,⟨⟨(R u96 Z1235 96),Z7801,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R (R u113 (R Z2521 u81 81) 113) u121 121),Z4818,Z7105⟩⟩,⟨⟨⟨Z294,(R (R Z7271 u61 61) u74 74),Z294,Z294⟩,(R u96 Z1603 96),Z3018,(R Z6755 u74 74)⟩,⟨⟨(R Z669 u73 73),Z7398,(R Z669 u73 73),(R Z669 u73 73)⟩,Z1873,Z3351,Z6895⟩,⟨⟨Z1025,Z7595,Z1025,Z1025⟩,Z2170,Z3715,Z7016⟩,⟨⟨Z1327,(R Z7852 u61 61),Z1327,Z1327⟩,Z2645,Z5426,(R Z7151 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R (R Z7186 u74 74) u75 75),(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,(R u32 Z1431 32),(R u54 (R (R Z2757 u50 50) u53 53) 54),Z6309⟩,⟨⟨(R Z378 u40 40),(R (R Z7306 u61 61) u75 75),(R Z378 u40 40),(R Z378 u40 40)⟩,(R (R Z1733 u33 33) u50 50),Z3093,Z6790⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7454,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R Z1975 u110 110) u118 118),Z3491,(R Z6923 u75 75)⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z7741,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,Z2300,Z3816,(R Z7055 u75 75)⟩⟩,⟨⟨⟨Z158,(R Z7208 u74 74),Z158,Z158⟩,(R u89 Z1505 89),(R u49 Z2907 49),Z6535⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R Z7330 u75 75),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,Z1796,(R Z3157 u121 121),Z6848⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z7491,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R u112 (R u104 Z2067 104) 112),Z3589,(R Z6945 u61 61)⟩,⟨⟨(R u55 Z1167 55),Z7773,(R u55 Z1167 55),(R u55 Z1167 55)⟩,(R u48 Z2408 48),Z3873,Z7080⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z7254 u74 74),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1559 96),(R Z2993 u121 121),Z6739⟩,⟨⟨Z622,(R Z7374 u75 75),Z622,Z622⟩,(R u104 Z1845 104),(R u48 (R u32 Z3274 32) 48),Z6881⟩,⟨⟨Z1002,Z7537,Z1002,Z1002⟩,Z2110,Z3645,Z6994⟩,⟨⟨(R u96 Z1242 96),Z7815,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u113 Z2556 113),Z4971,Z7130⟩⟩,⟨⟨⟨Z298,(R (R Z7277 u61 61) u74 74),Z298,Z298⟩,(R u96 Z1607 96),(R Z3025 u51 51),(R (R Z6763 u61 61) u74 74)⟩,⟨⟨Z679,Z7405,Z679,Z679⟩,Z1900,Z3375,(R (R Z6901 u74 74) u75 75)⟩,⟨⟨Z1030,Z7603,Z1030,Z1030⟩,Z2189,Z3760,(R Z7035 u61 61)⟩,⟨(R u89 Z1338 89),(R (R Z2650 u50 50) u51 51),Z5495,(R Z7157 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z7192 u74 74),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1446 96),(R u55 Z2797 55),Z6349⟩,⟨⟨(R u104 Z383 104),(R Z7312 u75 75),(R u104 Z383 104),(R u104 Z383 104)⟩,Z1759,(R (R Z3103 u108 108) u128 128),(R Z6805 u61 61)⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7460 u61 61),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u55 Z1991 55),Z3500,(R Z6929 u75 75)⟩,⟨⟨Z1133,(R Z7747 u61 61),Z1133,Z1133⟩,Z2338,Z3823,(R Z7061 u75 75)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z7217 u74 74),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R u32 Z1521 32),Z2953,(R Z6715 u75 75)⟩,⟨⟨(R u9 Z469 9),(R Z7355 u75 75),(R u9 Z469 9),(R u9 Z469 9)⟩,Z1814,Z3191,Z6854⟩,⟨⟨Z967,Z7495,Z967,Z967⟩,(R u112 (R u104 Z2074 104) 112),Z3614,Z6952⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z7784,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,(R u48 (R Z2471 u40 40) 48),Z3878,Z7086⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R Z7258 u74 74),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,(R u32 Z1575 32),Z2999,Z6745⟩,⟨⟨(R u9 Z631 9),(R Z7380 u75 75),(R u9 Z631 9),(R u9 Z631 9)⟩,(R u104 Z1851 104),Z3318,(R Z6885 u75 75)⟩,⟨⟨Z1014,(R Z7556 u61 61),Z1014,Z1014⟩,Z2136,Z3661,Z7001⟩,⟨⟨Z1250,Z7821,Z1250,Z1250⟩,(R u113 Z2603 113),Z5088,Z7138⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z7290 u74 74),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R u96 Z1643 96),Z3044,(R Z6769 u75 75)⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z7414,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,Z1922,Z3385,(R Z6907 u74 74)⟩,⟨⟨Z1038,Z7616,Z1038,Z1038⟩,Z2204,Z3765,(R Z7039 u74 74)⟩,⟨Z1360,Z2676,Z5565,Z7170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z7196 u74 74),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 Z1457 96),(R u55 (R (R Z2810 u51 51) u53 53) 55),Z6377⟩,⟨⟨Z391,(R Z7318 u75 75),Z391,Z391⟩,Z1763,Z3145,Z6816⟩,⟨⟨Z923,Z7472,Z923,Z923⟩,(R u104 Z2007 104),Z3510,Z6933⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R Z7753 u61 61),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,(R (R Z2342 u110 110) u111 111),Z3842,(R (R Z7067 u61 61) u75 75)⟩⟩,⟨⟨⟨Z189,(R Z7221 u74 74),Z189,Z189⟩,(R u32 Z1535 32),(R Z2968 u50 50),Z6724⟩,⟨⟨(R u9 Z525 9),(R (R Z7361 u61 61) u75 75),(R u9 Z525 9),(R u9 Z525 9)⟩,Z1820,Z3211,Z6860⟩,⟨⟨(R Z984 u81 81),Z7524,(R Z984 u81 81),(R Z984 u81 81)⟩,Z2086,Z3620,Z6961⟩,⟨⟨(R u32 Z1209 32),(R Z7795 u61 61),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u113 Z2509 113),Z4737,(R Z7094 u61 61)⟩⟩,⟨⟨⟨Z287,(R Z7265 u74 74),Z287,Z287⟩,(R u96 Z1599 96),Z3006,(R Z6749 u74 74)⟩,⟨⟨Z660,(R (R Z7387 u61 61) u75 75),Z660,Z660⟩,Z1860,Z3328,Z6891⟩,⟨⟨Z1019,Z7589,Z1019,Z1019⟩,Z2153,Z3670,Z7007⟩,⟨⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z7832 u61 61),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,(R u113 Z2616 113),Z5227,(R Z7144 u61 61)⟩⟩,⟨⟨⟨Z347,(R Z7294 u75 75),Z347,Z347⟩,(R u96 Z1649 96),(R Z3048 u121 121),(R Z6773 u75 75)⟩,⟨⟨Z735,Z7421,Z735,Z735⟩,Z1931,Z3397,(R Z6911 u74 74)⟩,⟨⟨(R u21 Z1044 21),(R Z7631 u61 61),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2229,Z3773,(R Z7045 u74 74)⟩,⟨(R u89 Z1388 89),Z2680,Z5869,(R (R Z7174 u74 74) u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7181 u74 74) u75 75),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1411 u75 75),(R u54 Z2754 54),Z6061⟩,⟨⟨Z352,(R Z7301 u75 75),Z352,Z352⟩,(R u113 (R u65 Z1704 65) 113),Z3060,Z6784⟩,⟨⟨(R (R (R Z775 u75 75) u80 80) u111 111),Z7450,(R (R (R Z775 u75 75) u80 80) u111 111),(R (R (R Z775 u75 75) u80 80) u111 111)⟩,(R u104 Z1954 104),Z3467,(R Z6918 u75 75)⟩,⟨⟨Z1095,Z7738,Z1095,Z1095⟩,(R u48 Z2259 48),Z3800,(R (R Z7052 u61 61) u74 74)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7205 u74 74),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u89 Z1498 89),(R (R (R Z2888 u118 118) u119 119) u128 128),Z6441⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R Z7325 u75 75),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z3153 u121 121),Z6845⟩,⟨⟨(R Z933 u81 81),Z7486,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u112 (R u104 Z2061 104) 112),Z3524,Z6940⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),(R Z7768 u61 61),(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,(R u48 Z2362 48),Z3861,Z7075⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7249 u74 74),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1556 96),Z2990,(R Z6732 u75 75)⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u108 108),(R (R Z7369 u61 61) u75 75),(R (R (R Z616 u75 75) u80 80) u108 108),(R (R (R Z616 u75 75) u80 80) u108 108)⟩,Z1834,(R (R (R Z3258 u111 111) u119 119) u128 128),Z6867⟩,⟨⟨Z992,Z7532,Z992,Z992⟩,(R u9 Z2099 9),Z3641,(R Z6970 u61 61)⟩,⟨⟨(R u96 Z1236 96),Z7805,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u113 Z2550 113),Z4938,(R Z7106 u61 61)⟩⟩,⟨⟨⟨Z295,(R Z7272 u74 74),Z295,Z295⟩,(R u96 Z1604 96),(R Z3020 u51 51),(R Z6757 u74 74)⟩,⟨⟨(R Z670 u73 73),Z7401,(R Z670 u73 73),(R Z670 u73 73)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3352,Z6898⟩,⟨⟨Z1027,(R Z7596 u61 61),Z1027,Z1027⟩,(R (R (R Z2184 u74 74) u108 108) u110 110),Z3724,Z7019⟩,⟨(R Z1328 u25 25),Z2647,Z5477,Z7152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R (R Z7187 u61 61) u74 74) u75 75),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u96 Z1440 96),(R u54 (R (R Z2759 u50 50) u53 53) 54),Z6311⟩,⟨⟨(R Z379 u40 40),(R Z7307 u75 75),(R Z379 u40 40),(R Z379 u40 40)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z3099 u108 108) u128 128),Z6791⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7455,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1977,Z3495,(R Z6924 u75 75)⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z7742,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,Z2306,Z3817,(R Z7058 u75 75)⟩⟩,⟨⟨⟨Z159,(R Z7209 u74 74),Z159,Z159⟩,(R u89 Z1511 89),Z2946,Z6541⟩,⟨⟨(R u9 Z460 9),(R (R Z7331 u61 61) u75 75),(R u9 Z460 9),(R u9 Z460 9)⟩,Z1799,Z3158,Z6849⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z7492,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u112 (R u104 Z2070 104) 112),Z3593,Z6946⟩,⟨⟨Z1180,Z7774,Z1180,Z1180⟩,(R u48 Z2409 48),Z3874,(R Z7081 u61 61)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7255 u74 74),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1560 96),(R Z2994 u121 121),Z6740⟩,⟨⟨(R u9 Z624 9),(R Z7375 u75 75),(R u9 Z624 9),(R u9 Z624 9)⟩,Z1847,(R u48 (R u32 Z3280 32) 48),(R Z6882 u61 61)⟩,⟨⟨Z1004,(R Z7538 u61 61),Z1004,Z1004⟩,(R (R Z2133 u73 73) u121 121),Z3649,Z6995⟩,⟨⟨(R u96 Z1244 96),(R Z7816 u61 61),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u113 Z2557 113),Z5012,Z7131⟩⟩,⟨⟨⟨Z299,(R Z7280 u74 74),Z299,Z299⟩,(R u96 Z1608 96),Z3034,(R Z6764 u75 75)⟩,⟨⟨Z694,Z7409,Z694,Z694⟩,Z1918,Z3378,(R Z6902 u74 74)⟩,⟨⟨Z1031,(R Z7611 u61 61),Z1031,Z1031⟩,Z2192,Z3761,(R Z7036 u61 61)⟩,⟨(R u89 Z1340 89),(R (R Z2651 u50 50) u51 51),Z5562,Z7160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z7193 u74 74),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1450 96),(R u55 Z2807 55),Z6351⟩,⟨⟨Z385,(R Z7313 u75 75),Z385,Z385⟩,Z1760,(R (R Z3104 u108 108) u128 128),Z6808⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7461,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u55 Z1993 55),Z3501,(R Z6930 u75 75)⟩,⟨⟨Z1138,Z7748,Z1138,Z1138⟩,Z2339,Z3824,(R Z7062 u75 75)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z7218 u74 74),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u32 Z1522 32),Z2956,Z6716⟩,⟨⟨Z475,(R Z7356 u75 75),Z475,Z475⟩,Z1815,(R (R (R Z3205 u110 110) u118 118) u128 128),(R Z6855 u61 61)⟩,⟨⟨Z970,Z7499,Z970,Z970⟩,(R u112 (R u104 Z2076 104) 112),Z3615,Z6953⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z7785,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z3881,Z7088⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z7262 u74 74),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u32 Z1578 32),Z3002,Z6746⟩,⟨⟨(R u9 Z637 9),(R Z7381 u75 75),(R u9 Z637 9),(R u9 Z637 9)⟩,Z1854,Z3320,Z6886⟩,⟨⟨Z1016,(R Z7565 u61 61),Z1016,Z1016⟩,Z2144,Z3663,Z7002⟩,⟨⟨(R u89 Z1281 89),(R Z7822 u61 61),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u113 Z2604 113),Z5093,Z7139⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z7291 u61 61) u74 74),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u96 Z1644 96),Z3045,(R Z6770 u75 75)⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z7416,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,Z1923,Z3388,(R Z6908 u74 74)⟩,⟨⟨Z1039,(R Z7617 u61 61),Z1039,Z1039⟩,Z2205,Z3767,(R Z7040 u74 74)⟩,⟨Z1369,Z2677,Z5726,(R Z7171 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z7199 u74 74),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1458 96),(R u55 (R (R Z2813 u51 51) u53 53) 55),Z6389⟩,⟨⟨(R u104 Z392 104),(R (R Z7319 u61 61) u75 75),(R u104 Z392 104),(R u104 Z392 104)⟩,Z1765,Z3146,Z6839⟩,⟨⟨Z924,(R Z7473 u61 61),Z924,Z924⟩,(R u104 Z2010 104),Z3515,Z6936⟩,⟨⟨(R Z1147 u118 118),Z7756,(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R (R Z2345 u110 110) u111 111),Z3847,Z7068⟩⟩,⟨⟨⟨Z190,(R Z7224 u74 74),Z190,Z190⟩,(R u96 Z1546 96),(R Z2970 u50 50),Z6725⟩,⟨⟨Z567,(R Z7362 u75 75),Z567,Z567⟩,Z1821,(R u55 Z3228 55),Z6861⟩,⟨⟨(R Z985 u81 81),Z7525,(R Z985 u81 81),(R Z985 u81 81)⟩,(R u9 Z2090 9),Z3632,Z6962⟩,⟨⟨(R u32 Z1221 32),(R Z7796 u61 61),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u113 Z2511 113),Z4745,Z7097⟩⟩,⟨⟨⟨Z291,(R Z7266 u74 74),Z291,Z291⟩,(R u96 Z1600 96),Z3011,(R Z6750 u74 74)⟩,⟨⟨(R Z665 u73 73),(R Z7395 u75 75),(R Z665 u73 73),(R Z665 u73 73)⟩,(R u104 Z1863 104),Z3335,Z6892⟩,⟨⟨Z1021,Z7590,Z1021,Z1021⟩,Z2156,Z3704,(R Z7008 u61 61)⟩,⟨⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z7840,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,(R u113 Z2617 113),Z5313,Z7145⟩⟩,⟨⟨⟨Z348,(R Z7297 u75 75),Z348,Z348⟩,(R u96 Z1652 96),(R Z3049 u121 121),(R Z6777 u75 75)⟩,⟨⟨Z747,(R Z7422 u61 61),Z747,Z747⟩,(R u54 Z1932 54),Z3434,(R Z6914 u74 74)⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R Z7632 u61 61),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,(R (R (R Z2237 u75 75) u108 108) u111 111),Z3774,(R Z7046 u74 74)⟩,⟨(R u89 Z1390 89),(R u113 Z2724 113),Z5977,(R (R Z7175 u74 74) u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7182 u74 74) u75 75),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u32 Z1418 32),(R u54 (R (R Z2755 u50 50) u53 53) 54),(R Z6177 u74 74)⟩,⟨⟨Z353,(R Z7304 u75 75),Z353,Z353⟩,(R u113 (R u65 Z1705 65) 113),Z3061,Z6786⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7451,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1957,Z3488,(R Z6919 u75 75)⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z7739,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,(R u48 Z2260 48),Z3810,(R Z7053 u75 75)⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z7206 u74 74),(R Z139 u75 75),(R Z139 u75 75)⟩,(R u89 Z1499 89),(R u49 Z2895 49),Z6443⟩,⟨⟨(R u9 (R u1 Z417 1) 9),(R Z7326 u75 75),(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z3154 u121 121),Z6846⟩,⟨⟨(R Z934 u81 81),(R Z7487 u61 61),(R Z934 u81 81),(R Z934 u81 81)⟩,(R u112 (R u104 Z2064 104) 112),Z3525,Z6943⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),Z7769,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,(R u48 Z2364 48),Z3866,Z7076⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7250 u74 74),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1557 96),Z2991,Z6734⟩,⟨⟨Z618,(R Z7370 u75 75),Z618,Z618⟩,Z1838,(R (R (R Z3261 u111 111) u119 119) u128 128),(R Z6868 u61 61)⟩,⟨⟨Z993,Z7533,Z993,Z993⟩,(R u9 Z2102 9),Z3642,Z6992⟩,⟨⟨(R u96 Z1238 96),Z7806,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u113 Z2551 113),Z4946,Z7128⟩⟩,⟨⟨⟨Z296,(R Z7275 u74 74),Z296,Z296⟩,(R u96 Z1605 96),(R Z3021 u51 51),(R Z6758 u74 74)⟩,⟨⟨Z671,Z7402,Z671,Z671⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3357,Z6899⟩,⟨⟨Z1028,Z7598,Z1028,Z1028⟩,(R (R (R Z2185 u74 74) u108 108) u110 110),Z3741,Z7020⟩,⟨(R u89 Z1335 89),Z2648,Z5482,Z7155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z7188 u74 74),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 Z1444 96),(R u55 Z2795 55),Z6341⟩,⟨⟨Z380,(R Z7310 u75 75),Z380,Z380⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z3100 u128 128),(R Z6792 u61 61)⟩,⟨⟨Z883,Z7458,Z883,Z883⟩,(R u55 Z1989 55),Z3496,(R Z6925 u75 75)⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z7745,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,Z2313,Z3820,(R Z7059 u75 75)⟩⟩,⟨⟨⟨Z160,(R Z7213 u74 74),Z160,Z160⟩,(R Z1516 u85 85),Z2950,Z6543⟩,⟨⟨(R u9 Z463 9),(R Z7353 u75 75),(R u9 Z463 9),(R u9 Z463 9)⟩,Z1812,(R u54 Z3176 54),Z6850⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z7493,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u112 (R u104 Z2071 104) 112),Z3595,Z6949⟩,⟨⟨Z1191,Z7776,Z1191,Z1191⟩,(R u48 Z2411 48),Z3875,Z7082⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7256 u61 61) u74 74),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1561 96),(R Z2996 u121 121),Z6741⟩,⟨⟨Z628,(R (R Z7376 u61 61) u75 75),Z628,Z628⟩,Z1848,(R u48 (R u32 Z3283 32) 48),(R Z6883 u61 61)⟩,⟨⟨Z1005,Z7546,Z1005,Z1005⟩,(R (R Z2134 u73 73) u121 121),Z3651,Z6999⟩,⟨⟨(R u96 Z1245 96),(R Z7817 u61 61),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u113 Z2558 113),Z5015,Z7135⟩⟩,⟨⟨⟨Z300,(R Z7281 u74 74),Z300,Z300⟩,Z1624,Z3035,(R Z6765 u75 75)⟩,⟨⟨Z705,(R Z7410 u61 61),Z705,Z705⟩,Z1919,Z3380,(R Z6903 u74 74)⟩,⟨⟨Z1034,Z7612,Z1034,Z1034⟩,Z2201,Z3763,(R (R Z7037 u74 74) u75 75)⟩,⟨(R u89 Z1342 89),(R (R Z2652 u50 50) u51 51),Z5563,Z7161⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z7194 u74 74),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1451 96),(R u55 (R (R Z2808 u51 51) u53 53) 55),Z6373⟩,⟨⟨(R u104 Z386 104),(R Z7314 u75 75),(R u104 Z386 104),(R u104 Z386 104)⟩,Z1761,Z3140,Z6809⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7468,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R u55 Z1996 55),Z3505,(R (R Z6931 u61 61) u75 75)⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z7751,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,Z2340,Z3825,(R Z7065 u75 75)⟩⟩,⟨⟨⟨Z173,(R Z7219 u74 74),Z173,Z173⟩,(R u32 Z1523 32),Z2959,Z6717⟩,⟨⟨(R u9 Z513 9),(R Z7359 u75 75),(R u9 Z513 9),(R u9 Z513 9)⟩,Z1817,(R (R (R Z3208 u110 110) u118 118) u128 128),Z6856⟩,⟨⟨Z971,(R Z7500 u61 61),Z971,Z971⟩,Z2083,Z3616,Z6956⟩,⟨⟨(R (R Z1200 u85 85) u119 119),(R Z7786 u61 61),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,(R u113 Z2506 113),Z3884,Z7089⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z7263 u74 74),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u32 Z1579 32),Z3003,(R Z6747 u61 61)⟩,⟨⟨Z648,(R (R Z7382 u61 61) u75 75),Z648,Z648⟩,(R u104 Z1856 104),Z3322,Z6887⟩,⟨⟨Z1017,(R Z7566 u61 61),Z1017,Z1017⟩,Z2145,Z3665,Z7003⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z7830,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,(R u113 Z2605 113),Z5107,Z7142⟩⟩,⟨⟨⟨Z333,(R (R Z7292 u61 61) u74 74),Z333,Z333⟩,(R u96 Z1645 96),(R Z3046 u121 121),(R Z6771 u75 75)⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z7417,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,Z1924,Z3390,(R Z6909 u74 74)⟩,⟨⟨Z1040,(R Z7622 u61 61),Z1040,Z1040⟩,Z2209,Z3769,(R Z7043 u74 74)⟩,⟨Z1378,Z2678,Z5764,(R Z7172 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z7200 u74 74),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1466,Z2840,Z6391⟩,⟨⟨(R u104 Z398 104),(R Z7322 u75 75),(R u104 Z398 104),(R u104 Z398 104)⟩,Z1770,Z3147,Z6840⟩,⟨⟨(R Z930 u81 81),Z7476,(R Z930 u81 81),(R Z930 u81 81)⟩,Z2016,Z3517,Z6937⟩,⟨⟨Z1148,Z7757,Z1148,Z1148⟩,(R u48 Z2350 48),Z3852,Z7069⟩⟩,⟨⟨⟨Z191,(R Z7225 u74 74),Z191,Z191⟩,(R u96 Z1547 96),(R Z2971 u50 50),Z6729⟩,⟨⟨Z591,(R Z7363 u75 75),Z591,Z591⟩,Z1822,(R u55 Z3229 55),(R Z6862 u61 61)⟩,⟨⟨(R Z986 u81 81),Z7528,(R Z986 u81 81),(R Z986 u81 81)⟩,(R u9 Z2093 9),Z3633,Z6963⟩,⟨⟨(R u96 Z1229 96),Z7797,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u113 Z2513 113),Z4785,Z7098⟩⟩,⟨⟨⟨Z292,(R Z7269 u74 74),Z292,Z292⟩,(R u96 Z1601 96),Z3012,(R Z6751 u74 74)⟩,⟨⟨(R Z666 u73 73),(R (R Z7396 u61 61) u75 75),(R Z666 u73 73),(R Z666 u73 73)⟩,(R Z1868 u108 108),Z3337,Z6893⟩,⟨⟨Z1022,Z7591,Z1022,Z1022⟩,Z2159,Z3710,Z7013⟩,⟨⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z7841 u61 61),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,(R Z2626 u119 119),Z5330,Z7146⟩⟩,⟨⟨⟨Z349,(R Z7298 u75 75),Z349,Z349⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z3051 u121 121),(R (R Z6778 u61 61) u75 75)⟩,⟨⟨(R (R Z771 u75 75) u80 80),Z7444,(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,(R u54 Z1934 54),Z3456,(R Z6915 u74 74)⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z7733,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,(R (R (R Z2238 u75 75) u108 108) u111 111),Z3793,(R Z7047 u74 74)⟩,⟨(R u89 Z1397 89),(R (R (R Z2731 u85 85) u118 118) u119 119),Z5979,(R (R Z7178 u74 74) u75 75)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23205 ok23205)
