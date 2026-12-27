import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s20674 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 738678858970333196) (lf 1106053) (lf 1106053)) (node (lf 11879702695) (lf 1126034055449444372) (lf 11879702695) (lf 11879702695)) (lf 64327135043605) (lf 3318163)) (node (node (lf 112709673787531) (lf 1157540563290570778) (lf 112709673787531) (lf 112709673787531)) (node (lf 1414164371881811994) (lf 9002956948562189631514) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 9224371956382669815962) (lf 3539273)) (node (node (lf 13745439023113) (lf 7748380183268449107976) (lf 13745439023113) (lf 13745439023113)) (lf 125907840344261) (lf 136904835899593) (lf 1144026468625399884)) (node (node (lf 1026919682362613892) (lf 9002758783581515202574) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 6241755211) (lf 140204310192311) (lf 7896125297933001785398))) (node (node (node (lf 13355786375) (lf 747675606019481614) (lf 13355786375) (lf 13355786375)) (node (lf 11879702697) (lf 1107975676205760534) (lf 11879702697) (lf 11879702697)) (lf 65427317907479) (lf 3277079)) (node (node (lf 7527046286980976582788) (lf 1157552660737228868) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12685107381) (lf 9224471030620763357266) (lf 12685107381) (lf 12685107381)) (lf 14967070935) (lf 3473761)) (node (node (lf 981886983952621706) (lf 7305604284502109274124) (lf 981886983952621706) (lf 981886983952621706)) (lf 118211393167559) (lf 16174932143) (lf 9372026939125384740892)) (node (node (lf 57727112241161) (lf 9076707889463073259534) (lf 57727112241161) (lf 57727112241161)) (lf 44535523139655) (lf 136905775325369) (lf 9372026955618059157562))) (node (node (node (lf 110511187370119) (lf 1125988427059118094) (lf 110511187370119) (lf 110511187370119)) (node (lf 11363716799950966136852) (lf 1126008766681628694) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 5973385289) (lf 3309863)) (node (node (lf 7600842271574581174406) (lf 1157559260223012968) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 12819325103) (lf 1827025) (lf 3285391)) (node (node (lf 52231030431767) (lf 1044913185855012878) (lf 52231030431767) (lf 52231030431767)) (lf 114912455614661) (lf 8255332435) (lf 9297996775047603634216)) (node (node (lf 128104447385737) (lf 127550328324116) (lf 128104447385737) (lf 128104447385737)) (lf 5436465169) (lf 13946297033705831219258) (lf 9372026966613175435342))) (node (node (node (lf 10403029131) (lf 91262015512598) (lf 10403029131) (lf 10403029131)) (node (lf 16577388711) (lf 7748380193164053757978) (lf 16577388711) (lf 16577388711)) (lf 121510733439179) (lf 3473729)) (node (node (lf 188437) (lf 909801896485748744) (lf 188437) (lf 188437)) (lf 1515697) (lf 15638241477) (lf 3424633)) (node (node (lf 29140078370853) (lf 7231817309306648477710) (lf 29140078370853) (lf 29140078370853)) (lf 1663051) (lf 1135043461982748884) (lf 9372080988917983051816)) (node (node (lf 4094009381) (lf 945847186716147732) (lf 4094009381) (lf 4094009381)) (lf 1728595) (lf 69827243728991) (lf 141303619682337)))) (node (node (node (node (lf 1597575) (lf 1157532865769537548) (lf 1597575) (lf 1597575)) (node (lf 12819226767) (lf 882790193923571734) (lf 12819226767) (lf 12819226767)) (lf 134704738771155) (lf 3482023)) (node (node (lf 95118293082253) (lf 1157552658589745188) (lf 95118293082253) (lf 95118293082253)) (node (lf 1564859) (lf 9076843004048964386842) (lf 1564859) (lf 1564859)) (lf 14832853197) (lf 3260747)) (node (node (lf 118759605141657) (lf 9002956938666584981512) (lf 118759605141657) (lf 118759605141657)) (lf 117111747289221) (lf 1117024664621449384) (lf 9371765723749927010320)) (node (node (lf 161631833489447) (lf 8560172033800502018062) (lf 161631833489447) (lf 161631833489447)) (lf 100344237589254090412032012) (lf 136356019486902) (lf 9150548930943806783542))) (node (node (node (lf 891803995215036551) (lf 891790796242821134) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 11879686289) (lf 1098969576328445974) (lf 11879686289) (lf 11879686289)) (lf 135804250415303) (lf 3490073)) (node (node (lf 96216999387275) (lf 1157536168196784198) (lf 96216999387275) (lf 96216999387275)) (lf 12685058221) (lf 14967038159) (lf 3195235)) (node (node (lf 51131384569877) (lf 9224065668171392303116) (lf 51131384569877) (lf 51131384569877)) (lf 963883583378350274) (lf 16107815086) (lf 7896026205547059920926)) (node (node (lf 97318121824421) (lf 9224317870850037137422) (lf 97318121824421) (lf 97318121824421)) (lf 14027448523) (lf 9445854497302006923448) (lf 8855401035659521736776))) (node (node (node (lf 110512261111941) (lf 141298384551956) (lf 110512261111941) (lf 110512261111941)) (node (lf 12685058213) (lf 1044950569250865174) (lf 12685058213) (lf 12685058213)) (lf 14564384981) (lf 3522857)) (node (node (lf 44531361882121) (lf 630578715964833800) (lf 44531361882121) (lf 44531361882121)) (lf 12819292319) (lf 2105565) (lf 3506545)) (node (node (lf 999903581619609754) (lf 693632409685639182) (lf 999903581619609754) (lf 999903581619609754)) (lf 128107132035271) (lf 68727597867093) (lf 9371846801737359360040)) (node (node (lf 8560118005452542083208) (lf 738675003700232212) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7583965257) (lf 139654890217658) (lf 9372081013107238862932))) (node (node (node (lf 1171595) (lf 141300532297750) (lf 1171595) (lf 1171595)) (node (lf 8120639529) (lf 7748515301152875118618) (lf 8120639529) (lf 8120639529)) (lf 138003676356819) (lf 3195205)) (node (node (lf 679959) (lf 693629111150755848) (lf 679959) (lf 679959)) (lf 2105505) (lf 15369543845) (lf 3539321)) (node (node (lf 160532187676709) (lf 9002704740385986658318) (lf 160532187676709) (lf 160532187676709)) (lf 181425459019851) (lf 1135041811574325428) (lf 9371864818334892130348)) (node (node (lf 11879686285) (lf 1044942872669356052) (lf 11879686285) (lf 11879686285)) (lf 120410953392339) (lf 9445881521099733975230) (lf 88519813021704)))) (node (node (node (node (lf 11074084997) (lf 1157562552583929868) (lf 11074084997) (lf 11074084997)) (node (lf 3288719405) (lf 1044919782924828694) (lf 3288719405) (lf 3288719405)) (lf 990910679573217476) (lf 3178761)) (node (node (lf 112710479093893) (lf 1157533967026012198) (lf 112710479093893) (lf 112710479093893)) (node (lf 2056379) (lf 9224480007033692536858) (lf 2056379) (lf 2056379)) (lf 16980353237) (lf 3162451)) (node (node (lf 32437673631771) (lf 693631310173995020) (lf 32437673631771) (lf 32437673631771)) (lf 8412634141899923931268) (lf 8389533741) (lf 9371765728147973521432)) (node (node (lf 100067236446375) (lf 7453376396575170412558) (lf 100067236446375) (lf 100067236446375)) (lf 112713566560397) (lf 66528440393817) (lf 9372062982216054931510))) (node (node (node (lf 40134926016521) (lf 909815644944941070) (lf 40134926016521) (lf 40134926016521)) (node (lf 12550856885) (lf 909834881834975254) (lf 12550856885) (lf 12550856885)) (lf 135804653068487) (lf 3178789)) (node (node (lf 113811198713999) (lf 1157560357452955718) (lf 113811198713999) (lf 113811198713999)) (lf 4228341807) (lf 778329) (lf 3342691)) (node (node (lf 846764701413228684) (lf 78066802130958) (lf 846764701413228684) (lf 846764701413228684)) (lf 1646665) (lf 13577380161131920359472) (lf 9298122870339612098590)) (node (node (lf 97318121824393) (lf 9224480000436622770190) (lf 97318121824393) (lf 97318121824393)) (lf 13893198023) (lf 69827377979483) (lf 9372081006510169096264))) (node (node (node (lf 110512261243017) (lf 141301337702420) (lf 110512261243017) (lf 110512261243017)) (node (lf 1499191) (lf 1099005860212703254) (lf 1499191) (lf 1499191)) (lf 14564368585) (lf 3391797)) (node (node (lf 82209907429036952849055752) (lf 7453124191697502322696) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 516145) (lf 1777825) (lf 3277173)) (node (node (lf 270365) (lf 891790796242731022) (lf 270365) (lf 270365)) (lf 128107132035269) (lf 13724936103172250681428) (lf 8043744278822639026216)) (node (node (lf 11745468555) (lf 909811792090447892) (lf 11745468555) (lf 11745468555)) (lf 14027448521) (lf 2072701) (lf 9298239996915272777818))) (node (node (node (lf 1663115) (lf 141303619682326) (lf 1663115) (lf 1663115)) (node (lf 12416639129) (lf 9224254827052323602458) (lf 12416639129) (lf 12416639129)) (lf 120410684874907) (lf 3342661)) (node (node (lf 46731190542357) (lf 7231817306008113594376) (lf 46731190542357) (lf 46731190542357)) (lf 1663171) (lf 66528037642281) (lf 3277179)) (node (node (lf 99517145063557) (lf 7453223274187839537166) (lf 99517145063557) (lf 99517145063557)) (lf 981897982156300482) (lf 69827109511223) (lf 9372080992216517935150)) (node (node (lf 97318390243469) (lf 1044946171204288532) (lf 97318390243469) (lf 97318390243469)) (lf 119861130453186) (lf 1056881) (lf 1157533965012746248)))) (node (node (node (node (lf 13221798021) (lf 141296773808142) (lf 13221798021) (lf 13221798021)) (node (lf 3288670225) (lf 747687700647411734) (lf 3288670225) (lf 3288670225)) (lf 65426915254295) (lf 3440913)) (node (node (lf 7526974222789667537028) (lf 1157559255793827878) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8389107765) (lf 9224317900536851087428) (lf 8389107765) (lf 8389107765)) (lf 6376087631) (lf 3424597)) (node (node (lf 120409073901723) (lf 1125976880844013580) (lf 120409073901723) (lf 120409073901723)) (lf 47834058006599) (lf 200119438671916) (lf 7379454319987958022172)) (node (node (lf 1384489) (lf 9076689875064563744782) (lf 1384489) (lf 1384489)) (lf 990906280989769868) (lf 113643749955258445145505848) (lf 9371864826031473524794))) (node (node (node (lf 84122371432583) (lf 1098966829294845966) (lf 84122371432583) (lf 84122371432583)) (node (lf 1523894) (lf 909835981346619414) (lf 1523894) (lf 1523894)) (lf 1108004270019068102) (lf 3326245)) (node (node (lf 113811198828687) (lf 1157562556744679498) (lf 113811198828687) (lf 113811198828687)) (lf 4228243487) (lf 729169) (lf 3342697)) (node (node (lf 17044242358287) (lf 882783596853755918) (lf 17044242358287) (lf 17044242358287)) (lf 57729259986953) (lf 8255348851) (lf 8855256902879259574312)) (node (node (lf 128104447402121) (lf 107756703105044) (lf 128104447402121) (lf 128104447402121)) (lf 14966972615) (lf 69827243696219) (lf 9372026965513663807564))) (node (node (node (lf 7379454317793297612932) (lf 88521021014038) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416639143) (lf 7231862351899992031258) (lf 12416639143) (lf 12416639143)) (lf 67626072694859) (lf 3350935)) (node (node (lf 7674566190327676371080) (lf 9224011622776840503304) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 2105535) (lf 2900082) (lf 3252619)) (node (node (lf 1319069) (lf 1098956382188781582) (lf 1319069) (lf 1319069)) (lf 8560226109437932765320) (lf 136905641074869) (lf 9298140890235679752232)) (node (node (lf 12483657866) (lf 1107970178647539732) (lf 12483657866) (lf 12483657866)) (lf 16174948557) (lf 1153060609606975676) (lf 9372063014101892137072))) (node (node (node (lf 42334217707533) (lf 882790193923629082) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622837) (lf 9076689881661633511450) (lf 16711622837) (lf 16711622837)) (lf 8191345281055680184474) (lf 3293511)) (node (node (lf 30238650343447) (lf 9002704737087451774984) (lf 30238650343447) (lf 30238650343447)) (lf 178125984563269) (lf 1621357445551554600) (lf 3441021)) (node (node (lf 125906229502117) (lf 9224110705267177717774) (lf 125906229502117) (lf 125906229502117)) (lf 981897982089117834) (lf 13798732086666477846582) (lf 9372080995515052818484)) (node (node (lf 1360121175547961358) (lf 1108000964973576212) (lf 1360121175547961358) (lf 1360121175547961358)) (lf 64327135158293) (lf 2105585) (lf 1157503178955145228))))) (node (node (node (node (node (lf 1138821) (lf 1157515273583230988) (lf 1138821) (lf 1138821)) (node (lf 12819226791) (lf 1126035154961088532) (lf 12819226791) (lf 12819226791)) (lf 102762974726248130400632852) (lf 3350935)) (node (node (lf 95118293049483) (lf 1157552657918656538) (lf 95118293049483) (lf 95118293049483)) (node (lf 1548475) (lf 9076743924857162055706) (lf 1548475) (lf 1548475)) (lf 8389369941) (lf 3162443)) (node (node (lf 84628054252200188107210772) (lf 9002920909869565952008) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 125908377215173) (lf 128108474212521) (lf 1144046259834699888)) (node (node (lf 1026919682631049348) (lf 9076545759876487626766) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 5167996941) (lf 139654621749462) (lf 9371864823832450269238))) (node (node (node (lf 11208351879) (lf 747686058359308302) (lf 11208351879) (lf 11208351879)) (node (lf 11879702673) (lf 1125990074983677974) (lf 11879702673) (lf 11879702673)) (lf 65426780905495) (lf 3408153)) (node (node (lf 1171471) (lf 1157559257807093828) (lf 1171471) (lf 1171471)) (node (lf 12685107373) (lf 9224480037820018114642) (lf 12685107373) (lf 12685107373)) (lf 14967070927) (lf 3514795)) (node (node (lf 1286173) (lf 7748326142271943819276) (lf 1286173) (lf 1286173)) (lf 113812943986823) (lf 17114456239) (lf 9372080982320913285148)) (node (node (lf 57727112224777) (lf 9224281842053018107918) (lf 57727112224777) (lf 57727112224777)) (lf 52232104534087) (lf 136905641238713) (lf 9298276008120105762874))) (node (node (node (lf 110512261111943) (lf 10804707348) (lf 110512261111943) (lf 110512261111943)) (node (lf 93091568025198314593222676) (lf 945866977925742614) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 8120901717) (lf 3326247)) (node (node (lf 7600842271574514024582) (lf 1157562558757945448) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 12819325087) (lf 2105567) (lf 3441009)) (node (node (lf 86441664369572614550798350) (lf 1098956382188765198) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 119310502125765) (lf 2007157) (lf 9371783751342576058408)) (node (node (lf 6789194545579406164104) (lf 134148203397140) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5436448841) (lf 13946306040905085960250) (lf 9372081009808703979598))) (node (node (node (lf 1155211) (lf 91268122460182) (lf 1155211) (lf 1155211)) (node (lf 1107989974287311014) (lf 9002758790178584969242) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 138003542139091) (lf 3506497)) (node (node (lf 221205) (lf 945830694041583624) (lf 221205) (lf 221205)) (lf 1515681) (lf 15638241445) (lf 3449251)) (node (node (lf 1315079681447624741) (lf 7305604285601620901902) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 1486237360290627659) (lf 1135043461982748852) (lf 9371765739143089799212)) (node (node (lf 3020201997) (lf 1044926379994693652) (lf 3020201997) (lf 3020201997)) (lf 6107603027) (lf 14093889002893577273406) (lf 1157502079175065608)))) (node (node (node (node (lf 1597579) (lf 1157533965281181708) (lf 1597579) (lf 1597579)) (node (lf 1564847) (lf 891797393312530454) (lf 1564847) (lf 1564847)) (lf 121510330785989) (lf 3514795)) (node (node (lf 112710479126669) (lf 1157559255659610148) (lf 112710479126669) (lf 112710479126669)) (node (lf 16845889723) (lf 9224416956638909235226) (lf 16845889723) (lf 16845889723)) (lf 16980353243) (lf 3293515)) (node (node (lf 972878685320454280) (lf 9224317867551502254088) (lf 972878685320454280) (lf 972878685320454280)) (lf 125907840311429) (lf 1117024664621220008) (lf 9371864802941729341456)) (node (node (lf 161631833538599) (lf 9002893891570336563214) (lf 161631833538599) (lf 161631833538599)) (lf 114912724082885) (lf 139654554370230) (lf 9371909859828724056118))) (node (node (node (lf 1122313) (lf 891801246435426318) (lf 1122313) (lf 1122313)) (node (lf 16174686381) (lf 1107976775717404694) (lf 16174686381) (lf 16174686381)) (lf 122609976631495) (lf 3391773)) (node (node (lf 96216999387271) (lf 1157540566243360838) (lf 96216999387271) (lf 96216999387271)) (lf 16980091061) (lf 17114587351) (lf 3228003)) (node (node (lf 85837127663781805736280084) (lf 7748515293456293724172) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 927851487757353094) (lf 139654084542638) (lf 9371765731446508404766)) (node (node (lf 101716168335525) (lf 9224416950041839468558) (lf 101716168335525) (lf 101716168335525)) (lf 14027448519) (lf 9445854496202495295672) (lf 9150548940839411433544))) (node (node (node (lf 92919001391241) (lf 141300398063636) (lf 92919001391241) (lf 92919001391241)) (node (lf 16443220149) (lf 1098993765584617494) (lf 16443220149) (lf 16443220149)) (lf 14564384969) (lf 3391789)) (node (node (lf 82208726765350394861289480) (lf 7748263089678137262088) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 17114325175) (lf 1810593) (lf 3539313)) (node (node (lf 8191210140627843104910) (lf 738668406630432782) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 114912455614601) (lf 68727597867061) (lf 9298077839840896450600)) (node (node (lf 8560118009301034123400) (lf 747682203089190932) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5436416017) (lf 1144052860663316666) (lf 9150666042126304673878))) (node (node (node (lf 13624270987) (lf 141300800765974) (lf 13624270987) (lf 13624270987)) (node (lf 8120639513) (lf 8560172040397571784730) (lf 8120639513) (lf 8120639513)) (lf 122610245066907) (lf 3227973)) (node (node (lf 679963) (lf 945830694041600008) (lf 679963) (lf 679963)) (lf 9445588753034933305504) (lf 1099005867796758692) (lf 3187075)) (node (node (lf 99517413531813) (lf 9076491716680959082510) (lf 99517413531813) (lf 99517413531813)) (lf 120410416455883) (lf 9298276040562678857908) (lf 9372026947921477763116)) (node (node (lf 12684992677) (lf 1126007667169984532) (lf 12684992677) (lf 12684992677)) (lf 981902380739748034) (lf 2105473) (lf 141296371154952)))) (node (node (node (node (lf 13221568645) (lf 88520215658510) (lf 13221568645) (lf 13221568645)) (node (lf 3288719377) (lf 1098962979258581014) (lf 3288719377) (lf 3288719377)) (lf 1098999269854716114) (lf 3326217)) (node (node (lf 112711552835717) (lf 1157536166049300518) (lf 112711552835717) (lf 112711552835717)) (node (lf 16845856923) (lf 7748542345840383574084) (lf 16845856923) (lf 16845856923)) (lf 14832803997) (lf 3277139)) (node (node (lf 50029859676187) (lf 882782497342128140) (lf 50029859676187) (lf 50029859676187)) (lf 8412670170696942895236) (lf 7583932461) (lf 9371864807339775852568)) (node (node (lf 95668787273862) (lf 7748524301755060109326) (lf 95668787273862) (lf 95668787273862)) (lf 121509793849485) (lf 66528440393785) (lf 9372080996614564446262))) (node (node (node (lf 40134926082057) (lf 945844441963970574) (lf 40134926082057) (lf 40134926082057)) (node (lf 12483739828) (lf 945863679390810134) (lf 12483739828) (lf 12483739828)) (lf 9076798002144061571270) (lf 3195173)) (node (node (lf 96217938911367) (lf 1157540566511796298) (lf 96217938911367) (lf 96217938911367)) (lf 4228341791) (lf 778321) (lf 3178857)) (node (node (lf 990895282853224602) (lf 693632409685622798) (lf 990895282853224602) (lf 990895282853224602)) (lf 48933166964805) (lf 16175145169) (lf 9372026940224896368670)) (node (node (lf 128104984289447) (lf 84664140349460) (lf 128104984289447) (lf 128104984289447)) (lf 113813078204559) (lf 69827377979451) (lf 8855419052257054507084))) (node (node (node (lf 6198790635083801870468) (lf 141302814277652) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 65424633159703) (lf 1108019656671526934) (lf 65424633159703) (lf 65424633159703)) (lf 16711885013) (lf 3424565)) (node (node (lf 79724190736521) (lf 7748272096877392019464) (lf 79724190736521) (lf 79724190736521)) (lf 96718788214909369626001440) (lf 2105553) (lf 3309941)) (node (node (lf 270361) (lf 909805195020648462) (lf 270361) (lf 270361)) (lf 128106595131529) (lf 13724936103172250681396) (lf 8855401018067335692328)) (node (node (lf 102266259734666) (lf 945840589646282772) (lf 102266259734666) (lf 102266259734666)) (lf 16174948559) (lf 8389615733) (lf 9372026973210245202010))) (node (node (node (lf 1155085) (lf 141303753916438) (lf 1155085) (lf 1155085)) (node (lf 16711622839) (lf 7748524308352129875994) (lf 16711622839) (lf 16711622839)) (lf 138003407855771) (lf 3162439)) (node (node (lf 46732801155093) (lf 7305604282303086018568) (lf 46732801155093) (lf 46732801155093)) (lf 1728707) (lf 62129453998121) (lf 3309947)) (node (node (lf 125906229469349) (lf 7748371179367729233934) (lf 125906229469349) (lf 125906229469349)) (lf 8043708269824413548682) (lf 66528440148023) (lf 9371765743541136310324)) (node (node (lf 103915460010125) (lf 1098989367538040852) (lf 103915460010125) (lf 103915460010125)) (lf 1744981) (lf 2105599) (lf 1157540562082611208)))) (node (node (node (node (lf 882795696314450053) (lf 725164211931660302) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 7583703081) (lf 891802890870751254) (lf 7583703081) (lf 7583703081)) (lf 65426781003847) (lf 3457297)) (node (node (lf 7527046280383705464964) (lf 1157562554328760358) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4094009373) (lf 9224471022924181962820) (lf 4094009373) (lf 4094009373)) (lf 6376087583) (lf 3318163)) (node (node (lf 837756402579759242) (lf 945832893064855564) (lf 837756402579759242) (lf 837756402579759242)) (lf 179225630408775) (lf 200118633070636) (lf 7527046286976412385308)) (node (node (lf 26940786663461) (lf 9224263827654508593166) (lf 26940786663461) (lf 26940786663461)) (lf 990904631520952460) (lf 113643749955257345633878072) (lf 8855419042361449857082))) (node (node (node (lf 92918464454791) (lf 1157559254183215118) (lf 92918464454791) (lf 92918464454791)) (node (lf 1482805) (lf 945864778902454294) (lf 1482805) (lf 1482805)) (lf 1108007568621101254) (lf 3162407)) (node (node (lf 6420178585566483398790) (lf 1157552661676752978) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8523341871) (lf 106390194915959185433296928) (lf 3178861)) (node (node (lf 52228882915343) (lf 891790796242714638) (lf 52228882915343) (lf 52228882915343)) (lf 57729259970569) (lf 7852679251) (lf 9150404808059149271080)) (node (node (lf 97318121808009) (lf 108856348950548) (lf 97318121808009) (lf 97318121808009)) (lf 122609439662223) (lf 69827243499579) (lf 9298276018015710412876))) (node (node (node (lf 7379454317793767399558) (lf 141297579147286) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16577405111) (lf 7748371185964799000602) (lf 16577405111) (lf 16577405111)) (lf 50033349713947) (lf 3375425)) (node (node (lf 7674638256168252850316) (lf 74768267247624) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1548465) (lf 1876163) (lf 3277175)) (node (node (lf 1319065) (lf 1107963581577740302) (lf 1319065) (lf 1319065)) (lf 8560262138234951729288) (lf 139104664461493) (lf 9371927866530652176424)) (node (node (lf 12483674250) (lf 1125984577425457172) (lf 12483674250) (lf 12483674250)) (lf 14027432081) (lf 1153060609606779068) (lf 9372081028500401651824))) (node (node (node (lf 42334217805837) (lf 882790198017556506) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622825) (lf 9224263834251578359834) (lf 16711622825) (lf 16711622825)) (lf 9224371956933029675162) (lf 3342663)) (node (node (lf 47830836387863) (lf 9076491713382424199176) (lf 47830836387863) (lf 47830836387863)) (lf 178126521434181) (lf 1621361843598065704) (lf 3383707)) (node (node (lf 810742502202318980) (lf 7305658328797149446158) (lf 810742502202318980) (lf 810742502202318980)) (lf 1679437) (lf 13798705064518622036022) (lf 8855337975369133785142)) (node (node (lf 11879702695) (lf 1126015363751493652) (lf 11879702695) (lf 11879702695)) (lf 64327672045637) (lf 3187075) (lf 141296639574028))))) (node (node (node (node (node (lf 1597573) (lf 1157516373094875148) (lf 1597573) (lf 1597573)) (node (lf 11745419407) (lf 738675003700232214) (lf 11745419407) (lf 11745419407)) (lf 102762974726248130400518164) (lf 3416479)) (node (node (lf 112710479093899) (lf 1157560354500165658) (lf 112710479093899) (lf 112710479093899)) (node (lf 12685107355) (lf 9224317877447106904090) (lf 12685107355) (lf 12685107355)) (lf 8389369885) (lf 3195211)) (node (node (lf 84628054252200188107210760) (lf 9224281838754483224584) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 117111478853765) (lf 132506789159081) (lf 1144052856904466556)) (node (node (lf 1368103) (lf 9224119712466432475150) (lf 1368103) (lf 1368103)) (lf 6241755205) (lf 139654621749430) (lf 9371900852629469298742))) (node (node (node (lf 13355835527) (lf 747675612126429198) (lf 13355835527) (lf 13355835527)) (node (lf 16174686383) (lf 882796790993436694) (lf 16174686383) (lf 16174686383)) (lf 119311441748167) (lf 3424537)) (node (node (lf 25840603766799) (lf 1157560357318737988) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685107357) (lf 9224480056511715786868) (lf 12685107357) (lf 12685107357)) (lf 17114587355) (lf 3539297)) (node (node (lf 15944730714125) (lf 8559982881516640485388) (lf 15944730714125) (lf 15944730714125)) (lf 118210990497927) (lf 17047617742) (lf 7379454321087469649950)) (node (node (lf 89464347826477860678582280) (lf 9002956941965119864846) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 43435743043599) (lf 9445854497302812360920) (lf 9372062984415078187066))) (node (node (node (lf 92918464454789) (lf 17247158292) (lf 92918464454789) (lf 92918464454789)) (node (lf 12416622757) (lf 1044946171204288534) (lf 12416622757) (lf 12416622757)) (lf 8120901705) (lf 3424553)) (node (node (lf 1187857) (lf 1157562559563251828) (lf 1187857) (lf 1187857)) (lf 17114325179) (lf 1810649) (lf 3457393)) (node (node (lf 86441664369572614550765582) (lf 1107963581577723918) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 128106595147973) (lf 68727597867123) (lf 7896107275837910876200)) (node (node (lf 8560118009301034123428) (lf 135247849242644) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7583965261) (lf 139105067032763) (lf 9298122900026426048596))) (node (node (node (lf 13624254603) (lf 141298384551958) (lf 13624254603) (lf 13624254603)) (node (lf 8120639543) (lf 7305793443383040573466) (lf 8120639543) (lf 8120639543)) (lf 121510733439131) (lf 3547567)) (node (node (lf 679957) (lf 1044909887320129544) (lf 679957) (lf 679957)) (lf 2105529) (lf 16443547845) (lf 3473785)) (node (node (lf 160531650773029) (lf 7748326143371455447054) (lf 160531650773029) (lf 160531650773029)) (lf 181424653697099) (lf 1135043461982617780) (lf 8043699245025388494892)) (node (node (lf 11068316686594672459788) (lf 909834881834975252) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 6107619411) (lf 17114816759) (lf 1157503178686709768)))) (node (node (node (node (lf 106661890015364) (lf 1157552656979132428) (lf 106661890015364) (lf 106661890015364)) (node (lf 1433743) (lf 909811792090447894) (lf 1433743) (lf 1433743)) (lf 134705007206611) (lf 3547567)) (node (node (lf 112711552868493) (lf 1125990077601628196) (lf 112711552868493) (lf 112711552868493)) (node (lf 16845889723) (lf 9076897047244492931098) (lf 16845889723) (lf 16845889723)) (lf 14832853149) (lf 3342667)) (node (node (lf 972878685320454280) (lf 639588114242846732) (lf 972878685320454280) (lf 972878685320454280)) (lf 8412670172896167502018) (lf 9150666052578913616040) (lf 9372026932528314974224)) (node (node (lf 100617059377319) (lf 9076680867865308987406) (lf 100617059377319) (lf 100617059377319)) (lf 114912724082829) (lf 2039929) (lf 9150666024534118629430))) (node (node (node (lf 22541666230281) (lf 891790800202547214) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879653521) (lf 1125991174495322134) (lf 11879653521) (lf 11879653521)) (lf 135804653068499) (lf 3440925)) (node (node (lf 113809185431687) (lf 1157552660871446598) (lf 113809185431687) (lf 113809185431687)) (lf 12684992669) (lf 14967038111) (lf 3260771)) (node (node (lf 85837127663781805736280076) (lf 9224281840953506480140) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 963880284776317062) (lf 17047339182) (lf 9371864810638310735902)) (node (node (lf 92919941079177) (lf 9076897040647423164430) (lf 92919941079177) (lf 92919941079177)) (lf 114912858267791) (lf 2056315) (lf 9372026963314640552008))) (node (node (node (lf 110511187435657) (lf 141300532297748) (lf 110511187435657) (lf 110511187435657)) (node (lf 16443154597) (lf 1108000964973576214) (lf 16443154597) (lf 16443154597)) (lf 16711885015) (lf 3457327)) (node (node (lf 82209907429036952849072140) (lf 639585915219591176) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12819226783) (lf 1777873) (lf 3178869)) (node (node (lf 999903581619609742) (lf 747675606019391502) (lf 999903581619609742) (lf 999903581619609742)) (lf 128107668906183) (lf 66528305913909) (lf 9371864816135868874792)) (node (node (lf 8560118009301034107016) (lf 882790193923571732) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7583965201) (lf 138555311210682) (lf 9372026971011221946454))) (node (node (node (lf 1269899) (lf 141301337702422) (lf 1269899) (lf 1269899)) (node (lf 12416639157) (lf 9002893898167406329882) (lf 12416639157) (lf 12416639157)) (lf 122610245001371) (lf 3260741)) (node (node (lf 1946361877) (lf 1044909887320145928) (lf 1946361877) (lf 1946361877)) (lf 1614019) (lf 1908841) (lf 3219847)) (node (node (lf 95119098552453) (lf 9224065669270903930894) (lf 95119098552453) (lf 95119098552453)) (lf 113813212455051) (lf 2023543) (lf 9372080991117006307372)) (node (node (lf 11611185293) (lf 909835981346619412) (lf 11611185293) (lf 11611185293)) (lf 117661972979906) (lf 1056895) (lf 1157516372826439688)))) (node (node (node (node (lf 11074117765) (lf 141296773791758) (lf 11074117765) (lf 11074117765)) (node (lf 7583703087) (lf 1107970178647539734) (lf 7583703087) (lf 7583703087)) (lf 1098999269854716100) (lf 3293453)) (node (node (lf 112711552966797) (lf 1157540564095877158) (lf 112711552966797) (lf 112711552966797)) (node (lf 16845856923) (lf 9224281871739832057924) (lf 16845856923) (lf 16845856923)) (lf 14832738461) (lf 3293523)) (node (node (lf 102815008792731) (lf 909804095509004300) (lf 102815008792731) (lf 102815008792731)) (lf 8412670172895966150788) (lf 8389238829) (lf 9372026936926361485336)) (node (node (lf 100066833784966) (lf 8560181040999756775438) (lf 100066833784966) (lf 100066833784966)) (lf 990906280989769924) (lf 113643749955258445950943288) (lf 8043699252721969889338))) (node (node (node (lf 1188989886728896521) (lf 1157540562485264398) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1491124) (lf 1098986069003108374) (lf 1491124) (lf 1491124)) (lf 999917878962176198) (lf 3227941)) (node (node (lf 113810124955783) (lf 1157552661139882058) (lf 113810124955783) (lf 113810124955783)) (lf 4228309039) (lf 761945) (lf 3211625)) (node (node (lf 8117414157133615939724) (lf 738668406630416398) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 57729259987013) (lf 1153054011328954544) (lf 9372080983420424912926)) (node (node (lf 101716168335497) (lf 90162369576980) (lf 101716168335497) (lf 101716168335497)) (lf 14966972619) (lf 68727732068443) (lf 9298140910026889052236))) (node (node (node (lf 7379382255801213173892) (lf 141303619682324) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11437260579666835849238) (lf 1126034055449444374) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14564368537) (lf 3359031)) (node (node (lf 97316511015053) (lf 8559928836122088685576) (lf 97316511015053) (lf 97316511015053)) (lf 1564861) (lf 1712289) (lf 3342709)) (node (node (lf 270353) (lf 945833992576483342) (lf 270353) (lf 270353)) (lf 8560262142083443769540) (lf 13724918087124272185396) (lf 9150548923247225389096)) (node (node (lf 12483674284) (lf 1044919782924828692) (lf 12483674284) (lf 12483674284)) (lf 14027448465) (lf 114852675792889672658288700) (lf 9298276025712291807322))) (node (node (node (lf 24740957921293) (lf 1157515274522755098) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416622761) (lf 8560181047596826542106) (lf 12416622761) (lf 12416622761)) (lf 138003407790235) (lf 3211591)) (node (node (lf 46732801187861) (lf 7748326140072920563720) (lf 46732801187861) (lf 46732801187861)) (lf 1613893) (lf 66527500509225) (lf 3391869)) (node (node (lf 125905424130181) (lf 9002749776382260445198) (lf 125905424130181) (lf 125905424130181)) (lf 927853687049044106) (lf 69826975031351) (lf 9371864822732938641460)) (node (node (lf 846773498580074636) (lf 1126010965704917012) (lf 846773498580074636) (lf 846773498580074636)) (lf 64327135158341) (lf 2105597) (lf 1157552656710696968)))) (node (node (node (node (lf 9597689991) (lf 1157509776159227918) (lf 9597689991) (lf 9597689991)) (node (lf 7583703057) (lf 909817289648668694) (lf 7583703057) (lf 7583703057)) (lf 47834326425623) (lf 3490065)) (node (node (lf 7527046286980976582794) (lf 1157533969039278148) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8389107757) (lf 9076743949046417866822) (lf 8389107757) (lf 8389107757)) (lf 6375989279) (lf 3408225)) (node (node (lf 981871590655615114) (lf 1044912086343401484) (lf 981871590655615114) (lf 981871590655615114)) (lf 179226167279687) (lf 200119438377004) (lf 9371765730346996776988)) (node (node (lf 22542605918217) (lf 7748542316153569624078) (lf 22542605918217) (lf 22542605918217)) (lf 990906280989720716) (lf 136905775554793) (lf 9150566947541339553850))) (node (node (node (lf 110510650499207) (lf 1107974028549603342) (lf 110510650499207) (lf 110510650499207)) (node (lf 64324987297813) (lf 1044943972181000214) (lf 64324987297813) (lf 64324987297813)) (lf 1108007568553951430) (lf 3211559)) (node (node (lf 7600842263877932630150) (lf 1157560358258262098) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 8523341855) (lf 1827037) (lf 3195245)) (node (node (lf 34636696838159) (lf 909805195020632078) (lf 34636696838159) (lf 34636696838159)) (lf 99135754527527676485877768) (lf 8255365235) (lf 9371765736944066543656)) (node (node (lf 128104984289445) (lf 111055640641556) (lf 128104984289445) (lf 128104984289445)) (lf 13893165199) (lf 13946306041455445950554) (lf 9372062994310682837068))) (node (node (node (lf 7379454317793767399556) (lf 90170758299670) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12819292327) (lf 9224110711864247484442) (lf 12819292327) (lf 12819292327)) (lf 67626072694811) (lf 3408193)) (node (node (lf 7674638256168252850312) (lf 693629111150739464) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1548449) (lf 1867970) (lf 3375481)) (node (node (lf 1319057) (lf 1125977980355657742) (lf 1319057) (lf 1319057)) (lf 8560262142083443769480) (lf 139104664330421) (lf 9372026945722454507560)) (node (node (lf 1417261) (lf 891802890870751252) (lf 1417261) (lf 1417261)) (lf 16174948553) (lf 1153060609204125884) (lf 9372081032898448162936))) (node (node (node (lf 1207006484530069517) (lf 1157533966220705818) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1531963) (lf 9076707896060143026202) (lf 1531963) (lf 1531963)) (lf 9224371956933029609626) (lf 3457353)) (node (node (lf 47832447000599) (lf 9224065665972369047560) (lf 47832447000599) (lf 47832447000599)) (lf 178126521466949) (lf 132506789388489) (lf 3473791)) (node (node (lf 1026919682631073957) (lf 7453232281387094294542) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 5167996997) (lf 13798732086116386258998) (lf 9150485880549023481910)) (node (node (lf 11879702671) (lf 1126027458379579412) (lf 11879702671) (lf 11879702671)) (lf 51132995510293) (lf 3219847) (lf 141296639590412))))) (node (node (node (node (node (lf 1138823) (lf 882794047046451212) (lf 1138823) (lf 1138823)) (node (lf 1433767) (lf 747682203089190934) (lf 1433767) (lf 1433767)) (lf 119311307530437) (lf 3449251)) (node (node (lf 95117487743109) (lf 1157562553523453978) (lf 95117487743109) (lf 95117487743109)) (node (lf 16845873339) (lf 9003056027753991962650) (lf 16845873339) (lf 16845873339)) (lf 14832853205) (lf 3244363)) (node (node (lf 84628054252200188107194376) (lf 8560235080896750436360) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 125908377247941) (lf 1117024664621449416) (lf 9297915697060171284496)) (node (node (lf 161631296618535) (lf 7453367389375915655182) (lf 161631296618535) (lf 161631296618535)) (lf 5167947789) (lf 1144050661371592886) (lf 8855401025763917086774))) (node (node (node (lf 13356032135) (lf 1157516373229092878) (lf 13356032135) (lf 13356032135)) (node (lf 11879686313) (lf 945847186716147734) (lf 11879686313) (lf 11879686313)) (lf 135804250415315) (lf 3473689)) (node (node (lf 43432789811215) (lf 1157562556342026308) (lf 43432789811215) (lf 43432789811215)) (lf 16980091067) (lf 14967070879) (lf 3162467)) (node (node (lf 33537051025421) (lf 9002704739286475030540) (lf 33537051025421) (lf 33537051025421)) (lf 118211393151111) (lf 17047617710) (lf 7527046288075924013086)) (node (node (lf 89464347826477860678565896) (lf 9076743918260092289038) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 114912858300615) (lf 9445854497302812229816) (lf 9371864833728054919240))) (node (node (node (lf 110510650499205) (lf 88521021014036) (lf 110510650499205) (lf 110510650499205)) (node (lf 16443187381) (lf 1126010965704917014) (lf 16443187381) (lf 16443187381)) (lf 8120901657) (lf 3457321)) (node (node (lf 9346855575561) (lf 1157562559697469558) (lf 9346855575561) (lf 9346855575561)) (lf 12819292335) (lf 1810641) (lf 3482023)) (node (node (lf 855771900802187406) (lf 1125977980355641358) (lf 855771900802187406) (lf 855771900802187406)) (lf 110514274869385) (lf 66528306159701) (lf 9298059825442386935848)) (node (node (lf 8560081976655523119240) (lf 137447140933652) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5436448785) (lf 139654890217690) (lf 9372026969911710318676))) (node (node (node (lf 10403045515) (lf 141300398063638) (lf 10403045515) (lf 10403045515)) (node (lf 8120639541) (lf 7453367395972985421850) (lf 8120639541) (lf 8120639541)) (lf 122610245066955) (lf 3178821)) (node (node (lf 221207) (lf 1125974681820758024) (lf 221207) (lf 221207)) (lf 2105521) (lf 16443547813) (lf 3506553)) (node (node (lf 160532187643941) (lf 8559982882616152113166) (lf 160532187643941) (lf 160532187643941)) (lf 181425459003467) (lf 1117027413064843444) (lf 9298077842039919706156)) (node (node (lf 11879686309) (lf 945863679390810132) (lf 11879686309) (lf 11879686309)) (lf 12470512453668972429395) (lf 17114783935) (lf 141296371138568)))) (node (node (node (node (lf 9463472261) (lf 1157559254048997388) (lf 9463472261) (lf 9463472261)) (node (lf 11745419407) (lf 945840589646282774) (lf 11745419407) (lf 11745419407)) (lf 134704470319301) (lf 3383707)) (node (node (lf 95118293049477) (lf 1157562554194542628) (lf 95118293049477) (lf 95118293049477)) (node (lf 1532059) (lf 9224470999834437779482) (lf 1532059) (lf 1532059)) (lf 14832804045) (lf 3391821)) (node (node (lf 1269787) (lf 7453124193896525578252) (lf 1269787) (lf 1269787)) (lf 7822338331541218279556) (lf 8389533773) (lf 9372080975723843518480)) (node (node (lf 96218610196615) (lf 9224254820455253835790) (lf 96218610196615) (lf 96218610196615)) (lf 121509793849541) (lf 66528440393833) (lf 9372026953419035902006))) (node (node (node (lf 40133852274697) (lf 1157533965415399438) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686377) (lf 891820483057057814) (lf 16174686377) (lf 16174686377)) (lf 135804116164807) (lf 3359007)) (node (node (lf 113810124972175) (lf 1157559257941311558) (lf 113810124972175) (lf 113810124972175)) (lf 16980091053) (lf 17114587343) (lf 3309923)) (node (node (lf 85837127663781805736230924) (lf 8560235083095773691916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 963883583311200390) (lf 1974385) (lf 8043744273325080887326)) (node (node (lf 128104447402149) (lf 9224470993237368012814) (lf 128104447402149) (lf 128104447402149)) (lf 122609439695047) (lf 69827377979507) (lf 9372062992111659581512))) (node (node (node (lf 110512261177481) (lf 141300800765972) (lf 110512261177481) (lf 110512261177481)) (node (lf 1098981675520925860) (lf 1126015363751493654) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 14564384921) (lf 3506479)) (node (node (lf 82209907429036952849072136) (lf 7231763262812585050120) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 17114325167) (lf 2105561) (lf 3228021)) (node (node (lf 270367) (lf 882783596853772302) (lf 270367) (lf 270367)) (lf 128106595147913) (lf 68727329169461) (lf 9298113868637915480104)) (node (node (lf 12550791341) (lf 891797393312530452) (lf 12550791341) (lf 12550791341)) (lf 14027448525) (lf 139654822838458) (lf 9372081014206750490710))) (node (node (node (lf 13624369291) (lf 141302814277654) (lf 13624369291) (lf 13624369291)) (node (lf 12416639145) (lf 9076680874462378754074) (lf 12416639145) (lf 12416639145)) (lf 138003407855819) (lf 3293509)) (node (node (lf 29139004497941) (lf 1098953083653898248) (lf 29139004497941) (lf 29139004497941)) (lf 1630403) (lf 66528037642313) (lf 3244411)) (node (node (lf 125905692598437) (lf 7305649321597894688782) (lf 125905692598437) (lf 125905692598437)) (lf 120410282221707) (lf 69827109511255) (lf 9372026949020989390894)) (node (node (lf 12684992653) (lf 945864778902454292) (lf 12684992653) (lf 12684992653)) (lf 119860996235458) (lf 1056889) (lf 1157532865501102088)))) (node (node (node (node (lf 13221601413) (lf 88520215674894) (lf 13221601413) (lf 13221601413)) (node (lf 3288702993) (lf 1125984577425457174) (lf 3288702993) (lf 3288702993)) (lf 1761367) (lf 3408145)) (node (node (lf 6346382602072256233604) (lf 1157552658723962918) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8389107771) (lf 9002956971651933814852) (lf 8389107771) (lf 8389107771)) (lf 6376087639) (lf 3391829)) (node (node (lf 120409073885339) (lf 1044912086343385100) (lf 120409073885339) (lf 120409073885339)) (lf 1630279) (lf 200119438671948) (lf 9372080980121890029592)) (node (node (lf 100067236438150) (lf 9002902898769591320590) (lf 100067236438150) (lf 100067236438150)) (lf 936861435992506508) (lf 113643749955258445950812216) (lf 9298077849736501100602))) (node (node (node (lf 1188989886728962057) (lf 1157552657113350158) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1523892) (lf 1126007667169984534) (lf 1523892) (lf 1523892)) (lf 1108007568621101266) (lf 3309861)) (node (node (lf 113811198697607) (lf 1157560357721391178) (lf 113811198697607) (lf 113811198697607)) (lf 4228309023) (lf 761937) (lf 3309929)) (node (node (lf 990895282853224588) (lf 747675606019375118) (lf 990895282853224588) (lf 990895282853224588)) (lf 40136939708425) (lf 7986913395) (lf 7379517376979811090472)) (node (node (lf 128105521160359) (lf 91262015422484) (lf 128105521160359) (lf 128105521160359)) (lf 13893197967) (lf 68727731871803) (lf 9298239989218691383372))) (node (node (node (lf 7379454313395251101828) (lf 141303753916436) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11437512784544570728470) (lf 1126035154961088534) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 1794139) (lf 3359035)) (node (node (lf 114908697043081) (lf 9002650693891923230728) (lf 114908697043081) (lf 114908697043081)) (lf 1564849) (lf 9445732885817342951584) (lf 3211639)) (node (node (lf 1319071) (lf 1044913185855029262) (lf 1319071) (lf 1319071)) (lf 7969930299079227113608) (lf 13724936101522781667380) (lf 9150566937645734903848)) (node (node (lf 11678351498) (lf 1098962979258581012) (lf 11678351498) (lf 11678351498)) (lf 14027432137) (lf 1153060609606975708) (lf 9372063002007264231514))) (node (node (node (lf 42333143965709) (lf 1157516374034399258) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416622745) (lf 9002902905366661087258) (lf 12416622745) (lf 12416622745)) (lf 9224371956933029675210) (lf 3260743)) (node (node (lf 2080579607) (lf 8559982879317617229832) (lf 2080579607) (lf 2080579607)) (lf 46734412161093) (lf 1621361844068098088) (lf 3416479)) (node (node (lf 99517413499013) (lf 9076536752677232869390) (lf 99517413499013) (lf 99517413499013)) (lf 981896882577490058) (lf 13798732086666477846614) (lf 9372026952319524274228)) (node (node (lf 1433647) (lf 1044950569250865172) (lf 1433647) (lf 1433647)) (lf 46734814781461) (lf 2105593) (lf 1157559253780561928)))) (node (node (node (node (lf 11208302727) (lf 1157515273717448718) (lf 11208302727) (lf 11208302727)) (node (lf 11879702701) (lf 945846087204503574) (lf 11879702701) (lf 11879702701)) (lf 65426781003799) (lf 3522833)) (node (node (lf 7527046286980775231620) (lf 1157540566109143108) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8389107741) (lf 9076897078030818508882) (lf 8389107741) (lf 8389107741)) (lf 8523603999) (lf 3440993)) (node (node (lf 981886983818403978) (lf 7231817308207136849932) (lf 981886983818403978) (lf 981886983818403978)) (lf 179226167328839) (lf 17114734799) (lf 9371864809538799108124)) (node (node (lf 57727112241189) (lf 9002920913168100835342) (lf 57727112241189) (lf 57727112241189)) (lf 1695823) (lf 136905775456473) (lf 9298239979323086733370))) (node (node (node (lf 92919001325703) (lf 1157560353694859278) (lf 92919001325703) (lf 92919001325703)) (node (lf 11363716799950966136868) (lf 1098987168514752534) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 8120901719) (lf 3260711)) (node (node (lf 7600842271574581174410) (lf 1157562557281550418) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 12819325111) (lf 1827033) (lf 3244397)) (node (node (lf 52228882882575) (lf 945833992576466958) (lf 52228882882575) (lf 52228882882575)) (lf 99135754527527676485861384) (lf 7986896979) (lf 8043618178033072422952)) (node (node (lf 101716168319113) (lf 115454224023572) (lf 101716168319113) (lf 101716168319113)) (lf 8191291231262545068174) (lf 13946306041455445950522) (lf 9372081008709192351820))) (node (node (node (lf 9597722763) (lf 141298250317846) (lf 9597722763) (lf 9597722763)) (node (lf 16577454263) (lf 7231871359099246788634) (lf 16577454263) (lf 16577454263)) (lf 67626072629275) (lf 3440961)) (node (node (lf 7674638256168252833928) (lf 882780298318872584) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 2105533) (lf 16443580645) (lf 3408249)) (node (node (lf 1351717) (lf 6125012664882062114830) (lf 1351717) (lf 1351717)) (lf 8560262142083443753096) (lf 134705544077493) (lf 9372062974519473537064)) (node (node (lf 3288703013) (lf 945846087204503572) (lf 3288703013) (lf 3288703013)) (lf 14027399313) (lf 2089087) (lf 141296371245064))) (node (node (node (lf 95117487743115) (lf 1157536165243994138) (lf 95117487743115) (lf 95117487743115)) (node (lf 67624193450011) (lf 8560235090792355086362) (lf 67624193450011) (lf 67624193450011)) (lf 9224362949183415074970) (lf 3490121)) (node (node (lf 10256777044239291973655) (lf 7748371176069194350600) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 117111747322053) (lf 132506789388457) (lf 1144021519950659638)) (node (node (lf 1026915284316102788) (lf 7748380186566983991310) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 42336231399437) (lf 136905775308983) (lf 9371846809433940754486)) (node (node (lf 1450159) (lf 1108019656671526932) (lf 1450159) (lf 1450159)) (lf 64327672045589) (lf 3252619) (lf 1157509776025010188))))))
set_option maxRecDepth 524288 in
private def p20674 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e44049877f09de11141e485eb04d6166c37086070276054c30c871d01121c2410e80d0827701cc2f985f90f1e17dc3c880930efe13bc22285f50f2604ec2878709011a1e0a241c5110ec510fe01f8b10812717cc2fc878f0bea1e4c0498b6081db134c17482e701ba02ae05580ad0a55024e2f985f90f1e024c39e80ed005617d43c984cf05ca14443b18b550e1200b45b6409381da00ac2f985f70f2217e43c785f50f261bfc26984cf09920b942888b6f0ec62d543848483072a0e741af835700ca01cc049809509da1c7421f813b0a961dcc5898b38887f17cc2fb87910dfe10fc3c58325001904ee2fa85f30f260a7c24285f90f1e0f3410e81550bee1e442f582e90b361b7c37086050c0e18ac30c869f025a033425d810f0276028c59a872a890717cc2fc878f0bea1e4c288876316de03b401585f70f2217ac26784c905d20b9416f82f505fe1e142a484430906191c276859b0dbe181434b8405021a1c440788b588c8f03b401584d3099e0b9c172835d039615ae0138301840e065a076c5f30bee1e442fc878f0bea1e4c26984cf05ce0b9432384ed09e21cf4076835f039a144428784e90ec61e0c0b582ff0ee615ac2a587f681db17cc2fc878f0bea1e4c5b085f30bf21e3c2fb87910c8e13c439e804f0e120144388804900862d9c5b286ff09a6132417482df16ae0e741cc82ff06022d7c076876300ea1c7409a806f001903b62f985f90f1e17dc3c884f10e7a17d417382df03ea03b40b5856a96bf17d42f987930bee1e443c285490bf21e3c17382df101e14442b5876302d607d25abc5f30bf21e3c1e685f70f22111c0a986ff00e6034430b86190c36181430386090c56189433086a1020a050438e8085001905062fa85f30f2617ac26182e905b2121414f84bb025a0b4c0a0810f02921caa323c5f30bee1e442fc878f0bea1e4c26984cf09920ba417285110a1e1d8c3c18b6f0c8e2d8c1ce8073011a0254384871d02aa0874242829f16ba185c302862b025a04bc5ab8b5e96df17cc2fb8791099e0b941358b6716db2c4438846478be617dc3c887850bea1e4c2a486470fea1fdc26f85608c8f17cc2fb87910f0a110c2fa87930a9217ac2cd86e50c12191c37086070c3217e43c7850f0f0614443b184d309920b9c16f8b6516ba0e740fa830106a6057c46081a70ad605ac39e4b5d80e60234384815516b92dae18e82fb16d32b1c3394b6784d209ac39e80510e212d9610d821d0e7a013c3844b638be617e43c785f50f260bfc5b0c50f0f052d7e08785f30bee1e442fc878f0bea1e4c2f584d3099e132417482df082a04cc2a1871d0b36049437085110a1e181c3b187830c320e740468709043a2d761e680d096b7117c4594b598e3a025409b46f58dbe1bdc37a4b57888e04243884b5589a60ba4173808d01bd2d4e17e8b518ce22d3e31c816895fb2bf40c44b4d8c6e19be34d866e81db17d42f987930bee1e443c2854901d92d2e021804900192d26242829f0259215e42b858f10a52d1e26c8667168b1bac35340ed90aa17cc16f84c905d204dc38e8b4301da1c425a1c4cf05d20b940844b41852608e256cc4e715b12cfe2fb85f30b052cf6030800c95ef134c2678017001e0d7a308c6eb0c21190e3218af706392cee11e81689673089c0b581c28bdf10fc2f78265056a15cc16985991642197a197c2ef065d2cc61eb8b30966f17cc2934b3585b2130c0a54b3382b20a9415f82ea96630bfc1ab4b2585da0f442518b2d164a135c1b58451062914d62fc83dd0a6920260c781c2900f201c40482ea965f17e429a4b2d890e122418a4b2b86d60efa592c3d1164a135a594c2ed06252c9e0b581cc964b0d0c1df4b2385de0c8c0064b218c0e1b8258fc6f70ca12c760e5802706b9223e270831290070a2c12e82389003089c154816b10062004175488d911a223c1754b1b82b62c4426782ea963304bc121862d0dc6194a58bc2a9044e0baa58ac4e907292c4e013800c9623056c085414782ae0b0c0a34aed89b22bb40c3437985e20de2587c6fb0cad2c3614881da86530bbc1944b0b8db21bba584c2ed068a0ca2583c06303da025a582c4e709b91aee37586ba8c431b043104b038bea17cc580c2910b9119e634d867895ff038c42b4afd95c218ea574c05f15d11f2e2fc85f70f952bee567831a8c07180c3214af98c860c7c57bc6030cf52bd61d28ad695e717e42fb85070a120cc40cc831b030e19e434d86408f1b17e42fb84f309ea1e323e5c4f309ea1f2a578c01315752b5e56b84d88d0f1b6434346398c0618e2348cac70d211a5634d86948d271b043494aef89b22bb631e86ed0d512bae0cf816695d3005c0064ae781e62152572c38315bd2b8e26784c900321052570c6eb0c612b7e3008366955f2abc3434add807a037256dc0d3003a017c05e4ad98bee17d4126856295af1abc345836895ab0df41b38ac995920be2345c69b0d15180634584d90c021aba569c36915a30c7c567cab30d092b361be8acb86ce0bf4564c683158f1bac3334ac58bee17cc2178582958718f4128818a958321fc073886a957f094c0c44abd80be2aee00e800c95730df417e4ab789b20c7c55ac6a915671bb433a45ff8bfe1aae35584d8956310d42c14aaf8db21aaa556c6ed0c792aae2fc85f3040e149a554c87701ce2192553c2610b09) (ReplayFast.packedGroup 6 0xba40a687350bee1f742f584d3099e0d5441b88a1115a21bc3d8813f066612ec2cd8b210d3d03b62f985f901d9199e2fa85f30bf21f6c17382df03ea143e289876c856717e42f982b2896b0cdc456443f8bf217dc28585f30fb21c543ae87ad09ea00ce01987f48567143c28a876a82f310fc3338543056613b40bc85f70be61ef42fc87b90bd612d45a18713088e166c37086070d861c2433a870b043a0f3429847098566199c26f87018bf217dc28444b582f217cc2fc87b90bea1efc28887690dfe12d4380800c887f05e42f985f90f7217d43df85110ed21bfc25a87010bee1ef4134874d087e0032374c54b15cd199e0bc85f30bea1efc16f82b309da17dc3de85eb09920ba41728b43049e1c4c3ba8237088e09ac1478667026603bc38f467589a60ba417382e500761c240e146678a960a6412086538b36194437b86de887f17dc2f987bd099e0b94135843f0e2518361a983108bfb0bf45a681668b2b01a455d44b582f217cc2fa87bf0bf21ee417382df0b2a12d415984ed02f217dc2f987bd0bea1efc2fc87b90bd6133c17482e500e6003c39587df021a14443898769088e09ac043859b0e161ba410e83cd01a2183430f44b58be617d43df85f90f7219742fe85f305d20b9401584cf021a1c4c15986530e9a00bc3d385030969197617381790be617d43df85f90f720b7c2ca465382f217cc2fa87bf0bf21ee417382df0ca616560fa85948ca717cc01585f50f7e17e43dc84cf05d20b940868713005a17f638580870b290ace0bc85f70be61ef42fc87b905ce0b7c33a81f50bfa1d3427882b315ee003c04387a70fea00c438542b38bee17cc3de85f90f7217f43a684f110a605e433a86ff0e0200345a1871310de0acc080801d0fe90ace2f985f50f7e05e433a85f70f7a17e43dc85fd0e9a13c437f8701001a194c441828f0f320a5c5a18713088e09a42f584c305d20b640a6872d0e560acc2cd8281161e1b72329c1790bee17cc3de85f90f7217f43a684f11112130c17482d9021e197444b819d0fea0074329465d8bee17cc3de85f90f7217f43a684f11106130c17482d90046194e4378149106e04e4396463d805a1fd22fec1790cea1bfc16f82e703ea17cc38082e5039a071400f85ef801e00320bcc5f30bea1efc2fc87b902f2165211fcab509b105e611f8179096b17cc38084dc847f17dc2f987bd0bf21ee411f874d09e212d400a85f50f7e1dd40c0854b09ce138c460423f82be17cc2fb87bd0bea1efc2fc87b90bd617bc3d3844509de14443b4816b0eea152c14c82670b3608fc36f45fb8bee17d42b145ef8be617d43df85f90f7218f42f985ef00a21c4c027870b0bee1ef42fa87bf0a9617f22f7c5f30bee1ef42fa87bf0bf21ee432984b5002a01cc0af85f70be61ef42fa87bf09a6133c17482e705ca17bc38580dd00be197438f809f090a0a7c0b5877504ce199c07785fa8ccf054458c465d896a17cc2fa87bf0bf21ee404485948bdf17cc2fa87bf0bf21ee42f785f3099e0ba417287750bf617f62fb85f30f7a099c2fa87bf053212d400a815f09920ba416f84470bfa03bc38f813300c2197411fc6050ca208fa32ec5f70be61ef413387010bd61b7c2cd84ed0ec600322fec5f70be61ef422382670bea1efc14c85f90f720f3410e8155096a01cc0af85eb09860ba416c82430ca2181430b86230cba033408182d3014604f40a6872c896b057c2fb85f30f7a17d43df85f90f72132417482e705ca0b7c25a84ed09de13c43d3874d0bfa1c2c33381550cea05ac3ba8299026e1c7c3b9826700560144389844701de041c1218b1f0c451dce55581ca8ec7134c26782e705ca010c58e46758be617e43dc85f50b2a1efa333c5f30bee1ef42fc87b9096a13c43a685f50f7e194e2a5863d8bde1dd22fec4d305d20b9c02780de896b1d8c27185f70bf212d428445fb821a1c4a25ac5f3096a1dd42fa87bf0bf21ee42f7c16b0b2b14443b444b58bee17d411d876309c6158c2f985f50f7e17dc3de82670532152c0af85eb047e194432986050c0e1b7c37c859b0b2a12d42ea853d09b21aa42fe86750c7a1a9c2fd86670bee17cc3de85f50f7e152c3f082990ec6138c2fc87b909a60ba417385090a0e06640e081af0662037c44c870b030e062410e82f90bde228c18e8345115d1d8e2f985f50f7e2b6446085d31606230a39ec4d9155e0d92395c5f70be61ef42fa87bf05ca0b7c2a1854b049e1dd238ec62b0dee188a388c6090d891c2601180dc8dff0b9c16f806303e9191e2fc85f71182222c0e0850a8a1b1fc43f783350fe9120e2cd833f0dca0506363867c812717e42fa85f30f261e3c24185f30bf21e3c2fa879301262d8209dc5f90bee05e40b5850c812717cc2fb879116861c44135815301261dfc22285f90f1e0f24323813b00e60254046871d0e1208745ae86170c32186c30286070c1218ac31286610d420504082413b8c8e17cc2fb87910bea1e4c09d854b0ee62d0c388826b0bf21e3c049877f09de11141e484d309920b9c16f839d03ea0bd40af816b067e1cf4340821b034e1834324413b8be617dc3c88b430e2209ac2fc878f01261dfc2778445079217d43c985eb09a613242cd850f0dca1e0c304867d0c8e0cfc09d82f50739191e2f98b430e22024c3bf802b005e2d54384413b80e617cc2fc878f0bee)) (q (ReplayFast.packedGroup 6 0x1f645a1871504d6054c2fa87db0bd608c40c687a10ede0a5c15882d30426084438680870ed50f060078b430bf217dc21f8af709be1422168cad9053a02ac5a185f90be61c0c2fb85f505ce0b942b184df001a003c57b81cd087d0ae63b988ae853b0ba402f872a848702ac2fc85f30e06090c14cc06300190a061598178848717cc2fc8b430e2a17d43ed85f70fb2133c26482e705ca0b7c00a800f002e070c21f8af70a12137c10cc415049e1f1c3748776828b138428340b390d6134c2648867072a0df40bc40ab8be617e45a18715016602ac2f985f70bf21f6413584470bd6134c26182e905ce0b6406e8021003e00f401d814d09ea142c399886f106e1e6409e81390ada220c2cc86dd0c1e195c2fa85f30bf21f6c14787a1052e0a02059c5f30bf22d0c38a85f7099e132417282df048608640598043028a070428384df09c20a620a2c5f90be602cc00f82e70e1a00ac10c80430f5a0f2c17281c502be17cc2fc8b430e2a054c03985f50fb607b43b5829d042e0794068864b0dee185a0a1c5f9166d02ce10c85f905ce0b9405980cb0396063c59b40cb8bf217dc2f982e705ca141c27188090a4d02ce10c82430be617e438685f70fb22d0c38a826b088e054c2fa87db0bd6132417482e505be1d8c276878b0146008c06587c107820ae43b780b30e6612740a282d1042e1dac59c87770a9603bc2cd87210dba04cc307810f028505162f985f70bf21f645a1871504d6111c0a980730bd60b9416c80cd0c32182430382b702890ae62f985f70bf21f645a1871504d6111c0a980730bd60b9416c8213019a18643048607056a051637080930b3215b413140cb8f16008c05182190ec613b42f985f916861c543868325048617dc3ec826b088e054c03985f50fb617ac26780b5016e1ccc3b782b90426182406680cb09660f1c0808179028a2cc431787c70c1e152436e859a8c1317cc2fb85f90fb209ac22381530bea1f6c2f582e50c32186c30386090dc219842cd82d30a960a743bb8b390ed51e2e2f985f916861c543868219064a133c2698357000e000426182e705ca182c1df8b370722063c04d81ed0385182e2fc85f30a490c9600380010bf217cc2fb84c305d20b9c17282d9004a009c0a681cb03861ccc27183250a0e1f3459180fb0f82029c40c42198be617e4386800700022d0c38a815300e61d7401682190c1610fc3de86070c32034406583c101461f04591878a8f7b086401685f30bee17e43ec826b088e054c2f584d3099e189432286e1020a194c1ae84ed034a16640c2856d0f31194e00380010bf217cc26182e905b22c8c01287c10fca053405387328c1717cc2fc870d0eba08645a18715005a090c00380010bee1f64135844702a601cc2fa87db0bd6134c26784c909860ba416f82d9003a008400f805d029a1ccc30580d10c32181c31286e1020a1e6407d80f90ada1f3404985990b2e10d427685490a960d543e3877705fe0fa41188099024204ca305c5f30bf22d0c38a85f709a6133c26484c305ca0b7c1e383c102f21f041df839106aa142426f84e30533093c20a877701e61f1a121c5f30bf21c3400380010bee1f645a1871504d6111c0a985eb09a6133c261824305320f1c1e083cb02f21f043d68b230f7a1d7401681070fce18a400e801f0c160efc42286e707221e6432983548f7b00042fc85f3000e2c8c2fa87db0bee1f6426780430ec62cc428187c70a92158442a42438be617dc2fc87d916861c54135844702a617ac17382e50426086410b876f0eba1dac0c78243020e1f9c31480210c16211437381ed0f320714329c56d09da166214cc5f30bf21c3400380010bee1f645a1871504d6111c03985f50fb6133c26482e705ca1ee4015802f005a1eb43ae87bd0386090c04d82990a8615243e382ff08290a6656c8854848700ac17282e70be617e4016875d0f7a070c0af802f0f5a1d8c27685f70fb209ac22385f50fb617ac14c8b390eee152c32982428f7b17e42f984c305d20b64011818f102a05343b780a50e650a662fa85f30bf21f6c26482e905ca0b7c14f8299052e1c843bb87a102662ce408a8023031e1ccc40a80a50edd1ee60a9810701a2189437186188f4f134c26782e705ca072c1ae843e8f3317e42f984cf09860b9416c843b04c61f3407e80928f23117c3e943258bf217cc26982e905ce0c9c01083250f8203743d6870d005e029c3f2478f89c6141a3c5c5f30bf2134c17382e901ba1c3426784c307820f2c1e387c10f5a05e41df839106ad1e16581847c8df71bec32a4783899e0ba4172800f02191dfe20e87cc8eeb1a8c31447738fee0cdc451403189e600c2361c5f90be6083c293412f853e04ba286c2670b3512d625a850d113a0ce445044f58bf217cc36184ef09e91b0e2fc85f30d861eb23b4c2e705ca2c9a31ec4f10c791d3626784c305d20b9416c8b11003a05320a1c62f02851d26038800c8e5b041c38e812e8daf1bb436b472b80c22cd2287c4e70ac512d6286833b09690ace2fc85f50be60acc28787da8ccf0b9c16f81f50566199a38fc06500191c4e06f870c8e171bfc00644f589ea1d72384c4e7030100ce3b084ef00651b0e2788748806300c43fa46758bea17cc2fb87dd0bf21f6c26984cf06be1ec4277802f0fe915ce2fb85f50be61f742b987ce866717d42f984c305b2) (q (ReplayFast.packedGroup 6 0x2e62fc85f3099e130c17482e505b2043c0a487330222044c3d087d3025e0ada057c0930bea17cc2fc87db053e12142fb87d90bd6133c26484c305d20b9416c8549088602bc08781490e66044c3e9847d08f216b41f085d50df2181c34c82d1080502be2f985f70bf21f642fa87db053e121426782e905ca02e2049c5f50be617e43ed829f090a17dc3ec84cf05d20b9407b810f015e00ac04987c701730adc221815104d603c405ac1070e3a04aa049c0af01ee17e42f980930fa611c40378103099e132420885f90be61c0c26784c305d20b9416c8013001a0074010814d086a1ccc3e680fb056d02be2fc85f301ee043c05a80af0f8d02d62f985f70bf21f6417382d905be0b9458d871504d6111c26982e90156037c38685f50fb60a7c24281510bd6133c2a480f104aa04ac302862d0c461b7c30381070b361a6401784ed080a1eb417a835e815f17cc2fc82e705b20b7c172810316361c5426982e90156037c38680f701261f4c238806f0e06133c26180af001a02d405c802d0eba0c9421a81e50f9a03ec39940b98be617e426982e705d202ac06f870d099e1f8c32980771662197205ac5f30bf20b9c16c82df05ca2c6c38a84d305d202ac06f870d099e130c3d6843f005e0c943f984350efe1fc2057c5f30bf20b9c16c82df05ca040c58d871509a60ba405580df0e1a03dc04987d308e202bc3d6802f01d21fca057c4cf09920c14208409381ee01bc2fa85f30bf21f6c14f81230e0617dc3ec85eb099e130c17482e705ca0b7c16c8457012612c425984990936125c3e087330f9a053405180af017202d41d9870d0ede10d421d82130ada047c00683ef022a032458d87150f4e09ac27685990b0a1b7c11886050eee19442a580ef048103260a885f30bee17e43ec85eb099e132417482e50056004c0678109082a186438a85430c0e09ac37085968127115c07b806f0246047c22b80f700de043c0818123015617e42f98703099e130c17482e505b204740a6810901921c5407780f10eee1f1c118809301fa1f342fb85f309a6133c26484c30b0a10ec1d9802506e60cac00683050739079626182d905d205342fc85f70be6133c3a6802500461c5421a85830f31032605585f90be6133c17482e502121fec38a85f30bee17e43ec826b088e17d43ed829f090a054405585eb09a60ba4173812b0c561814311869d020e12ec01580c90e2503de2f985f9099e0ba417282b7020617cc2fc82d909860ba40a480f70e6504be2f985f905b2130c08182e902921ccc2fa87db0bee1f642f584cf0992111c13580fb01f21f3404983e9086e11ec2b685ad025e152c1188776825f0a7c24285d50dea165a081c0ab0ffa17cc2fc80ab05be0b9c08181f50ed6078c42f410383ca040c30286970bea17cc2fc87db090a02ac2fb87d909a6133c26482e905ca04bc1ce82f505fe1f1c2a48443080a0b4607882b782121c52097c12f03ca05e400880ab0ffa0ac605585f90be61c0c26982e905ce01dc38680db007a0a5e034800c84cf13a4189421787320a020f2c5f30bf2211410b81e50eee03bc14b42178bf217cc2fb87d909ea142c43741e5825e00440af81030c0a192c2f985f901561c0c0b5876b03ca0074159865d04ce00320f2c5f50be617e43ed829f0156134c17482e701b61c3403a821703c9099e05584d3099201ac1cc412f8bf217cc081860504aa1f1c315812f04ce17cc2fc82e905ca133c086871501de1ddc26982e70156037c38687ad087e0adc0b580750ed504be2f985f909a60b9c17480ab01be1c342fa87db090a0544264812f00ee19741ce82ff0f5a17cc2fc84d305ce0ba405580df0e1a133c172810d0fce00bc38a42558be617e426982e705d202ac06f870d0d2e18ac2fa87db090a05442fb87d90992152422182b1025e101403b82f504a90ac62fc85f3099e0ba417280f105610ade2f985f909a60b9c17480ab01be1c3426782e50fc600bc158c10d0e29099e2f985f909a60b9c17480ab01be1c3408186050d1e18ac2fa87db053e12140a884c90986099c17a82ff02f201dc1e3812d0712043c5818361102211f43c842678be617e426982e705d202ac06f870d09921ff403b8255873a1972081c5f50be617e43ed8151015617dc3ec85eb09a6133c26482e905ce188c36f82670eee2d0c38a844704d60414081802b01e2037c3e3870d005a00bc3ae87ad056e05ac3b5825506be0ac420a425585fe095215bc5eb05ce0b9416f824f039a0ac62a184ed0b35099e2f985f70bf21f643118267052f2d0c38a426784ce054422380ef0205095628a81788487215c42a41158bee17cc55340ab8be617e408a80ab0e060a6210cc1530e59084626982e905ce02c406e41158be617dc2fc87d916861c5400a80170432150c13584470bd60b9c00782e507820734276859b0dc2181c32f86dd0c1e195426f85fb022a1ccc12181850422024c07c82b704a908662fa85f30bf21f6c2fb87d9099e132417282df0431045614e80ab0be617e4381800d002e00545a187150bea1f6c2fb87d9099e132417282df04320b4456c85430be617dc2fc87d916861c5413584470bd6130c17482e705ca0b6400783c1039a13b42cd86df0dc21814303862b0cbe084411c81490be617e45a1871502a601cc2fa87db021e04545a487208423090c2f985f70bf2) (ReplayFast.packedGroup 6 0xf62fa85f309860b64174814d0e6a00e438284d3106e22b44378139110600340378176807300cc2fa85f30bee1f7403d85eb05d2133c26182d900821ec41e484ef088a032c0158021029a1cd401e88c1106e22b4437813f029e1c5c01c803f0e1e1d8410e82690a621b1436386e502c216620a7c14f0bea17cc2fb87dd088a01ec27783c9006617ac26784c9098609ac07d87cf087615b42cc86e10dca1b9c37186c70d461a7c33e862909760cfc08383ff05ea063e20a87c8807b17d42f984c305b20ba4065814d0e6a053c010802b00f617dc3ee80410f6213bc1e485f90bd600f4285870f007e087438b85310bea17cc2fb87dd04d6111403d84ef079217ac26784c30d8a1b2436386a30dca189c33f8599020a0cf40b0c56d08460582065c07b0bea17cc2fb87dd00821ec427782e909a6133c17382e501ba1c3c0858717005e032c3fa4177916a0efc1d287c2819717e42fb80cb0a1501062fc85f50be6134c26182130e1e182c1cf8323077e01040c78b368083182c191807b0be617d4109870f079a08740aa85f70fba17ac17484cf09860b640158043008205343b087170e6a13c413484470a621b1436386e50c4e1664082856d02ed063e0fb82130bf217dc26984cf05ce0b941ae835709c214240c781c30482095414e8af30fda031c402429d8fe2031c40542558002001c0f68391013509064178af3104d085e36486a30c39084e17484d305ce2b7201ec5f90bee0ba426982e701ba00f401d850a819b08741e680cc83cb053409f873482ef03ec0b0c43b0f9d00ce2f985f500661c1426e412581020032088c63d0ec1043e080886e817317d42f982e909a6133c173835f0cea1ec438784b5004a037203fc00d00fe0204059c0f90ed902ae17484cf05ca042438b408984d209ac3b080510e2d012e1e484ef088a120a019c5f50be61c1427284e709be05dc05c80330156157c3bc804b0eda1bfc04487230e1617d42f985f70fba01ec26984cf16861c5c077885309de13c43d8876100860d7a044c0330bea17cc38282e909920b7c044809502661c3c006811108e20dda025c5f30bea02ac2af877909ce137c05c803309ca17dc3ee870505d2134c26784c905ce0b9416f810f009604cc030800d0042007c1aa81c50165043e2fa85f30bee1f7426984cf05ce0b940e6835f01671d8427a810e809702e427384df0066077427284d3099203e41ca8065012e17d42f987230156157c3bc85f70fba01ec09287b109de2224429816101de1d8402587168157139c26f80b9006617d42f987c9016602aa092c4e709be02e401985f50be617dc3ee807b007a013c05587610abe13c43bc810f82c2222207cc5f50be601ec076c5130f7d02e6272810f024900ce2fa85f30bee1f7403d82e705ca2bdc3c1800f0f621c5c0e680328167137c27385f50be602cc01080b901da1c3a059c5f50be617dc3ee8b430e2e09ac0a984df09ca150c03d84d3099e0d543d884b5079213bc00e885311420ff419940ab89ce17d42fb84df09ca17cc3ee870500f6134c267870b001a1db405583550f6213bc44481e300c62032055c1770bea17cc38282e50bee15941f784e505d2133c26484c30156019414e8061021202cc39a847d0e2e03e42e482310f2505de26f84e50bea17cc2fb87dd00f6134c26784c908221f240bb84ef09e21ec43b0835506be0144027802b0e2e1c3c0218049043a01ec1e685f50be617dc3ee826b08861c1417484c905be02ac03987b901e21c8c0e8cb3d026505de42988a107ee22ea0a1c58701f904be26f84dc822317d42f985f70fba01ec17484d309860b9c17282d90172044400f801d038a0efc0a687610f861cd427880a7106d048e3648530822301ec2fa85f309a6133c17382e5039a0d743b0803180621ec205cc5f50be617dc3ee807b05d2133c17382e5004e00840e2810b0ec218f438b40ab815602e41778281024613942fb85f502221582096c07b0bea17cc28880750e4504ae1778013068e0c42092c2810247134c264839c81fb17d42f9857301fa1f3a055c10f01720bbc055800d02ee17ea07ec0fd10e50446184800c821f0b9c16f84e703e9040e4068883024a214a07bc2ef07620dd205cc0b901ee0a041b6860a81ef134c2648216817307440a140b580f617dc2f987a509e21d0a057c4e509b902ae17382df03e901ee2fc85f309920ba416f80ab00f604dc390409380da003203dc0ab0be617e426982e905ce0b9416f82d9020601ec06f8b1b0e1a1c54087817900ee1f8c08087fa80f7024c05584d3099203dc0a885f50be617e43ed8485053e00ac05787c7017202d409680ab0e06134c17482e705be01dc03d870d0ed6036c00e81f500d20044006410f8992024c05584d3073102d604980ab09a6132405a80f78732197205ac0f70be617e438185f50fb6121414f802b015e1f1c05c8b430e2a17dc3ec844704d602d426784c90a86105417280ef0eee0b7c12784e900260dec1888413012602ac2e980c90562204414784730b9503de31586050dbe17cc2fc802b015e1f1c5a187150bea1f6c242829f017217dc3ec844704d602d40778777012602ac2f584d309920b9c16f859b073205e415981f502d613d407b8ad9101d03de05580930992134c1cc817905be0b9c15981f500220ac2064c87f07061ffa05ac1510169)))) (q (q (ReplayFast.packedGroup 6 0x13c43b081cd038a0d1c028804d082a1c5c03bc0f30f9101d601885f50be617dc3ee807b0f6213bc03a807700ff00cc46088890bea17cc17282df02c101de03d85f50be61ec41e485f70fba111401e831709de0cf433f86a30dce00c401985f90bd60b9416f850709c2093c025850d0ef101d62fa85f30f620ba426984cf05ce0b9401580dd0e1e00bc085871680930bfc3b48280807301cc2fa85f30e0a134c264807f073a1c8c03b87be8063057c01e8039006617d42f985f70fba1c1403d85f905d2134c17380310e1e037406d801100921ec4277864700ea1e3c042407589d204941884049806617d42f985f70fba01ec1a3834f009e02143b084f1118100c601e80330bea17cc2fb87dd00f60ba426784c905be00c402481370e4602241a3834f082a02143e488c110aa203c07a84f100ea1de43b0816b0ed902262fa85f305be132417480310022012409b872300f6031401c85f70fba1c143d8805709de07040498102809300ac03d83cd043a055401e83170bea17cc2fb87dd00e6034430f861b0cca1b1c35286810c4e01243d884ef088a0cf2024c02b007a00cc2fa85f30bee1f7403d85eb05d2133c26484c305b20d1c1a784150f92110c02480851076230445184f107fa1d8425d80510e2e09ac0f28104810b17d42f985f70fba00cc26784c9082a1f2402483f90196227c450858f158a2292024c8551096090c1fa8ac510a100c601e8039006617d42f9870505d2133c26484c305ca043438b803100e6005403c87b100921f9c42a802d0ec2020c1a2841510961f241fa8851001a0fbc03080650f09020e01985f50be617dc3ee82e705ca090c08a81ca809317d42f9807300f21ec417482e5099e043438b80c5007a00e401985f70fba01ec26480490e4603c43e48415068a048c08840798be617d417482e5099e043438b80330bee1f7403d802f01121fdc06587e6806317cc2fa82e905ca133c086871702be00cc03d84c905be04dc041872301e203bc3e48779082a13a403c807500ee1db43df816b05fe1d84380803080f30bd42fa85f30bee1f7403d82e505b21f8c044802d0f621d8417f8801050100f601e85f30bea134c01c87050bf2130c2928749077d00f603c85f30bea134c17382e9007a037438784cf09920b9416f810d026e1c5c3918085003200fc041c7fb0fce031c40a4079807a00e42fa85f30e0a0ba426182d900f21cd40a58083167901e62fa85f300f21c8c03984d305ce0ba401e80dd0e1e17dc3ee807b099e0b9408687170106021417a80890f620d74270808f005a1d840918815109a02940538af315562122047c03d0be617d426982e705d2037438780790e460214267807b0bee1f7403982e5021a1c5c17a80890f620d7427080830bf21f9c09185088113111c1e6821d02aa13bc01780d1067e187c3328680810b17cc2fa82e905ca133c08687170066134c2648357082a1ec43e4802f01e21f9a041c0330bea17cc26984cf002e00541ab804b05721ec203cc0390bea17cc3828079001a024404780b280f317cc2fa807b01060214076876c809317d42f9870505d2132416f81d0807b00e42fa85f30bee1f74382807b05d2134c26784c905be00ac01e84ed09de13c43d88761029e0d54028804f00921c5c387815304d6111c1e6807901a21ee430e861f0c361a8c33286c70cc61a94313810501120744091c0330bea17cc17282df0e4603c407787c90ef20bfc127816b014102262fa85f309860b64174814d0e6a17ac26482df0ff204dc09e813f0e460b4c09484ba80f317cc2fa807b0bee1f7401e84ef0f6213c43b0804f0e1e014438b804909a6133c276835500720ba426482df00e601e404481370e4601d4077876d02d61de2044c0730bea17cc2fb87dd00661c1403f8723025a01dc3b687bf02d60bfc3bc87c90a9a215203fc2e909920b7c049813480f301cc03d85f30bea17dc3ee803d09de1ec4278876100a21c5c27682e705ca071401f804d806617d42f985f70fba0454121403f806617d42f982e909920b9416f8137049e1c8c0778778807b17d42f985f70fba00fc044803f029e00f41a9804d0be617d403f870f02aa00ac09186a30c3a03440bb86cb0cca192436286c70dca17dc3ee85eb00f21d8402881c10e2e111c025859a82ef01ec2f5853080f301cc2fa85f309a6132417382df034e057c1ce81f50f7e01e43b64123807e00f41a9804d029e01ec2f5812280ff00fc01c85f50be61c1417484d305ce011c03f80da809b00ac01985f50be617dc3ee807b05d2134c26784c905ce12e425b83cd078a1c3c3df80db009e0134046808b00e61d8438b876d0e4609a414d821901e2063a01ec4d3099e00fc1aa801300790586429824f047a1de20a7c07b0bea17cc10d821d0ec2013c38740cb806617d42f984cf09920bd4200818e809700cc2fa85f30bee1f7426784c905ca0b7c127841500831de42a687c8807f17d42f987b1005600cc17484c305b2053439a8b430e2e01044608837007e21ba020c5f30bea2d0c38b87b1005617e42fb850b0382032c2fa85f30bee1f74135803300f617ac26784c905ca0b7c12787790082012c42a82f501e6063a065c5f30bea2d0c38b84c305b20ba40a687350f6200ac019864710be00fc40f40418bea17cc26182d905d2053439a823d108a205401fc13f029d) (ReplayFast.packedGroup 6 0x21f443480ab02721ca2085c10b012104a617484d305ce037400780da814f0a542e440938b1e15ea047c093099e130c17282d90876098c053808e824b06840c441238d821b6a08ac6c10de1029e2ba80a682231174397410f80420032086c01f001904161478238811f17dc04781048217094c43680eb10b502ae0558890818b0df456f408f8bee03143e5808e820b03143d584f10e89040e0b484d9168a18c207ec0fd16b6220207ec45d08b221fa03dc5f70be601ec3eb84f10eb503ee2fc85f500f61f442d9879a81f30df445040f5955a19a2079caff110903c65a382fc81df170c076c5ff0ddd034644a80eb10ed032e06580ed1161032e06880ca81db22ac20f886881a3106c211886c818b17e406240cd81d620d2065c8bd083a21ca064c679063d03163a987cb0f51024e2fb85f300f613d404984f30f5d02e62a088bc81671ab426c40ab84a621a2053c5f90bee029c3c6877b09e21df2024c049106d029e2fc85f70e721cec2778736809320bc41f85f90bee133c26188190876094c21187890f0e13c4277804881472bbc0c440938bee17cc27a875e81232be40c5408f89de1d52045c6b109b1022635484d8810b16ec2db802c80f30b9416c807880ff00540bf407984c608e203bc5f502f21e5c2d8879480eb0d84064845f00b901ce3768ac30471019e19a82f880bb0e0c408405b8f6a1ecc288876480a30174000805a809f08a406d404d85e604841f884ad0299012e1ac84cd06b5010e1e78b2a80830f5c24484d6807f17c4298403d87be036a01cc159026d00ce00984e10c1900c625e84c1073100be22584a907a2135a016c5f30bea02ac0178031005a0074034803d006617d42f9870510aa0034008804a805f00f401985f50be60ba426784c905be1054021813700e900b62f985f509a60b9c174804301be1c3c0aa803d0bee1f742f584cf05ca042c38b826b088e19d427680390dc61b84312859b005a1ec401787ef0196041a016c5f30bea0ba417284cf02161c5c01c86e30c4a134c173804301be1c3c01e86750bee1f74223826b02aa17e402087610a1200b4271803f020d01062f985f509a60b9c174804301be1c3c01e82e5099e042c38b867506ae00c401285f70fba17ac223826b09da00e437186e10b3601a4382804d00820032026c02509a60b9c17480df00d2130c17282df05b2070c10280bb02920a3c0fa81d2808300cc2fa85f30bee1f740b88ae3008100e62f985f509a60b9c174804301be1c3c01e807b079a08740aa80310146133c2648619019e0334017802d0f621d841ce83570f7e0a04012866702da00e2021c0430062017c2fa85f30e0a2aec2fa85f30066133c01e84c9082a1f24021803100be1c1417484d305ca043438b804d0e4603c4006884b0fce00941ab884d066e1ec2026c03305ca17cc2fa84cf007a132420a87c90bee1f74026854d0ef20ba4086871700ee010c018805f00e61c14269800d004a02e41ab87b1027601e43b6870f011603e2026c5f30bea0ba417284cf021a1c5c01987f710aa04044384043807a003c00a8076807b00c402180690079010e01985f50be617dc3ee82e909a6133c26482e705ca0b7c0098017003204dc06f824f021a1c8c38787790e2e03bc42a87e70a9a00bc3e483050f6100f62fa85f30e0a00342f985f505d20b9401884cf003a042c38b8023007a021427085f90bee0b64021825104c614242838b3f03320cc420b804d009e012443281010fd9013e43481010fe10136424884d0093190c0c440438be617d417482e50062133c00e810b0e2e00f404285f70f26050c2fb85f3099e130c2c2843a807b17d42f985f70fba1c1403d84d3099e00f4024804309de13c43d8876116960d72021c5f30bea010c024803d00621c1426984cf00fe0064133800d003a0d72021c049006217d42f98705008601fc4298019001a00745a1804d0fe9010e024803d0bea17cc2fb87dd0e0a01ec26984cf09de13c43d8876106ba0c14021800c809300f401880a30bea17cc2fb87dd00f60ba426984cf09920b7c02f8067026a1c8c0a8804909de13c43d8876106ba013c015814f00a21c3c38b83cd04d6111c067861b0d8e189c08380f101de00fc3e4877905fe05ac14040498bea17cc264803100be0b7c1748088807b00c42fa85f30bee1f74382807b05d2132416f802500921ec4277803d15d20034044c067026a040c391403d8026006401e4083840a076a03ac7c901e21c8a024c34705ca17cc2fa85f70fba01ec03a84f10ec200c4012803d00321c1417484cf09920b7c574800d00ce04d4391810d01061c5c07880ef0f9201243bc4075868e1fd42fa85f305d2133c1728853021a01360878716807b17d42f985f70fba01ec17382e5039a1d84278807e806317d42f985f70fba01ec17382e5007a00c40268075010a20dc27784f10f621d841a381cc810b17e42fb8345028901d6019804d107600c4025404d807a0ba426782e500ea01341a7810b0bea17cc38b85f30bea134c17382e9007a01d4026834f01ba1c3c26182e505b2053439a80a5014e1dc43e183210f9e2cfc07d80fd0fd61e4c0168263031a1d8203bc0330bea17cc17484cf09920b9416f824f021a012c20a87790e2e01dc42a404d80ea00c401e80330bea17cc2fb87dd00f6133c26482e705ca0b7c127807f0ef2)) (q (ReplayFast.packedGroup 6 0x17e42fb85f50f6e1d2c27887ba89e713cc0b2466180e207640d3827d08ae170232fc8c309be231232ec28f0241191632280488cb701bc23881a68cb301c40ec465780e2076a32ac065072209522dcc3a50b71032e0658aec857b009c0f2407f83da01fa0a9c2bd02a5192e008864a8c1722e41be88a687970f2c3054653853e04b2328c8b301ca213a053c5f50be616bc053863c8c9b067c0c3464b835a05fa324c23d02cd02ae0248ac50992130c23b80ab08f103ee30186b8816b0944042c23b046901ee07d80b5010a01ea323c0210bdd03ee2fc85f70bea03ec04285b10f3e1e8c278874081f717d407d864709e21d642d9873e8c8f17dc2fa87d50b661e72322c5f90be60ec429240938a6e024a321c53b07ea0f9a31fc02103c902e605c863d918a14dc29d88c7158a22fa319c63d118e2b1445f853b0c6518f629b863395b22312318cb4705f518be317857c8af315e4317c123016518b614781da8c57022415884fa8b732bec1b245b586360b4c33d402d8b6a16e40164629803e064a061c3350185189e5b4831a8187030c18d462584e605da311c0070006036c06c822d00b1187e243847c8c3b009c0cb461b88a21124194461985661aaa27bc58f09ed185e26d800c8c2b03944994613838a04442248415097a10ea307c3f30435183627184dc8a930df42a4460981c6278a303c2f316091816154821f05d5169e2e785c90916169a2ffc58f09f515762ae85cc8bf70f6459745ed84920faa2f5c455021117a6091863e8bc714bc27c45dd874a0d922edc33711ed176620d831c8baf0bb426e43d387a607422eac1af032504e619d81388b9709d40e545c3849a08d2050c2ef09b902760508003013916ee0e2821b084a11a22dbc3ab090516ae4b080e7129d16a60c6850a8b4f0aac0d245a58a42142a2cdc27302e516661d5834903a1165e20681c48b0f28cc2b9c0e113cd155653f80e71491153e1be854d8d560a6c343866f0a930d9c22b81c507e60bf21bac253031615f40fb83748a6311cc0e2451192ae03844a0450d929a038449b4509882e086a259c369082e12ca27ac2f309b913be0a0815488d3118c23484d689b3112c10d44bb84a604f225cc491038912de20581c4896b103c10d44b388ae04421f1c3e305f903261d280c8896319e418e449d81d2252a24dc0e912a106ce10081b30325126607280e91371125e0b9850a890b004c1a38b2889070d040e84447868a0742222c19d02c9110e1e78266887f094c0c5407380e6022221ac39f06e910ce11f831c880b0df439e440385da138426e43ff86620fcc59443fd86720c721fcc365073e0744198813887e30cec47943ef8b1e15521f6c3a515a20d921f5c287046d0f2e1cf873c864713a419143c787b603721e2c0e914210f062a7851c876708040d481928713031c03e437781ca03a44da437387a60dca1bac5df0a590dce1178b2e86e30df41fb82fc86bb068c0b2435b88ae1732107c20f03250d660fb852f0a510d5e1be8ac906c90d4e33582b30a390cce17680ae865b163c04486d70af50cae2e8852f0a2d0c961498236864700640c143158d220bf2189c34700420152188c38306c90c3e13e8238861b09b41314309874a0c7a182c71102a90ba613a8b1682a717b42f1410782a6041a169c6590c250b4634d861485731b1c32642b78d821b42159c6d90d7d0ac637686b4853f1bac366429d8dd61aca14dc6af09b1055635084ba819f055406740438946010a027c15d009d00f60ae803c852b0bb45964281802a2c1a135c2ed111d037e0ae80de81b3057406c40dd82ba0372099c1590265099e176831081b7057406d413182b204c209ac159026909561788374829b055c0a6414982ae0522121c2ed061d0906176831484370bcc1f6421985e60faa109c2ed06190796177832c83a30bbc19541c585e60fba0e0c2f106e104260ad8108834f0bc41bb41a58bea17720c7c5f70b5505de2fb85a882e717dc2d341718bee16920a5c157029505b62f985e882d717d42ed41618bea17620a7c5f50bad00ce1768032828b01c41bc4143834a0b4c32f86e30c8904fe32d82d2827b067c0c4413b88361164569413986fa0be209bcab30c6502e629e80b8825b1a9c26c408380d2020a085c60106d2115c085811185e60fc2085c417156d03ce5b4831c81a32b3c1b440cd840a008c0cb40cb833e2232061cb6905f102ae14a85f50be61722026c069018501262f985f90a4e0834269852509860efc02480ab00e20ba416c8471051e0132055c0ab0bee17cc26784c3156102ae024828f00f32aac03c40918bee17cc2c2858304a2105c04840498be617e4292852703ee0e7c55585f7009216142c18251082e2aa4048887d01ce21a2024c4d30be617e429284c30a4e08341df82f1015613745818aab099e0b9416f82d90876098c1f682350abe0124271824e811f108c18f40498abe0ba459a80490196034407984c3099e10ec04780cc81a30b9c1728173038903362fa88ad1186220c43788c10272108c2e987308197134c267830306a9012617282d904c6012441340ab8bee17cc26784c3156217cc2fc85250a4e083458182e9166a07dc1cf8aab019a133c2618433099211ec06580ab117a231c439888502720442066c0cd103902ae06582e505b2098c26784c3086a02ac08580d08157) (q (ReplayFast.packedGroup 6 0x1794292464b840e14a2322c23d0aad18f63f4819d10b918ce2ce85628c5f174c29c86198c321472060c27504da065205fc0bf000e030201cc11b091a00e230bc34f004207421efc05300b20f7c027443d846a0a8411c4439843a0f3401f42e7887a12fc21c418d84de08840c681ca829714dc31741478296051c11c414b85920b9c0a584a7022118460cb8195046a08e4160822104ea092c03d460b88a211240f2460588560cba29ac1a7074e0ebc07c81f3891a11ea0f8c1f103e601ea1e9c53507a62cba107c023041d18061db825482e311340b845f98c2200d20d6c1ad0022007c27185d50302192c2fbc195058e09b401645f589d206022f9c48b02d514660f681d703b2044c28c45bf858e0afc32b45bb895e16ce165816c844b14942968225165d16be1e581450b5b0744197835589420d522c0c37f05f1146600a81ed00fe133c28c81828abf07dc0eb4519854214622a5c65903ae0b0428cc22100f513c624a803889af124c01c41bf802206fc0c044d386760be2267c1ed002a01fc13a8182899304440e284490875131e2e985be8987009c0e84469818e00d221bc48f01211046013832e879701c412a439b835a06521cbc39b098e0e5a1e0c44d031d040619b82f8806f040401b432780d20814011832701050e662378110871f076c15181d686e707ec117822b06cb064c00381d686ab112c020430b804e064c18581da86870e3c1a18090864f064c185c1d7057e0bae137815c85d3076c0ae81d685cf0b24256814c85cb0b0c0a6415d844e0a8c03d415b88020bea05dc023017505660ae815b003e0044172415782ae0564147811a85cb06b402942df82ba055c05dc20501750b662248211895202420e7c5e50b05070e293852d06e6064a0bcc46f034d046616184a7023205220bac24d046505be1568132826b15fc2cd4129889a05da090c4ab059616040b640fb834213ec07d81888227018c0eb82c103b103f6244848f038903e604f809904520372065c06507260952016c02d0c0902e601685ba816f00b42344041805a0102017c02d005d02c60168b24815700b417440a7805a2cca048c02d09ad01ee01682ea80f30dec1cf825480ef146428b81dd06f6198203ac1a1030d01ce00c817e80bb0e7c56b405b8a7a022a024c53d053500b602482ef005a137202ac06d024100b6016864500aa22dc02d8ac50ca1016e322802d00aa22dc2fc85f30a4e07dc292839f09a6130c1df88a90d86024444940559556191401688930be617e429385f500aa172445c853d03ee01ca02ac645005a0a3c560402d8bf217cc293802d041a0154581807700ba04a402d405580ea015401680630bf217cc292839f0c8a17d417382e505be0b642e481d9111a077403c865f1186138430588a706ca1a0c5708ac70d7605a41e082fc80f301542fc85f30a4e2aac44d807505ce0b9416f82d9111a01240fb8525073e19140cf864d15da190431e868b09ca182c1b2407780ea01542fc85f30a4e2aac02481f70c8a134c26482e705ca0b7c16c8077072a13842728b03113618f406588c280eb00b4031864509a6132403a4055805a018c32284d30992015403acb15002a07b403b81d880ab17e42f980490a4a17dc03a805500020c9c03b858300f1016e26482df039e0a3c099809c80ab0b9c55582e5005a016c00781c3014e01d42d680630bf217cc293820d0092149432285f70bea133c26484c305b2053405883210a1613ac05b8585158a02ac208865d0aca03f4118807b00a902de5558645099e132426182e505b2098c21b82350472157c147847d038902c6016805b155601242fb85f305ca0b7c16c858303ca098c57b84df049e08d203dc07b01f1029e0168063009217cc2fc852509b617dc00b80a70b060c9c00640a780ea00b400b807900ef00b403180490bf217cc293852509b6073c2a5810f042101d62d6805d8bf217cc02485250c8a17dc26984c906f60e5418384e500ba0c9c2c1821b01720f2a02ec4d30c8a13241ca830b00b700b4031861680ab17d40bc87b50b6601da016cb0300ba1324261864500aa11f42698399016201d4016805a80eb01d402e80a6805b01742f985f90a4a0e7c016873c816301d427184e709d2017426484c30c8a015423e84d3073217e42f9852702de073c053807b0cc9029e02485f30bf214941cf86330e7901d602e84c90986191402a847d05be04d426983990bf217cc29382e705ca0b640fa805b00ea2234443881103c6083438d814b02261c9a03ac2df05ce07d40bc85f508be16c443a876703c61ffa02dc5f90bea016a02ec0550be617e4292839f00ba01d4058836909ca0e0c40785390c01015602a82df05ce07d4036828f03b1015632284d309920e642fc85f30a4a0e7c27484e709c602c40bc8055014e230446284f10b5e1cf2053c0b700aa191426984c9073213a405884f102f2139c2f985f90a4a0e7c02480a70e7902de27480b109c617cc2fc8525073e230c29c873c80ab2aac02a40b185ce0b9416f82d907060df4403405582ea138c27485f90be6149c29284d3099e0b9c17281cb0cce0ef405b80b106aa042402a466789c60b9c17281cb02ea191426985f90be6149426d84c3077e01b408746658bea230445088830ba60df422f87b48a97018c04d45458a8a152c0968ae102cd198e1bf873c89e3) (ReplayFast.packedGroup 6 0x9640848237057e009c19083630139132e10d8111090e1052053c4db004e00340078235046e0afc12c809d813a132c26a80a6854710941a682bc814f10ac21286a10121027601385990366037403d80a705460272280c027085e0af420885010a06160c2918192893b24d4070894a893707745a7444581fa11141ca44978916053a235c0e1102d0e3e103838e83d30a0c34881e8888b133429983d7092d10d619b88d483d30a0c0eb81e900f50f8e06583e30d46054c4d28027127e10d44ce823d06fa17f40cc8374886b20cc210c02700ca0c5220cc81306290f8e0a983e3134a055449f43e381961b0c24d806501d207bc352895a878717942c2438583ba09f432c4375840e064a1b8cb4706e10d8e0dc8058862b0ec41bc85ad04a907be13082348337022c31c819d088a157c5764155847a1b220a9c49d12e5041e243848f034d032e0f7810701960c541f9833d0336054c0aa818706ea267c4ac82f509d60df414d868b01ce25a41b1846a86eb032c18a81ef0336054c0c383f3080224c449e821b06c7071420b845701660a6c04581230d16180c1ba839f069f0df41b14093833e024a18ac0cb0d9a0f8c06586bf0d9208f449e41418d7e2642049c253031217a404940cb820e0bd403282b902820fcc0aa83b101960de4275833d083e0ca42508315030d0cf641c840110250c5604881f9884a086a0c3c1870d8e26920c3c3f5080224fa0aac997080224ea0a0c10707c607bc17a81f9062a105c21a818712a2094c2108419105220b414d808b01e219bc30182fb03120f0c0ce819f067a05041c28154830f019417a83b106f2095419484eb06f60d3427e834f05fa14a4292866903ee12945568187008210fc31e44358572019441e89990762032c1bc832909d6107e1a684fd01221294292431583f20c5403280f106f6095432d83b10d590c5603282f5062a107c4c983b104aa13ac1bd861705fa234c3348955033a2ab455f441f816603c4349837b07ce115c34d43159332269c1d8837904aa115c1bd831507cd07e615c806505ea260c411897b0762032c1bc825509d60dec17e866d129a1a4c0fc8417083e0ca44bf834d08ce02420fcc4571302208c1f3897f08ce11bc0488985029e109430d85d30f89041e1f181ef020e07e40a943f78a9e267a15dc335063907e61fb83f3033607e44d2850901660a6c04581230cf2180c18f839f06ea25620fcc3f307ee066c20081f8857301941d4838d04a907e60fc84170846086c4aa41f98aa224c20cdc9ad080225120a9c6c51301052e17d8b690bb1041e08389ad0d7e267c14d80650cce108c4ac41078d62041c369829b0116180c33c86bf046a09440c581f70296108c4a9414b863e10d40a541078db61b6207fc253087e15ec2be818903ee0aec2c885930bbe06740cd81f90a5a193c15c839f0eea1bf4047810702a619dc31080fe8db7019414d866708461b2411e89308db31b2411e89448dab0a4411b46d38d7e26822afc1dd0abd1ac64c186bf12fa019414d80f10cf20dec12a839f011e2532352c41b0da50f8e0f7897507c61ac4360896f00ca0ec4352825487c725dc1f1897307321ac620089348adf128421d43998d8201941cc86d285b311bc0bc82d906f11546129829b0116052c33c86030bbe0c7c358843e8733105c1cc811112f2115c2e980b3056e04542a8856f0b791b4e14d86678cf219bc33343e387ea1b0403283e28da3114c10d46cf890e0242366c6bf133d1b0e35f86c28d9700841a781e48d8f03a44ac4695851e08da235c21b0222121c22b846b06c60e7c194861b069202420f7c1ef1072018c30e869483df07bc031861d0d8e100440986948d8f1afc031861d0d8d1b26059808b01e20adc31c85570a2a05a2363c8310d291b1620089368d8703a44a946c192e21afe1be80f08d6b116406246b39336174c2ab86d30d9e1b5433782b3161618e417e80770a2605a2358c39f03ee14b2357c39301211ab64a880e712c51aa607389548d4f2554070893e8d4b0dec07846a381ca03a449843f787ea0fdc4a141ef83de1a860ab881701ce206a333c31f00f20bf20f7c0650c3a199c0f7464384b608d20f7c0650c3a076c32c8233041607bc3214695846e199e11a82890506190e12d807a8c3b07a40ff81d685d7139c175454b80e2152a1a1c34106850c2e185861c87df14dc1f741c989ce199a0e3c1c905c2071a138c27102110c9e19380cc8737007c1cd42df80d20b7a05dc069017518b6103852c80ab0a3c02a422980da18b204ac2ad012906b6229822882b305640d6415780da055a09ac44d0269124617884dc87c70a6c34a866f0cf2106c18f864300f20f8a157c2af090312440b5447f890212f423f469f88460c7234ec29f0aad1a6e03281a68b9f17942e7468180d21a0234cc42f02211a5e1db83788a0f103c0e2449f89be1674283425788b22b7a0a9c49f02a504fe09f86fb04ad1a46100807a891b1234099416f891a05ba142c285046d1a3e14182368ab30cd42194095812a13c2114c2790ab2063a06fc22901bd1a0610681da8cff07941e8832e8cfb069c1e783788ceb092411b463f868e18fa335c28f0cb1199e126856883fb08240fe807a8ccb08dc136823885d70afc0c182eb0e110b661e780fd02220b640e2466184be08e232fc00f157919760f181648ca3))))) (q (q (q (ReplayFast.packedGroup 6 0x79c0dd817e81f3093407c426984da09a419e8b0c87ef018c1fb868e88bb03844fa420b890e129404841ff841607fa22dc57b0b22116c22e8a948b232a6422f8a928af729c4534845914cd15be1b98526829309740a4420380e20a2410181da8ac300642fa4211820e08422afc07103ad155e122864282fb0934273817c8aa709842c5430d84720c3411b4551859208e21b2c1a906c904ce24981328a6b0a3c03681d288930a24148816c86cb079c0fd836485d70004126823501f30bac11b40ad81320f5405680f88423112410842fd85fa078c5a84533890e112425080908a331464594452384da09cc2b1451984820d540e244379652099c22484368a2b06740f4408380d2020a002c4e30009144e26f863289e7137c279431380c61872171c0130625034e03782e280af003c069801d00ad14261a680408a070bc43a44435886a172224dc22f07a501160228186838704840e143278762074216fc3b1065d0a3601182df064d00260318518800b0014004849a81070b7c1028083041e075c14681b702b91406224858889e716742b042dd8c060b720bac25f02e9136e548853f08e9135623c853f14ad048e11d81228617081c18544d18b3a159a261c1ed030512762ce8582855f159c1578562893717540d781810bee05fa24ac5690ac209e40944479949a14f45274475950614f454240c5870e078c06243bb86fa11aa1d6c3bb075a0242235c66f0d160fe221ac48b08f110c621883b9065d0b760cf82dc8833156c2e440a7814e1b2a1b5c37906d60952026c11900990dae1b584c306aa10420c7c273031d03461d280d106110f1e168863685ef249c272891e855b272427489cc854b0bdc096413182620a9415681d881db03b40f0439384562cba1c6c38700cd0bde563806682ab10040aa42e388ea0de20e6c3370399048e2e8812285c30cd433d8671063601e403342dd82ca157c32642b3946a138452841e98476059a0e6c6270201061e0c9819704de07320bcc19f0c9104d619b831a818b0a6c355812d0cde0acc57080c505f100de19c85b5006d0316279851a806f0ce40d18036813b0cd45708ac7053a0594033851309f1025e04b809b092a04ca03bc09d00ee04d406241538946187a09ac06302a5029e0138617037218a40ca8135014d054e01380c107ee093a07bc331082e0af2062c077013a018c07b815307e6071422b817909a20e4c062819b03d10316062897c82f3086c212842b038a11840bc82dd05c6093a0bcc065075e02441d3825482a708ec0a980f7047601940bc8393030e0ec412a837b0bfa067436488d6830f1b244c040f7830e03dc17b41538d9a1b2436040f7883203dc17083c700ca066c0a942e191a60fd446b40f78832054c032823b07ee093c17082e301ee19c431c816903ba0764335829107191066032839389b6191a1c6c38d00020c521c6c41906f60e341c982fd01ba04cc338849b012d106629a825481ef0bf41bd80f6858f0a2411c82c703b50fde14182a9855207621e3c98107ea25fa0a0c097078e027a03bc09d028201da1ccc279031d050603182f5028213aa1c2c93b01c225421b1c33508690bde366823b0d9212720a0c38f02810a7e1da816c828709840c84141849e06dc12c80ff840e0642065c2830552196203bc09d019601dc07f83f701fe05040a1823b025a2b840b481dd04ff018c134c29103b1050e20083f3038a115c11d812d01662b8408a816903ba018c0ec827d03c2251a0a0c3f3038a115c268412382d21474159863481ff0fcc10d81c508ae105c11d846f028203fc4cb899b0ba604b40598ae1022a05a41c285c081ff0fcc10d8417038a115c237814107e60714032821b0942105c11d82f509d603fc4c08839025a022c14d8ae10c0619e40b4831f03ba0e7c12a81d7075e07dc4ac8427087e26b207fc3f3080208ec10d81c508ae1284238846f09da050c20b812d0166022c14d8ae102460454301867902d20c7c0ee8065073e095432c827d01fe07862e985c081ff105c42083af084e257407f89b08287105c410882512be26142e9812d01660a6c570829f022a19e40b481670aa6170418e81e103be09a413f8337028505064ba896f12f2174c059829b022a19e42e0831d04fa0bdc31781dd0cb101de04e80cb00ee25bc4cb8141105608ec03282d90d6501de065809d00ee0d8c11d86c90d990d8e04e823b12ea0e644bb812d053e13442ab84570ba2174c1b1897880ef032c04e823b02f2019420c883905b226bc078812d01662b8435d811502d2144c28a80768833027411d86c882f325d4032812d158e0a7c17e855706f6174c0bc897883ff07fc03d433d858e00b2065c6a30d4d0276065833d01390f8e4a180e112b10ebe1c686ae872b0ebc302433d867a0e520f4c8cd0802235a04ec41903d20f8c04e80ca88431094305821a8833032c0f48065004e1064235842089a303144b844cb88be2b7a108c3790cfa0842222c4bd097e10521b1c5e50b8d07a606583e306c60bd411b823504b2132c15f84d103d10d8e1b184d1072b08dc11a8259057e07a603181e886c70bd41b142cd859a05321b1c1ef0ade184a053c3210b49027617a84eb0a02009c11a8259013a111407e8503072a0f3c0e8409d85ea0a8c2658235046e0afc12c80a70c2e0272053c2f50546132c0538003046a) (ReplayFast.packedGroup 6 0x9840a18301046a08e413a800705120ba2197c5bb065d15fe13e802c84e7180c31c842083b301b416381d88253086c11a856504e615fc09443898ce2152208cc26f04ea08d206cc3db01b102fe1c381e307121972046c07101b617541db8681041a04640eb808d017d06c60d886288ceb0bc438f4469867611a2336c2610892199e0ea80ab046d15e62c785370af1173e1f5823504b201ea21ac2390b9a08dc155826d00f50b7631c82dc886310c42f284350b9d18ae230809086570df455c82f907e60cc419545638ac615a42298624899714e4265460b833a176210fc21f0446025a1d6c4870c160eb204dc09b046d068e0d18166865b14dc19642fb87620bea226c26108990a5e0128296815b001c05643ad804e0eb20d6c36d035917ce29d862a8adf07ec2b7417f802205fa268c2830ce9020e0118082893b137c268421784de085a228c3bd0be50e9e15383a685831144160441f8692107a105c451085e0d2424e820b022101ce03d81f1037a01ca1b8c53f06e1196649880e3129117262e684a50b91194e24484a1012115760718a088a6326fc24fc0e3141d0cae279832b093d12c6217832883df12c402440c183de0984060443b894210ec262847c879b1694134c2690da90766036828f04520f340ec4247848e092c03d432588e614c419282930ab901ae03580250629193e50380e3136d191e03d81f1037605ea321c28f005917ce01281d0878f13041e345c58ce218e43348aad08430624205c0b502cd0fbe0138192878f0ed411243b98d3e19e402442c9859201ea1d3c5c50be50a860cf85d8832f150409640c1818208e20cac3a7078d03060ca819701820a8215fc42b081602420b7c5370ca60fba04dc2bf0469026604c816f01350bee16f800706520b0412a4243843610ac0e280070842090c230834101210aee19a82fb05750eae1dc83aa8c7b14e414d4635894211f2319c2610b1118be3158aa10a7a2a7a315c5410a7e2a92313c6271536150454b46278a7214ec54c462193da038451c46138c2618764e680e11411184e07380eb1465184607480e51365183e07580e301ce26fa25cc0e1139d0db612c84b88487001c001824306da0742135c42f07a10796197867f0946121c305809081630d14270842f03ca0ca4000826b01620442002c4e3000a137215fc2bf03060604137815c8a03114c28046058a6e0a6a300c3a5063503b629c80ec8bfb0a44016c237005a08e22fbc1c50436118421380908bb70e1c08045bf8a6e163c31545af876216ba016c26d0cae19642df802c87e30fc419a85da87e30fc453a40f1870e03c22eccafd02cd0bf61c382fc85cb044410d845707e62b3208ec11d05ca047a2dcc529059e14922dac5b50535042e1d2810a877f19bc1df45b58cf219bc18e82fb882e183c17d4533882e03ca28cc21b08ae16d226cc3a501850a961be82a488330df42dc40798cf219bc18d807905f10846238821102210f4629981108207078c08140f3866a03cc03343bf8d1615220e1c20703860c021c6c29b067212c2108c47100de0842118c33501e60e32021c231083100be25180010086090c1e883bf04361184017448f8222084610881c488730e0c31743cd846e1994016439580da2d041348694845f08bc137807a859f0b3c0b642ff87620f1c205840705fe02440038394842f0afc0ae40cf8872085c06740f981f2170a160c48f07ae0242046c3db0119033e1e680ce85430a84160807a84af150412b44ad8a82116456b44a980da0c2a253c53f047e1762221c4a9095614b2208c45109b10eae1d58090843b10ac04840cf843a033a1d6c4110cfe128c04840b18946121c20383ad012202c422141b5894e12b408841b1836206d403d44db8952099c1e7843682a7086c0a9811088eb136c2a0847482af146410d40f982ae03e2175c15705d514660ab851883ff055c0ff443782ae10da108c157042109a60ab82688417055c105450982ae1422002c15700090c2e0ab830a8013055c004436b82ae0daa1d6c15707590b660ab82d8875f055c1d7441f82ae107a18ac157062907c60ab81f083fb055c0fe435582ae0d522fac1570c210ba60ab82e88a97055c2a5415d82ae05721a1c157068516be0ab85ae805b055c01640b982ae02e205bc157016d01060ab8040805f055c01740b182ae02c2055c157015502460ab809080f7055c03d45e98b4e08da299c157065e128c33f821b08421b3a17fc157078e09541bc82ff0a660ca219ec157078e111c584800706790f1e1a0838b04aa001c0e8433d8a660de206dc06b0d2d023604680de809f036c027833c87130f1c1c4407389d201ca0f0c53903c107a631c81e88bab01ac30045c7840e195a2dac3f315950c9e10381d682af055c19345ad85221a022d2c2910471164e0ce81668acf0004594426b868a09aa193c3271086039c423432781c2038c42c4227804e0c9a0e5c2270395154624784128973091411a43c1849a139c2b342c3866a2daa110c2c30aa10696227810882c305840d28463097106b609481ef035a09341e0821a825305dc09486d0832b065411081968b23009c1008193045e14a22bdc2a70aa705842f9859702d5115629383b902d909de13b8234889f113c22a821a889b16142a98399889a0e62131c2bf04c50cf611181d683a7018c0f681d282ff)) (q (ReplayFast.packedGroup 6 0x29ac0cf825101450f1e12882a1075b08ec36a434f8b4a0c3416b834f09d60de21c1c37f0a990dc60cf8420869f0c3c1bc822b852208dc11d826d0ab6010c12585cd059607fc03d845703aa08ac0ee852902d20e7c31b868b069d0c362d28251061e0c341b88a6f0a7e022436b83ad052209a411b85a700c6177c48f857d07060f9456f437189f20c3c1d6853f0d7e0dc41fa89d68763001c1dd438981d2282a186c30d05162a0a186c30d051629a2186c30f061a29841d4838914c50c362d2830d04a20c3c1d6828b14e62a041be85370c0a02243458aad0bba062c4b281f700d22c321d6c4df06f30de426e43a989be13d21bcc00b04d10c36187830d06f20a2c530437986f214dc17f828b15010de6045812d053618e4563868b05220de411b85490a2a23d2186ca5b051713d4148828b06190e761be8393833e17140334389877e1812042ca1501c2276202cc08500b10de61be802108d50dbe0ce80a286d703844e543598476182a029c80300a50d560ce808b014618e412880850345052e19b814a86a70674044812d155a2b840c4834b816a164a1a1c45701d90d06088821b0b16129421a433d802203e2109c42f08561094272840f0486084c048433b8bda01ea18ac4450c3d0c3e50680e113a10bfe26f80a0821f0bbc08742fb88c6165a16fc02101220eac1a581d085b30cd420c411b873e046a0e7c5e5039e114c0c742d79392038450242cf92d60e9453e414f829e125c25b418f8b06063c2c542cd8bee119c0e242c1854e120212ac4bd097e104a0d3c255034e0ea40b6427789d201fa138c40702d90436009810c82bb005c33a4119823200b2083c091020e17da08cc11905060a240ae854a8487139424a848b0a0d084e1a08b29042600041e78482821309c413b8108844f0a4411c82370b4e09441a9422584a216920fcc68d0711070621785190d3106ae10d83ad0221065634c842f075a086a068c41d01a101ae03583e10c8613ca06cc3e10a821352069c0e9142d01ae1d8806b02890256282849a80d701c4035406f85e204ba035c06f0762095424480d901a601ac23d8229059a0252037c06f0762095424484a10652107c248406f876209541bd831500420dac03780d9032a06ac07089f683570ec403780d906d60c54010825506f6122422b80d305e206ac485890103f20704320866f05f20cc419484a10c2107e60fb852907b20e4c0eb41c18c9a062c47f8251160a242418780ec835701bc1d880d906d60c54010825506f6065419d84d30cd22ab4158811b01b20ec41b580e113c1065651388eb14920cec2698669155a0ac408dc07506b20d1207ac0f509a501be03780d981b20ec430d811b000e0de423383e905f5036606983b101b213040ca81d10962001c16c8254832b130406983b107ba14a4292821b085e0b3a06cc0d9038905b6233862a81b3119c230816c80df0ec41e5806f0762036416f8329000e0f5c519837903560d0c252822481b301bc069833d076201ac5278955146606540d5865505ae2924112891b044e07442558437144e001c01084e909ca0de406c88eb038e292c24b80c70342174c383416d83f2024208dc3b103a20b7c21583e905820702037c3b100de046c0ca816d000e0de412a846708c20d0c0488425065105b617f82430629046e06983b1023609540e0800700ca119c23081d105be112c217839d07ba16e208dc0d3076205b416f8329000e0f5c1bc84670a120b042fb811b044905b606983b1085e10ac212816d03a2001c1bc865305b30f642dc416d88560d5416081c480df0ec416c816d06f2001c03781d105be127416bc1ab068612ac1e3416d85b2034c1d884890a3611b42b9819503560d0c0488225065210a408dc2cf02da14a416b85fa812b0dbc335828f012a046a28dc2d90912034c23d84a5078e06ac24e42d987620f2a069c51b076216bc00382d901a615a429845bf91ea038c47145698b5e146c1d8800705b2034c07085678c1e274a28dc3b10b5e001c16c80d309e5127e070849e873b02441ce84a1038113e607289d889e7039430780e91365138607480eb141112760738a68888f03ac50a4345834213e219ec00300020c520d5c3b1068a13840d58567088d06ae1d8833c819f033c28d41a9835206ac03d432d81c2293a07bc5bf01ee0cb2091c49d024613ca28ec37d0a39098e12683c10b8608dc24e85a304c5154626f80270bea06cc12c825d00f6091c11b82a70ad1099e594855104cd199e144807a85170a2c11c82370596010c2d346298a6e18ba308c1d90bfa11ea2d9c0eb0c2111262d98449047112be2938529095e05b204ec09d0c7517560cf80a28b9f117c07645bb8506199a1d6c0270759156631c86030ab115e63348671155a18e42acc19f081604f20f4c0fb09f6094435c81e904691086096808b15c2180c21042d5846e08e4186826d05aa093a09bc13707f9052e1fa814a88ab007c06044358bca187a1f5c071091d09ce139867a874f14e409643538bbe15e2197c00704d50aee29c8558855710ac20680908253071426f8237074e04a2111c19f04e61714054c67b057501660cf82530bb1014e12385ce807b001c001805900a602a4111803c850f2ae41be835284eb0b5416d8287086908be0b082ab07d50486090832e840301ec2c88201032608bc22a4261840e) (q (ReplayFast.packedGroup 6 0x8bc1e682910b4a200c02d8007040e028e2e480a2816f0a344b2403389be00ca053c2d70016009c17f808514d2029c47a808312ca0c2c1ba8063033202fc49140a38cda0dd2042c2a3004e200c18082590b3206cc05b827500f5015e13e81e08017015c2d9800a801f017421786990436101c0bc861e8017065c005800f05ae040c19980d3032e003c00582f5010a04ec0a7819f02ce04b40598aed01462b8408a81f704a219741a08235047208ec1cc827d09ea058c2c281dd0bbe075c03182f7098e24a20bcc4a5031d053e1878a8b150e14e4121413b801602140cb81c70426053c09d88fd11f214e40968ae102f104ee17684dd033e0d540878059067207a409d85450a8e1d1c181874e84272a2c54388f70a720d4a0e7c25106b1040e007800b032e0b5c08181cf01a729fc540819f01a603bc0968ae10c92274a0fcc2910bd1073e21786990436101c0c784a5039e187a081c05d020507be2a0853b151d065e201800a80b3285c29c8a12801716cc30e830f032e002c52d8a7f06fa01641c98a7280b30df402c88f5004215642bc868d07f101662bc81388017065c005800f05ae024c187805906fa0e4c1198a1080b3016453a4197832e040e0818a0e83cb018c18983f7058e01ea0cbc00b083a0ea40b3c3cb0a72027209dc0e113ad048e32f8966821f29ec29c8a7681df2a1429c8a80812710bc088821b02a6187c0f284b10c361304010835e801716cc007830f001603bc5348a5b012629cc53f819f06fa0cd403380c30cd20e7c15885e30ca1040e07089d281df003c00584f509d61794021c6d500861692005c00f0016034e14882370bca169a049c5a5052209a40038430810b003c2f2805b845e2c02005c00f061e167426f83a914d2296c26e800b00b607740eb81f7010a2ab40c582510785021633486bd0655016e1be812307e60a1c5a985d10476144a019c3790b49003e02b8085020607e416b800f061e00cc0f780d3012603bc02d8603157e14fc04486d7032e0a7457681f71422284c50584f70b1e04ec20d852f0aee0e7c2ef852a81df067c1e24093951e29ec545841b0125034e16b8033061e003c08181f903de03bc069805b0c7205e41a38021021d024e0498a1681df0b5c019830f001e040c0fc81ef0056071c0ce83e108fe14fc18780d300b611641b7863904a203bc0b341ef844e094c12b84590426004c29f80b30d26139415b841b03de0ffc1f342b786e229d212bc53f05f1089e272822704a6084a019c00f03f20b5c081830f04a6034c072825711ba0dec01942538a7e0d4a109c0e511b907e616b800f0206100c0fc82128487004c1768a750b2a042c4b3417991ee23e40bc88dc84270f3c045863901122ab41098253027a08ce07089d4842728445098179136507e6007810305ae100c0b8847506e229fa0b8c40f096a141c121863482070b5c0b8810304262a22081c17105ae07e429f85a505220944134823700c608ec2ea81031249089e00980210c7e0d1c26d81d083f305c40fc828b14fe089c5404213878e16920fcc333001d05c6201800e813b275c0708a1280bb084c25a400f861e0c340078a6f14e2296452f805d02e229c422c8a6f0a7a21e443d84ed032e02cc5708693013a23c40fc8a650276106c25383a307420f9c2208257067e0e04277409d8a7a027202ec00f14de297c1868a710a7a0c3c52c8a6900ba29941198a6b033e016c0518639081508ce53482f314de29c429e8089156608cc22b8111082e0c7c184839f12c208342968443089108ce29e8af512c21a04097827d01da29b202eca7100ba05c6535819f00b6180c55f8a0880bb29c429e8a0904a6017422b81c502220fcc20b842508560224059836f0dae0adc478857d05be16c42cb8a6d0c8a273202eca0904a629c429e830f06de23c402e8616801f0c3400783e108ea0c3c35a80d2821f043c0e840ef847608cc13e80ef0ae215d43ab81710ea10be60448aad07ad07e630b810f873e12b204ec34b06dd003e007808480b315640fc400f801e015e1b58a06801f0c34187805904a2027452d8475150a003c2ea8a7e801f0dbc47a829b0d1604b456380890dae016c301800f14e606240cc837d0bba0be44b2833100ae248c3318adf03c60c6430c85b10af90276128830d061e0d3c1f4810f013a14f41f2409d95160f6453d819f0139043e2a7853d15160f5c0cf86410c7619bc57081390cba043a1f4c30d083d0f96187839d8d7e0fcc1cbc1c50876086a087c8fd083224a202cc30d021e016452d8a7f150a067c02d860307c9016618783e900b20e5c29e8a7b073a2a2a1cbc05905361a2c045863905e608d411d838315d6164c4928a7511ee197c1be85dd12cd016602c808b0c7208d411d838315d6164c49288f705cf018c209410f861a0c3c1fa841f08ea2a1402d8089025a0a6c3018ab3158e1a2c0078a7306fa04042ee88f512ca29cc50782e70846094c047843f0f020e7c0fb8adb072d003e14d83b1141e094c1b788f50c2e043c1cf800f0cc6248a20fc41d05e604bc1e7441d85361a2c0968ac70a920c3a20cc3b10827003c08743f594b60fa61a7830e87cb2afc50743d9827a2a2a02cc53d142e016454543d7942e12ec54543cf8a6e14f454743cb942e03844ed434f94ba14f42a7430d8b4a0c341a78a6f14be0a2c534853f14b2) (ReplayFast.packedGroup 6 0x26b2007c1810396060a003c047000d00361778021068e04ac171800d07b602043114007800e0d840198085001d00ce003803f030a00cc0b185c3049a139c2b1857b046d00ce003803302be028427481d900b215744dc405981ce0384156403383b200cc2a7816702e60162019c0e701c200cc2a7405d8a6e02e2003c007008f00fc0c280cc800f001c02e8361001f0764007400780ba1a64217821b000e121c10584090245001e1b0805d085e02c434c821b090e115c1358007007e111420a847d008e167c280861b0b0609441cf851f06d2142c3428199155a06220c3c695039e04120b8c53702e101760c78195032e00fc02e836103b2021c00580ad01c626e44e3853d030d065e17f8195832a00fa0c7c36103b2002c0c78172832b06141b081d90016021c16a827d01c6270c2e789c68327067c29c8420831f0d84043418786a610841c1819f123a0b9c47641798a72280a029c05302cf14dc0b3411d80ee263a056c0e3136902ae07189c680ab0d94268807a80730a3c036805509a200e2029ca570a72294a01fc0930356109401f805301560654013830103561094312825904ba048405682db04960f4c11b82a70aca103408e40ad832a009c10040538126009c180825904ba00fc177805309ba02b427583b3067505ce07189c482e314f44d7405380a6024a0b3c53d14a902e629e8a00812707640b3400f801e024a056c5b707a202b405c41678c9e038407389ca807f021401f416385d6098c206840907a2166410e408585de183201fc4ed007e021427680cd007d04761d5852481df0b6c10f40df83de03ba056c407057d000600080ac81b3036423c40bd8ada18a205dc2f30019000e0af8002808f0d241a68046807f0d8401f805303b21824005405b8552093a029c027032a014c180403f8806016c1b080bb017a076401f842f0222054c194845706622b5205ec361010e286201fc0bb00b60d840ec800b05fe039c4318a2d10c228ac514845f0a7a0df42e98ad506ce2b2c22086830d120fec35d81150a3a145c2de81df079200fc2f083048177016c1b08a25010f07640a4405b804e065418081210356109402d80bb010e0c8405e85210b5102f61f7852709fe0282043c02703a2149427e80a0808f0244232821909260472012c2ef052e0ef42288069041a009429480bd03ae0f74023808701bd053e07089de8293039c00540038b5a000a09ec60f001504ee1768af0827303ac005413788e60c94149822f0b99000e2fe8003072a002a001c003026b038c073893082470eac25840cd879a0cbc14540038006033407180e711b62704091863b15c20eb40d14123844a0492066c1230006183c06680e701c6100c09b89b9033a0e941398134826f034446f41238c1e17f40c280c90206100c07380e313720df40e0828a8207039c080c0e31375034e07180e71371000e30786d50b4a09b4128823b079a018c0038003052217640cc81a5007a0f7c0ea40d186fa0fb420b82e4819b17f4064c0e3018b039c4de40bf81ce290a05bc1ff03a902d6128823b0bb1029e2fc8672811f0ce41a24089834211a2024c33700f100de05a813c8067275c29c89da80470384499400b8016098405380b700160c3c011828d006629e45488a15150625ac22c80d0806711d404480c4804702fc05b803302e2023c0058023003e0c0412e801f040e0dd42dd81b08047002c01982ed017e008c05382d7009229e450a8a89059e276401b88fa809302fc01980b702e20c3c053800b05da008c16b809d011618e40648007064e077459d804913650326180825d040e061c022c373095d008e01180cd008a06d40a440a7817e002c05b8094811f0f3c5468539152102260448ab3014e0e940478308818b0e24539408f811e106c50740bf880600ca05dc1730b3609e411a40b78146002a053c61512c9028e2d28269000e0a442d2825d014e08da033c01f11d101264e789db1266108c0648048808704dc1ae40338b6600cc130800a8067002c1878033008629a452d8a7f00ce11d414d866f054a031409c8a73124623d41778027076217ba033ca83014629cc19a837d00ce19a4559869f141d028e54182ef004e0eec14d853709ba2a04115856a808700cc005830f0086028c5378a89016e29e416c828d12d502de04a800a81471874021803301760c3c1cb83f3014602dc29e86be817700cc02180ba812b009c0e183750602081c15e80950242149a05dc00b004e070c0d5404581760814034820f045a011400640b7942e29ec21182c281470bcc5088a751516108c5b5853d00920fc41c18679124a0c24091405384ba0964013820706ea16ec10040438066002c27a84eb09ea0f3414886d50b4a200c0218053000e156c0fd80a281570bec02983ab0b21029e103819301560752019c00b061e00cc05380bf150629a45398a8500921a2c1be85dd016d02fe053803300160c3c05f8a6f14ca29c429e8089156628242118309051a258205fc0a70066002c18780bf14f20df4146896b0bba1a0c563810111f6007c0dc8374817f0c3c05f853d073902fe53d837d142e108c1f6828d12d9029e0058033004e15ac0908083804e0bbc10383750a4e13fc26e405b804e166415181ab05561542019c00b061e029c019805b150629a45408a7306fa181434580830bba259202dc0330016)))) (q (q (ReplayFast.packedGroup 6 0x2045358339007a29b42e1824d04a213442a980a701f500f60098a710a8614e401e8027804e0c3a01ec361014600ca009c01301a900d62f682910b4a1b54126824503f20b2c03d81e7016d004e00982f301c62c1404440138052150c00980350bda0f3414885a50daa09140fc82cb00f6079c0dd81d5034a00f201ac081006a038c0248071005a0fac13e845701760cd403c80e70de6015c4e340498052004c008803505e616542a180810092038c05289148093150c1b08033082e038c04a80d906fe0e9426580c313f900d600982f30022165407189eb127214e408589e5004f00b41f5827d0685004e01480810026027c01385fd0b4a094407189f1015a2382013c0290102004c04f80070096150c0718035014a01c401683eb023204c413e845701520cdc02486b701ce02ec01381a1015a023c15a87190bfe13ec2f8821502a2049c132813e817703b44fe40a981da239a052c9f10066105c11840359192245448b83370232009c0d080a9011a0b4c0a3890d006a0294392409f813e16942d6825101c602ec1bf80cb015a07341d2894081970dfc47284d9119902ee46480ad122d027e1b0854301c600cc20b809506fe132c07989fc812b245c15d891880270204014801301c6279401683eb08de09f422b80ed13d5004e04a85ad01c6237c48989e9002624e204ac3610a8600cc20b80e311be27a44f583fd0a7208fa044c0e71385017e05482d3011100fe07384b88077290429c8a3e805f29c429c8a6c8053076400a802909d2026c1248245019a07b40318277005e0a0401d822d00f60504144820903a500a600a802900ea07b42af80cb048a07fa014c01501f200a403a81ed00c609241e68097019a00cc04a80d7013e109c216803e805300a40f6827e805300a400a80f9012900a62ab8007002a06140788239046e097c124805f0052018c05d40f18aae0a24141831300f503a6144823881b3251c4a082bb128503560038102819b123408d4095812a001c21d8032812b0714222809480bf017c00a81f101aa01ea02ec9b102de26aa029c05d01c2014a063c5d30a721a741d340c1931e14e44c540bd956603c2057c965124629cc08b830e80eb02440f6806307ee138c0bd811303ae08d413786470319003e007827b055d009e0138074815b009c09240a78b1a143a009c1a10672004a051c4170865007e073801e813300a4281401f803e293a009c0c7014e1802006c0130019017602e80cc812b001c264405586da0152041c5f3017901ae146800080af0fac016845700ad019e17984dd00ce0b34266838b034d019e2038307034d011e17980ae80870ed40a240278c0602a200bc1d9016100060008027008e25cc1308016804f011c000802700ce01ac0138001000e02b2013c00104c2011c0418a1f1442010c09b82111446009c50e408384c2005c035c001008e053a033ca1f000e286a023c00106ed005e0518123002d011602389048003098409180010087028c00bc017000e081c021843b0436054c30f84a50c59010e00381110886132200bc0a3002d009e29e810a802f046402280fe8003010c000806712a9000602180170002009c0418067149a290c22a806a8107009c02180170002019c0518a43074a15b406c840480d703f44754067802e048c0a440278086019c01382611539009e0218067004e09845264027804e030409540678086019c51d80a30ada01ac17f809480d7028c03380270ada010c1ba830114960664128812101ee020c5244067808604cc00b80e70952002a021c017024604e200bc001002e010c051826100e2080c1038327071e06c40ee8045032206641748165036e18dc31c804905c2241a022c20700e20e3c1018259008a01ea021c06b0279007e29c8a4a802f005c00080e9003e010c1308123088d010e0a58099024603ac033401f80e202641308123064e007c0ee844705e2106c0758a1311d204bc0218a10802f03a4072806b1375000600080170b0d048e1038228802f1264000c1230002005a0b1c4170c65000618b8261040e028c000822900161aa4051826101ce03645218a4f08be2bd2091c261002e0c5c10380a3000208a409c400180e2000200bc0170246058a09eca3b040e08a40738a728247005c0914001840e076c1448327071e00040fa83730ade0a7c325401780d6009c00b813c82bb07dc0ee8534815319c40544117874a0c42086c5390215005e036801681fb0e9419b8356813301c400b402f85da03f200bc20706ea0c04193821703b500060328017072219540ae80010d36196c017827107aa0262000c06505e20e4432a810d02ba05cc34d8001022e171a0b9c06505e20e4432a810d02ba1a6c00084a303e501f60f1838700f905c65a384d281ab035404b416781ca03a44e34163947604ce07089ee825703844fc40bd817a18bc29c8aa2824703a407289ba823704cc0e2405b80da0a3c34a866500b503f600b829881eb0cdc2da40f1867203c2012c1d905ae039c01240f182360c6a056c0e113b900960568a04800f009400340cd82f227fa064c36d04ba015205cc00b01ce02b2058c0e30015028607a8124812300542614085880203c2003c06b000d020627184f4800f001c0ec80c9061d016622e8a46808f14e4481403f81fa0242019c111062a086a011c0e7004500860b889b10a72) (ReplayFast.packedGroup 6 0xbc0028023138d001600a8009004a00bc1f080050091008e00a80218012021a002c0e1000a000c5238003006500160028003004200044d4402186c2057c071800b00c2104c01c800301a2012a00dc3a50cf61a3425983088033006c04c4015802a024c02a825d01d100560358092801f007401a400d80e2003c1d781a6800b197c0ec82f3001900061798015000204bc1f14001826a150c00a800500021434004803d008608dc34a827d001625b402080ec800300040d7803e800b005401e801900420a6c011800508060efc4c7400580460d8400a8005009a1434004802b001600641f1845f01da09f4021823680570054002804d0a1a002400c805a8047008c027801907c600f401086ab1616015a011c05100320f8c00a8005009a14340048025007a008401584ed1342243c3028403025a0b444c386bb0045014600a8005009a1434004803d00320084179805109ba100c03b898680a3013c032801907c6123c22b857f01d9013e00a8005009a1434004803d0032008417989a30806137408e8034809b05640004005800a01342864005802a0014000404d807a006401083e30012009400a8353025a1aac56386871616013446884030a92233a026c03d00ae236200cc3a9002b00642868009004a00540cf8510802b0064286805100290066026800100c60064274809b0492013c01f844d0bce06a2027c001009a0064274809b02ae0fcc11d806307c600f4063805c809b00f402f850d0002018c1f1806d00e608d411c843d073601341b1804f004203d431884011199013602f850d00e600041cd806d00c606b401e80c11312233c1c68163009901ce02f850d01920002036c0070709018e00080c90b85017e003805f0d5a00240128007132a067c028405f8012009402f8989033e01442d5805f80120094111851080a300240128105016a1a52027c44d040e0b140d48142809b263401e898f13120ce41dc894e808708ec021803d0a1a00244ae80e700b625b2021c50d018e0fcc0e2845701da09f411c82510a7204b4045860315c20024012816903ba062c0fb81d48083115c1f5403f840e050a01ec1370029008e0f180228073000c196402f801200ba01ac071091e119c08c8035099a069c02083db0212014201ac071091e013c01a816c8053123c0b680290b42096c2c440358232104422780508067059c01989fb138e084407389da8067059c07180e1142e0844527403183b20032017c003004900761068681011a0edc06d801d009900a6213810680470e1c067807c803f00fc4dd80e31415005601186588027038c47b400d8b660032008c0d30015003e2338042801300d4004400d893e159a004c00909ce1244004800d005e093427385c3046e0a24141807b0a46168c16083c0801b002412686950b66002412680130d2a003405f830e801b004c004800f09ce0934048800d0d2a170c128801106fe16fc05085548023232c497837d0141003e12684e7002205fc040818303d60abc03d8083051205d40bb400d8012093434a8013030a184c27380190646003c2b04009802600240ec8015001a16cc307892313a60214540400d8026076406f805f003d0026004801309d2076430940098052002404084d103fe00ca004c0090052004c018800d0c4e116c018801309c224ac5728a92801b004c01e80390062020403184850bd60032031c5b3011d00f6040817f0022026c124807b051201e201cc01105da1652018c17f006200e2014c0290b660222019c4d10abe195c0f386668053190c0144015802a07b403184d103b20b1c0eb807501de00ca014c08900521262018c4d1051e041433282c88053004c0c284e9003200a40f6806304ee024426784d100fe076404a8073037a025c06e828903fa074a014c01309d20064018809f064600f4124802900da16ca04fc4e9003207ac0098031007a00a403681dd01ca03ac4ed891113ae10e41874089802602242c3406d851e01b408f4095899a0d44133408f8d561a1c30780ae80ff092400c84e900fe07b403185cb045a076404b408989d2175a041c4c508a605ac0e44081848a06fa03cc6610105017e07580de807b0a5423b403184aa00c4120402989ae13c412040138052004c01e828f0072199411081b500f6079c29a81fd0299012e0708a408093038451b403d84920a12009c01309d213d2013c0e313e5004e0038013004e29944e7803d0bda17f414886d5061e093453b840102c20d6c566403d800e004c01389cf14ca00a4490803d11e60cf4087808514ed00f60138007002629ec01e830f005a0fac13e845701da181c53b403d804e001c0098a65005224841bf808114ea02840b882510b86043a017c1e7037a05f2013c035002600a4179803d0022165419e8081004e00bc038802d07d609f422b809d00920cd403c863d079501260768a8a8067091403d402f80660c3c0248335151604344b3402794e22584536802f0216009a01ec03d0102012c044802900260bcc0468b0511f2249c543805f12d102260258029007a001c009808107e201c403c86b70c820fac22b802d04fa022404785db0c7a19a405e8a8a811f18f4494408981da23f2025c007007a004c04083f100520bcc0248b0500670c3c4938033150e0dfc2994049861e150c0198417063a19cc563815b0b02244201ec01311e2)) (q (ReplayFast.packedGroup 4 0x764005800f001a000c00b85390155005e00c829a800f005c0078015000a0d840048007003a0404005401d8d2a041411d8251001a003c00a8007054228f200cc68b0cde15240024017801e00540068003000e0bcc09784030076003c0028007053619bc3458549145d004e0ae818a801f005400283610041003600a8009000a0d840ec80b8800b00540048025000a01c40168013002a09f42478457001e022c059802b022a170400b80e701c60b742e9800d1385005e0078005005a09f4038848f08ae004c05981150b8200ac045801503b20b7400685d30139004e00285fd0065003e00280710032123c2338067002e0ae401481e4801b0014038848f08e201bc006800f0026239200cc0050bfa014c0028047002e00360168289001a0c4c2488409048e04a200bc015001200740c28007001e0062002c015001200940118015003e001400b800900b6002c07180150006064c4fa4005800a28c42018a44800b00bc00a82f5004e007c00b8003047a100401a8539008a001417e892c806b055400f402f802a00240ec80c50015009e00f801506a614e40018058803f005400b800900b6005c00a8009004e002a00bc047002a007c179801713ca088c09789f0802f00540048016803f007c00386208057066c00a401f800e084400f4005802a) (q (ReplayFast.packedGroup 3 0xd840048019002604ec47780e3030e002a009c0170006003c51a40078026001c0068005002a006c31c8603003a00dc00f401380420054004800506c2004c0584021802e003c02389b8803f00540068aeb003b005c001800f05e60acc26e4013802a001c002810504a2006c00e86030025007634a823b000e00340028b4f0035005e0ec8015002e00141b080090161005e00a8007001a088c00782f3002e0066001800f1385005e09789c08007001400a800906c20764005800d000e003c00b800306a6042c000806901c6236c09d89b8800714e4002801500120d840ec800b001e003400180aa802f001400a800906c2) (ReplayFast.packedGroup 1 0x188015001200141b080170002011c0ec80108003001c000806900060054007800d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20674 : (runProg 6 (evenMask 217) (s20674,get4 s20674 0) p20674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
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
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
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
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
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
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h53 h54 h74 h75 h85 h89 h115 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s20674 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z6046,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u119 Z1181 119),(R Z7291 u74 74),(R u119 Z1181 119),(R u119 Z1181 119)⟩,Z2156,Z3326⟩,⟨⟨Z277,Z6324,Z277,Z277⟩,⟨(R (R Z1487 u21 21) u25 25),Z7471,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,Z2347,Z3660⟩,⟨⟨Z567,Z6811,Z567,Z567⟩,Z1750,Z2668,Z4620⟩,⟨⟨(R Z933 u81 81),Z7104,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u54 Z1932 54),Z3044,Z5674⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6117,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z1232 96),(R Z7318 u75 75),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2208,Z3427⟩,⟨⟨Z299,Z6548,Z299,Z299⟩,⟨(R u96 Z1546 96),Z7831,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2428 112),Z3761⟩,⟨⟨(R Z670 u73 73),Z6937,(R Z670 u73 73),(R Z670 u73 73)⟩,Z1796,(R u119 Z2823 119),Z5189⟩,⟨⟨Z999,Z7150,Z999,Z999⟩,Z1978,Z3088,Z5749⟩⟩,⟨⟨⟨Z176,Z6166,Z176,Z176⟩,⟨(R Z1330 u25 25),(R Z7369 u75 75),(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R u48 Z2253 48),Z3505⟩,⟨⟨Z351,Z6664,Z351,Z351⟩,(R u96 Z1600 96),(R u112 Z2474 112),Z3823⟩,⟨⟨Z743,(R Z7047 u74 74),Z743,Z743⟩,Z1845,(R u49 Z2910 49),Z5371⟩,⟨⟨Z1031,(R (R Z7182 u74 74) u75 75),Z1031,Z1031⟩,(R u48 Z2039 48),(R Z3130 u53 53),Z5834⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6241 u75 75),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u89 Z1401 89),Z7416,(R u89 Z1401 89),(R u89 Z1401 89)⟩,Z2326,Z3617⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R Z6756 u74 74),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,(R u96 Z1652 96),(R u113 Z2551 113),Z3860⟩,⟨⟨Z894,Z7072,Z894,Z894⟩,Z1871,(R Z2993 u121 121),Z5417⟩,⟨⟨(R u54 Z1113 54),(R Z7220 u74 74),(R u54 Z1113 54),(R u54 Z1113 54)⟩,Z2083,Z3223,Z5942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6064,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1188 85),(R Z7297 u75 75),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2165,Z3335⟩,⟨⟨Z287,Z6380,Z287,Z287⟩,⟨(R u89 (R u85 Z1503 85) 89),Z7477,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,(R u112 Z2376 112),Z3666⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z6866,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,Z1756,(R Z2676 u115 115),Z4848⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z7131,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z1946,(R (R Z3049 u115 115) u121 121),Z5695⟩⟩,⟨⟨⟨(R Z139 u75 75),Z6133,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u96 Z1241 96),(R Z7329 u75 75),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2223,Z3437⟩,⟨⟨Z329,Z6572,Z329,Z329⟩,(R u96 Z1556 96),(R u112 Z2432 112),Z3767⟩,⟨⟨Z690,Z6945,Z690,Z690⟩,(R Z1812 u115 115),(R u119 (R (R Z2836 u115 115) u117 117) 119),Z5252⟩,⟨⟨Z1016,Z7157,Z1016,Z1016⟩,(R u119 Z2006 119),Z3103,Z5775⟩⟩,⟨⟨⟨Z183,(R Z6184 u74 74),Z183,Z183⟩,⟨(R u89 Z1338 89),(R Z7377 u75 75),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u112 Z2269 112),Z3515⟩,⟨⟨Z366,(R Z6714 u74 74),Z366,Z366⟩,(R u96 Z1604 96),(R u112 Z2479 112),Z3831⟩,⟨⟨(R Z773 u75 75),(R Z7053 u75 75),(R Z773 u75 75),(R Z773 u75 75)⟩,Z1850,Z2958,Z5381⟩,⟨⟨Z1039,(R Z7188 u74 74),Z1039,Z1039⟩,(R u48 Z2047 48),(R (R Z3153 u117 117) u121 121),Z5852⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),(R Z6260 u75 75),(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u32 Z1431 32),Z7446,(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2333,Z3633⟩,⟨⟨(R u9 (R u1 Z421 1) 9),(R Z6764 u75 75),(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,(R u96 Z1657 96),(R u113 Z2558 113),Z3864⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7079,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z2997 u121 121),Z5480⟩,⟨⟨(R u85 Z1124 85),(R Z7251 u74 74),(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z2110,Z3260,(R Z5966 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6100,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1203 32),(R Z7301 u75 75),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R Z2184 u74 74),Z3351⟩,⟨⟨Z291,Z6416,Z291,Z291⟩,⟨(R u89 (R u85 Z1510 85) 89),Z7488,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,(R u112 Z2386 112),Z3697⟩,⟨⟨Z621,(R Z6902 u74 74),Z621,Z621⟩,Z1761,(R u54 Z2749 54),Z5001⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z7137,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,Z1957,Z3055,Z5706⟩⟩,⟨⟨⟨Z160,Z6138,Z160,Z160⟩,⟨(R u89 Z1281 89),(R Z7354 u75 75),(R u89 Z1281 89),(R u89 Z1281 89)⟩,Z2232,Z3488⟩,⟨⟨Z336,Z6596,Z336,Z336⟩,(R u32 Z1574 32),(R u48 Z2457 48),Z3774⟩,⟨⟨(R Z718 u74 74),(R (R Z7037 u74 74) u75 75),(R Z718 u74 74),(R Z718 u74 74)⟩,Z1818,(R Z2865 u55 55),Z5301⟩,⟨⟨Z1021,Z7172,Z1021,Z1021⟩,(R u119 Z2015 119),Z3108,Z5788⟩⟩,⟨⟨⟨Z187,(R Z6208 u74 74),Z187,Z187⟩,⟨Z1360,(R Z7385 u75 75),Z1360,Z1360⟩,(R u112 Z2279 112),Z3564⟩,⟨⟨Z379,Z6740,Z379,Z379⟩,(R u32 Z1629 32),(R u112 Z2483 112),Z3847⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7059 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1856,(R Z2967 u50 50),Z5403⟩,⟨⟨(R u85 Z1071 85),(R Z7194 u74 74),(R u85 Z1071 85),(R u85 Z1071 85)⟩,(R u112 Z2061 112),Z3158,Z5864⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),(R Z6284 u75 75),(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u96 Z1445 96),Z7452,(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2339,Z3641⟩,⟨⟨Z472,Z6783,Z472,Z472⟩,(R u113 (R u65 Z1704 65) 113),Z2646,Z3870⟩,⟨⟨Z923,Z7087,Z923,Z923⟩,(R Z1918 u117 117),Z3006,Z5586⟩,⟨⟨Z1133,(R Z7266 u74 74),Z1133,Z1133⟩,(R (R Z2135 u73 73) u121 121),(R u48 (R u32 Z3284 32) 48),Z5996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z6108 u75 75),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1218 32),(R Z7307 u75 75),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2199,Z3394⟩,⟨⟨Z295,Z6440,Z295,Z295⟩,⟨(R u32 Z1532 32),Z7753,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2403 48),Z3710⟩,⟨⟨Z660,(R Z6916 u74 74),Z660,Z660⟩,Z1770,(R u54 (R (R Z2756 u50 50) u53 53) 54),Z5078⟩,⟨⟨Z989,Z7143,Z989,Z989⟩,(R Z1974 u118 118),Z3077,Z5724⟩⟩,⟨⟨⟨Z172,Z6158,Z172,Z172⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z7362 u75 75),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,(R Z2239 u75 75),Z3496⟩,⟨⟨Z346,Z6628,Z346,Z346⟩,(R u32 Z1580 32),(R u48 Z2465 48),Z3800⟩,⟨⟨Z735,(R Z7043 u74 74),Z735,Z735⟩,Z1828,(R u49 Z2898 49),Z5359⟩,⟨⟨Z1025,(R (R Z7178 u74 74) u75 75),Z1025,Z1025⟩,(R u119 Z2020 119),Z3117,Z5813⟩⟩,⟨⟨⟨Z191,(R Z6234 u75 75),Z191,Z191⟩,⟨(R u89 Z1388 89),Z7401,(R u89 Z1388 89),(R u89 Z1388 89)⟩,Z2312,Z3613⟩,⟨⟨Z401,Z6747,Z401,Z401⟩,(R u96 Z1647 96),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z3854⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7065 u75 75),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1867,Z2988,Z5410⟩,⟨⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),(R Z7200 u74 74),(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,(R u112 Z2070 112),(R Z3206 u118 118),Z5870⟩⟩,⟨⟨⟨Z263,Z6309,Z263,Z263⟩,⟨(R u96 Z1452 96),Z7459,(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2343,Z3649⟩,⟨⟨Z518,Z6790,Z518,Z518⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z2651 u50 50) u51 51),Z3876⟩,⟨⟨Z927,Z7094,Z927,Z927⟩,(R Z1923 u117 117),(R Z3021 u51 51),Z5652⟩,⟨⟨(R (R Z1172 u21 21) u55 55),(R Z7276 u74 74),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,Z2146,(R u112 (R u96 Z3310 96) 112),Z6032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6048,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u85 Z1185 85),(R Z7292 u74 74),(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2159,Z3328⟩,⟨⟨Z281,Z6328,Z281,Z281⟩,⟨(R u89 (R u85 Z1497 85) 89),Z7472,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,(R u48 Z2360 48),Z3661⟩,⟨⟨Z588,Z6860,Z588,Z588⟩,Z1752,Z2670,Z4720⟩,⟨⟨(R Z934 u81 81),Z7105,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u54 Z1934 54),(R (R Z3046 u115 115) u121 121),Z5679⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6118,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1235 96),(R Z7319 u75 75),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2209,Z3433⟩,⟨⟨Z300,Z6560,Z300,Z300⟩,⟨(R u96 Z1547 96),Z7832,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2429 112),Z3763⟩,⟨⟨Z671,Z6939,Z671,Z671⟩,Z1798,(R u119 Z2833 119),Z5192⟩,⟨⟨Z1005,Z7151,Z1005,Z1005⟩,Z1988,Z3093,Z5750⟩⟩,⟨⟨⟨Z177,(R (R Z6170 u74 74) u75 75),Z177,Z177⟩,⟨Z1333,(R Z7370 u75 75),Z1333,Z1333⟩,(R u48 Z2254 48),Z3506⟩,⟨⟨Z352,Z6672,Z352,Z352⟩,(R u96 Z1601 96),(R u112 Z2475 112),Z3828⟩,⟨⟨Z748,(R Z7050 u74 74),Z748,Z748⟩,Z1846,Z2946,Z5372⟩,⟨⟨Z1036,(R (R Z7185 u74 74) u75 75),Z1036,Z1036⟩,(R u48 Z2041 48),(R Z3131 u53 53),Z5837⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),(R Z6243 u75 75),(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R Z1411 u75 75),Z7420,(R Z1411 u75 75),(R Z1411 u75 75)⟩,Z2327,Z3618⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R Z6757 u74 74),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,(R u96 Z1653 96),(R u113 Z2552 113),Z3861⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z7073,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,(R (R Z1892 u33 33) u53 53),(R Z2994 u121 121),Z5453⟩,⟨⟨(R u54 Z1114 54),(R Z7221 u74 74),(R u54 Z1114 54),(R u54 Z1114 54)⟩,(R u9 Z2090 9),(R Z3235 u55 55),Z5956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6068,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u119 (R u85 Z1189 85) 119),(R Z7298 u75 75),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,Z2167,Z3337⟩,⟨⟨Z288,Z6392,Z288,Z288⟩,⟨(R u89 Z1505 89),Z7478,(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u112 Z2377 112),Z3668⟩,⟨⟨(R Z616 u75 75),Z6868,(R Z616 u75 75),(R Z616 u75 75)⟩,Z1757,(R Z2679 u115 115),Z4875⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z7134,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z1951,(R (R Z3051 u115 115) u121 121),Z5697⟩⟩,⟨⟨⟨Z141,Z6134,Z141,Z141⟩,⟨(R u96 Z1242 96),(R Z7330 u75 75),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2226,Z3452⟩,⟨⟨Z332,Z6576,Z332,Z332⟩,(R u96 Z1558 96),(R u112 Z2433 112),Z3769⟩,⟨⟨Z694,Z6994,Z694,Z694⟩,(R Z1814 u115 115),(R u119 (R Z2838 u115 115) 119),Z5257⟩,⟨⟨Z1017,Z7162,Z1017,Z1017⟩,(R u119 Z2009 119),Z3104,Z5776⟩⟩,⟨⟨⟨Z184,(R Z6196 u74 74),Z184,Z184⟩,⟨(R u89 Z1340 89),(R Z7380 u75 75),(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u112 Z2273 112),Z3528⟩,⟨⟨Z374,Z6724,Z374,Z374⟩,(R u96 Z1605 96),(R u112 Z2480 112),Z3832⟩,⟨⟨Z774,(R Z7054 u75 75),Z774,Z774⟩,Z1851,Z2959,Z5388⟩,⟨⟨Z1040,(R Z7189 u74 74),Z1040,Z1040⟩,(R u48 Z2048 48),(R Z3155 u117 117),Z5857⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6264 u75 75),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1432 32),Z7447,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2334,Z3635⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R Z6772 u75 75),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,(R u96 Z1658 96),(R Z2574 u118 118),Z3866⟩,⟨⟨Z920,Z7080,Z920,Z920⟩,Z1899,Z2998,Z5505⟩,⟨⟨(R u85 Z1126 85),(R Z7256 u74 74),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R Z2130 u121 121),Z3264,(R Z5968 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z6102 u74 74),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1209 32),(R Z7304 u75 75),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R Z2185 u74 74),Z3359⟩,⟨⟨Z292,Z6420,Z292,Z292⟩,⟨(R u89 Z1511 89),Z7741,(R u89 Z1511 89),(R u89 Z1511 89)⟩,(R u112 Z2387 112),Z3703⟩,⟨⟨Z622,(R Z6907 u74 74),Z622,Z622⟩,Z1762,(R u54 Z2750 54),Z5028⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z7138,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,Z1959,Z3056,Z5707⟩⟩,⟨⟨⟨Z161,Z6142,Z161,Z161⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z7355 u75 75),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,Z2236,Z3489⟩,⟨⟨Z343,Z6604,Z343,Z343⟩,(R u32 Z1575 32),(R u48 Z2458 48),Z3793⟩,⟨⟨(R Z720 u74 74),(R Z7038 u74 74),(R Z720 u74 74),(R Z720 u74 74)⟩,Z1820,(R u119 Z2872 119),Z5309⟩,⟨⟨Z1022,(R (R Z7173 u74 74) u75 75),Z1022,Z1022⟩,Z2016,Z3109,Z5807⟩⟩,⟨⟨⟨Z188,(R Z6212 u74 74),Z188,Z188⟩,⟨Z1380,(R Z7395 u75 75),Z1380,Z1380⟩,(R u112 Z2280 112),Z3566⟩,⟨⟨Z380,Z6741,Z380,Z380⟩,(R u32 Z1642 32),(R u112 Z2484 112),Z3848⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7060 u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1860,(R Z2968 u50 50),Z5404⟩,⟨⟨(R u85 (R Z1089 u81 81) 85),(R Z7195 u74 74),(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,(R u112 Z2064 112),(R u54 Z3163 54),Z5865⟩⟩,⟨⟨⟨Z247,(R Z6288 u75 75),Z247,Z247⟩,⟨(R u96 Z1446 96),Z7454,(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2340,Z3642⟩,⟨⟨Z475,Z6784,Z475,Z475⟩,(R u113 (R u65 Z1705 65) 113),Z2647,Z3871⟩,⟨⟨Z924,Z7088,Z924,Z924⟩,Z1919,Z3009,Z5597⟩,⟨⟨Z1138,(R Z7269 u74 74),Z1138,Z1138⟩,Z2136,(R u112 (R u96 Z3300 96) 112),Z6004⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z6110,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u32 Z1219 32),(R Z7311 u75 75),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2203,Z3395⟩,⟨⟨Z296,Z6448,Z296,Z296⟩,⟨(R u32 Z1533 32),Z7767,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2405 48),Z3756⟩,⟨⟨(R Z665 u73 73),(R Z6925 u75 75),(R Z665 u73 73),(R Z665 u73 73)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R u54 (R (R Z2757 u50 50) u53 53) 54),Z5093⟩,⟨⟨Z990,Z7144,Z990,Z990⟩,(R Z1975 u118 118),Z3078,Z5743⟩⟩,⟨⟨⟨Z173,Z6160,Z173,Z173⟩,⟨Z1307,(R Z7363 u75 75),Z1307,Z1307⟩,(R Z2240 u75 75),Z3498⟩,⟨⟨Z347,Z6632,Z347,Z347⟩,(R u32 Z1581 32),(R u48 Z2471 48),Z3810⟩,⟨⟨Z739,(R Z7044 u74 74),Z739,Z739⟩,Z1834,(R u49 Z2901 49),Z5360⟩,⟨⟨Z1027,(R (R Z7179 u74 74) u75 75),Z1027,Z1027⟩,Z2021,Z3121,Z5814⟩⟩,⟨⟨⟨Z192,(R Z6236 u75 75),Z192,Z192⟩,⟨(R u89 Z1390 89),Z7404,(R u89 Z1390 89),(R u89 Z1390 89)⟩,Z2313,Z3614⟩,⟨⟨Z403,(R (R Z6748 u74 74) u75 75),Z403,Z403⟩,(R u96 Z1649 96),(R u113 Z2509 113),Z3855⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7066 u75 75),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1868,Z2990,Z5411⟩,⟨⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),(R Z7201 u74 74),(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,(R u112 Z2071 112),(R Z3208 u118 118),Z5871⟩⟩,⟨⟨⟨Z267,Z6311,Z267,Z267⟩,⟨(R u96 Z1457 96),Z7460,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2344,Z3651⟩,⟨⟨Z519,Z6791,Z519,Z519⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z2652 u50 50) u51 51),Z3881⟩,⟨⟨(R Z930 u81 81),Z7098,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1924,(R Z3023 u51 51),Z5668⟩,⟨⟨(R u85 Z1175 85),(R Z7277 u74 74),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2153,Z3318,(R Z6036 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z6052,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1186 85),(R Z7293 u75 75),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2162,Z3331⟩,⟨⟨Z282,Z6344,Z282,Z282⟩,⟨(R u89 Z1498 89),Z7473,(R u89 Z1498 89),(R u89 Z1498 89)⟩,(R u48 Z2364 48),Z3663⟩,⟨⟨Z590,Z6862,Z590,Z590⟩,Z1753,Z2673,Z4732⟩,⟨⟨Z936,Z7106,Z936,Z936⟩,(R u54 Z1941 54),(R (R Z3047 u115 115) u121 121),Z5692⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6119,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1236 96),(R Z7322 u75 75),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2217,Z3434⟩,⟨⟨Z308,Z6564,Z308,Z308⟩,⟨(R u96 Z1548 96),Z7852,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2430 112),Z3764⟩,⟨⟨Z676,Z6940,Z676,Z676⟩,Z1800,(R u119 (R (R Z2834 u115 115) u117 117) 119),Z5198⟩,⟨⟨Z1014,Z7155,Z1014,Z1014⟩,Z1990,Z3099,Z5751⟩⟩,⟨⟨⟨Z179,(R (R Z6172 u74 74) u75 75),Z179,Z179⟩,⟨(R u89 Z1335 89),(R Z7371 u75 75),(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u48 Z2259 48),Z3510⟩,⟨⟨Z353,Z6708,Z353,Z353⟩,(R u96 Z1602 96),(R u112 Z2477 112),Z3829⟩,⟨⟨Z749,(R Z7051 u74 74),Z749,Z749⟩,Z1847,Z2947,Z5376⟩,⟨⟨Z1037,(R (R Z7186 u74 74) u75 75),Z1037,Z1037⟩,(R u48 Z2044 48),Z3141,Z5841⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6244 u75 75),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1420 32),Z7444,(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2328,Z3620⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R Z6758 u74 74),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,(R u96 Z1654 96),(R u113 Z2556 113),Z3862⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7075,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z2995 u121 121),Z5476⟩,⟨⟨(R Z1116 u21 21),(R Z7249 u74 74),(R Z1116 u21 21),(R Z1116 u21 21)⟩,(R u9 Z2096 9),(R u119 Z3248 119),Z5960⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z6080,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u119 (R u85 Z1190 85) 119),(R Z7299 u75 75),(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,Z2168,Z3339⟩,⟨⟨Z289,Z6398,Z289,Z289⟩,⟨(R u85 Z1507 85),Z7486,(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u112 Z2378 112),Z3670⟩,⟨⟨(R Z617 u74 74),(R Z6884 u74 74),(R Z617 u74 74),(R Z617 u74 74)⟩,Z1759,Z2680,Z4900⟩,⟨⟨Z967,Z7135,Z967,Z967⟩,Z1954,Z3052,Z5702⟩⟩,⟨⟨⟨Z158,Z6135,Z158,Z158⟩,⟨(R u96 Z1244 96),(R Z7331 u75 75),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2227,Z3454⟩,⟨⟨Z333,Z6580,Z333,Z333⟩,(R u96 Z1559 96),(R u112 Z2434 112),Z3771⟩,⟨⟨Z695,Z7015,Z695,Z695⟩,(R Z1815 u115 115),(R u119 (R (R Z2839 u115 115) u117 117) 119),Z5284⟩,⟨⟨Z1018,Z7170,Z1018,Z1018⟩,Z2010,Z3105,Z5785⟩⟩,⟨⟨⟨Z185,(R Z6200 u74 74),Z185,Z185⟩,⟨(R u89 Z1342 89),(R Z7381 u75 75),(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u112 Z2274 112),Z3540⟩,⟨⟨Z377,(R Z6731 u74 74),Z377,Z377⟩,(R u96 Z1606 96),(R u112 Z2481 112),Z3842⟩,⟨⟨(R Z775 u75 75),(R Z7055 u75 75),(R Z775 u75 75),(R Z775 u75 75)⟩,Z1852,Z2962,Z5389⟩,⟨⟨Z1041,(R Z7192 u74 74),Z1041,Z1041⟩,(R u48 Z2050 48),(R (R Z3156 u117 117) u121 121),Z5859⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),(R Z6268 u75 75),(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u96 Z1440 96),Z7450,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2336,Z3637⟩,⟨⟨(R u9 Z460 9),(R Z6773 u75 75),(R u9 Z460 9),(R u9 Z460 9)⟩,(R u113 (R u65 Z1695 65) 113),Z2628,Z3868⟩,⟨⟨Z921,Z7081,Z921,Z921⟩,Z1901,Z2999,Z5508⟩,⟨⟨(R u85 Z1127 85),(R Z7257 u74 74),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R (R Z2133 u73 73) u121 121),(R u48 (R u32 Z3274 32) 48),Z5980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z6104 u74 74),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1210 32),(R Z7305 u75 75),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R Z2188 u74 74),Z3378⟩,⟨⟨Z293,Z6424,Z293,Z293⟩,⟨(R u85 Z1512 85),Z7747,(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u112 Z2389 112),Z3704⟩,⟨⟨Z647,(R Z6909 u74 74),Z647,Z647⟩,Z1763,(R u54 Z2754 54),Z5053⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z7139,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,(R Z1971 u118 118),Z3074,Z5720⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z6144,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z7359 u75 75),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,(R Z2237 u75 75),Z3491⟩,⟨⟨Z344,Z6608,Z344,Z344⟩,(R u32 Z1577 32),(R u48 Z2461 48),Z3794⟩,⟨⟨Z721,(R Z7039 u74 74),Z721,Z721⟩,Z1821,(R Z2892 u118 118),Z5312⟩,⟨⟨Z1023,(R (R Z7174 u74 74) u75 75),Z1023,Z1023⟩,(R u119 Z2017 119),Z3111,Z5809⟩⟩,⟨⟨⟨Z189,(R Z6224 u74 74),Z189,Z189⟩,⟨(R Z1381 u25 25),(R Z7396 u75 75),(R Z1381 u25 25),(R Z1381 u25 25)⟩,(R u112 Z2281 112),Z3572⟩,⟨⟨Z382,Z6742,Z382,Z382⟩,(R u96 Z1643 96),(R u112 Z2485 112),Z3849⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7061 u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1865,(R Z2970 u50 50),Z5405⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R Z7196 u74 74),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,(R u112 Z2065 112),Z3181,Z5866⟩⟩,⟨⟨⟨Z261,Z6296,Z261,Z261⟩,⟨(R u96 Z1450 96),Z7455,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2341,Z3644⟩,⟨⟨Z478,Z6786,Z478,Z478⟩,Z1712,Z2648,Z3874⟩,⟨⟨Z925,Z7092,Z925,Z925⟩,(R Z1920 u117 117),Z3018,Z5624⟩,⟨⟨(R Z1147 u118 118),(R Z7271 u74 74),(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z2144,(R u112 (R u96 Z3306 96) 112),Z6008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z6112,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1221 32),(R Z7312 u75 75),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2204,Z3397⟩,⟨⟨Z297,Z6536,Z297,Z297⟩,⟨(R u32 Z1534 32),Z7780,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2410 48),Z3759⟩,⟨⟨(R Z666 u73 73),(R Z6926 u75 75),(R Z666 u73 73),(R Z666 u73 73)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R u54 (R (R Z2759 u50 50) u53 53) 54),Z5137⟩,⟨⟨Z992,Z7145,Z992,Z992⟩,(R Z1976 u118 118),Z3080,Z5744⟩⟩,⟨⟨⟨Z174,Z6162,Z174,Z174⟩,⟨Z1327,(R Z7364 u75 75),Z1327,Z1327⟩,(R Z2241 u75 75),Z3500⟩,⟨⟨Z349,Z6648,Z349,Z349⟩,(R u32 Z1582 32),(R u112 Z2472 112),Z3811⟩,⟨⟨Z741,(R Z7045 u74 74),Z741,Z741⟩,Z1843,(R u49 Z2904 49),Z5362⟩,⟨⟨Z1028,(R (R Z7180 u74 74) u75 75),Z1028,Z1028⟩,(R u119 Z2022 119),(R Z3126 u53 53),Z5815⟩⟩,⟨⟨⟨Z193,(R Z6238 u75 75),Z193,Z193⟩,⟨(R u89 Z1397 89),Z7410,(R u89 Z1397 89),(R u89 Z1397 89)⟩,Z2314,Z3615⟩,⟨⟨Z404,(R Z6749 u74 74),Z404,Z404⟩,(R u96 Z1650 96),(R (R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117) u121 121),Z3858⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7067 u75 75),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1869,Z2991,Z5414⟩,⟨⟨Z1095,(R Z7206 u74 74),Z1095,Z1095⟩,(R u112 Z2073 112),(R Z3210 u118 118),Z5872⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6316,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1466,Z7466,Z1466,Z1466⟩,Z2345,Z3656⟩,⟨⟨Z522,Z6792,Z522,Z522⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z2666,Z3884⟩,⟨⟨(R Z931 u81 81),Z7099,(R Z931 u81 81),(R Z931 u81 81)⟩,(R u54 Z1930 54),(R Z3025 u51 51),Z5669⟩,⟨⟨(R u85 Z1177 85),(R Z7282 u74 74),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2154,Z3320,(R Z6040 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z6062,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u119 (R u85 Z1187 85) 119),(R Z7294 u75 75),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,Z2164,Z3333⟩,⟨⟨Z285,Z6348,Z285,Z285⟩,⟨(R u89 Z1499 89),Z7476,(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u112 Z2375 112),Z3665⟩,⟨⟨Z591,Z6863,Z591,Z591⟩,Z1755,(R Z2675 u115 115),Z4797⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z7129,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u54 Z1943 54),(R Z3048 u121 121),Z5694⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6120,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1238 96),(R Z7325 u75 75),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2218,Z3436⟩,⟨⟨Z309,Z6568,Z309,Z309⟩,(R u96 Z1549 96),(R u112 Z2431 112),Z3765⟩,⟨⟨Z679,Z6943,Z679,Z679⟩,Z1809,(R u119 (R (R Z2835 u115 115) u117 117) 119),Z5213⟩,⟨⟨Z1015,Z7156,Z1015,Z1015⟩,Z2004,Z3101,Z5760⟩⟩,⟨⟨⟨Z180,(R Z6174 u74 74),Z180,Z180⟩,⟨(R u89 Z1337 89),(R Z7376 u75 75),(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u48 Z2261 48),Z3512⟩,⟨⟨Z354,Z6712,Z354,Z354⟩,(R u96 Z1603 96),(R u112 Z2478 112),Z3830⟩,⟨⟨(R Z771 u75 75),(R Z7052 u74 74),(R Z771 u75 75),(R Z771 u75 75)⟩,Z1848,Z2949,Z5380⟩,⟨⟨Z1038,(R (R Z7187 u74 74) u75 75),Z1038,Z1038⟩,(R u48 Z2045 48),(R (R Z3152 u117 117) u121 121),Z5849⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z6256 u75 75),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1426 32),Z7445,(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2332,Z3632⟩,⟨⟨(R u9 (R u1 Z417 1) 9),(R Z6763 u74 74),(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,(R u96 Z1656 96),(R u113 Z2557 113),Z3863⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7076,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z2996 u121 121),Z5479⟩,⟨⟨(R u85 Z1122 85),(R Z7250 u74 74),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R Z2104 u33 33),(R u119 Z3255 119),(R Z5964 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6092,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u119 Z1193 119),(R Z7300 u75 75),(R u119 Z1193 119),(R u119 Z1193 119)⟩,Z2170,Z3341⟩,⟨⟨Z290,Z6400,Z290,Z290⟩,⟨(R u89 (R u85 Z1509 85) 89),Z7487,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,(R u112 Z2385 112),Z3672⟩,⟨⟨Z618,Z6893,Z618,Z618⟩,Z1760,(R u54 Z2748 54),Z4903⟩,⟨⟨Z968,Z7136,Z968,Z968⟩,Z1955,Z3054,Z5704⟩⟩,⟨⟨⟨Z159,Z6136,Z159,Z159⟩,⟨(R u96 Z1245 96),(R Z7353 u75 75),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2229,Z3460⟩,⟨⟨Z335,Z6592,Z335,Z335⟩,(R u96 Z1560 96),(R u112 Z2435 112),Z3773⟩,⟨⟨Z697,Z7016,Z697,Z697⟩,(R Z1817 u115 115),Z2840,Z5298⟩,⟨⟨Z1019,Z7171,Z1019,Z1019⟩,Z2014,Z3106,Z5787⟩⟩,⟨⟨⟨Z186,(R Z6204 u74 74),Z186,Z186⟩,⟨(R Z1359 u74 74),(R Z7382 u75 75),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u112 Z2275 112),Z3542⟩,⟨⟨Z378,Z6738,Z378,Z378⟩,(R u96 Z1607 96),(R u112 Z2482 112),Z3845⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7058 u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1854,Z2965,Z5401⟩,⟨⟨(R u85 Z1070 85),(R Z7193 u74 74),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u112 Z2058 112),(R (R Z3157 u117 117) u121 121),Z5862⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6272 u75 75),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1444 96),Z7451,(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2338,Z3639⟩,⟨⟨Z471,(R Z6776 u75 75),Z471,Z471⟩,(R u113 (R u65 Z1701 65) 113),Z2645,Z3869⟩,⟨⟨Z922,Z7086,Z922,Z922⟩,Z1906,Z3005,Z5583⟩,⟨⟨(R u85 Z1129 85),(R Z7258 u74 74),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R (R Z2134 u73 73) u121 121),(R u48 (R u32 Z3283 32) 48),Z5992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z6106 u75 75),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1215 32),(R Z7306 u75 75),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2189,Z3393⟩,⟨⟨Z294,Z6428,Z294,Z294⟩,⟨(R u32 Z1523 32),Z7751,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2402 48),Z3708⟩,⟨⟨Z654,(R Z6911 u74 74),Z654,Z654⟩,Z1765,(R u54 (R (R Z2755 u50 50) u53 53) 54),Z5056⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z7142,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,(R Z1973 u118 118),Z3075,Z5723⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6148,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z7361 u75 75),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,(R Z2238 u75 75),Z3495⟩,⟨⟨Z345,Z6624,Z345,Z345⟩,(R u32 Z1578 32),(R u48 Z2462 48),Z3799⟩,⟨⟨(R Z723 u74 74),(R Z7040 u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,Z1822,(R u49 Z2895 49),Z5353⟩,⟨⟨Z1024,(R (R Z7175 u74 74) u75 75),Z1024,Z1024⟩,(R u119 Z2019 119),Z3115,Z5812⟩⟩,⟨⟨⟨Z190,(R Z6228 u74 74),Z190,Z190⟩,⟨(R Z1383 u25 25),(R Z7397 u75 75),(R Z1383 u25 25),(R Z1383 u25 25)⟩,Z2295,Z3589⟩,⟨⟨Z392,Z6745,Z392,Z392⟩,(R u96 Z1645 96),(R u112 Z2487 112),Z3852⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7062 u75 75),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1866,(R Z2971 u50 50),Z5409⟩,⟨⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),(R Z7199 u74 74),(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,(R u112 Z2067 112),(R Z3205 u118 118),Z5867⟩⟩,⟨⟨⟨Z262,Z6300,Z262,Z262⟩,⟨(R u96 Z1451 96),Z7458,(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2342,Z3647⟩,⟨⟨(R u9 Z513 9),Z6787,(R u9 Z513 9),(R u9 Z513 9)⟩,Z1723,(R (R Z2650 u50 50) u51 51),Z3875⟩,⟨⟨Z926,Z7093,Z926,Z926⟩,(R Z1922 u117 117),(R Z3020 u51 51),Z5649⟩,⟨⟨Z1148,(R Z7272 u74 74),Z1148,Z1148⟩,Z2145,(R u112 (R u96 Z3309 96) 112),Z6020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z6116,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 Z1229 96),(R Z7313 u75 75),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2205,Z3399⟩,⟨⟨Z298,Z6544,Z298,Z298⟩,⟨(R u32 Z1535 32),Z7830,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2411 48),Z3760⟩,⟨⟨(R Z669 u73 73),Z6936,(R Z669 u73 73),(R Z669 u73 73)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R u119 Z2821 119),Z5164⟩,⟨⟨Z993,Z7149,Z993,Z993⟩,Z1977,Z3086,Z5748⟩⟩,⟨⟨⟨Z175,Z6164,Z175,Z175⟩,⟨(R Z1329 u25 25),(R Z7367 u75 75),(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R u48 Z2248 48),Z3503⟩,⟨⟨Z350,Z6652,Z350,Z350⟩,(R u96 Z1599 96),(R u112 Z2473 112),Z3813⟩,⟨⟨Z742,(R Z7046 u74 74),Z742,Z742⟩,Z1844,(R u49 Z2907 49),Z5368⟩,⟨⟨Z1029,(R (R Z7181 u74 74) u75 75),Z1029,Z1029⟩,Z2025,(R Z3127 u53 53),Z5816⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6240 u75 75),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u89 Z1399 89),Z7413,(R u89 Z1399 89),(R u89 Z1399 89)⟩,Z2315,Z3616⟩,⟨⟨Z405,(R Z6754 u74 74),Z405,Z405⟩,(R u96 Z1651 96),(R u113 Z2550 113),Z3859⟩,⟨⟨Z883,Z7069,Z883,Z883⟩,Z1870,Z2992,Z5416⟩,⟨⟨(R u54 Z1108 54),(R Z7208 u74 74),(R u54 Z1108 54),(R u54 Z1108 54)⟩,(R u112 Z2074 112),Z3211,Z5874⟩⟩,⟨⟨⟨Z276,Z6320,Z276,Z276⟩,⟨Z1482,Z7468,Z1482,Z1482⟩,Z2346,Z3658⟩,⟨⟨(R Z537 u3 3),Z6799,(R Z537 u3 3),(R Z537 u3 3)⟩,Z1749,Z2667,Z4512⟩,⟨⟨(R Z932 u81 81),Z7100,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1931,Z3035,Z5671⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),(R Z7290 u74 74),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,Z2155,Z3322,Z6044⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20674 ok20674)
