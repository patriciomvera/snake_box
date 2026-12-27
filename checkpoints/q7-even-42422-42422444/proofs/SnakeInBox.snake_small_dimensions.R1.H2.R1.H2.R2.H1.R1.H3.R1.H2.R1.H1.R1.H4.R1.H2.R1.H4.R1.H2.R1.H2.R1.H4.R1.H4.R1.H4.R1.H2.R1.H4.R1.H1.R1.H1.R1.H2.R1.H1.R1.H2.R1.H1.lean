import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s37249 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3293467) (lf 1098993765584617522) (lf 2113540)) (node (lf 8486322021408760414342) (lf 981884785264377910) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 9372026963314640552008) (lf 1663051) (lf 1663051)) (node (lf 1777825) (lf 945832893064839180) (lf 1777825) (lf 1777825))) (node (node (lf 95118293049483) (lf 3490125) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879702697) (lf 6862891436130552741904) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 17248141326) (lf 5436465229) (lf 5436465229)) (node (lf 140203773485231) (lf 7748542316153569624078) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 29139004497941) (lf 3506559) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 8043564128240474112028) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068487) (lf 14093918290) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 10335649818) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069845) (lf 954852741804097566) (lf 51129237069845) (lf 51129237069845)) (node (lf 516153) (lf 9371765736944066543656) (lf 516153) (lf 516153)) (node (lf 9224371956382669815962) (lf 9002650693891923230728) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204578824415) (lf 11140481062) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 11208302727) (lf 3309863) (lf 945866979670638666) (lf 11208302727)) (node (lf 11879653541) (lf 963880282359513160) (lf 11879653541) (lf 11879653541)) (node (lf 1053962173398212746) (lf 9372081028500401651824) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2023655) (lf 108861046964236) (lf 2023655) (lf 2023655))) (node (node (lf 43433863667727) (lf 3318163) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638579221) (lf 9372080975723843518480) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027432081) (lf 270356) (lf 14027432081) (lf 14027432081)) (node (lf 16175194321) (lf 945846087204503572) (lf 16175194321) (lf 16175194321))) (node (node (lf 12282224787) (lf 981874338628845584) (lf 12282224787) (lf 12282224787)) (node (lf 1126004373065261210) (lf 9297996768450533867548) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 103972048106303450790821912) (lf 17249026170) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056315) (lf 1107970178648211482) (lf 2056315) (lf 2056315))) (node (node (lf 52231030431771) (lf 963862690173468712) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548465) (lf 9372080991117006307372) (lf 1548465) (lf 1548465)) (node (lf 14832804045) (lf 6125057697579801018376) (lf 14832804045) (lf 14832804045)) (node (lf 2105597) (lf 13288128562) (lf 2105597) (lf 2105597)))) (node (node (node (lf 9740205152083120300036) (lf 3391797) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 846773498580074636) (lf 981897979403911246) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232104534087) (lf 909815644542287880) (lf 52232104534087) (lf 52232104534087)) (node (lf 136355549855944) (lf 738668406630416398) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 7600770206283894702214) (lf 3457393) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1499191) (lf 7600842268271616311320) (lf 1499191) (lf 1499191)) (node (lf 1089990970819895442) (lf 141297579819034) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 139104664576213) (lf 111055640870932) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14563877001) (lf 963859940656201752) (lf 14563877001) (lf 14563877001)) (node (lf 12685107357) (lf 8043537107742221467678) (lf 12685107357) (lf 12685107357)) (node (lf 67626206978123) (lf 1071967769371164705) (lf 67626206978123) (lf 67626206978123)) (node (lf 138005018534075) (lf 135250937036836) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1318945) (lf 1116987276527599660) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 9372062977818008420398) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523603999) (lf 130851011411976) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 13556875338) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13624254603) (lf 3162439) (lf 13624254603) (lf 13624254603)) (node (lf 1071953480082833550) (lf 1117012565295038554) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131405532717255) (lf 1157516373094875148) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389500973) (lf 7453232281387094294542) (lf 8389500973) (lf 8389500973))) (node (node (lf 114908697059469) (lf 3219847) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655861) (lf 7822131141761518780444) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587207) (lf 945847192018108454) (lf 48934106587207) (lf 48934106587207)) (node (lf 1684415537923154006) (lf 7453223280784909303834) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 102814874558603) (lf 954852741669879836) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341879) (lf 8043618172535514284062) (lf 8523341879) (lf 8523341879)) (node (lf 138003542139083) (lf 1157560360539963508) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245789) (lf 909817291930681380) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 2751766533) (lf 819754099167117364) (lf 2751766533) (lf 2751766533)) (node (lf 12101460473106039095304) (lf 9372062982216054931510) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 761945) (lf 9003083039456151584776) (lf 761945) (lf 761945)) (node (lf 3490065) (lf 137454926381166) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204363) (lf 3473693) (lf 1108019656671526962) (lf 1204363)) (node (lf 22542605918217) (lf 900822190994817082) (lf 22542605918217) (lf 22542605918217)) (node (lf 181425459019851) (lf 9298113888429124780108) (lf 181425459019851) (lf 181425459019851)) (node (lf 1925351) (lf 90169349013516) (lf 1925351) (lf 1925351))) (node (node (lf 112710479126669) (lf 3195219) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686289) (lf 9371648630159615164432) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 945844441963970574) (lf 5436448841) (lf 5436448841)) (node (lf 131407143362735) (lf 8781596013080202592270) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 46732801187861) (lf 734173610343907344) (lf 46732801187861) (lf 46732801187861)) (node (lf 9150418326558640242840) (lf 8043591149838238384156) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9076798002144061571270) (lf 1056876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950812216) (lf 137449289236506) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736280076) (lf 1116982328389730334) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499761) (lf 8855220876281263800364) (lf 499761) (lf 499761)) (node (lf 8389369947) (lf 74770146295816) (lf 8389369947) (lf 8389369947)) (node (lf 140204310257855) (lf 11140956198) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 13355835527) (lf 3506473) (lf 1108019656671527020) (lf 13355835527)) (node (lf 12416524425) (lf 1135017068199903304) (lf 12416524425) (lf 12416524425)) (node (lf 12249124504285802504204) (lf 137449759055994) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16040911047) (lf 130851279847436) (lf 16040911047) (lf 16040911047))) (node (node (lf 1216014783430770703) (lf 3473761) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 64324987412517) (lf 7379400274593406222360) (lf 64324987412517) (lf 64324987412517)) (node (lf 8855378520966094717072) (lf 115459526115348) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16846332147) (lf 1125990074983677972) (lf 16846332147) (lf 16846332147))) (node (node (lf 819742003801768070) (lf 1144003925214478352) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 4094124085) (lf 9298077833243826683932) (lf 4094124085) (lf 4094124085)) (node (lf 14564384921) (lf 141303753916466) (lf 14564384921) (lf 14564384921)) (node (lf 69827243499579) (lf 7748380198661611896868) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86441664369572614550798350) (lf 1144006675268616232) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 7600896323561772761134) (lf 1515681) (lf 1515681)) (node (lf 14832738461) (lf 7453223270889304653832) (lf 14832738461) (lf 14832738461)) (node (lf 3195139) (lf 15972810802) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110510650499207) (lf 3359035) (lf 110510650499207) (lf 110510650499207)) (node (lf 34637770711055) (lf 1144027565989544014) (lf 34637770711055) (lf 34637770711055)) (node (lf 61029271330887) (lf 1157555955245629448) (lf 61029271330887) (lf 61029271330887)) (node (lf 136355549610152) (lf 1071934784021889038) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 7600842271574514024582) (lf 3211639) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 65424633258023) (lf 8043618169236979400728) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308438262711230546) (lf 11006148641) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905641074869) (lf 108858899480596) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 32437673631771) (lf 1134996726496591896) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 6862972508620426952734) (lf 16980091061) (lf 16980091061)) (node (lf 67626341195859) (lf 141301337915474) (lf 67626341195859) (lf 67626341195859)) (node (lf 9372081034555501002938) (lf 945846087204618276) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 270353) (lf 819750800632234030) (lf 270353) (lf 270353)) (node (lf 179226167328839) (lf 9372026952319524274228) (lf 179226167328839) (lf 179226167328839)) (node (lf 14967070879) (lf 891787497708077064) (lf 14967070879) (lf 14967070879)) (node (lf 3178761) (lf 137452510462026) (lf 3178761) (lf 3178761)))) (node (node (node (lf 909811796654784651) (lf 3293511) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 1450033) (lf 1135039058432458864) (lf 1450033) (lf 1450033)) (node (lf 131405532717199) (lf 141296640294924) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574767) (lf 111060204470286) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 114908697043081) (lf 3375485) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825639465) (lf 9150296715071022415900) (lf 3825639465) (lf 3825639465)) (node (lf 12618104422856315822162) (lf 1157562554328760358) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204444672183) (lf 9224110711864247484442) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 120407194820747) (lf 1116982328255512604) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819325111) (lf 9371783745845017919518) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356811) (lf 630578715964833800) (lf 138003676356811) (lf 138003676356811)) (node (lf 1153060609606779068) (lf 945846088949710884) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 94569275629730) (lf 927840490224205876) (lf 94569275629730) (lf 94569275629730)) (node (lf 1646791) (lf 9298077849736501100602) (lf 1646791) (lf 1646791)) (node (lf 106390194915959185433296928) (lf 639588116256112652) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227925) (lf 909835981346619442) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 872488965) (lf 3440927) (lf 9002920943954426413126) (lf 872488965)) (node (lf 10920724719606218129416) (lf 963872585778118714) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 129207314784459) (lf 9372026966613175435342) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925283) (lf 7748371178268217606156) (lf 1925283) (lf 1925283))) (node (node (lf 918820095555379338) (lf 3342675) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16174686353) (lf 8043492064049366286352) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 1098966829294845966) (lf 5436416017) (lf 5436416017)) (node (lf 8855513644349823500462) (lf 9003083042754686468110) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981059645284720644) (lf 810737552788455440) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 67623924949019) (lf 7379535384781250838556) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901719) (lf 17248927854) (lf 8120901719) (lf 8120901719)) (node (lf 136905775554777) (lf 1098962979258777626) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 846764701413228684) (lf 783718705078321192) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 401441) (lf 7527109346167288709164) (lf 401441) (lf 401441)) (node (lf 6241820701) (lf 1071931485487005704) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099197104318) (lf 137450094542886) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1122313) (lf 3457327) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307602444) (lf 963882481382768716) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980237) (lf 725157614459142152) (lf 13758980237) (lf 13758980237)) (node (lf 15503777959) (lf 891789696731332620) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938927759) (lf 3424613) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025317) (lf 6198817661073102192664) (lf 134702591025317) (lf 134702591025317)) (node (lf 185823505580115) (lf 137449758998548) (lf 185823505580115) (lf 185823505580115)) (node (lf 16846315731) (lf 13556596756) (lf 16846315731) (lf 16846315731))) (node (node (lf 963870386419859590) (lf 774708756306296856) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 4094074925) (lf 8043744272225569259548) (lf 4094074925) (lf 4094074925)) (node (lf 16711885001) (lf 141300532609094) (lf 16711885001) (lf 16711885001)) (node (lf 140204713140467) (lf 9076545771971115532324) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 14966579355) (lf 837764099630121004) (lf 14966579355) (lf 14966579355)) (node (lf 2105505) (lf 9371783754641110941742) (lf 2105505) (lf 2105505)) (node (lf 6376087631) (lf 9076536749378697986056) (lf 6376087631) (lf 6376087631)) (node (lf 3260675) (lf 111063962566726) (lf 3260675) (lf 3260675)))) (node (node (node (lf 110512261243017) (lf 3350935) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524477583) (lf 1135023665269669972) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929432590) (lf 1125988426656464904) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 137454927306954) (lf 7453178238191565750286) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 26939175854089) (lf 3375481) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802102669479) (lf 6346391615862070296604) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771155) (lf 945846092506480676) (lf 134704738771155) (lf 134704738771155)) (node (lf 1117027414004367540) (lf 945866977925742612) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1270064574955225115) (lf 774708756574732316) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 9298010295745849426076) (lf 7822230222052832739358) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626072694859) (lf 1157559258746617938) (lf 67626072694859) (lf 67626072694859)) (node (lf 2072701) (lf 1125990074983792676) (lf 2072701) (lf 2072701))) (node (node (lf 1319057) (lf 927837191689322542) (lf 1319057) (lf 1319057)) (node (lf 118210990497927) (lf 9371864823832450269238) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114587343) (lf 7453376393276635529224) (lf 17114587343) (lf 17114587343)) (node (lf 3293449) (lf 135254024044626) (lf 3293449) (lf 3293449)))) (node (node (node (lf 42334217707533) (lf 3539273) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703087) (lf 1144052854756982908) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491791) (lf 88520215658510) (lf 131406606491791) (lf 131406606491791)) (node (lf 1648379043718479918) (lf 134149948997646) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7674566190327676371080) (lf 3473789) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639529) (lf 8043537106642709839900) (lf 8120639529) (lf 8120639529)) (node (lf 14564384967) (lf 13288128545) (lf 14564384967) (lf 14564384967)) (node (lf 140204310192311) (lf 7453232287984164061210) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8043492070650799079562) (lf 774708756708950046) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292335) (lf 8043744273325080887326) (lf 12819292335) (lf 12819292335)) (node (lf 120410684874907) (lf 630578717978099720) (lf 120410684874907) (lf 120410684874907)) (node (lf 69826975227999) (lf 9224317882944665042980) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 30239724216359) (lf 1080962877555081268) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512009) (lf 9371873833230728282170) (lf 13490512009) (lf 13490512009)) (node (lf 2105567) (lf 9002650696090946486284) (lf 2105567) (lf 2105567)) (node (lf 3408153) (lf 1098987168514752562) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 2483134469) (lf 3162407) (lf 1071965570348187718) (lf 2483134469)) (node (lf 11879653543) (lf 1135009371618508858) (lf 11879653543) (lf 11879653543)) (node (lf 1053962173398221003) (lf 9372026971011221946454) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 892965) (lf 9076536751577721241612) (lf 892965) (lf 892965))) (node (node (lf 1171471) (lf 3424599) (lf 1171471) (lf 1171471)) (node (lf 168229171789875) (lf 7600842263873569800208) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948559) (lf 88521021014036) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 11006148628) (lf 1974385) (lf 1974385))) (node (node (lf 14429659283) (lf 918823943845543952) (lf 14429659283) (lf 14429659283)) (node (lf 138001528610971) (lf 7896044218846057807900) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385241) (lf 17248977012) (lf 5973385241) (lf 5973385241)) (node (lf 16712114361) (lf 891797395863027738) (lf 16712114361) (lf 16712114361))) (node (node (lf 990895282853224588) (lf 900812295390167080) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564849) (lf 9371873825534146887724) (lf 1564849) (lf 1564849)) (node (lf 14832853205) (lf 84671522357256) (lf 14832853205) (lf 14832853205)) (node (lf 1056893) (lf 9224281855247157641254) (lf 1056893) (lf 1056893)))) (node (node (node (lf 40134926016521) (lf 3227955) (lf 40134926016521) (lf 40134926016521)) (node (lf 103365905588388) (lf 1135019267223158860) (lf 103365905588388) (lf 103365905588388)) (node (lf 990906280989769868) (lf 747686057956655112) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712081609) (lf 945832894810177548) (lf 16712081609) (lf 16712081609))) (node (node (lf 113811198697611) (lf 3309935) (lf 113811198697611) (lf 113811198697611)) (node (lf 134153036562613) (lf 6862900447727854010392) (lf 134153036562613) (lf 134153036562613)) (node (lf 133605361377491) (lf 10805788698) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 16375513108) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 48929945329673) (lf 837759151089598488) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107757) (lf 9371927859933582409756) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 1157559257941311558) (lf 1794139) (lf 1794139)) (node (lf 139105067163867) (lf 115459727441956) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 12819095695) (lf 954857689941966892) (lf 12819095695) (lf 12819095695)) (node (lf 1671368) (lf 9150548926545760272430) (lf 1671368) (lf 1671368)) (node (lf 8523604055) (lf 108860778528776) (lf 8523604055) (lf 8523604055)) (node (lf 3326211) (lf 134153707094086) (lf 3326211) (lf 3326211)))) (node (node (node (lf 900812294652502150) (lf 3473729) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403384938639) (lf 1117010366271782998) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967751) (lf 141296639574028) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930637) (lf 8781388847497343172622) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82209907429036952849072136) (lf 3473785) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16577454263) (lf 6862900449926877265948) (lf 16577454263) (lf 16577454263)) (node (lf 16443449557) (lf 11140382753) (lf 16443449557) (lf 16443449557)) (node (lf 69827109511255) (lf 137447141638164) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 102815008792731) (lf 837759151358033948) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 7527109338470707314718) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357895706) (lf 141303753916524) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366077) (lf 8781541981979301953572) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 29140078370853) (lf 1080959579020197934) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575462789254) (lf 9371909859828724056118) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 778333) (lf 909801898767892488) (lf 778333) (lf 778333)) (node (lf 3375377) (lf 16509747308) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9887797121270329483268) (lf 3293515) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3288670225) (lf 8043465042451602014224) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297806) (lf 747686058359308302) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735783) (lf 909805195020877838) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269907) (lf 3383707) (lf 1269907) (lf 1269907)) (node (lf 12416639129) (lf 9371720694350722990108) (lf 12416639129) (lf 12416639129)) (node (lf 14967038163) (lf 13557309514) (lf 14967038163) (lf 14967038163)) (node (lf 9372063017957968232630) (lf 10335174682) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 8043618172539877081226) (lf 837759151492251678) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325167) (lf 9371927861033094037534) (lf 17114325167) (lf 17114325167)) (node (lf 8191345281055680184474) (lf 6124958618387998687240) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138711701987074490430) (lf 9076870031144286797860) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 161631833538599) (lf 837769597188259894) (lf 161631833538599) (lf 161631833538599)) (node (lf 14564270217) (lf 9298140900131284402234) (lf 14564270217) (lf 14564270217)) (node (lf 2105565) (lf 9395404812) (lf 2105565) (lf 2105565)) (node (lf 3522841) (lf 1098989367538040882) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 1138823) (lf 3375389) (lf 1126015363751493682) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1080963977066709046) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081294923) (lf 9372081006510169096264) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105553) (lf 1098955282677137420) (lf 2105553) (lf 2105553))) (node (node (lf 112710479093899) (lf 3359055) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702673) (lf 7379400270195359711248) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 891801246435426318) (lf 5436465225) (lf 5436465225)) (node (lf 131407411798191) (lf 909805197302775822) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 46731190542357) (lf 3539327) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416524441) (lf 6862999529118679597084) (lf 12416524441) (lf 12416524441)) (node (lf 14967038151) (lf 17248698450) (lf 14967038151) (lf 14967038151)) (node (lf 66528440393817) (lf 130852219371546) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 33537051025421) (lf 963859941058854942) (lf 33537051025421) (lf 33537051025421)) (node (lf 516145) (lf 8043618178033072422952) (lf 516145) (lf 516145)) (node (lf 1810525) (lf 738665108095533064) (lf 1810525) (lf 1810525)) (node (lf 140204578824383) (lf 108862791794726) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13355786375) (lf 3326247) (lf 1071967769371443274) (lf 13355786375)) (node (lf 12416524453) (lf 981894680869027912) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 9372081032898448162936) (lf 1679437) (lf 1679437)) (node (lf 1892551) (lf 111060070252556) (lf 1892551) (lf 1892551))) (node (node (lf 1215997190170869775) (lf 3375457) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 33538661834789) (lf 5829873772398985314328) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948553) (lf 108862456250388) (lf 16174948553) (lf 16174948553)) (node (lf 16174948529) (lf 90167201529876) (lf 16174948529) (lf 16174948529))) (node (node (lf 14429708435) (lf 1080953530431176720) (lf 14429708435) (lf 14429708435)) (node (lf 137451571470490) (lf 9371783744745506291740) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564384981) (lf 111061479538738) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979483) (lf 9224480007033692536858) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10551816850933027127310) (lf 981877088682983464) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1548449) (lf 7600878309163263246382) (lf 1548449) (lf 1548449)) (node (lf 16980353237) (lf 90169080578056) (lf 16980353237) (lf 16980353237)) (node (lf 2105593) (lf 13556596786) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9740205152083657170948) (lf 3424565) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1433647) (lf 1080977171206242382) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 945844441561317384) (lf 61028197556295) (lf 61028197556295)) (node (lf 136355549855912) (lf 9529622542) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 7600842263877932630150) (lf 3482023) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 7822230218754297856024) (lf 31339772796967) (lf 31339772796967)) (node (lf 1089990970954113170) (lf 1157555956453589018) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 139104664576181) (lf 115454224252948) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14564139161) (lf 981874339165716504) (lf 14564139161) (lf 14564139161)) (node (lf 16980091067) (lf 6862963501421172195358) (lf 16980091067) (lf 16980091067)) (node (lf 51133398212635) (lf 1071967772794011722) (lf 51133398212635) (lf 51133398212635)) (node (lf 138004481663163) (lf 137449960325156) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 270367) (lf 1135001675037114412) (lf 270367) (lf 270367)) (node (lf 1468220762757857351) (lf 9372080992216517935150) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070935) (lf 134149546344456) (lf 14967070935) (lf 14967070935)) (node (lf 3514795) (lf 130855440597066) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10403045515) (lf 3211591) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176731410574) (lf 1135026963804553306) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 113813078204559) (lf 9395511308) (lf 113813078204559) (lf 113813078204559)) (node (lf 68726792233005) (lf 8781397854696597929998) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114908697059465) (lf 3244411) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825655849) (lf 7895918118056491204636) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254343) (lf 141298385125414) (lf 65426915254343) (lf 65426915254343)) (node (lf 1684412239320891446) (lf 7748371185964799000602) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 120407060603019) (lf 963859940924637212) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228243487) (lf 8855274911780210950174) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066955) (lf 1157562559563251828) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067245757) (lf 9002920925262728740900) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3557138469) (lf 837768497676632116) (lf 3557138469) (lf 3557138469)) (node (lf 1477229061658451976) (lf 9372080996614564446262) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1056857) (lf 6051171644292049518604) (lf 1056857) (lf 1056857)) (node (lf 3522833) (lf 135256305746036) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335435) (lf 3490077) (lf 7748542346939895201862) (lf 1335435)) (node (lf 26940786663433) (lf 918836589504331834) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416455883) (lf 9372026965513663807564) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990887) (lf 738667308058443788) (lf 1990887) (lf 1990887))) (node (node (lf 112711552868493) (lf 3227987) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686381) (lf 6346391609265000529936) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 88520216379406) (lf 7583965261) (lf 7583965261)) (node (lf 140203773255855) (lf 1071934784022609934) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10182836931263069331460) (lf 756694357259911184) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1531963) (lf 9371756723147742019612) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 2105452) (lf 1777753) (lf 1777753)) (node (lf 13872528070710259286072) (lf 891797393312727066) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 85837127663781805736230924) (lf 1134996726899245086) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499745) (lf 9297942734051098345516) (lf 499745) (lf 499745)) (node (lf 6241869853) (lf 891787497707831304) (lf 6241869853) (lf 6241869853)) (node (lf 140203773386943) (lf 130853024677926) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1368199) (lf 3522857) (lf 1126034055449444460) (lf 1368199)) (node (lf 6789194545579406164104) (lf 1144024267454660680) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027432139) (lf 725156514947497992) (lf 14027432139) (lf 14027432139)) (node (lf 16040911015) (lf 134149814779916) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387275) (lf 3490145) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987412501) (lf 7600761203478323494936) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 10805411860) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 11140382740) (lf 16443662547) (lf 16443662547))) (node (node (lf 963857191877623942) (lf 734172511369134104) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 4094124077) (lf 8043708243428550230044) (lf 4094124077) (lf 4094124077)) (node (lf 14564368585) (lf 141304022384690) (lf 14564368585) (lf 14564368585)) (node (lf 1702429936701104218) (lf 747687705345048612) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 10551960982613844549646) (lf 783720904101576748) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105529) (lf 8043618181331607306286) (lf 2105529) (lf 2105529)) (node (lf 16980353181) (lf 7748371176069194350600) (lf 16980353181) (lf 16980353181)) (node (lf 3219847) (lf 16375513138) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92919001391241) (lf 3391803) (lf 92919001391241) (lf 92919001391241)) (node (lf 61026049777679) (lf 981901277938794580) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232104501263) (lf 1098966828892192776) (lf 52232104501263) (lf 52232104501263)) (node (lf 16846282987) (lf 1098956382188765198) (lf 16846282987) (lf 16846282987))) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (node (lf 11437512784544570728498) (lf 9372026936926361485336) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 102762974726248130400632852) (lf 11007172644) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 1071965570347876372) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50029859676187) (lf 1144003925751349272) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 7600842271570151194654) (lf 12684992669) (lf 12684992669)) (node (lf 52232909905947) (lf 1071972170840522834) (lf 52232909905947) (lf 52232909905947)) (node (lf 9372081034554964132026) (lf 90167201644580) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1319071) (lf 837765199141748782) (lf 1319071) (lf 1319071)) (node (lf 118211393167559) (lf 9372080995515052818484) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967038159) (lf 909801896485994504) (lf 14967038159) (lf 14967038159)) (node (lf 3211529) (lf 14093746258) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1155085) (lf 3342663) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 1144046257687216240) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491847) (lf 1071945231396356108) (lf 131406606491847) (lf 131406606491847)) (node (lf 62129856700463) (lf 115458251046926) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114910844559501) (lf 3391869) (lf 114910844559501) (lf 114910844559501)) (node (lf 3825639449) (lf 9297870667660967264284) (lf 3825639449) (lf 3825639449)) (node (lf 12618104422856315822150) (lf 409633) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 136905775308983) (lf 91269800181786) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 120409073901723) (lf 1134996726765027356) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325103) (lf 8043681222930297585694) (lf 12819325103) (lf 12819325103)) (node (lf 122610245001371) (lf 6051162634893771505672) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153060609204125884) (lf 8781596025174830497828) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 98967322140834) (lf 954862087988478004) (lf 98967322140834) (lf 98967322140834)) (node (lf 13490512009) (lf 8043708259921224646714) (lf 13490512009) (lf 13490512009)) (node (lf 1827037) (lf 7305550241306580729868) (lf 1827037) (lf 1827037)) (node (lf 3277077) (lf 945864778902454322) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1409359877) (lf 3473695) (lf 9076707920249398837318) (lf 1409359877)) (node (lf 92919941079177) (lf 981886984287633466) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410282221707) (lf 9372081009808703979598) (lf 120410282221707) (lf 120410282221707)) (node (lf 1990819) (lf 738667311950757900) (lf 1990819) (lf 1990819))) (node (node (lf 918828891648401546) (lf 3391829) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 32439284441139) (lf 6420241635954756255760) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 1107974028549603342) (lf 7583965201) (lf 7583965201)) (node (lf 9372026984762365821102) (lf 9076870019049658892302) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10182981059645553156100) (lf 819744752043212816) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 94905178124558541550665754) (lf 7527109337371195686940) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401625) (lf 16375513121) (lf 5973401625) (lf 5973401625)) (node (lf 16712130777) (lf 1125984577425653786) (lf 16712130777) (lf 16712130777))) (node (node (lf 990879889489084556) (lf 810740302842593320) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 96718788214909369626001440) (lf 8043618180232095678508) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369933) (lf 1098953083653881864) (lf 8389369933) (lf 8389369933)) (node (lf 9445881518900173848766) (lf 891803992932794406) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13745036271621) (lf 3506479) (lf 13745036271621) (lf 13745036271621)) (node (lf 97318390243469) (lf 981896879892283468) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 1157503178686709768) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175128777) (lf 945832893065084940) (lf 16175128777) (lf 16175128777))) (node (node (lf 113810124972175) (lf 3211631) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702859460773) (lf 6346391613663047041048) (lf 134702859460773) (lf 134702859460773)) (node (lf 185823505596499) (lf 738678859909857306) (lf 185823505596499) (lf 185823505596499)) (node (lf 2007157) (lf 14093533204) (lf 2007157) (lf 2007157))) (node (node (lf 963870386419810438) (lf 783715955561054232) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 4094074909) (lf 8855419025868775440412) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 1071965573770756166) (lf 14564270233) (lf 14564270233)) (node (lf 140204713140459) (lf 11006263332) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 105014032031887) (lf 900814494413422636) (lf 105014032031887) (lf 105014032031887)) (node (lf 9445588753034933305504) (lf 9150512897748741242926) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 9224110701968642834440) (lf 8523604059) (lf 8523604059)) (node (lf 3285391) (lf 115462009143366) (lf 3285391) (lf 3285391)))) (node (node (node (lf 756688309946753158) (lf 3375425) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 131403519221927) (lf 1144030864524427348) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300615) (lf 1157503178955145228) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389533805) (lf 8781343811501069385742) (lf 8389533805) (lf 8389533805))) (node (node (lf 82208726765350394861289480) (lf 3408249) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16577405111) (lf 6420178592157042720796) (lf 16577405111) (lf 16577405111)) (node (lf 14832804051) (lf 1098968479837356068) (lf 14832804051) (lf 14832804051)) (node (lf 1135041812513849524) (lf 1071967769371164692) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10404369013426501156891) (lf 783715955829489692) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564735) (lf 8043591150937750011934) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 1157560358258262098) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084845) (lf 7453376408669798318116) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1351843) (lf 954858789453594670) (lf 1351843) (lf 1351843)) (node (lf 1035945575865450695) (lf 9371900852629469298742) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 14966972575) (lf 891787500258377736) (lf 14966972575) (lf 14966972575)) (node (lf 3244301) (lf 137453047332946) (lf 3244301) (lf 3244301)))) (node (node (node (lf 42333143932933) (lf 3195211) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288703017) (lf 5756068777307456864272) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297862) (lf 141296773791758) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1648386740299874350) (lf 135249460641806) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7674638256168252850316) (lf 3506557) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639513) (lf 6862963500321660567580) (lf 8120639513) (lf 8120639513)) (node (lf 16577667287) (lf 13288874054) (lf 16577667287) (lf 16577667287)) (node (lf 135805189939383) (lf 7748380193164053757978) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8043618172539944263826) (lf 783715955963707422) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12819292319) (lf 8855419026968287068190) (lf 12819292319) (lf 12819292319)) (node (lf 138003407855771) (lf 7748263089678137262088) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138711704186634747966) (lf 1098968476817391652) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1324087980348211239) (lf 1116991674574110772) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1712329) (lf 8043735281518988918842) (lf 1712329) (lf 1712329)) (node (lf 1826977) (lf 9076437672385918910476) (lf 1826977) (lf 1826977)) (node (lf 3424537) (lf 1126008766681628722) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 2483200005) (lf 3211559) (lf 1126008766681940038) (lf 2483200005)) (node (lf 101716168335497) (lf 1144016570873266234) (lf 101716168335497) (lf 101716168335497)) (node (lf 981897982156300426) (lf 9372026973210245202010) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 958501) (lf 9224110704167666089996) (lf 958501) (lf 958501))) (node (node (lf 25840603766799) (lf 3473751) (lf 25840603766799) (lf 25840603766799)) (node (lf 168229171806259) (lf 9371765723749927010320) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448465) (lf 90170758299668) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279995991998988336) (lf 90163309215764) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12282224793) (lf 927831143100301328) (lf 12282224793) (lf 12282224793)) (node (lf 104466222637210) (lf 8043618171436002656284) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901705) (lf 16509747233) (lf 8120901705) (lf 8120901705)) (node (lf 136905641107641) (lf 9224263834251578359834) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1302559) (lf 918826693899681832) (lf 1302559) (lf 1302559)) (node (lf 1564833) (lf 9298140892434703007788) (lf 1564833) (lf 1564833)) (node (lf 14832853197) (lf 7453178234893030866952) (lf 14832853197) (lf 14832853197)) (node (lf 1056889) (lf 9224317884044176670758) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40134926082057) (lf 3277107) (lf 40134926082057) (lf 40134926082057)) (node (lf 96768634421388) (lf 1144026466477916236) (lf 96768634421388) (lf 96768634421388)) (node (lf 1695823) (lf 9127075848) (lf 1695823) (lf 1695823)) (node (lf 16712081577) (lf 1071933684510982156) (lf 16712081577) (lf 16712081577))) (node (node (lf 113810124955783) (lf 3375473) (lf 113810124955783) (lf 113810124955783)) (node (lf 134152768102564) (lf 7600770210677578252312) (lf 134152768102564) (lf 134152768102564)) (node (lf 1089990970954121427) (lf 17248239642) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 66528305913909) (lf 16509747220) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10330573028833030774804) (lf 900809545872900120) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107741) (lf 9372026939125384740892) (lf 8389107741) (lf 8389107741)) (node (lf 51133398278219) (lf 1126008769299300422) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067032763) (lf 11006738468) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14966579343) (lf 963864889196724268) (lf 14966579343) (lf 14966579343)) (node (lf 1736904) (lf 9371909855430677545006) (lf 1736904) (lf 1736904)) (node (lf 6376054815) (lf 111059801817096) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 135253218738246) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900812294652559497) (lf 3506497) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 131404458745999) (lf 1135024764781297750) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858267791) (lf 738678858970333196) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930605) (lf 9076536752677232869390) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907429036952849055752) (lf 3506553) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16577388711) (lf 7379409283991684235292) (lf 16577388711) (lf 16577388711)) (node (lf 16443482325) (lf 11141390374) (lf 16443482325) (lf 16443482325)) (node (lf 69827109511223) (lf 90170288537626) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120407194837147) (lf 900809546141335580) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341883) (lf 7600896314765679738910) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439179) (lf 137449758998636) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 9002902910864219226148) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 24741763391493) (lf 1116988376039227438) (lf 24741763391493) (lf 24741763391493)) (node (lf 1035945575865442438) (lf 9371927874227233570870) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 778329) (lf 9002920909869565952008) (lf 778329) (lf 778329)) (node (lf 3408145) (lf 16778215532) (lf 3408145) (lf 3408145)))) (node (node (node (lf 81000834017453136398098436) (lf 3342667) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7583703081) (lf 5829873768000938803216) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125265038) (lf 1157516373229092878) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 1071934784022134798) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1728659) (lf 3408255) (lf 1728659) (lf 1728659)) (node (lf 16711622839) (lf 6715398554930970476572) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 17248632906) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 108861986488346) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1286173) (lf 900809546275553310) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 9372026940224896368670) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029675162) (lf 78074452492296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204578889967) (lf 9224443983734231646244) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 100617059377319) (lf 900819991971561526) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646729) (lf 9371927876426256826426) (lf 1646729) (lf 1646729)) (node (lf 1810593) (lf 76969169551372) (lf 1810593) (lf 1810593)) (node (lf 3195163) (lf 1107996566926999602) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 1204359) (lf 3391773) (lf 135247849947186) (lf 1204359)) (node (lf 1384489) (lf 1116992774085738550) (lf 1384489) (lf 1384489)) (node (lf 181424653697099) (lf 8855365009061525962828) (lf 181424653697099) (lf 181424653697099)) (node (lf 1712289) (lf 84671790792716) (lf 1712289) (lf 1712289))) (node (node (lf 112711552835723) (lf 3408207) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174686383) (lf 7600761199080276983824) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 1157533965415399438) (lf 7583965263) (lf 7583965263)) (node (lf 140203773452495) (lf 8781559984283183562766) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801155093) (lf 734170311808974864) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622825) (lf 7379508363183486566428) (lf 16711622825) (lf 16711622825)) (node (lf 16577716439) (lf 884769) (lf 16577716439) (lf 16577716439)) (node (lf 66528440393785) (lf 134150754304026) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 85835946946058649289785356) (lf 981874339568369694) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516129) (lf 9372026945722454507560) (lf 516129) (lf 516129)) (node (lf 6241869909) (lf 747672307484491784) (lf 6241869909) (lf 6241869909)) (node (lf 140204310388959) (lf 111061815083046) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1171591) (lf 3424553) (lf 1098989367538319434) (lf 1171591)) (node (lf 11342749833) (lf 1080973872671359048) (lf 11342749833) (lf 11342749833)) (node (lf 59928551710733) (lf 88520216551438) (lf 59928551710733) (lf 59928551710733)) (node (lf 1892519) (lf 115458116829196) (lf 1892519) (lf 1892519))) (node (node (lf 1216014782356914191) (lf 3408225) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 33538661834773) (lf 6641530511643681980440) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027399313) (lf 141300532297748) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011731607728) (lf 1071946878649925652) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14429905043) (lf 1116982327450206224) (lf 14429905043) (lf 14429905043)) (node (lf 137451705688218) (lf 8043681221830785957916) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564384969) (lf 17247862834) (lf 14564384969) (lf 14564384969)) (node (lf 69827377979451) (lf 91270471270436) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10551960966121102983182) (lf 1080956280485314600) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 2105533) (lf 7896026214343152943150) (lf 2105533) (lf 2105533)) (node (lf 14832803997) (lf 738665109035188232) (lf 14832803997) (lf 14832803997)) (node (lf 2105585) (lf 14093533234) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9740205152083657228297) (lf 3359031) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 26941189316623) (lf 1117005968225271886) (lf 26941189316623) (lf 26941189316623)) (node (lf 43435743043599) (lf 141296371859464) (lf 43435743043599) (lf 43435743043599)) (node (lf 131956832010408) (lf 78068681179150) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 7600842271574581174410) (lf 3506545) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 65424767508531) (lf 8043591147639215128600) (lf 65424767508531) (lf 65424767508531)) (node (lf 1744981) (lf 1098966830100152346) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 7248166932) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 972878685320454280) (lf 1080953530968047640) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058221) (lf 8043555122140730982430) (lf 12685058221) (lf 12685058221)) (node (lf 67626206978075) (lf 1157555959674814538) (lf 67626206978075) (lf 67626206978075)) (node (lf 9372081034555501134042) (lf 891802890870865956) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 270365) (lf 1144008874291871788) (lf 270365) (lf 270365)) (node (lf 179225630408775) (lf 9371765743541136310324) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967070927) (lf 135249057988616) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 134153975529546) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13624270987) (lf 3227975) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 1144034163059310682) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131406606491851) (lf 17248124940) (lf 131406606491851) (lf 131406606491851)) (node (lf 1957999) (lf 9529868302) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559503) (lf 3277179) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825655833) (lf 8043492070646436053020) (lf 3825655833) (lf 3825655833)) (node (lf 52232641470535) (lf 1157560355305472038) (lf 52232641470535) (lf 52232641470535)) (node (lf 1684415537855774774) (lf 9002749782979330211866) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 120409073885339) (lf 981874339434151964) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341871) (lf 9150422816960100646942) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356819) (lf 1126035157578367094) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153060609606975708) (lf 9076707901557701165092) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3557072901) (lf 900818892459933748) (lf 3557072901) (lf 3557072901)) (node (lf 14027399367) (lf 8043681238323460374586) (lf 14027399367) (lf 14027399367)) (node (lf 729121) (lf 6124958620587021942796) (lf 729121) (lf 729121)) (node (lf 3178773) (lf 137455329034356) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335443) (lf 3359007) (lf 909835983628353606) (lf 1335443)) (node (lf 31338833174537) (lf 927843788759089210) (lf 31338833174537) (lf 31338833174537)) (node (lf 129206509478091) (lf 9372081008709192351820) (lf 129206509478091) (lf 129206509478091)) (node (lf 1892515) (lf 7305649320498383061004) (lf 1892515) (lf 1892515))) (node (node (lf 112711552966797) (lf 3277139) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879653521) (lf 6862900443329807499280) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 1071934785297694734) (lf 5436448785) (lf 5436448785)) (node (lf 9372026984762366017742) (lf 1098956382189486094) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10182981046451145187332) (lf 774708755769425936) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 67624059232283) (lf 6863008536317934354460) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401685) (lf 15972810785) (lf 5973401685) (lf 5973401685)) (node (lf 13872528070710125068344) (lf 909811792090644506) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 103914386186381) (lf 1144003926154002462) (lf 103914386186381) (lf 103914386186381)) (node (lf 466993) (lf 9371729710346070769708) (lf 466993) (lf 466993)) (node (lf 6241820749) (lf 909801896485748744) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099734106334) (lf 134151559610406) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1630343) (lf 3506477) (lf 1126035154961088620) (lf 1630343)) (node (lf 1417261) (lf 927853684363739212) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 630578723279699976) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781959) (lf 135249326424076) (lf 16577781959) (lf 16577781959))) (node (node (lf 96216999387271) (lf 3514795) (lf 96216999387271) (lf 96216999387271)) (node (lf 64324987297813) (lf 7895909108658213191704) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033618231379) (lf 141303619682324) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846348531) (lf 409620) (lf 16846348531) (lf 16846348531))) (node (node (lf 963870386419859602) (lf 734173610880778264) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 4094124061) (lf 8043735265026314502172) (lf 4094124061) (lf 4094124061)) (node (lf 16711885013) (lf 909835987185123398) (lf 16711885013) (lf 16711885013)) (node (lf 1702428837122097210) (lf 8781397866791225835556) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10671579279) (lf 810742501865848876) (lf 10671579279) (lf 10671579279)) (node (lf 1450145) (lf 8855274920576303972398) (lf 1450145) (lf 1450145)) (node (lf 1826911) (lf 8781388844198808289288) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 16509747250) (lf 3227907) (lf 3227907)))) (node (node (node (lf 110511187435657) (lf 3506491) (lf 110511187435657) (lf 110511187435657)) (node (lf 11142328850567662002190) (lf 1080980469741125716) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 61028197523471) (lf 1157559253780561928) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943819) (lf 84671925010446) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 3309943) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437512784544570728486) (lf 9372080980121890029592) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 12544308438262711230484) (lf 17248321572) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1135043461982863572) (lf 1098987168514752532) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 50031738724379) (lf 734173611149213724) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091053) (lf 8043564129339985739806) (lf 16980091053) (lf 16980091053)) (node (lf 52232909840411) (lf 1157555960211685458) (lf 52232909840411) (lf 52232909840411)) (node (lf 9298289549712696230074) (lf 1098968476816916516) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319069) (lf 900815593925050414) (lf 1319069) (lf 1319069)) (node (lf 127007486189767) (lf 8043618185729653817398) (lf 127007486189767) (lf 127007486189767)) (node (lf 17114587351) (lf 1071931485487251464) (lf 17114587351) (lf 17114587351)) (node (lf 3227913) (lf 130855977467986) (lf 3227913) (lf 3227913)))) (node (node (node (lf 24740957921293) (lf 3424585) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719401) (lf 1135043456478969976) (lf 3288719401) (lf 3288719401)) (node (lf 122609439662223) (lf 1098966829160628236) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826438094895) (lf 9530343438) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 114910844559497) (lf 3416479) (lf 114910844559497) (lf 114910844559497)) (node (lf 8120639541) (lf 9371657643955939688476) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748167) (lf 1318962) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310421719) (lf 747682203894595610) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 120409073868947) (lf 1144003926019784732) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325087) (lf 8043708244528061857822) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356763) (lf 6124949611188743929864) (lf 138003676356763) (lf 138003676356763)) (node (lf 2089087) (lf 9002956954059747770404) (lf 2089087) (lf 2089087))) (node (node (lf 98967590576290) (lf 963869287243235380) (lf 98967590576290) (lf 98967590576290)) (node (lf 14027399367) (lf 8855364999165921312826) (lf 14027399367) (lf 14027399367)) (node (lf 1827033) (lf 639588120148426764) (lf 1827033) (lf 1827033)) (node (lf 3293461) (lf 108858899480626) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 2483101701) (lf 3490079) (lf 9224281872839343685702) (lf 2483101701)) (node (lf 11342766245) (lf 1080966176089964602) (lf 11342766245) (lf 11342766245)) (node (lf 129207314800843) (lf 9372026969911710318676) (lf 129207314800843) (lf 129207314800843)) (node (lf 133056612319394) (lf 8781388846397831544844) (lf 133056612319394) (lf 133056612319394))) (node (node (lf 918828892453707914) (lf 3424597) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1378133375436881971) (lf 7600833256674315042832) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027448525) (lf 1125988427059118094) (lf 14027448525) (lf 14027448525)) (node (lf 9372026984762097385646) (lf 738675003700232212) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10671562899) (lf 837759150552727568) (lf 10671562899) (lf 10671562899)) (node (lf 11585104751533025091610) (lf 7600896313666168111132) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973385289) (lf 16375881844) (lf 5973385289) (lf 5973385289)) (node (lf 16712130745) (lf 7453376403172240179226) (lf 16712130745) (lf 16712130745))) (node (node (lf 990895282853224602) (lf 819747502097350696) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564861) (lf 7600977387255553949740) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 1107960283042840584) (lf 6241755165) (lf 6241755165)) (node (lf 2105473) (lf 7748542329347709157414) (lf 2105473) (lf 2105473)))) (node (node (node (lf 22541666230281) (lf 3162419) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915460010125) (lf 1080976071694614604) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432077) (lf 88519813005320) (lf 14027432077) (lf 14027432077)) (node (lf 16711999689) (lf 1107962482066341900) (lf 16711999689) (lf 16711999689))) (node (node (lf 113811198713999) (lf 3244399) (lf 113811198713999) (lf 113811198713999)) (node (lf 103366442524836) (lf 6420178589958019465240) (lf 103366442524836) (lf 103366442524836)) (node (lf 120410953392339) (lf 738675009941438490) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389599349) (lf 884756) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 810737553325326360) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 9150566931048665137180) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 1157555959406379078) (lf 16711884953) (lf 16711884953)) (node (lf 140204713140443) (lf 108862657576996) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 122606218076303) (lf 918828892922937388) (lf 122606218076303) (lf 122606218076303)) (node (lf 14295867593) (lf 9298086850338686091310) (lf 14295867593) (lf 14295867593)) (node (lf 6376087583) (lf 91268592222216) (lf 6376087583) (lf 6376087583)) (node (lf 3293443) (lf 13288439878) (lf 3293443) (lf 3293443)))) (node (node (node (lf 900803498022609030) (lf 3408193) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 131403519221903) (lf 981902377450422358) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967755) (lf 88520081440780) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584194637) (lf 90169483231246) (lf 7584194637) (lf 7584194637))) (node (node (lf 82209907356971112272592904) (lf 3424633) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12819292327) (lf 6641539521041959993372) (lf 12819292327) (lf 12819292327)) (node (lf 134705007206611) (lf 1125990077601628196) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982617780) (lf 1107996566926999572) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1270064576834273307) (lf 810737553593761820) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228341815) (lf 8043600158137004769310) (lf 4228341815) (lf 4228341815)) (node (lf 67626072694811) (lf 1157562557281550418) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732019293) (lf 7748524313849688014884) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1368227) (lf 963865988708352046) (lf 1368227) (lf 1368227)) (node (lf 963883583378350214) (lf 8855401025763917086774) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 17114587295) (lf 9002902895471056437256) (lf 17114587295) (lf 17114587295)) (node (lf 3211535) (lf 15972810860) (lf 3211535) (lf 3211535)))) (node (node (node (lf 42334217805837) (lf 3244363) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288702993) (lf 5829855753602429288464) (lf 3288702993) (lf 3288702993)) (node (lf 8191291231262545068174) (lf 738678859104550926) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735787) (lf 137448483930126) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7674638256168252850312) (lf 3539325) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639157) (lf 8043555121041219354652) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631495) (lf 17248600134) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372063017957968363734) (lf 8781397861293667696666) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8043618172539944263818) (lf 810737553727979550) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114325175) (lf 9150566932148176764958) (lf 17114325175) (lf 17114325175)) (node (lf 138003407790235) (lf 630578721870413832) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138711704186634616894) (lf 1107975676206350372) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 161631296618535) (lf 1135006073083625524) (lf 161631296618535) (lf 161631296618535)) (node (lf 14027399305) (lf 8855419042361449857082) (lf 14027399305) (lf 14027399305)) (node (lf 1810649) (lf 738667307118788620) (lf 1810649) (lf 1810649)) (node (lf 3473689) (lf 945866977925742642) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 9597689991) (lf 3227943) (lf 9003083073541012045894) (lf 9597689991)) (node (lf 12416524455) (lf 927851485340483656) (lf 12416524455) (lf 12416524455)) (node (lf 1053955576194228362) (lf 9372081016405773746266) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 195720855257124) (lf 91268860657676) (lf 195720855257124) (lf 195720855257124))) (node (node (lf 43432789811215) (lf 3211609) (lf 43432789811215) (lf 43432789811215)) (node (lf 1482805) (lf 8043618164838932889616) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 91270269943828) (lf 14027432137) (lf 14027432137)) (node (lf 13577380161132323012656) (lf 891802890870751252) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14429708441) (lf 954852740864573456) (lf 14429708441) (lf 14429708441)) (node (lf 137451705696443) (lf 8855274910680699322396) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973286937) (lf 17248993398) (lf 5973286937) (lf 5973286937)) (node (lf 16711884985) (lf 8781559990880253329434) (lf 16711884985) (lf 16711884985))) (node (node (lf 34636696870927) (lf 927833893154439208) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105535) (lf 9371927868729675431980) (lf 2105535) (lf 2105535)) (node (lf 16980353243) (lf 9076491713382424199176) (lf 16980353243) (lf 16980353243)) (node (lf 1056881) (lf 9003083055948826001446) (lf 1056881) (lf 1056881)))) (node (node (node (lf 9740061028098951421956) (lf 3309875) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 103365905588364) (lf 954876381639639118) (lf 103365905588364) (lf 103365905588364)) (node (lf 44535523139655) (lf 10805641224) (lf 44535523139655) (lf 44535523139655)) (node (lf 16174882985) (lf 1107962482066817036) (lf 16174882985) (lf 16174882985))) (node (node (lf 113811198828687) (lf 3408241) (lf 113811198828687) (lf 113811198828687)) (node (lf 134153036538020) (lf 7822131139562495524888) (lf 134153036538020) (lf 134153036538020)) (node (lf 981902380739747986) (lf 891797397272313882) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8389566517) (lf 16778215444) (lf 8389566517) (lf 8389566517))) (node (node (lf 10330573028833030774792) (lf 927831143637172248) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685107381) (lf 9372080982320913285148) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978131) (lf 1157562556476244038) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204578791643) (lf 130852890460196) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 122608365592719) (lf 981879287706239020) (lf 122608365592719) (lf 122608365592719)) (node (lf 1736908) (lf 9298239972726016966702) (lf 1736908) (lf 1736908)) (node (lf 8523604047) (lf 115457848393736) (lf 8523604047) (lf 8523604047)) (node (lf 3416479) (lf 137452242026566) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9597722763) (lf 3522881) (lf 9597722763) (lf 9597722763)) (node (lf 855780697969049742) (lf 1144031964036055126) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405666967695) (lf 1157515273583230988) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722466349) (lf 91268994875406) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 79724190736521) (lf 3539321) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974287311014) (lf 7526983236581629083676) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1098999269854716114) (lf 17248337958) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528440148023) (lf 738675004639838234) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 102814874558611) (lf 918823944650850332) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309039) (lf 7822257243650597011486) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139091) (lf 141304022384748) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 9076689887159191650340) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 29139809902597) (lf 1135002774548742190) (lf 29139809902597) (lf 29139809902597)) (node (lf 1646665) (lf 9372026953419035902006) (lf 1646665) (lf 1646665)) (node (lf 778321) (lf 9076707886164538376200) (lf 778321) (lf 778321)) (node (lf 3440913) (lf 134156391448686) (lf 3440913) (lf 3440913)))) (node (node (node (lf 95117487743115) (lf 3391821) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703057) (lf 6420169578360718196752) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092016033906830) (lf 9529729038) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735727) (lf 1098956382189010958) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161240211) (lf 3441023) (lf 14161240211) (lf 14161240211)) (node (lf 12416622761) (lf 6862972507520915324956) (lf 12416622761) (lf 12416622761)) (node (lf 14430134471) (lf 14093533217) (lf 14430134471) (lf 14430134471)) (node (lf 9372063017957162926262) (lf 111061009776666) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 15944730714125) (lf 918823944785068062) (lf 15944730714125) (lf 15944730714125)) (node (lf 9371806279240076607646) (lf 9372080983420424912926) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9224371956933029609626) (lf 639585917232857096) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204578889951) (lf 9076897052742051069988) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 96218610196615) (lf 927841589735833654) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027399305) (lf 9298239979323086733370) (lf 14027399305) (lf 14027399305)) (node (lf 1777873) (lf 891789696731086860) (lf 1777873) (lf 1777873)) (node (lf 3244315) (lf 1126010965704917042) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 1335431) (lf 3440925) (lf 137447141638194) (lf 1335431)) (node (lf 26940786663461) (lf 1144014371850010678) (lf 26940786663461) (lf 26940786663461)) (node (lf 181425459003467) (lf 9298086866831360507980) (lf 181425459003467) (lf 181425459003467)) (node (lf 9445732885817342951584) (lf 693631315676971020) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 95118293082253) (lf 3457359) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686313) (lf 8043483056850111528976) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 1157536164438687758) (lf 5436465169) (lf 5436465169)) (node (lf 140203773452463) (lf 945833994321805326) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190509573) (lf 734172510832263184) (lf 46731190509573) (lf 46731190509573)) (node (lf 16711622809) (lf 7822230220953321111580) (lf 16711622809) (lf 16711622809)) (node (lf 16577650887) (lf 1319020) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259515480) (lf 135250265948186) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 85837127663781805736280084) (lf 1080953531370700830) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1056831) (lf 9372080988917983051816) (lf 1056831) (lf 1056831)) (node (lf 6241869901) (lf 9126969352) (lf 6241869901) (lf 6241869901)) (node (lf 140204310388927) (lf 115459861659686) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11208351879) (lf 3457321) (lf 9076870052035007725642) (lf 11208351879)) (node (lf 11879653513) (lf 1117002669690388552) (lf 11879653513) (lf 11879653513)) (node (lf 12249052440094493458444) (lf 10805583892) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16577847527) (lf 9396125708) (lf 16577847527) (lf 16577847527))) (node (node (lf 1216014783430656015) (lf 3440993) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 29140480991253) (lf 6862891440528599253016) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948497) (lf 111061479538708) (lf 16174948497) (lf 16174948497)) (node (lf 16577896691) (lf 1107975676205760532) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429905055) (lf 1134996725959720976) (lf 14429905055) (lf 14429905055)) (node (lf 1548349) (lf 7822338307344378200092) (lf 1548349) (lf 1548349)) (node (lf 16711885015) (lf 141303619682354) (lf 16711885015) (lf 16711885015)) (node (lf 68727731871803) (lf 7305658340891777351716) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10551960982613844549658) (lf 1116985077504344104) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1515697) (lf 9150404811357684154414) (lf 1515697) (lf 1515697)) (node (lf 16980353229) (lf 7305649318299359805448) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 884786) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92918464454791) (lf 3522871) (lf 92918464454791) (lf 92918464454791)) (node (lf 61026184060967) (lf 1135020366734786638) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197556239) (lf 1071945231127920648) (lf 61028197556239) (lf 61028197556239)) (node (lf 136354878521512) (lf 909805195020632078) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 7600842271574581174406) (lf 3539313) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34638307680295) (lf 9371765728147973521432) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135158293) (lf 1157560354500165658) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028021) (lf 909835981346619412) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269787) (lf 1116982327987077144) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 9371720695450234617886) (lf 12685058205) (lf 12685058205)) (node (lf 52232909905995) (lf 1098989370558283850) (lf 52232909905995) (lf 52232909905995)) (node (lf 9372081034555501134010) (lf 909817289648783396) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 270361) (lf 810743601377476654) (lf 270361) (lf 270361)) (node (lf 179226167279687) (lf 8043618184630142189620) (lf 179226167279687) (lf 179226167279687)) (node (lf 17114587355) (lf 137448081276936) (lf 17114587355) (lf 17114587355)) (node (lf 3383707) (lf 135253487173706) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13624369291) (lf 3260743) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664227982) (lf 1117024659922944112) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609439694991) (lf 909815644810723340) (lf 122609439694991) (lf 122609439694991)) (node (lf 69826572574799) (lf 108861181181966) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 97316510998665) (lf 3342715) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639543) (lf 8855148809891132719132) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003847) (lf 1125991177113255974) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672215) (lf 9076536759274302636058) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 102815008776331) (lf 1080953531236483100) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341855) (lf 9297996769550045495326) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066907) (lf 1157562559697469558) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445872513900345000124) (lf 9224281854147646013476) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99517413531813) (lf 918833290969448500) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270279) (lf 8855355991966666555450) (lf 14564270279) (lf 14564270279)) (node (lf 663585) (lf 78074720927756) (lf 663585) (lf 663585)) (node (lf 3195157) (lf 137455463252086) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 89070240874630) (lf 3408159) (lf 8781560015069509140550) (lf 89070240874630)) (node (lf 10920724719606218145800) (lf 954865386523361338) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 113813212455051) (lf 9298239990318203011150) (lf 113813212455051) (lf 113813212455051)) (node (lf 1990891) (lf 7453223273088327909388) (lf 1990891) (lf 1990891))) (node (node (lf 774704907479523466) (lf 3293523) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16174686377) (lf 7895918111459421437968) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 1157555955648282638) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762366017710) (lf 1107963581578444814) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10182981059645553180693) (lf 783715955024183312) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 67624193450011) (lf 9371765730346996776988) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401673) (lf 15973228654) (lf 5973401673) (lf 5973401673)) (node (lf 16712130805) (lf 945840589646479386) (lf 16712130805) (lf 16712130805))) (node (node (lf 121506572230797) (lf 774711505823563816) (lf 121506572230797) (lf 121506572230797)) (node (lf 1056825) (lf 9371765739143089799212) (lf 1056825) (lf 1056825)) (node (lf 8389369941) (lf 945830694041583624) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099733975230) (lf 135251071254566) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 954875282128011340) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832738507) (lf 1157502079175065608) (lf 14832738507) (lf 14832738507)) (node (lf 16577781927) (lf 137448349712396) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431687) (lf 3539297) (lf 113809185431687) (lf 113809185431687)) (node (lf 93091568025198314593222676) (lf 8043483061248158040088) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 185823237144659) (lf 135250735710228) (lf 185823237144659) (lf 185823237144659)) (node (lf 16577880275) (lf 13288128532) (lf 16577880275) (lf 16577880275))) (node (node (lf 963870386017157254) (lf 756694357796782104) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 8389107771) (lf 9298113862040845713436) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 1157536168196784198) (lf 14564368537) (lf 14564368537)) (node (lf 1702429936633724986) (lf 9002758795676143108132) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 12819095707) (lf 819749701120606252) (lf 12819095707) (lf 12819095707)) (node (lf 2105521) (lf 9297996778346138517550) (lf 2105521) (lf 2105521)) (node (lf 6376087639) (lf 9002749773083725561864) (lf 6376087639) (lf 6376087639)) (node (lf 3252619) (lf 16778215474) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110512261177481) (lf 3522875) (lf 110512261177481) (lf 110512261177481)) (node (lf 91277957943850287122137102) (lf 1117009266760155220) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465358) (lf 1107974028146950152) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250187) (lf 7305604285601620901902) (lf 16846250187) (lf 16846250187))) (node (node (lf 26939175854093) (lf 3342711) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639143) (lf 6198817663272125448220) (lf 12416639143) (lf 12416639143)) (node (lf 14564368595) (lf 945846087204503585) (lf 14564368595) (lf 14564368595)) (node (lf 1135043461982863540) (lf 1126008766681628692) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 50031738740763) (lf 756694358065217564) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091037) (lf 6862999530218191224862) (lf 16980091037) (lf 16980091037)) (node (lf 67626341195803) (lf 1098993768604794962) (lf 67626341195803) (lf 67626341195803)) (node (lf 9372076526007534436538) (lf 1107975676205875236) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1319065) (lf 918829992434565166) (lf 1319065) (lf 1319065)) (node (lf 113812943986823) (lf 9371846809433940754486) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967038111) (lf 1098953083654127624) (lf 14967038111) (lf 14967038111)) (node (lf 3260681) (lf 134154512400466) (lf 3260681) (lf 3260681)))) (node (node (node (lf 42333143965709) (lf 3457353) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719377) (lf 1144050655733727352) (lf 3288719377) (lf 3288719377)) (node (lf 131405532684431) (lf 1157562552583929868) (lf 131405532684431) (lf 131405532684431)) (node (lf 1648386740367253582) (lf 130851414065166) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 6493974569610265067656) (lf 3441021) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825541145) (lf 6862945485923151052828) (lf 3825541145) (lf 3825541145)) (node (lf 14564384979) (lf 2105394) (lf 14564384979) (lf 14564384979)) (node (lf 140204310323415) (lf 7305658335394219212826) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 6862900449933387776138) (lf 756694358199435294) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325179) (lf 8043735266125826129950) (lf 17114325179) (lf 17114325179)) (node (lf 138003407855819) (lf 76974940848136) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827243729007) (lf 9076743930354720194596) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1368103) (lf 981883685752750132) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 9298086856935755857978) (lf 14564270279) (lf 14564270279)) (node (lf 1827025) (lf 8781289767206029213708) (lf 1827025) (lf 1827025)) (node (lf 3326229) (lf 1071965570347876402) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1409392645) (lf 3522847) (lf 9224317901636362715206) (lf 1409392645)) (node (lf 97318121824393) (lf 1116994973108994106) (lf 97318121824393) (lf 97318121824393)) (node (lf 129207314768011) (lf 9372081013107238862932) (lf 129207314768011) (lf 129207314768011)) (node (lf 958573) (lf 9002749775282748817420) (lf 958573) (lf 958573))) (node (node (lf 918828892453732493) (lf 3359063) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 168228903354419) (lf 9371720687753653223440) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448521) (lf 1157562552718147598) (lf 14027448521) (lf 14027448521)) (node (lf 9372022478413690945710) (lf 10334978068) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12282175635) (lf 900809545336029200) (lf 12282175635) (lf 12282175635)) (node (lf 138001394393243) (lf 7822257242551085383708) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901717) (lf 16375619700) (lf 8120901717) (lf 8120901717)) (node (lf 16712114393) (lf 7748524308352129875994) (lf 16712114393) (lf 16712114393))) (node (node (lf 8117414157133615939724) (lf 837761900606865448) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564857) (lf 8855364991469339918380) (lf 1564857) (lf 1564857)) (node (lf 8389369885) (lf 1125974681820758024) (lf 8389369885) (lf 8389369885)) (node (lf 1056895) (lf 8781559997477323096102) (lf 1056895) (lf 1056895)))) (node (node (node (lf 40133852274697) (lf 3195187) (lf 40133852274697) (lf 40133852274697)) (node (lf 846773498580074636) (lf 1117004868713644108) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832738445) (lf 141296371138568) (lf 14832738445) (lf 14832738445)) (node (lf 15503794345) (lf 891789699281633292) (lf 15503794345) (lf 15503794345))) (node (node (lf 96217938911371) (lf 3285391) (lf 96217938911371) (lf 96217938911371)) (node (lf 1098981675520925860) (lf 6641539518842936737816) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 133605361361107) (lf 10335035418) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867093) (lf 15972810772) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 31337759285257) (lf 819744752580083736) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094009373) (lf 9298140883638609985564) (lf 4094009373) (lf 4094009373)) (node (lf 9150562459341049888920) (lf 1098987171535028294) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204713140411) (lf 111061680865316) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 122608365592731) (lf 927836092177694764) (lf 122608365592731) (lf 122608365592731)) (node (lf 14228750536) (lf 9371873826633658515502) (lf 14228750536) (lf 14228750536)) (node (lf 6376054863) (lf 9127215112) (lf 6376054863) (lf 6376054863)) (node (lf 3318163) (lf 130855172161606) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900812294115631238) (lf 3440961) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 105015105872015) (lf 1080981569252753494) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300559) (lf 76974471151628) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194605) (lf 7305649321597894688782) (lf 7584194605) (lf 7584194605))) (node (node (lf 82209907429036952849072140) (lf 3449251) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802505322663) (lf 6715326497336932417564) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443416787) (lf 1157562554194542628) (lf 16443416787) (lf 16443416787)) (node (lf 2023543) (lf 1098993765584617492) (lf 2023543) (lf 2023543))) (node (node (lf 1270064576834289691) (lf 819744752848519196) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228341807) (lf 7379535385880762466334) (lf 4228341807) (lf 4228341807)) (node (lf 67626072629275) (lf 141303619682412) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727329366109) (lf 891802893421166628) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1351717) (lf 981880387217866798) (lf 1351717) (lf 1351717)) (node (lf 1035941177416278150) (lf 9298122883533751631926) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9371950412022486253726) (lf 9076689871766028861448) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3244303) (lf 16375513196) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9887652997286160605188) (lf 3260747) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7583703085) (lf 7600743184681767469072) (lf 7583703085) (lf 7583703085)) (node (lf 8781587041621250719886) (lf 738668412871671822) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192090799) (lf 891790796242960398) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7674638256168252833928) (lf 3359103) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639145) (lf 9297933718055750565916) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068499) (lf 13556596769) (lf 135804653068499) (lf 135804653068499)) (node (lf 9372063017957968363702) (lf 9224119719063502241818) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8043618171440365453450) (lf 819744752982736926) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819226783) (lf 9298140884738121613342) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029675210) (lf 639585915219591176) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138711704186097745982) (lf 1125990074984267812) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 161631833489447) (lf 1144013272338382900) (lf 161631833489447) (lf 161631833489447)) (node (lf 1777865) (lf 9150566947541339553850) (lf 1777865) (lf 1777865)) (node (lf 1810641) (lf 747674506507747340) (lf 1810641) (lf 1810641)) (node (lf 3490073) (lf 1071967769371164722) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1122439) (lf 3260711) (lf 9076870049835984470086) (lf 1122439)) (node (lf 11342766217) (lf 954873083104755784) (lf 11342766217) (lf 11342766217)) (node (lf 1053962173263995018) (lf 9372063014101892137072) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1958119) (lf 9395650572) (lf 1958119) (lf 1958119))) (node (node (lf 43433863553039) (lf 3391835) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339638579237) (lf 9372026932528314974224) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948557) (lf 141298384551956) (lf 16174948557) (lf 16174948557)) (node (lf 13577380161132188794928) (lf 909817289648668692) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 14429905049) (lf 963859940119330832) (lf 14429905049) (lf 14429905049)) (node (lf 1126004373065261210) (lf 9150422815860589019164) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901657) (lf 16778215457) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812229816) (lf 9224281848650087874586) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 52228882915343) (lf 954855490918711336) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548473) (lf 9372026947921477763116) (lf 1548473) (lf 1548473)) (node (lf 14832853149) (lf 9224065665972369047560) (lf 14832853149) (lf 14832853149)) (node (lf 2105599) (lf 9224443984833743274022) (lf 2105599) (lf 2105599)))) (node (node (node (lf 9740205143287027277828) (lf 3326259) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 103365704188044) (lf 963883580894396494) (lf 103365704188044) (lf 103365704188044)) (node (lf 44535523106831) (lf 1157533965012746248) (lf 44535523106831) (lf 44535523106831)) (node (lf 16711753897) (lf 9076870017950147264524) (lf 16711753897) (lf 16711753897))) (node (node (lf 6420178585566483398790) (lf 3441009) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1098981675520925860) (lf 8043492068447412797464) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1089988771796639890) (lf 1157540563290570778) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 68727329169461) (lf 108856349179924) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84628054252200188107194376) (lf 954852741401444376) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107373) (lf 6862945487022662680606) (lf 12685107373) (lf 12685107373)) (node (lf 51133398278171) (lf 945866983227408458) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578660539) (lf 134151425392676) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 8191210140627843104910) (lf 1080958479508570156) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630279) (lf 9372026949020989390894) (lf 1630279) (lf 1630279)) (node (lf 6375989279) (lf 9127690248) (lf 6375989279) (lf 6375989279)) (node (lf 3449251) (lf 115462277578826) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10403029131) (lf 3547567) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176731410598) (lf 1080983768276009050) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609439695047) (lf 747686058225090572) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389501005) (lf 7305658328797149446158) (lf 8389501005) (lf 8389501005))) (node (node (lf 97316511015053) (lf 3187075) (lf 97316511015053) (lf 97316511015053)) (node (lf 1515577) (lf 7600770212876601507868) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 909818394999078950) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 7305649328194964455450) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120407060603027) (lf 927831143905607708) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228309023) (lf 7896044219945569435678) (lf 4228309023) (lf 4228309023)) (node (lf 121510733439131) (lf 1108019659557224564) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792886373586534460) (lf 7748542328248197529636) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3557105701) (lf 1144009973803499566) (lf 3557105701) (lf 3557105701)) (node (lf 48933166964745) (lf 9298276005921082507318) (lf 48933166964745) (lf 48933166964745)) (node (lf 778273) (lf 1125974681821478920) (lf 778273) (lf 778273)) (node (lf 3457297) (lf 135255903092846) (lf 3457297) (lf 3457297)))) (node (node (node (lf 112709673787531) (lf 3457357) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879702701) (lf 6641530507245635469328) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 10805690382) (lf 1712209) (lf 1712209)) (node (lf 132507191861423) (lf 8781541969884674048014) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 15944596496389) (lf 3473791) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416622745) (lf 7600842270470639566876) (lf 12416622745) (lf 12416622745)) (node (lf 16577650899) (lf 14094180434) (lf 16577650899) (lf 16577650899)) (node (lf 9372058511608756486326) (lf 115459056353306) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 33537051025429) (lf 927831144039825438) (lf 33537051025429) (lf 33537051025429)) (node (lf 516157) (lf 7600842277067709333544) (lf 516157) (lf 516157)) (node (lf 9224362949183415074970) (lf 8781289765007005958152) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204578889919) (lf 9224471005331995918372) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8486285992611741450374) (lf 963870386754863158) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270217) (lf 9372026955618059157562) (lf 14564270217) (lf 14564270217)) (node (lf 2105561) (lf 909804095509004300) (lf 2105561) (lf 2105561)) (node (lf 3277083) (lf 115455969345586) (lf 3277083) (lf 3277083)))))))
set_option maxRecDepth 524288 in
private def p37249 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e8c5f087a117c61adc1da8bd2a2571e7c3d28bdd0f422f8c32d8b8f2256311401887a317c21e542ff85f907620eac1d283b517a61adc28b858f0e1a234c3de8893099a051456381032261448e3cf87a517ba1e845f1865918d201bc8918b0ea25b019c0074c45a25644e4622512b8f3e1e8c5f085ff07620eac179913b22593136042800e988b1e7c3d18be117a6145c3d08be30d6e1e945ee8c450cb22f4432d8b8f0f2a0ebc1d2870d11aa1efc3ee83fb2256313454d827d0daa1b3489b860b0d2a090289bc06b01162a6c0e49136a2770bc41798b8100a22b1a89cc79f0f4a2f743d08be3076a2f4432c8c4587f6311289bc49301b544d613e84930d3d44ce19a875ea2632c3c0468198a25f23b4475512d828a2b1a895c60307620ebc04580f6a2531f143fc469583ce190a349c6950c121a4a893c2b9178944962ff83b10756007c0a251238bf20ec41d28198a2430e941ce87b3063d447e0318178a23b12cc446c001111a22dc3d8511b8c4e1a32877c62907b541fe3d287a30f3e189c877868c91bf010440cc8190f93237c3e44823904641fc1e3511987d20f5a88bc3af073a00ac012825ca22b03f4031800ea227154425851118f3e1744303416786da059c0df50eda1d643b2887c28703ce08aa57bd10f065e0cac57b510f95e60ce4590510d8f3614442d785e8a217437442b46fd8be21e7c37e4161873a17c40df415d82c20574007510980be024a883c347220b07340ca5103892a0ee286fc5e921be229a87fc5e921fe1dd2880c5e9213243fe86888a2a1fb0d1c0e6815f032923de47b88f911d143ee0e6834106d20eca818c3a7072e40c255ac09f013a2ad287cc6a90c2943de43183c6a1cf079c15a41758a5613720b9c175001205ca5ebc4970b8a43d48738bd70a56181a87ac5990b360ef2879c40b08e92aee55d809b158143c642a8392a1df183c37a50e7892e439c30350ed8456189410150d3a1a60e4a875c1d303aa08aa874c6a70ded439e1f38474a1cb0f3c00746fd88ea11ec326868e8df31be430586fca1c71ab437a50e18f8a22ba86fc70b21bb1efc46a50db8bd2201447688a4a17b42f40c250d983fa097286bc5a50b520ef2455c1cd0b5202340cb488191da224a416c7c3115617a2118c5930cc608c4214882d115a220286ac3932132434e42990d191f223da867c40b0af13dc67b885531ecd21061578393108223b442a4c5d8962055c44587fd91961ff262dcc5d18b60eca866c287068a432e0f3823699af0e5411c4cd599aa335c1d950c983160abc403884391ae210a863c6ad0c2943160f390c3868a0ada860c395073208e285fc6310c2942f640583930f86216a85dcfa70c2e3eaa85cccef19da0eca85bccdb19ba0eca85ac6250c2942ce1b4831aa1633dfc30b8f76a15f3ad430b8eb8a15b004c74f4f618c2e3d82855c407215321d444550a790ca1f5e46587d6a14b193c21047798f2e16e43bc50a38c4e18523d5c3c510c61eac4398404909323e442450a18c96185284fc70f0df5427630f877b0dfd1ebe3eb87af103a07d284dc7970b7a1de284cc7970ef1425e4768804a12b1e7434e9093872623044618858a1231abc261508f9116238e46588e2a11b0fa41e9489791f2225a845c8bb110723e4441508980c210c404850878c4e1bea607c7a50f421e7c6098669181d42161258c80a0f7007c007505f8d5e417a828d07b078921a645088688f6f005c81d800120a21ff23dac0010f6e1ed23ddc7bb1045420e4119081879241fe3dd886a8fab23843ea507d8f4a1e8c320864307ba08141e281f520f721a44508820a0f3187c3205077898a0ef283ac8630f5621cc20450738c3e1852838c64b0f4a1e7c30f868ca0df139c821c3c909662e2e43188e1111121d646588748f671e843cf8b8b0f66410c3a5506b85920a6a693c3e907b11ece3d98b8b20d61aa4693506d88620ef2831cccd0c32342a830c3af074a018421882390129349e69386171a491f9646f87e48f672e2c3d0879f0f66182c830503b82fa055281bc6b90d6e34e614c90670961223e450888e97af102c1de4bd5916e22323d9d06320da1aa435687b3206d20ee1f486408f6741bc3d98d5703de0e741d582dd1ac21e943d187a10bfe17c432083e90a1234e42738bd50ca62f5a3d9d06f03de0e741d582dd0a721e943d1883b0f66207c81d4bdf840a07da41dc7a30f4220ec446829717be12c2837c2c91ac2185c6ac506d971641ae3d0879f20c141a6259829b20cf223c450883ca0cb092c0fc506397161e843cf86b120c3410c3a3505f8f461e7c27f86f4a0bb05f400b811297bf1aec35f8bde90370a5c41b87ab103607da82dc2b50d9d41661548298a0af22dc41d5055880e414e000887520a3232c3d6504f809203d2826c0dd003a01740614bc18dbe2f025dec05d20992e263d287a1177a2e2243cc8a110f14136014800e97171e843cf860f0c9e410c3a48d0b0bf217c42bc860f1716412e30b8d18a0931024823c3c9207221ca5c5c7a30f422e2a5dec7a50f4219743318bbc9717135c3664b89971619645c45045804a003a821c3a5073a0c6a820c05d003a003a81fc05d001d40f63d183af0756190432183fb045540ee0fb82050c8540e64708862a06f354430b8d48a06b238440d503388860f22818c1d504b940be247827b0d39) (ReplayFast.packedGroup 6 0x33c0d5811d16f503463cf87a50f46307c0ae851b1802144460c85db0fe2048c56582ed10aa203c3d08c21067607140248795023a047c5bd887f06be0e4c0d5827901a22e140288c2e82bb1e7c3d287a3183e0bb43d08c210d722f4a08cc79f0f461e9460f8119022e306436e887e82470bb40e2851f020204ea024c7a10f3e1e9461087a3183e01ac5ec8acb038e147c17987df17922c2c3cf87a502462dec0248bd91596071c53585f907620e940ca814700be0574672800f17fe23a40af83590f8e306c40685b5034d33963d0879f0f4a30843d18c1f0fbe2f2435c8335009229ac3ca805f02ba003c5ff815f18361624393875a904f230c41347df8fbe0eac1d28bcf0569331e3d1879f21d1325e3d187a109ae1aac3664c8781f231ee02f800e908b0e4c09e88570fe7235c3f94123908a01243d2879f14d6048c5e8c121001d048e43f884500921e7c3d28a6b0246003a585cb3b0b2e04048a28b8102750b3642b839282471e7c3d187a5183e0b3436e8123183121161d8805d224d0b3607c87df03de1e7c3d187a5183e2f6456582f30a3e1e8461087950bf20ec41d2839d161606543598b3b0e12165c19d88d111a61f1c3de884511d60b343ad835522b11f7e02487a50f3e29ac3d18c1f0fbe003c07c8bd116f60484091887f18321be436e8cc719ca34a43d991211ace0c445ff4bd18f3e1e940248a6b0fbe003c5ec8acb16161acc3d18c1f05e6147c3ca8c7b0f7a2f4263dc7a10f3e1e9461083a5009229ac3ef800f01f217e41d8819516760cec2cb8bd915962c2c35980fb038e01ac3ca85f1100a23ac0c4875b02961c842bd8c1a8fbf1e943cf83b1075e0e7402e805f0fbe09740b08bbf16f6026c54f807f00fa2f746228d0a96171e843cf87a518421e8c60f85ff0bf20ec41d583a501f603e415c84dd032a2f2460a8b0b0d7232b23efc7a10f3e1e9461085f90be20e941ce805d00be018463d87b3064215f464b8bff0e4e306a224c7a50f46188c41d40d3a2160e4a024c0d3004a011e3d187a50c060ec41d780f50092011c32440d3803e1e7c3d28a9f17b22b2c01680d3180200dc01284490f831e943d19078889330cc61f87a50f3e180c2f8847b1892113460840d3804a1e94069802d0c0618dc1d7839d206e112486c86fc8893034c3cf87a5153e1e8c60f8bd91596147c0e3806b0f4230843ca8c110f7e2efc349809f04de323c64280d70892110c3ef8c870f8210c44548bdd0b2617a23dfc3af073a4362069c79f0f4a2a7c002800317b22b2c0e3806b14d62e1401a8279003e338c8ad87bf0fba036c0698487013230448729036a2b700d43cf87a30f4a307c179851f038e1fcc09e51578c3e190a8a9c1c7027e036c8a8c7f311ae1f723e1c1c711b61f0c3fb813aa29f155c60d50378f3e1e9430183af076203d454f85f1090e12346088bdd086211d25ecd12517b21e943cf87a118421e8c60f8795022a453c08c811701f603e45bd8b3b183221fc37c85110dba0b9c1af8cc71aa634a40a58149206e2ffc384912111ba0b34423c7c5108d2f6603587a50f3e29ac1d883a5073a003c02e805f00c22f640b08b3b16f645448ab887f023e30642dd91530f421e7c3d28c210676165c0e28795074a0e740c4880310161f1c3e1880d11e6069c3ad835922b31c841908bfea2af1e843cf87a518420cec2cb81c50f2a17e42f8835f22ae0624401880b0f8e1f0c40688f3034e1d6c2da87210afa306a8abc79f0f4a0e941ce9152a2ab23e4422515382920c6c5ff51518f3e1e943d08c210f46307c1d583a50d661ae415c8bc8a29f17e41d883a501f206525ecc5f907620e945ec514da1b606228a5c8db229322b43fb514780ca009c00751458676062a899c6b92265450e89d88a2a2831fcc46b88a6a27f1f043ef513d917644ee47c880ca27320dc464c8e1119144de3d187a10f3e1a9c37a86f70d9e137c160829d226312bc895d067052d449e02f8160a247207c82b8296a1fb08940f550c98f461e8430986ce9ab318343204c458f4a1e843cf8c45219230825e2cd251ab20eac1ce8bc483d7074c0f550e78bd21c3486e88a6a19319745d04d31978619ac6094c458f4a1e7c6224ce38f4a1e8c3244c458cb2198c5cf4c0b87f60ee25f0c7c50fc52f763cf87a1181a1e9460586531a152f6e0e290c897b3017c0ca4bd38f2a2f46469870c979f1e943d18625042a190a5e2cce3171f0b74164887e9703201447687f091831f044604b0f87560e9435982be90df2364461886e961704140818b0a958f02c45e14a9b83ae0afa415c7c5105521fe43f8d1910fe1e7c3d18be10f422f8c1d583a50d72449a43fc79f0f4a2f743d18be110fe2f3c28d848f0f422f8c50387950bfe17e41d883ab074a1acc320860b0d9e2a6c5c782770cb60ce434f88bd117e1ef43df88eb11aa1d7c38685970b120bcc5878bdb158e065487e814502c641ea54dc7a30f421e9443f86410c161b3c32483ab074a439a43fc79f0f4a2f745e98bd109161e845f186590b261e8c5f0879507560e9454d806b085221f443f87bd0f8222f4478869f071209dc13d875f171e2e0435986b9178a079c15f4a9b8f3e2f4c5e88c450062180c1d883af01ee448c54d4bd3a2562f4c6ab83b50f3e1e8c3d085ff0be21b3435386ab1ab235241f48d310a12139c5ec4bd38f3e)) (q (ReplayFast.packedGroup 6 0x1e7c6098049178619ac3df40ad8f4a180c05683cf0daa187c37e87a50f460ebc1ce90d90c8502b63cf87a101722a8460980ad222e1efe3d0879f18261e945e18693013e323a3cac8c5019f22b43f040b98762180c1d7904e815b1e843cf8049075e0e74332866b178600ac13240478f421e7c3d18c2300921e5435980b9224a2b340e382f30a3e1c3446a88d70fba22fc067806b015a011c550827d09261a7406d8665006e00d46018b870daa304c3df87f68dab180c2f883cf08f502b6067806b0f421e7c3d18c230d6602e48928acd05e61e5428f870d11aa235c45f87dd038e012404c80d1154202b40578bc3182609c4242866b0d39034613e849301ad033e3d0879f0f46308c35980b9224a2b3417987950a3e1c3446a88d70fba071c02483b10bf20eac1d28199167a033c550827d0926034442a8099004e035c06c806d00de00dc01a8ba1181a300c5c3910f076a1b5242ac0490f3e1e8405c80cf154209f43ca87a318461acc8928acd05e6147c38688d511ae22fc249869d0cca180c2f883af073a00b4015847b04ca34c23fbc66b1785151e46d88ad0fee109e0e3813c81a3007c05c40cf8762180c1d780f7003a03ca05cc0b907f602e43d087a30f4a0eac1d286490c820894305905a81731e843cf87a318460ec41d585ff028a2b3428f82f30d661e5438688db115a1fdc0e3813d0172235446b88a711a623b443e86030bf20ebc1d28c9710aa0ed46068427033203dc59e8aa1024600d40378bcb170e033c06844278092122c3d0879f14e21e541d885f90be20e940358c87032a2cf42ca85e9084e10042bc8c1d0a8e153465f48558f421e7c3ca86b307620eac2ff8145159a1e8c611880b0bf20e9460b83bd02062cf40ca8199010603e442a40b98f421e7c3d18c230d660ec41d585ff028a2b3417987950a3e1c3446d88ad0fee235446b88570f4a0e7460186490c82182c31086230c4a1b3c8878ba105ba2f146228c0d0f421e7c5f1804904ee1e8c6118acd0a3e0bcc0e38a710f2a0ec430185ff0be20ebc09e8037154203dc07a807f0112003c59e80fb066e142405c8ac702612a2635388eb8c421852449c4fd025503460688bdc90ab003c1d583a503a60ad4864481787d60ee2406c6a7226e1314366480b838e0bcc28f813b22961c32402c8f30fe322b440547df8d4e18520afc15f16722c8c0a78aec82bf057c5b4814b17f51f1e1da86cc8f8b32ec690831119dd1ef63e288168d3f17e41d283b1032e01243d0879f0d3e2cf432d8af88d3f0ec40b08603075e03cc02487a10f3e1a7c32d8aa11786304c036809f18a51a7e024879f17322e345a38b9d0cd6052c661411997ba311408c4231a1261a7a0b4c47902b9059e1f5805682bf05340a48b7882bb188c88c41198f3e0ebc1d28c69047a04645448075152d0466037807115f102de1f483ba80931e943cf85f907620e9402480b703322cea068cc4518d1033e1d783a5219502e6173835d072502de0248c65016e1e7c3d28049074a0ebc05c8241173e08bc66640b78f3e1e9405c80b70f7a23ac3d08c210676165c3d18c1f0f2a44cc3af8b0f179102e605c83fb0172089467140b98f4a1e7c05b87bd019e3054402811901721e7c3d283b1075617fc0a28acb02022f2430183af009203dc54f8c0119c603440f3806d173d04663cf87a50c060ebc1d8804901ee2a7c3d08c210b2e07148a2806f17ba0ed4600879f0f4a180c1d783b1009203dc54f85ff0756051461b80371595033e3cf87a511261e8461085970f46307c35b8517099a1e943cf85ff07620eac08180ce81a31e7c3d28603075e0ec402480f7153e17fc1d58c2f006e033e0a28aca81732f3c3cf87a50c060ebc1d8804901ee2a7c05b87bd10fa20143d08c210676165c0e285f90be20ed45ee806f091a06246308427028e1ecc2008c6f0afa453a05bc7a10f3e1e94610833b038a01243d18c1f0c060ec41d787f111a6033c5e480b71596147c179813d027600c408180f7182a2a7c01a8037170a300405c81d703ce2e7c0368275076a2f74246823081731e541d583a5017102de024879f0f461e9430183b1075e02dc54f80f70096013432440b78f3e1e8c3d28c1f01a230640678bc902ba02dc178815f170902de3cf87a5019e2f240688c1910aa07143d0879f0f4a308419d879511a605741c988a502be02da05cc2bf0d661c3205bd12507620eac2ff814501961e7c3d187a5183e14445358795074a015c05b800f02320ae43598708816f1e7c3d187a5183e14443d08c210b2e07143ca86030be202dc5bd85bb06c617a45df848d090e2f7460880b9081e0fac23a40b78f4a1e7c2f883b1023621fc1aa835d17fe2efc05b816682bf0ec41d585ff028a00c4892879f0f461e9460f8511114a1f6c3d08c210b2e0714535879500a2300424885e9221a03642dd8c1b01322dec08a816102d2003a068c79f0f4a21543d08c21067607143d18c1f0f2a047408f8b7b10fe0b9c1af83930f3e1e940678bc90f4617fc1d883ab028a03440ae8a9f009619220aec0490f4a1e7c13c8275170a43345cf40d18f4a1e7c0268051153e09e45c240cf90aa203c3f887a10f3e1e94610833b038a01243d18c1f0f2a180c1d883af05da048c565815d0bb6144460c811d023e2dec43f835f072606ac04c80f3153e03443d2879f0706) (q (ReplayFast.packedGroup 6 0xd2c455482591ae209242ec3930bd2438442e4c078c324082429c853072530161c9885f10b9300e0d680c0980318a42378bff80520f6a5fdc0f9035a447a5f8c40709622cf6211907688fb018c59e447789ce1544821426788fa17bc23b426184c20e6413348f98d561852417c8f9105d2fb607c904497c71ac430a47b18f6200025ecc02b02652f2e06680a6976f007c6434bb5823241f25d1c55509612b3616084df167121fe2aa84b28233188c312811910fe182c30487a10f3e0e941ce87470e8a15cc18d4119959a187c5e985f10c06026423d83af073a097443f81190c121e843cf83ab074a0c745e58bb317822edc5da8ba90e4a18845d18d6697970e941ce831d159a187c5e985f10c06026423d83af04ba1f145d48acd19ea113468847ad8f5a000244dc8871186226a5d1c2dd17452ece2b8842097472e8c3d1879f176e1b6c5d948e5916e239243fc6230c4a188456680990bfe17c41d783ab073a142416e861f04ca2f4c43f8d1c97932f2c68e4bc39a7a2f0c6b34bc197922f0469a4bd399ba092c6884bcb9a06139c67a4bc9888e11346974bc389ce35525e0c4451a892eee2aa8bfa97730f2433888b510c92e9e82881f8971b2e341e448b5919622d25d2c5511743414c2044b9f8aa641ba5cdc0471733194c0244b978aae10225cac6171aa12e3e840883e96fb00945be4b8d90ca2e263b78673919622d43394b878f6a2082566cb8719021894311879f0c1618243d083af073a0eac1d290b70f661d142ba81190c3e2b325c3c61f0c4218946888d211a3a1dbc5a54b858e5e423c2594b7d81f206b4099432186421e943cf8bed0cd22fc25bdc0fb001d2de61e488638002218c47087a896d3238487b4b4b9a3a0ebc1ce83ab074a42dc5c790b8959b0ebc1ce825f0c0617c45664b478c1a003a43fc7a30f3e21fa566c473167921fe566887f0db61b645d2487f8f3e1e8c566887f0dba2eea59ec025035a0322459c8e111652cee21d84089673420c0fc4b239ac2325c6a9469f89be0f22209c7290e4e011a207c2c103f10ec65c9872517350c86336866b0091058604e809f16990466685861f075e0c841d2823d0c1618243d0879f076217e41d5839d1a222cec03280671902098c65d8197081e046420987450d3e34843b78d1d0c5e18b485b8cf5089a058208ccc81075e0ec430180f3074a08f43d281190c4633d42268b23171219a459c8c0e881f019430185f1081e11ec1e6c3cd07712cee68883af074a08f463286030bf217c467d8439084a0ee459d8b23079a11ca591cbdd0f4a1e845918c0496773444221844919e92c8e3338b950cb6301a190c3af07560e941ce806100ba2c8c13186250c420c8259cc663172d2c8e30486030be22c8c3148474864342dc59c8d1c82c30ec40b083a5073a42143d98b4b15fe0c840a48ba8967334443cf86030be2018402e805f19f611e464090850f66111c5db876f1a412c8e3d2879f075e0e74349868d0c560972587c1c502060bbc09f4b0b806e09d403691528d831b0430a4af9851203ca576c5cd0a112b365d38bc117712b2e253829101e92b1e1a78768954312548794a9f893a166c303469d8f3a1a7254bc4a501e5235636585a30ecd22fe3d083010d8e1c7a0ccc1cd033121c6144823c90af0cec3ae4855a27623a2411c5eb0bde10e23fcc5250b96125c30347f78c7218ec02b47e3804a02fa3f0c5e9228606aa3e0c51302751bf63cc858f0d7e1d7a36ac2a9055a3afa31bc2f30a3e17a48a0813a815b018420d4047815a0ec430185f9075e0e94023805d00c601940cb863701ee180c2fc83af074a08f421c81188c6f0fec0fec4390771011e05687a10f3e29c40239044832b208c0fb40b98c42417a023c1fd008e1e843cf87a318460eac1d28cad0172305c35d819483fb00143d0879f076217fc2fc83ab074a07f41fd8145159a02e460b8103167a1b540cc40b9808e17fc2fc80b883fb011c2ff85f9077602e607d84dc815b02b41f480b8827b0bc410840b9815a1e943d186230c8102b602387a10f3e0ec430185ff0bf20ebc1d583a5017203d455080ad028a06645668b3d027a04040cac2b9179504f662c8c37019a31ca056c0ad0f421e7c53883b10be20e7409e86fd16f904f63d0879f032a01ac30183af076202e407a8aa10f46308c02485ff0be20eac0a28acd0f82300c09e8035170e18dc0fe8c73194a026c04e8c1320fa11d464f8bcf20c104f605c879f0f42180c1d783b101ea2a840ca85ff00921e8c611806b0756051456687c118061e946198c3f186e026c04e813d03fa2f0c6098c490d12190a3e0c51f092609f40e4803701b60f8c3dfc7e310be21c237ecc87037d0656056879f0f420ec453885f9074a321c0ca46d5808e1e843cf8a71076217fc2fc83ab074a05140ca8acd00be003c07e81750572305c0828bca879f03f463d41fd808e1e843cf83ab074a2cf40818101182e2f2c1da82bf03ce025a05cc3fb017104f63d0879f0c0617c4332844d08f6304a05cc79f0f4204f456687a30f4a192410f804b154241e430185f1075e0e7405c413d8f421e7c3d18c231806146c024848f0062071c179813d0ff2217c43883e2815b007c05640b988f6099405c40ad805a1e7c3d08603075e0ec407a8aa1015a1e943d185f1073a19243e0847b017207f413240b98f42) (ReplayFast.packedGroup 6 0x107a190c321175146fe0308431083946f61ee91b8a3771d6442e51b9888a1eaa8dbc4df078d46d601783d8a367017411e514d838a0cdc03a914ca26f069c3de85e89a070b2459c41678046059a677c7a30f421a9c36684c50232340c89b8ceea29f08148a751b188460eda68ecd1d1a2146be08c87a50f3e0ebc1ce825f04ba11a434651ad849607d28d5c02307b146a64ef866713b1469e897885a9acf304c3ca80d0975b33a46b382c91a552ea65d487a50f3e2eb45d84d539aa61dbc6aa4d1d9a421dbc68e4bad8cce2eb28d2cd1d0ede2f3c5a551a3970e07da5dacbc117693216223844319092f4e1d783ab074a0e7467a8c81216e2ed65e98bb4a34300443da519f918223fa8cec02103fd466e44388fea3331a2c3c9438d8392228c44e913f0fe603641c6813ea32f16642be519580ca003a8c9c2850d4946460178202a31f0ddc0df518d80a20c0c0a2518b8d6215cc07e84c0a313218c1e2518787ba19128c2c37123070be416e5181819203048bfc28301ed45f638086e2a2f7110c20251798ba211ca8bbc133025214a40a251758eb644bc87851738fa61eb28b8c09f01b145be1b6831aa2db192c839516b8ae603f4862516983a618528b3c33d063545961a2827f0765458e31483d6a2c31144845869ca2bf0b2414b515d8a1204aa8adc2ab18b1456614586a4a29f0a740f551418c4a45028a5d0dd0e19451627383c6a28712641eb5141842a07fa869d0d30eed44d6348829101850ac60e98bda8447088c15881eaa0a7128457c5033a0a6218c8194c1b8c460fa460d5033888640cc8748408a267415c3d851278d62130425f84ed0ab944963a78745223f0d0c3b5511985f61c7a885d10b0121445e22c874a976711145d9510f880e108c1de45658d621592886c4bb09be41e25d9cbb30789442e1a582388acb00341dd83bd09820fdc2b28a9ea1ef135c1dd50f389ae02da874c53909be4312870c6450c824366182871e8abb15742b28606a19b003430a50cb87d20ee2864c4d70779431635884c281bf037c04750bd8c4a08741678200a173127c35250ab89321a92849c409210b42a42585081802636ba83ec7b9112212bc26287b910d641e61e3907787ba0eea830c64b21f1417e30b8f5a84a71894129905b843207fa0c7c171039a063c3035051898e12ba617c553185d413e44684aea08f00bc693504587f60eea81bc02d07ad40be1f583ba8e970f941eb47498e96183c3a44c53911e314a75fc02d1a4d31ce22184e71d7e31ca693c6231a4d408600a87b49e5f20541c94ebf884631ba6b0d0dd11f9354640a884c961f2c3c2024c5398a60eea6a2c887114534d630b8f2e9a630eec1dc85230b42181a697c5270e3d34a630c8f2699cb0b74671c2f9025533762578cc787ba330e26283ba997f005c3da4cad8a72101a370c6e30dc21e5c1b08c170eed32962a98bf0986f0c6461b4c9f888a31ce823840498df0ee4634c3bd07ba1314632c3c718c32e2c2574c598f6a20f414b4c53898a12ba624c7b910f61012622c0130f7130fe460869c86330c5c18c4c378d52192c3a7874d0f061d8c1d94c33894203d218cc3190765234e469912f0eb510de21b83bc985f102485488ca9847154c85588ca984309640ff4c1f869a1daa60ec4c7055644c260dc43b07ad306635487610e9901e606680110f5a1f4c03c4c17905a240260ac02d03a6321a5f6c43b08092f6e0318bec976710145b4c3dd161f108c1dc4b0b96d21ea255dc1d321f12ad61f5802300a923b6212840491c30a6c46bc83f10f5232e2a984b2918700b464348b7888a0f22458c04d01e922be0e290bc915b12445854637838e18da454c33317b5229e55a8aba914b019c5d948a18a322c3a405c79b10151f060e387c090af1e6442b485f8f3644ca428c1c522891c363cd870c8e171e6c38547078f361c1a0c4c1c50311061e0e28186830b07140c2418b838a062a3bac7970ee91dde3cb87768ee71e5c3b940d583920352384c79b0e11036e0e480da81af072406b413f838e04fa09dc1c702751d6e3cc875a8ebf1e643af475d8f321d7234dc79d0d35213e42f884e902b22b440a47b990a21ee241fc851107d1fbe42887ee9003228440047ed91421fb23e8c8a10fa1221e46188869063230c418461d91ae187244cc8d71131225646b889490db235c436489f91da227a43ec8ed10f9212e476884a8fff22dc3ff47eb916e1faa3e9c8cb0fa5148647085208f9723843e5461d916218722f4c8af0bd1228e45485e8913b229c2f4485b914a17a242cc8a30bd1148644e85208727216c1c947a790b20e4a000c7a700011ee63dc80008f531ea400041a5838606920d3c1c3034d06a60e181a88347070c0d140d9839203620d5c1c303552a862e28aa091ab1e8446a4ac78f422b1a57cc1d115f12a5e0e88a968dfb0cd437e40d183920342609c79d2269304617e90c481ef074407b40f183a203c2077c1d101dd03d60e880f481e707440794193839a064a0c8c1cd0321065e0e681968d4b1e943524c0f8f3a40ba0a2c1cf028907fe0ea81fe8ed71e843b5420183aa0802101c1d504051e4e3cf87928e3f1e8c38f41e983a607a20f6c1d303d906fe0e581be8f231e7c3c8478f8f3e1e3a3c6c79f0f191da63d087688ecf1e843b347658f421d92565c1d11595303608c8cc69157)))) (q (q (ReplayFast.packedGroup 6 0xeea25ec4ef097947d63268420a11f12c4847872ca3e7168c8f8c5a7077947be31183e90c8947261d481cb0736073c0168129239204aa88dc77b223547b60e881cb075a0e6c06280c1004e097a8f5c129025a00b428451e9804a03028f3c1cb039e00ac07c82db025147961ee91e3840a191a8f0c1d1039600a423180c09127072c0e780fb1125477e38786cea3bb061c0d3913b1005476e3f982cca3b317041b381a8a3af0cec3ad51d58e1e191a8e9c7cb0f51031e17c8200818b031400180c6a3a3018c0d68bfb01f20fc60b7859f033108fe1f8802307ad08ee11d83a1047d473e2228b78a39b01640298525094a0aea8e1c27d09261a728a8c2f30a3e109c8a880d8a35f149428451a581360d8c0d5519985e61c228c8c01f026545d621883b8846b14ac29183d8846708cc11a82b0a2cb0dd42e686f10f2523561a488d4a24f0194231841ca2430f6c34886930c962d2a610c0270c56308287fc62f218d43ee32684690839428e25286449fd3129407a404784020dc417a80469cf339e48518447089a3fa2851cff7088a3fba849c37b0baa06fa73cce7b1cee110c73c507f8a6214b41dd4d2586f2349283ac7490e9e1aa43b5507186ea1e3a831c5c30576412e2928523077540f619185cb0776148c15d4d63877a107c1dc852b0b8a166424b82ba99df170c6774d5d8b9e463a6abc551212535568d3875a9aa716a40cc4d4d804e18ac12c82029a9307a41a281ea9a7b15442594d31892a11e2695c5d10f2134962e891989a430c0c0944d1d8c62464268cc5c50b96130a688c56f2189342e10f919c99f7129c67ac2910d4933be292832499d3111c2044ccd885e0f9c15d4cc18ba6175434b4cbb850e0cfc1584c97842a18943234c3789621fbe3f7889097fb07440e780210426014a3d0c62d0f412fbe1d183ad04712fa618e816e97af148c5e7c5cb05752f16313877b0de92f0e2b7841e97770d2c8824bb18d1a02d43474baf8dd644625d6c64b0c3e43e22f2c5e10bc61794392835b22e92e7607d84ff0d5e12fa5cdc35505c243c25ccc59700ea198c0c488050eb92e5617686b90e112d2e2e683750de21e3a591c34d0ed12a7e29a8307028920362928533025d1fe633b86a48c671a943b486330c961f1687c876a8f4b302c0a247a1805a141c1ed479f970204ea361c6c306921854325876882630fdc323412d825a001409846078c1a190a2ffc6ad214517e62cd85a10981159604a8091051203d210ec21d05a20802023c04722c9157602385648827011c61b43b3808e34c20c7c047031d0e960239126873b011c2ae4319808e0c62192c047153d0c8e02387f88643011c5eb42bd808e43ea15dc0470c0d0ac602383b282330c8c1ca832481730af41cf82ba808f011c68580b90d52412a05cc2b1008e193c3d0879f074a0e743a287470aea0c6a023cd0b0c320ac405c860f0f4a1e7c08c80470d1e46bc5e78ccc8093022c02b40478bfe011c0248653074a0e7405c8321063a17fc2fc84ab1a4a104c35380f90562019c3098bc50f4700ac00746958a7210ec21043218bfe011c02483210ca6355a190c3210bfe011c3a98d0a8bff342c05c8d1d0d4e412a2fcc695017217e43578d1c8bf31a5405c8d490bfe17e234acb9b1a1517fe3538b948bf3354c6a645f1a38e2dda224c14b1641104e1908cc10622104a05cc0b91a15104e66083210f3e17e42f88d490af62eea1d5cbaf17621c8c5d540b981720eaa206c69504710ebe8cf869c87570eac15881190f4a1e7c30a81d5235e1a3c68840b9864204643d287a1075e0e941ce80b90826103430a81d304720c744d88a150cb62862206c321017210343918b98881b011c19080b908260ac43d287a1074a0e7418e8bfd0cce2fbc206865517d102e630b81190f461e7c05c86f50cca0c8415881190f3e0ebc1d28d1d0092011c3e28b4b0cb607548d28615047210445ce40b981722e6c19085ff0be21dbc59184ab0892142205ccd19017233ba1d5c2b10c9a3442190cd5d101a112469e8d5d02321e943d183af07560e941ce864107ba186466a8c97175a35546958821064221a45e183c6981b10c46054bad8f461e9408c8643040a2f3c67481f7058230345d64c8f88c61082642c5c106ce43fa5eec3670eed2f4e16084df18392f268688776968b03f42b9817096872b445a2814d16852f0630886130e8a05ac3a3480d8c2e358a3e2d1c317b91ece179851f0e16180e34e88c111b10ac622482b0864304643d187a110190ac68e681ef02321e943d183af073a190c320820507ba0ac4121825f17a610ec67a81f5104221a41e384df20fe342c30b8bc9192e3462158c7b30be22f0483182b1239a44843018c850cca11cc3e28320990b1e943cf8bd308761a4c6884bd399f61ecc5e0906305621e9408c87a30c820f7467a8d2119760f142ab9074978347340f787a50f3e180c2f883af073a11d412e869317822f4a640c69d0f2a03625dac32f10b91ece8e68bb50f6607bc81e4bb5a39a07bc30185f108ea41c467a8bb519012f0667d8c851782323a3d9d1cd05621eca8e6c3af07560e941ce91cd216d40f63d28119207947365e79062a397137c16081949807018c60151c98a0e0b728e3cbf902922cda3dfc7bf07c147160178200a387012432c8046970b1dbc5c251c18042003a5d4c0670ae2) (ReplayFast.packedGroup 6 0xc340e081cd074617ec20687f907020b9417982eb16aa2dd45a9863b16e6124c580815f0ee21b5c3758b710b721dd4480882d0d6a22fe363876a8ee3072c0e68149130a2c040af81d11522124c1968601038222fc88c86b516ee1d243598d650eb623c447988c1105a1dc48e14b018c0217cc1cd86e9242644623fcc38d0292072c4c2830d039a1fe41ab835506b62d345aa815f03f62bc45b98b0116ee2c245928b2b87520e6c16e4b258ef62c7e3298d5a96130eb41cd825e96030e8c2fd876915f71d5c3b54af18c0a0eb433e86a48ff30e340a4840d03a2072c548830d038207341d186050bf60eb4578826f04fa2d345b987f90d4a18f4332867f0cfa2dac5b6815f20ea12442de87690eee1ad460b4af1871a052420681d103962a4419685f103820b341c987f3019e2b945b58af10c7e2dd257ac75b16ed2bc61c68149039617c40e88a910382103419682cd0fe60e4c0678ae516d618f45b98c0511ea23741d185fb15e21dac359870c95e30e341968149061a072c0e686b516ee215c3ad86b90cb61acc5a98c1116852b9601b8491157f04fc543c17d01b510360e5879d0f362dcc31d8b74871b17c40e881cb038207341d185fb15ca2a1c1ac838d166e1dac20686c70d8a2c24596832905d6041428c8c2715722bc431d8b3304fa0b343f9813f006e18fc5924ab9806a09e48ed813e881b07341c68b370be22cd4179851f039a2cd43cd85fb07461da43b586a90d66072c572835903a22a1c4b281c10c0a0eb45d6870d0d4a2374599827d180a0cac1948af516121d5c3a7860908191d5e2f9839b0e662a24909438d83960734572835903a22a1c2f886050ea20cbc1c68b3505e6147c3ab8749157209d4137827d15ea2c04599867d22b12ae628f82f30f3207341d481c10746301446e870d0d661ae415c8b088eaf07340e5830d0be60e6c6ad8ab90f1e057c0e581cd15ca17043cc81d1150e070455f8b3304fa124c602885d11ba1d5c3864abf8396073457285c10f32074454381c10c0a0eb435286650eee23f4480890321ba3014386826f0eae2c04416867f090e2caa55cc799039a0744543830d0396070430286d70e16234446e90d1180a09d4137827d15ea2c0459991590cfa19943b9815e871b1d442f8838d0e920c340e681d1150e2a9c6288037006a2c9431f8af0954f007c1fd81d1039e01523aac05b006a31421c6c7510c0217cc1d4839b071a1e4c3c7871f0c961aa43a6438d8396073c3aa430d8be6072c1cd81cf0e420e343c7830d0eab1ba4373812c8a8b227444c84e8861b0e342fd83a30e421da40e581cd061a15140a7814d0e4e2baa2a2c7210be60e6c3c786d70f2207440e688c70a8a1d540a58a810926121c58e867b162915162a2854e91b307440e58a8d04fa2d8a463c1cb039a2d940a58b1e8893072c0e684488eab07440e58a8d0926121c5b1867b16b5153e0e581cd039e2a9c0a58ab88a8b153c2a283ab83820ec2187c0d102fa04ea186c7210be60e6c1c6878f0dae1e442fd83a30ed2072c0e683ab06220c341878755118e2cd40a48b74918f17c436b81d1038207343cd82f30a3e1c2c46888d911ba45544608c05118e0ec455f81490b7e16ec5438b2b16620b2c137868b0de22bea55fc66503a2072c54891c304de2dcc33e8b4c918f19940e881cb118e052454891c3090e2dcc33d8b6c918f19940e881cd150e470c2438b330cf62caa3aac5fb07461c843b481cb039a1ad459b87551a0d1ad60a4859716ed17c60e581cd039e2afc0a48aae87631e6c179851f21bd0eae33281d1039607040e681cf16c22a745fc8b1b15922fdc3cc859705e6147c38588d911b623048e18bf50cf62fac2df848710590e362fd83a30e421da40e881cb0382073430281cf02be1e5c2f8922716c22a745fc8b1b159217042cb922b0d6a09d413e827904de0ec45fa8b830756456431d863d0cfe2fdc5f28beb0a3e00dc248809d11460e3489f817d01a91ad60e68b1b0bf60e8c390876917f2165c19d81cb16c217041b381cf1592074454e8797038248c460288dd118e2fd435a8bf70c722f94248851d10b91ad62fd83a30e421da45fc81cf1592147c35a870c918f070460288c703a2470c54e523183962d842e081cf1592074454e879703820bbc1798b8317ee18ec5fa84930c7e1a745f288c50a3a20b2915c5fb07461c843b481cb039a057c2f8922716362fe419d8b610b820d9c0e88a9d0f2e18141d686650d4a2fd4334827d09260eac0e78ac903a22a740e58b6103820eb41cd825f04c602649158bcd03f62e0c01a82ef245f0364916d13f0f4d48ae17292299e5e06aa2f8c1cb039a1ca439285f0a44f072c0e68723089311245b35225886246fc20f912706420ee2911c4e720a1488634a84b084cb0de434382650c5e1e4a60cc59b1831487e2cf9104a43b167c5dd521b838a07240e18a7b009a2b6a90cc7fd02a1485e17f92158a5e0512909c78f175a1e4a908c08d1aa5483e14480f6a41b136426d82baa41743bc6779162a4130b6c6a6520787b2125c1ed5205883e125421052038b3610e2089c7b10fd6415c089814d053146ae1f591aaa40308ec4da51ff8baa1e3a831c59b0776127483151fd81fa22942b891fb8c1e130a8fcc43108354496327912487cf0f9c1dd4bd7892a1ac42fc86b1218a2f5c26051f7899e)) (q (ReplayFast.packedGroup 6 0x196432d8b59168605fc5ae81a1169e0bac57283b516ad06860e581d1151a0ea41d181a100d6036c01a82bf03ce2cfa0d0c3a3075a09040f383b50c8905fe0e581d1151a073456c83a3075a040c35f8851169e01ac12081d703ce2cfc01a82ef042105860e581cd15b20e8c2fd91d716ce1dac3628b5d02061332019c13f0a9e07440e581c1039a0e8c2fd814b0b6a2a040b0815f0f2e05fc58e849300661da43b590750d66193c0d088c70d8a1b1c58b8b030b0a1464082885b194e22042a984ca8343073409f814b02fe16d40e5816102be1e5c2fd83a300661dac359876920ea153c179851f0c121c040e881cd15022c7424981c10c821c3446d882d0b0e161458983b5162d00ce0e881cd027e052c540817f163a124c13e81cb02c2057c3cb80330b6a153c18681c108921d242c48d5b0342231c179851f10ba20b43ac88db0e1906860e881cd15022a9c6288037006a2c4431f8aee833b0ebc3bb417f839607340b0815f0f2e00cc0e8813f02962a044ac85b50a9e0c3430283ad039e1a9433281810eee11243a488fd1202240c2c48d5b21ba05fc463863b0c721d54577417f83a2073454081c105e6147c386882d0eb2121c6028b1504de19fc57e4161806607440e6813f02962a044ac85b5061a18041d481cb038218141d68161163a1a9457886790cf619d40c08afd162a03140ce844904de026c2438c8b192a1e643bd8bad19261c7c64888c70e061c148dd4161839a04fc0a589590396073c0bf81610342231a0b0c66503a207340a58a81092609f43ce85b50a9e070428f8161039a25642c48181164105fe09f814b039a05fc57e81d1150216d42a785f3074617ec1cd879303e61b5c463851f061e1624590876b0d664664468913b234905fe019813f0b6a052c2a785f3039a0e8c2fd83ad073605fc3c987910dae07cc463851f061e1624590876b0e661acc0ce919904ca234404c838da27606aa187c13f0a9e07440e6814b1502124c2da83aa83e707340a589590396073c0d0cb01070204b20bfc1d1039a052c54084930f3a25642da854f0382199434086870d162c5404e819d02fe231c1c08b190a261f820bfc51f02fd06760e68959074617ec2c4858516422c5c360876a82ff07440e68a81092609f43ce81c102c320b4462869c806707440e6813f02962a044ac854f061a072c1c18367033a0d8c1af815f15fa2c345788b01163a231c2499151006a00cc3da8aef104207ec0f98b0919ce1dec595413f8396073409f8b6102fe2fd40b0836706c6057c5788baa82c3073409f8b1b03962d845098605075a05fc5fa86a50302471c19d85970cca073c564816117ee147c179838d03a22a7418681c10342057c2e087771202240c4168c05090e09bc5f5867f1755068630283ad0d4a074454e81cb16c20704578867b17562fac13785bf090e21720cfc5c117b9060e469870c83030e8c2fd8769175a1daa0bfc1cf027e2b240b08bf70a3e0bcc1c681cd1636074454e81cb16c207041d185fb075a09f424981a1238e1da43b5819f03020ccc19b817f03062f1c5c99153006a2e0c0f38238833f284c0e58b61039a0d9c3ab815e8303067c249827d10ba0e4c0c091490275067e13e819e834309f428f82f30676176c0cfc1a1033e0e4c0679149061d176e19d8597092609f428f82f310ba17a40ce8be101a205f431b4161871a04fc50981cf1592073458d81d1153a072c5b0830d0c020ea40e083a30bf617840b082ef05ca0bac5c18bcd178e18ec5808bf502be124c2e085db0ed61c7c31f91c70dae2f942cb851d1909176e0e78ac9039a2c6c0e58b6103821acc36486c717e6471c2c885191aa90e3609f8a1303962d8418681cd074618142fd83ad0f3a1e5c3cc8c2917ea057c8e387330d4a19e43e24161827e178c2f08161039e2b240e68b1b03a22a740e58b61061a07041d185fb075a0e4c87882cd019e4524206912f104a2f942ed8b83006a22845f9838d0ed6471c31c859710ae08445fa81d70926196c06d8b9300d609022edc13f0bc617840b085da8bc7284c0e58b61039a0d9c1af815f16022f322f0c1cd027e2c6c0e58b61074617ec199833b178e22fc8e345db839e2b240e68b1b03a22a740e08393081a18fc5f2440da292033c28e8ae4871b1acc36291c70b2e1d6a0b0c1d1153a09e413e8b830c762fd209fc30d03a2072c0e081cd0be20e340a4832d1522261409f85db0bc6178428c85130a3a147c5b78b7116d62dd40b0838102be103435a8c0504f209f45a0863d16e51ad60e582ef0c7e2d02206c6010752072c48188f50eea1b5c38f86b30d8a2bd21c0c6010be60ea41cd86e724261c7a0b0c1cb130a07341aa835b16aa2c040af413f83960e340a4898503a22a4419685f1061a0ea40e081cd07460e045a0803504f20bbc206815f02c22dcc3ce84930d6a0d545aa8b0116ea04fc8a980db02021f745a990dd104a1c3409e86b3153504fe1778279006a072c0e683a3075a01ac036817d168604fc12087f503ae209c09e46b585de09e401a83931572033c543416183a2072c54881c10c0a0eb4352867b15e22db40628b4d090e05841ab8c25245d10362f882ef03a2072c0a48a9104f200d419681c10c0a0eb43cb835b157230141c9817d1206033c06d85dd09261ddc5b986650d490e060e5838d029226140e88a910be2) (q (ReplayFast.packedGroup 6 0x68454487928343060435980cf0c1205840e6813f0066053c0e881cb029a29ec09e8ae7092609f43ce81cf15460c340e083a30bf6057c83a835b0ed22bac2c4832f0eb623cc47a86250c4620b46028ce71a76144c28e82ef05ca06520c0c0cf02c2073409f8033029e07440e5814d14f604f4573849304fa1e740e78aa3061a18041d483a30bf61dac0c08aeb02be1624197835b0342147c310871f15d1033e0b081cd027e00cc0a781d10396053453d813d15ce124c13e879d039e2a8c18683a30bf6033c3b58aeb0b120cbc0c0815f0e920d6c6ad865915ba068428c851d15c20ed456d41a18396073c0e68aa30c02070442c885d21a20b94179877515ae2ba436b91188303073409f8033029e072c0a6818115aa17ec1d1876b15d60cbc2c4816103a229ec09e8ae7092609f43ce81cf15460c342f981c10c0a0eb41cd87930f22060c356874d10b6228c327912f227e1d7432c865b15ba2d0c21c823900d6079c06d8035159d060601981cb027e053c0a681cd0bf60e8c3b58aeb065e16240b081d114f604f4573849304fa1e740e78aa3129a17cc0e0839b05d606043c986d70306227442e90dd06aa2e5456b8b0115d1060e0e681cb039e2a8c4a685130a3e2b8c1c08ae8830304fc019814f039607340a685fb07461dac575813d15ce0c343a48b1e819f05840e6813f0066053c0e881cb029a29ec09e8ae7092609f43ce81cf1546253418681c10d66033c5758589065e1d6c479882d0a32144c28f8ae115c62ba4364838115aa057c17585e4819f1acc0b081cd027e00cc0a781d10396053453d813d15ce124c3ce81cf1546070406786c70d962ba457082f30a3e161487340cf8bf60e8c3b48161039a04fc019814f03a2072c0a68a7b027a2b9c13e879d039e2a8c18681c10c0a0eb41cd8ad506520bac0c0815f20ea0d6c3278393180a033c48187770cd22b4c131809901a201ac21c823d15ba01c45a14181839a072c2fd83a30ed21aa44a6817f8e6618520b0c13f0066053c0e681cb029a25342f9839b0b5e16cc2a6854b0b622b8c0af8adf0342073409f8033029a053c0e585b115be16cc0af894d074617ec3428161065e0ca45758ad50d861daa0b0c033027e053c0a681cb039a16cc0af85b115be1a2c56983570cca073c551894d0b5e2b8c1c08ae905e6074453d813d15ce124c13e81c1212904f609f8033029a053c0e581cd0c0a0eb4352813d0b6616c40af867b15bd04f609f8033029e05340bf8161039607344a68605075a1a940c08aeb065e16243cc81d114f6073c551830d038220b444e88f3105221b43ad813d15b600dc1f1413d8d66072c0e6894d0c0a0eb4352818115d6074453d81cf15460ea41d186390c7a2ba456786b9006a09e409e8a9b15a905fe0e581cf039a2a8c28e851f15b618e457441618066072c09f814f029a07344a68605075a1a940c08aeb065e1e6433281d114f6073c551830d03821774243849115be2b6c0bf867f0c72057c5698ae906b609bc17990d2806704fc18681d1039607040e683a30c0a17ec1d6854f00662b6454689790482058446382f303061774249848709222d8c5ad8b570d4a05fc33f86330cca057c5a4844906ca09bc19d90d2830704fc2a78161118e147c1798241039607340198ad90b160744546830d038218141d6818302be16cc41685e912022f8489481f30d4a19943bb838315ca08445ab80350c7a2cfa0f9c13f0a9e0584463851f0382072c0e6803315b2162c120818302be16cc41688c511b60bcc0e88a8d16c61c3430b8c12830704fc2a78161118e072c0e6803315b2162c2f981c10736060c0f987930dae0ec20f9c241027e153c0b088c70a3e072c0e6803315b2162c0e081830bd244a45f0882d11b60bcc4bc81d1151a0afc5ad826515e206045a4870d089209bc04f86b715ca035c5ae81f316ad09960e580330cca090409f854f02c2231c28f81cd15b2162c0e08183105a231413242bf8cca090409f854f02c2231c28f81cb039a00cc56c858b0382060c41688c502fe09965b188d90d3908468948be1157d06863c987910dde1bb40d0864f0c2906862f9860508e613ec69f41838066072c09f85b116b605fc46c85af16be153c0b088c70a3e0bcc4bc81d1151a073456c85f3074618142fd839b03061e4c3c886d70dda1c2c46d840d16ae0f2c8bc864f15121dac3a64183806623640e58b63027e153c0b088c70a3e0bcc0e68ad90b1625e40e88a8d061a199430f81812386112446288bd0676033c897818310ae1acc35b86b90cb2196c5ae8b4f16b206845a1417f8c0a0eb433d86a482c309040e5803312f204fc0e6817f042205842d785b316be0e040af4241839600cc4bc830d039a0e8c2fd87970f3230a40af8afb16cd08460e5803312f2073409f854f0a32144c28e8b5d16be2d5c1c0815f03e618e446c81cb16c605fc0e88a8d075a0e6c31f8b3f006a0bbc06d87dd019e2094462820f0d3a07bc332866904be2d220f9c1cb03a22a340e68ad900de0ed45ac417f83960744546849309222d8c31c8b5682c304fc0e581cd00662b642c581d1151a153c0e0882d10b617a44798829212e22045f0912902c22d8c31d8639167e2d5c13c82ef15c9058609f81cb039a00cc56c858b03a22a342a7830d0c020ea41d185fb0d3209f40b086b30ed61c7c224862110ae) (ReplayFast.packedGroup 6 0x45e609a812ca2ab219c43590570f762f7e8af8bdf20d52e2e5c583c6a0cb40e481a83c520ca07d234ac4e70d292e6e3278b9a96ab193c5aa50e78f36439a89cc6d30d9a0a74380829722721b8a863c621218d2c4e2738b13095e22244489035107e2f7c8af514d97be0a6a8a4c1c522912f7e14e829317bd45260e3810c9627139c589906aa25303e477d51218a461bea12bc2d704ae080a88dc49f21e144661028644a22f191c878c28f0d49437e32681f2970b139c5c24bcf979e1ec285fc6a723bd011e3128046a17b1a9c38786cc979f415c4728299179e1cb2120c6a7048142762a98fc8a02b155480a509589ce21fa842c821235941d62a98408a0d30a3407a5067a26641aa832c205230d412614e820510353e662118adc9e2703e47834f0d85ee0b72773c37b0f25394600690609c9f1a643384e4b970e4192722c2c920c92f7e5ef81ea9acb03e47804c958f6a208441e8c949ac715e401947ef8fde12ba41ac835052d2b762a9908515b9356e1888fda9aab137c88e4d3f912e13aa69dc55317412a0626f904e863f0e6c2fd83a3063e2a02683c5531f31340e15588f496370a2458d47a188c61e82069c0d30e11339e2e6879097c7192c5f14ccd87ae1bb41ed4b8397061bd265cc70f02be191c14790aa992b07dc8a7915e991703e47734c858b4a1592630c0f91dd5314611981ec986703e476d48d98d4e2362614d099184f06ac612c7bd1205304e07c8f129823193c86348d98e1e1b42376c6ed08c623648934bf983ee453c14b4bf78e1e1bd25fac557080d0496092820097e71c3c0f686d10d0a1b3a023d141042a07ac02381e897d70dbc3c9485788de096442b8d4c95b3193456c4be58c963f0a5e7c751179d2f861888f4297bb193c5f14bcf853a1b4a5e6c2ab1eb5211e42388dc978f0de43458d2a978b03ec7e64bc386160a6a5d7c2ab052d21be385886f07c12eae5c391ac88db11b422d82ba96b32d6414d4b9b8aea107a5ccc37104b92e4e1888fbc97071bec1ba8d2a96ef131c2584b7581f63fd25b9c44517412dc607c8f0c96df11148244b6d81f63f3a5b5c76b0e8d2d9e0e281c702152d962a383ca96c721ec8bd469f88761a7a5b0c42f224920d63f2883496bf0aa41538eb896bb131c82e4b5b8faa02925acc15716af200441e4b558aea10825a9c2f505692d3e1538eb4969b0bd437d4b4981ba014a5a1c5391a712d0606e808e967f14e4834469580122de434a911c959321ac4488ac8966f04d408841138f72044c44884b0966b154c45f4b338bd617dc2394b3185060ac2207c243081d2cb627383c89657023c04985a922092c962e2919696470a2c14880929643108420e85c30b3615ea58fc08f1866025258dc34504712c660e681d1011d2c5e19e82b6962b1d4c3964b13a0ce12ba588c3fd00ad2c361bc86f696130da41584a87885a2a1a581cbbb01252c061a0910495fb13b411a84be95f710849028bce95eb00ac1678d2104012bc61ba869695df00841004aeb9ca2394c2218e4e95d302441a5809295c72b8c72582a71cf92b9e1bc879095cb1dac85987468b3b16743b24ae385520ab47224ae18ef61bda56ec553080d2b6e10f805895b31184210920b08392b5e01683ef09e20f6256ac5990b42107a569c2a922bd2b3e0308455085a1072564c3c90d2a12ca563c56f0ebe2f5c2104abf8aa6415255cc507153b00b41ec4a9b85361cbc160876d0dfd2a36188855520d12a1e21982ba950315ec01948f58622155469c48d999de1082463c52907a52316142825c917f223425843b1838e0ec2118c1c904611e9629787a4915b070c64248a18b2a45320c7c05f031d17861aa85e09127018491248578c524482428c3291735213e1f28ccc908b358c20e48298a3a22b233cc4950cf1176e13885da881b0cfc206482783a648022ffc64b0bfd209619c8b988797147c1e54181892606020afc62102bd04fe310813e8ff3165c8eb47df8c96446a3e2c3f723ed1dc603091f8843b188410e475f8c9e2f0a3acc6ad21391d5e3568bc48eab18a488b470d8b2e215a31bc02b0c6d1c161a592108ddf00b444946ed80ca478211fc623047d1b2e1bd91fe8d8718c48da46c18a4e2eba35ac5a716451a76299918c8d3700ac85e46878b562b1a342c34d0b461da2340c1d5217d19e624b83b88b0311341258b388aff16042f5857e8c6f18bc16d82028c67146c38545f184fe09722f2c2ff0571178e138869c8bc30ca417087a68bb719ac34e454f85020dc40fd825c8a9b0e9c1d082b48a971824265c42b0772125c20e44498b8e1e42206c74306390f2e179870a8763147c17988448757165c3af423184fa124c11843818aa64472187d05d061b1f9400042bf80c2107a132c4e718dd090631786148423213c47a41f38c4e1f7a0d0c46923e9060e1d6839b04ba18ac131418184fa1a6a0b9c76f0dc900ce0e581cd02e600cc65c4161844a07a20afc70f0c8104fe3878642827b31841e440cf89ce340a019c1d103960734186813f0066053c0a68a7b027a2b9c13e849302c2033c332818102be0d6c0ce4181819e19940b081cd027e00cc0a781d10396053453d813d15ce124c3ce894d03820e8c2fd81830c3e470c462882d0b1216145758ae10ed21dac39986c0819f072c0e6813f0066053c0a6894d0be60e6c06786090302))))) (q (q (q (ReplayFast.packedGroup 6 0x111c641500b9e3617cc2fd86b10e8315e43a04f9f845619127cdc4b500653c6e2f985fb0afa397a6b1c31b1ac53c5e16d85089e2b11341e44e6183a2072c8f44e5f80660e8c1cd831c98a317cc0e881cb0c0a009c05f80c104b211ca3a0c6010be6072c1d18605073600cc0c7831a8d030c6c019416d8e8218042f981cb039a0e8c1cd81cf00561a0418d816d168a479c8ae4bf9803a46525e8c5a109b92ede03280c8966314b425f4abd84020a041014ab38a5214bc25f4ab1851a03da557ce611cc6110c72f4aad8a46168c15d4a9180be01842be4a8f872a0ad2540c373025d29e62de879704fa199c86a4a75837e009409748f78f22421c3c748dd8e6e1b2a44fc5b90e4a1dd447b875a9087007c09448358b4a2eea3dfc51b00721efc06c45e78bce3c5480a900a8bcf179c80b85571e2d179e2a985511e35177e201858710b6156644f8558841f083c38543e187820f821c8c3c108a10e162f38391070a177c333819c9057467c3bb47ed80c2003a107c20f105623722d4c939001d0f3e1b88b3085ab0a2411b42cf8a5e0eea157c8ef10860aba109c979001d07061a0831a832302249354163894202242d48438810b452c47740838b560662040c4a724cd01f61a382b480ef07240e1808519fa007c03b84c500fa020408f811b07760ef41ee804d2436242454785a9001e12b40418a9102c6064a040c08519fa01dc262807d038e07140e083bb077a0fd41fc819106e6049c0408aad095a2abc2e483248103071c0e081c90b520aec0d88193011224140404191838e07140e481c3154629d42d480890e0a013c7b881e915662ac455b81d9199101f60e381c50392070c07c8121022e2a8c53a83bd0b5202240c94077838e07140e1807d00ee03e40908117157a2a8c2d2819280ef01f4631808519fa1fb468d807719920064109811f0321084e3f68d1b00fa318c03b8cc90032021467e8213024e06460c8904e8427007c540812a80ef071c0e282c119d601dc14e8297079e328203bc07d18c607140e481ed045a328400b914900ee1f4c3f4407d80fa33aa040c1c70392070c53a907b176e41040308cb7037e33dc2e4855314f101f60e082c100fa0b3c16a8081199220d46504081842608cc0f4407d803e07140e481c3058233645e881170236328441a8cc903a6003c824807d010229ea5e8c7ed19b2007c0e381c503860b045fc8ca1106a33240e99049010e01f45e88aa297f3071c0e481c314ea014c1b98f0c8fdb0b0416d82d305b233ac66c8ca1038e07140e0883519921fb48a4810f002e0a746288c628fdb1f9c3f69035107a2fe241ac01b054e20d48a44f97898a41127cad21911150f3e41e87ed021d064627391e119e102160428f9719d607140e4801f19420a9c66481d303da08b40c88f95079e318c8b98076832302146758ca1054e332407d801f03a6003c7cb82ab1a2607b40f581c7038a07240e18f9b032229ec0258aa283230d2c04081909f3703ec093925a810b33ac16080849f2f33ac160829d010b32840e381c5039203ec00f8835021e042c262801b002e332463181d3077a0eec0078085010601fc0f4805114e53e5600d80171992318c0e98bb69ee30d1c0cc4ef783d6332226ac4d524c52c2617a8b08986f131c61b905c9a07131c6814ef585b600ac1004ee387e61912770cef51dd23b8c2a88ee09deb3dc42ab85551ebd3bce01581289de33e7c77a85571f2d341e6838f9b1de6155c7ca4d079a0e15542a88ef09a0f341c77b525995aa4962939c4990cfe464a938c59b081615f2937c61f0d2d2b762628adca4d30ca4934526d8b4a4412935c5a9032d49a61748852a4cf0a4407952658d56001491884bea4c71aac260526186e20a14158525f805a13c492ec1450251496e35584d7097d49662918afaa4af166429185c30575490e92186cca46348c41dd512b858244aa92ac49724a7126432052519472209c927c65b1469493624f849d1ab1492e0a092498286491e32392458c820a3c875524386920ad238dc71b0a6a04bc095924186e60b72395c5510e5548fe30c8f88a47b4814888842096a71b3c37d834716a548ee0ea8f8903aa074c30c8f24a473046418e836d02e148de19e82b4a46b33bc2178323084148ce2e6874ea4630ef467784c0a45f0c447c8522b8b8e130a913c60d05fa0c04323522593ca27a41e089eca42704bc8c8852f0ba60aea908c22f1365438630690e0a2870fb48a18640a41705bc2e48176a40327644d5865b13b947060ea91c0a3ff092c7d44bcb8fae2f2a8fcc623199947de0338eda9973188465c42318f3a08c2456c797115909060ea82408ddb01943764ac78c9e2b1a56dc02115b5418e83183bc84af18bc12b4857804e215a5f2c64f17c9176e24285da9737019c5cd4b5580ce2d5256bc62315ad2b3e3268acea3c3188c8d54ab98c5a2ae28efc0dd003a015a5a3c029232921060148065168d0836106820b1081231e29988c6a3b715ac210504983da41240f450ff8c9e075487f51d7850e0d3411e51c7867e0c6a5a3cb47199946ee23090eea36b128c8ac51998c4a07548a3c64f21f12bbe312821f15dd1d5e3878756999b01942318029199941960ea914697ff118c5ff4e4f9c9e419210ac64f000a085255dc61b1f55085602382150c4a1a6c1d181eb15760ae28c6c4e71e81) (ReplayFast.packedGroup 6 0x4b426e82c1042a353c6548baf107a1ed482280131885085607f83bf15a2073c0e586010be614240968ac501f20c7c00482c102d21d0c10a864f084214e42c08891107e1bcc14b474381fe0efc0e781cb0c0217cc284812d21aa2b12379cb5f1995160625984b109ce357c2638cae82d303fc1df86010be6072c0e7816901f22cfc0b480f9039607342c08003000e05bc0b886f30e862a22379c16901f22a4a378c20903e916060b480f91526072c0e7816901f204a416091e701fe1bc46708aa7188616042ff81d319a2005410491a28b0333840e781cb01f204ac26f8129058207441d6839b1a96097c2c08c8900c61f8a378c1cb039e03e4094812b09be0b0430285fb075a2b0c005805f00ce17fc352843918d2057a0b4c1cb039e0c7c45381690de22bfc09446f1960e229a341cb43186105a64538b07114e072c0e781690012002c09586f3154905a60e881cf14fa229c16d8b5116fe229c16d86d7063e1acc07f83bf03960e8c30283ad0736073c310870f152205a43088b1902560c6c12e83dd09be1bc401986a524de10ec55083bd098a31948c4868319512dfe0e881cb075a0e6c73087e316f719fc12f4b51914e0c7c1d483ad0c4204fc8758a909687113462348a7863e03fc1df86010be6072c0e7850915a204b44538ac4967f2b148f54b19875207441d681cf00aa43ac3234b078c420c7c0038b059822358a57fc62102d12b4630085f30752072c1cd81cf0a120b7409648a7a33243520b4c00d114d03fe568816901f2003407f862315492b460b480f9001a03fc1d481cb0736073c5528ad1025a188431282dc95a318042f986210a112b1630085f30752072c1cd81cf0a122b0616e802b025505a667980ff19fe072c0e7802d239204a409582c109be05a45604ac3839607345614ac18c6207540e581cd154a31ec5608ac382de05c41858b3e958307543188aa50c0a17ec55bc067156b10e41de4169839e072c016812b09be04a416091c90c62075407f8cff0be607341d18605098a12bc448883f05360c2c5528c7b02de4744549806721f2192c0b44aa595220c7a54ac2c109be44c207fc6010bf6137407f80b7194503fe67f81cb039e03fc07c8a95054e0aac6698d37182a00b48e48c6d025204ac5fe80170582137c6258aa5095e224441f829b061600cc29c911c954b074c0e881cd039e04140848a73019a2f6c6484a9581f233fc30085f303a2072c30281cf14fe34dc016812902560b0426f8297107a223c2598539031e2ad463691a1189529fe07c81cb039a131c45f800302de05c41858b42917f072c0e7812917a604aa07fc3a307520ae42fd860109ba33fc0e681cf14fe331415584c7160e2b0c07f83a307360c6c0198539117d29fe67f8a7f055634dc2fd860109ba02da53fc3a307520ae42fd860109ba07440e681cf152a131c69b8ab518962adc5528a7f006e0fa45824ab9a2660a6255bc5f303a2072c0e685fb039e040c0be8ab718da052c844857915892a560e581cd160e2d440a581491a712a4e18f81cb039a0e8c1cd9087063a019c0b74a91a1f2193c6b1431f8be60c7a545c3e9157106560e881cf00a6015410283dd032929f61fd8054914f304486a46838026313c6258c4309ae2e7233ac1cb039e210c094800316321ee400980171855103631386f702db19d432040c583a2072c062816d081a01d454580a1152510360e881cb039a29f40508a7a82db072c0e68071013a01bc56840c5818a01bc45340c583a2073454a80751509016e06283a3075a46cc0b6805b018a1bbc628416d818a358c031816c8307348c65382ab1a8d03165f7805b03a603140158b7b02db016c57f81cb039a0e6c80a8d6302de05c4206816c818b2fbc02d80032282060c1d6839b04c600245f7805b018a153c0f58bef07520e8c15c86830d521aac843468383a61a0a062c1cb039e3bca02dc0c517de016c00481d307460eb430f823d00be3c6c80590a08d071a0c30a40c580b6405c00180c500122a4466d4a99953234b46418d32953311142268d429523072c0e7812902560b0426f8d0f0b0233ca062c1d1039617cc3028473075a0e6c12f80c518fd1a265bf8d0e8d0717cc1d185fb075a192c11e8a911cbd016e54c81d10396016c3f18e610d121a0c21d8243004a405c1d483a3075a0e6c0e78aff15824054094812b0582137c85b8b3919e52bfe78d8b45210d2b7e0b8831a95831ac483d48a78396073457f809b15bd016e80b85f30c0a11d41cd85f1075207440e581cd07460eb40e78cf9216e33cc63f8445114e29dc5f48091084646e464f840507ba137c4399035025a0b040fb82050076016c61e48a783960e8c1d681cf114e08f40e881cd039e024421191b907ba00dc61e801f00a92a662f98605202e11cc8f683ad17de074c0e881cd074608f4048842321aa003c1d6839b04be17cc3028473075207441d181cf19f2343c85b8cf318fe320c12591b9003e2b0454c80371879435607d9014a10f17cc1d185fb07360c742bb80329ac717cc1d185fb0736358a5f4c3a3075a08f25a2c1cb039a0e8c1cd80fd168a2fa23a0c0090be617ec02f8740a0f745a45f750178dde472480ac5f3074617ec1cd80f91ac52dfe2f986050cca026423c83ad0736097c1d483a319f230f485b8447049607440e78ac1153200d45bf4c838886)) (q (ReplayFast.packedGroup 6 0x198c4ae4bd386da459a5e5c2f10e152f0e13e80d8971f0e841d382b8970f171415d4b7f8b8a1664267846d05760c848814683825604cc297868296a300940d6812a8dc700943714b0782e20d0418e421589ce20dc41e9039111e085210dc00507d2057469385cb160d085e10b821b05612d162d5834f22092d0e59f8da51b5e0aac6c14b3f967e373c1568d88967f0aa41538d92967b35ec02e8d6e966b0fcc1dc4b2b8b960ee424a83b2964b12fc59284c296331aac584c4d700652c1e1dc8b05886a0eca57fc5230a112bee4fe800e95df193c6664033806612fa56dc3bd0776108c8de4ad9a10607d2568c49709461f7a019c03324610f3e01983ce955b00cc5564ac780664982562c03324b12b0e019923c958300cc57d4ab78066499255ac03324ad2a9e0198b08954b00cc91a4a998066484a023c033008d11b6019846c952700cc5634a8780662a1a548c03315b129fe019920c912700cc4494233806608ca53ec0332399237e0198cee917f00cc83148a780662f5a427c03319752116019903c8f5f00cc42747a3806621122aec0330ab9104e0198412876700cc1d943a580660e921cec03307390c660198318864b00cc192432380660c8a190c03306411d0e0199110857700cc15d42b180660ac239ec0330e82057433a80030e791d061f2842b07711cf692b8420822f2bbc08b8ada834301940d047398116483a379c063036a4602377c44523111b8e0d68b7d0d1304ac341c2f902891a062118bec8ceb188c84646058052349a300c7cb20ee00fa2fdc551223917ce22284048b0340e483c44b9957e2cf459a44b788862e5a20bc551080d0f0e0038d26875b111c20243a98aa241521d1c06521f50e6e5e587ac863f006c88e42638036316210accdd228907f61ee90f683a30aac55c41cf8d5a1bea0e6c8750811072e8e9803c831f082446f81f68307137c5854169970e07d2062c44720e9025e00887b8806733b401980c50dde33ca02dc2a718b100ce0b483fb018a03ec0b483a903960e6c0e7831f031e016c01984b5025a04ac1608003000e00ac16e84b711d60ed40e881cd012212d41d183a909ae0ae41ee85f3075a2d1404b91970c9a08f40f68581106e20f481c87b50d060f1204bc6210ade17fc39e90e30c7e1a22019c0c50dde0c7c0c780fb0752072c1d1839b039e00cc185831b063a2d1403386b122d6000c27f812905820b7410a864b153207f202dc0c501f6180406280fb173a18140b4831f07ba0ea40e581cd0bf60eb41cd81cf012e0b741de81290006060c02d8b1f0871060e0e581cf025a137c0e881cd07460eb4844823d078e21ac33a87b90e8230d204bc0c50c0a03ec0e585fb039e00ac09584b9042a025c0c18b4500be2ada0c1c5f30bf61bcc20b857c812f03143778169039e072c07d802b025612e410a84df1de60b04312831f031e0f741d481d1039a0e8c1d6839b0ade15cc325873900b61bcc0348a9904c6025c1e1914103fe108c4328867056a18fc43a90570d9e10140c18296863f031407d83a9039618142fd839b039e0094095812909fe0b740ea903f063e1bcc0328ab48c030e8c1cd803309821ac418e431f83960ea406281cf01f6009409584ff073604a416e81d5074612d45ed8680831f03140b483dd186231c4009818f09ae324489982ab018a072c0e78baf05320b041858f9b0259063e06280fb0752072c1cd81cf173a1ee443583c709be2b040964169818a03ec1d481d103960e6c0e78169000604ac094805509be13fc16082dd031e18046498c711862004c3da883d119a0a5c371831f0e02325a300c3a30736018c3a1418f818a03ec0b481cf0396000c09581290582063c22283bb096a00cc18581fd89be2e3c14d418f8c0217cc0e586050776135c25a81fd031e019c6338ca71a8e005c8ad41fd87460e6c25a868082d31e8c0b481d1074607f402d8b2a83fb18142fd81fc8f47031407d81cb039e1e8c27f86af098604ac00386af0772104447547a382d21bcc06283a903960e8c1cd81cf05ba04b43a1c681096a0eea3a0c01118a91a0e341844d002231aa379c0c501f607543d14581852e0a6c18580330ade16041538cb1062232622c0c3a907460eb41cd8cd5062232ca18fcc71054e31d210ac1d5216905a65a280c481ff1ebc05340c599fe03142c08215160e03fc0b44195a0b2005489941698c2e32aa07fc2ab14fd031610a80c5001a03e43108b05063d03163a080ff0b0222fc10a81cb039e04a416d80c502560b0426f81690c0217ec64e819509ba1bcc61a81d1074600540088c9b18aa0ef40e98c4d16551d0610a81cb039e04a416d82c10256137c2c088bf01fe07440e68c9d032a1bcc61a801118aa42243a040c58396073c09482c10256137c561805f00ce018c0628195193903161d6839b04ba031462f8cdf18f230e400891ce818b0efc2f9860508ea016c3798743188230c461580c5193d1d0e1d483a3075a0e6c00a80112092316a379d11d0f6a14e441e8bc3006516060b48d14842b05a407f83bf0c0217cc0e581cf0a122b44096802b05822b1407c821508761bcc2fd860109ba17cc2c0829b061600cc86783bc8b030e8c1cd883d111e160429c86808de707440e78d4f19522ebc41b883d20721ed41e2801307ba015462142158bf605a430080ff077e073c0e585f30a12) (q (ReplayFast.packedGroup 6 0x31e426f85cf167225fc1639099120213e440a8fd10aa6069a63cc1d50bae0ddc0dd825c98eb184430685c70b86172462f869698e30a0412e4c6d83a60eec53f8b5f017227a2635c52b0a4a12fa634c18b000e18341ec91630b96116415d4c6780363aea578c00d000e075400586110c1a04ac0998c5f05f2032416e8af11d25317e006800703aa04ac8c2813298b70fdc15d4c558c26003425f85c309813146309800d000e183427a83db0b8a130a627c209002a05a23edc037006a279431f8992891b12342c980d70eba44bc3ed4c47821204144954c4180161844216841d1873126c0484c19983226b25a7ca6d14a21aec4fa4a818c26074c05c82ff2485217e00680070016284c0a582128ea70a1c87546bd948a0f0451345a3950206fa219c3430639062e0c585a10b461d4c62084330d7a28e44e1807510bd10ce0c585a30b421d4c62085a508662d3c0e9895117ae3d2c26d8f7305563a8a35ec433169e074c61c86bd1e7d30e626d818a90bf002c0c585a10b4a1d4c6208095169e074c26d885e8ea7062c2d18599169e184c30881d30e9a30e46238c4f0ea6155c7998be114251d4e006818b0b321354308800b15aa1d4a627c00d0316166461c84d50c2618442d1874d08662d3c0e98f511d520aac7bf4c4b943619b44e54c47801a062c2cc8c3909aa002c2d2817708662d3c0e98edd18873b941558e949883062c2d285a1051130e6308800b03162b542d285a30b322d3c309800d03a605dc3a68c391426310c79983111db5062e8f8818a90bf385c2198b4f03a637d41558e0a8ea710cc5a781d31e8e3d8c1558e9e8317184c0c586d308662d3c0e98f330abb3cfc1558e988867435c8f98433031627d45a7861303a6217c36989eb1e7e3a643a984c71e86157479c485fa3e6062c2cc8c4110bd310e0e98f5117c23ba2620c18b13ea062c2d289550b42279c5a7800b03a60a244d680950cc601d47094c398c260034005861103a605dc3a68ee0986b19ec6954c31845e10944134c19937204244a845618ac2107a5a7c619169e10ca5f6cfab055a3ab25a7cb4f1f4d10ce0c584330c262fb47eb91f10da52fb62198613001a00cc0c5843313d63f2c2638eb48867062c00585a10b4616942cc89e712aa217c21989ad012a23be03a8e2690bf27bc4aa89f50c260034005861113c61d3462344338c26184419f88ef0e8a0dbc219408585da217c35c808497d30d345a0c1d3051608e2219c31b028e10ca144c00b03a60cfc5fe8091051208e2477c00d001648e2401c4810806113a2a4c9f502122942264c1d504fe097a219c18b13ce27d419d85830e42209438689ad11e62ff43f8806b0311062e309861103a62fa461c8bed0d9a0c0461a8c19186a166c620818b086613242a4872712ca200c188817d1d59200e61a859b1882062c005800d189e05dc625806b03a62a3a2a4c4c9188230d42cd8c4b189e062c2198549100601ac005800d02ee184c2fc81d312b201b448a88ef151f30c476d48ef94260034003800b0c22155c2aa817d0296084c84980b308423b42401c00b001a05dc4b68a65143605343938f088a9310cc6208c350b36313c26487250e46284a264cc4b0316074c7a1822f1fb510ce005800d188230d42cd8c4f02ee30e44b58a1914c605342198a710e523c22219cc3917d2294461a859b14c6002c0068c41189e05dc30985f9143225ac0a68eff095a296c5f686cd060217ac0e986e7151e1e3a0c5c00b001a310461a859b189e05dc62586130bf230e45f48bed0d9a17ac2c1818b12d6294450c8a63066e05340c48eff0992200c2a484ad0e5244ec52d8a710dce1e3c3658353034e262a0c5cc41186a166c6278be90866062c5078a4b029a1c9c2644433801a310461a859b189e184c2fc895912ca1c9c2648e2f0866225684e8fd28993002c0068c41186a166c6278c428317312c19c8c350b36184c61c8be917da1b3418085eb0b06074c0c584c9056a0e5444a87270e4a2614532835902921e3c0c486e71006295489d85bb034d22560e9861318722fa45f686cd0602062c26482b5072a312c19c8c41186a166c62785eb0b06284c4bc87230b6a052c50d81890f1e200c36b86e7112e2844256850d09d116ae77e85511dfd13260c58c350b3630e45f48bed0b561c9c39284c914c916ae6208c350b36313c61c8be917da284c3918a1b099342f4365418b98960ce4005800d188230d42cd8c4f02ee184c61c8be917da1b3418086b30b5617d42f5858303a61fe447788f3112a1fc40c4818b02060ad41ca84c91426250c0a48145130a06fc717800b168113260068007001605340a585a90426047450884ad0a1a1322625cc350b36310461c85ab138631446254805900a1fe2627c00d0016313a628cc39186a184c5f48bed0d9a0c0430881d3183348dc60c4c4b801a002c62589b1189f0cf491c4c4b937a2544006800b0616311e0a68727188705dc7844c418c2630e45f48bed0d9a0c0403ec1d300f930f650c8a170d6e283a61cc5a7186b2fa41de4c319c0a08bc780405180a243aa58dc06d00de26d22d5c1d317da30c42d385ab163530c61a28be90c26074c3668301056930ae306864497fb074c11d4bef8062109a58dcb1b04752fb60e980b896f707545bd4b1b8016074c0488b1b01292fa62fb85eb03a629fc05c4bd792d6) (ReplayFast.packedGroup 6 0x1dd235dc6c50e3d145e28b86ba9a6f070c243809d1a6d351e25685af0a89350e0a282bb05f2172c0994d378b7e1f82450c1490b762282699c5a11a5b127415d473989421ce2691c3b900ae45d40b143078a6a0c1c38f4d158dbe1dd21c8c5b70721343e3738d2e9787124c5e14cff9e6a3ed41178e2089ef1abc27b84c299f3092c73a4cf3867a0dac1584ceda0ae2f54472829909621afc3964ce1899e0aea66ed06d156a1dc266dc003083a3346190841e998b193455bc4310f450bee26b8ab681ff113412580fe832b0bec1838cd5032932a636f89d4993714c4640c49705751c7666f82ba832b06540c5860d060a1c7467082ba98f332a46628904955f184430687850d1924a613d8273137d1f6e4e88a430cd229220cac19519b51c66480881523b1178689e81aa832b178418083070e32065449a87db0076244425289e48e330c1430689290e3227c625386448e330c1c18083050e32334449482fb13c217840ea83a7072e2abc1f6825e92530c1c18083050e32334417d89e108fe178425284a3122227c413c8929155f24444f4800703aa002c4e380c303e2027c6bc492983aa0e9c1cb903104be02643328c808e33001c02984a500b106561f98195060a0fb630686a10c89065618383050bc20e9c1cb81d504be0bec64d8c790bde1c64003800b0c22074c38a879319ba0f74252849d07da030c20e8aaf199624a44878e790cda0a4c7ce81951e592abe0ea8035127a2abc4994cdd800e075400586110c1a19141eb84a7093e32a4061841d127a24cc4828aaf813e2aba64dc937193600d4252891298f331e40f8803b006a2734252890e99a7184430686a10d21334638c81d3168532ce308860d0d421a322f0c7190316001c0ea81d3060a0c0417d8307074e0e5c4c98cb30e2a33b4669899d19b617bc66e85e114fa097c3c98991135219b46d68cd11b9933be15d8cd5801a001c66a8cdc99a733b4182860d05f60c1c6708cd299db0bec183852719b9338624b8cdf89321912668c2a91bc132ce38a8305060e24bc66d8cd1133a17bc38e830113260bec4ca871903aa18341d383970bc2097c3c98991135219b466f86451332129c6594cdf9322267400381d500161844252849d07da242c061841d013e39e473182c91d25178649781c7132a003400386110c1a0e7c1cb86650d421a444d290e1206204a43ce84a5035a242c18d827d2386265c46085e099bb0034003812e99b70c1c17d800d000e04bc38e830705f6062c15d800d000e33562e7812899a7062c00680070576174c0944cd18936125c4858ccd806e2662665ca1d094a246a662c039127532ee50089ef0526284a658c1d319760b246588db0997707540e98da1054e3612659c037121532c615382c91b2932be1888dc6995726744cc83c1134132a601a803b122d329e2e6874499470ccc0c245198a32147450f4c9d932207644d54c9b932a00ec4fd4c998b9e142264bc9b7078226ea649c95b12c60f044af4961820a04044b04c79925e07c44994c6b83aa0bdc63c4c678d420aea612c1d51e192ee60d38c250ee92c3e3ce827b10a52c1e2dd85c114b91aee35d82ed0e112bc60e982b48f030da48c144fd801a002c08c836b160d0f0e462868c8307075491d8c6718d60f0c7dd818309fa39cc22287811fbe098412589d089fb2c3c27e83fb1b8913f604c818318ce31ac1e18fbb161e0f740e98f41002a46242218af08307319c63583c31f763eb40c18fd1161e0f74006800b087617142e983c510ca219c43a905720ea3c1c27e81790dde0c2c7398bb9053531ae587818b18d632461f982ba98d70fdc5874c6783062c3c0c5852518ce0aec1f291ae98cf137c58783dd09fa1ee443583c70a063eea27ec1d318ce3d020c1cb0f07ba074c7a08ebb003613f47dd8183161e184c00684c318d6128c24b84fd1f76074c7a08ebb00360f7491d86110c1a46242218fdf0d220fd41218c4f1b8931ae5878afd03a63d0475d801b1f5a0a9c0c582bb073a159c7f38f0718a30c4455c4afd8c26003463544fd8316184c00680070c1a314427e8afd057513f6003860d09fa481a40dc2a710352ee61608b7c961f074c7a08ebb00362ee421d87b910f62c3a644c18b000e18341ec84f108d9320e1538eba98ff0be463cc37505b931b605c9224977331b463c860d000e0f5c5dc85fd1f76074c7a083bb077210d424f8e2d04763f6411789b3078226ec87084d70a1131b60e98f4118da0ee421a8e2d04763f6411789b698db2ee47d681d318da3d0263ccbb903a63d041dd8a7f18a7186c7f14bb98c1a001c1eb8fbb001618445dc8443088a3f7c7398c53048633040644c539772183400383d71f76110c2228e7318a62bc60dd8af098a72ee4306800707ae3eec2228e732476074c7a0840109be13e47e88c5303ea08141048dc523be3f6471688231861314e629882098eb27fc1e089fa9773183400383d71f761e047ef8bb90b86172462f923b000e002c4e880c9049639ca5dccfdf000e48ec0058bb913a2092c73980c90b9e175463a4bb99fbe183400383d71f76075412182611772137c63a85d518bd2ee691d860d17722b6434c911898eb06ec2eb47818c22183463a8a410f0231e434b47818c2600343c085cd1fce130c2a88fd098f3090c63a8a410cca16b47d6923b0c2218343468a49050a)))) (q (q (ReplayFast.packedGroup 6 0x2a7c009810d16ce04bc256829301f2054c65b405f8a42017a092ccc32291017e6758ca1038e07140e48c3b0026017c3e787eb16ce452414e82a7098a33240f583bb077a07b434e8705191d017e02f8ca10026071c0e483e9007a08140e581250fd633645b38209053a3bda0e5c05f1e32086c6314125805a18c409286c280bf00b402f8d2682a32064022405f8a42137c02f81cb196e080467b8151038e0714308818b1256224c0c941cb85fe049c6508c3b035a31f40e58c3b0026071c0e483e70f52318c3e58c15007a082466442ff9876328400985071a36137c02f802d038e070c496812905820bfc63d8c6307ce2f6c63e42ff8386071c0e28aa3194232dc5a28ceb0fde307454684c51a26347c354913880bf017c75f811d0ff60bfc67547fb8a0607140e481c307d6205c81783b30b4210d4250819314f5054661d802d001e054426f820119ee2d1c63e83e700c2318a1f3cc3b005a070c0088c1b106908060e281c30aa63e544654151805a003c0e281c30402318c1f38c7d168e33dc2a981510ffe3c621f3c011038e07240e188350f5210ec3e583d507ba00fa100c1c50392070c02e806118fa33dc2a981510ff61ffc3ea8877014a33a421d90ef1a19072e01681c7039248ec66c8c7b0c62080463182050022072a02fcceb005a070c7cc805f07ce141c08f8d1b05fe47040078cd9059225da17fc3e70a0e346c08f8ca11876497c17f830303d63fa46648dcf19b10f9e016813300ee0f9a40dc2091035017e7cc802d00be405c03b811f07cf0be434183e70289405e6508c63002e00b409984df0fde131405b47ef838e07143f7810c9f3300b408e8d269cbf1a9c84f4d0989ce12ba647c73914e531763538c379a26185c6824bf78c961f7c34b828517312dbe29c8b6e84af009c12b4b7f8b8615f206fc05d01bd2d6e09484f302891a7e23e869f16f92b761588233044207a2562c6b122d92a9e2aa85571f7d2a467e586171f9d087e43488791765008610f802091170f6c3a58cdc90fb1724428857b0afe019405e859b0839215613f823890a317248c74835819a2d6c3d447a18336137c099476f80ca323a3a4c2c118b116661ed92070b8a166411a82ba8e070ca4149885110960c4a37ecbad0d490e4e139833107250b3e29982ce8df301343a44695867a2a9a342c5c5092a0aea157c6bf0dfa042415745838b960eca290d1e1208a205c11f85230b4213ee2e584e38cf20aea214c3e90c4613ec35783d907a6001405b8b7f098510260308a92875714b4890430f8c422fda08bc4c51aca03ec7e58fa7022e3ed41878fc10aa612c444588910ffa21d441f84290d66138c7ed8409062211042228c5d02aa0a6c847835f035621541d544e3801a41d42218bad1fa910a626280fb1f963e9c6b2830f1f82154c258888b10ea222408b8fb51d6a00340048d051a123f5c68182ab1fb630dc713868107720f740ba85830b4a024456e8409088210f4221844508523f54736887d0bfe037442d8fd91b7e138c09c87030a411a062628f98861f03ec7e58fa71d6a359400484c50d023f5c68182ab1fb6193c56a817522ea389c00b830e8d03045c7da80fb1f9603e475a800909b2136c34086a90c9e43342a58a7f00fe15a48ba8ac51586389c3a78745002e1d8c362869521661be47ec468181f63f2c7d38eb51aca00242628fdb174623d4188855511160a7415387fd1e7640ec0f581ed1c4e1a1421891750f46183c31f86ce822f03ec7e58fa701f23ad46b280050012131408b8a911faa1a0472f8fdb174623d4188855511160a7415387fd11c63cec81d872f03d607b4713876f050e20d4218917521123f6440b83e50f4203d272fc005001a002432790f90a9629fc03f80aa8d03045c07d8fcb1f4e3ad46b280091fae340c7ed864f15aa2b5c26e411781f63f2c7d38eb51aca3f042a981171fae0aac61b821b1c4d045e26280fb1f9635947e085530962222c43a88911d6a001426c84db022e137c28182bb07ca0ee42118c22822f31146df83eb102e1a041ea40ab8a06117c1ea407f8c9e29fc1da8569083d0086312919d00420fec605811700ae12848e080ab00fe397a80ac39507420972805c571086210ac2178067099e0aec6a985cf0ba647f26a9c17902e20d046a94fe98c624712077c28d01dd3e760ca82d30df53e6e8c781329eff0e841d382b696c315d45cd877b16c13dce56284c09e8f038c0604f1b8ade130278cc0110f612a8655083bc8e930a0c7f4459f968a44142cf87489a9716e46a54d158b723452786c28f05ee0ac23cfc1030b221e7c0c34ee98ef6192c34745618c9e15821c8c48307213b7e2e080a10cda30a276ec303045517862ed80a106c61782751c48522c11146242866b0bb6422c2284d618b660d8436d87751ac21c2a74ac59706760622730c35f0b7e06aa72fc28301e5385e1bc878e9c0f0a9c1558ee49bc33b7c3f1c6191e31094e30c8e0681ef094c6a6825901ee049c3f14dcf84123736164881a9b5f0b2462c4bc386d2213a451c4910a3a00dc175810122a51f7603781011ad11e568e1879517850e3e3ee913f0fe6228c1c7842687570cec1d54dad838a165c8d3870c9b4b0fdc1dd4da1893e361625183b89af31e4486f878e9ac71c4c15d47318e2e0aea0bfc73102fd357e1da8c0a9a9f0d640d44d4b8db2) (q (ReplayFast.packedGroup 6 0x183487186110c261d1c3a286ff06d2001c0068195025614d43d2818b0d0a05ec15785970676071402887970dae0754390856d17720d9c40c88fb120244bc40a875d035602645fb81470636471c1d0809903aa074c3068b99217248043228aa9013608ac025891a8adb260c4bf8cf112f50abe0c58685064a15b42b4831b238e0e8424e800703aa002c31c87df04be480c06483b5208a2c7a028c60d000e062c30886130e8a438c00686ff032a1d1c1b4812b0a6a1e9434286d714ba26345388a490b76070c3cc8cf70636471c1d08327067a0d044e289f712da165c6788a2b00a226a417481d91a0a0abc1da8a529a0b196c31c8a6a99e3143c1e0848319e133de3cc818b0d0a29242b68165064a0aec4b68a2b08fe165c28783c119e334fc42c4bb9960e0d9c5dc4cc58cba198c53447db8fb628fe8d4866d0cd629aa456ca3f12fe292428788ac8f4b18348718195000e00340958cc50f4a2e7266cc6a119b133ae065849b094a332c4bd8a2b1552273258bc1d3162d331630690e3000e0034095853503160ef466284dc99b70ff454f4cd9831607543068ee90fbe09742e28cc988ba0aea662c613061d330e2c9859512d5217e42f814d0292261265bc79d0f36299a650c37906d61d1a64ec5c906da05ac0df4bbf86ba0d845df4beb8b9a2faa228c3c108a1323e1b482dc98fb0dec064485b8b6e44bc42d4c7b92da254c554895e984f1704613877290b70724287885a98c7166c2e182ba8f972a7c29a91910b920aea3e1c3cb0a3e1f0a16bc7cb0ace0aea168c2d705a20ac262ec64f0ade106261dc6e920e130de014916298370a041b881fb04bd07fe017863103fd30562b5877098130b240fb4bc98c460fa4320852d016d1d863b08438824b0fa409246c7a17a23641de83490d8d2d9e0048b18968f3db41558f48965f23f444c84ea965304b409780f9037d1de636f877890b7124442d4b058b722c12593cb2f164e163c2c88b28964f2cbc593859718112cbe2c685930b2a2cba3eec0370fb92c163cb910086030d241804af993ee27a44ba8aa9138d2aae64e81d912e227144db8aa986c63b7a551c101020627aa54cc971234a2432542c26d006a45c2541c79706ca0b3253dc79721a529de7508ed705523b0a3bcc3610ef129ce3cb835b179249a2430c7970b721b7c88046c78b4e1da2180c3010d8e0ada40cc3670ee920164028e948ffb10742b48c9a8ff70c942b488228fdf237c2e18b048fd30c8c1dc47e788560aea03fc64f237e45d4836849700fd1f4e2e285c901911f46387860902be191c147822a8f9f135c93147cd80ca2a4a3e5c4c309821ce627a870589a60aea361c6171b851806048921d012515362a686948b0318646df45078c1e1b42186c60b0da10bfe24b84a5018108061dd815f093e29fa0c7c5050575054e00d8d8682a3115c20e412587b2045659583d68217127c1d940a580ca106a046c3410331017e0228cfd00be135c61b405f808a33f407d80331a0a1aac0c74045808a017c6788ceb011a074c6648ca1038e071400d82a70fde042c26285810fcd023602f8cf1008a023407c8c6f194232dc1008cf708620494631408d814a003c00f8025187631f408a84c50119029602280a5196e080467b806118c63284092c05f19e2011400b8b0b0f620f743f58124814b000c022805f19e22f6c8968c7d19ee1114052411598fa017c6788045014a10ec22684451a1a33dc32691bf18c60044827408d808a017c6788115014a0044222808c814b07240e180a5214e0f2208ac1c7039218043d4410f89420ee2046cc6320da33da022c05f19e2137c2738d1b008a0b6c317808d1992186c72f8d12811b011403dc02b008d01160228cc9038e0714650801b05fe0c340854045808a017c67884df038e07140e483bb07721314046801f19420584382807b03d6043c1e08a8300962aa2087c0770e0a007c2d081c7038a07240e1810f14e629ec5428115092a2a62087c0770e0a071c0e2804b011612840968aab01662be203dc22d0846071c0e281c9053a079c08780570fd2022c3e98c63002e01ea046c04507760ee42d0842300be33c466c84df038e072461d8151011a07a40f6829d242e04b4283834719423dc4882815322ea10d404481b107822df423a8a768a0f071c0e281c914e62aa4250828d078203d40598aaa811b30ec1dd83b90b42017c67884df038e07140e481c30e7202345398a7b15060f0454286790ba60f9e29782ba811b08b421188ab011a2df4631807918f9054602f8cf109ce346c0e281c905820b641698ceb209208b41198c63002245cc03d404599b20f7402282c100ee054461d404587f6011217fc2a719d5086e0308cc4831f185c689404598760f7466c81c70392054402287cd007e004c65041518392063c6648151040a086a0a8c1c7039205440fb418f802a063a022c7fd07ba336417f83f700890bfe61d82050412332410dc1eb053a054c65041cb804a40fa0a9c1c70392004c5b3803f0f961f9a022c05f19e20f740e38c3b039201143e48861078a10ec3e8882103ea090c2738d1b02a6000c0128c7d088a46b467b8d0d0c4e47d432686970f0a0c9466d415380be33c41ee81c71876072402284e71a36188402f8cf109ce346c62e84df00be33c42738d1b19d61f3c3f58c3b038e07140e186fb1942) (ReplayFast.packedGroup 6 0xbe4308832d0e8e0b741ca818b0ed6003492d48ad915a0a9c1548ecc915b2f3474e484b83a629dc5a381d3054e29da40cc9f70db227ca3fdc1d31e661e9630c8fa68f031b6436e8a068ebb29bc36f8a048e77003400382cf02551a7629883ba8bb7129c346445183162c020eec05103ba3eb2189c0070c1a0c4a1adca5d14a612b453241dd801a11440ee431387b214cc1ad41dd83ba014418981d31e82320c62c431383063f1c0e98f41003241b471641dd8c22184c189874f0a72176c2628051001a074c91d81831e823f1c6888fd1096222244489035107e07dc14b81dd0f710c4e02883128bc70e7486245dd853e0a8c53d45db801a114600382c102650d6e0c580070c1a481c5c383da831306244c0898d130616e40288613001a001c308872118be04cc095897305820be42978365065a1d1c3a786bb0a72262436c85111a9623f486e889909d23eb40e984b1112220fc14b82ed0e120aa47a0418980a2184c00680070c220d6c0c4827b0e9d0e16006800702650d6e02886130c220c4c3a3432d83aa323a189c00d000e09ee0ea81c10f0204ca0e0c00d000e04aa0c4c00d13062634003800b0e421cec109835b0312262436c8d4b11fa437428b8975025613145404189801a001c0958f97153d016e0ea845508ae0982028c05b0c1a438c028861303160034003861103120d0c3a7812b0b8a14d464d86850771062630690e300a201ce0c5818880b7074c30690e300a20c040ca86130dfe1b5c0c5800d000e002c308872107b6016c3a785d708420d0c1b4831b028e04ac29a82bb03821a5c064807315f2070c5838bb91492277c73c83630142069c89d881504f626a4174831317d227145558c7707250c4e1748a4913be02841b186110c1a1a5c0e987db06260a8c72c427b8c22183434b8369056209a40e98bc31e1a27143ed8331191a0cb472c40738016001c06486110c1a1a5c1b482b108420f6c0e98985130626344bf89750b5e25cc0398e7906ca19b44b78bc31e1a0a344b8898712120cc40e4809f14f20a7c72c41c1800e075400583cf158e03043ef826080e725fc4c6847f04d2001c0ea800b0c22074c3068697019225cc1b2866d0eea23fc89f88c100e6242404f80d91cb208247314073852233ac607898680b7183400381d321c6014418086130dfe1b5c006800b0e421cec02d835307320dc406480730426260c4c6897f12ea25cc2dc87750cda23fc46081c112de09b402f8a72838318ec2ed898680e718443068697032a2c1c03990eb006218fc31d87db04f6206447e88ff10da23040e089d1143a290c24785e2838307044ea89cd0a1e120c1f0427b960e297452489df145629ac050845080e72c1c0e186110c1a1a5c0e9830100e6286c52489f71352277c13680a104f649a489d8d4f028e05245a2896c84f7074c0ef8c7680e7070c3cb881921a201cc0e0827a865b0a7c429427b938e26441c2827b04e627645f489aa838302843368e6e80e728344f4899d13a209b4934405b80a21cec0e9860d21c60c040ca86130dfe1b5c0ea872100b601cc0e18b0703820cb43cb8367103224048688815035602645fb826118f62be41a782b104d20e145548a0d24d226721c2c9cb24d22642196c6d7000e002c0e98a1b149227dc4b689a906b20ca41a782e906262fa456389df01922aac0508e54862729240e181d50fbe29ac587913b03560264050826113bd070603980510c1a438c0ca86130dfe001c0058721038229244b6834f05623c3414087df0fb6277c06482af814239ba0e0cb070c1a184c37f86d703160d9c40c8901102a06ac04c854f18f60d3c0c4c70f0ed501ce0e9860d21c6014418081950c261bfc36b800d000e002c3908213130626344a6897f12ea0d6c2dc834f0eea0ac4868807312de3c34140828d0fbe03243ed89731212027c737407384d21e5c1ad926903920e144848291130d016e003800d0c1a184c37f90e30256014439d86d700161c840e0805b0bba16e40c480730dae0754306872106ce20640a48901141a205455481ab139602645fb826083131c8436b85dd0b720704003800d0256183487186130dfe002c5dc807384260d6c3ba88ff227e25fc00381d50016183454f869d006201344b789090182121c13c8bf704c2036404f897280b71b5c028873b0c1a438c39081c1001a002c0bd816f000e04ac29a8a5d131a292402d850d14a6357c54f405b8e76286c0a483590e420cb430686130dfe29742dd81a7101e212c18990972276071416081d3055e28ec2ca848123ba062442c807300b632d2157c613055e0c3c2ecc18b0ed50abe39d8a1b065a074c3b183490ff627dc0358e07030907060e08a5d131a286c5248a2b0b760d640a483c10a1e069c2758899102107062ec85dd03822824157897a8bbb260c50882af82922ee20e0c00d000e002c28781c1042625fc1ad83c1165e1dd20e0c50f177220640a488fd141a22641e084ea80a3183487186130dfe1b5c0c5800d000e184439087470e8a0da409585350f4a1a140288165055e17640e0875d1452296c4c58a470a1e0f045978818838325344b185d91926256c40c850f165d05960b281c08bb317642ee475d80a21834003818b0c22184c3a290e3001a1bfc3a38369025614d43d286850dae1c840bd8597055e1d742eec5dd0b7216f44568a208ebb))) (q (ReplayFast.packedGroup 6 0x21426183130e9a05ec0c487990d9e0c944c28a6113de070c2dd8511172a236c416858f09ba292a192c5fd08fe1624192833d0a22143419a433d838616242d78799031622746a390dd066a2e5426e89ea866b062c26e8a4e864b26244ba8511066a2e5435c88d286270dd430687210e6e4954926800b001a05e4308920508fe001c14f80c90626129c2518be901260c944c28a411446248451989bd078202740388dea864b002c00380c909960c944c4897d12f625fc484879b0b0e07246784325867a0c943cd8a170d7a053c65e43138996002c00681790c22481423f837f094a0c4c2888a611312285c4ed8a45146e299c0a784030cd63c72189ccb7001600340bc83130016001c064832512fa25fc4c3890912e6100c335809f1d090dfe65b800b000e0324265800d02f20cf4189832512fa25ec4bf898712e6161c201866b1a8233c2192c1c3064a2834516814f06b2161c89b432583860c944e589cf029e177a19ec5110a1e289a192c1c306c602843f08aeb0a8614fc7404313930a290452f85e113ad05ee2fe847f0c2618443a68a6314da06242d7879b0a221b3c0bd8495093e0a7c1bf417b9316070c0c58a390b0e351c26e8a50810b01440068007026607541ba812b05f20b74374877b05e207742f7847f0072062c005861103a61c8439a873f06260cf42a68325010a05ec0b78579083a016c6208499092e126c11d8cb7071a262c50c8a391142270a1c6c17b164e0e342dd91b112f90e360e285e91b5a1ef49008a990cc6493a192c54d0bfa17bc23f8325092a127c250829f099632dc1bf838d130224242c781c90ad90e360e185dd071a29342c98a428bbb287c4e68a1d122e163c1b18d36871b070c1c689d313a2164e2c78cf0871b070c1b185e1147a246c2c7809b0fc10dfe4c58a4714d217844ee40858a9a0034003813302560be423f8085131629444b58a6d1472070c2dd858d00fa1e6c44e89f521ba145a042c54d001a001c099812b05f20e341bf85bb099626244a6897d093201f44c389750cb202121bfc00d000e04cc09582f90c1a17bc23f818b001618441bf81470af2495420e438b892e19021bfc6130d9a003400581d306fe01f4861816f012a2a3c4a8437f871a0dfc0e1838b131226044ba8b950d6e234a2a6c5110a1a293a265c5bb0b6e25fa1bfc799071a17a444e882d0f7a4374479837f13122e544ba437f834e0dfc1ac8c3d0eb50e362c78593145d0cf62fe85ef0316184c006800b03a6183419e857902de2d4c26e433d80161844265431380a21cfc39a800d000e04cc0ea837502560be416e86e90ef60bc40ee8039095645ac6888b9d06260cf41c6894d12d6070c2dd89690f3611fc274889710b2164c926895c871b001c006818b00161a0c0c980e9086a180219ec18b001614442878969144e129424e860103250c4e3068007240e11fc0068313067a16ec0a48359034e204444c84e90a22143c51383f50d050cf60e2847f1312262c3cd85110b2e15142db897f092a126424d826712fa261c48480990cb201bc6b34313838a25e450b8a190b761e6c28885970a890bc6028800d000e075436b813318fe04aa176c28304b90a7e00381d500160a7a0eec1dd07090a7e12f8261050603020eec00d000e338c0ee42118c1a04c20eec05106ea062c006800703aa183416e812b0efa1ba415d81a38a66492a01cc0510316003400381d5026604ac1ba82f905ba1df401c873b057500e6028800d000e04cc0ea837502560be416e86e914b21dec36b81a30072083c0ee90ea841f183432384a30c0d07761d089d51306001c0058f0d051a0a1c52b891f017e26ec926809b1462024c32e80711bd900e623f82c1000e0754005824304c2306c12f828301320bfc06089a104d2247c510843b05e21efc28d80391672083a0d1c05103aa0034003813306ea04ac17c82dd0ef607744ea81a30422091614f923a8423001c005831283470144006800702660dd40ea812b05f20b743bd81dd13aa1ba452c89830c26074c3068721071a28440d181470292258c5a28a5b00fa2d4c19e41a3a4760d8c0e981a313da0ad41a380b9064e0d244b186b3062a296c10887f883470d8c3cd81c305da0ca418a884d10922054429824503450e3652c861303a61cdc2a68a5b0d9e0cf64f686b916be3cfa0eec1d503ba097a189c0e3017d0a7e8ff8e6483bb03b400381d50016098414082ff00ad062619e8af080a3062414f8a5d06ce07743fd8b0700a2184c006800703aa1844390923b059227fc09582f9065a0b743a78a11072a0c4c4f6832914e2051c0a4921f12c50c4e0ea82f905ba0e54578429f83ba1fec0c48b0700a2184c006800703aa18440e98721070a317c09582f9065a0b743a3874f06a60e541cc831311f62814180823914e629dc14f89cb138e0ca453881470292487c4a9429f853e278c4d6832b14e2051c0a4921f12a90a7e91d829f054626c453881470292487c4a8429f853e1e5c0e1833104d61774429824b071929de0e98f3509ce3ce2539cb07143627144fb833114e2051c0a4921f12d92816003800d02560c4c5838a53140a2bc440c832914e2051c90f46d993be1b644ed4a71834e354418a4a0594a60034005816f140a05244b686d912d1294e50d86d9142d281677d84e71dfd23ee028800d0c260e1400381d50256) (q (ReplayFast.packedGroup 6 0x1c903861103a610740c283dd094a216c0ed890712a2257c4b58cff00e20ce471184451099076e308800b083a216c04a81d300ea2264308800b083a216c03a809503a60cec67f8e230cc638ec709844303b6462219dc6110016107442d80950e420cec4864075963601d448641858d46183488c80de82f7081430680ef893a191206fc611001605ec39f92050c1a184c06a86fb032a1a8c3bd86d700720dec00392070e4203bc24a849d0942037c0619093028e0c641348185011e12361438c2a830b1834003920708fe074c11d87fb0d7a071424687990b2e06144dd89b7136616dc678418583a633fc03681851c4512360e9823b0d06291a0c2c06d1d2a20243f8913f11e6035c38684450cb6290a077c00d0c26130c0ca860d000e481c23f800b03a60a2404a80ef030a246451a8a311472257451988270f3a196c58d85af19fe38e42708dac830b0654005809501de1844902800d0c26130c3068007240e15240c28267013221644a8896b04ea33140388339091906160ca800b012a03bc3089205095218fc4ce894f1346100c58d8e2281df0dec3068007240e17bc252849b030a1f84594804b01dd15264918927120e2484486865900ea388c41285531c7105ee306861301aa1bec351877b0072001c903818b00161844390874d02f6129424b849d0ffa024442d88070677074c11d833b12a2257c67f8cc500e2152219dc1d304762c6c19d88999386291c67f8cc50a910cee0e9823b03aa0cec04c82612126051c41289b7013e26aa42dc1d30016024411d8919146a28b451c895d104e196c58d8cff0a93388c2218e3a82f7184c308874d0d4603543bd860d000e481c01c800b03a61c840bd84950936024411d85490132216c48c8a3514722574413865b1636389a42dc1d30016024411d880710b6254457b896b00e2213242dc1d30476216658d833b13863314713433b83a608ec58d833b109a26fc32c8e26909b09d4662848c900f074c11d8923124e241c486865911dd1fe6486803712611526849857504cd05ee306861301aa1bec0ca86a30dae00e41bd85ef000e05ec250818516520f844d289a1133626744cc894f0f3a16dc66181c519e10f860ea81d3051a012c11541858c1a001c90381d301ca038c07090eb04761f820bdc60d000e481c01c837b01aa1dec06f800b0186424c0a380390016001c306920706f603543bd86a301be030c849916b0c261bec0ca85fd08fe062c0e987f90062213415883270e1e02e426e835102f608ec0358185100e2024436913f0a92247c48d89170a1e0f822a4c0db04fa09bc4ec4185830a3a542a4417b920e257c4b38953013e05ea426c007044e015a3fdc1d312a2324c67f40df83aa097c13084c90502037c3f047f98c1a184c06a86fb032a00e41bd80070bfa17bc00580c3028a2ca2341c1d314b6270c3418a288f7f065430683a121d61912351c0d50ef600e41bd860d000e17f42f786130016126425387bd01861a8c3fb87bf0df62ca40c481448f7f1ba408d87be8fef184c3068f9c8fc3074c4d0898f133a1a0c4cc47bf800e129c251805521d6083a3dec1d5050a097a3adc1590e991cee4df8659138503566d080d48d7b074c48f890d1236245c341c3c119fd035606a8195071318341f98640866b282c24e8a0881ab17bc01c8ee70cca0dec00681d50e420b74350873b0bbe1acc1c4909314ea026422e833d05620c943b186830c1a001c903847f031607540e9849d0c8a08ac01883351156064c1a3834100d61af43ca80d514ae290c51287d911060e4235ec91f1226248c493891b122a245c48689110782196c1498fec866b0cd435e8923120e249c48d89170f3a07142cb87f90b6e143c8d346bd8f2a259c5348a43144a165c3fc879910b50e262f780391dce0dec35081d50c1a18441c48495093a1a443228281035a09721c4c5ef00723b9c1bd86a10e76002c0e9838908260ac41a580910475104e13f828719a6125c1f643898bde00e477385df06f61a8439d91090712056c209818b07420662341ccdb09510e262f780391dce177c359837b0d7a0e222f0c6a10c1a455c3208281092e334a2efc6a10bfa1844306871f21c2455c192849705021a421c4c00b012a1a848b5814700721cec332860d000e481c23f81d30e420cd42f083890d062574483895117ae177a341c8050ff22c6c4788c3f12450e260a385fd0e4209a41c1838905620c6419283510d061c7c3648b270eb623a442483148e771844306849b0bba02c434846bd801a002c46e873502ed17860e98a69124e28e42f089c28bbf33fc03885de8d0728645058959104a26c22f4c3550e051786038865d19fe177e71e84e71c7117760ea86110c1a126c17686908b2744fc44388c101ae113c21281808adb0b1c916454d84121e52265c8030b0e35121c6c0310f290dfe22e80070016184430680c3094e1a4219ec45d000e002c12a80e501850cd652b891f14b6470c4b188bd225e1fe2192c6a103aa074c30691570c820ff41154313800e075400581d3050208ac7a3825c85e30a0412f41dd83ba25cc04f890883bb028404e890e8313129c00387f682f719ac3ca4085800e129c251805680a3001c00580bf0936032201cc2f10c1a001c0ee92070bfa11fc01c80510316184c00681d50c221c84099812b06ea0be416e877b0dd2) (ReplayFast.packedGroup 6 0x22742b689051256124406d456d85922d920e2c00700aa074c4e089b3038a26b449887f91b063624154880a866f001c02a889d03a6269c4ca8999125e242c4a7879b05e600dc24880db0476263a06dc1d5066e09d403680db1ada15b46b8491f90b618348f1491d83a624944b4806d0476270248ccd5910b700e40c585cf0a4a32421c5c38b10b625523c9c6e70f2524261fe82ba900b2524402892a91f707541bb825e91e7049c01c48f1800e183422d83d6909f213c15d46d5915a3fc436a8f4491df074c05c8941128e24d449d8949127a1ae41e088ad1fe123a630692448e0f00c401d80371326244414690ea8a8f1c1c179854691bb0dec29a86e914e9234e4fe89c90cda281a460c7530c8d22f6306924a915724ac498806d12092286368876a913b07240e389049133209c09747f1869e05ea108c5330c8101ce003800b0c22183412a9134807301cc0c587f1057600e4108811b109d2166125923a842301cc0c587f105760fdc10845858b0a351a108c00d000e00e442c812f03aa08441bd82dd0dd21834320800d000e00e442c812f03aa08441bd82dd00e61dec878800d000e00e442c812f03aa08441bd82dd0dd21fea42cc60d00e6062c3f882bb10b21c4c871485b87162a8c49a4859807201cc0c587f105760844413884f8c1a001c006812f101a14d4925482783aa4902412c18b101341fc15d47f18072184c30885c90baa1fc43a2836d068606c418d421180e600e40c5861303aa18443068397074e065410882f90df6202441285330576174c2ea81b516aa1a8c12e8cc1104e213635287da904f060c813482584220c0c3e1480984220e7c0398039031645bc3f881430575201e63c890b199a24ba3fec93f133e00d448e465b928a24c432d89488ff7183432347f18c2618442e485d50e9d1f8609882ba8717311c4b0893e84230e2c0ca839f074e0e5c03980390c260754308860d042217242ea874f063606d412e8cc10d4a181a3e1c60d0b2b065432344a98a56191a108c38b00e6062c15d819504210e2e006800705ee04ba19cca7f0da101ce6d08073021f1294087407386721274039838b032a183400584a90b2a023c3ad87818c8a184c308884f050e1d1c1a682b08eb7074c8604595893a125403985ef0072062c003800b02b2165406181bf072a44122cac03900e61c0c306859489530ce424e803900e61c0c30684a90b2b0bc432244a980721834003920700e61c0c19c8495093a12a40e9823b0d7a17bc0c5800b0186165403687fb02b2065c1ca81be8b2b1f6c4e289bb137e26dc4d989ab0b7209f464b809f1d4512a661582f10fb638a219cc03900e60e2c38181950bfa184c0e9860d0e4212a437f871f0f0208ec3e180751c52074c3068007240e08ec03a833919fe11fc3ad87db092e389c3f08a6b14ae248c5128a3514062efc4b387970b7207242878d150b2a305a3f0c65d147619a44e7475b83aa002c30882610e76026420e8e230886246c5218a2d0cba359a19cc60d0c261bfc4e289bb137e26bc36f8e3f0eb6199c39d89b680eb0ce403a89b48f87062c309861102b2065c3b183410e8d1e062f780070016074c306809301220d2c0ac823907320a1c13f81bf0c8a125c061475d8ea619120acc6130c22056c0ac874e89531d74254838b0c1a18fc771475d80720dcc03987030c1a001c90385ef0eba099c5cd81be8ebb001c01c838b032a0dcc08d849700aa18440ea82dd00e6062c30981d30c1a06b4187864504560e84572473b83aa1d72381c60d03aa1844347868d08ba0ddc24b825d050219121c5c0730c1a1844381838b0d191c0e03980390c1a184c37a87030e1a1a8c7ef87810e761f6a3c0c4971ab11d7605e82608eb727144df866913551cee17886068e1b07541b991828d471a8c3ae8a588e07183430980730dea00e400680070c0e0e2409746a38f02297436d89fe87130dcc61242f183aa0ddc17840d585e61f0a039c0d500e61ba435183888cc7003400586628d07325c4d946638e6a1cdc0bb44c9806a45420e2c951135a04044984075867201d44a840df894a1902039c0d500720dec2fe85ef0c260034005860d0df6065406f87350e6e01cc0bb909314ea07140718144838b00e41bd85ef001a002c06f87350e6e01cc0bb8a752126184c26181d30c1a035437d8301032a1a8c3bd85fd000e1c8433181c509920d3406182b1092e0a1c02b8144838b184400592050e061a0c24a895f1236290c50689fd148227a40e282750f3a05342f44703937e26bc4a889b1121a26b44de879d04fa0d540e2814d0e051a0e005808f001a05dc0e98a8f0672388c70f8e250aa632ea331c03906f617bc006800b01be1cd439b807302ee29d484986130c1a035437d81950ef6001c2fe81d50876030c12f82811622051219cc66300da0ce2331c90700e225722a4c91305262452039c0d500e6037a0c2c18b0d8a1daa039c60d0c261bec1a7807281bf03543bd803906f6037c0bd9093030a062c2a480e1032515260c5800b0a92024c0c945498316001c0ea800b092a030c12f833b874244120c2c03902f6062c5dd417b8c2618440ad875a81bf1834351800b03a6037c102817b030a08ec8518090830b1a8c30680df040a061424b8644867301d448c41db998a1cea0c2c721007203543bd86a30c1a037c0bd800b012a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2440458087069a14942528288891b25dc4fe80a113910a2615d85c30b9a0a243a7447f9cf209144e8434d97fa024404583b8850f2674050896e8473149c3fd40918072024429285270c1a001c29480550c8e1494293860d0ea619041cf8b408123074c0488be9069a0a1c42a82388827186c7dc433d8c36404211cc18b0c22074c30686910d1e1d0c2098238850f00e40488be90c1a062c19e832303a60d34322828704710cf6048834d17d2023c0c5800703aa002c0e980c104c203ac19e87db1cb2398c73d875b0472307c1d38287027e0b7474982c91226280c2a68994867b02445f480390c1a173419e847f0c810cf60c580390122173415d834d17d20ff419e80390b9a1d4c303847f8eb61e4a19ec1d3074e08e219bc0c108e23322199c19f0ee6262436d897681232ff40c5800b03a6077415d8091093e2c8c88540918316077415d808f0072001c0ea800b0c2218343ad8091021e125406085f10d2249340ca87930f0102465fe81dd0eb600e400581d301220d2c11c8287066605943c9860682cb184c308874502ca1d1a199c00b03a62ff40ee8091069608e40c584130575043e01c8525021d077601c86130c22170c65341bf86663562087c0390316184c308849d11be329c15d40eb83ba25fc48d809b13a103964bc89150136272a06ace910c363962047c08f01ca00e406a80070316173c087833681ab039406a8c9d011e00e42e7818b00160db415d84a101d602540ad81bf21260e542cf40eb8072173c07280eb0eb606fa075c08f067a183400380390b9e062c1b682bb094a0f5c07580d511e6184c2b98509035e11fc39a834d0dee0654158447f80720db42e7860d011e062c15d84a501aa15cc2538bc108fe19021b6d04b00710cf60c58039067a023a06ac18b0072023c06a833d8936211219bc2bb0a520db206ac0e5067a023c1bd8039023a0cdc2e7818b000e1234565829114fa08a406a448d867a0394047837b05da00e430885cf031618343488ee70f2613cc06f82ba867b184419b80390b9e062c309874f067a0aec04784a7094a18342468319032a1902246c4a7094a1834146864486db03cc078828d14f90bb60ea82ec867b00e429285cf02d50cde07280390b9e184c30881bf21260db43a740e58072173c07281c58a4a05ae2fe83b281cb023c01c85cf03160aec25284a701ca038c0e240d5801a002c15883190fe205da047c039023a216c01c85cf0316184c30881d3011e03541a38337032a149c0b5830105762f4c3a3837b0f26424c19e82b0866f216c003805501aa05ee3069227248d05660ea8de51bd20b246f940d5811e216c01c818b0c2603541a7817b02b20cdc8c588a108ff0dec2e785270f261b9c6348c98866f023c06a834f03161dac01c808f0b9e0354556834f10b6062c362819900160cdc9268092866f18345f4864082f7023c5a280d5811e216c0bd80390316184c308819316021d343f783b8811f001c42d80550072173c0c5800b03a6183406a8091011e061c145849f04720aec1cf85271181061e2468186866706543ae42758c26074c36680b88463126424f841c830f001c118418583aa074c306818681ab061406a800710b608c602a81c583aa074c3068d59030f06547cf418590b600e42e7818b030a148c15d849f0771061642d83ba81ab0354003885b0072173c0c5800b0c1a0e640df8185051e0a1406184990576149c323418581aa0e848b780390b9e0e640df885b0316184c3088d590a4e0aec19e87930e8e1dac36283ba81b7001c02a860d248d0356003885b00aa23cc0ea81d3028e03540ca816b01b624dc482892b126a0b841998187045a09d403685e918f224bc31d822b050225141d089330f3a0d7445782310716061432d418781b6074c11d893081b7216c06a816b007223cc06d8187178207143878195000e0154306833717d21d7219bc00700aa074c4d989ad0ff22d0a0e2c0390a4e06540a388f303a61aec28c823b135e26b44a889b905ca0ccc3cf41878072173c293819510b6184c373837b1a1e1e4c3318c690da6135c64c416b8072149c0ca85cf03a602e418082b50d922f041ca918b0dce1e4c634850881b7173c0c58527057611fc0ca800700aa22740b589e513c22554488870705ca01b461680da82d706540a3800700aa07140b5895b00da245a0b5c5cf0316149c15d822d00ea125424f833105d611fc44e88290a3a05ac01b806d1b6e48ec658895f12ce0b1c16486e714f225b20b5c331028e241c491891b02021e74756854902d624842c585b121b6061a0e2c33105d6001c02a81d503a60cdc41485e9007600dc48589070456040413481c48bd3074c6db8d6b054e35a219bc33105d607544fd895b122e040413a81c598ae3ab46fb82c7115d0356003885b00aa23cc0ea8919123e0cdc474828f073e0bf411e81c50bd2289c49d89fb12b6245c4f2806d02023ab406a8df68bd323cc42d8919123e0cdc003805511d20bf4147839f047a07142f48947124a25a448e89f304ea228a2f4c8f3000e216c02a8721028e246448f833711d20b7c17e828f073e08f40e28829113a1e6c28d880b124e2414455893504ea17a449c816b128635844a58663100a1ae44a44927806e241c48881011d5a48ec06ac2c901a920a649b891312ae27840808828901748ec6db851b0f36) (ReplayFast.packedGroup 6 0x8e611c8b4f0d6e27ca2d8c18b0bbe0aea2cfd103057515ce0c580070016184430682bb0b1615cc2c4c1d50b11162e22e85db066d16261b58c70859b00e4308860d0b960df4166833286631844309874f021e0614040808f03160aec1988395074233642ac4579801a184c0194559984a00340038d210bbd06160e980b9030912063cc879b14d90e1e184823f92fa28ec38c819e830b062c11f818486130e1c18481a91026205444389010eee29244018a64870f25fc4c285871006100c2ac88848613070c1c3836706be29245378a65140e120426582f90a3e252a0c2c18b0072061429282bb0c22002c19184a3000e18340408ad1011e0bfc34890310bbd08e635f8b4e830b062c0c283a106121dac0ee8239057514662e585cd0d1908e611c803886130fb4040418580720614294830906fa1462042c00700ae021407185dc861300e40c285290102062c308860d0f860ac43c185790576172c184457981021e0c308860d06620dac2b9c68f09321a5a198c18b06611536309860d15c10cce0478039001a002c2e183328613043c166c36b0d2d06160c282cd06120ac401c837d04721466040818b07da0aea1bec1dd0686043a0b2c34f02c90c260ca8308830b0df40038059030a181a1bec0810f060e5416680390316184c306837d0dee149c35082bb08a31dac0ee437d872e00e469787fa859b00e430686c10c8d036e24c8d58810300e40c5860d01021b0406d82f7059a0df40ee82bb0a4a191a1bec0db073e176219ec9e90cda271a199cadf021d0b3606d808105ee00e4360820e81b700e404091650d82062c0ea82cd07320b74282811f09e613fc15d84dd01b60ef2198c6130c222daa195c5fd05b21422166c2cd03161844309808105620da45b543178b8206aa166c08100721b04047818b0c2600340ea800b0c220e5416e8505023e13cc27f82bb062e0d0c1a7874f02de15e406d82cc862f0754040839505ba00e4282818b09e60aec27f811f0d82184c30887450e8e0c5c2bc832b01b7128424e80da8657075404082dd007214140c584f30576047c360800b0c220b3620e83230936036a06ac1d5016a0982040c18b0072020419180d507710ade42c8de6851307540e9828104560e5c12f426b845e3f5204dc9710136243206ac0390102062c19184950b050206047818b0c261844040829f072a1dac65040818102035206fc1d31ca902060408b550016023c00380c90072062c30680eb01be11fc1eb8159047f077488f810e81bf023c24681d301be0a4c14440df811e123407580810016001c064809101be25cc4e889cb06be08fc16682b704d60b7c1708b1706990b3604889ab04d209cc13b8319132227641148aca847f023c4e889cb01d62d5401c818b000e074c306844d088e08fc0ee815907ae0cf47a9423f811e03ac00580070192074c39b87db159608fc05c88ad06990ade4d581d306620a2605c834c84d7023c4b985bf038600e40c5872114f6277c2e68beb0e6e1cfc373815913ba275c4ed89cd0f321624241851b10b9037e047848d0102024442c835d0512037c4b8826b056e25bc0f8923a856f0244047897101d600e4390828d06320b7c0ca830305fa2624496834d0f36071c28f833110a60b3486890dd066626345f587370dae2e544c540df811e123407580810016001c06480910c1a02844db82b706560c640ca86070452037c07a432b90b203ac0ea81d3051a3dfc4ce834d03e2076479642b7811e0034003860d15960a4418c8195045214643234289851225e2040c08f0102035467d80ea8513028450640d58016023c00380c903a639c430d8e5481030204005808f000e032404881d305120df42a682b701aa114419589d113fa0a4c91d89e903e20bf44ce454d8016023c00380c91cc90ade040828906fa002c0478007019202440e98e6f08a20cac4bf89fd052639344f48149056e0d1c4af432b996e15344c38a67137e280c4ec81c30b7e0d7c173832b04d648a22a6c1d30cd6272414980b9138d114650a89cb0cd628321bec00b011e001c064803903a6065468787db01a90a26040810f011e00e40c5860d01d605641448451032a343c1be8645051a0ac2228c60d031600e4040810f011e03ac0ac864085130e843068007031600e4040810f011e03ac0ac800d1ab20614322804b0251056629284a50575043e01c86130c22170c91940818016023c00380c9012200e4306810f0512056404087db06de1e4c18d83a1068202542288a970c8111460058095000e032407580751bcd020600580070192074c2288095010203ac03a8df10c36378a0acc289021e023c04880390bda17340ee834306360e5c0ac85050e3d05663ed88d30316184c30686f71602002c00380c9012a0204075807502b10a260c58289223e0772144c10f0072062c144904b05750a2624f87db06de1e4c926410f8512001c087800b011e032401c854d01d612842b981dd076515ce0c5911e869b271c4f480a112e90a261dc810f8122023c1a683a106860d040878288869b00e4047809106360e641a6454d83a603522a4c61b1d210d36292800b000e032426f818b001a184488282890846127446f83b505762b0462a834d01d603d428cc04d02510d367298e8518463a22144c00b000e032404a8a9701d601d46f740918072062c309861117fa)) (q (ReplayFast.packedGroup 6 0x13e252804f20d1059600281258c4604920b1c3b90c4208040af870f0bde445a087c527057503be002800905fe4602073c4a122fd02461538e58811f001400482590191020e0028046810310941d4407386ee0dc40944039807201cc04085270c26148c36886cd0ec614940e99227056901ce04180911b0a020c14380730132023c01c818b0c22183415d810f01ae039c67a80ea81af0754184409181060a1c039809902ca0204047818b03aa183424f82bb03ba043c0488acb061203aa048d04507f60db2041c28700e6026404181650122023c01c818b03aa1844306872101ae0aec2e6851904c226444b989d113b21f6c4ef8929090a0ebc0cf40d781de0ff414385ef01ae01cc04c86110c1a1a343c181d50fbe023c0c2903105ba0034003925c81df18340b2864480e7059401c818b0c1a09ac039409b8c1a337a039c08f0072001c00580730136035c2e6810f01de03241b5829e81df0754130833281af020c0b28091011e062c30682bb01de001c005860d01ae0bfc32240d78c22002c20e800703aa183413089ab13a2273c4ec865d0e960cc204dc18b0136368415d409b80e6020c040808f0072062c003800b0c2217bc2d685c30b9a0774087837d1582464c3528973019227444ef839904d20a441b3831b121e051c24381a9102644fc06b806b0ec20672039c08f0072062c00381d50016184430680730136127c15d8c630b9a043c16680e715820dac0b18285066e097204dc07302ca00e40c586110c1a146407782ba80e7059404780390316001c00586110c1a026c19b80730a32056432240738016023c003809b0192096c0c5833700e6199401c8721094e19f415d85ad0b86043c1be831b0562051c0ca8386813700e40c581d50c22183404d82bb021e1464073830986d6231204dc0910c22002c20e860d0d421a34348878305da024c0ce40838072062c308860d04860a1c04180e718ce1a42041c00b011e090c00382870192026c0b2803903160c2415d85cd03ba0df41da808306671f6c737408386fa077400586a507322c8c0418332876b0204005808f0486001c064861303a611441da823f0fb642e41d38639056a1b42228c60d07760db63628646861305943068b35093e03ba143c1650072062c306826b8646172c38e419d83a639547348e6d1862379a04dc24302ca023c01c818b0c22183404d80e70576061419183ec830b18443068691094e03aa073c5cb0b9a1a5a04dc2b710b20594048808f0316002c07382bb030a126c24a8093013609ac71441858486183407584a513e1039e91d82b710b2090c048808f0072172c087828703e208242468dc101ce25c405089b681cf03ac1358e2903b20d34073869482cb0244047803909be062c003800b0c2218340c2819d048605942f785cb0b8617340648ac121e21f6c11f80eb051a03d402783d71f863f547db8445148626dc32e8c9e82cb06741218185011e00e40c5800b0c220aec0288165158214e418480df063318647364309801a002c54980810072137c42c82b71f9a447400c807f1c510ade42c822983a63cf20b2c18b057600e40b2822884ef08bc73642298452023c0ce824303160aec0288091030a00e4005827707ba056424e80eb0126037c18482b70cd626dc665807114590c267458e85186238a213bc039010208a4306800707ae1a641dd90f702be2bfa11fc0df046318647454229811e06740c582bb030a00e41148231047e18f41dc423f848601440c589870fd2001c3068a4301421d2c11f423184860144003860d1a62127c24e84a10612290a114c08103160aec01c800d000e002c308860d15262b04114849f0d0a0c62114c18b001618443f4841c833b020401c818b001a002c3088229033a2a4c5608569057609dc11889d884ef062c15d869906da2744191845304ed0db634c818b0576001c00586110c1a10ec20e8319893a0f5c13bc15f0a110676047822912e602444d5818500721c8418c85ef0b5a172c2e689d113be0d9c87889d90fb609dc242819c8633024411489ab030a023c0c580070c1a0aec0288319094a1284253849b139e27644e883d70cba0cc611f83312032111c8064331889a1114811431980a2001c3068b351a6212744e8830981d60f5c11fce671cde110c7344229830a08140408091011e00e426f818b0c26001c0ea800b0c22074c306826105020a2412f8395072e0de41b58ca1021e1d3c15d82ff11e2038c060843b215632e4342864101261aec180819900ea08a456c923a830b00e40c584fb030908a60e98cff183237f20c2c1850cca023c01c818b000e002c308860d0e421a5c34682810c7632cc15d85ad0b86043c1be82cd0b120dac18d82b101320cdc0a3822906122ac4044823e830b023c01c818b001a001c2e687830ef631ac15d81851a4a34841894185831600e42e682bb19a6062c01c85cd05760596191910281030c640b2836d030a020404780390c22183419886970b9615ca0b2c36d030a0204047816506320cc4166857286330db40c28081011e00e40c585cd0f061dec2a64165830a0a041b68081011e00e40c58165220a0c6422885cd0f0615362ac82ba88a306140c5816506da0204047845086330db40c280810ef60cc418c819505ee15320b2c36d01020e7c1be81650ef616c2228c33108a215ca0b2c39502c9) (q (ReplayFast.packedGroup 6 0xeec1de85251a59041641188850316222c756813713de04140848965220a0e841cf834b21d626f40ec89a2821300e408c81d50202250c08e921510be0c0c7768209134504164f7861314961b44369810502122a7c5a2892a826f00e408c8a131046062c0e9813707760ef45258525093a0aec2e68a650e4a298c5a2830112ca2a040818942826f1acc01c818b000e183426c92170d9223544a18a6114c604e409b872514ca2d2c2e68a0105760d542298aed0dae1c2442382ca855b20ac41180390316184c00681d30066133c26b80b910c220d41568eac90c300e40c5800d000e15f42e485c30c1521765f688349057208c01c8119106a21747d18861110a20ac50948858aa2155c787482b905620d442e8fa310c2208c4428a411f4a355401c860d14aa46ac3b983c107f6288a445c82303a602e45f689ef110b15442ab8efe90c3208c01c818b001a074c3e78ead01720ab61568bed13de1c9c3b289f4855b208c01c81191426278c2ab82ad1e21217641a8039031600342bf857d0b86496c55d485b83a602e401c81190ee61b544f1483583a63cca1d7c6110c1a1a5c1d7482b83a63ccc00d8eac8b47184c0068007156613bc2d1812a9053186480348238072401c01c81d30c323d4240bcfa71ab63c02405ceb300363ce2402c0b71007108c26284072152444a13fc1b10575097e13f8cd704bd1fe626c906c8fe30184300454581fa47ec5d44489891215123f7c31105310ede1f983b68fd3125c3a145df88ae177a3f3c5e9207d1f7e734824b1f091f0e7c3824b1cd51e7e25380c28d1317ac2f684dc88ab193420e841f08aa15322f1c03915890b5e26987390bc60b5c59283d28c171a2409943458b423382186c60b061a0d143664793804a300a3c1c0b1231d1e06267854c8ef71ad43b4834903d91dce7d08b931df50d161a48768847b2e3c1a2823c8ed717546bc476389ae1aac25d40bb816602ec02a4761a0fe1d321a8cd49047602e41a8475d803e0162382c5230e090f9627a84ed0e7e1d741f283b88ebb13d4276873f0e720ef21e8c061015a1d7400783d122e91d7621880610c22062c20e875b864645d23a9c2bb0e9f134c21b46ed87ca0eea055c64f224e1bb4055474d8c460fa42ac47478e7e134c62e8c8107711d165b390c9154a43da39fc42f0fcd10662e185cb0831054603281508e7b449c2cd876e815700b423180ab08560f5427882ba8e6f0fd41dc439d8d620aec1ce84f909850fbe311920707de0f6239acedb0e3b18647804719802e00640088d828e0f1e3c12e86968a9b158c2a642779bce09dc72a43ef87de0aea230c3e907761934230873c8de70acc15846e387d209aa07fc0cd01fd1afe17984268d770eec5e883b88b1316246098f0f0aa22dc235bc06507460684234859b08fa10540dd857a8d2b139c45b468595aa14ac15d46638876090c23e465d89ce131c82745f189ce2b222eed25b0f9e137c5b745db807217fa2ecc52918c511fe2878860882b0094064404b8096210a045c08b20a50f362df81a6846b018c06440ef85ee11fa056c005001210c4836917501de02b440b83cd046a0f94231845f190a0aea077c0051126182420a888a80771824004854b007645d421891bf0bd2334201dc1650bb600ec2f884c51d32131c2ee83fb0012152c1de842f07ee0aec310861f07ba182432e8db1002646242ec843b1cb606ec077465d8012139c564865d188a35aa32ec0171615177670685dd1eb6188431a83fb061a3d746d3829d1e32415c8af8f448be300ec1ee85db02ca17c474e86210cb63a9a2f8c1651e6a00ec1ee85db0be2196e2738c648be3176c30480090c42386400b87b92312224491045d99c323de400b810d889a462201dc5db186605941dd84c50be2196c01d8e0d0bba187c3108f591eba3a7400b8e4b05923d1201dc65d0bb2187c00286210c4a38647988f790b0a005c0be8cbf049611343f59189021a20840fa8135040a00ec02c8db08bb3139c09e85d9089a187c70a465d8cba1884753465d89ce04f4226861f1d49196e72b8de30c42396c27385d91c8117c60b28f35077613142f886210bb600242a58c330c123a6470484c50012005c3dc87b111221fac68484b120ba14e415584211efa119c53f45f18bb605943108f451e9e139c74d85d91c1517a6004906d22ea46fc2f0cad50a56177e23382ba8bbb189479345db81f63ce22ecc017209d044e00981128b6310c41d140c78606031a2c4c5892006155c7fa45898aa615547fe4585802e1ec22b9c55316ed156e323911b0c81156688b86408a9b156c15d44498e1e0c3c37d8375089114662e985a28a1b00b492f813289f7166c411857c891b381470f83111c5d0606415818088ff0a040fd822a87d70b6c5ec4115a3560fac08a44538cf21d2a228c6ad16c10e3e0e3838e876b14342c2432f865e227a1d7c26708fd0ea61b38c2680ff018403f439385d20e4a1c3c01110690df607c86e286ef17bc3794239898a08e2195c5ef06550c962f0832486db121c542433381fa402a18bc367062d0c3e353830e815700b405543318d623c6a18dc28516f50c2629686ba859b03e45a842878b8a49c2135c46f186d09a62cd8684841b14ac69942018c4a342a022c04519f90776104820c833f1c3c35386cd069223620cec6fb0b9a1bda0c2c0f90255) (ReplayFast.packedGroup 6 0xe40c5800d000e168c0a5857d08aa171c15783138af204ca157c14b031600e42be85c708aa15fc006800b0232001c2d18213141a184430689cb0d2e312c05080df0c36496c748414b801a002c01c8119000e168c1098a0d0206062c50986b50a52052c2e682bb055e272c05083130f1a1b9c1e68403249a282a1e6c1d50fbe3a12189c18b0a52334c15d42af8b9a00e48188e1706f21b9c189820e829700e408c8a13141a003400580070b46084c2df81d514360abc1b38261206215e433289f90612240440a814a861300e408c8a1300de184c00681d50eee426439186d705921b6c50c8d07142e0c24260414b83aa40541b380390232062c1e6814b09a11ad601c8119001a184c26185ab848a284a2d1c03902320f0c5098103048a1666309800d023a130a081c03902320034003800b0c22183408185a30b5601cc34b8599141a084c62583c314263f847e185571e050f0e01c818b0b9215f2039c00d000e0754308860d04c201cc1e145998b56040c308860d0b321a5c1aa45ab8072003400390930256167e5a581288b3301bc01c923b0b3e0c447e48e7519f216622d1c10300de00e400680070c2218340cd812b025211545a585790d2e0abc1aa859d0622167e77e8e4d10b216622ced23b00723c2467c814f13ad166622389d08af30754308860d04c240548188ac70d190abe01c8119141a184430689cb0d2e312c15744d1a20a256222ac03903162dfa205c3111c990d5603780391e060c447f04245807208342d58f08841b2a9c01c8894820700e40c5800d000e002c3088421020615ec59085c90255040e308800b084210742b181030e7d041630c8dd28207184400584210ac6168a06acc7513f902ee081895880df00e40c5800b0c221834082835501aa090c0378245017610743488697093e171c15d85a30af502ee06a806f048a0d5408280390316002c2e282870af6168c22a406f81aa090c1aa81050072062c309800d027215ec10685df1566074c3848355031600e406a8243027215ec082820d0bbe003430984bf09a202e42cc82870232001c005840b017602cc3f8819300de282c50485a9122a278c3ee895880df062c38483550072035412181390af6041410685df050e1fc40c981d3001a184c25f84d10172217424689e712aa01bc488440b8e120702106c709001a184c1aa818b0072035412181390af612fc082861110820464003800b083a030c205820d094228245068a1105760f04268885a8273001c00587d281ab00e41aa80d50316170c2bd84b50af1035601c811901aa272c1aa81050316184c00681390b3a171402d857b16620aea2cec03902320354082800b0c2210740e98431047626c47998fa7045e387a0f1c23b136104e601c811901aa272c1aa81050316184c006800b0c22183409c85c7178e2b9c33e857b083a12fc1068640827300e408c80d51422184c30686f514a63eb206ac355020a184c00586110c1a167c38480d5083a102c2e481e302721bd462f413980160414308841d081617bc1aa88230072062c0ea81950db218e409c859d0ed21a1c387839505ba1ad209cc0070c1a0f6c01c8119026e00e43b9882b0e4a04e452d482b94ba0f0451546d986aa002c0828611083a102c2e4860d0d1a0a7c1b883848d6b06541aa818b001a074c18083090f960e2c75641e38072035400581050c2210742cf88351046074c4ef86d90e4a277435a83011356078c4e340d58e12167c1aa88230072062c309800d0b8a15ec25f80d513be1c944ee86d90d8a167236cc70913aa167c309860d0dea1b647d640d580720d5408285c5001a184c0c5857b097e166402d82bb156614b4003860d0c82191c33f828901aa0152384c18b06aa170c30980390af60034342459f86aa00e40c58613001a171c2bd859f0d0b12d4019459f86aa062c01c85c70af60414309800d0016184425f840b083a0ee42ccc00b0c22125c342440b8072001c3068355031615ec0068613097e16643b98835020a074c205820d0e122a1c2cf8817091a08ec1178c968e1300e4003860d06aa003430984bf0b321dcc0e984d101722174912459f8072074c5438817091a08ec908445393a227541e089cc86ab041441180390232002c308841f0606114c2cf83551056284c52a88351f4a139c7d6870910c300e430981d30c1a299437a872514c61ad418089bd03c627ba384c039020a114c308800b0842062c00680070c1a2b0c2e888470e1204ac33d82118a6a0842415c105060620aa423c37b212611a4695482b90463be42aa8fa48e13114c08286110016108401c86130c1a1e3483f8b828b3f184400584210072062c309800d000e075430688412376117c1ec824504c2326c4eb89cb17061ca43c689de88a718440c5800b020a108419185cb240a0eca1aac1050606208c01c81191e161dcc7f5855514250c0e309800d001618447b984c28597277c4eb87291395076601c818b0b8a15f2082c1050072062c309800d03b22c942e583230afa1304156c5230b3d076601c81190afe208c7d18885142620d430c8816827300e408c8a1914520f043b94137941a29243928a46820b3e8c4158db7104600e408c818b000e1834156857f110a20d45098a41020a29541ed8773088a0f0451183f307ee0aec09b89850376399209bc00d000e066c30541098316)))) (q (q (ReplayFast.packedGroup 6 0x1c601c811900e2173450d85cf0b9602ec4e5829f073217bc50681370cce1a9450a41378072046405d89cb00e2172c2e7829f06e227e41cb85cd14360034005800704260d9c2e185ed0c22062c56085ad00b602641848901102a0c5a038c039023202ec4e5805b031618340e282bb00e2129c25280e305121912038c039023201c450680bb13962b9c50d805b01320034003800b018224540dc82f1023a1ef44cb85a901a3285401a86670f2901c60c581c5057600e408c80bb13962b9c50d805b01320034003800b0936126424a873b122a2854109807101a21f6489d831680e3282c0ea81d300e2097c4d840bb80b6026401c811903160034003800b0c22090c09b8b4b024e286c0648051017e084c0c083230b96142c29485230a4e16a45078a1705e6065c1ca8c8909de0c5c239857b1022107c3f98191017604ea0cbc52703160c8c30684f3184a191a09bc24300b600e408c8137127214a408e81818316001c00580c900a2172c15d4137807204644fc824300b601bc0c5800d000e04d40948cd50372339c0e282bb026e06042be82c91426060c27f82448307060c7e341818072046450d824300b6062c0ea81370afa284c7788c4b0cd2283424c8a14826f001c005861102a2115c25080c2820701bc01c8eff06223f4a04fc48f0f6501b6309860d0e261bea02dc05b00da0034003809f00da03960c583231655027e28c812a80b7016c03685d3031619e4116405b813e01b4072805b1c9a19e401c8f09247604640c5800b0c22052c1678ac305761194781824b0595016e072806d03160754306826100b619fc23282110575039601c811900da07640818a13026e027c726824501ca027424d8196820704dc036809f020648ec03681d9007202740c0877308d60d5472682450496275a0c0c06d013a07341ee8180839b01b421d83c510ca3bf412281cc830300e4036809d1dfe17442e581d90876074c1dc83bb098a04f42738efd1db63c2412288610305052612289d6826f01b421d803903aa183412182610cfe04dc0a48773247606040cb85cb070a0b042a79187174d060633c806c829311ac22c8196826f0754130866500da19fc01c8bc7202a076408c818b001a001c00582131426286c50a81c30b6a0d9c1068587091605240f1891503021c8c09b420d8072046403681d91426282c24a8197013a09120f1c039178e286c0ea82610cca40c480a849b0df20f3c0cb8a0913f2172c23f8a10829300e40c58659026f1da450c41038cf2065a050c2870771027e037806d007204640c581030292076404f820d14260c4433c81970ba6217c4b29107026e02820cbc18b000e183415d84750a5214cc1ec4149820601bc036818b0292052c0cb831103c608b616782ba83c700e473a806d03aa174c232826106aa21642ce8972832f01b40818149029648ec01c81190316075450982cf0576119413089cb032e155467c8fe0832f07543e18fcc8297171411641498072062c00586110bde15ec902410380da062c309800d1566027427140a193c625d40a789ee813f01bc01c811903a62f847a18f370aae284a04ec613001a3462036c06f0072062c0e9809d00da040c0508be10622027c1e1897f0292257c88389e9026f0a9c75e40a1820602840368039026e15fc1228a40826f00e478481d31db601bc08c8613001a31540a589e911aa04dc27c922a82970a9c74b4103813a00e4081877300da01bc0a58e4d088a3bf20a5c03906223f242228e7482070284003860d0a060f6a050c06d013a040c03780390316001c30680a1032e0c447e48e75088a111c0a58b92832f0284036809d020600e40c580070c1a393477e8445088e1dcc0a5c355118e1d5415d40a1831600e4036857d148209140c5803900da15f404f8a41013a01bc309800d0982130c7848039001a001c00587290e4e29245238b4b11aa2bec14989e8813f2904036809d0206053c122859912fd01b604e810300de00e4005861103a61074210806d013e08b4216823b091a205c4db822f17c22a3a04fc06d0c22002c210809d00de00e430685c70b92170c1c285790d2e27441aa8859081639d2036c6110016108420e809d020600e4309800703aa183403685d9045a0f6c2e385c90ee60e1417c85790d2e0d543ed809f0c721bd416e83992171027e415866d08a501b6308800b0842107404e80390316001c0ea81d30c1a17bc216849f094212742bd823b091a0f5c3b9809f04c2405434681971c2e13fc35e8c9300da1a0a04fc09f03a608ec04e86110c1a1a444d58355089a09da04fc1d304760274308860d04861a441aa844d0cd609dc4df409d820600e408c800b0c22074c506814b083a108404e89cb055e0284116842d013e078a050c0390232040c506814b0016184420e8421013a272c1578a11000e18341ed800d0ac6171c2e48a1b0d2e312c10980a11cfe3a242738aa8845b00e40c58613001a15ec55982ba813f08b4003860d07b6002c308841d03a610b4250849d013e1af2157c1d30bb210b4250823b122a26c404fc09f04ed0276308800b0296108420e80390232283408181d503a61834130901510aa26c404e868d055e127c2ec409d801a002c01c8119000e2144109818b0c26074c2e383790af60bb45598915150e027413b42af801a002c00386110296108442883128297) (ReplayFast.packedGroup 6 0x16a40e28511006a01b43c286d70cca016c04c80390232062c1bf82bb013e28340e38a0915fa15ec35b85aa838f16dc1e08391113613aa04fc1c70f3600d436b806d0cca016c01c811908d219ec05981d9142a24545098493013e0ed4504852b141d064601c8119006a052c50d86e9142e2d2c508851100b601b400680070016064409581e3019202fc33d83e10c0d078e01a86d700da199402d80390232001c005868b0cfa28340608a1507c212144cb860317950646006800b007204640038213006a052c50d86e9142e1e6c5a58a110dae01b4332805b013201bc16f82f905ea16a44f1819106c6272c0e2c68b0cfa283450a84850f6506462dd81c30356204489d87f310a60a943e0414b806a1b5c036866500b6026401c81190c260034003800b0c1a1db409186f5024e084c2e0814a824701b402d803902320b0401a86d70cca0264006800700161bac50885b9024606ec109814b86ce30a2091c76d00da016c01c818b0c26003400586110c1a048c26184bf0afa14b42ef841d0a9a127c346412380b601b4600803902322844069876d0316001c0ea800b0c2218342bd8a130342179c68381f9103e415c09182bb08ba162c3818a0d09460f045044123806a01bc01c81190a5a1c4450784ad10960a52069c76d006a1b5c036866500b600e408c818b0c221834121836506fe1a5c234847103b20aec50985b3213223f486e871300720464036805b031611c415d80350dae184c00680070016183450b86f50a520f2c2d4403580da016c03780390232062c309800d0c22074c30680350d96286c09189cb19820dfc34b8365057611a4059850b03b2245450981c904de052c4fc8127104e284459282df032a0bd47708a1714a6034c4f1414b8072046401a86cb143601b4306861102461a5c02d846903b2284c2d989cb031633041bf82bb0a160d94347866500de48ec16482c303e242644cb88fd0c7643743858a16824700e408c803500b602f450680b1122a121c04c800d000e002c091870d104e0e242d48195132e285c13c84c8824700e408c803500b602f450686cb143601b433280990316003400389f90246052c15d880d14120714508877923360e420a5c039023200d43658a1b06c2016c05e8a0d0162245424381c90b7a01b4308860d0d1a1e5c33280990016128c24f8a09083a282c1e18a130b0e132c23f851d1422047449c4123806a047e0dd805a806b00e408c80351436047c70b85cd18bd047e01c8119006a286c006800b000e084c036805b0316272c06480bf00a211a4238867b0e860764838878f142a142c5098397073209c42da8071807204644fc89cb06c601b4332805b013201bc00680070016074c0d5881110261fcc418824f058607c44cb83e121da2fbc2d44035801a002c01c8119000e01b402d818b0eda01c401a80c900a211c415d811f142204ac29a8a52823f062c036805b08e2034619183b2806b003400580390232001c109805b0132075403880d113f20c5c40887f3102a0d9c3cb81c300da074c1b88c5f04aa0b74612811f073e065417a89970b52285c4f1851f0d7e0e4c09180351362256448a8087046d0346006800b00720464003821306ce17043b6806d0cca016c04c818b0c22183436f86db062e284450b88150a4e06544808181066e162c05a82bb0b8647d41844071801a002c01c8119000e084c1b385c100da199402d8099185101b602d800d000e01c403680d1017604ca068c039023203440a5878d143601c4508819114a61b7c0ca882713f10646068803902961e340368119141a016c0dc8fdf1436312c33387bd1429052e02d81bb00e201b40a5838481a301b4038805b0c26001c005860d01a2052c37f85d50f120a7c064414b80b606ec05d40d18dae00e408c806d141a01c402d80990c260034003800b0c1a036450d86ff0dea02ec1b9811b0b52052c3c18c1b0f7a24540688996829700e408c805b00da036450d8071142228342db80990316001c00589cb0186312c1b2909911fe221c1c88a09094a14c415d40d98072001c005879115ce31f2036c07100b600e40c586130c1a03640a586ff178e1744695837b00a201b415d414b807204640388a1101b227e40e68a1b0dbe06440a5805b0316078c2ef818283c701c400680070a6a04ba0e6c5d10f19064601c835306c234ac50d414b8072046406c8a17029624e40388a1113f21b74173851100b601bc0c5800d000e04cc05e80b3139624540e48191030609bc06985df13c6065e2978a808323074c7a040d38f360aa415180d2829701c40068007026f04d409740d9807204640388a1100b601bc006800703aa002c0e98137017a02cc1b989cb122a34ac08d826f143616a43cb836501b20b74612819505ea265c0298a1714a6278c01a83b1054636c206cc039023201c450880070016003409b811b0b52144c02d80bd13960dcc6958a1b06ca16e4059891504de174c04c818b0c26183436b8b8319362824248803701b21f641c790d1112e1dd427484ab0a7a15ec509413780720464038805b0316184c00680070c1a04dc09d8b83025614d42ef81d9164a16aa09dc00d000e0754672413780720464038800d0016001c02d86130c1a0e5c1b88051017e04ac0a583e10986284c09b85330a6a191a09bc05b0316177c12240bb800e002c0648371053d)) (q (ReplayFast.packedGroup 6 0xe402d83b9050e027404fc5d108ce0914532409d877212541dd860d000e0f6401c818b001a074c15d847314fe14bc05c814b0256211c4fb406d8072062c309800d013a01b401c805b03160282029c05b0072062c0918053013e02862ef830315fa028204fc0390246014c04e818b0c260034036c1d9164a130419182ac80a7048c022803500b600e4006861100da1dcc42081d900a501b6091804500b6030c022812300da027c02d80390316184c306857b14be09142ef813114d634ac3c6837507560eea098c0350072062c3948f09029a259c8ba81928247011401a805b000e002c308860d01921a44521811f06aa036451f409f87ba011401a810300b601bc01c818b0c26183421d8323078a295c43284e7116a01b404f83111fce2e0c64d80c38272119c029409f806a0d540c583230876011402d80390c2618347838f091706326c33781390e52297a036c05b0072062c23884690af6014e1228a5e808b00d402d80390316184c003800b0c22074c306806d008a027c15d8053019206e409183db0ee6030c34b88f7023604c429b8a7f017248940a5c03500de00e40e98b5f02872f8476d413180b6027c0c5806d18b5030e02980070c1a048c005805b018603240c5806d013e0aec022861301b21bd4098800d000e0e24097814307c1048e005805b000e014c0618291006a03240dc818b00da027c15d804500de00e4308860d0a4a148c27981270d961a5c1aa88d30c8e0a4c06882fd0562034e1a4827481a30cf44fb405381a6062c02d806d013e0aec0228039037230d4068846908de048c01a80390ee6016c059843b0c26003430686f5164a040c0d1923b006a01bc01c818b0c260034003889d025e0b044138389073e0bd4029814b100e0f742958ba7078a1b443fe835710ce21ac882876720ae1eec1c5848104720a5c0fb832903b9052e01a806f007232bc6cd8d9f08ee3672068c05b00da027c02280d1029506061c487fa829718340c582bb034600e4309860d17060034003812f104e0e9c35240d180b6062c036809f01a1048e292858281a7016c0368045013e001c00580c9017e034c0c580d081a700e4309860d01a619ec5c1878c81a7183430986f503160aec0068007070a04ec1cb812b0a6602c61f08646813f011402d806d0072062c309800d000e002c30685ed023e032405f818108e22e0c1c2813b072e04ac1f08647009a350a022c05b008a06ec02d882500db001c00584990f3d01463898898808b00d403683550c76016c04c806f0072062c309800d000e002c06480510c7201c43a181810576177c59281392476040c1c282c1077613140a48357048e01141228a65130a268c2588797062e224489d883f24d20a5a038c00d000e01c2036c05b03160034003800b06fe01b40648471057601c62938535025501b602d837f031618443068cc1101100d602d80390232062c309800d000e002c0368035013e034c3c2878701620dfc15d8071142a19ec06484f311ba23da038c039023200d43068613013e062c03680d30f0a016c058837f05760eac507850b13f2272c1ae86d701320034003800b0c221a64138869108d20764509923b03e2265c091891501660a3410985b5035601c4408819505fa437450b851713c5048e01c8119013e01b402d860d0162184434c869108d2184c01a818b01a61e141bf82bb07560764509879d141e1b5c0e48493076a13cc50840b180de00e408c809f13f201b402d8255006a034c3c387850c26048c47b819505620c9c0e2867d142a1e740d4814b016224540e480990cca078c4cb82e30f4e0b1c91d41e3871a43aa0e2c0390232016c0d480b1122a062c01a806d01a61e14309809f0f0e048c47b800d11ba0aec0a5868b141a28442db867d142a12143328099110e164c1c88334835300e408c806d01a61a2c5068123142216dc01a87850c26027c3c388f713f2199402d809903160034003800b04260d7c0d58813110e0e44504853103230bfc15d41238072046403680d30d16283433e8a15090a1e7401a8785013e27e436b866500b602640c5800d000e002c3738a1705ce048c10980c1038616fc1af8159141218cc28d88d111b6220c89d882d089e06a420085430afa284a091c039023200d406986e7142e01b43458a0d0cfa285424286d70cca0034003800b029604743d985a881a700e408c809f13f200d436b806d0cca016c309800d000e002c308860d14361bfc37b879701a60d840ca89cb04aa096c1588327024602c408e80bd122a16a4506868d213618ec4cb889d05ca240c13c8c04824700e408c8a1b01a6272c04f8613006a183437b86ff0a4e27e41b086d700da199402d809903160034003800b04260cdc2e080b52132283448088151cc1027e01a86d700da199402d80990072046400680070016027c1c18123142e06445a581271436084c2e08c28824700d401c81190dd2048c50d4191813e00d403680390232184c30687010dea06445e3867b139609c450a419180720464506803500da183430987010dea1e145088511013e1b5c332805b0132062c00680070016071c5048191029604ac17f853305750646308860d13961a44136863d132d052e036805b0072046433e80b1142a09f448a409f806a1b5c03686650072046400680070016052c50d8b4b0dd2284450b81910236) (q (ReplayFast.packedGroup 6 0xe421940dd806a00e4006800b02e205e41a7831c81b7062c01c83950ed1034e01a81b10072003400381d50016034a06cc18b00721da2069c31d05ba05e42e18132816b01141a68229054e3ada048c0911c9101d60228035001618448ed4051831600e4028876880df011401a8007001606d4060405180a200d40c5800d00160d3c1a1816f02ee172439840518072062c3b240458072062c06c80d300a219e415d8765008a003400381d50a4e1c4438d405180ea0364069806f016a01140ca80350316003400381d30476014406c800b092a30e203ac07501b2034c03780b5008a065401a818b001a001c028c2bb0a4e01440c2407581b200d424c84950936442403a806d1c4d036606d800700de02d40c580d90b96011429382bb0936015424c87be81b7001c03780b5031603642e580450a4e0aec24d8055092a1264005860d033206fc04940d980de02d40228195006a062c0068007001618440c2812f0362056c41380d9240a358a06cc045032a01bc05a8035000e0614006812f104e1ba40d882cd0c1a0f6423a826709321c0a037c04503160c8c0378c9a816b2cac02285350316440c15d806f80de02d41a080d3806a003400581b10b8a05c205ac0350072003400381b100de04cc1b4831c813f08e404f89ea81670bdc474404581662cac05a80450bda17f405980350c260034003860d07b2034c1668185025e11ec33d86f50301034e02280b3117902d60598d58808b1834059818b006a02d40d88044816b02cc0c580b500a601bc06d82ba816b02cc0c5860d016a01bc02240b58166062c30680b50b960112061c39907420c7205ac0390316184c00680070c1a04cc19686f517060c943a140b3806a062c309800d000e1834191849707ee1d0c15d86f5036209ec03740a181a60ad204fc239169e1ae4527409d8c261b4404dc1d31d723eac1538f3e80e327b44f189eb138e20644fb89f504720d5c2c7832e80df00d4006800b0b8a174c0bc406d83b6494202dc3f102f100de4e68933006e243a029c039072e0e7c18e4045a4a60aea01ac04500b6014c05e843b048648ec01a803903160034003806d07ba0c8c099812b058214cc5d3846d0ee501b602d804500a602d421d80a1048648ec01a8039000e32243b9806f09be2b64102820900ae01b2037c06f00b6011402980b5017a00e45e3818b0c260034003800b0c1a04cc0958c5f0dea14d415d83371836026a037c05b00a6011405e800d000e183423885cb02660dc460d831b0c89014e02281d50c1a014c038806f06e202742828c250b2a0b7204ec045000e002c02d805303760304141806f01760dc401a80390c1a01c41eb8773014248ec08c818b001a04ac62f82f90f0a0f841588cab041201b418780dd0eca064c1a8406f806a00e4003807100a616b40508045048648ec02d809900de00340058611037604cc26f85050b9a13e42e18103164202740c182c903f225dc5038a011042207c1ac81ab0e52053c4479057101e3c7c2578297110214ec28a82a9054e133204ed23b006a01bc01c897b1456288c4fd8729029e0b247914071814248ec038820907f601b2038c0a1008a090c91d803500de00e404e831100e23af204ec0a1008a090c91d8e9700e3006c0b4406d806a01bc01c806c80a7011402d805304b6090c91d803500de00e40c5800703a601c4102809d057632cc3aa878f0ee607d44108869013e1ba431f870f0dce03541498c6c813f1a8401c86130c1a0c9432082f707ba46dc47b409d80e2011402d805304b600d40378039001a001c306809d07ae1dcc04f867d0c7602cc612816b01aa0a4c9128197025d02ce309860d09e61bd204fc0390c22183434686410e261e3a04ec0390c2618440e9860d0a6218f41ff85250d1a03bc47b4071831618340388195041e1f82038c05303161834038809d05761a84771409d808a016c12d800d03aa183404e86470a4e1c4c29a82dd14e90276309800d000e1834298880d0a4a181c413867d0de901c6022805b00a6096c0c5800d000e0754005860d0182027415d807105ba13cc389812b0a66191a04ec4a507d901c602280710a4e1c4c62f40718316183404f4053808a016c0c580070016183402982850f7a23ec1cb83710182129c15d8071013a027e323815907090276022800d013d014e0228053053e0e5c003800b00b6030405d800d013a027e14483e11085027602d818b000e002c30686430c8a01c40c8405380b6036401a8355008a0bc4029923b006a01bc01c818b0c1a028410486430c8a14c415d83fd00db32bc6cc4053934a26a4333899c808b00d402d800700161844306804500a60324348811f06aa03643ed4053806a016c01c818b001a18440368053013a15ec4eb8245013e21043b9409f8316016c0368053007202742bd89d7048a177c28580a1006a040c21d8045247601bc04f89d516722b64294852705860824499856d13b5027e30684ad13a614ac2968640813b014c036805b0272119c0a44053806a01b4081843b00a6016c04c803903160d5c138809d0cca11bc23884690ee615ec1268245106620bc8218815117613940d589850166470c490409d806a01b408180530072062c309860d06aa19a4072809f0af6027424b8c9b05762e0c29581cd06b5028601a806f0072074c0a1409f80da016c09c809e813b) (ReplayFast.packedGroup 6 0x14cc15d81b10c1501be3068031031601bc1cc83a1074e034c15d8535249101be01881d503a63b7454f87fa80b3011401a803903aa184430681b1035e1c1a028c04d0c1a0114308818b006214a415d85cd0b86173c01c800d006a002c0bc84fd0d2e014407580df00e61a943ed823080a3062c0188529057601342e185cf001a00d40058179000e0144029817100e603d407983e11a4501460c580310a520aec2e185cf0072003401a800b02f213f4039804d008a014445880ea80a3062c01885290576170c2e7800d006a002c0bc8053028a013406f80591abe003401a818b006214a415d85cf0016170c0bc805302e20d0457880450c1a18442e6803909fa1a5c02680510c261b4c1838ae3013e03447484059831600c4294818e809b00c402280350072062c00680070016013429482bb0b9e170c11a84fd02f1013601880350316003400380590a660aec0da806f009a182a02cc03100a2011401a818b001a001c005805900fa065429a82bb0b5a03640da806f02f208d41f085c718be001c0228035046a021c04c86130c1a1b5c37f80bb079e1994193834700ee1e64044809b00e225ec5158a090e4a0ea203ec0590062011401a818b0c260034005860d00fa1bec37a82f917f606b423e87930b8e05bc1e782bb031a050406d407d808a00d4003800b013a01f40d980c880fb02741b8807c813b00c403e82f9104e04ea03ecb7d006901660188035031601640da822c80b30114306805900a6001c018800b0162030202cc07300a602640188051008a00d40a380390316001c29a82bb0b5a02cc0da863b046a0dac27e829f0cfa33cc18e8665064e0cfc02c832d0dae01dc3cc8089013601c44f2897b1456266403e89b28137011401a8147149225fc4f4899d00fa26da044c035028e260c52e89ed1376268403ec1c3034a0d9c17482731e5d01de0228a471452296c038c50f038d01660c58031001a1f2a018c18b0062026c02c863b00e202cc4044071800e074c0ea8031032a016404d8073045618fc02a80350316003400580710a4e01f407982bb0b9e05c40448c0a80e30164018863f006200d40e083bb00e206c453f40738072030a02cc0310316016415d8713000e0034018818b00b20aec293809b032a0cb40974059813600c40ca809d013600c402280350072062c003807700b208d427e807d030901660188077000e028402c809b00e6011406e80d71596201c075870f1b01037661580a1813601cc01880450072062c0ea853105760fec31c80b301421c3c03b8aaf04c203741a0831d07320dbc07a87db01d63a4206ec031032a026c58b80731d7201c41c540b3808a00d401c80070016184430681b5018208d41b584fd053e171c5d840a1831600c429882bb0136065404ec32d19a9026e00680350016026c0bc818b04fe41fc018409b8062062c07785c9101101f62e1810e80ef06c401a407380621acc03880730062062c34e8cee80e71acc0188195006a062c00386c1030a209c0d88d6280e306540c5800d0a5a01c415d84dd09ee1c7a038c035031614b415d856709b900c604d82c101e2014402280350316184c003800b0c22074c30681b1035a049c15d83db00e20b4c01886cd0a6e02841ee809f00e63ae41c5815b084248ec03b801b210101de75c804500ee01f4153881b13d236046ea84451bb501f60e98f3e80ef3fc47fc86ef1cf901ce018809b031600d407881b10576049c1ff8536806303c404d80350362049c03882d30dae062c15d850b008a014424081d30a5601cc05c807d0d6605ec01880770166151c4a0893d1276252404e892a816712040228a4512d229645138a6d013b16dc2cb8cf080e7026c03886d7031600d407881b10576142c02280070c1a049c1ed81ad06e6014430981d30d9e23bc04e82ed0a9e01544038b4300e5027602280070c1a026c078812707b6014430986cf11de00e41b98035036201c437a879103160aec28581ad0c22074c348809d0eba037456582ef18f2109c5a187f513d2271c488913f06d9027602280070c1a026c078812707b6014430986cf11de01c436b818b006a06c415d850b035a0dcc0a381d301663c34147803100aa03cc035818d00e61b541758c93084e04045c08ca280e7011491289e913e62794179848310dd01c60c5803501e206c415d809b024e06b40288045007218343658389104e01cc02982f5095201c404f809c813703c40288045006a00e40c58613001a001c005861103a606c40d6812f0576148c27984f10d9a1b2c05c8073013e040c0ad8421075e026c7f1410383a6184c36680b9013e0e2c75c408783a60d2c04382d481e300d401c800d000e002c077817102f20d0418e8369025103be0e08ab5117d026e91d81d301720b2404d89e081cb0a9c55c40dd83a602e402280070c1a0f6c4c98cab0da9036e0228035000e03c48bf823481b300d4006800b241502860e980a080a303641a4803901b6039406e80510316184c19c876481bb17542e380dc81cb039408180ef0b9e0422077c0ef01ca00d40c581b1109d040e07780e5006a062c0068007023e06c41f3812e81df039406d8051006a062c08182f701de06c415d852b0ff5047e2e78aac8207184c0ea860d05ba049c37a40ef8072062c309839f05ea1b443b340e58072002c006803501b60394343816e81cb))))) (q (q (q (ReplayFast.packedGroup 6 0x6ba0b5c64f01c6302c82284c5036605ac71281c38d62002a0b5c01902d61ac435481b98c363f3a0b5c64f01c603bc0058fa51fa205ac7e6400b885616842b781b90012002a0d9c1c31c5a139c0d9904e838700643dc88911a12070630c8fd8837f13e43a340ff9b7a082407f41b98ade1f3c68881b10e0906d600c81b3803637e20d8c5cd224906be0d48fde835701146e281a9912221ac8a28cc71a11069616491a281ff389407f8fcc83473e947e88ad31f9d06667d28fd11c8a3f320cbc64f030d064600a86191ae9036e31680da831f06240c78aef08c2064408181958c36370c73881691fb906462908188831f188c0c440ab8c9e1dbc2b4873d08c6449c01480ab0f5e0f520c6c8211811054621881510bd1003600691748317186471b41898c323ed20c1c183030f45d421891bf06420afa0c2ce7702d237220c1c06122ea41b48df86790bc1060630c8fec82ff1864743417b8e8a1d8a0bbc61b203905be20c874682d70b24725416984124084842415b81f6001a0acc0fb0739053e00f800e80e71a9c3878072829b0f7421187aa8297139c88e41498d5603ec5844143804e02ca0a0c02f024904ee013825120b504e613588570c7a3082099cb7921d22e82098c6a70162438c3be873314fe1b32095c029024901661fd8058825314841f4805482472234889411f854e0a5a08ec7b916c5001e00381ca8237001c3b54115800e2f8a087c0070fcd042600388f88207001c8a34101800e4182079c00721bd03c60038c4c81df001c83940ed800e2fe2075c007225903a60038bbc81c7001c86340df800e07ca06ec00717b9036e0038c1081b3001c82040d7800e2eb206ac0072229034e0038bda81a3001c87c40c3800e230a05dc007151102e60038c86816b001c87240b3800e40fa007c007001d02c6003861481430a7485f409f9166393a04ed0451006302a04dc4e720f902468f7883b17924362044c44308ed008e0118114810f1bb41d24037919200da042c1df18b101f626f85fa80ef2e2440e4037a2fa00da03ac1291aba04ba039c62f0dee0674573863680df1c3c353862f005e411c0399143043a140410c806f14fe067a039c02f02ba07fc93991ee80df18bc16882b1161a3472036c0070bfe04fc0b184a305161bf202cc75d02821aea02ac0070c421a9c3878a890fa2191c1cb82f705fa067437b840d217e05fc3c84053a2aa2c4c6639144809b0b2464a4045800e23aa01cc19f056a236201bd039206a0f1c8f281f6806b00b40924031800e1fb2006c3f91211002e358843909ae133c3278ac32249001e0188da1001600340268007008a00c4250860d094a07540e986450c820a340ca822b01c603a413087db17fa00e40c581d31faa01b418086870eca1b141c58eb6800f002c018800707e6061a003c045001a075401a879304c201343ed800b006e001c02980551b81014e1f98030809b00c42f780390f220dec026403783aa003402280350f2609843ed823f008a00340ea80350f2609843ed800b006e0adc028c6191fa900de0ea8261006200d401b890f093a03348848e28801b002c01885ef008a00d401c800d000e0754308860d0d1a1a4470b8379009a06b412e828100a204bc373820e80a300c42f780391876083a026c00b006a00e400680070b3e0612005c0070062014c24e80510942015c022800b009a03040c585ef006a00e400681d3077610ac21a823b1aa615dc25a90f7026602e42a780eb01be09dc57189ac80a7014439b803080a301340188035001a002c029842b086a01446a94053809a00c42fe8045006a00340058611083a01440bc80530289014601880510bde00e40c58613001a1a142bb4051801a013400380310bfa182a026c0310bfa013402883a702890146022860d023a00d40d7811b035a00c42f780390c26075412e80510dfe334c3c84051806a06b408d811d009a07540e98edd035e097401c86cb00b248ec028806f1fbe01cc8ff82b705923704104899480e7277c65489c880df0114003860d07b600c400586110fb6234c42c84a3093e277c4e889d508a6107422386df2025014602280070c1a0f6c018800b0c2201443ed88d3093e10741d782c91ce501460e98d7f1d26396473d820905922652026c045000e183408e83db006a06bc08d81ad0062184c0ea804d0dfe014412e805900de1a8c0c483fd0fb61914102923b00e639fc73d82c901a901ce02280070c1a0f6c0e980731eb23b2c6e68fee80e7011406a8453059247fa037c04500623f7c3ed849f1815014601880ed000e089c588404d808a183401885ef0072184c0ea861111ee1e440c4869104ba0a041fa8084806300d40c5800d00620144037804d2322050413f404d808a18343088073009a15e434b807707322134018811b00ee0be403781d3072a0ad4022804d00e615e4003860d00a20f6c0c58141057601d41d786110d2e02d40268045000e183402883db0c2201cc2bc8697031601bc0188141057601d406f83af0582074c04882631c9101de30680510c2601cc0ea803105f20b7437a8045031601bc0a082bb006a046c2eb856700ee1c3c3444077a08a01ba039c03105f201bc01a818b001a002c0a0811b0576171c0bc817100e60af2037c06f00a200c43fb81450c1a00c429a8533249101be028800d006200d40c5800700de) (ReplayFast.packedGroup 6 0x29e36b80a70f6a473c410883d09be45ac07f40a7814e39140e48fbe814f0b2440f9057052e0a9c758409783aa059c22286ef0f6a473c3d4882109c2139430c87d5012e092c7ec85db1fa9025e62781f90152029c16381a70922025a0eac4e70f6a0b243908821107a233460481f922be41ac372820704920a8c3cb831500be212493441958f4a00ec3da8821107a07540c4852103de07cc09485db032907ce6e281691fbe035c62941d58e420b246d78c091c8a2b4c83581f90546081c1048249062a017c0ea884901ae345c93441c98bc63f0a0d2c64b1f4a1ac4077418581c63eb20bfc6190c363f5a0bbc621034905662118cad2219031630c8ec8807700ec07d80c48197110c08e8b69231101e6221907480d3137c617403b80f201a400a80cb007605640624069819600ec0628147001601e40ac801b00d235da0acc6b1206605645ce84d7038615220acc5e31d2639240e48e7a80f3002c01d807881970314005803b010e399a01dc0cb0076005400d8159018a002c6c6861b0bba364a065c00b018a056401d801b002a021c6c5403b82b203140058177030a032c2f186b102fe00ec0b48be5008906160628177019606120edc61b1d71061606281590bc6002c7fb800b02d2372a0bbc159018a002c0c281f5010e178c3dc81db10f61ac40f984ff02ed076e3d490351c8a076a0fac08703e905fe1068ddd02d205fa106c7a9206a1b5c722817e83eb37440b4861b201e035c8084185818a002c0c280878c461ac421483e9010e135c267809105ae127c8654185818a05642f1818483e7375c0b4901e830b06147f741778986496c29c8ce902ed02163d490350592021460441db8592316415385e31d9505fe81381c91da50566062800b028e01a63588c0b0bf21f140a78159086a01a2065c44502650316062817f018a032c00a8d7b018a032c005801b03ba391a0d2c70f061e2b3437b40c581960314405409f9fa23f34310809e818b032c0d281db0aa6111483780c5003607cc2ed8eba83e7006c75b41e38bb637120efc0150075076e00580cb00363ac20d2c1a503b606940658105802a04140eecc0b0d0241120edd0cb0d0202da0d2c0cb002a002c0d241d59f6e14846e040c5818a21cc81a81e1235906967d885211b75032e0d2817f0196002c0d28c07039b1ee40e2c86b10f62eca0e1c64b01dd06fe31091d4834b032c0df800b00f21ee443d8891034a41d4221861b0c32232c7468e8b09be1d5a0d2c0790aa6052c0d241bf8016032c0b381b38aa62dca0ccc44d013f092c04f41678c323f02065c0cb033205fa065c00b03323ecc7df87b50196208441e8fcd0bb603fa065c7a90faa092c22381691756029c6de82050196059a0ccc00b006a12e47d840798c323a0a01dc6191bb100362128abe801701e4005840901ba003401d416f8d6215bc32780090ebe0664210400b801a01e4358856f0c9e073426184c10a46002c0b7410f889a2de203cc00d00f23ce206dcda50e7d003603c800d0aea2d545cd80db02d500360068079021e3bfa0ccc1c3085e0eec19184ba821f1ac42b780fb0986130427781be81b703f4453407980f202ae3278182812f0f8c436881080f301e4055809703962d5421d864f16f2139c0718f40815701e404b8b551736125479a846108be1d8439f4097812e3b6c03cc07901a602ac03c809704a6193c071806500321ee430c8ac909ce3c82055c079012e02ac3f14079838a01e406d8b55087600645bc84e70c9e06ca06dc0970e3901e604b810f00f2036c71040799736108c033807901b72e6c06d8b5480f333fc03c819781f2053a03cce6700f236e2087c0351df5036e22f8ad70e7d025e06d810f0332065c06d800d0c9e026c7a086ad012d065e06d800d0c9e47e479a40db832e036a0e3c64f0089036e06d8199801a072a06dc0db0c9e038c006809b1e81036e0cc8197001a071c06d4125800604920e3c1c70a42076206dc00d03b600343da882103aa395472280db1e8107563278e571c8a07520edcf3508c23cf20ecc7191ad6004c6fa4097839a0194704804501da3d046d180970be107560718f5c83a7176c7a041cd807643320e5ce09002e3a620e3ce0d002e3a720ccc00d1e65043e3278147021d03fe0d180d70331003607f864f028e043c07f80610c9e051c006410f80c210c48df8679057e043c0578600801b10c48df8679057e15843f8800d01eb159419d80f4801b193c21882bf0ad201842b0800c831f1ee42f8418d833604b207fc18d01fe193c712856f02f6186c71540ff831e03fc0c680651c3e193c0718e2d0be20b2441f8297054e37e20e2c6191c4d06360c780ff038a0064032864f01c6071c3dc886b031a3e947e881c9854e36ba0e3ceb310c606320e2c0ff031e006432780650f7217c40d9c0e3038106be30c8eb48357193c07141a58c323a3a0c6c56f0d621d7c005910c82d718647e540ff8c9e03fc7328de70032038c3da8e73107a0b2414b82a71c8503fe0c7816b031a03fc6b78e2502d2178c71440ff82d6193c071801901fe1ac47d28dbd1fa208240d240ff82d6193c07780ff0ade05ec0ca418d831e05ac32780e30356387c6b78e2d041240840c641ab831e05ac32780e300321ed43dc8821107a06ac35487a5035e082430c8c091fb106be6e28ad31b8506ae0d580ef02d2)) (q (ReplayFast.packedGroup 6 0x4c25c40a7814e3cf2007c02700c6003a053c0a71e65087e27f909082333d847b140a7814e046407d814f16ce098a08cc1191e6e368c74c81cf8026032a09ec02701a904a616087a0819f00441cd40a79e7204f408c8f371e4a110c09481cf1caa092c06780a71e81073e79b80d303ba1cd2094cf3b1b46046479b8443039e095472a824b019e3d0410f8621117206643388873025109560698eda839f34ec0098e988327064c6d9413d9e76097c09e80211b4504f679c826702323cdc09e8f410c5e110c74c801316f2137c38782db039d04f679b844309ce2e7c09e8735098a2b6c12a426782323cdc3288f43048202247a0423ba3122da4624419380263aa208cc1191e7905f603285df214905ce26c84db14fe177c2b490a482333cec799817302fa10c430b8f3f00fe43248ba906d1e863ce4262802b01723b6c08c83110aaa423c329865f0cc22f9c8da8b9082fb3a6479d8f3302e608ec70486171e7e18948cc8f4302fa3ce4136819318660926188824883273ce40b980211b4646647a18e0903960efc34d826704ba39547a08193048e3b6a136c5fd07ee1c5c2ac4193835a00ac0a2860b0326119c2844267889a0e1c5bc819b09be139c1f58f40832700ac0d6837d06ee3c5c779417d9e86382474c84d705f6099c0f98edb0232064c0be8cbf062220f414d8af30582195c8648abd21722c7212ec2db00e507e67a686171e9505ce79d8f331e4a3cf40058f431d32185c79f826d1e7205cc76d825d17c2155405380550d4e1edc6d183dd07e63824009810d00c210c48368e5518de29fc26f84670426106a0b9cf331e4a3cf40058e991e863cec30b8f3f04da3ce40b98f41014e01541ee81f904ab034c72a41f98d4e113412583c502ee21943b6867282e70b24273825502e6395446688cf10d21eec1e4866303f109b600584d70d5641148368da31c12099c76d8be10f6e14e4622886b2219099e07e85710f9d09861308f7484c7097c79d42618c2e3df212fc6171e7d09767928e991db63d0479c800b09ce3d0c43f888917aa40e42c291451c120f748ba40a78c420fec60580a70ab61c4c35d4255889a092c5c64253889a2cb2128c3dd0219093e00b865c849b005c83e42498aaa1eda123c555029509160c887b4847f45fc3c942379a6a3caa114cb5f02023af2105d11303c31544262910e816f02dc26290cb08461ee4827887b09be101421d8674814308dc6d5408583c20212017c0290a4208a46d580a11c220044667802f0f721ea43d8887b119e40d482b862307d22a2c81b8a9d1ede3a8421d84df059236bc60482a1054a23b437281f9175e082c30e8a82805f00a41148f29005e057421d85211b5602847088011189210947b440a1818600a40508f38846f004c75040a18052148439a81411f0e36f430d8019002a3f3c7e987b90f62155c18888e720ae1cb483587ef0ea202847e84229805205aa106d1a3229e3162034c0690451072631f8236805310a401440918c32377a014c0910dc643cc0488029041a188c09781c902b904be014812e84730c44833423783d6352438a82b8846b05bc6884231803608be1538c5083b3076400980171ae107666c480111bf506460ec8719032108b67ed86171fc907963618dbe83c30b240f081e522463022115c3110aae2d620dfcdaf229e3022094c6550759042e32880b0812343cc311809080ef092c03b8e44812310a40df83e9021604a404890cb07a6127c0e4420d8bea17b427683ee837f024405b81bf0d4208320dfc0910d4206fa114c557172e0c4443b905711ca2a6a113c43b172d086626787468427188422442118d4e2fca085c3e5021504a62fe876080df01bc09440918c460242107c42b0779046e1bd811a841b133c39c42078b4e1dea0b6c61f02d907d62b8854483e710bc1de41d58c5e3bd200cc1d7003103de01580f682a70b0418888e1172d042e214862302a6024427a810a82a70bec0a9410b87d2042c86541c98c4602443a690ab074e1c7a0dfc675219611ac1a280b6834703f42af84d482a7349c0ae84d709ea1bb423c412f88b61d2a082c4ff173a04bc2628b36813f005425c4019813e0062054c01503ba160200cc10502a600640d187b910d621ec09f87b5107a02a42f18bc48347054c00c84b9010d041600c8087003203ec00c8153020a05947d9410582ca041425c413f888645ec5b483c4826303ec7f540ff803612e206cc70f07ba0fcc58584df0261021e07c873480f3018c07f403b837e46d409f40198076034c043801b003201e401d80d90d6200cc26b80070c36380a06cc0150036006406c80071ae5036606c8e00810f068c043800b02ce178c8198050810f068c00580870311069e30c900c834701e40b540a99f9a035c2ed81a280f31cd401d809900f2006400a80a903ba2cf40cac025001d02a603c800b0076005400c801b015101e639a8153032a154c0d387b9029621ec30c80791faa176c30d9028834f00ec1c084df0c0a06220cac0d70e6a054c0ca87b910f6186403c8fd4832b1cd40a987b910f6154c2038423219606220a9c00b02cd03fe00e800e815337fc06c8d8c814f0fec0b1403b8076027e00d81ae812f00540a9403b8632002c01d87350f4a065404b80a7015211148e787a909be45ac7e885db013d02a6005803b0e6a3f1c7df84ff22d5) (q (ReplayFast.packedGroup 6 0x361c273822f1b8a43fc6e34075840601d406381450bda14a47cd41118222050479a41158c9a061a044c55506220222089c4310ae207d43a7875b0ee104460a0818881ef0c442aa887f053604a40ab40b9805602e200ac01b002a362a064c191016d02f68288baf0556131c26f82c1026e0442043c4c70225009e08a8027010e003c0148188810f0a4c0074027801e009c0648021010e01440534087810e003c01380a70b02110c00a8132804f003c07d80bd004e003c58c8aba817b3ccc013c00f01f602f401382590402003c0bf814316ce43dc92d83f301ed02f60438401001e19440138625021205fa059c61b0c3240aa013c00f01f6021c0078029004e02cc6a682c1017a1cd45f0829b1072238c7a18f3b1e7e155c58a40b3814e0a52013c087017a1004007873517c21aac31280b10ca23534160829b107a096410080270166091205ec13d001d021e04380bd0c363d8205ec0bd001e00a430d80a7053d021e04381251ec618648124125801e03ec832411581f6003a043c115010e46640b34115810e466400780291ea6042e05380c98c56045205fc7c50ea5021e04380bf017a059a05fc0871e6e02f610b9064810f1894043800f0d56042a043c625001e1aac0588065004e135c136906d004207cc2ef8079083603243b185cf0e7d01e620883b70a99003e0078165001e148409c81430c6204bc013813b07d205743a690ab0c8a0c1403c81fb017a143203cc631025e07fc5588d1d004e18140928127017d003e03c817d010e3ce4007862b1ca206e2043c08702fb01e4007817d033e18ac7288abb1e65067e03c800f02fa18ac728819f08263cd20cfc00f1a9a0b043158e510bb605fc79f8f4109ce307474c417d80f20a240be81890c3205fc08b8fd51f82067c2218fd9173e35920bec00f051204868cc817e80f3048403c8f390c56003c08081b8824301e404340c18c56040203cc079013f062479a408f834e3d4a03cc08f001e01e4315810102fd01e60479065013e01e439a81670aa618647ea81430042110c713827d1b7d01e603c82a0813f419404781670c323f546398fd8811f029c007862b1e76185c0808f3e80c715a40be400f801e0594031408d854a3daa031c063001e08c40468735018206b404f8feb1fea353476181210036023c21d823a813f003c0318231011a1cd406081ad1a9a0b047e98fbf0622027c14d41ad9f4a3acc7e98fb31f9a3efc15688d7096d03060318f38813f08ac41e819b10f2089c047408d80c6003c10b808782d60752031c06302ca003a034c2a51ef5018e10e800f00c6353416080691f623e847de855122522e4c115829b033620f40478879167501a6031808d043a003c04380691f46008404f8db680d3003c0438d4d058201a42aa8a8d0622139c14d883d10f2223c25884c5077a108c5fa92091f8d01a66a68fc905b606b47f34063811a0624138808d043a009c13a80691f46018c0ef8eac80d301a40ed8021018109d6043800e81cb006c072427184ae023679a800f052235341608f43010e3ccc046918d1519087610e87a5043a062410e800f042e095c1188275001e09c410e427580a2186478082791fb109c630d8619022e067c7eb42578c323f6a118c0f9001d08760078291042f009c12c8d4d08d204845db41db9f623f0c13c8fc6805f00bc7a441d5814e3d520cfc257004e04ec10e819f0561003e01a800e8097186476c400f801e3ecc00790651e6a3ef47578fb11f4215440a18e2100961cd43b98089855a2d5c81d404ba0ca012c0078fb3001e3ef48328fb10aa23abc79a8fa101121cd43b982ad107a200481d81431c41047e30c901a811301e413a400f801e1cd40448f391d663f4c1188fa48113003c83280890e6a009c046920900d318bc08f81d503be3adc75680690d4e076a0efc01b0f6a20f4156861b04ba3eaa0eac5551d623e8c18882a71a0634e41388fc4823f186c12e8fe4811b48240534089811205ac79c4089804241940078735011202340608d4d058207546e28ebb002a1ed441e811f1f5907560608d4d035b139c4658891107e0b040d68a8d0f4906b675e811f1f5d03060608dc51fbe005413d40c18aa6139c5cf8443063e3ada046cfc71f923bf40ef82468113003c0538edb1e823d0c6a684e705822a34799404ba412012a031cfa901123eb2025c25700c6009c0d682a105b607541f58217009614140608473166612542bb8ae9011909d60d69065004e0aa413a814301190ab615387ee8277189409d4271898a09c20bcc2b30da505c60bc82bd02e1039e156857a8193019406480c101ce106a156c0650bde119c8c0427584ea15dc2f6837c811b06b40318bfb011a05c2154c5eb0bea142430542a58cca0a4210fc0fb043d05463e6864f02a205ba151c17507790a863178027035a0b6c1f58af516b50a7e30b8f56852b417c7ab429380523cd2148c035051100be0178f5e851f10dc85e819f0ed10a3674c80131b450a2e031819680fb01f43024289814e3cd211fc23f08f9056626b815921910a1e8568da8850b03ec0ca4283886a2cd2140c621033109fe7b38f7711da386a034c44300d109f60088ba084f7110c69d42798aaa0c445c242779aae131456d42758b8615dc2fa850884e7110c5d24271843a00e20cac065032909a626f8c6484cf1284134879284ab) (ReplayFast.packedGroup 6 0x9240a24003809a034c3d48003021e046483e81571ce5043e7e88e6b01e618840cc8fcc800703e40268fbb021e1a9c10882230e1e1884160829d05661bdc08d800282cb41f40abc6a704221c3c31084df02c9053678080d3023239b2085c1490f721ed4026886b112221ec41e8115021638bc712820b1c45042e0b3810b01a604bc5d98e6b010239d2085c14d1f92042c7e9414d82ae1fbc14e81ed03d6053475d82491fa1055e0ab8efe82cf3ef47d980811f61045608a8fcb1f82034c25c8f0082cb0a743a486fa80b73f4c7d28c511dfd000e55c8c5906160b0402d800322ed05761b8812c82af020477e41559b8203cc6e241539f5a176c7d4414da3ae42fa0a5c23303d1043e710810f1b7105160698efa820b04147da40638bda018a0a1c64f156d05060298efe827b3efc0298fc6827739ac0298e72827339346cc8e0502323bfa097c12f1f7d04de1e383c509be10ec2eb41359f8a185c7e040ef81de3fb2099c29d0fdd042e7178dc702163c22097ce231b76046473441299f5e39d47178dc702330044106803d20f904567da8fdb1f963f04088c0751cd9043e008820c8217004425c4059844a0162083cfe71f7a014c7e941058c2e3ee2040c011010103be30b8ff0819f01940b940cd8d4e084a064c5fd04cd02ce05990b0818f06d40e54027803a2d22010c0270041030e26981f2801f003c01040a181f60412046c6a702ed00fe1558dae805f395405080c3007e3d540468461005d030e01f8f350522031c06b80c308c23cda061c0a108c2030c77086290192008c14640c98f72224443d8bf08187148406180c8818f00fc01a8294813b154404e40b98aa22014865403f814200fc79c40a3898a0a3a01fc263007e028c03a8f4281471aa405c403f84c600fc79b80a7022a3d040e5809a807f029c0798f36807b137c16080010f921eb43eb80cd007a0f04020803f03e204d40c680a2807b0b0400880010f920334067838703e2066c8bc803c817b111437791cf0f722e842d7850f10f6150424485f281430a4c01080a70142193405e800b0ade3cac0bd8d34817b029c050864d018202f4058c6af0c4e02c2060c6ab09ae05ec058820f03e61534186853121ed02f6010823704c2029c05080bd018e044c033819703220302063d0b1022a3b6c0e58238818315746d740bd814e028432680ef0d5607e2050cf371e76028412f40b98386029a050c4d715b5021e2f180a680d737046e28c731b7501460878fc2804300840288f328043014472a802100d501d6222827680d702f4050808700d6014408880fb01722c6439a80c102321114015811100a2029c315819302a601d2060c1cd1e6d02f6050811100a2064479b8f3b0f5a21d407a8e08814301ac0888051014e0efc32680a108622b3c8df82bf0f022a82050c11100a2029c326806b01f602840338571114a2ea49028465066610bc25e82ba8143064403580fb00a200ac0438111014e031c31587b5107a01d41608c5905362f84621408780d60444028810a80d7014405e80a1018202f4043806b0222014409480b90e6a3b845f0812f088a41d443b87ff20ae2f540aa829b053212c4083859105c23d0c67688a8825f02f40948051050d04a60998086818302f402880a10222021c09480b90e6a014405385db01820464222855320de098205ec087017a04cc0888051025d02f604381330222014405c80bd1e6d04ce0888051022a029a097c1cd1ebd04a60888051014e10c40308acf1736158403940878322014404381290266384408880510f5a21d409741338222111402887ad10ea10045d2827e8253044404380510f5a21d40948e11025f03d47b441298222021c3d4903900a21a540e980a6817b06cc39a408780a2021c79b80511e721ee40888051014e193474c8e091e8609248fb85f11e82090413140878222014405380c1010e3d7c7078e9f1ec6029c12785db1ec9021e0288f39022201440158e990f6a20f405380c1010e1ec45ea87eb0f72029c0949223175e414416084df0eb2322c05e4129814e192c77280670be211447be40879b463cfc15580868243135c864814d077504362128bf481eb111447640518042014204bc4d30ade08d40d8821880a3025c18c817f01ea014407e8b1881eb04440e686191f961864088817f00a203d47e0806701e619340c78fd881eb05fc07a861902223f5408784e704ba3f6207ac61902423f0206ec445174901463d2809700a101ce07a8b030ac9014618c811100a207340b340518e3a01cc08880dd0d560434028862b0c9a02c2086c1fd0219037630d86251d7203741178fe4818f18ac326810880e7044406380730e39049e304818280e705fc03981290f72224409382a71d6e18ac32680df0452425475d412780be1acc3da883d18b21fbc09391991fc203cc7f341278f72233c4358b2d09ce052c8a282c5089610fc29f83df21ce1b82039c12700e604a6759822f23323f4a039c6650f6a20f43dc886b04a6466403982a704ba3aea039cc590fde0b040398fe6824f1ed441e87b910d62d7c3f7812704a606e2093c61b1fca43fc7f140c7818e36643dc87b5112220f46e08127018232bc14c82a70252363c1238d96824f2cfc0938dbd1b0e488c6e14129854e2cfc6c88d950c9a0902093c299195e04960f18dc0818f36642268b791b7a)))) (q (q (ReplayFast.packedGroup 6 0x5c1418223047610ec06980070b12101c21183b9077a0f7490a8a7f161606ec26f8415081e04b202cc0131b6d015e00b828304461aac86484d7019a108c10383bb02f202fc36683dd15ba18d431c91b90212194402d8d7d188a21ec43580170d560562018c6c90c9100a61fd822502c2302c00f808b00ad009e62281c4802f005c00180270052049c04b4027802e000c0558027002e42ec001805900c2049c218906d22ea1e8c05084c50d120f7430780c10bee16943b8908908f602bc01881170c2e01e47e78fb904d207245c140598006086c00b40278006005c030843120da030c089802700a30a0c6058072804f133c08980c30862177c3b8878101c21fc200bc135215e005c290802903ca004c05b8a90802f0414857801700b2009c02890ae802f041400b80cd004e01460328c4503c9009e8578017020a009c85d80cf01aa034c0f280130196013405280510c2e12e47e540d5802e033c01381e5002603547e784b901a63c1206ac6170229009e11290fd1a92179401340cf82b6005a066c1611816007c07d80f0812f008c04b406d8c9a01b40d083a30d6e166c43e80e68183104487a80a185460ee204bc06120da1d041e88127086245d40ba8bff1909018e0098c45024621ec0f0405b84b611c43c58692800700cc00140519e06176c783403d809a3eea019c01f005b08940b083fb1a9221c402b40178006058411e90fc8007000c6db8003005a361c6b78017006600a40a48db9012e370c6dd82ab019636bc09240339ade00d46de8d87002e36e40298dc50d5a176c6e080cb038e36ea016c0031b0e35bc00b802d005236e46c38dc70f7200043da886b10f61f94410883d01f606fc58c8dc51b86087c1558baf0fde0b046cc80a10ae235ec5d98dba805b000c6b780331b7a361c6e382491b3200b405c8dba806736f46c380171b8e09246cc8dbd1b72014c6e28dc70f52034c6bd80dd1b7636fc30b8dc305020552001c0350006018c01981d900a2025c32780e301de1ee402d803d0c2e3b14802824f1ffd014601981d900c6000c7d18ead1c3e3e847d580cb1f52176c7d6824f034900f680481a9200100ce00180630066014404b81ab00f2030408787b90f6a2244410883d037e3aec7dd8fd11ce62ebc01e9050812f1ac40b7809706610146001806300a200ca060ce211c4a014c71640b182823c1a03ccfb91fc6014c7e74051821e054400087b50fca20840df81ab1fc63aec7168fd10556034c263905d1e0d00ce019800300c6043c3da8821107a06fc028914d18b1014603c8fb11c463f1c73485db007a014203cc0b11f7638b403c8e728163176c05880cb020902c67378fb700f238a2019c00300c6043c3dc87b510d621ec41081bf01a602940198eaf1d623aec2ed813f1d6d00ce08787b5104206fc41e80010fca0aac5d782c100663bf47118fc720ba02842638fbe8067043c3da883d175e0b041558821037e00043f287b9112200cc30b80b10143009405040b1821e033a019cf071c5a15cc82e8fd1098a1ac407d8032814b1ee443d886b1f723f147f185db027e3f7203cc03d239d018e0018063217501b623483a30342032411f4063821e000c3dc80010f6a21ac3f2883d00da018c03c8fe51f7a3af47178fe1175e0aac05880a51ce902c614280d31fa62d747844079821e1ed441e87b910d601e430b80c1019a37e47578eb70162390a066c7b5107a2ebc3dc886b1faa39b471380a51f69030675a82ab032a1fbc6b24079821e1ee44358fdd1f723ae471580791ce202c672580a5807a3c5203cc19501a62db41248f0480db000c031864d045a043c3da8821037e20f43dc889100da185c7138eb51f6a3f645d782ab01622ae47e5881720a2034c01e8e6c80db3f8c7dc8eb91c5602c47e7824902323c140698e7080c7043c3dc887b0006041403280d300c608b2032c0650c2e3f040e28e6c80cb21ec4358e7117663f12031c0630c2e3ad440b81d080c738ac7eb8fc5021a3c12001c035000500b601680f901d5000e00181d900c605240328fa11f4a193c04d818480cb387c7d08fa71f4a3e8c212809b023a054a031c00303b2387c7d080631f421ee443580651f4a1aac26b80c1221a1f1403c40658f523e84756809b049a3eb426f86a701e618843878b83019a3ea40b181990216029473240639f4e387c7d78fa301021ee47d2886b038a1aac17d84d72192443473280d509f5016e7188e33013638d2001c00300b6040c327810f029201340368fd11c5a3eec08c813b00ca1e8c2a5842f00c501b60d5805b821e0524067804d00b601b47e88fc71c5a0034783406d8292176c0368fb31f6212e477d406d8c4203640b1405b8f7221ec0268149019e016c7e38e2d1f7603d4069813a80b71ee40a480cf0bb6016c7108e23038a034c6f3405b8f6a208402d80db235a081403681e881b73f3408c8fb680b7051c02d80d3025e39bc212811c819f389c7e58fc11f6a1ee4448887b194a0532031c0cf00c6036a001c003021f004c0088df880070524001410b840e1f1a02dc1451ccd000e02680031c4238940b28e2c8007042c026800300b6059c353810f02ae046409c81290492390a0abcfbd02ae3bea087c16702ca043a0b3cfe71d76092478341578f7222441888ba30aaa13145e7405b9fa2016c08dc29d0421043e7de8fb31d5e) (q (ReplayFast.packedGroup 6 0x140a7403d800a03b201cc00501d100b604c802e800f00140034015800a0652005c12b1cb900260248f88800b001402380fb1f0e002400280fb02d5002600180fb1e72001601a80050016011c91f40058016013402380051f0a3aac0ee82551b69001601c800b01f600dc005804d002a011c75580051b6a004c0048e1d0492026c7c881ab1f1d002600a8047001601347558009028641b42188f91245e131413285551a0634e47c7811b1f1900166068005005900e600580471f01002e00a804d0016005c01c8fa301fe3ab201cc0150016005c00c804d00a200e401e804e80a300540058017009a02a425c401780063cdc00b8f3280170054001804d0016014474c8f33005e029c7a185b104923822028c00b002a03e402886191f4e205c01e40518016013e30c817f022e1b1c7ec404d81f20134001871d186501360238c60807b08548354015808e03e400a8eef0006378200ac047009a011c79a803d1e6a060400a80510aaa013a028c00b023d013e00a80c506220a9c15688f5107a1314400906d2076062a00ac04f011e013c02880151e6901460238f82809f011c026c0031f05011e07d804c8043011c010404d8106003a025c0031e6501260a486171f1900fe6948f9280730c447e4400b8006002a01bc00f1e49005e00180171e7200c679d861702923cfa00bc003002e3d040228f43014e00bc0f785510072410c01b843b07ba00fc35380df02be01540188677209900fe00182628073029c26f803904c6037c387816d061d00e674c8f43005e00e479f8d0307f60fdc1be873480730fcc18780390f0a29fa01bcb8b1a79005e001802f1d32012479c801709be03ec0ad925b018e00fc79f40178006012479c80a7008a3d0c30f80031d320b240178037106e41ac14b8baf06220a7479f87350d5604240d184d701fa141c25f84c10a4e005a024c2c9008a000c7a180a70aa2139c30f84b3006e2222022c0030032011405380491e72187c2ed8f410592139c0808e99183a3cfa024c0190006021c022c00300321c840228f3b00923cf4325862901a2097a024c0030549009e1f480270a4202441f48027009601246e7882880930fa40138003009201bc30c902c80970fa402580278006009c135802e8093000c059404580063cd400c8fbc807b18647c940398d4e188446c80390e1e2d3201dc1111fb500c60018e0903863d0c04e8da301023cea013c00300d10096371802e802b12e400c801b002a0274767401f8b62009403640178b860aec06483b68007007c0138017000600c401140278076005c00f800300ae00c402d839504460184013807f086241b48ba821b0506136c60681070aca485493683dd14fe30542e8843b108a00f47dd8fb700ee399a01ec01f0ad6005c001805b036e051c1cc822300c204dc433886b20ae1eec5ef8f1302e204b201dc05700623e847d28017003e000c7328061086241b48ba821b0506136c26283dd1f5247fc53f80510cb6113460a85d1011a3eb2018c0170006007c111805b00c241b43fc828309b6303490a8a7f0bbe06f466e815d0829009e00b801f01e602ec018864f0422079c0138003003e01842189175009e024a013c017003e03cc00180310176193c10881e700b60e54030843120da1fe414184db012a177c53f8c1524d9008e093802300c210c48369175015a1d0426d80b514fe3054039401f806a005c001805b003e009c7638ec100ae3b440298ed5017600ec01e86508077188438786a700b6035c3c38211051e0c3c37b829d098a2a52013c0350006009c00f80571d5e005c02d8eb300a600ec06b8ebb007b005c01e8205006100ee02980171d76017475e40279d5a007e01a80271f6200ec00f8057004e04f200fc0270076000c7fd80451fea06a4622801f1b9501162558027002e2dd458c403b804e00ec7d8403d802e1c3c31086a70efe01d401e86f707ba0cac2ac403b802e000c01d8031040a016c353804502c60f74328803d8e1e1884353877f00ea472c37b403b8c4e005c00186a700b61c3c3c38062806300ec0f44027802e000c013805900b60124141803100ca00f400b806b019601347ef406b802637040358443024236f203ac77f061d019635486210e1e1dfc031c2d90ded016e1118233029607b411086f280b3005c06b802680933e840018027002e1aa40e18283006236dc0e78fa88063058411290fd208a0fec8ac8030804f000c00f80270006012400b805900b63ef202cc6ab1632432426b80fd040e1dcc369829d00b22ae201ec0590079016e02c804d1f6601747dd4059802636e2013c027003e000a013c0490006015c02c805b00be004c03180271ce9018e00b806301ba017409d40639a0239ac02680bc80b7015c001804900b2004c02d8fd30972034c784405b8006012402b805b00b1017614186a70c421c3c108828f053a131453f91132256067202dc013002e311402687b1112221ec069905700b6329488980a30161016e7e88eff0266084202cc0591b8e35ec03a8dbc80b336f46e3801700a63714108828f01a60a7426288f51b31012602c80491fe6016c04e8fea80b7012400b8b19095604c202cc0491b923fcc02b80631fd5015e0a480168093000c02b801f9816058411283fb003e012202bc05700b23ebc73280751f49016602b80590f6a20843dc887b00ba) (ReplayFast.packedGroup 4 0x9cc220843d00e213842c68b0500860104397872b05ca09bc3cc8bb4808f009c01c81d70046006c7118eb11f46022434f8734807700240eb800f247e006c0278023004e186c01c807d1f463f14042806f1f8d009e004803903ae003c91f8023007600c4290802701723ac46dd8fa31b9e186c7e3806f1f89009e00481d7001e48fc01d80310032009a01fc00903ae003c91f801b009e008c3dc88910072006404284e71f5e34f47d1403b8012008c0eb800f247e00e400c861900763f0201cc00903ae003c91f80230036006401f86191c4e3e9c75a8fdb011202147808fd900ce011c01c80f302fd00fe00481d7001e48fc00c81af0f4a039430c80d3102d00e600481d7001e48fc7ea8dbf02d239b2011c00902d5006e004861903ae003c91f801902fe3ad47ed801b004600c4003800905063f2c73680dd1f8241b48ba84310ff20184606821b098a136c53f83dd00e63f5432d8c15049611347ec87e90119008e0eb817f007201bc00486191f9600240eb800f247e186400c803f0062008c7ed80b91f8100fe30c8eb50036026c0e04031801201240078031007d0126001807b1f0500c6001809e8013012400480030061013e00180c6809b005c7c24049829205fa004c021001100ae0e6801380263aaa010c02b0041001600280f6808f))) (q (ReplayFast.packedGroup 3 0x12009c013006a00c2009c001005a000c04c80291b6a006c000802d0006004c015804c802700040168003043645d47c583dd089a004c8c4401b800200b40018f89013200a46da8e1d0022073404d804d1f1e185c7c680f31f1609440b1401981a63baa007c001054900160128f3c8003002401181d7001e48fc00d804f003200e401380010516007439a87b90f6a1ec4448883d0ffe12e47e480051f45000600481d7001e48fc00c82570c3236fc004803b006200fc013809903ae003c91f801b009e008c3d688750f6223945ea87a9206a40e400087c900be082437881f704860d7416080470aa22e948898d3d082e) (q (ReplayFast.packedGroup 1 0x2c7c48031000e002400080371c3a00cc6da8011002a013400680188017002401880010006012c00b802f0512011401e801e800b00040058003001e) (ReplayFast.packedGroup 0 0x1200140008f39000601ec7c340058042004c002800b1cba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37249 : (runProg 6 (evenMask 217) (s37249,get4 s37249 0) p37249).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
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
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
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
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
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
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h66 h74 h75 h85 h89 h98 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37249 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3447,(R Z7715 u89 89),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z986,Z4494,Z986,Z986⟩,⟨Z1871,Z5785,Z1871,Z1871⟩,⟨(R u112 Z2483 112),(R Z6910 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z281,Z3677,Z281,Z281⟩,⟨(R u96 Z1232 96),Z4757,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),(R (R Z6124 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2828,Z7145,Z2828,Z2828⟩⟩,⟨⟨Z471,Z3885,Z471,Z471⟩,⟨(R u96 Z1452 96),Z5110,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2232,(R (R Z6467 u21 21) u85 85),Z2232,Z2232⟩,⟨Z3052,(R (R (R Z7429 u21 21) u85 85) u118 118),Z3052,Z3052⟩⟩,⟨⟨Z678,Z4226,Z678,Z678⟩,⟨(R u32 Z1628 32),Z5362,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2347,Z6745,Z2347,Z2347⟩,⟨Z3251,(R (R (R Z7567 u21 21) u85 85) u89 89),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3505,(R Z7798 u118 118),(R u65 Z117 65)⟩,⟨(R u116 Z1028 116),Z4566,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1923 u97 97),Z5871,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R (R Z6973 u21 21) u85 85),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z320,Z3756,Z320,Z320⟩,⟨Z1310,Z4903,Z1310,Z1310⟩,⟨(R u112 Z2071 112),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u116 Z2872 116),(R Z7208 u74 74),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R u75 Z550 75),Z4030,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R Z1516 u85 85),Z5146,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2266,(R (R Z6492 u21 21) u85 85),Z2266,Z2266⟩,⟨Z3105,(R Z7481 u118 118),Z3105,Z3105⟩⟩,⟨⟨Z740,Z4290,Z740,Z740⟩,⟨(R u96 Z1649 96),Z5508,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2385 112),Z6793,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3564,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1147 u118 118),Z4630,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1988,Z5998,Z1988,Z1988⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7039 u74 74),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z348,Z3829,Z348,Z348⟩,⟨Z1360,Z4971,Z1360,Z1360⟩,⟨(R Z2134 u97 97),(R Z6332 u118 118),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2978,(R (R Z7240 u74 74) u89 89),Z2978,Z2978⟩⟩,⟨⟨(R u75 Z600 75),Z4098,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1548 96),Z5203,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2303,Z6613,Z2303,Z2303⟩,⟨Z3150,(R (R Z7510 u21 21) u85 85),Z3150,Z3150⟩⟩,⟨⟨Z777,Z4358,Z777,Z777⟩,⟨Z1770,Z5585,Z1770,Z1770⟩,⟨(R u48 Z2411 48),(R (R Z6825 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3335,(R (R (R Z7662 u21 21) u85 85) u118 118),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3642,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1197 u85 85),Z4698,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2015,Z6052,Z2015,Z2015⟩,⟨(R u50 Z2752 50),Z7099,(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z383,Z3868,Z383,Z383⟩,⟨(R u32 Z1414 32),Z5066,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2191,Z6422,Z2191,Z2191⟩,⟨(R (R Z3020 u51 51) u57 57),Z7403,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z652,Z4162,Z652,Z652⟩,⟨(R u32 Z1579 32),Z5263,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2329,Z6704,Z2329,Z2329⟩,⟨Z3190,(R Z7541 u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u50 Z899 50),Z4422,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R Z1843 u52 52),Z5706,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2461 48),Z6878,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3397,(R (R Z7684 u21 21) u85 85),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3455,(R Z7730 u89 89),(R u65 Z28 65)⟩,⟨Z992,Z4514,Z992,Z992⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5800,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2511 113),(R (R Z6947 u21 21) u85 85),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z288,Z3699,Z288,Z288⟩,⟨(R u96 Z1241 96),Z4767,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),Z6142,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2832,Z7154,Z2832,Z2832⟩⟩,⟨⟨Z478,Z3982,Z478,Z478⟩,⟨Z1463,Z5122,Z1463,Z1463⟩,⟨Z2236,(R (R (R Z6475 u21 21) u85 85) u118 118),Z2236,Z2236⟩,⟨Z3075,(R (R Z7433 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨Z695,Z4242,Z695,Z695⟩,⟨(R u32 Z1633 32),Z5427,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2351 48),(R (R Z6753 u74 74) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3256,(R (R (R Z7573 u21 21) u85 85) u118 118),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3514,(R Z7846 u118 118),(R u65 Z127 65)⟩,⟨(R u116 Z1035 116),Z4582,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1950 u34 34),Z5951,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2613 113),(R (R Z6978 u21 21) u85 85),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3761,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1316,Z4911,Z1316,Z1316⟩,⟨Z2079,(R Z6206 u74 74),Z2079,Z2079⟩,⟨(R u113 Z2924 113),(R Z7214 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u75 Z559 75),Z4046,(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R u32 Z1520 32),Z5163,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2275 112),(R Z6528 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3121,Z7494,Z3121,Z3121⟩⟩,⟨⟨Z748,Z4310,Z748,Z748⟩,⟨(R u96 Z1653 96),Z5534,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2389 112),Z6798,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3319,(R (R (R Z7639 u21 21) u85 85) u89 89),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z174,Z3589,Z174,Z174⟩,⟨Z1165,Z4646,Z1165,Z1165⟩,⟨Z1994,Z6016,Z1994,Z1994⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7049 u74 74),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z352,Z3852,Z352,Z352⟩,⟨Z1375,Z5007,Z1375,Z1375⟩,⟨(R Z2157 u34 34),(R (R Z6353 u21 21) u85 85),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2988,(R (R Z7260 u74 74) u118 118),Z2988,Z2988⟩⟩,⟨⟨Z621,Z4114,Z621,Z621⟩,⟨(R u96 Z1558 96),Z5224,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2307,(R Z6636 u118 118),Z2307,Z2307⟩,⟨Z3154,(R Z7515 u89 89),Z3154,Z3154⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4374,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5649,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2431 112),(R Z6830 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3351,(R (R Z7666 u21 21) u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3649,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1201,Z4714,Z1201,Z1201⟩,⟨Z2019,(R Z6084 u118 118),Z2019,Z2019⟩,⟨Z2796,(R (R Z7110 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨Z392,Z3873,Z392,Z392⟩,⟨(R u32 Z1424 32),Z5070,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2212 u11 11),Z6448,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3032,Z7410,Z3032,Z3032⟩⟩,⟨⟨Z659,Z4178,Z659,Z659⟩,⟨(R u96 Z1599 96),Z5267,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2335,(R Z6714 u74 74),Z2335,Z2335⟩,⟨(R Z3208 u118 118),(R Z7547 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4438,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5723,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u48 Z2471 48),(R Z6890 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3415,(R Z7697 u89 89),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3463,Z7773,(R u1 Z36 1)⟩,⟨(R Z1015 u52 52),Z4530,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1905,Z5834,Z1905,Z1905⟩,⟨(R u113 Z2517 113),Z6952,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z295 u66 66),Z3706,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1247 96),Z4779,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z6158,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2836,Z7167,Z2836,Z2836⟩⟩,⟨⟨(R Z483 u9 9),Z3998,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1485,Z5138,Z1485,Z1485⟩,⟨(R u48 Z2248 48),(R (R Z6480 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3081,(R Z7441 u89 89),Z3081,Z3081⟩⟩,⟨⟨(R Z718 u74 74),Z4258,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1639 32),Z5455,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2361 48),(R Z6760 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3261,(R (R Z7577 u21 21) u85 85),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z141,Z3540,Z141,Z141⟩,⟨Z1121,Z4598,Z1121,Z1121⟩,⟨(R u98 Z1957 98),Z5958,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2617 113),(R Z6983 u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z334,Z3778,Z334,Z334⟩,⟨Z1348,Z4921,Z1348,Z1348⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6230 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2936 113),(R (R (R Z7230 u21 21) u74 74) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u75 Z563 75),Z4062,(R u75 Z563 75),(R u75 Z563 75)⟩,⟨(R u32 Z1530 32),Z5178,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2285 112),(R Z6584 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3132,Z7499,Z3132,Z3132⟩⟩,⟨⟨(R u75 Z763 75),Z4326,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1657 96),Z5541,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2403 48),Z6804,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3323,(R (R Z7652 u21 21) u85 85),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z187,Z3613,Z187,Z187⟩,⟨Z1180,Z4666,Z1180,Z1180⟩,⟨Z2002,Z6026,Z2002,Z2002⟩,⟨(R (R Z2731 u85 85) u118 118),Z7074,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z359,Z3858,Z359,Z359⟩,⟨Z1395,Z5058,Z1395,Z1395⟩,⟨Z2165,Z6374,Z2165,Z2165⟩,⟨(R Z2996 u114 114),(R Z7265 u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4130,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1570,Z5240,Z1570,Z1570⟩,⟨Z2312,Z6644,Z2312,Z2312⟩,⟨Z3158,(R Z7521 u89 89),Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4390,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1800,Z5679,Z1800,Z1800⟩,⟨(R u112 Z2435 112),Z6848,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3357,(R (R Z7671 u21 21) u85 85),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z263,Z3660,Z263,Z263⟩,⟨(R u32 Z1210 32),Z4730,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2023,(R Z6102 u74 74),Z2023,Z2023⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7115 u21 21) u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z401,Z3877,Z401,Z401⟩,⟨(R u32 Z1431 32),Z5083,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2224 75),(R (R Z6457 u21 21) u85 85),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3044,Z7415,Z3044,Z3044⟩⟩,⟨⟨Z666,Z4194,Z666,Z666⟩,⟨(R u96 Z1603 96),Z5298,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2339,(R Z6720 u89 89),Z2339,Z2339⟩,⟨Z3228,Z7551,Z3228,Z3228⟩⟩,⟨⟨Z941,Z4454,Z941,Z941⟩,⟨(R u116 Z1854 116),Z5731,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2475 112),Z6898,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3433,(R Z7702 u89 89),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3498,(R Z7787 u118 118),(R u1 Z41 1)⟩,⟨(R u116 Z1022 116),Z4546,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1918 u97 97),Z5859,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6957,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z300,Z3719,Z300,Z300⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4818,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),(R Z6174 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2840,(R (R (R Z7203 u21 21) u74 74) u85 85),Z2840,Z2840⟩⟩,⟨⟨(R u75 Z542 75),Z4014,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨Z1508,Z5142,Z1508,Z1508⟩,⟨(R u48 Z2255 48),(R (R Z6484 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u116 Z3093 116),(R Z7456 u118 118),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z723 u74 74),Z4274,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1645 96),Z5487,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2375 112),(R (R Z6781 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7611,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z160,Z3557,Z160,Z160⟩,⟨(R (R Z1143 u85 85) u118 118),Z4614,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R Z1974 u118 118),Z5978,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u116 Z2671 116),(R Z7017 u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z342,Z3824,Z342,Z342⟩,⟨(R (R Z1356 u74 74) u89 89),Z4926,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2121,(R (R Z6302 u21 21) u85 85),Z2121,Z2121⟩,⟨Z2959,(R (R (R Z7235 u21 21) u74 74) u85 85),Z2959,Z2959⟩⟩,⟨⟨Z580,Z4078,Z580,Z580⟩,⟨(R u32 Z1534 32),Z5186,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,Z6592,Z2295,Z2295⟩,⟨Z3139,(R (R Z7505 u21 21) u85 85),Z3139,Z3139⟩⟩,⟨⟨(R u75 Z767 75),Z4342,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5574,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2407 48),(R (R Z6820 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3327,(R (R Z7657 u21 21) u85 85),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3617,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1193,Z4682,Z1193,Z1193⟩,⟨Z2009,(R Z6036 u74 74),Z2009,Z2009⟩,⟨Z2748,Z7091,Z2748,Z2748⟩⟩,⟨⟨Z378,Z3862,Z378,Z378⟩,⟨(R u75 Z1405 75),Z5062,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u98 Z2176 98),(R (R Z6401 u21 21) u85 85),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3005,(R (R Z7286 u74 74) u118 118),Z3005,Z3005⟩⟩,⟨⟨Z647,Z4146,Z647,Z647⟩,⟨(R u32 Z1575 32),Z5259,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2319,(R Z6684 u118 118),Z2319,Z2319⟩,⟨Z3176,Z7535,Z3176,Z3176⟩⟩,⟨⟨Z894,Z4406,Z894,Z894⟩,⟨(R Z1815 u97 97),Z5697,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u48 Z2456 48),(R Z6858 u118 118),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3392,(R (R (R Z7680 u21 21) u85 85) u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3668,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1218 32),Z4746,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2027,Z6118,Z2027,Z2027⟩,⟨Z2818,(R Z7120 u89 89),Z2818,Z2818⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3881,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u96 Z1445 96),Z5101,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2228 75),(R (R Z6462 u21 21) u85 85),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3048,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3048,Z3048⟩⟩,⟨⟨Z670,Z4210,Z670,Z670⟩,⟨(R u96 Z1607 96),Z5306,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2343,Z6735,Z2343,Z2343⟩,⟨Z3236,Z7562,Z3236,Z3236⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4470,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1859 98),Z5745,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u112 Z2479 112),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3439,(R Z7709 u89 89),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3451,(R Z7717 u89 89),(R u65 Z24 65)⟩,⟨Z988,Z4498,Z988,Z988⟩,⟨Z1873,Z5788,Z1873,Z1873⟩,⟨(R u112 Z2484 112),(R Z6914 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z282,Z3680,Z282,Z282⟩,⟨(R u96 Z1235 96),Z4758,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),Z6134,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2829,(R Z7147 u118 118),Z2829,Z2829⟩⟩,⟨⟨Z472,Z3886,Z472,Z472⟩,⟨(R u96 Z1456 96),Z5116,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2233 75),(R (R Z6468 u21 21) u85 85),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3055,(R (R Z7430 u21 21) u85 85),Z3055,Z3055⟩⟩,⟨⟨Z679,Z4230,Z679,Z679⟩,⟨(R u32 Z1629 32),Z5368,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2348,(R Z6750 u74 74),Z2348,Z2348⟩,⟨Z3252,(R (R Z7569 u21 21) u85 85),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3506,(R Z7808 u118 118),(R u65 Z118 65)⟩,⟨(R u116 Z1030 116),Z4570,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1924,Z5872,Z1924,Z1924⟩,⟨(R u116 (R u113 Z2604 113) 116),(R (R Z6974 u21 21) u85 85),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3758,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1312,Z4904,Z1312,Z1312⟩,⟨(R u112 Z2073 112),(R Z6198 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u116 Z2885 116),(R (R Z7210 u74 74) u118 118),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R u75 Z551 75),Z4034,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5147,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),(R Z6502 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3108,Z7488,Z3108,Z3108⟩⟩,⟨⟨(R Z745 u11 11),Z4294,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1650 96),Z5524,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2386 112),(R (R Z6794 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3566,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1148,Z4634,Z1148,Z1148⟩,⟨Z1989,Z6002,Z1989,Z1989⟩,⟨(R u116 (R Z2676 u114 114) 116),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z349,Z3830,Z349,Z349⟩,⟨Z1362,Z4984,Z1362,Z1362⟩,⟨(R Z2135 u97 97),Z6336,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2979,(R (R Z7241 u74 74) u89 89),Z2979,Z2979⟩⟩,⟨⟨(R u75 Z601 75),Z4102,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1549 96),Z5211,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2304,Z6614,Z2304,Z2304⟩,⟨Z3151,(R (R Z7511 u21 21) u85 85),Z3151,Z3151⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4362,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5586,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2428 112),(R (R Z6826 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3337,(R (R Z7663 u21 21) u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3644,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1198 u85 85),Z4702,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2016,(R (R Z6053 u21 21) u85 85),Z2016,Z2016⟩,⟨Z2754,Z7103,Z2754,Z2754⟩⟩,⟨⟨Z386,Z3869,Z386,Z386⟩,⟨(R u32 Z1418 32),Z5067,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2197,(R Z6432 u118 118),Z2197,Z2197⟩,⟨(R (R Z3023 u51 51) u57 57),Z7404,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z653,Z4166,Z653,Z653⟩,⟨(R u32 Z1580 32),Z5264,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2332,Z6708,Z2332,Z2332⟩,⟨Z3191,Z7543,Z3191,Z3191⟩⟩,⟨⟨(R u50 Z901 50),Z4426,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5707,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u48 Z2466 48),Z6887,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3399,(R (R Z7685 u21 21) u85 85),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3456,Z7769,(R u65 Z29 65)⟩,⟨Z995,Z4518,Z995,Z995⟩,⟨Z1899,Z5813,Z1899,Z1899⟩,⟨(R u113 Z2512 113),(R Z6948 u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z289,Z3701,Z289,Z289⟩,⟨(R u96 Z1242 96),Z4769,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),(R Z6150 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2833,(R Z7163 u118 118),Z2833,Z2833⟩⟩,⟨⟨(R Z480 u9 9),Z3986,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1466,Z5126,Z1466,Z1466⟩,⟨Z2242,(R (R (R Z6476 u21 21) u85 85) u118 118),Z2242,Z2242⟩,⟨(R Z3077 u52 52),(R Z7435 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z697,Z4246,Z697,Z697⟩,⟨(R u32 Z1634 32),Z5429,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2352 48),(R Z6755 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3257,(R (R Z7574 u21 21) u85 85),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3515,(R Z7847 u118 118),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1036,Z4586,Z1036,Z1036⟩,⟨(R u98 Z1951 98),Z5954,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2614 113),(R (R Z6979 u21 21) u85 85),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z329,Z3762,Z329,Z329⟩,⟨Z1317,Z4913,Z1317,Z1317⟩,⟨Z2083,(R (R Z6214 u74 74) u118 118),Z2083,Z2083⟩,⟨(R u113 Z2927 113),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u75 Z560 75),Z4050,(R u75 Z560 75),(R u75 Z560 75)⟩,⟨(R u32 Z1521 32),Z5167,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2279 112),(R Z6532 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7496 u118 118),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z749 u11 11),Z4314,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1654 96),Z5537,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2390 112),Z6799,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3320,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z184,Z3591,Z184,Z184⟩,⟨Z1167,Z4654,Z1167,Z1167⟩,⟨Z1995,Z6018,Z1995,Z1995⟩,⟨(R u113 Z2718 113),(R Z7050 u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z353,Z3854,Z353,Z353⟩,⟨(R Z1383 u11 11),Z5053,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2159,(R (R Z6354 u21 21) u85 85),Z2159,Z2159⟩,⟨Z2991,(R Z7261 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z622,Z4118,Z622,Z622⟩,⟨(R u96 Z1559 96),Z5227,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2308,Z6638,Z2308,Z2308⟩,⟨Z3155,(R (R Z7517 u89 89) u118 118),Z3155,Z3155⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4378,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1796,Z5652,Z1796,Z1796⟩,⟨(R u112 Z2432 112),(R Z6831 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3352,(R (R (R Z7668 u21 21) u85 85) u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z247,Z3651,Z247,Z247⟩,⟨(R u32 Z1203 32),Z4718,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2020,Z6086,Z2020,Z2020⟩,⟨Z2797,(R (R Z7111 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨Z395,Z3874,Z395,Z395⟩,⟨(R u32 Z1425 32),Z5071,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2214 u11 11),(R (R (R Z6449 u21 21) u85 85) u89 89),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3035,(R (R Z7411 u21 21) u85 85),Z3035,Z3035⟩⟩,⟨⟨Z660,Z4182,Z660,Z660⟩,⟨(R u96 Z1600 96),Z5272,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2336,Z6717,Z2336,Z2336⟩,⟨(R Z3210 u118 118),Z7548,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4442,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u98 Z1848 98),Z5727,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u112 Z2472 112),Z6892,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3417,(R Z7698 u89 89),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3464,Z7774,(R u1 Z37 1)⟩,⟨Z1018,Z4534,Z1018,Z1018⟩,⟨Z1906,Z5837,Z1906,Z1906⟩,⟨(R u113 Z2519 113),(R Z6954 u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z296 u66 66),Z3708,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1255,Z4799,Z1255,Z1255⟩,⟨(R u48 Z2050 48),Z6162,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2837,Z7168,Z2837,Z2837⟩⟩,⟨⟨(R Z484 u9 9),Z4002,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1489,Z5139,Z1489,Z1489⟩,⟨(R u48 Z2249 48),(R (R Z6481 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u116 Z3086 116),(R Z7443 u89 89),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z719 u74 74),Z4262,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1642 32),Z5459,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2362 48),(R Z6761 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3262,(R Z7600 u118 118),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z152,Z3542,Z152,Z152⟩,⟨Z1133,Z4602,Z1133,Z1133⟩,⟨Z1959,Z5960,Z1959,Z1959⟩,⟨(R u116 Z2660 116),(R Z6985 u89 89),(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z335,Z3820,Z335,Z335⟩,⟨Z1351,Z4922,Z1351,Z1351⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6294,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2946,(R (R (R Z7231 u21 21) u74 74) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u75 Z564 75),Z4066,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u32 Z1531 32),Z5183,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),Z6586,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3133,(R (R (R Z7501 u21 21) u85 85) u89 89),Z3133,Z3133⟩⟩,⟨⟨Z764,Z4330,Z764,Z764⟩,⟨(R u96 Z1658 96),Z5563,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),Z6805,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3324,(R (R Z7653 u21 21) u85 85),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3614,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1181,Z4670,Z1181,Z1181⟩,⟨Z2004,Z6032,Z2004,Z2004⟩,⟨(R u50 Z2745 50),Z7078,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z374,Z3859,Z374,Z374⟩,⟨(R u75 Z1396 75),Z5059,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u98 Z2167 98),Z6390,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z2997 u114 114),(R Z7268 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z641 u9 9),Z4134,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨Z1572,Z5242,Z1572,Z1572⟩,⟨Z2313,Z6648,Z2313,Z2313⟩,⟨Z3163,Z7531,Z3163,Z3163⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4394,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1812 u97 97),Z5692,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2436 112),(R Z6851 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3375,(R (R Z7672 u21 21) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z265,Z3663,Z265,Z265⟩,⟨(R u32 Z1212 32),Z4733,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2024,(R Z6104 u74 74),Z2024,Z2024⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7116 u21 21) u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z403,Z3878,Z403,Z403⟩,⟨(R u32 Z1432 32),Z5091,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2225 75),(R (R Z6458 u21 21) u85 85),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3045,Z7416,Z3045,Z3045⟩⟩,⟨⟨Z667,Z4198,Z667,Z667⟩,⟨(R u96 Z1604 96),Z5303,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2340,Z6724,Z2340,Z2340⟩,⟨Z3233,(R Z7558 u118 118),Z3233,Z3233⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4458,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5733,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u112 Z2476 112),Z6899,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3434,(R Z7704 u89 89),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3500,(R Z7790 u118 118),(R u1 Z43 1)⟩,⟨Z1023,Z4550,Z1023,Z1023⟩,⟨(R Z1919 u97 97),Z5865,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6958,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z308,Z3721,Z308,Z308⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4848,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),(R Z6178 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2864,(R (R Z7204 u74 74) u89 89),Z2864,Z2864⟩⟩,⟨⟨(R u75 Z544 75),Z4018,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5143,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2259 48),(R (R Z6485 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3094,Z7460,Z3094,Z3094⟩⟩,⟨⟨Z724,Z4278,Z724,Z724⟩,⟨(R u96 Z1646 96),Z5501,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2376 112),Z6785,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7617,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z161,Z3559,Z161,Z161⟩,⟨(R (R Z1144 u85 85) u118 118),Z4618,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1977,(R (R Z5981 u21 21) u85 85),Z1977,Z1977⟩,⟨(R u116 Z2672 116),(R Z7027 u118 118),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z344,Z3826,Z344,Z344⟩,⟨(R (R Z1357 u74 74) u89 89),Z4929,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2130 u97 97),(R (R Z6304 u21 21) u85 85),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2962,(R (R (R Z7236 u21 21) u74 74) u85 85),Z2962,Z2962⟩⟩,⟨⟨(R Z588 u11 11),Z4082,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1535 32),Z5189,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2300,Z6598,Z2300,Z2300⟩,⟨Z3141,(R (R (R Z7507 u21 21) u85 85) u118 118),Z3141,Z3141⟩⟩,⟨⟨(R u75 Z768 75),Z4346,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5576,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2408 48),(R (R Z6821 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3328,(R (R Z7658 u21 21) u85 85),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3618,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1194,Z4686,Z1194,Z1194⟩,⟨Z2010,Z6046,Z2010,Z2010⟩,⟨Z2749,Z7093,Z2749,Z2749⟩⟩,⟨⟨Z379,Z3863,Z379,Z379⟩,⟨(R u75 Z1406 75),Z5063,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u98 Z2179 98),(R (R Z6402 u21 21) u85 85),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3006,(R (R Z7399 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨Z648,Z4150,Z648,Z648⟩,⟨(R u32 Z1576 32),Z5260,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2326,(R Z6686 u118 118),Z2326,Z2326⟩,⟨Z3181,Z7536,Z3181,Z3181⟩⟩,⟨⟨Z895,Z4410,Z895,Z895⟩,⟨(R Z1817 u97 97),Z5701,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u48 Z2457 48),Z6860,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3393,(R (R (R Z7681 u21 21) u85 85) u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z273,Z3670,Z273,Z273⟩,⟨(R u32 Z1219 32),Z4751,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2028,Z6120,Z2028,Z2028⟩,⟨Z2821,(R Z7124 u89 89),Z2821,Z2821⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3882,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z1446 96),Z5103,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2229,(R (R Z6464 u21 21) u85 85),Z2229,Z2229⟩,⟨Z3049,(R (R Z7425 u21 21) u85 85),Z3049,Z3049⟩⟩,⟨⟨Z671,Z4214,Z671,Z671⟩,⟨(R u96 Z1608 96),Z5309,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2344,(R (R Z6736 u21 21) u85 85),Z2344,Z2344⟩,⟨Z3248,Z7563,Z3248,Z3248⟩⟩,⟨⟨Z967,Z4474,Z967,Z967⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5746,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u112 Z2480 112),(R (R Z6906 u74 74) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3443,(R Z7710 u89 89),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3452,(R (R Z7725 u89 89) u118 118),(R u65 Z25 65)⟩,⟨Z989,Z4502,Z989,Z989⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5792,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2485 112),(R (R Z6934 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z283,Z3682,Z283,Z283⟩,⟨(R u96 Z1236 96),Z4760,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),Z6136,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2830,Z7148,Z2830,Z2830⟩⟩,⟨⟨Z475,Z3974,Z475,Z475⟩,⟨(R u96 Z1457 96),Z5117,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2234 75),(R (R (R Z6473 u21 21) u85 85) u118 118),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3056,(R (R Z7431 u21 21) u85 85),Z3056,Z3056⟩⟩,⟨⟨Z692,Z4234,Z692,Z692⟩,⟨(R u32 Z1630 32),Z5414,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2349 48),(R Z6751 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3254,(R (R Z7570 u21 21) u85 85),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3510,(R Z7809 u118 118),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u116 Z1031 116),Z4574,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1934,Z5883,Z1934,Z1934⟩,⟨(R u116 (R u113 Z2605 113) 116),(R (R Z6975 u21 21) u85 85),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3759,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1313,Z4908,Z1313,Z1313⟩,⟨(R u112 Z2074 112),(R Z6200 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2890 u118 118),(R Z7211 u74 74),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u75 Z554 75),Z4038,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5152,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),(R (R Z6516 u89 89) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3109,(R (R Z7489 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨(R Z746 u11 11),Z4298,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1651 96),Z5526,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2387 112),(R Z6795 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7636 u21 21) u85 85) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3572,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨Z1154,Z4638,Z1154,Z1154⟩,⟨Z1990,(R Z6012 u118 118),Z1990,Z1990⟩,⟨(R u116 (R Z2677 u114 114) 116),(R (R Z7042 u74 74) u89 89),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z350,Z3831,Z350,Z350⟩,⟨Z1364,Z4986,Z1364,Z1364⟩,⟨Z2136,Z6338,Z2136,Z2136⟩,⟨Z2984,(R (R (R Z7243 u74 74) u89 89) u118 118),Z2984,Z2984⟩⟩,⟨⟨(R Z617 u74 74),Z4106,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1556 96),Z5217,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2305,Z6616,Z2305,Z2305⟩,⟨Z3152,(R Z7513 u89 89),Z3152,Z3152⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4366,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5597,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2429 112),(R (R Z6827 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3339,(R (R Z7664 u21 21) u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3645,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1199,Z4706,Z1199,Z1199⟩,⟨Z2017,(R (R Z6056 u21 21) u85 85),Z2017,Z2017⟩,⟨Z2787,(R (R (R Z7107 u21 21) u85 85) u89 89),Z2787,Z2787⟩⟩,⟨⟨Z389,Z3870,Z389,Z389⟩,⟨(R u32 Z1419 32),Z5068,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2200,Z6444,Z2200,Z2200⟩,⟨(R (R Z3025 u51 51) u57 57),Z7408,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z654,Z4170,Z654,Z654⟩,⟨(R u32 Z1581 32),Z5265,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2333,Z6710,Z2333,Z2333⟩,⟨(R Z3205 u118 118),Z7544,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u50 Z903 50),Z4430,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u98 Z1845 98),Z5712,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u48 Z2467 48),Z6888,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3412,(R (R Z7686 u21 21) u85 85),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3460,(R Z7771 u118 118),(R u65 Z31 65)⟩,⟨Z997,Z4522,Z997,Z997⟩,⟨Z1900,Z5816,Z1900,Z1900⟩,⟨(R u113 Z2514 113),Z6950,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z293,Z3703,Z293,Z293⟩,⟨(R u96 Z1244 96),Z4773,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),Z6155,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2834,(R Z7164 u118 118),Z2834,Z2834⟩⟩,⟨⟨(R Z481 u9 9),Z3990,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1476,Z5127,Z1476,Z1476⟩,⟨(R u48 Z2243 48),(R (R Z6477 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3078 u52 52),(R Z7436 u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z705,Z4250,Z705,Z705⟩,⟨(R u32 Z1636 32),Z5430,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2359 48),(R Z6756 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3258,(R (R Z7575 u21 21) u85 85),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3533,(R Z7848 u118 118),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1095,Z4590,Z1095,Z1095⟩,⟨Z1954,Z5955,Z1954,Z1954⟩,⟨(R u113 Z2615 113),(R (R Z6980 u21 21) u85 85),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z332,Z3763,Z332,Z332⟩,⟨Z1327,Z4915,Z1327,Z1327⟩,⟨Z2084,(R Z6224 u74 74),Z2084,Z2084⟩,⟨(R u113 Z2930 113),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u75 Z561 75),Z4054,(R u75 Z561 75),(R u75 Z561 75)⟩,⟨(R u32 Z1522 32),Z5173,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2280 112),Z6570,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7497,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u75 Z761 75),Z4318,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1655 96),Z5538,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2401,Z6802,Z2401,Z2401⟩,⟨Z3321,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z185,Z3595,Z185,Z185⟩,⟨(R Z1172 u21 21),Z4658,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1996,Z6020,Z1996,Z1996⟩,⟨(R u113 Z2719 113),(R (R Z7070 u21 21) u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z354,Z3856,Z354,Z354⟩,⟨(R Z1385 u11 11),Z5056,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R Z2162 u34 34),(R (R Z6356 u21 21) u85 85),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z2993 u114 114),(R Z7262 u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z628,Z4122,Z628,Z628⟩,⟨(R u96 Z1560 96),Z5230,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2310,Z6640,Z2310,Z2310⟩,⟨Z3156,(R Z7519 u89 89),Z3156,Z3156⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4382,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1797,Z5658,Z1797,Z1797⟩,⟨(R u112 Z2433 112),(R Z6835 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3353,(R (R Z7669 u21 21) u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z261,Z3654,Z261,Z261⟩,⟨(R u32 Z1206 32),Z4722,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2021,Z6090,Z2021,Z2021⟩,⟨Z2807,(R (R (R Z7113 u21 21) u85 85) u118 118),Z2807,Z2807⟩⟩,⟨⟨Z398,Z3875,Z398,Z398⟩,⟨(R u32 Z1426 32),Z5072,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2217,(R (R (R Z6450 u21 21) u85 85) u89 89),Z2217,Z2217⟩,⟨Z3037,(R Z7412 u89 89),Z3037,Z3037⟩⟩,⟨⟨Z663,Z4186,Z663,Z663⟩,⟨(R u96 Z1601 96),Z5287,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2337,Z6718,Z2337,Z2337⟩,⟨Z3211,Z7549,Z3211,Z3211⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4446,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u116 Z1850 116),Z5728,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2473 112),(R Z6896 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3418,(R (R Z7700 u89 89) u118 118),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3465,Z7775,(R u1 Z38 1)⟩,⟨(R u116 Z1019 116),Z4538,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1911,Z5849,Z1911,Z1911⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z6955,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩⟩,⟨⟨(R Z298 u66 66),Z3710,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z1276 u17 17) u57 57),Z4805,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u112 Z2058 112),Z6166,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2838,(R Z7188 u74 74),Z2838,Z2838⟩⟩,⟨⟨(R u75 Z539 75),Z4006,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R Z1490 u21 21),Z5140,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2253 48),(R (R Z6482 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u116 Z3087 116),Z7453,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R Z720 u74 74),Z4266,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1643 96),Z5473,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2363 48),(R Z6762 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3264,Z7605,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z158,Z3553,Z158,Z158⟩,⟨Z1138,Z4606,Z1138,Z1138⟩,⟨(R u98 Z1963 98),(R Z5962 u74 74),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u116 Z2662 116),(R Z6990 u89 89),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z336,Z3821,Z336,Z336⟩,⟨(R (R Z1354 u74 74) u89 89),Z4923,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2110,Z6295,Z2110,Z2110⟩,⟨(R u50 Z2957 50),(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z565,Z4070,Z565,Z565⟩,⟨(R u32 Z1532 32),Z5184,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),Z6588,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3134,(R (R Z7503 u21 21) u85 85),Z3134,Z3134⟩⟩,⟨⟨Z765,Z4334,Z765,Z765⟩,⟨(R u98 Z1749 98),Z5564,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2405 48),(R (R Z6806 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3325,(R (R (R Z7655 u21 21) u85 85) u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3615,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1184,Z4674,Z1184,Z1184⟩,⟨Z2006,(R Z6034 u74 74),Z2006,Z2006⟩,⟨(R u50 Z2746 50),(R (R Z7083 u21 21) u85 85),(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z375,Z3860,Z375,Z375⟩,⟨(R u75 Z1403 75),Z5060,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2168,Z6398,Z2168,Z2168⟩,⟨(R Z2998 u114 114),(R Z7270 u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4138,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),Z5253,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2314,Z6652,Z2314,Z2314⟩,⟨Z3166,Z7532,Z3166,Z3166⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4398,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1813 u97 97),Z5694,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2437 112),Z6853,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3384,(R (R (R Z7678 u21 21) u85 85) u118 118),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z267,Z3665,Z267,Z267⟩,⟨(R u32 Z1215 32),Z4734,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2025,Z6114,Z2025,Z2025⟩,⟨Z2815,(R (R Z7117 u21 21) u85 85),Z2815,Z2815⟩⟩,⟨⟨Z404,Z3879,Z404,Z404⟩,⟨(R u96 Z1440 96),Z5097,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2226,(R (R Z6460 u21 21) u85 85),Z2226,Z2226⟩,⟨Z3046,Z7419,Z3046,Z3046⟩⟩,⟨⟨Z668,Z4202,Z668,Z668⟩,⟨(R u96 Z1605 96),Z5304,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2341,(R Z6726 u118 118),Z2341,Z2341⟩,⟨Z3234,(R Z7559 u118 118),Z3234,Z3234⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4462,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1857 98),Z5743,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u112 Z2477 112),(R Z6903 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3436,(R Z7705 u89 89),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3501,Z7791,(R u65 Z115 65)⟩,⟨(R u116 Z1024 116),Z4558,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1920 u97 97),Z5868,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R (R u50 (R Z2548 u34 34) 50) u52 52),(R (R Z6959 u21 21) u85 85),(R (R u50 (R Z2548 u34 34) 50) u52 52),(R (R u50 (R Z2548 u34 34) 50) u52 52)⟩⟩,⟨⟨Z309,Z3726,Z309,Z309⟩,⟨Z1307,Z4854,Z1307,Z1307⟩,⟨(R u112 Z2067 112),(R Z6182 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2865 u52 52),(R Z7206 u74 74),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R u75 Z545 75),Z4022,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5144,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),(R (R Z6488 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u116 Z3098 116),Z7464,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z738,Z4282,Z738,Z738⟩,⟨(R u96 Z1647 96),Z5502,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2377 112),Z6791,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7627,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3560,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4622,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1978,(R (R Z5982 u21 21) u85 85),Z1978,Z1978⟩,⟨(R u116 Z2673 116),(R Z7029 u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z346,Z3827,Z346,Z346⟩,⟨(R (R Z1358 u74 74) u89 89),Z4930,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2131 u97 97),Z6315,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u50 Z2964 50),(R (R (R Z7237 u21 21) u74 74) u85 85),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R Z590 u11 11),Z4090,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1546 96),Z5192,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2301,Z6600,Z2301,Z2301⟩,⟨Z3145,(R (R Z7508 u21 21) u85 85),Z3145,Z3145⟩⟩,⟨⟨Z770,Z4350,Z770,Z770⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5582,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2409 48),(R (R Z6822 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3331,(R (R Z7659 u21 21) u85 85),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3619,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1195 u85 85),Z4690,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2013,Z6048,Z2013,Z2013⟩,⟨Z2750,(R (R Z7095 u21 21) u85 85),Z2750,Z2750⟩⟩,⟨⟨Z380,Z3864,Z380,Z380⟩,⟨(R Z1408 u89 89),Z5064,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2185 u74 74),(R (R Z6404 u21 21) u85 85),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3009,(R Z7400 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z650,Z4154,Z650,Z650⟩,⟨(R u32 Z1577 32),Z5261,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2327,(R Z6688 u118 118),Z2327,Z2327⟩,⟨Z3182,Z7537,Z3182,Z3182⟩⟩,⟨⟨Z897,Z4414,Z897,Z897⟩,⟨Z1818,Z5704,Z1818,Z1818⟩,⟨(R u48 Z2458 48),Z6861,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3394,(R (R Z7682 u21 21) u85 85),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z276,Z3672,Z276,Z276⟩,⟨(R u32 Z1221 32),Z4754,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2029,(R (R Z6121 u21 21) u85 85),Z2029,Z2029⟩,⟨Z2822,(R Z7125 u89 89),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z450 65),Z3883,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1450 96),Z5104,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2230 75),(R (R Z6465 u21 21) u85 85),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3050,(R (R Z7426 u21 21) u85 85),Z3050,Z3050⟩⟩,⟨⟨Z676,Z4218,Z676,Z676⟩,⟨Z1624,Z5312,Z1624,Z1624⟩,⟨Z2345,(R Z6737 u89 89),Z2345,Z2345⟩,⟨Z3249,Z7564,Z3249,Z3249⟩⟩,⟨⟨Z968,Z4482,Z968,Z968⟩,⟨(R u116 Z1863 116),Z5748,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2481 112),(R Z6908 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3445,(R Z7711 u89 89),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3454,(R (R Z7726 u89 89) u118 118),(R u65 Z26 65)⟩,⟨Z990,Z4510,Z990,Z990⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5794,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2487 112),(R Z6941 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z287,Z3684,Z287,Z287⟩,⟨(R u96 Z1238 96),Z4763,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z6140,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2831,(R Z7153 u118 118),Z2831,Z2831⟩⟩,⟨⟨Z477,Z3978,Z477,Z477⟩,⟨(R u96 Z1458 96),Z5120,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2235 75),(R (R (R Z6474 u21 21) u85 85) u118 118),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3073 u52 52),(R (R Z7432 u21 21) u85 85),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z694,Z4238,Z694,Z694⟩,⟨(R u32 Z1631 32),Z5417,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2350 48),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3255,(R (R Z7571 u21 21) u85 85),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3512,Z7813,(R u65 Z126 65)⟩,⟨(R u116 Z1034 116),Z4578,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1946 u34 34),(R Z5887 u74 74),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2612 113),(R (R (R Z6977 u21 21) u85 85) u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3760,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1315,Z4910,Z1315,Z1315⟩,⟨(R u112 Z2076 112),(R Z6202 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2921 113),(R Z7213 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u75 Z557 75),Z4042,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1519,Z5158,Z1519,Z1519⟩,⟨(R u112 Z2274 112),(R Z6524 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3115,Z7492,Z3115,Z3115⟩⟩,⟨⟨(R Z747 u11 11),Z4302,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1652 96),Z5529,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2388 112),Z6797,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3317,(R (R (R (R Z7638 u21 21) u85 85) u89 89) u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z173,Z3579,Z173,Z173⟩,⟨Z1155,Z4642,Z1155,Z1155⟩,⟨Z1993,Z6014,Z1993,Z1993⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z7045 u74 74),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z351,Z3832,Z351,Z351⟩,⟨Z1371,Z5001,Z1371,Z1371⟩,⟨Z2146,Z6344,Z2146,Z2146⟩,⟨Z2985,(R Z7257 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z618,Z4110,Z618,Z618⟩,⟨(R u96 Z1557 96),Z5221,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2306,Z6618,Z2306,Z2306⟩,⟨Z3153,(R Z7514 u89 89),Z3153,Z3153⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4370,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5603,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2430 112),(R (R Z6828 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3341,(R (R Z7665 u21 21) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3647,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1200 u85 85),Z4710,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2018,Z6070,Z2018,Z2018⟩,⟨Z2795,(R (R Z7109 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨Z391,Z3872,Z391,Z391⟩,⟨(R u32 Z1420 32),Z5069,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2203,Z6446,Z2203,Z2203⟩,⟨Z3031,Z7409,Z3031,Z3031⟩⟩,⟨⟨Z658,Z4174,Z658,Z658⟩,⟨(R u32 Z1582 32),Z5266,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2334,Z6712,Z2334,Z2334⟩,⟨Z3207,Z7545,Z3207,Z3207⟩⟩,⟨⟨Z920,Z4434,Z920,Z920⟩,⟨(R u98 Z1846 98),Z5721,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u48 Z2469 48),(R (R Z6889 u21 21) u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3413,(R (R Z7687 u21 21) u85 85),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3462,Z7772,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z1014 u52 52),Z4526,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1901,Z5833,Z1901,Z1901⟩,⟨(R u113 Z2515 113),Z6951,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z294 u66 66),Z3704,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1245 96),Z4778,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),Z6156,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2835,(R Z7165 u118 118),Z2835,Z2835⟩⟩,⟨⟨(R Z482 u9 9),Z3994,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨Z1482,Z5137,Z1482,Z1482⟩,⟨(R u48 Z2247 48),(R (R Z6478 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u116 Z3080 116),(R Z7437 u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z706,Z4254,Z706,Z706⟩,⟨(R u32 Z1638 32),Z5453,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2360 48),(R Z6757 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3260,(R (R Z7576 u21 21) u85 85),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,Z4594,Z1114,Z1114⟩,⟨(R u98 Z1955 98),Z5956,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u113 Z2616 113),(R (R Z6981 u21 21) u85 85),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z333,Z3764,Z333,Z333⟩,⟨Z1333,Z4916,Z1333,Z1333⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6226 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2933 113),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u75 Z562 75),Z4058,(R u75 Z562 75),(R u75 Z562 75)⟩,⟨(R u32 Z1523 32),Z5176,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2281 112),Z6572,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7498,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u75 Z762 75),Z4322,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1656 96),Z5540,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2402 48),Z6803,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3322,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z186,Z3596,Z186,Z186⟩,⟨Z1173,Z4662,Z1173,Z1173⟩,⟨Z2001,Z6022,Z2001,Z2001⟩,⟨(R u113 Z2724 113),Z7073,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z356,Z3857,Z356,Z356⟩,⟨(R u75 Z1394 75),Z5057,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u98 Z2164 98),Z6373,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z2994 u114 114),(R Z7264 u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z634,Z4126,Z634,Z634⟩,⟨(R u96 Z1561 96),Z5236,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2311,Z6642,Z2311,Z2311⟩,⟨Z3157,(R Z7520 u89 89),Z3157,Z3157⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4386,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1798,Z5671,Z1798,Z1798⟩,⟨(R u112 Z2434 112),(R Z6836 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3355,(R (R Z7670 u21 21) u85 85),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z262,Z3656,Z262,Z262⟩,⟨(R u32 Z1209 32),Z4726,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2022,Z6100,Z2022,Z2022⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z7114 u21 21) u85 85),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z400,Z3876,Z400,Z400⟩,⟨(R u32 Z1430 32),Z5077,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2219 75),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3042,Z7414,Z3042,Z3042⟩⟩,⟨⟨Z665,Z4190,Z665,Z665⟩,⟨(R u96 Z1602 96),Z5293,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2338,(R (R Z6719 u21 21) u85 85),Z2338,Z2338⟩,⟨Z3222,Z7550,Z3222,Z3222⟩⟩,⟨⟨Z936,Z4450,Z936,Z936⟩,⟨(R u116 Z1852 116),Z5730,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2474 112),Z6897,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3420,(R Z7701 u89 89),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3467,Z7781,(R u1 Z40 1)⟩,⟨Z1021,Z4542,Z1021,Z1021⟩,⟨Z1917,Z5852,Z1917,Z1917⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6956,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨(R Z299 u66 66),Z3716,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4812,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),Z6168,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2839,(R (R (R Z7190 u21 21) u74 74) u85 85),Z2839,Z2839⟩⟩,⟨⟨(R u75 Z541 75),Z4010,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨Z1502,Z5141,Z1502,Z1502⟩,⟨(R u48 Z2254 48),(R (R Z6483 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u116 Z3092 116),Z7454,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z721,Z4270,Z721,Z721⟩,⟨(R u96 Z1644 96),Z5484,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2364 48),(R Z6763 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7608,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z159,Z3555,Z159,Z159⟩,⟨(R Z1142 u85 85),Z4610,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u98 Z1968 98),(R Z5964 u74 74),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u116 Z2664 116),(R Z7004 u118 118),(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z340,Z3823,Z340,Z340⟩,⟨(R Z1355 u89 89),Z4924,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2115,(R (R Z6301 u21 21) u85 85),Z2115,Z2115⟩,⟨Z2958,(R (R (R Z7234 u21 21) u74 74) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z579,Z4074,Z579,Z579⟩,⟨(R u32 Z1533 32),Z5185,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2292,Z6590,Z2292,Z2292⟩,⟨Z3135,(R (R Z7504 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨Z766,Z4338,Z766,Z766⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5565,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2406 48),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3326,(R (R Z7656 u21 21) u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3616,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1191,Z4678,Z1191,Z1191⟩,⟨Z2007,(R Z6035 u74 74),Z2007,Z2007⟩,⟨(R u50 Z2747 50),Z7086,(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨Z377,Z3861,Z377,Z377⟩,⟨Z1404,Z5061,Z1404,Z1404⟩,⟨(R u98 Z2170 98),Z6400,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2999,(R Z7275 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4142,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1574 32),Z5258,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2315,(R Z6680 u118 118),Z2315,Z2315⟩,⟨Z3175,(R Z7534 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z883,Z4402,Z883,Z883⟩,⟨(R Z1814 u97 97),Z5696,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2453,Z6854,Z2453,Z2453⟩,⟨Z3385,(R (R (R Z7679 u21 21) u85 85) u118 118),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3666,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u32 Z1216 32),Z4743,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2026,Z6115,Z2026,Z2026⟩,⟨Z2817,(R Z7119 u89 89),Z2817,Z2817⟩⟩,⟨⟨Z405,Z3880,Z405,Z405⟩,⟨(R u96 Z1444 96),Z5100,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2227,(R (R Z6461 u21 21) u85 85),Z2227,Z2227⟩,⟨Z3047,Z7422,Z3047,Z3047⟩⟩,⟨⟨Z669,Z4206,Z669,Z669⟩,⟨(R u96 Z1606 96),Z5305,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2342,(R Z6731 u74 74),Z2342,Z2342⟩,⟨Z3235,(R Z7560 u118 118),Z3235,Z3235⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4466,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z5744,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u112 Z2478 112),(R Z6904 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3437,(R Z7708 u89 89),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3503,Z7792,(R u75 (R u65 Z116 65) 75)⟩,⟨(R u116 Z1025 116),Z4562,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1922 u97 97),Z5870,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z310,Z3735,Z310,Z310⟩,⟨Z1309,Z4900,Z1309,Z1309⟩,⟨(R u112 Z2070 112),(R Z6184 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2866 u52 52),(R Z7207 u74 74),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R u75 Z548 75),Z4026,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R Z1515 u89 89),Z5145,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2261 48),(R (R Z6489 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3101,Z7467,Z3101,Z3101⟩⟩,⟨⟨Z739,Z4286,Z739,Z739⟩,⟨(R u96 Z1648 96),Z5505,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2378 112),Z6792,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7629,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3561,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R (R Z1146 u85 85) u118 118),Z4626,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1984,Z5996,Z1984,Z1984⟩,⟨(R u116 Z2674 116),Z7032,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z347,Z3828,Z347,Z347⟩,⟨(R Z1359 u74 74),Z4932,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2133 u97 97),Z6324,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2965,(R (R Z7239 u74 74) u89 89),Z2965,Z2965⟩⟩,⟨⟨Z591,Z4094,Z591,Z591⟩,⟨(R u96 Z1547 96),Z5197,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2302,Z6602,Z2302,Z2302⟩,⟨Z3147,(R (R Z7509 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨Z774,Z4354,Z774,Z774⟩,⟨Z1765,Z5583,Z1765,Z1765⟩,⟨(R u48 Z2410 48),(R (R (R Z6824 u21 21) u85 85) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3333,(R (R Z7660 u21 21) u85 85),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3620,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1196 u85 85),Z4694,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2014,Z6050,Z2014,Z2014⟩,⟨(R u50 Z2751 50),Z7098,(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨Z382,Z3866,Z382,Z382⟩,⟨Z1413,Z5065,Z1413,Z1413⟩,⟨Z2189,Z6418,Z2189,Z2189⟩,⟨Z3018,Z7402,Z3018,Z3018⟩⟩,⟨⟨Z651,Z4158,Z651,Z651⟩,⟨(R u32 Z1578 32),Z5262,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2328,Z6702,Z2328,Z2328⟩,⟨Z3184,Z7539,Z3184,Z3184⟩⟩,⟨⟨(R u50 Z898 50),Z4418,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1827,Z5705,Z1827,Z1827⟩,⟨(R u48 Z2460 48),(R Z6877 u118 118),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3395,(R (R Z7683 u21 21) u85 85),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z277,Z3675,Z277,Z277⟩,⟨(R u96 Z1229 96),Z4755,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2030,(R (R Z6122 u21 21) u85 85),Z2030,Z2030⟩,⟨Z2823,Z7141,Z2823,Z2823⟩⟩,⟨⟨Z470,Z3884,Z470,Z470⟩,⟨(R u96 Z1451 96),Z5107,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2231 75),(R (R Z6466 u21 21) u85 85),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3051,(R (R Z7427 u21 21) u85 85),Z3051,Z3051⟩⟩,⟨⟨Z677,Z4222,Z677,Z677⟩,⟨(R u32 Z1627 32),Z5332,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2346,Z6744,Z2346,Z2346⟩,⟨Z3250,Z7565,Z3250,Z3250⟩⟩,⟨⟨Z985,Z4490,Z985,Z985⟩,⟨(R u116 Z1864 116),Z5749,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2482 112),(R Z6909 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3446,(R (R Z7713 u89 89) u118 118),Z3446,Z3446⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37249 ok37249)
