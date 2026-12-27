import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s34305 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3244363) (lf 7231871364596804927524) (lf 286731)) (node (lf 1324087980348203042) (lf 8043618169236979400728) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 119310502125765) (lf 9127862280) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621361844068098088) (lf 9002956938666584981512) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 95118293082253) (lf 3539321) (lf 13288439878) (lf 95118293082253)) (node (lf 1433647) (lf 9298239962830412316700) (lf 1433647) (lf 1433647)) (node (lf 5436448785) (lf 141298250317844) (lf 5436448785) (lf 5436448785)) (node (lf 1684415537855774774) (lf 891790796242714638) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 30238650343447) (lf 774711497837576227) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107986675685179542) (lf 9298140892434703007788) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 119311441748167) (lf 882796797234806822) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056893) (lf 84669777526804) (lf 1056893) (lf 1056893))) (node (node (lf 51129237020685) (lf 5756068777307456864272) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114325167) (lf 9372026963314640552008) (lf 17114325167) (lf 17114325167)) (node (lf 8389369933) (lf 141303753916526) (lf 8389369933) (lf 8389369933)) (node (lf 3440925) (lf 134150485868566) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134926016521) (lf 3539285) (lf 882795694300626980) (lf 40134926016521)) (node (lf 89462576903014139050622984) (lf 9372062965723380514840) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8560262142083443769480) (lf 141296639574028) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1639378441600868428) (lf 882782497342128140) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 43432789811215) (lf 3539327) (lf 901228) (lf 43432789811215)) (node (lf 3288719377) (lf 9297996769550045495326) (lf 3288719377) (lf 3288719377)) (node (lf 50033618231379) (lf 17247862804) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445145505848) (lf 693632415322816526) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 118209782145171) (lf 1080958476085461027) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622761) (lf 9298086853637220974644) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 13288611910) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326211) (lf 16375513108) (lf 3326211) (lf 3326211))) (node (node (lf 52228882915351) (lf 9371720687753653223440) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548449) (lf 9298122896727891165262) (lf 1548449) (lf 1548449)) (node (lf 6376087631) (lf 7305550239107557474312) (lf 6376087631) (lf 6376087631)) (node (lf 3227943) (lf 738675008666370074) (lf 3227943) (lf 3227943)))) (node (node (node (lf 900803498022609028) (lf 3211625) (lf 11140972582) (lf 900803498022609028)) (node (lf 128104447385737) (lf 7379454319987958022172) (lf 128104447385737) (lf 128104447385737)) (node (lf 7315496973) (lf 141296640311308) (lf 7315496973) (lf 7315496973)) (node (lf 111225898279995991730552880) (lf 8559982881516640485388) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 927837191354310794) (lf 1116971880478433296) (lf 1098993765584830546) (lf 927837191354310794)) (node (lf 1482805) (lf 9372080983420424912926) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 1157559254720086038) (lf 64327135158293) (lf 64327135158293)) (node (lf 1702429936633724986) (lf 9530343438) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 7969822190145161576584) (lf 1135007169977434147) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094074909) (lf 9371909859828724056118) (lf 4094074909) (lf 4094074909)) (node (lf 16711885015) (lf 141300398391364) (lf 16711885015) (lf 16711885015)) (node (lf 3326221) (lf 1099005860212703252) (lf 3326221) (lf 3326221))) (node (node (lf 122606218043535) (lf 9298239956233342550032) (lf 122606218043535) (lf 122606218043535)) (node (lf 112713432342661) (lf 9372062999808240975958) (lf 112713432342661) (lf 112713432342661)) (node (lf 14966972575) (lf 675614719083724808) (lf 14966972575) (lf 14966972575)) (node (lf 3391797) (lf 10335666202) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1269899) (lf 3482023) (lf 1044926380397887526) (lf 1269899)) (node (lf 102266259734666) (lf 9150422815860589019164) (lf 102266259734666) (lf 102266259734666)) (node (lf 7449731087) (lf 882794047180668942) (lf 7449731087) (lf 7449731087)) (node (lf 139104933028021) (lf 107761535320076) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674638256168252850316) (lf 711654505380560924) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65424767508519) (lf 9150566937645734903848) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098997070630109380) (lf 141297579933722) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69827243728991) (lf 1098956382189486094) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 120407060603027) (lf 981897974504865827) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341815) (lf 8855401027962940342330) (lf 4228341815) (lf 4228341815)) (node (lf 8255135771) (lf 141301337915474) (lf 8255135771) (lf 8255135771)) (node (lf 3211543) (lf 738672809643114518) (lf 3211543) (lf 3211543))) (node (node (lf 29140078370853) (lf 8043492068447412797464) (lf 29140078370853) (lf 29140078370853)) (node (lf 117661570236615) (lf 17247862817) (lf 117661570236615) (lf 117661570236615)) (node (lf 1810641) (lf 7305658325498614562824) (lf 1810641) (lf 1810641)) (node (lf 3260741) (lf 945840591391571994) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 9002758795676143108132) (lf 1204363)) (node (lf 11678318759) (lf 8043681219631762702360) (lf 11678318759) (lf 11678318759)) (node (lf 128107668906183) (lf 945844441561317384) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803241) (lf 5682236762817187397644) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 112710479093893) (lf 3277179) (lf 13288554566) (lf 112710479093893)) (node (lf 11142328850567662002190) (lf 6715371534432717832222) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 101553901283135817486237712) (lf 1318932) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140204310192311) (lf 7231799294908138962958) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1252030385236410391) (lf 963862685005709347) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 3825655861) (lf 9372080991117006307372) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 1044926383820439590) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105597) (lf 90167335747604) (lf 2105597) (lf 2105597))) (node (node (lf 85837127663781805736280076) (lf 7895891089861657165840) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516145) (lf 9298122895628379537484) (lf 516145) (lf 516145)) (node (lf 14832853197) (lf 135250735743094) (lf 14832853197) (lf 14832853197)) (node (lf 3408159) (lf 945838392502534166) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1188989886728962057) (lf 3440993) (lf 945846088949710884) (lf 1188989886728962057)) (node (lf 101716168335525) (lf 6715326497336932417564) (lf 101716168335525) (lf 101716168335525)) (node (lf 6107537419) (lf 738678858970333196) (lf 6107537419) (lf 6107537419)) (node (lf 69826572574799) (lf 76973196083212) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9961593097067841052682) (lf 756683904920084496) (lf 16375513198) (lf 9961593097067841052682)) (node (lf 7583703081) (lf 8043699237328807100446) (lf 7583703081) (lf 7583703081)) (node (lf 185823505596499) (lf 141303753916436) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905775456473) (lf 90169483231246) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 963870386017198226) (lf 837765192095219747) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16711622825) (lf 9372080995515052818484) (lf 16711622825) (lf 16711622825)) (node (lf 5973401685) (lf 17248878696) (lf 5973401685) (lf 5973401685)) (node (lf 3482023) (lf 107759387836436) (lf 3482023) (lf 3482023))) (node (node (lf 34636696838159) (lf 9371765723749927010320) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105529) (lf 9371927887421373104206) (lf 2105529) (lf 2105529)) (node (lf 6376054815) (lf 675614712372822024) (lf 6376054815) (lf 6376054815)) (node (lf 3424553) (lf 7231871359099246788634) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1138699) (lf 3244397) (lf 8560172046994641551398) (lf 1138699)) (node (lf 8560118005452542083208) (lf 8043555121041219354652) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912724033677) (lf 141296640409612) (lf 114912724033677) (lf 114912724033677)) (node (lf 140753663295664) (lf 693631316616495116) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 44531361898509) (lf 711652306357305368) (lf 44531361898509) (lf 44531361898509)) (node (lf 11363716799950966136852) (lf 9371765736944066543656) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327135043605) (lf 747686059164614682) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727732019261) (lf 9530458126) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 32437673631771) (lf 963872580610506787) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107741) (lf 9372062982216054931510) (lf 8389107741) (lf 8389107741)) (node (lf 14564368537) (lf 107762945048644) (lf 14564368537) (lf 14564368537)) (node (lf 3293455) (lf 8188166164) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 5829873772398985314328) (lf 1318945) (lf 1318945)) (node (lf 954875284611965060) (lf 9372026973210245202010) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 761945) (lf 7748326140072920563720) (lf 761945) (lf 761945)) (node (lf 3391803) (lf 7305793443383040573466) (lf 3391803) (lf 3391803)))) (node (node (node (lf 42334217707533) (lf 3277173) (lf 91267653287974) (lf 42334217707533)) (node (lf 59926403915789) (lf 7600977378459460927516) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609439662223) (lf 1157540562485264398) (lf 122609439662223) (lf 122609439662223)) (node (lf 138555110105268) (lf 9396125708) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 14161207443) (lf 900805692213190684) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544570728470) (lf 9372062974519473537064) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 48934106587207) (lf 11006910500) (lf 48934106587207) (lf 48934106587207)) (node (lf 69826975227999) (lf 10066509844) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 102815008776331) (lf 1135023662652096547) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228309023) (lf 9150566947541339553850) (lf 4228309023) (lf 4228309023)) (node (lf 999920078253867162) (lf 141302814310504) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326231) (lf 7748380190965030502422) (lf 3326231) (lf 3326231))) (node (node (lf 1315079681447600162) (lf 7822176175558769311768) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1646665) (lf 1157502079175065608) (lf 1646665) (lf 1646665)) (node (lf 2105561) (lf 107761266884616) (lf 2105561) (lf 2105561)) (node (lf 3211591) (lf 945840592331096090) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 13221568645) (lf 3162451) (lf 115459727441956) (lf 13221568645)) (node (lf 26940786663461) (lf 8043708241229526974488) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 141296371859464) (lf 114912455598217) (lf 114912455598217)) (node (lf 136355549880488) (lf 7231763265011608305676) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 7526974222789667537028) (lf 3416479) (lf 134154512400466) (lf 7526974222789667537028)) (node (lf 97318524477583) (lf 6862963501421172195358) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448465) (lf 107762944606228) (lf 14027448465) (lf 14027448465)) (node (lf 136356019486902) (lf 6051225688587089690638) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 87421443301523) (lf 819749693805658147) (lf 87421443301523) (lf 87421443301523)) (node (lf 8120639541) (lf 9371864819434403758126) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631447) (lf 1157560355305472038) (lf 122609976631447) (lf 122609976631447)) (node (lf 3187075) (lf 91266847391764) (lf 3187075) (lf 3187075))) (node (node (lf 121508719730843) (lf 6862891436130552741904) (lf 121508719730843) (lf 121508719730843)) (node (lf 96718788214909369626001440) (lf 9298239989218691383372) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 6124949611188743929864) (lf 16980353237) (lf 16980353237)) (node (lf 3178789) (lf 82471560249366) (lf 3178789) (lf 3178789)))) (node (node (node (lf 92919001325701) (lf 3539297) (lf 90167336337444) (lf 92919001325701)) (node (lf 128104984289447) (lf 7822131141761518780444) (lf 128104984289447) (lf 128104984289447)) (node (lf 181424653697034) (lf 17248124940) (lf 181424653697034) (lf 181424653697034)) (node (lf 1648386740367253582) (lf 675616917167456268) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 96217938927759) (lf 819734300642795536) (lf 16375562356) (lf 96217938927759)) (node (lf 11879702673) (lf 8043735266125826129950) (lf 11879702673) (lf 11879702673)) (node (lf 119861130461395) (lf 10805755926) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445854497302006923448) (lf 9076536752677232869390) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 13745439023113) (lf 1116988373152940067) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107355) (lf 9371864823832450269238) (lf 12685107355) (lf 12685107355)) (node (lf 5973385289) (lf 17248977012) (lf 5973385289) (lf 5973385289)) (node (lf 3178761) (lf 107760327360532) (lf 3178761) (lf 3178761))) (node (node (lf 86441664234464075638292494) (lf 8043681215233716191248) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 9445588753034933305504) (lf 9372081009808703979598) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070935) (lf 891787497707831304) (lf 14967070935) (lf 14967070935)) (node (lf 3375405) (lf 747682207921127450) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1812062219) (lf 3211631) (lf 891803992932794406) (lf 1812062219)) (node (lf 11745468555) (lf 9371756723147742019612) (lf 11745468555) (lf 11745468555)) (node (lf 114362968211596) (lf 725162012908371982) (lf 114362968211596) (lf 114362968211596)) (node (lf 68727597867061) (lf 91268860657676) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 82209907429036952849072136) (lf 837753097467224088) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 103366442524836) (lf 9150422822457658785832) (lf 103366442524836) (lf 103366442524836)) (node (lf 134704738771155) (lf 882794047985975322) (lf 134704738771155) (lf 134704738771155)) (node (lf 114852675792889672121417788) (lf 882783599672721422) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 50031738724379) (lf 1135017065582231587) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091067) (lf 8855355991966666555450) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 108862456561734) (lf 1794139) (lf 1794139)) (node (lf 3457297) (lf 84672461881366) (lf 3457297) (lf 3457297))) (node (node (lf 270353) (lf 7379400274593406222360) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 9298276037806919712880) (lf 1630279) (lf 1630279)) (node (lf 729121) (lf 9076491713382424199176) (lf 729121) (lf 729121)) (node (lf 3440961) (lf 882790197547794458) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9887797121271134789642) (lf 3277175) (lf 127556503011396) (lf 9887797121271134789642)) (node (lf 11879686309) (lf 8043735265026314502172) (lf 11879686309) (lf 11879686309)) (node (lf 122059751022734) (lf 141296774529038) (lf 122059751022734) (lf 122059751022734)) (node (lf 2023543) (lf 9396240396) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 1144000075715076124) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669479) (lf 7600977387255553949740) (lf 135802102669479) (lf 135802102669479)) (node (lf 65427317907539) (lf 1044925284308811812) (lf 65427317907539) (lf 65427317907539)) (node (lf 115457138711701987074490430) (lf 82471559544852) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8043492070650799079562) (lf 1144031961552699427) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325111) (lf 9298239979323086733370) (lf 12819325111) (lf 12819325111)) (node (lf 122060489244826) (lf 127554154348648) (lf 122060489244826) (lf 122060489244826)) (node (lf 3490073) (lf 9002758787979561713686) (lf 3490073) (lf 3490073))) (node (node (lf 99517413499013) (lf 8043555118842196099096) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 141296371138568) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445732885817342951584) (lf 9127690248) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3342663) (lf 1044919784133427226) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 882795696314450053) (lf 3293523) (lf 134151425392676) (lf 882795696314450053)) (node (lf 57727112241161) (lf 8855419023669752184856) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 725157614727577612) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68727060930637) (lf 639588120148426764) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7527046286980976582788) (lf 3359103) (lf 15570157672) (lf 7527046286980976582788)) (node (lf 105015105872015) (lf 8043600158137004769310) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948553) (lf 115459526115348) (lf 16174948553) (lf 16174948553)) (node (lf 66528440393833) (lf 7305604285601620901902) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 118208171548823) (lf 927836086473162787) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639157) (lf 9372080992216517935150) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 13154394180) (lf 135804653068487) (lf 135804653068487)) (node (lf 3252619) (lf 14093533204) (lf 3252619) (lf 3252619))) (node (node (lf 990895282853224588) (lf 7379409277394614468624) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564833) (lf 9372081008709192351820) (lf 1564833) (lf 1564833)) (node (lf 16980353181) (lf 5682236760618164142088) (lf 16980353181) (lf 16980353181)) (node (lf 3309861) (lf 7305649328194964455450) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110511187435657) (lf 3260771) (lf 108862791794726) (lf 110511187435657)) (node (lf 97318121808009) (lf 9150296715071022415900) (lf 97318121808009) (lf 97318121808009)) (node (lf 7315529805) (lf 1157540562351046668) (lf 7315529805) (lf 7315529805)) (node (lf 1974385) (lf 84671790792716) (lf 1974385) (lf 1974385))) (node (node (lf 113811198828687) (lf 954842291477176336) (lf 1107993268660912196) (lf 113811198828687)) (node (lf 16174686381) (lf 9298140884738121613342) (lf 16174686381) (lf 16174686381)) (node (lf 119861130453138) (lf 1157540563022135318) (lf 119861130453138) (lf 119861130453138)) (node (lf 68727731871803) (lf 107761669537806) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 84628054252200188107194376) (lf 918833285130780707) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124085) (lf 9298086854736732602422) (lf 4094124085) (lf 4094124085)) (node (lf 5973286937) (lf 2105466) (lf 5973286937) (lf 5973286937)) (node (lf 3326217) (lf 1098987168514752532) (lf 3326217) (lf 3326217))) (node (node (lf 87421577519247) (lf 9371864802941729341456) (lf 87421577519247) (lf 87421577519247)) (node (lf 178125984563269) (lf 9298140915524447191126) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967038159) (lf 1098953083653881864) (lf 14967038159) (lf 14967038159)) (node (lf 3359023) (lf 108861986488346) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10403029131) (lf 3309935) (lf 945847188461338662) (lf 10403029131)) (node (lf 12550791307) (lf 7379535384781250838556) (lf 12550791307) (lf 12550791307)) (node (lf 1695823) (lf 9529729038) (lf 1695823) (lf 1695823)) (node (lf 1675407239156768820) (lf 747674511205515276) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 114908697059469) (lf 954846689523687448) (lf 114908697059469) (lf 114908697059469)) (node (lf 134153036538020) (lf 9371864816135868874792) (lf 134153036538020) (lf 134153036538020)) (node (lf 134704738771141) (lf 1157552657918656538) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153060609204125884) (lf 891790798793261070) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 87421711769747) (lf 1080976068271767587) (lf 87421711769747) (lf 87421711769747)) (node (lf 12684992669) (lf 9371873833230728282170) (lf 12684992669) (lf 12684992669)) (node (lf 6376087579) (lf 1157559257941311558) (lf 6376087579) (lf 6376087579)) (node (lf 3277077) (lf 693636814174634006) (lf 3277077) (lf 3277077))) (node (node (lf 1319057) (lf 6198817661073102192664) (lf 1319057) (lf 1319057)) (node (lf 179226167279687) (lf 10805583892) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827025) (lf 7748371176069194350600) (lf 1827025) (lf 1827025)) (node (lf 3547567) (lf 891797395997245466) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112710479093899) (lf 3424633) (lf 135253084520516) (lf 112710479093899)) (node (lf 12684992653) (lf 8855419025868775440412) (lf 12684992653) (lf 12684992653)) (node (lf 7583965263) (lf 88520752545812) (lf 7583965263) (lf 7583965263)) (node (lf 69826975031351) (lf 693632409685622798) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1243039678521868309) (lf 981871586225446942) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 135801968320663) (lf 9371900847131911159852) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003799) (lf 90170759004196) (lf 65426781003799) (lf 65426781003799)) (node (lf 140754602934462) (lf 891797393312530452) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 8043618172539877081226) (lf 1135039055815114787) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819292335) (lf 9371873840927309676616) (lf 12819292335) (lf 12819292335)) (node (lf 6241869853) (lf 141303753916524) (lf 6241869853) (lf 6241869853)) (node (lf 3293467) (lf 115458787917846) (lf 3293467) (lf 3293467))) (node (node (lf 98967590576260) (lf 7379517368183718068248) (lf 98967590576260) (lf 98967590576260)) (node (lf 57729796874249) (lf 738678858701897736) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642281) (lf 9127804936) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490121) (lf 1107970178648227866) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 17314365450) (lf 3260747) (lf 7305658340891777351716) (lf 17314365450)) (node (lf 100617059377319) (lf 7527172385566955733016) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147973) (lf 882794046778015752) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621357445551554600) (lf 74774978854920) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 112710479126669) (lf 3187075) (lf 13288456262) (lf 112710479126669)) (node (lf 61026184060967) (lf 9372026939125384740892) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965257) (lf 91270269943828) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672215) (lf 1044913185855012878) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47830836387863) (lf 837761893560287267) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 9150666019036560490540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415315) (lf 1157532867514368038) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056889) (lf 1107970178647539732) (lf 1056889) (lf 1056889))) (node (node (lf 51131384569877) (lf 6346364587667236257808) (lf 51131384569877) (lf 51131384569877)) (node (lf 17114325151) (lf 9372081006510169096264) (lf 17114325151) (lf 17114325151)) (node (lf 6241755165) (lf 10805526638) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 135249997512726) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 7748524313849688014884) (lf 40134926082057)) (node (lf 89464347826477860678582280) (lf 9372080980121890029592) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443753096) (lf 725162012774154252) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1639378441600868396) (lf 891789696731086860) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 43433863553039) (lf 684626310546522128) (lf 16375513196) (lf 43433863553039)) (node (lf 3288702993) (lf 9371783745845017919518) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157846528083) (lf 10805428244) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 113643749955257345633878072) (lf 9002704740385986658318) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 118209782210711) (lf 1116987273641295907) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622745) (lf 8043744285419708792884) (lf 12416622745) (lf 12416622745)) (node (lf 8191327264458147414166) (lf 17248600134) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3350935) (lf 16509747220) (lf 3350935) (lf 3350935))) (node (node (lf 34636696870927) (lf 7379481334988652527632) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105533) (lf 9371909873022863589454) (lf 2105533) (lf 2105533)) (node (lf 8523604059) (lf 8559928836122088685576) (lf 8523604059) (lf 8523604059)) (node (lf 3260711) (lf 9076536759274302636058) (lf 3260711) (lf 3260711)))) (node (node (node (lf 900812294115631236) (lf 3309929) (lf 134151559610406) (lf 900812294115631236)) (node (lf 6789194545579406164104) (lf 8043537106642709839900) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928820162573) (lf 1157559254048997388) (lf 59928820162573) (lf 59928820162573)) (node (lf 111225898279994892218925104) (lf 693631315676971020) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1187857) (lf 1134986279256350736) (lf 115456909082706) (lf 1187857)) (node (lf 31339638464533) (lf 8855211866882985787432) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327672045637) (lf 1157560354231730198) (lf 64327672045637) (lf 64327672045637)) (node (lf 2072701) (lf 9530359822) (lf 2072701) (lf 2072701))) (node (node (lf 972878685320454280) (lf 1144014369366392867) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107765) (lf 9371927874227233570870) (lf 8389107765) (lf 8389107765)) (node (lf 14564384921) (lf 141300398407748) (lf 14564384921) (lf 14564384921)) (node (lf 3162383) (lf 127551536955412) (lf 3162383) (lf 3162383))) (node (node (lf 8191210140627843104918) (lf 9372026932528314974224) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111478853765) (lf 9372081014206750490710) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587295) (lf 6051225685288554807304) (lf 17114587295) (lf 17114587295)) (node (lf 3424565) (lf 134150754304026) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155085) (lf 3506545) (lf 91266847965222) (lf 1155085)) (node (lf 1417261) (lf 9297996768450533867548) (lf 1417261) (lf 1417261)) (node (lf 52232104501263) (lf 1157532865903755278) (lf 52232104501263) (lf 52232104501263)) (node (lf 136905641074869) (lf 108861046964236) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252850312) (lf 756690501989851164) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 34638307581975) (lf 9298239969427482083368) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269653364932) (lf 747687708901818404) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69827243728959) (lf 1107963581578444814) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 102814874558603) (lf 1080977167783411747) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228341791) (lf 9298122885732774887482) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439131) (lf 141301337931858) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227927) (lf 91269531746326) (lf 3227927) (lf 3227927))) (node (node (lf 10773132750418941878306) (lf 6715371531134182948888) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 13826064583) (lf 141303619682337) (lf 13826064583) (lf 13826064583)) (node (lf 2105565) (lf 747672312182259720) (lf 2105565) (lf 2105565)) (node (lf 3293509) (lf 945840591525789722) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 9799024772) (lf 3457357) (lf 747687706284572708) (lf 9799024772)) (node (lf 12215189671) (lf 9298059816646293913624) (lf 12215189671) (lf 12215189671)) (node (lf 119310502125705) (lf 1157540562082611208) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789159081) (lf 6051171644292049518604) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112711552835717) (lf 3309947) (lf 127557442535506) (lf 112711552835717)) (node (lf 91277957943850287122137102) (lf 7379454321087469649950) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448525) (lf 1056788) (lf 14027448525) (lf 14027448525)) (node (lf 139654621749462) (lf 675618016679084046) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 1252047977422454807) (lf 1116985074618007587) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 3825655833) (lf 7379508373079091216430) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415255) (lf 141298385125414) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105593) (lf 11140382740) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736230924) (lf 8043465042451602014224) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499769) (lf 8855419052257054507084) (lf 499769) (lf 499769)) (node (lf 16980353243) (lf 141303753949302) (lf 16980353243) (lf 16980353243)) (node (lf 3440927) (lf 9076843001849941131286) (lf 3440927) (lf 3440927)))) (node (node (node (lf 84122371432581) (lf 3473761) (lf 945846089083928612) (lf 84122371432581)) (node (lf 92919941079177) (lf 6862900449926877265948) (lf 92919941079177) (lf 92919941079177)) (node (lf 6107553803) (lf 1157515273583230988) (lf 6107553803) (lf 6107553803)) (node (lf 69826572574767) (lf 1098955282677137420) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9961593105863934074890) (lf 774698303698001936) (lf 16509747310) (lf 9961593105863934074890)) (node (lf 7583703057) (lf 8855355976573503766558) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 17247977492) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775456441) (lf 7748371179367729233934) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 963870386419859607) (lf 927837185984806947) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622809) (lf 8043618185729653817398) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 1319020) (lf 5973401673) (lf 5973401673)) (node (lf 3514795) (lf 107759522054164) (lf 3514795) (lf 3514795))) (node (node (lf 52228882882575) (lf 8043618164838932889616) (lf 52228882882575) (lf 52228882882575)) (node (lf 1450145) (lf 9298239990318203011150) (lf 1450145) (lf 1450145)) (node (lf 8523604047) (lf 693629111150739464) (lf 8523604047) (lf 8523604047)) (node (lf 3457321) (lf 7305658335394219212826) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1006739467) (lf 3309933) (lf 882796793812254758) (lf 1006739467)) (node (lf 8560118009301034123400) (lf 9371720694350722990108) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 121509793800333) (lf 78067540328462) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153054011328954544) (lf 90169349013516) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 26939175854089) (lf 756688302966595608) (lf 26939175854089) (lf 26939175854089)) (node (lf 93091568025198314593222676) (lf 7379535391378320605224) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 10335035418) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329366109) (lf 7305793436785970806798) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 50029859676187) (lf 1080966172666970147) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107381) (lf 9372080996614564446262) (lf 12685107381) (lf 12685107381)) (node (lf 16711885001) (lf 945864784204152902) (lf 16711885001) (lf 16711885001)) (node (lf 3375377) (lf 8188182548) (lf 3375377) (lf 3375377))) (node (node (lf 270367) (lf 6198808653873847435288) (lf 270367) (lf 270367)) (node (lf 112163609419908) (lf 9298276025712291807322) (lf 112163609419908) (lf 112163609419908)) (node (lf 761937) (lf 8559982879317617229832) (lf 761937) (lf 761937)) (node (lf 3350935) (lf 7748515301152875118618) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42334217805837) (lf 3309941) (lf 1098969576731738150) (lf 42334217805837)) (node (lf 11068316686594672459788) (lf 8043699236229295472668) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 122059751022790) (lf 1157552657113350158) (lf 122059751022790) (lf 122059751022790)) (node (lf 136355885252788) (lf 9396142092) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 14161240211) (lf 918820090991108124) (lf 14161240211) (lf 14161240211)) (node (lf 11437512781245968597014) (lf 9372080988917983051816) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 48934106587159) (lf 17248321572) (lf 48934106587159) (lf 48934106587159)) (node (lf 115457138711704186634747966) (lf 1044917583901540372) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 120407194820747) (lf 981902372551442467) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228243487) (lf 9298140900131284402234) (lf 4228243487) (lf 4228243487)) (node (lf 999920078253867162) (lf 141302814326888) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3408153) (lf 8560036930209727168534) (lf 3408153) (lf 3408153))) (node (node (lf 99517413531813) (lf 7895963151853741735960) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453701) (lf 1157503178686709768) (lf 44535120453701) (lf 44535120453701)) (node (lf 1777825) (lf 108860778528776) (lf 1777825) (lf 1777825)) (node (lf 3227975) (lf 1044919783193903130) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 11074117765) (lf 3195219) (lf 127554355527716) (lf 11074117765)) (node (lf 31338833174565) (lf 9298086838244058185752) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906181) (lf 141296371875848) (lf 128107668906181) (lf 128107668906181)) (node (lf 131957033337000) (lf 7305550241306580729868) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 7527046280383705464964) (lf 3473789) (lf 135254024044626) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 8043555122140730982430) (lf 12819226791) (lf 12819226791)) (node (lf 14027432137) (lf 107760797122580) (lf 14027432137) (lf 14027432137)) (node (lf 1144050661371592886) (lf 6125012664882062114830) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 100615582834835) (lf 837764092583575587) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825541145) (lf 7896134300734210031662) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164807) (lf 141298385240102) (lf 135804116164807) (lf 135804116164807)) (node (lf 3195139) (lf 91267652698132) (lf 3195139) (lf 3195139))) (node (node (lf 846764701413228684) (lf 7379400270195359711248) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564861) (lf 9372026965513663807564) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 76974940848136) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 1107967979893473302) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110511187370117) (lf 3162467) (lf 90168141643812) (lf 110511187370117)) (node (lf 101716168335497) (lf 7895918118056491204636) (lf 101716168335497) (lf 101716168335497)) (node (lf 181425459003402) (lf 882794047046451212) (lf 181425459003402) (lf 181425459003402)) (node (lf 1648386740367253550) (lf 675616918106980364) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 113811198713999) (lf 837748699420712976) (lf 945863681135755332) (lf 113811198713999)) (node (lf 16174686383) (lf 8043744273325080887326) (lf 16174686383) (lf 16174686383)) (node (lf 981902380739747986) (lf 17248206870) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9445854496202495295672) (lf 738668412401909774) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 31337759301641) (lf 1135002771930857507) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819325083) (lf 7896134305132256542774) (lf 12819325083) (lf 12819325083)) (node (lf 8120901717) (lf 16510099574) (lf 8120901717) (lf 8120901717)) (node (lf 3211529) (lf 1044943972181000212) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614550798358) (lf 9150485859658302554128) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1613893) (lf 9372026969911710318676) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 1044909887320129544) (lf 14967070927) (lf 14967070927)) (node (lf 3391789) (lf 9002758790178584969242) (lf 3391789) (lf 3391789)))) (node (node (node (lf 122891) (lf 3244399) (lf 891803993067012134) (lf 122891)) (node (lf 1433773) (lf 7379517370382741323804) (lf 1433773) (lf 1433773)) (node (lf 120960239378572) (lf 1157509776159227918) (lf 120960239378572) (lf 120960239378572)) (node (lf 66528305913909) (lf 7231871351402665394188) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82209907429036952849055752) (lf 900803493189935128) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1098981675520925860) (lf 7822320299542938452008) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 121510330785989) (lf 1157532866709061658) (lf 121510330785989) (lf 121510330785989)) (node (lf 114852675792886373586534460) (lf 9076680867865308987406) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 50031738740763) (lf 1144024264971190307) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058221) (lf 9298077849736501100602) (lf 12685058221) (lf 12685058221)) (node (lf 8255152219) (lf 141300532609094) (lf 8255152219) (lf 8255152219)) (node (lf 3490065) (lf 8559982887014198624278) (lf 3490065) (lf 3490065))) (node (node (lf 1319071) (lf 7526974227183351070744) (lf 1319071) (lf 1319071)) (node (lf 47834058006599) (lf 9372063014101892137072) (lf 47834058006599) (lf 47834058006599)) (node (lf 106390194915959185433296928) (lf 693629117593239560) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473729) (lf 7748524308352129875994) (lf 3473729) (lf 3473729)))) (node (node (node (lf 95117487743115) (lf 3309943) (lf 13154222148) (lf 95117487743115)) (node (lf 11879686285) (lf 9371900838335818137628) (lf 11879686285) (lf 11879686285)) (node (lf 999913480378695822) (lf 1157559254183215118) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 69827109511255) (lf 8560235083095773691916) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 46732801155093) (lf 783713199668355102) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 8043699245025388494892) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641470487) (lf 1157552658589745188) (lf 52232641470487) (lf 52232641470487)) (node (lf 140754603131102) (lf 738675003700232212) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 8043618172539944263826) (lf 1080983764853276707) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12819325103) (lf 9372026955618059157562) (lf 12819325103) (lf 12819325103)) (node (lf 6241869909) (lf 141302814425192) (lf 6241869909) (lf 6241869909)) (node (lf 3522841) (lf 747680009703178262) (lf 3522841) (lf 3522841))) (node (node (lf 98967590600869) (lf 7379481339386699038744) (lf 98967590600869) (lf 98967590600869)) (node (lf 57729259986953) (lf 725162012505718792) (lf 57729259986953) (lf 57729259986953)) (node (lf 2900002) (lf 9127706632) (lf 2900002) (lf 2900002)) (node (lf 3375433) (lf 84669778198554) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1122313) (lf 3342675) (lf 135250937036836) (lf 1122313)) (node (lf 26940786647049) (lf 9371927857734559154200) (lf 26940786647049) (lf 26940786647049)) (node (lf 7969930299079227113608) (lf 1157503178955145228) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727060930605) (lf 639588120282644492) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171471) (lf 3383707) (lf 134155988795496) (lf 1171471)) (node (lf 855780697969049742) (lf 9371765731446508404766) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027399313) (lf 141301337702420) (lf 14027399313) (lf 14027399313)) (node (lf 113643749955258445950943320) (lf 7748326143371455447054) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 118209782161559) (lf 954857684640038947) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639145) (lf 9371765743541136310324) (lf 12416639145) (lf 12416639145)) (node (lf 122609976533143) (lf 17248583748) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260675) (lf 15570108436) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 8043492064049366286352) (lf 1302559) (lf 1302559)) (node (lf 2105535) (lf 8043744299713359953998) (lf 2105535) (lf 2105535)) (node (lf 9298154428528259072156) (lf 6124958618387998687240) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3326245) (lf 7748371185964799000602) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110512261177481) (lf 3309923) (lf 115459861659686) (lf 110512261177481)) (node (lf 128104984289445) (lf 9297870667660967264284) (lf 128104984289445) (lf 128104984289445)) (node (lf 6241755205) (lf 1044923633632083980) (lf 6241755205) (lf 6241755205)) (node (lf 62129856946281) (lf 7231817308207136849932) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 783713206245908618) (lf 963849490866135056) (lf 9002956972751445442630) (lf 783713206245908618)) (node (lf 11879653521) (lf 9371927861033094037534) (lf 11879653521) (lf 11879653521)) (node (lf 1744981) (lf 1044923634303172630) (lf 1744981) (lf 1744981)) (node (lf 69827243499579) (lf 108861181181966) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 828750302635278472) (lf 963869282075574307) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124061) (lf 9371873831031705026614) (lf 4094124061) (lf 4094124061)) (node (lf 8120901657) (lf 1157533969039278148) (lf 8120901657) (lf 8120901657)) (node (lf 3178765) (lf 108859839004692) (lf 3178765) (lf 3178765))) (node (node (lf 122606218076311) (lf 9371873810140984098832) (lf 122606218076311) (lf 122606218076311)) (node (lf 178126521434181) (lf 9371927891819419615318) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587351) (lf 74774978134024) (lf 17114587351) (lf 17114587351)) (node (lf 3408175) (lf 115459056353306) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1155211) (lf 3408241) (lf 945847188595556390) (lf 1155211)) (node (lf 1532079) (lf 7527109337371195686940) (lf 1532079) (lf 1532079)) (node (lf 7449731143) (lf 10805690382) (lf 7449731143) (lf 7449731143)) (node (lf 1675405039931916340) (lf 747674511339733004) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 114908697059465) (lf 981868287690563608) (lf 114908697059465) (lf 114908697059465)) (node (lf 1098981675520925860) (lf 9371873823335123632168) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134705007206597) (lf 88521021685786) (lf 134705007206597) (lf 134705007206597)) (node (lf 140754468700348) (lf 8560235084195285319694) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 102815008792731) (lf 1135019264605519907) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091053) (lf 8043735281518988918842) (lf 16980091053) (lf 16980091053)) (node (lf 8255135827) (lf 1157560357452955718) (lf 8255135827) (lf 8255135827)) (node (lf 3293461) (lf 6125057705276382412822) (lf 3293461) (lf 3293461))) (node (node (lf 303139) (lf 6862900447727854010392) (lf 303139) (lf 303139)) (node (lf 179226167328839) (lf 141300398063649) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105567) (lf 738665113867026440) (lf 2105567) (lf 2105567)) (node (lf 3178821) (lf 9076689881661633511450) (lf 3178821) (lf 3178821)))) (node (node (node (lf 86321394720901) (lf 3449251) (lf 13154336836) (lf 86321394720901)) (node (lf 97318390243469) (lf 9150566931048665137180) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465169) (lf 141297310679060) (lf 5436465169) (lf 5436465169)) (node (lf 1684415537923154006) (lf 747675606019375118) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1243039680132481045) (lf 1080950779503992862) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 855785096552431766) (lf 8043744281021662281772) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65427317907527) (lf 141298251022372) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153061708849987774) (lf 945840589646282772) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1286173) (lf 1144046255204073507) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 8855419050058031251528) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 10805526636) (lf 6241820749) (lf 6241820749)) (node (lf 3326235) (lf 127553416003606) (lf 3326235) (lf 3326235))) (node (node (lf 1368103) (lf 7527091320773662916632) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 747686057956655112) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 8560172030501967134728) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539273) (lf 84670583521306) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 1138821) (lf 3293515) (lf 7748380198661611896868) (lf 1138821)) (node (lf 100067236446375) (lf 7822320290746845429784) (lf 100067236446375) (lf 100067236446375)) (node (lf 110514274869385) (lf 1157532865501102088) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621361843598065704) (lf 74774978871304) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 112711552868493) (lf 3219847) (lf 134153707094086) (lf 112711552868493)) (node (lf 61026049777679) (lf 9372062967922403770396) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436416017) (lf 141298384551956) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672183) (lf 6124994650483552600078) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47832447000599) (lf 927833887449874467) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974220062870) (lf 9298239971626505338924) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441748119) (lf 1157533967026012198) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056881) (lf 84670582833172) (lf 1056881) (lf 1056881))) (node (node (lf 85837127537679366701088780) (lf 7379382255796850196496) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516157) (lf 8043708269816829296716) (lf 516157) (lf 516157)) (node (lf 8389369885) (lf 17247977582) (lf 8389369885) (lf 8389369885)) (node (lf 3490077) (lf 10067329046) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188972293469110281) (lf 3375457) (lf 891802893555384356) (lf 1188972293469110281)) (node (lf 89464347826477860678565896) (lf 6346391615862070296604) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 6107553869) (lf 1157507577001721868) (lf 6107553869) (lf 6107553869)) (node (lf 1639371844329504812) (lf 945832893064839180) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 25840603750411) (lf 702640709056036880) (lf 16509747308) (lf 25840603750411)) (node (lf 7583703085) (lf 8043681222930297585694) (lf 7583703085) (lf 7583703085)) (node (lf 185823237144659) (lf 17247879188) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775554793) (lf 9076491716680959082510) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 819742003801809042) (lf 1135001672419213347) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16711622837) (lf 8855419039062914973748) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571222) (lf 14094180434) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3416479) (lf 999444) (lf 3416479) (lf 3416479))) (node (node (lf 52228882915343) (lf 7379508356586416799760) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515697) (lf 8855419053356566134862) (lf 1515697) (lf 1515697)) (node (lf 6376087583) (lf 639585921125171208) (lf 6376087583) (lf 6376087583)) (node (lf 3309863) (lf 738675009471676442) (lf 3309863) (lf 3309863)))) (node (node (node (lf 900812294652502148) (lf 3342697) (lf 135251071254566) (lf 900812294652502148)) (node (lf 8560118009301034123428) (lf 9371702679952213475356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59928551661581) (lf 1157560353560641548) (lf 59928551661581) (lf 59928551661581)) (node (lf 140753663492304) (lf 9002704739286475030540) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 9346855575561) (lf 1143993478645309456) (lf 134148606820460) (lf 9346855575561)) (node (lf 33538661720085) (lf 7379508369780556333096) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995510293) (lf 88520753365014) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727732084845) (lf 134149948997646) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269787) (lf 918836583665713187) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 9298239977124063477814) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 1157559257807093828) (lf 14564368585) (lf 14564368585)) (node (lf 3211535) (lf 7382859796) (lf 3211535) (lf 3211535))) (node (node (lf 8191210140627843104910) (lf 9372062961325334003728) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747289221) (lf 9150666044325327929434) (lf 117111747289221) (lf 117111747289221)) (node (lf 778333) (lf 84671522357256) (lf 778333) (lf 778333)) (node (lf 3359031) (lf 135250265948186) (lf 3359031) (lf 3359031)))) (node (node (node (lf 24740957921293) (lf 3539313) (lf 91267653271590) (lf 24740957921293)) (node (lf 59926672416805) (lf 9371783744745506291740) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197523471) (lf 891801246435426318) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664330421) (lf 115458116829196) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7674638256168252833928) (lf 774704900767768604) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 65425170161703) (lf 9372026945722454507560) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098999269854716100) (lf 11006148641) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 69827243663455) (lf 78073513738254) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 120409073885339) (lf 1135020364117164067) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341883) (lf 9371909862027747311674) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066907) (lf 1157560358258262098) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 7231871356900223533078) (lf 3277079) (lf 3277079))) (node (node (lf 1315075283132653602) (lf 7379454317788934766616) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 14362935495) (lf 10805583994) (lf 14362935495) (lf 14362935495)) (node (lf 1810593) (lf 747672312316477448) (lf 1810593) (lf 1810593)) (node (lf 3342661) (lf 9002956948562189631514) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 9463472261) (lf 3490125) (lf 107763145932836) (lf 9463472261)) (node (lf 12215238823) (lf 9371864807339775852568) (lf 12215238823) (lf 12215238823)) (node (lf 128106595147913) (lf 1044923633363648520) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835670185) (lf 6124958620587021942796) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112711552966797) (lf 3375485) (lf 14093746258) (lf 112711552966797)) (node (lf 11879702695) (lf 7895963155152276619294) (lf 11879702695) (lf 11879702695)) (node (lf 14027448521) (lf 2105364) (lf 14027448521) (lf 14027448521)) (node (lf 139654621749430) (lf 675618016813301774) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 1252047979033067543) (lf 1134999473395925027) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8120639543) (lf 8043699246124900122670) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631495) (lf 141298385141798) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105585) (lf 945847186716147732) (lf 2105585) (lf 2105585))) (node (node (lf 103914386186381) (lf 9371630615761105649680) (lf 103914386186381) (lf 103914386186381)) (node (lf 499761) (lf 9298140910026889052236) (lf 499761) (lf 499761)) (node (lf 14832853149) (lf 5239505895649074839560) (lf 14832853149) (lf 14832853149)) (node (lf 3490079) (lf 1044917585110171670) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92918464454789) (lf 3490145) (lf 945846089889234980) (lf 92918464454789)) (node (lf 128104447402149) (lf 7379409283991684235292) (lf 128104447402149) (lf 128104447402149)) (node (lf 181425459019852) (lf 747686058225090572) (lf 181425459019852) (lf 181425459019852)) (node (lf 62129856700463) (lf 6124994649384040972300) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9961593105864873598986) (lf 783705503086960656) (lf 999534) (lf 9961593105864873598986)) (node (lf 11879702701) (lf 9298077834343338311710) (lf 11879702701) (lf 11879702701)) (node (lf 118211795902611) (lf 738678859641421846) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641238713) (lf 738668411462385678) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 963870386419851410) (lf 963865983540641827) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1531963) (lf 9371846809433940754486) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 2105452) (lf 8120901719) (lf 8120901719)) (node (lf 3547567) (lf 1098986069003108372) (lf 3547567) (lf 3547567))) (node (node (lf 52231030431767) (lf 7822320286348798918672) (lf 52231030431767) (lf 52231030431767)) (node (lf 2105521) (lf 9372026966613175435342) (lf 2105521) (lf 2105521)) (node (lf 6375989279) (lf 9126969352) (lf 6375989279) (lf 6375989279)) (node (lf 3506473) (lf 7748380193164053757978) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1812045835) (lf 3342701) (lf 9002893904764476096550) (lf 1812045835)) (node (lf 8560118009301034107016) (lf 7379481341585722294300) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 120960239378628) (lf 88520215658510) (lf 120960239378628) (lf 120960239378628)) (node (lf 2007157) (lf 7748371178268217606156) (lf 2007157) (lf 2007157))) (node (node (lf 26939175837705) (lf 774702701744513048) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702591025317) (lf 8043618178033072422952) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400518164) (lf 10805788698) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727329366077) (lf 8560172033800502018062) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 32437539397643) (lf 1144016568389681187) (lf 32437539397643) (lf 32437539397643)) (node (lf 12685107373) (lf 8043681238323460374586) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 1157540566243360838) (lf 14564270233) (lf 14564270233)) (node (lf 3408145) (lf 135248118464532) (lf 3408145) (lf 3408145))) (node (node (lf 270365) (lf 6346382606463792283672) (lf 270365) (lf 270365)) (node (lf 116561655931012) (lf 9372063002007264231514) (lf 116561655931012) (lf 116561655931012)) (node (lf 729169) (lf 693629116653715464) (lf 729169) (lf 729169)) (node (lf 3375425) (lf 882790196742488090) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9887797112474236461066) (lf 3211639) (lf 108864805060676) (lf 9887797112474236461066)) (node (lf 11068532865974057410572) (lf 8855355975473992138780) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 999913480378695822) (lf 88520216379406) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 138554908508340) (lf 134149814779916) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 115459056910483) (lf 1080949679992365084) (lf 115459056910483) (lf 115459056910483)) (node (lf 93696104730989123407757334) (lf 9371765739143089799212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254343) (lf 882795697723179044) (lf 65426915254343) (lf 65426915254343)) (node (lf 115457138711704186634616894) (lf 82470620020756) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 120409073901723) (lf 1080981565829988387) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 9371927876426256826426) (lf 8523341871) (lf 8523341871)) (node (lf 122060556427418) (lf 1157559260223012968) (lf 122060556427418) (lf 122060556427418)) (node (lf 3424537) (lf 747680008763654166) (lf 3424537) (lf 3424537))) (node (node (lf 95119098552453) (lf 7379472332187444281368) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933166964805) (lf 74769005445128) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105553) (lf 115457848393736) (lf 2105553) (lf 2105553)) (node (lf 3260743) (lf 1044919783328120858) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 13221601413) (lf 3227987) (lf 11006738468) (lf 13221601413)) (node (lf 22542605918217) (lf 8043744270026546003992) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 1157559253780561928) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355079848104) (lf 7748272099076415275020) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 7527046286980976582794) (lf 3506557) (lf 14093860946) (lf 7527046286980976582794)) (node (lf 11745419407) (lf 7379508364282998194206) (lf 11745419407) (lf 11745419407)) (node (lf 16174948557) (lf 141300398063636) (lf 16174948557) (lf 16174948557)) (node (lf 139654554370230) (lf 84671925010446) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 118207768879251) (lf 900814488306286627) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120639529) (lf 8043708253324154880046) (lf 8120639529) (lf 8120639529)) (node (lf 118211661586583) (lf 13153894433) (lf 118211661586583) (lf 118211661586583)) (node (lf 3219847) (lf 13153894420) (lf 3219847) (lf 3219847))) (node (node (lf 990895282853224602) (lf 8043483056850111528976) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564857) (lf 9298276018015710412876) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 630578722809937928) (lf 16980353229) (lf 16980353229)) (node (lf 3227941) (lf 90170288537626) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110512261111941) (lf 3195235) (lf 90168141660196) (lf 110512261111941)) (node (lf 128105521160359) (lf 8043492070646436053020) (lf 128105521160359) (lf 128105521160359)) (node (lf 181425459019786) (lf 1157532865769537548) (lf 181425459019786) (lf 181425459019786)) (node (lf 1648379043718479918) (lf 6051225687487578062860) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 96217938911371) (lf 918813493921341456) (lf 945863682075279428) (lf 96217938911371)) (node (lf 11879686313) (lf 8855419026968287068190) (lf 11879686313) (lf 11879686313)) (node (lf 117661972979858) (lf 882794047717539862) (lf 117661972979858) (lf 117661972979858)) (node (lf 69827377979483) (lf 91268994875406) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 84628054252200188107210772) (lf 1144009971319816227) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 104466222637210) (lf 8043708257722201391158) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973385241) (lf 17248993398) (lf 5973385241) (lf 5973385241)) (node (lf 3260681) (lf 108858899480596) (lf 3260681) (lf 3260681))) (node (node (lf 86441664369572614550798350) (lf 9298059812248247402512) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 46734412161093) (lf 9372081013107238862932) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 74774038609928) (lf 17114587355) (lf 17114587355)) (node (lf 3457325) (lf 747682208726433818) (lf 3457325) (lf 3457325)))) (node (node (node (lf 221195) (lf 3260783) (lf 9002902911963730853926) (lf 221195)) (node (lf 1532077) (lf 8043600157037493141532) (lf 1532077) (lf 1532077)) (node (lf 120960037978252) (lf 738678859104550926) (lf 120960037978252) (lf 120960037978252)) (node (lf 68727329169461) (lf 7305658327697637818380) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 79724190736521) (lf 918817891967852568) (lf 79724190736521) (lf 79724190736521)) (node (lf 134153036562613) (lf 8043681228427855724584) (lf 134153036562613) (lf 134153036562613)) (node (lf 134705007206611) (lf 945844442769276954) (lf 134705007206611) (lf 134705007206611)) (node (lf 140754468896988) (lf 882783600478027790) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 10404369013426366930954) (lf 927853678659469347) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12685058205) (lf 8043708259921224646714) (lf 12685058205) (lf 12685058205)) (node (lf 6376087635) (lf 108862456578118) (lf 6376087635) (lf 6376087635)) (node (lf 3522833) (lf 693636813235109910) (lf 3522833) (lf 3522833))) (node (node (lf 1319069) (lf 8043483061248158040088) (lf 1319069) (lf 1319069)) (node (lf 1468220762757857351) (lf 9372081028500401651824) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827037) (lf 90169080578056) (lf 1827037) (lf 1827037)) (node (lf 3506497) (lf 8560181047596826542106) (lf 3506497) (lf 3506497)))) (node (node (node (lf 112709673787531) (lf 3375481) (lf 13154238532) (lf 112709673787531)) (node (lf 12684992677) (lf 8043744272225569259548) (lf 12684992677) (lf 12684992677)) (node (lf 122059683840142) (lf 1157560353694859278) (lf 122059683840142) (lf 122059683840142)) (node (lf 69827109511223) (lf 9002956940865608237068) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 46732801187861) (lf 918821190502735902) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 9371864818334892130348) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003847) (lf 141298250924068) (lf 65426781003847) (lf 65426781003847)) (node (lf 140754603131070) (lf 747682203089190932) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 8043618172539944263818) (lf 1135026961187029027) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325087) (lf 9372080998813587701818) (lf 12819325087) (lf 12819325087)) (node (lf 6241869901) (lf 17247879276) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 107762206408726) (lf 3244315) (lf 3244315))) (node (node (lf 94569275629700) (lf 7379508360984463310872) (lf 94569275629700) (lf 94569275629700)) (node (lf 57730333745221) (lf 1157507576733286408) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 134149546344456) (lf 1908841) (lf 1908841)) (node (lf 3424585) (lf 1107970178648211482) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 22541666230281) (lf 3391829) (lf 11006853156) (lf 22541666230281)) (node (lf 57727112224777) (lf 9298239960631389061144) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 76968028700684) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722466349) (lf 747674506507747340) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 17043571204107) (lf 3408255) (lf 135255500439656) (lf 17043571204107)) (node (lf 1450033) (lf 8043618172535514284062) (lf 1450033) (lf 1450033)) (node (lf 16174948497) (lf 127554154201108) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955258445950943288) (lf 8559982882616152113166) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 100615985488019) (lf 963864884028997667) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639129) (lf 8043618184630142189620) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068439) (lf 13288128545) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293443) (lf 884756) (lf 3293443) (lf 3293443))) (node (node (lf 17044242358287) (lf 7379454313390888255504) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548473) (lf 8855401038958056620110) (lf 1548473) (lf 1548473)) (node (lf 1826911) (lf 78074452492296) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 8560027925209495666714) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110512261243017) (lf 3342691) (lf 127554489745446) (lf 110512261243017)) (node (lf 101716168319113) (lf 9371657643955939688476) (lf 101716168319113) (lf 101716168319113)) (node (lf 7315497029) (lf 1157552656979132428) (lf 7315497029) (lf 7315497029)) (node (lf 62129856946257) (lf 7305604284502109274124) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 927828394321764490) (lf 981863889644052496) (lf 1098987168515063878) (lf 927828394321764490)) (node (lf 16174686377) (lf 9298239963929923944478) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158341) (lf 1157552657650221078) (lf 64327135158341) (lf 64327135158341)) (node (lf 1702429936701104218) (lf 115458251046926) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 972865490711134344) (lf 918834384642424867) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8389107771) (lf 9371900852629469298742) (lf 8389107771) (lf 8389107771)) (node (lf 14564384981) (lf 1157540566109143108) (lf 14564384981) (lf 14564384981)) (node (lf 3244301) (lf 115455969345556) (lf 3244301) (lf 3244301))) (node (node (lf 105014032031887) (lf 9371909838938003128336) (lf 105014032031887) (lf 105014032031887)) (node (lf 178126521466949) (lf 9298239994716249522262) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967038111) (lf 5682272789415183171592) (lf 14967038111) (lf 14967038111)) (node (lf 3457327) (lf 127553684439066) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10403045515) (lf 3441009) (lf 9002956955159259398182) (lf 10403045515)) (node (lf 1433739) (lf 8043618171436002656284) (lf 1433739) (lf 1433739)) (node (lf 5302181903) (lf 9530515470) (lf 5302181903) (lf 5302181903)) (node (lf 1675407238955171892) (lf 9002758782482003574796) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 114910844559497) (lf 1134990677302861848) (lf 114910844559497) (lf 114910844559497)) (node (lf 1499191) (lf 9371909852132142661672) (lf 1499191) (lf 1499191)) (node (lf 990910679573217476) (lf 141297579819034) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2089087) (lf 9002956941965119864846) (lf 2089087) (lf 2089087))) (node (node (lf 120407194837147) (lf 1144026463994478627) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091037) (lf 8855392020763685584954) (lf 16980091037) (lf 16980091037)) (node (lf 6107586587) (lf 141300532723782) (lf 6107586587) (lf 6107586587)) (node (lf 3326229) (lf 90170020102166) (lf 3326229) (lf 3326229))) (node (node (lf 319523) (lf 7379409281792660979736) (lf 319523) (lf 319523)) (node (lf 118211393167559) (lf 141301337702433) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826977) (lf 91268592222216) (lf 1826977) (lf 1826977)) (node (lf 3195205) (lf 891797396802551834) (lf 3195205) (lf 3195205)))) (node (node (node (lf 95117487743109) (lf 3473785) (lf 115462009143366) (lf 95117487743109)) (node (lf 103915460010125) (lf 9298140883638609985564) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448841) (lf 88521021014036) (lf 5436448841) (lf 5436448841)) (node (lf 1684415537923153974) (lf 9529622542) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1243039680132513813) (lf 1134993975837745182) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1107989974287311014) (lf 8855419034664868462636) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65427317907479) (lf 11141390374) (lf 65427317907479) (lf 65427317907479)) (node (lf 2105473) (lf 1044919782924828692) (lf 2105473) (lf 2105473))) (node (node (lf 15944730714125) (lf 1135043453861691427) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325175) (lf 9150566955237920948296) (lf 17114325175) (lf 17114325175)) (node (lf 8389369941) (lf 17247977580) (lf 8389369941) (lf 8389369941)) (node (lf 3375389) (lf 10067214358) (lf 3375389) (lf 3375389))) (node (node (lf 1324083581899038754) (lf 9371765728147973521432) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 99135754527527676485861384) (lf 9127075848) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 8560181037701221892104) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162443) (lf 1107970178916728858) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 1204357) (lf 3342667) (lf 747687705479266340) (lf 1204357)) (node (lf 100067236446375) (lf 7896107267041817853976) (lf 100067236446375) (lf 100067236446375)) (node (lf 128107132035271) (lf 1157533965012746248) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803273) (lf 639588114242846732) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 95118293049477) (lf 3244411) (lf 135253218738246) (lf 95118293049477)) (node (lf 11142112670088899641358) (lf 9372080982320913285148) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7583965201) (lf 270356) (lf 7583965201) (lf 7583965201)) (node (lf 136905775308983) (lf 82472901722126) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47832447049751) (lf 954855485616750627) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 9372026947921477763116) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 1157540564095877158) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105599) (lf 11006148628) (lf 2105599) (lf 2105599))) (node (node (lf 85837127663781805736280084) (lf 7526956208386795044880) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516153) (lf 9298086866831360507980) (lf 516153) (lf 516153)) (node (lf 14832853205) (lf 1157560360539963508) (lf 14832853205) (lf 14832853205)) (node (lf 3359007) (lf 8560235088593331830806) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1188989886728896521) (lf 3408225) (lf 891802894360690724) (lf 1188989886728896521)) (node (lf 97318121824421) (lf 6641539521041959993372) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302231051) (lf 1157509776025010188) (lf 5302231051) (lf 5302231051)) (node (lf 1639378441399271468) (lf 1044912086343385100) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 43433863667727) (lf 711647908310794256) (lf 999532) (lf 43433863667727)) (node (lf 3288670225) (lf 7600977379558972555294) (lf 3288670225) (lf 3288670225)) (node (lf 185823505580115) (lf 141303619682324) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905775554777) (lf 693632416128122894) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 963857191877664914) (lf 1144008871808172067) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12416524441) (lf 9372026952319524274228) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061472918) (lf 17248698450) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3449251) (lf 891820483057057812) (lf 3449251) (lf 3449251))) (node (node (lf 52231030431771) (lf 7379517363785671557136) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515681) (lf 9298140911126400680014) (lf 1515681) (lf 1515681)) (node (lf 8523604055) (lf 639585922064695304) (lf 8523604055) (lf 8523604055)) (node (lf 3326247) (lf 91269800181786) (lf 3326247) (lf 3326247)))) (node (node (node (lf 900812294652559497) (lf 3178861) (lf 11141070886) (lf 900812294652559497)) (node (lf 8560081976655523119240) (lf 6862963500321660567580) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827939109294114897932) (lf 88520082276364) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140753663492272) (lf 9076491715581447454732) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 26939175854093) (lf 702645107102547992) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987297813) (lf 7896026211044618059816) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327672045589) (lf 738678859909857306) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727732019293) (lf 135249460641806) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 17044376608779) (lf 927843783054671907) (lf 17044376608779) (lf 17044376608779)) (node (lf 8389107757) (lf 9372026953419035902006) (lf 8389107757) (lf 8389107757)) (node (lf 16711885013) (lf 1157560357318737988) (lf 16711885013) (lf 16711885013)) (node (lf 3244303) (lf 134148204101652) (lf 3244303) (lf 3244303))) (node (node (lf 8191210140627843072142) (lf 9372080975723843518480) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 116561924391109) (lf 9298239996915272777818) (lf 116561924391109) (lf 116561924391109)) (node (lf 778329) (lf 7305604282303086018568) (lf 778329) (lf 778329)) (node (lf 3424567) (lf 10335764506) (lf 3424567) (lf 3424567)))) (node (node (node (lf 42333143965709) (lf 3178869) (lf 1098969576329035814) (lf 42333143965709)) (node (lf 59927477723173) (lf 8043681221830785957916) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912858267791) (lf 945844441963970574) (lf 114912858267791) (lf 114912858267791)) (node (lf 138555110105300) (lf 127552744914956) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 10403111059) (lf 783712100156727324) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 9298275998224501112872) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 11007172644) (lf 1761367) (lf 1761367)) (node (lf 69827243663423) (lf 747680004065902612) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 102815008776339) (lf 1144027563506122787) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228309039) (lf 8855419042361449857082) (lf 4228309039) (lf 4228309039)) (node (lf 122060556427474) (lf 141301338030162) (lf 122060556427474) (lf 122060556427474)) (node (lf 3293463) (lf 7305658333195195957270) (lf 3293463) (lf 3293463))) (node (node (lf 1315079681179164706) (lf 7527028270378879615000) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 14362984647) (lf 725156514947497992) (lf 14362984647) (lf 14362984647)) (node (lf 1777873) (lf 747672313121783816) (lf 1777873) (lf 1777873)) (node (lf 3162439) (lf 9076743924857162055706) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 11074084997) (lf 3293521) (lf 108862657576996) (lf 11074084997)) (node (lf 1384489) (lf 7896134288639582126104) (lf 1384489) (lf 1384489)) (node (lf 128107132035269) (lf 1157552656710696968) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355549880520) (lf 78074720927756) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 6346382602072256233604) (lf 3391869) (lf 14093762642) (lf 6346382602072256233604)) (node (lf 11879702671) (lf 8043537107742221467678) (lf 11879702671) (lf 11879702671)) (node (lf 16174948559) (lf 107756703195156) (lf 16174948559) (lf 16174948559)) (node (lf 1144050661371592886) (lf 675618017618608142) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1252047979033116695) (lf 783720896249823267) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3825639449) (lf 9298077843139431333934) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068499) (lf 1157559255793827878) (lf 135804653068499) (lf 135804653068499)) (node (lf 3162371) (lf 91266713174036) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230797) (lf 5829873768000938803216) (lf 121506572230797) (lf 121506572230797)) (node (lf 466993) (lf 9150666036628746534988) (lf 466993) (lf 466993)) (node (lf 14832804045) (lf 630578715964833800) (lf 14832804045) (lf 14832804045)) (node (lf 3522847) (lf 82470754942998) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110510650499205) (lf 3514795) (lf 1044925281691566116) (lf 110510650499205)) (node (lf 97318121824393) (lf 7526983236581629083676) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486237360290627594) (lf 10805673996) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 69826438094895) (lf 82472767504396) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 96216999387275) (lf 810727101253836816) (lf 135256305746036) (lf 96216999387275)) (node (lf 11879702697) (lf 9371864810638310735902) (lf 11879702697) (lf 11879702697)) (node (lf 120410819158163) (lf 1157515274254319638) (lf 120410819158163) (lf 120410819158163)) (node (lf 9445854497302812229816) (lf 738668411596603406) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1253401) (lf 1080959575597105187) (lf 1253401) (lf 1253401)) (node (lf 1414164371881811994) (lf 8855355989767643299894) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 5973401625) (lf 2105454) (lf 5973401625) (lf 5973401625)) (node (lf 3383707) (lf 1107993268392067092) (lf 3383707) (lf 3383707))) (node (node (lf 86440483642843358226989070) (lf 7896107262643771342864) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 2105505) (lf 9372062995410194464846) (lf 2105505) (lf 2105505)) (node (lf 8523603999) (lf 882780298318872584) (lf 8523603999) (lf 8523603999)) (node (lf 3522857) (lf 747682207786909722) (lf 3522857) (lf 3522857)))) (node (node (node (lf 106507) (lf 3162479) (lf 882796794617561126) (lf 106507)) (node (lf 12550791341) (lf 8043591149838238384156) (lf 12550791341) (lf 12550791341)) (node (lf 990906280989720716) (lf 141296773791758) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68727597867093) (lf 738667312084975628) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849072140) (lf 783709901133471768) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 134702859460773) (lf 8855274917277769089064) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311307530437) (lf 10335821850) (lf 119311307530437) (lf 119311307530437)) (node (lf 114852675792889672658288700) (lf 882783599538503694) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50029725442059) (lf 954873077803057187) (lf 50029725442059) (lf 50029725442059)) (node (lf 12685107357) (lf 8043699252721969889338) (lf 12685107357) (lf 12685107357)) (node (lf 16711884953) (lf 1157552660871446598) (lf 16711884953) (lf 16711884953)) (node (lf 3440913) (lf 6051225692985136201750) (lf 3440913) (lf 3440913))) (node (node (lf 270361) (lf 6862891440528599253016) (lf 270361) (lf 270361)) (node (lf 116561924366468) (lf 9372081016405773746266) (lf 116561924366468) (lf 116561924366468)) (node (lf 1056857) (lf 693629116787933192) (lf 1056857) (lf 1056857)) (node (lf 3408193) (lf 9076680874462378754074) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9887797121270329483274) (lf 3252619) (lf 115461874925636) (lf 9887797121270329483274)) (node (lf 90673421238059478307602444) (lf 9371864809538799108124) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114363102445710) (lf 141296774512654) (lf 114363102445710) (lf 114363102445710)) (node (lf 1135043461982617780) (lf 135249326424076) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 29139004497941) (lf 1134992876326117404) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 8043618180232095678508) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641470535) (lf 1157532867380150308) (lf 52232641470535) (lf 52232641470535)) (node (lf 115457138711704186097745982) (lf 82470754238484) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 6862900449933387776138) (lf 1135024762163740707) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341855) (lf 9150666026733141884986) (lf 8523341855) (lf 8523341855)) (node (lf 120960977617050) (lf 1157560359734657128) (lf 120960977617050) (lf 120960977617050)) (node (lf 3473689) (lf 747680008897871894) (lf 3473689) (lf 3473689))) (node (node (lf 99517145063557) (lf 7527046284777389129752) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259987013) (lf 88519813005320) (lf 57729259987013) (lf 57729259987013)) (node (lf 1712289) (lf 127552476479496) (lf 1712289) (lf 1712289)) (node (lf 3293511) (lf 9076843004048964386842) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 13221798021) (lf 3277139) (lf 11006754852) (lf 13221798021)) (node (lf 57727112241189) (lf 9371909843336049639448) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035209) (lf 88519813840904) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117024664621220008) (lf 8559928838321111941132) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 7527046286980775231620) (lf 3539325) (lf 15570141288) (lf 7527046286980775231620)) (node (lf 12819226767) (lf 8043591150937750011934) (lf 12819226767) (lf 12819226767)) (node (lf 14027432081) (lf 141300532297748) (lf 14027432081) (lf 14027432081)) (node (lf 2039929) (lf 7231817309306648477710) (lf 2039929) (lf 2039929))) (node (node (lf 100615985504407) (lf 918828887084204067) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639513) (lf 9372026949020989390894) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164759) (lf 13154656324) (lf 135804116164759) (lf 135804116164759)) (node (lf 3227907) (lf 13288128532) (lf 3227907) (lf 3227907))) (node (node (lf 8117414157133615939724) (lf 9371648630159615164432) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564849) (lf 9372062994310682837068) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 639585915219591176) (lf 14832738461) (lf 14832738461)) (node (lf 3260709) (lf 7231862351899992031258) (lf 3260709) (lf 3260709)))) (node (node (node (lf 92919001391241) (lf 3228003) (lf 107763280150566) (lf 92919001391241)) (node (lf 128104447402121) (lf 8855148809891132719132) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 945844441829752844) (lf 1679437) (lf 1679437)) (node (lf 1648386740299874350) (lf 6125012663782550487052) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 113811198697611) (lf 927820693310300176) (lf 1098986069003436100) (lf 113811198697611)) (node (lf 11879686289) (lf 9150566932148176764958) (lf 11879686289) (lf 11879686289)) (node (lf 119860996235410) (lf 1157533965952270358) (lf 119860996235410) (lf 119860996235410)) (node (lf 69827377979451) (lf 747675610717143054) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 84628054252200188107210760) (lf 900818886352863267) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 9150512902146787754038) (lf 1548349) (lf 1548349)) (node (lf 8120901705) (lf 1319034) (lf 8120901705) (lf 8120901705)) (node (lf 3293449) (lf 108859033698324) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614550765582) (lf 9371846788543219826704) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1459212463857270853) (lf 8855419057754612645974) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070879) (lf 74774172827656) (lf 14967070879) (lf 14967070879)) (node (lf 3506477) (lf 107762474844186) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9597722763) (lf 3285391) (lf 891803993872318502) (lf 9597722763)) (node (lf 1417355) (lf 9371765730346996776988) (lf 1417355) (lf 1417355)) (node (lf 990906280989720716) (lf 1157515273717448718) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1675407239156768852) (lf 7748380185467472363532) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 97316511015053) (lf 927825091356811288) (lf 97316511015053) (lf 97316511015053)) (node (lf 134152768102564) (lf 9371846801737359360040) (lf 134152768102564) (lf 134152768102564)) (node (lf 134704470319301) (lf 1157540563290570778) (lf 134704470319301) (lf 134704470319301)) (node (lf 140754468896956) (lf 8560181040999756775438) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 10404369013426501148682) (lf 981896874993221667) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16980091061) (lf 9298086856935755857978) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905947) (lf 141300532625478) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178773) (lf 693636813369327638) (lf 3178773) (lf 3178773))) (node (node (lf 1319065) (lf 9371648634557661675544) (lf 1319065) (lf 1319065)) (node (lf 179225630408775) (lf 9372081032898448162936) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827033) (lf 7231862342004387381256) (lf 1827033) (lf 1827033)) (node (lf 3522881) (lf 891797395863027738) (lf 3522881) (lf 3522881)))) (node (node (node (lf 95118293049483) (lf 3408249) (lf 134153572876356) (lf 95118293049483)) (node (lf 11611185293) (lf 8855401011470265925660) (lf 11611185293) (lf 11611185293)) (node (lf 5436465225) (lf 141296774627342) (lf 5436465225) (lf 5436465225)) (node (lf 66528440148023) (lf 76974002110476) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1243022086335823893) (lf 927828389891694622) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 135802505322647) (lf 9371873825534146887724) (lf 135802505322647) (lf 135802505322647)) (node (lf 47834326425623) (lf 1157559255659610148) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153061708849987774) (lf 10334978068) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 8043618171440365453450) (lf 1144034160575987747) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325179) (lf 9371864833728054919240) (lf 17114325179) (lf 17114325179)) (node (lf 8389369947) (lf 141303619682412) (lf 8389369947) (lf 8389369947)) (node (lf 3277083) (lf 108861718052886) (lf 3277083) (lf 3277083))) (node (node (lf 98967322140804) (lf 9297969744653746339864) (lf 98967322140804) (lf 98967322140804)) (node (lf 57729259970569) (lf 725164211529007112) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 135249057988616) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457353) (lf 84670583504922) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 40133852274697) (lf 3424597) (lf 8560172045895129923620) (lf 40133852274697)) (node (lf 57727649128457) (lf 9372026936926361485336) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262138234951729288) (lf 88520081440780) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792233005) (lf 9395404812) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603766799) (lf 3506559) (lf 15570255976) (lf 25840603766799)) (node (lf 3288719405) (lf 9150422816960100646942) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 141302814277652) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950812216) (lf 693632415188598798) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118208171532435) (lf 981879282806915107) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711622839) (lf 9371864822732938641460) (lf 16711622839) (lf 16711622839)) (node (lf 135804116066455) (lf 13288874054) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 901140) (lf 3318163) (lf 3318163))) (node (node (lf 34636696870935) (lf 7527028265980833103888) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548465) (lf 9150548944137946316878) (lf 1548465) (lf 1548465)) (node (lf 6376087639) (lf 7231763262812585050120) (lf 6376087639) (lf 6376087639)) (node (lf 3211559) (lf 738675008532152346) (lf 3211559) (lf 3211559)))) (node (node (node (lf 756688309946753156) (lf 3178857) (lf 11140956198) (lf 756688309946753156)) (node (lf 128105521160357) (lf 6862945485923151052828) (lf 128105521160357) (lf 128105521160357)) (node (lf 5167947789) (lf 141296640294924) (lf 5167947789) (lf 5167947789)) (node (lf 111225898279995991998988336) (lf 7748326142271943819276) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 927837190414786698) (lf 1080943082922598416) (lf 9003056058540317540434) (lf 927837190414786698)) (node (lf 16174686353) (lf 9372026940224896368670) (lf 16174686353) (lf 16174686353)) (node (lf 46734814781461) (lf 141297311383574) (lf 46734814781461) (lf 46734814781461)) (node (lf 1702428837122097210) (lf 127552879132686) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 972878685320454294) (lf 927841584031383587) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094074925) (lf 8043744286519220420662) (lf 4094074925) (lf 4094074925)) (node (lf 14564384969) (lf 1157552660737228868) (lf 14564384969) (lf 14564384969)) (node (lf 3293453) (lf 127550597431316) (lf 3293453) (lf 3293453))) (node (node (lf 122606218076303) (lf 9371927853336512643088) (lf 122606218076303) (lf 122606218076303)) (node (lf 117111747322053) (lf 9372026971011221946454) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 82472499068936) (lf 17114587343) (lf 17114587343)) (node (lf 3506479) (lf 10335649818) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1171595) (lf 3457393) (lf 945847189400862758) (lf 1171595)) (node (lf 1532043) (lf 8855274910680699322396) (lf 1532043) (lf 1532043)) (node (lf 7449862223) (lf 17248141326) (lf 7449862223) (lf 7449862223)) (node (lf 139104933028053) (lf 747674512145039372) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6493974569610265067656) (lf 1143997876691820568) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 31339772698647) (lf 8855419032465845207080) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269854716114) (lf 1157560354500165658) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827243729007) (lf 78072708431886) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 102814874558611) (lf 963883575726948387) (lf 102814874558611) (lf 102814874558611)) (node (lf 9298010295745849426076) (lf 8043744288718243676218) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626072694811) (lf 1157552661676752978) (lf 67626072694811) (lf 67626072694811)) (node (lf 3162391) (lf 7748371183765775745046) (lf 3162391) (lf 3162391))) (node (node (lf 1351717) (lf 7895918115857467949080) (lf 1351717) (lf 1351717)) (node (lf 117661570236615) (lf 141302814277665) (lf 117661570236615) (lf 117661570236615)) (node (lf 1810649) (lf 7231871349203642138632) (lf 1810649) (lf 1810649)) (node (lf 3227973) (lf 8560235090792355086362) (lf 3227973) (lf 3227973)))) (node (node (node (lf 112709673787525) (lf 3506553) (lf 127556637229126) (lf 112709673787525)) (node (lf 846773498580074636) (lf 9371927859933582409756) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965261) (lf 90170758299668) (lf 7583965261) (lf 7583965261)) (node (lf 1684412239320891446) (lf 882783596853755918) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1237015) (lf 1144001175226703902) (lf 1237015) (lf 1237015)) (node (lf 1107989974287310998) (lf 9150566939844758159404) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65426780905495) (lf 17248337958) (lf 65426780905495) (lf 65426780905495)) (node (lf 1056895) (lf 84669643309076) (lf 1056895) (lf 1056895))) (node (node (lf 33537050976269) (lf 1144050653250650147) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819226783) (lf 9298239987019668127816) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 141303619682414) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 10067230742) (lf 3391773) (lf 3391773))) (node (node (lf 1324087979945549858) (lf 7379535382582227583000) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 114912455614661) (lf 10805641224) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621361844068098120) (lf 8560235080896750436360) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3195211) (lf 91270471270436) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p34305 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d343a787510ea61c9439387290e5620243b6882b10c6111c09b85d30c7e0ecc22f8b3b218e2d0434784fd1af1467e383870d168e1c245a58619187e019c8de41ad8e0e1c345a3870b169246b42fc8ac9007626a401e89fd237646cc2f685e3035a115c1df91b5233e2bb403291bda31e295a8cfc7070e1a2d1c3858b490bf22b2438483ad074609fc8cf81eb0cdd46d6384870716961c2c5a48b3d0c9e1c345a383ad074630fc621861b0cde2bb48d8c1eb04fd06b6383870d168e121c3858b490a76073c3848b4b00c6034c3a6874f0ea21c9439387290efe1ecc3b687d3105604dc0d68a57011a2bb430d834704d906b607f87090e0e2d2c37e85db075e0e6c2c283490ba606241c881ad028a070c54d51ad8e0e1c345a38709169617b42f191b50c322cc48dc91ad236211328dcc7070e162d242f483af07520c5c8dd91a2a35b1c1c3858b49167a1c245a5864f235a199c60a51ad8e0e1c2c5a48b3d0a661c245a5864f0dfa1a8c43e87290f5621e4393874f0e1a2d1c8da86191662186c57685ed0bc60eb41d191b3235a115c13f841503be35b4112866f03d62b228d6c063010a26a40e891aca36b1c1c3858b490e1a2d1c3848b4b0dfa30446b4840d082a46cc8da885d0e4e21e48dd91b9167a193c29986a2a3731c1c3858b49182246ec6b4840d082a35046a983e9097646e429683d90776439c3f351bb862a0c5c564803d13f946e66088d69081a1054383870d168e46cc8da885d0e4e21e43858b490dfa17a42f186a3236f193427251b58e0e1c345a386fd0bda178c2ed864308fe11e42438b31167626a422b80d508e546ce15482ab159200ec4d451b18e0e1c345a3870916960efc5988619182210546b451af855646b624380d2a3570aac2438642a353295c0468198a34f224444751a58e4626a400e91a3828627f2391c5ed075e0eb404280e483c733cc69f872303c546763cc87e390461f8a3cdd19d16351c8e3cd8723077946863288d30a33f1c243838b4b0e162d2459e864f1a6146760f582daa33707ac1684d73806a002a5a1cd730e0e178c2ed85671abe156c5a1519999521a6464f45ad967616b454d5197a28a21da8cac3b9232717cc3ed9191910620ca8c7c5e3075e0e8c0cc518d80c2002a8c5c3a307360cd28c4c0530861461e6ae845b1b09205e02e81788e37000c40b88570e3546160dc8170a26317b42f48015001a108a3cec79d0e63220c39847a78f4e44c41ec51838a2a0f9a8c0c0eb22ff0174005517d858e07a28bdc7070b7e17c20b4c37502d207128bcc7030a5a167c2e951778a5a1c0c18683670cee0e44350915f0fa145d61cd85db038945ce0b1815f001545c60ea8194a2b3174c8ac84cc8ae71bfc2b986bb22df174c3768899104930d60ea834f06e20ec20bac54509bd05ce0ba800902e5192e38684990c9530ce6198c35076145b61df858f089d45ae386864a9903161c2c483ce98ff320463f83b0a2d31f3c1c851678c7618d28abd157072145960f5824ca2c7016404751618e5a20c28afc72710f145762e9877f1122209a8adc39104d61f3c44887b2a2b3209c448881c905b1cac41685d28f6f160430f826f088e1edc406c82f1019455e3e68899913622623b0c8850ec140b62ae902ca2ab22443e0515387221f0444887ce8eeb21bc3ba5151893e03b267dc60d0d6530ae15a835303d630a66158c29076133e667c8cfb0761453e0eb81410bd20ec28a6c60d0ccd1f0e0c582cb0f0221ec3e1514b83d60d4c169413b83ae04ea642c54509260efc2114c83990632141d8514983a6075c4ec414183ae05023a2c745110a1ffa8a3c80110291d1e3d084f390de1d1a275c4f309d6174a378c6ff0de14516448877ea287224442d5141902a44fe4378886a27b016c13b808e908f220c423513ba21607f289cc8350be51e8e3d1876590ae1d92588c70d0e121c1c58c8b170c322c42568c00d08ad2b3e1d683a3002e005413f4acb8e1a1c2c5688acb0bee2b3a892d12507ad1fbe41187eea26f015c88347238e461f9289ac7230f4d44ce3d383db22631c8c3f8512f910a1d12896c515025944ae00781f4a2531174879512783ba1c34385860f0c220fa410783d703fa44963f788230f49448e38d8002a2430044005511f87b612a488ec7e9110a204a400c86f1001446e1de91198fb61c44387c70f0005445e391879aa22b439c408475791061d5a889c20f03e90556026817d02a908060ee82009033208c40c4839907217ca888c5f3094e20e641c910f90ae205a886c4030c1d442e2f9879f110a20d2100c2850401442610b81fea20f005400551058e161c1c1d4839b0d161a3428b82faa20703cc653510182fa03f287fc8390be543f64418790a1f71c2c38483a907460b44334473b91061cea87cd0cf100143de06a8057017d43d633b8baea1e743b421a50f190462012877c43d08651c6621988010e321c5e38b8002a1db435440050eba1ae1ffa874c7fd21cf220c3ed50e58e161c1c289868a8e3f17cc41d871d8e3e1c7400150e382fa01c2870c00d21bf015c00550dd87b61fa438a87138e26000a86dc5f307b6436641a90d7910a1fa286ac719106f20dc2f94ba5975218ac5d250d38a2a12e2868c61d0c3e2f1a867c86f106d4336442879ea197077410050c989060aa42fd8640a18f17b42f483dd0831) (ReplayFast.packedGroup 6 0x1c245cc8651059516b6383870b172e1c245cc83a9074616b4326865105aa2c7a2e2c5ed075e0eb404c809700ae038a2d6c7110026018c0ef870b0e0e2e5c3848b990bda17a41d783ad075216b44dc80e300ae171453780970b0a0d240f58b1f06221f040778b1a8f8307343e145c58bda0eb41d780e301361c4403181df0e0e1c245cc870d17261bf42f485e307520e8c0408af5054a186c1a38be1182209bc3d887b50e5e1ca43c38893028632840ca86d3141a04c40a285c5197e06c40dc8aae8b5b1c4400985e3075e0e8c06185ad03d602640498059032916b638385e9075e0ea458f8b1b05971c1c06187110026178c1d783a3059603bc537819500b216b2165c70b0e0e2e5c29d83110e122e641a1870d1726121c15581d10e22018c0ef86fd0bb60ebc1cd82cb0f821c943a6876b0f9e033c09a8391013603fc0d481c7155d1c460ef870b0e0e2e5c3848b990e1a2e4c2f485e3075e0ea41d187110bee17e45bb8ad917c626e452b81d1169207ac58f8343033229bc6028143141a03bc652863b19413016188801b007a283429d80ef02720b2c8aa876a96931c1c3858b970e1a2e4c38885f716ee17e456c8be313721c245cc85e3075e0e8c57a861b187e01945a44a578e0e1c2c5cb870d17261c442fb8b770bf22b645f189b90e122e642f183af0746194458f81eb03de2bd452b8b4897c717b41d783ad007603925a4c19914dd2c46385870d0c211c4658887070e161c342f183af0746066453786110e0e1c4458f8b110e122e643868b930bda0ebc1d681eb03de090457a80e514ae26e238ac70d0e1608b430847118e161c2416086690e0e25742f988350e2a1fa43cf88330e221f6c3858707172e1c245cc865117c60d0c588895d0e1a2e4c2f683af075a1844307820f048208b41f480e51a1e26e40fe81ff05560ee48bb8d4507b2100c6ac4b11962230f25a3d19307792d0e41985f2968314b43514b118e0e1c345c98709173235a430d8af512ba094c5888d6b0c5a013c59ec5f321f210c259dc77f11221daa596c72910bd2c6e0a18a0c95db0ea41d182da95370eb41d18a9b03e22b26006827e953717b41d783ad00162a6c0f5804300e6017c0704a9b875a0e8c02d827e94af05ec131861b00ca026461f4a518e1a1c2c308803d0c1d26a6386870b1ada33dc120861690b7301c60283ef181d202e35183fd10fa202643087f68f3703cc0788a508e4f004c0054581802e0916008824c83c70eb41d482450496003c00541ad83be0b6a046c08d1a620234383870b16921c245a583a90746194416a8b1a816309040fa408d8e1a1c2c058860f0c9a06b425d87070e1a2d1c3858b4901622cb42fb853712861c245a585ed0bc635a430d861915da2cc42c0845700c6021404689a914ae1c9c18a831115922c6c0f581e28b031c1c3868b470e162d240588b2d0bee06b426b8b4288bf17b42f18452835b1c1c3858b490e122d2c59e864f235234c2058c7070e162d243868b470e122d2c22f8b310c3202c459e864f0cce35da058c5ed035a006c2f480b1084217d459d83b30e0e1c345a3845f166211fc3848b4b0c3216043858b490dfa0ea41d1919f00c6111c404880b0e4a1ca442d88930c860e3415282a90da62bb4564864d0ca21e6a058cb3b07860ecc383870d168e1c245a5845f166218645f0847f0b0206b400d870b16921bf41d683a9080635a42fc8ac9049a092c106919f00c62a6c2238b4110121c9441385d3016216b613b809281631c1c2f683af075a038c05980b10b59467e383845f166206b400d85ed075e0eb4072919f13512cee0d6801b0bd217b420d87070e1a2d1c3848b4b08be2cc430c85e3075e0ea4650814309ba27f40988cbf01d214540944a9b8e0e1c345a387091696117c5988619035a006c2f683af075a002402c805722ea33740718c6f153626a40ce80a1197e2cec1ee812c88bf06b400d870d0e1617b42f4845f23460efc3088422a3471c1c3868b4708be2b240d6801b0e122d2c2f483af0752468c30d91a515d9468e384870716961c2c5a48b3d0c9e46a46bb472381ce002a22fc45f0e4635dc8d191a98e161c2433351a38bda178c40ec3bf08991c8e383870b16921c245a585e90bc619343278b3d077e139222fc1ad00361c1c3868b470e122d2c2f685e90bc6186c8dc8aed0e4626a422f84570846018c04685f514ae207459e8b41236e1c9a5a0c1ad00361c1c3858b490bd20ebc1d4853b23451c9e384870716960d242c2870d168e121c15581d10e162d2437e83af0e4d2076384870716960d242c2870d168e121c15581d10e162d2437e83af0c9e14cc393c6a310ee21e439287270efe1d3c4148189019e174c0a281a5013645d454d445f8e0e1c345a387091696186c57691b9035a006c3858b490dfa17a42f183af07520e8c1d983bf167a193c299857d08be17d435188770e4a2074266814313fa03c48d4445f8e121c1c5a583bf167a1c2c5a4864f0e1a2d1c0d6801b0c362bb41d683a9049a07ac3378d6d0c7635fa0d6c7070e162d243868b470e122d2c2f685e9075a0ea48d685f50bf22b240d68c110846093430d861915da2cc40f583bf163619bc3288c14835b1c1c3868b470e162d248d685f9159217d43848b4b0dfa46cc8dd803d007627f44d481cf0a76121c0d68b310b0218648cf806301a6)) (q (ReplayFast.packedGroup 6 0x8ac0f58b0704de0d1c0468101041a450c8aa8c05024a00240738195011e0a540714c058e0e1c2c3868bd30bd2176c66185251809450e385870909ae199a1a3c7090e0e1c345ea834702ba2afc10f870b17a6337c50f8317039e018c37e8203162e0dac14f915a9a63039c3d9c059001509be38487070e1a2f54583834702ba2afc10f870b17a6337c50f8317039e018c37e85ed0bd2108c5c0885b07c634c41018b1706d60a7c1c887cf0e4a1ecc1378b1f23760b2a698c7090e0e1c345ea834702ba2afc10f870b17a6337c50f83170a76073c37e808d041a04041b48d3113860a8c00f8391026e1f443b6c87b0ed934c62f683af075a02cc071479b8e0e1c3466f8a1f07520e8c00980150f362c6e16887c08f371c24383870d17aa1c2c5e985e90bc60ea41d191c482bb15ac38687070e122f543858bd307520e8c1cd815d0f360bfc08e800b00260b4459386510f8234c23cdc15d0ad6087c383870d19be287c2f685e90bb60ebc1d483a307360be40e3879b001644dc009800d05a22c6c872841b17020b4c42d50fba36a356258dc70b0e1217a42f182ed09ba19ba3cdc7070e1a0e6c2ed83af02ba087c17c81c3028a19c43858bd319be287c18b853b039e018c3848bd50dfa05640758a8305da16141a4864d0312465c34f415d8e0e1c2c346815c85db1c24383870d17aa1c2c5e985e90bc60ea41d182d509be2c6a0aec08d0ad61c1c385870d17a6337c50f83170a76073c031870917aa178c1d783a907460bb40058013001a0b4459386510f3603fc0ae819516932a0c2c280ef16ee2cec09a415d82ba32323e2c7d10721057638687070ad60bb400583a30752004c1688b2719be287c3848bd501de2a0c043808902b605741658b7317922c7c35c90a68f371f046608c150262329a176c7070e161c345e985e90bb60ebc1cd82ed0cee2efc08f852501d6070a2b5c3af00ae450a176c7070e1a337c50f85e90bb60bb407380eb198614948e342ed8bb60ebc1cd82ed038505662f183af074605640ca42ed81fe087c0fd87070e161c345e98cdf143e0c5c29d86fd07460e6c3cd864d0d3e21d439787c505da0d8419a8b72843f1c34383870b17a62d248d0805b0016087c55f811d023e02345df868f0cee34d210fc7090e0e1c345ea83a323422d2402d800b01ce178c1d7819515060d2466f8a1f0f36193407f870b17a60c5c29d81cf0dfa0eb41d4839b0ad61c943b587cf10ee04dc351869f003617d4338824b05fa2b94046821f21f515ae38487070e1a2f541d191a11692016c00580e70bc60ebc0ca8a830692161466f8a1f01d2073c03185db0efe06240a5856b17911e6e38487070e1a2f543858bd30bd2178c1d783a9074603a407382d509be06545938bb30f36194465351a196921c1c3868cdf143e0ea41d18cb300b6002c8d082d523931c3438587090e0e17a42ed83a907360bec333808d020a2efc25691550a494686386870b0e121c1c59386690e121c1c3868bd50e1646845e951c7820a2efa5a4c70d19be1c2c1d683a9002600341218b490c2244c28e2c4e505b62c6e5d98b1b164d470e326865105aa2c9a8e0c7250f6609aa8dfc1cf0272034c3b6887b0e9d337e8de91c10e1a1c1c3858bd3022246fc08a811301ce2afc5418bbf011a1a3c33b8cdf0292462c5b951c195b217a41d783a9001a050a8dfc5e3075e0e8c8de80e7032946f61d783a90bd204fa8ddc5ed0bc611328aed15d0311113e2f685e3089d46e643f91b7905e1dc28dacc1507e23512510c5fb144143ee1b4839096ef0d240c5485b96ee216c69d83f31a7d2b5e386870715ae17dc87d4ad78e1a1c1c56b8b80a2cb0eb41d49164941b17e450651b38eda21ec41447298e521d428d6c89b0f0d469609c8b3b0315468e38687090e0e2b0430c8abe90db22144364ceb83b633aa8cfc22b03ed45de2f485db0a4a33dc69a51558e161c1c346514380b245d2881c70b0e0e0ea41cd82fb05fa147c3454cf78e1a1c2c3838cf696ef216c1fb8b769727354c6b084f51af12c7e38687090e0e2c7c5c98bd4a1f717f457250f9887a351a56bc5f915ad28860108c0e942f288433b8a16a1b31c24383870b17ae1c345ea85ed0bd2108c5c185f7003e303a67bcb970c322f4c602c677177d2e5e38587090e0e2f5c33b8bc287db1c2438385db07360ebc0e38ac10e162f5c37e85ed0bd210646358d3f1a9e32f45c181ab07da174c351915f10512e4e30e8b08963f1c343838b1e96ef0fc46a74b498e1a1c2c30b870717a6287c5728b810bfa008c6074b1f8c32187c58342d38e1a1c2c2f685e90836183a165c2d3059643ea58dc65122050b4e383870917320b2c3858b9707520e8c16991a1163d2bd620a83ca95b3016c0054aaf8e1a1c2c11b861094df1c1c3868b930e122e641d183ad059609fc57a861b1a59295e3968754941b007460749b9833a31aa388c05b01250b2e3888013059607d413b87108f870f542d6d0d90be50b2e388806303be1c1c3858b970e122e643868b930dfa0b2c5bb84830bee16b457a81eb163e19443e0860f1ad91f0638587090cd116b6152861b068e09bc32191430f650b2e388806303be1c1c3848b990e1a2e4c2d6801b007626e40e882ab090e034c3a687250f660b2c58f81eb15ea186c1a3826e85971c1c2d6803d141a00ec4dc870b172e) (ReplayFast.packedGroup 6 0x1c1c30c872f23462a1c0a48b7485430eb41d1827e836305744cb806b1341057603380691495032605a870b0e0e2a145228997141a275a05ac70d0e0e178c1d783a302ba02d40cc8a82816b0574383870d0bda0ebc1d683a907460e6c05a80ff019203948a789c3143e0a84165806717d204c46104187963e30fa0b4c3ad074646c2064c15d0bda178c0648443039a1c24383870d17aa16141a4801b02d206c40c48343143e1c2c5e9853b062e061c0778b27016a03fc0ae85ed075e0eb41d1806700d6270c58380e104fe017c00781eb00164724369c2950411110e38487070e1a2f542c28349003605a41a18a1f0e162f4c29d83170886061a0d8c7090e0e1c345ea85850692006c0b48343143e1c2c5e9853b062e061c0d8864d088703bc0658b2683631e1439588950efe1c9443b88270e0e1c341a18a1f0e122f542c283490e162f4c29d831702ba1bf434f86d318620574386870702d2178c2f6845305961cbc1d183ad163e09fc00786710e162f4c1a18a1f0a7602d407f870917aa16140e686fd0bd2176c22181b10ba603ac27e8525177d1cbe2208c26830f07340c34169816a03fc38687070bc6176c1d7839b028a070c55f814b02d1061e09c8b3b030d16a60508c6e88bf17a42ed83e30a450d0e05a80ff23790bb625584dc8543057422f40b582ba17b42f184530e1a1c1c3848bd50e162f4c1d483a3238602d20d8c15d0e1a1c1c2f683af075a019c4e180e102d7017c00540b5816a1c94165888f0e121c1c3868bd50692161437e86d30882057461841698ada2f2208ac05d0e45032e1d483a305a903262298a6e818f07ac02140b58e121c1c3868bd5069207340ae870b17a61bf42f685e90bc60ebc1d6876b10ee031c59380b5143e14ec18b8137026a006c07880e51766270c00e801f15ca2e0406581df03d62c1c032811508460324272411585460ecc1df82cb09021eda065c6fd075a0ea41d182db049a032632685f50d4502d62f483af075204fc43b815d0e0e1c2c3868bd30dfa17b41d783ad01962efc29680b5138603943cd803700722b9430b8315187a327c350817d019102d6383870b0e1a2f4c0658bbf018e2c9c08a80b5062a05ac57240b58e0e1c340638b2701962efc3e781cd0e121c1c3868bd506921bf443b870b17a614b408a8391104e17a41d783a90746050c0b580b5001e0bb416d864d0d4502d61d783a90bd2050c06187070e161c345e9852d0dfa0e8c02180b500160d0c16a864d0d3d02d6383870b0e1a2f4c296870917aa16140e6815d0dfa17b42ed80b5157e16a41b585d3162e120423d8a6f175a113c05b840508d902d638687070bb60ebc08b808d06c20d9c5b98b17016a05a20b5c3af075217a40a1801b0e0e1c2c3868bd30a5a209c3a6870917aa16140e686fd007a00c45c084850ba645e406885a91792026c55f811122ea05ac00541158e1a1c1c1d483a3054e0a8c572919b160d032e383870d0f9e1c245ea8349039a1c2c5e986fd0232045408d8abf011a0c341b483910e0e1c343c481cd02ba1c2c5e985ed0bd20ebc1d683a90286032c0d889c3006e03843cd86170136327c61e817d035d06c63868707054e0a8c1508ae5160e2c5c01882510015032e3868707007200f44e182a715c9031e3e787890ed61c24383870d17aa0d240e6815d0e162f4c37e85ed075e0eb4188821f143e06c42e3852d0a6e2efc5c091bd0232046c55f808d06d20e440db809b01c2270c065870d0e0e17a41d48389054e031c57281b7007a2afc08c814081971c1c386870b17a606c429b8b810a5a2efc2e3876b043e287c18887cf0f121c245ea8349039a057437e8c250232046c55f808d06d20e440db82a701962b9401e8be883631c1c386870b17a61dac10f8a1f06221c245ea865110ee1d340e686fd0bd20ebc1d4869f0d461cbc07a8143027e2ecc00d82ed0686002c0d8879b13862b5c44680d295af05743868707090212145378b81077e113a446c70d0e0e0a8c1508b0704a22c5a3cdc03700722b5a0d8c3af07521c1c386870b17a61dac10f8a1f0bd21cbc09f83110e122f5432886fd10ee1a7c3e78789069207340ae85ed075a05f40648bbf0232046c55f808d06d206bc1c8809b018e1e6a064c8270f121c24383870d17aa16140e6815d0e162f4c37e85ed075e0eb433b808d022e2afc2d485d30362026c064879b81c2270a1a1c7070e161c341a18bd28e5f1c1c385870d17a61c245ea865105821f046534343822a044c5df867701190bb6019803115ad087e18881cd0a7603bc09a415d8e121c1c3868bd50e162f4c0318cdf143e073c29d8317043e2c9c1768b4905da1e6c383870d02ba2afc66f8a1f039e178c1d783a3032a051402c91730686002c5b9888d02c20d8c3978bc90f0e16940d943438e121c1c3868bd50e162f4c10f8b270ca20d0c3cd86fd00b245cc0058b7302c22f242bb86b90d9d0bb638487070e1a2f543858bd3043e2c9c328879b02ba2afc66f8a1f062e14ec03186fd07520e6c07f8101011a0bfc338869f10ee1c943bf8b771506456c02c800b01d619a41764b77839e16140778b76a2b7178c1d783a3032930168cc8ca6868f21843d5421f843e1e6c1d483a305a209dc0fa426f839e469210fc79b0e0e1c340ae8abf043e337c50f85ed0bc60ebc1d683a907460b4416a81df0e2a))) (q (q (ReplayFast.packedGroup 6 0x40c202878e8303283457541178e0e1c242278b290e162f5c05a83af0bda17a41d683a9022e06040a1842314462e0c86c85f710b6271c64f830d181e032407180230262015c5758cbd049a03a40f7800a8303045c3838709089e2ca454381cd0c9a1c2c5eb80b50dfa17b42f483a90736006c1a183170a7606042fb85f917062bac20c8035007603244e380630556121c069874b0ea61d4444d882f10c21ee443f876f0d3e04dc33880ff03c6002c2b58ac1020604045e18b4b218e0c0c1018bb103f62c64050836b0c5a0a2a0f1c3a9074600248cd808e83031c24383870b17ae0d0c29d83170036045c54381cd0c9a1bf41d785db0736327c18686a301e221fc5da882f0ee204dc07f8181001a078c00580eb095e070c66c8bcf02962b020f1c7090e0e15ac02c8057158226e466c418188ae1c24383870b17ae0d0c29d831700362a1c0e6864d0dfa1a8c43f882f0ee204dc07f8117061a34fc64f844f165217b42f483a9074603243b58c3d0832353c075818117060fac1f6805d03c608ac16844578e121c1c3858bd70c9a0d0c18b853b0dfa1a8c43e88610f56006c2278b29016a0ea41d18aeb055208940ef82d0871f111422b8b988687006c08b87090e0e2a1c0e6864d0e162f5c05a86fd075e17b42f483a9144604fc1a18419007200f406489c715d6018c15584870bf20c54069830d0ea614544178bc310fe2d021a1c3af075217a43838709144604fc08b844f16522a1c326870b17ae02d437e85ed0bc62e0c24185f70a6e0c34074834315d60aa418a86a310f221ec42e864315362c7c2268b9886871c1c3848a230062002c030805b0ed50c3638487070bd2178c26e83431769045e3838709150e0734326870b17ae02d437e83af0bd20ea41d9914309d62e0c24185f70a6e327c6af855700361cac1fe8387071e0c3418a83170fe61fe43fa8b4b15d6288c44d882f10f600dc09f878710fe1d3c4e380ff0236045c34d80d317862b040be84f10365155e05a87090e0e1c2c5eb85f71abe327c1d785ed0bd2178c2ed83ad0752050c6078a23003e04c44e38cbd01ca038c89b80e70ad233642ae8bce89d7450c3838709089e2ca454381cd0c9a1c2c5eb80b50dfa0ebc2f685e90bc6176c1d484eb0286108451180c9062e14ec00a869d1732171423f858322ca2bac2fc8a0d193e303c6af86a3138e04c443c8073197a21ec005882901ce174c66c85570ad22f3a34ec70b0e120efc33344eb8e121c1c3858bd709d613f618a831715d600f451144eb880a006c8a1864d0e121c1c3858bd7016a1bf42f485db0d3a288c29d84eb0bf22bac01d89c70556121c3cd869f0ce214845e184fd17320efc5da80f119361cbc64b44fd839a160c03380d30eaa1d443ec886110621dbc2e984fd026d1e6e05a848705561c24383870b17ae14ec0e6887910fe21ec417874f0ee2034c09c806701e22e641df8bb489d71c24383870b17ae1a74511853b080a006c8a181cd0c9a02d437e85e90bb6327c6af86a301e221e443f8bb510f620bc1df88290ee22e6409b847f0b0603fc275878f8a462f0a34ec4050036450c0e6864d0e121c1c3858bd7016a1bf401c803d138e2bac15584870bf2357c6a7872f0d3a21e4333887b077e1d3c5cc806701a51cbe38487070bd2176c33884f50a422f0a395c4830bee14dc405444f8e161c24160866883e30bfc0f84343993e34fc25f8d5e83e30d0c5a541b194422e0a0aec7090e0e1c2c5eb85e90bb60ea41cd852505fe2f0c0468677020e330a064c1f101921cac38385ed0bc60ebc1d683a303320574073844f0596061c0d880e101ca06e4005870703620044015872f0f0b1454093444f8e4a113a0c3c18705951c96385870907520e8c00583c5002e0b44337415d8bc617b40f8872508a60ebc1d485e9027e0e8c2f181990e0e17b41d682cb163e328465f8c3f02ba1cbc3bf80e5182204c44c6477f802210141e5472f963e358465087070bd2178c26e8d41097e29cc0358af88e4b07c48a1844f05962c7c2afcc3f087e35021a1c7090e0e2e5c1a18bc28887073c18b853b026a46e435142a1905e1e120f8c0c90e561c3438585ed0bd2178c2ed83af07520a842219103011a455469681f10016039c075855f027e34d42928a6f08ae1f040f5872f0efe1844392477f880a0112392c7070bda0ebc1d680e50efe1c944de477f8e161c1c33b810515d2271400e8bf48e5f1c2c3838a168e4b02d438587071782283456e41f183e21f022afc0e701d645da221c2a10e161c2433481eb04a608221a1c105198503261d1839b066a0322088c11114fe29940a98a3c8223110c551814b16d903263bf85e307460ebc0cb87070bda114c16580c9163e33743928d7d0ac229fa064c5e30bda114c165870b0e12199c334877f07460ebc0cb872b016a1c3438385e9075a094c13f81f103d6002c30882090f1e0d0c88184dd01da044404691550796047c696840519ee186439780e50192362c2af8bce8f1f176c1d7839b0e9a070c1a1477f8bc6176c2b6476b987a33640be8c9e8abf157c61c817d19351d3607490d28e57017c395472d8e5a1e3a395c06104ae17b41d683af01c2178c1d181970e0e114c1658b1f0e4a30fc0ae89968e4b337461f817d1941110e0a8814915750d0e2f685e308a60b2c69685e307460ebc0cb80b50e12) (ReplayFast.packedGroup 6 0x1c1c3858bd7075e17b41d680e1007600e40318aeb14460c540e7853b01060fac5da84791612020454380f104de04e41a08771165220bc57687ad03be089223cc7070e122e6406480b50c3a35dc6a0846319410fae06485e90bc61392041c7090e0e1c2c5eb853b00c603242f485e3010a020c5848a87068a0fac137c0f10afe09ba221c01b01921c24383870b17ae02d41d785ed0bd2178c1d685cd0b96121c23f89c71732038401d8039010a020c0318aeb14462c245438315068a09bc07883ea861b0fb422780b50e121c1c37e85ed0bb631ac6a784c3061a190423c8442861b0fb40648d6d089e006c38487070e162f5c1d483a310be219443087d90f5e0c34511803d15d60c5411281df098f327c16d82c716510c363b7887d17be353c38487070e162f5c37e85e90bb60c5c29d86a1026e19c427f80ff0619113e05a87090e0e0aa41558aeb0076271a1f6c01b01921c24383870b17ae02d437e8b83090614dc1f68a23089e35b46358d4f193e118c1fe87f9105e218c261864121920aac5758037138d130e38487070bda176c232844288c7032438487070bd2178c1d984c907d5113e383870907da288c385870d0c2e08dc01b89c703e317b42ed83ad073607c21f6c3ed01fe1c24383870b17ae2e0c29b80b50906006c38686fd039e0c5c09b87710ee620bc3ec887f0ff61a8c1fe83b3089e185c120845781921c24383870b17ae17a42f183a907460b6c2728b290ca62ed2227c7090e0e1c2c5eb86fd062e2e0c29b801b07da03fc0e78137016a120c3b987d90ff60fec41885ed0bb631ac22785d308c6110a227c0b50e121c1c5c1848300361c2c5eb853701fe073c18b81370ee61f643fd83fd07661bf43b8882f10fe1a8c06485e90bc6130c1f543ed8e121c1c5c1801b01920ebc2ed839b038e2b048de8a23089e35b463583ed1979113e3838709237a288c5c1801b0e1a1c2c30b824108ae1c24383870b17ae0c5c06480b50dfa17a42f183a907460b6c594844f0e56329c1d980f307d5115e3838709237a288c2ed839b075e071c5608b83003603244d48caf07da315a227c7090e0e176c1cd83af038e2b041638c7b189e0fb60d583ec888711cc5d843ed83961c24383870b17ae14dc05a85f70906032437e85e90bc6176c18b81031786149c33886a110f221f443f887b10c220bc41487f70ee2174c1fe8139098e0ecc1f5c4e5176907c6239829b0e121c1c5d880b5163218b4384870717622c640518c7083c720bc3a941698556121c0674117838e06ac56040c9822e17d432687090e0e1c2c5eb870d0dfa0ebc2f183a3019207c40f183eb03322a1c1f68a23062e14ec351887910f61d3c0b48be30c2105a60e6801b016a1c2438383ad0746271c01f82ab090e09040b443ed822e294406443eb822e0324384870707d6294451143eb80c6032400d81170bea193438487070e162f5c05a86fd039e0c5c29d86a310f221ec3a783eb235e271a1f5c70b0192045c0f1870d00761842186c52717850576385815c83e3032400d81170bea193438487070e162f5c05a870d0dfa0ebc2f183a3000e00343e08199150e07340f88b830c2e120c29b8031005a288c4e3831705561a8c43c887b0e9e034c0328a9b161107c638487070746178c1d7800d03322a1c0e6800f0036045c2fa864d0e162f5c05a86fd075a00cc0178a23138e0c5c29d82ab090e1a8c43c887b0e9e05a6069806504fe2c22064c1170bea193438487070e162f5c37e83af0bda17a41d483a30286288c0f181f101fe110c0b487c10836032410f801305a1087e383870914460ebc2f485e3074634c40ca8a8701e22ed426e80e90a2a002c2b5812682d31c24383870b17ae0ebc1d485e90286288c29d83170c9a045c2fa86fd0d4621fc4178771039e07c407f813703c621e443d88290bda178c1d683a322860fac18683bf17320fb40cc80e5150e271c10f801d00ce2ca45758169030d0fb605a847f0e121c1c37e83af0bc6176c1d18d31032a2a1c2c185d30ad22f3c2aa855919ad0c36384870703c60fac37e864d022e17d41d783a90bd2050c511870b17ae07c407f84430bc60e8c5da83cf01e22a1c0ca819900f2039c39241f183c617b42f481f1061a106c1f5c3c323510c360f883a9074603240098b1a83e3078c38487070e162f5c32683af075217a40a18a23062e045c2fa86fd0a761a8c43c887b1052073c05a85e307460c34064840303e20f745d884790cce137425584ad179e002c2d080590ba606542bc8a8683e31c1c38483af075217a40a18a230e1607c2186c1e30e121c1c1d783a90bd2050c51185ed0836450c18643438e161c1c345430d8bd2176c291828b8e161c1c0f8c68b0e121c1c1d4839b03e1078e385811702bb1c3430741178e121c1c3858bd7016a0ebc2f485e307520e8c08b8195033201640f18143144605745c185f7193e303c00f8131138e32f403d872282bb1c24383870b075e17a40f183a30bc6045c0cc819500b217b421184212262450c005815902c2039c5608bcf02ba199c34583bf07ba2e642128bb083c70e8c2f183af022e06640ca8059028a193438487070e162f5c05a86fd0bd2176c1d4801b001a002c8b980eb02b205840738b7515822f3c09f815d06c6072c2d28a230ce20c5c29d869f0cce21d426e889b07661e1c39581b31706)) (q (ReplayFast.packedGroup 6 0x32438487070e162f5c05a85ed0bd20ea41d1808301122ed429980cb0bee17e45c18aeb084200ec01e801b089e271c51181d1090e034418b875110c21dbc09c80f3030d032e383870901122ed43858bd7019235b432980cb165102266948137010600e404d80c90e121c1c3858bd7016a17b42f485e30bee17e45c18aeb08420efc1e1803b0036113c5cc800b138e11fc0e880d10eaa1f6441884df095a12bc5e18bcf0aea45e2041c083016a1c24383870b17ae2e0c2fb8d28810700e42028089002e05ac06487090e0e0ebc2f485e307520e8c04180e701d604fc0c082d509be060c511408381921c2438383af0bd2178c1d483a3028606040ca82d50106288a09bc05f0071022638487070e162f5c05a83ad0752093457585f9011101de386870b221900e603b8039026e087c206840303e303243848707075e17a42f183a907460b6c0a1845709ca2ca451181f1194d087e09b80770072032438487070e162f5c05a85e90bc60eb41d483a305b6022459485f915d60934202803d191a139451181f181e62ed209bc0770e121c1c3858bd7016a2e0c2fb815d011303246b68cf30e121c1c1d483a3098d01e618a822480ef077c01c80c90e121c1c3858bd7016a1c341d785ed075a0ea41d18077138e038c070800f00f22e0c2fb89a9026e183c04441378796021408bc2d503f101e606487090e0e1c2c5eb80b5080a103401d808915d617e46b640778072032438487070e162f5c05a83af0bd2178c1d18077001e01e40cc8a87022e101420684e501122ed46b68ca7188603d42fc806516522bac0f58b08822f1c2438383a30bc60ebc03b800f00f2066454380b501861c2c5eb85e907522e0c02080430bee04fc120876b01ce463203cc01b016a121c15581d100720f4438487070e162f5c03180d30eaa1d443ec886110621fec3b78079170617dc29b83fa80f3006c01c80c90e121c1c3858bd7016a1bf41d785e90bc6176c1cd8405081a13945da853300f202246398d6d1a8a17e42628aeb0ba600f4511821f062e045c09b40898e121c1c3858bd7019217a42f184e5176a01e426084631a7a34fc34c90e51a8d01e66538c95180a12f48728c9a80ef00e406487090e0e1c2c5eb85e90bc60ea41d1807700c6004c03c8b830112329c0c0840309ca06c65da81ab8ca6061e16a8b288303032465387090e0e1c2c5eb85e90bc60ea41d18c0505aa2ca43298bb521ca137a044c7090e0e018c03c8b83075e0ea42f481431446030c01c80c90e162f5c05a85e302ea2a1c0788bb509ca100c0d5818080f31c1c38483af075217a40a18a2301921c2c5eb80b5003e0e3c60a846317e101de3838709075e0ea42f481431446077c06480b50bc60e8c0cc8079150e03c40778bb51652139403b806500ce2c245cc81eb077e2bac58881b080ef0ecc38487070e162f5c05a83a907362fa41c7801d17062bac1df8c2b030d00e63848707075e17b42f483ad075200e407189c700ee050c5118079044607c4044842083e301dc38387090bda0eb41d7803901c6271c3858bd7016a2e0c2fb81f118d6303c0628c3c83e31c1c38485ed075a0ebc01c80e3138e022638a81f080f330845f880c5189d01de384870700ee2a1c03185ed075a0ebc01c80e3138e1c2c5eb80b50bd20ea40a18a2300f202241d9838f17060fac00e8aeb035609ba1f5c03917d6301c2618c12871f14ec24382ab03a217dc00f80d307fa1d543ec87fa81131c1c38483af075217a40a18a23019217b42f1841b09ca2e0c5da801f01e22fc203cc0c90e121c1c2f685e9002a004c20d845721f62e0a03bc7090e0e01e41c78ac100ee0224005438f8e121c1c1d785db0736071c0e28d3101130054044808708f22c2203cc7090e0e0e3c5c185ed075a0ebc01c80e3138e001c06487090e0e0ebc2f485e30bb60ea41d18143032a288c69880eb02c2007c26f8523179e302c5da84a1178501de38387090bda0eb41d7803901c6271c05a85db00ee01e42368b0917322ec430e85a8871f00e42f485ed083600540ba826f989e325c2618ca482eb03243848707075e17a42f183a90746050c0ca8a2300b2002c075817505aa060e5da80f3165100e638487070e162f5c05a83af0bda17a42f185db07460e6c00d80390bea17dc2fc8b8315d6113c20c803d007600d451189c7039e0c5c29d848704de034c8df87530eaa1d4441787d910c21f54418876f026e03fc0e38ac102062f0c291818303560654186c0eb0f6506ae06487090e0e0ea41d18a8701e203bc5da8b29077e0b6c0f5809883071c2438385db07360ebc07f81c715821bf42f183a3183606640d481ab150e0e440c185d284df1c1c38480b50e162f5c01c85f7170617e4575803b138e09bc11581f084df018c05a87070e121c2c5eb80390bee2e0c2fc8aeb007a288c646822381921c2438383af0bc60ea41d1819905b6020e54380ef165100e638487070e162f5c1f684fd07da113c186841508861c1c3848039138e074400d8083105e1d4c06880d304de21943ec87af10be218443e870b17ae1bf41118aeb007a0904511853b08ae1a8a137c063016a1c2438386fd0bda178c320864309860e3c69d4223844607ec0f840838e0e1c2401c89c707da0c34227801b0e162f5c3d681f103f608dc5758315044500e61f6830d082a113c00d80c90e12) (q (ReplayFast.packedGroup 6 0x17a46b9880a8d2734bc69c839b07520bf422d85e90bb6148439784c70ca6190c8c545599a461c2c38385ed0bb61564349868b09ce145c23591051a5e223c22d83db0fd222143ff8d291a7234b4446863b0ed5223e1d785ed0bb60eb41d4839b00be0a544448209017e070c075800b005a093400980e4911b317c02984349113017c14a80c08d271564349870b0e0e17a42ed868d0d16139c29182f91a1a344c683888788b620f62ad911e8ab3156469c474b80221082368c83d0e161c1c36845598bc6176c2ac85ed08d634bc22d84c70ada01843c3874a90fb047417f45598ab234bc2f685db08d60e8c1cd833500c203ac22d874b8e9634a243bc05321b91d2e43b870b0e0e17b42f480b5175e17e42fb8adb0e962de23fac05321da10d42a884b88ab317b42f485e30bb614842ac846b0ace1e7c3fa8b9309d618ec12d80b50dbe1bea43cd0eb08691eae03082950b411e7e2f685db08d61e7a2acc5e30bb6159c2f485210e1a1c246b187ab1aea15642ad8255176e2ee430d8afa90eb0a54106479f88b61cba34ec6df0d391d2e6b984208d2707ec43a91050d261c2c38385ed0bb611ac3cf868d0d1635746c282dd09ce048c8c3874b05020a1442e8c768f3f348c43a81fb220a21e43cf84eb8bc6176c2b385ed08d6116c263c4c709e213aa3cfc5db03f644142f6846b0d26116c1d1839b066a01840ee85f3106a22143cf8281050a168462f487990ea07ec882864183ba1c2c3838d630ab61a2c273864089d71c2438384ea90eb34e4697887510ef1b7c69a4875816a34a431d8d2c900b208c402842c90e30154894485d80be030242dc6df0169202e1e0841a8d271c2c38385e90bb60ea41cd82fb0a461a4a3cfc70b0e0e1fa43cf83db1016432a3a4c8230e91214627f83da907b1c2c383883d21ea023241ec6730cf22cda41cc3af0bda0eb4071800d01c120a636286569017139c16e868e8ff703a409647f990ae21c20f4c1db03d11fde42b88888da31b445d147ab8f5636023d7cd5d0f5e362a3dbc7b71a211fd66a78d6f09ea357a34dc70b0d351fce230845d1aad1a6e34d87cf95c217dc56a47b79a0a13d468347af89ea359a3d6c5db0bda026c2398d851aae1eac22e872e8f57355c27a8d628f4f22143f483d68f3701f413f47918be646443c8402b837200ac05e478f8ab6158466b47878bc6176c2b6877381d6159a3b8c70d0e1202d45e386b716cd1dae3868709016a1ad45d5475587b618d43a9c72b0fd51d4600b81f48e9744cc865472f8e121c1c5d08ba30d6a2e6a2acc7090e0e15642788b650d6a2d8a395c86f10a51c96441879103c91bee38687071b02359422d855b0df51c8e86687dc8df72e9458a45598e121c1c2ac8b5e8d3b1b0486a88868c8319046b1469b8e1a1c2c5bd8bc50bfa2b7a329c6530d3a356a329c69b0ca516a638687070b522c4a368cb330cea2e7a34ecd4d09f232da34dc4f509fe32e230bc61719fd13f6386870b0e1213f2329cd6509ee330a321c0e7037204b2320c8390951185e69a82e71965172e88581fe80570ebc2f483a9024a00ac0a145c58dbe18da2d4cba30c562e722d0c1b9018115e644288508ad7361c6b291431a8d15665dc86b71775155e41e85f28aab19e436044fd97a22b8c2fe8b7e89e31aec35c803889d7131c5d486b7174d131e384870716aa2d6435a8b56898b1c241658b530d6a2d3a261c43d19a511e657786b7160111b6317862d0169118e0ee913a88af35746be845d08822e14534814b154d113e1d683a907460e6c6ae8d7d19f21174220826915e1111e2f685e308a6176c2b6870d0e12306c6298c7718de15842208443971a2e2c30d8af2883f07340788313027110761ac818687f71c1415485fb0c850fb615b80e087d718d421890f110b10e3e2da86fa871b18cc2fc867c8517127415f80e284df10742f3841e84470d7436d421f836a1e1c44d874b0efa033c1c6818883e3124c2c485f083631c1432041ab893603820cac709064a1984357418783aa06620c1c3490da106060088af48193046c18e80c882eb17542ec845282c314fc2dc848d0be105761da847d088d05660e880670b06062a09bc2c71e2d032e18b853b0ba646cc09a40c98a8604fa01cc7070e1200e409b408384fe098201cc15d0072015c04d87090e0e02d41d785e30746020c00d80d50016271c06581d10556121c0688a870e9606548b9815902c2226c0a28b7515822f3c3c383630b4a06d2041c0c907520e8c38387090bd2020c2f184e5176a1c2c5eb81ab0e0e1c241d783a90bd2050c51180c90106178c2728bb502ba0e8c60a8ca701e204c45438cc11a6206520aec083001a004c0f84137a31e2a1c065c08301921c2438385e90bc60ea41d184e5176a032c07a818681971c2438380c90bd2020c2f184e5176a1c2c5eb83a9074606ac65340838072032c02f80828197032438487070e162f5c1d785ed0bd2178c1d683a90746004400a80170332039416d8143150e271c5948a2301de329c5f88653003e2ed41e18b828107020c00540898f4e07fa041c1370106032438487070e162f5c1d785e907520e8c0448ca7082a050c51180cb036104de04187090e0e0ebc2f485e307520e8c04484150286288c0658bb501e22a1c0ba8198819703242f485e309be12b4074828a81130574041c0390136) (ReplayFast.packedGroup 6 0x18e4310480f802e0f3a405c43d07791fd622c84308fe7206425247e9802e07e23edc43107d210dc1e547d98e26435c1ec47d7894a44541de47d5880a01023e9c44108611f4621890e9076d1f360098d308f9710f41dc47c98aba12a23e3c45d07b51ef659686fa843f073410f457386ca15ca065c1cf0195107e29a841e82bb15ec0ae41838e02060a3dcc70b19f51a8e38186a28d431c0c3504189839a06220c2c1cd0309062e0e6818a8ddb1bfc37646ef8dfe1bba375c6ff0dd51a7e381869e83cb076c0f241e783b6079a069c1d101a5033e0e880ce8273073c09c4135839e04d2367c7010d9d18fe382863e8f1b20bc3c640038f96000a3bdc7cb0ef51da63e587688ebb1f2c3ae47418f961d0239cc7cb0e71122641184888ef3208c3bc476790461d9a3adc8230eb51cfe411873e8e6f208c39b47b790c21ef23dac8610f691ebe43d881e8f5b21ec3e347a991221f223cfc85710d11dde42b87768eb3215c3ac476b90de212239ec86f0e791cce44288408e5f221439947259106219a390c883107d17ce41d85f28ba720c42e946fb9056174a37cc8270ba51bde41285d28913203c24443918faa0e4220ec7d30721000e39080028367072c0d941b5839606d20d7c1cb035d03460e880d083ff07740ff41fd83ba07f20dbc1cb036d0fee24183fa810f021c20e438f8e0e0e3a111c70904450fb60ec83ec835707640d546f5802e0f320b4c1d102d11bce007919e8db7076c8be46d9892645b236bc01322791b56190914a81cb076407240df83b2037a071c1d901c503860ec80e0832707540c941c783a6071a0e1c1d30385192638686488c8f1c3432346458e1a19120a1c1d7028504f60eb813c827f075c09f46b38e161aca358c70b0d611abe38586ae838b074c0e246d18e0e1be2349c7070ded194e38386f48c2f1c1c37945a98e121b6a2d0c7090db1156638486d689f71c2436a428b83b20a2a064c1d70191131e1c887d108eb21ec3d4446f8722174c8b087d688af17cc3928832889f1f341c8444787221f643eb43d5837202f21e1c05701aa024a1d7c0e70372205a1a1c1dd22110b4e06a80ba84bf01742d0419989ea20f20cbc5f3219e214a044c4750bb211ba015cd23005615641a184e701121c54697845b07b616a43f440898bda176c235870b00561c1c0cc868d05ba15641a184e70e1a1c24307861107d2083c0448d131a1a342c22d83db0fce1fa444188850fb620d40cb8d0f2286199c68184bb0775065e2f986c512c9045e21e8718811b014c894402b83321564015808d1aae35746ad86df00720b4c8a18d590d8a354a046c5db0bda0234239802b03321564386870b075e178c1d1860f05a613ec074844f0c2e048c08b806100b6097c12b856d088e065c22987f3098e115a08bc1990e161564386860f00560b4c27d80e90c2e139c1f4808d00160f0c32984b708b6154408b83d48c2f178c2ed84b9096a15b41e1918c889f00ac27d819901d21c2c2ac870d0c1e0fa41698aaf0c22176c2f6808d08e61c54106828104ba002c39783c3002a185c25b844f09ce1544329845b07aa1fa43f5888510de1ffc42984350b8a014c63a44fb87520e6c17f84fa85a72abc169444f875a0e8c13f8c77089e3122329c55900561c54675808d18e21fcc86d4617875e17a41d48143025113ee27d855900561c5467585db0bda023423981990bd2149c30b845b0da21fd463a46178bb617b42398d8118e21fcc36844fb8bb617b40468473033217a427d408d805606642f685e30bb60ea41cd805f052a21d417f80e90ca611ac2d0856c8057348c2ac870d0e16183c1f4808d0aa200ac62f87f307ae045e3f488850ffe2232015c5e30bb602342b680610f0e0e6c1d482fd0bda11ac2f4802a811b34e41cd83a905fa1c2c2ac870d0c22183c2f685db08d606642f483ad07461a4c62f87f3011a131c30b825f04aa03a46b982430836450c00b81168d270e6c1d482fd0bda176c23581990bd2194c27dcd2f01d2149c27d445799c2115c624465380be1c2c2ac870d0c22183c0cc85ed0bd212dc6b9800b0786106a2d4c88519d644e2046c709011a2ce435a8b34805700ac29385a91a5d190644d87b88b530e6c1d482fd09f734d422d86d0805700ac00544eba1ae1e4a0cccd230ab21c3438587070bd2178c2ed860f0c22159c1f4820f09f61a2c34684e70a46048c09082dd05f206642758d130113077404444eb89d619020ccc70b0ab21c34308860f075e17b42f485e307460e6c12f83351ae6002c0b8841b002a066227dc65309f6194c3b5845b0bd2176c29085e30ace17b42358559075a0e6c14d85a90f6e1ebc89386fb050a13d463446538bda176c235870b0ab21c34308860f0e0e17a402f86530d161a342918123024235cc05e800b083600545f1465380be17b42ed846b0e16156438686110c1e0ea41cd8653155e0a5443a888905a602fc5f1887d226d194e2ed85e30ace17b423586928c83190468644fb8ab21c54675876b08b613ec3d7887718ed13ee3b5845b0bc6176c2b385590bda11cc2f485210bea0e8c1cd879f098e194c19a806101ce002c41c8d350e0e1bf42f685e30dbe13d427d84ed007202d45d489bb17ba154c24385d31056218442f91ab0c36186457b82cb159e11323b5c5e30bb6159c2f485211b021eb4638472f8bda))))) (q (q (q (ReplayFast.packedGroup 6 0xea431f824d07c611c402f800b002607b42298c3101ca0fd231fc02b0e121c3405a85ed0bc6176c1d683a307c611c40b590e1005a003c13f845318620fd64e08b0500d22e42122c15d0e1a1c2431f8245178e156c6b083f518ea02d2122c7090e161c340ae863f17a20fa427e80b5048a35e434c86731aee2ef462b8666848b178c2ed856707d217d4385870721ca354c34583ef18ae09146a0463f82ba02d4386870b0e0e178c2ed86b5005635d436f8d7921ca35842b3897321fe443c345843b89ce12a20aec3e90bf617dc0ae843b0c76186c30c802b0c7e360432b867b1a1a077489c85f310da43c41f18459085a1ad45bc83e48cf708341f283e305ba139c22c867f10e61fe487890ff000210c232bc02b0bda176c14083e308e2118c14a8d0c8c7f00ac2f185db21ca159c01590e50e161c1c6b1855b15fe2f3412a8c4e887700ac2f685db1aea0f8c23883e509ce10ec89c90ff10da443c2418d7921ca303c6b044838dbe19ea21dc1dd08760a54685443b8e161c1c498862b12fd05762fb83e90bea1c2c38485ed0bc6176c5738c6902ba18ec30e8b95089a091421d85671796156c6b1443b897617b42f187090e162e54226897d22862d0c39286571afd05762fb8c6f02ba0fd66398d7882bb17d41f485f715ce30fc0318c6f18d20a94385870912fa1c1c5eb84830bda178c37086df21fe18fc3cf886302ba2e542268245228612ec32b8d7682bb20345f086fd02ba195c6bb91431a820fd421d882c987f1c2c38485ed0bc6114c61f8b95087e16046a04c698e161c243838bd718d231bc6398d7918eb1b7c6ba4c73a1ca00aa637c70b0e12178c2ed8d610ace156c5e54c698e161c244be85f50c7631a4635cadd0c4d31a621b843d1a8616061e583ad07521602631c21703f92b9e1f4870b0e1213f42fd85f715cd318611581f498bf0b1c0f34c578bc6176c255856698a7001c2f183a322e645c2627c70b0e122f2c35b8b689837076c60d4c49830e05c2622d19d03d130e613181e4986f0bfc1054c3198821b7c6224c2b850a07f2613cb110775309608f81670385306e8c983ba982b43c4219402f805e0392609d1a70df1304602e816f00f602ea607c55b0951302e3fc90fe980f077441b4245875a0ea437a8245079921860258860980b32ac36f8ca88f271e4c86681fe97eb10c43d3c7a70ffd2fc61eb87390fe12fae115820897d30fbc5f1c3d7157e1f9a5efc3ef23292f7618f86b097ab161c2b64bd3802e0f2a5e7c40907ca15043074bc9856619225e1c37f03892f0601e832702852efe2a2853d07bd2eee00a83cc977318ec56e8624976b318463185f0976703ac25b4bb18d3218025d7c3e90c252eb615880e49757116c2184ba98b7e11aa5d3ccbd19760ec25d2c741100d2e8e2a18142974338dc02b8e92973f1b3c8d3916895c710f45714b9d89762c562a884b6857309042068b1503ea0f8c15c8a9a973703a47bf4b9985ce07fa5cbc4e7097612d25c9c4bb09612e16131911297070e7c1d282d496af13fc5ab4b8186a60ab41d84b7989ce19ea5bbce25099239d25bacc39186e0ec25b9c6990c092db66ee8ae9206d2cce00b8b33057a0f2c24a916a96cb110421e8e6096c7110421e8e5296b30ae43244b5785ce1a025a9c4f507b12d2e2c784529693123c1f14b41845a0822377d1570ddd2ce61fb87ca966f20042194b358642092a3e4c83f0f912cce00b864b057a0ae40fa4b29a2322102593c23f163f0b340fb4b1b892e0fb258cc01321bd2c5e264880a962b0904206861296271294588c3e91613139c1f24b078d2e199a57dc4e707b52be6218861d0c692bde006800a95eb139c5114af18976202a51ec41514792bb638b8aaf10021fd204cc099000a0252575c31f0d5d263621b898c95d30fc43e54857877246740f247db88ba1f6a182c4b70962001c273885686030c141ca83008fb71f6c1eb4ae587de0ee233bc6770c092b8e2198551096e12ec1de4ae1843207fa404c4d7079d1fd61f487f487fb0ff440486fa95ab2b5425b4add908e2d0a56dc4d715af12d456ac007079d2b0606b808e957f439c1dc4abb894a2054408880121ce10c441783b6955f44641dc4aa78fde0f6a551c23505de082a54dc48f0c912a1e1f483c6950b10d48a384a695071fbc1ec4a7f8c76180a539c231041120e62ae883894df004420283cc94d30ffc1f14a6588060f8a528c49108d5292e10a81e4948b16b45114a3d80220f32511c45b07b52886218862d0c49287e2a883ae942f100c1f24a0d886e12ec1e749d7887a2cf24e3d1930f95271600a83cd079614f42c785f09387184c3078329137b150435749bb8f5245a24dcd0e9086126a61f489a189760f324cbc21508c526362a8843291370fcc1ec48918fe617ca446c131021a1d948914885837202ea441c20d041206f443ec31b05fd21ee166822903ed21de24b80e290df16641ae818690d3089c104486788960f3a430c0c500dd217e22e90dc90af0f341f483d890a70b043354849a01e1f1c75447f58fea0f8a420c43d097e0ef241fc4e7107b11641f3483b8aba0f8c1f2845909ce20e621a91470f9120d61078208906720643cc483187c60fa41dc482f87d211641f147d7897e1f5a415c43121d20ee2413c7df0ed6189a412c059220d208e436867e903f20b444f48178d86) (ReplayFast.packedGroup 6 0x195a1d1c0b50bda178c015803900ee113416586df0e1a1c2c30783e90e2a0e8c67787cb19d6464a165c67b05950c0e386870906062bcc580861915f90e8e21c8039016a17b42f1802b00ee11341d1843b087a346a21dc70d0596110c2628b8b049e18ac586443983b600ac01c80770e1a1c2c30783e90ab610e487289c71a7910e60ed802b007201dc386870b0c1e0fa487c91951a8d0e8e05a85ed0bc600ac01c8077089a1c34385860f07d2184410785db0ace439487c8d4705960ee460287e5222e079c62f82c10f82361a181c2630e1a1c248688442816b00e401580771a8600e46ba870b0e1a183c05a83e919ea1f2c0aec1db232502d66ba802b007201dc386870b0c1e0fa438a8d431a1a07744e340a783ba172a01ccd2d005602d487283a302ba127c386870b0e1217b42f18439007215ac6c383b3087a199c22684bb076e17a43f1863b12b217ca01cc3a3007218ec42d4039807210e405a83a302ba1c2c38485ed0bc635fc8a18667089a350c25d843d076e0b2c3ef87e30d6a20042f98001086500e621c802b016a43941d1815d0e1a1c2c38485db07520e6c01c86df087625e44a8897d0ce619d42fc896f1282243428a83dd0606223c4b2820318e2071c49980a711f910ee21d843d0912350a311c21903f910ee2f987e3087612268a18d7e887705741dc8d4288731b1401c802b016a43941d1815d0e1a1c242f683ad1a5e18ec36f863f16fe25e4311883704c61dac3108437088243e43bf8c31226e038c02d913101250e8e01580b521ca35a46b784391ada1b141d18038887300ac05a90e51ade35a42f685e32286113469f843d05960e8e36f8d6a816b34a405a8d2e862b20dc40090ff221e10ec21640b5816a156c69340b59a4e05741d185e30bb6159c3e7802b0e1a1c2c38486fd1a5a18ec05a8771178a2f1c4b986df0dca1b9c36486c50d8e44e487f85f32222016c399910f0a66002c3018c53062a12a453c869f09ce073443f888107ce20b4223845908720a9c24443a38bc6176c2b385ed08a625fc1d18d2d0bda178c2298957138230f24abc5ed0bc6114c386870912ae110450e911112ea18644b94a1d897646a462184c11841255e386895717161c6431d804f18810e8e1d683a907460e6c6b08b751383013c220843312ae43b24bfc5ed0bc6114c3868709075a0ea41d1839b0ab6357c6b08b7508820b2c35a8b910c76358a498cd61087a34f2406c4350877116421d83e68f9f1c3438583ad075244c4006801316fa2dec12685f90f9d1f0e006830c8f4f2a24563810313c51e461f483d687ab01741ea478f8a3e0bf23c3cb6b029229f2262c70905962e3435b84c488871c3438484428e5b211c3fe455f875a0ea41d1839b0abe1104619843d0abd0f0e00683c288af098c22b47078f22079a37cc55d094d1b8e02a84348dc343b42164197832e171234dc3e9077519fe60584828bf717ec0f246238e1a1c246b7863b0c4625e456e467b816a186401c420183ba442c10045e99b0243946b1458188ba1e9c8c444c38ce61f0a23bc5f300a61c7222fc277002607d21fac28508c505760ae8d38848b003c115804482c7003c630415d87d21c3437e85ed0bc6176c0ae80b5048a0fd435b86b50d8e1b24362816308be14dc261844d171625645a8856d0be605940b6814521e229b455585af039a1c64216804f08ee4572261c70d0b02130c4b985f321e210b422c83e30055130e1d985e30bb6159c8a184c28b0317b42f183cd09e30f1c00a84528987178c2ed8567093e02d4385870718ae1a2c2b586df1afd117e386870b0bda178c2ed8bc5171e1e1c2b68453104a11320b1c24507ea057405a86b70e1a1c2c30f816316de0954581416387ea091430f815d016a1ad438685e30bb6058c0a2856d0ee2095457e41638bea0fa40ae843707ea091430f85fd09e202d40b186e51a8610f41224163848a17d41f4815d086e0fd430f85fd09e2130c2c0853708fa1b1c37e86f902c6451422f4581887a2f6a278c70d07962b3c2c08ac288bf057412280b507ea1ad436386c908be1b1421e80b50e1a1c2c38487071a8a1104333818918ae1a2c53b867321f1117e3868a79088206220b1c24507ea1b1c29b86fd08fa1bdc8d6882d0bfa187c21b86c502ba02d435a83e90bea1c342f485e30bb6117c0b185670d361dc42c0815b21f22ad4371867303662edc07f852482c70fd4122861f02ba02d435a870d0bc603ac278816302ca2bf427ec087001513c62fe8437048a0fd4362815d016a1ad435b83e90bea1c34385870915961dc42c090f90ce62d8462b866716ba0ed46a2445f90fe178c2ed86710d3e0c4422f8c730acd117e38683a907461a6c57e919b16490fd6122815d016a0fa42fa870d0e161c2438386fd0bc6176c27e8bd112f214dc1fa8567178e13c42d1878f16862dc40a288470c42188c21b847d0aea160433d867f1502056c55e845f0d1519fe0e6834500d6457222fc6fd0bda176c0e5836f0dee46b40da81b3013603fc238845e8cf71c3438485e30bb6159c5e385750f1e051405a85a30e162f4437e85e921f21b8c33a8673168a2ef429280ff0236048c50e8abd039e06cc32bc72d0ba50fd60ae863f0bea0fa427e8c7307e918fe386870907460e6c0758787066a2f1c2788b7087eb00ac384870d016a17b42f185db075a)) (q (ReplayFast.packedGroup 6 0xa0414983e5015a071c28f87492036113e42c83fb8b8a40721a6c1db04d60d3480e81dd1ffe405c754819b000211841fd90110ab610d43ff912f041a0a0405643fb83b609ac80b8ea908c20d341b58375038a1b4480e816702da071c25c85170a2a406c044836d8dbe259a1b5c1db04d6405c75485c10b7a170c230896712be24fc33c869520350d360ed87b903ba3ffc13590171d52066c6748ce500020d341408203049e0dac2ce85c10b7a16dc1f3900f08c202b4482891912c2257c279912f0e921fac3ff885907ae462457c86350a5611fc2ba87bd07f50dae14683751786071c19882ef05b10d361ba832d03b607747ff826b202e3aa40cd8255202a407423085fd1f2a05b40b38331069a071c36882f90246406c25c86df2022156c4bb434d8baa17042e185a912ce258435a8964853b1aec21a426b83b607747ff87b900020a5402f844f202e09ac1308263056a21d480a901d06f60c6c16c835b06b209e47258441053a404c11b8dd506d601bc39f873b10961ff4510862708661ae4494429d800217d431d8647129625e431286b9182a212a135c1db03ba3ffc227829504d60a1e18d820c84d70dd419681db0f7207747ff844f202e0a5404d819b069a405480e85fd1f2a056c0df83310da20b6414e822f04620af415d8dd5202618ec490892f117e25ec476834506d60db413582870c821ec22fec0010ac2055c3bb87791006222c37184330d7e1b0430f862f121d0d3615a834d05b1113e0ed81dd0da63ffa1b5c0c303b607747ff80c51d520a5402f80bf111e405c0ed90150b82017c0ee8fff052a0dac227826106ea21d480e831b0bfa08c415e90130c7605fa2fec00108b2076c80a84410862200c3fb832d0f722a6c16c817f066218ac7ca85610d81113e0ed901508b2018c0008263056a09fc1c9835306b64074368844108621ff442386270c4a1b14315901912ba19b4245845109b6114a1b5c1db03ba3ffc14a806311ce019448782b504fe0e4c1ad834d126624a480e86d10d6e24d2183c4c9077506be116861482ff23b40328920819b1ee444780cd051a0a4c0bf806700ca06bc16c8229060e093c73e817d1d2a05cc0b780eb0aa2001c0738ebd10f607dc7438ec5058204c426080fb094e1d7440d43078452240400e88cd063a082a0d7c06304ea245c0d78e9502fa39f20d7c33102e605bc2c480eb02ea159a0bfc28d04a605fc11681f311c6082c18c801b003a008446388e90a9a050a066cb41019a3a544348e7d02fa05fe75f8ec10c8e3b0c31d88ec819b39f40a280cd003607740bf88e111ce0dac14387bf0f1a06bc07f8131122a231a0bfc14518ba03340e8801b0f720774032817f0bfa3a1c09889151192233c466836b050e09d413887bb0c821ea4227832f060e234419982d8922b04ec114831d040917f65a08ebf0f72039c0b78331066625441958975025a0bbc0a182d90a9a089c1388915120217f449149758236150c10282290285254676487b9024e049417782f90cae0b6476382711d861b7c49347b983ba07540e981d919fa1ee436b8931185e2ffc4a88975018a223c62d497592ea25440ee8cfd0f7224c45ff8c890bd607640e981d50bca075c45288a301e204c445c8cb101ce002c0938171002e0bb24bac95103ba33f43dc893117fe07540ec86d7185e3224666817d121a22940628c5a92a3077467e87b912622ffc0ea81d90dae30bc644805f00c2316c4a88ccc92df04c4451493183b2075c007893092af003c0b5495182fa03144524941826203144514931845600fa486c1d903a6223a47ec7cf0779223e14a80ba8f831f0442dc05318b51f3e88a84a68f83094c0ec81d301751ee60ed8ce68f3707640e981d7141e262405089de8567123c159916a8ee31fbc4214769821e0f6c38ac7690fe11c3600390d70e5e43341ec802903fe139c09782dd02511c2e2b084348e130adc3cd43c380ae035400683c301220d648b846fd8d0e2baa373c5410d611b9629e84ab0a4917462e485cf0ba21adc1b28b9e8d9303a428b84b48d8f0ca43dc467b86c20c248b443118622194434f46578b760df434486928a9f0d6c2d4432b8a9e0cac0a1463f8a7e1534094463d8a9e04fa2f8c51f07cd17b60e382f9053517a659d81348bc7235446983b511b1176e2c4858f096d172e04b8091056e038a2b5c23505e2082a015c02b1701157e01589c483e300ac0f8416180560582296c02b18690ec601585f085b300ac1d842d785b20e7416b44c586aa0b52244d119077511b63c38ab88887052c531443b80961c7221cc3bb233a079a1d6c603170a18921d4c22b04150e8e2d7836f22dd0e6e3b2810882bb05741de4303a2721ccc53f42cb94d62aa40a48b4e839728945498151152102d606a8040805700ac69c40778e521e0a01cc1db0e3d00ae69680b50bda178c015803900ee1134386870b0c1e10341d683a90c22176c16586df0746090c0e590f90abe43942b389310ab609dc18141cb874602d42f685e3005600e403b844d05961b7c386870b0c1e0fa4308820f0bb6072c21d856721ca351c68883b90fba1f7c866880103fa11b421641cb874602d42f685e3005600e403b844d05961b9c372870d0e16183c38486fd075a0e6c2a985610d6a2e445ca862b0c7a18a45878b87053602e41ee809b155a2e240e581b50a5a) (ReplayFast.packedGroup 6 0xa5475490170502406c00080ad0e92113a1a6c0dd04d6076c27384ff09ea3d743fd9010867304c401442bf8a5603760ed82bf2022037402f81dd1ffe09ac44780c3052a030422c80010412083c80e855b086a1ffc401872f221e12a4273833920360be47ae84f7201e0f941f4803b004e375219cc1db057e404480e855b04d607747ff80dd052a017c0608459000210d4401910f094e12ec3fb87ff10da405c16e86df0cfa1af434b86c30c9e199c80c42ef8ab61efa15fc1db03ba3ffc06e901700be09ac447829501820afc23482090576407419c82ef07260dc41be82f504c2406c384827f0dbe460404088ff129a3e540a488f085df0c6c36882ef05fd0ce628a80e907ca049c197c54d17810bbe15d851307ca1a2c01d860d04990afe0ed81dd1ffe0374135829500be03044478491057e0bc417c8f5d175211ac80e85b30a1e12e434580eb1f2a18f42b088db12d6040c47c42bf83b6403c0ee8fff01ba405c135829500be0304447849120360afc177837d05e63d7427f846b203a16e436f897085df0bfc074846b0b6616e425c42bf83b607747ff80dd052a046e18d820881bb076c1a6900f1d52405c23281dd1ffe03747ae82f905e6046c110c1db202e406c80e865306d9046e1a6808881bb076c1a6900f1d5209ac06e822102350aa625a8bd5097108860ed87ba8237022447b40dd8236076c1a6900f1d5209ac000819d1f2a018411080dd06620aa421a855102f203ac3bc90108553076c8078ea9033a3e54030833104d61ffc3fe90d70eae212427b8103202203ac25a816f097605ec07c8f068443076c40a40dd83b63aa40ce8f9500c203fc08d834d201e0b740ee8fff0f72000411082a909ee13fc808901b01d612d417a82f10972161c16c85510aca407421a88030fee037414688cf0a920504117820881bb1ee4140809f057e0cb436086dd0d16151c1d8808911ae22dc06e8140857f098415b8089116d0aa61ed8715021908860ed8ea90352046c1a6810312be088404f88bb09221ec44b682a912e216fc23942a983b618ac80b422183b60d3480783db0fd613cc08d8ea919d233940ee8fff0f72000449680ab051a0a4c10182d9202e242418c87550552088449d833f0672247412789488237076c1a6900f1d520b740ee8fff0f72000427388c907b61fac3f684f30e561d9415f8281051a0a4c10180ad0156405c3aa8637055616bc1b786571f2a046c07f810d05de0cc419742ef83b607747ff87b905de0cbe16c82f10d72406a177c1db19d2339419b839d05fe1a1c110890312160cbc18b89ba8443076c0ee801d0626131c110411b83b63e546748ce503ba3ffc3dc8f5d03660bbc08d87890f1a0b643d4833706620cbc1c889030626234232bc00103b63aa41a6900f09ce23241ed87eb09e60afc14080ad0cae06747ae42bf83b60d3480784e711920f6c3f687f90d1202240ed8ea904d607747ff88f71256259c04f88b7202e18ac4b1849d05160afc8b588e1846e0822344c4e705ba076c36e86890d02406a464c1db069a403c40acea90f77119480b465789ce076c1a6900f05ba07747ff82f92036195c3dd845907b61fb43fc86810f7b1ae480b47bb83b6403c0ed8ea904d6405c23283db125623dc3f6809f0ff222dc340862b12c612743d8c2bf0c91195e0ed81dd1ffe0be480d84e7069a403c7548281202e11941fdc3db0fd61cac1fd434d83b63aa432b834c871f1a241c7465783b61eec0ed86571f2a139c16e80011072404428a8f5d033a043c3b188010e16407232bc4e703b60b7400086570aa2407440a84a92022144c80d87bd086a1ffc43687b10d01205632b855103b6000440a88011116405a463c53f03e1222e23084348caf076c32b901c8f7f10d48a384a88caf195c0ed806109ce07747ff82dd04d61efc2ad901101d61454289817920360dc417f831b04120a0480b84610dbe171434087f910a91efe27381db000225dc3de84351006443c25490110a261ec480d47bd83b61eee23090168f631b7c80b47798ab640721b5c55d033a23e21a6c1db1d520f9c1a685d50b6616fc1b5477785e20b621b5c1db202e0f9c22c83e5091a0fa480a901d06d6096c5e487450c76404c50b873f20191d164b9897b0d76252a1b5c1db202a405c0ee8fff07ce11641f2848d07d209ac104831b06d61cfc8068a1720261914126863b057623ec497809f117d1cfe3e5843d0c831f7c400918886d7076c80a81dd1ffe08dc1178405202645ac806844d0c7610f44ac403d841e0fa40ed812f007a00a46ea4165869e05948b8434d87ce0f94246847084d70d341b5826b0cf111fe1bd81230b7a071a1a6c641069a251c39f836b06f6076c0ee8fff04d61d140e382f90d2611fa3a2c641069a251c39f81db0b8611fa39fc36b04d619e40ed826b03ba3ffc80b864106d60dec4b085b7038e0be480d869312ce1ae636f901c8cf30dec2e0808908e2071c246812307c919060ed826b0b3b405c2308ea886d7076c13590171d52066c1b585510a560a04000857588c210d43a280ac8a57076c0ee820d1ffd0dae1a681db03ba3ffc13590171d5211841b5894712c214ac106447f88fe259a295c1db04d6405c75484610336000414080ad0e92216431b847f8d7640721b5c1db03ba3ffc13590171d520dac230819b00020224238820d091a))) (q (q (ReplayFast.packedGroup 6 0xe741c9825d0da2002c29584930db2114c2ef858902861acc346817f08a2186c4898911119a249c491891f123614ec2d586750ae51146228897d1cce39b434c8e6e82ff1d140bf8e708a8322ac2fb88c28a5711cc1b682a508b200f41f186f509e6163c22884530bce137c07585410a5622ac2fbc61b117d167601e820b041a21d413a80ad098e019c1cf8005002607bc1a2825b08e6191c0e645419d7e3a546ce8e7d1d760fcc0be88e88a5703146f584651be513ce7318e6b08ca383a263c00f04560a7224ec095004d11ce85084611d81115683f83f120e1114649288ef00ca230a1fdc7e70e4229fa1d4c58f07610a760fa835303ed02b6116820a80cf00f413a839f00ce2a6c32486471232125424e895505d622dc0348e690c3e02b41ab896480cf00f40ee8067041a40fc12cc27504b2017c130834b06a207e41b68013002e0a9212cc27504b2001402d829c84b309d4130834b06a207e4009835e80cf0e7c1c983fb00be0a6c12c805b000a0a0401e82750002019c21887ff225e0a747608e69015603141d48df0853b11441af4067886e00f413a839f00ce3b04734843f20e62f4c0d5829c80cf00f4033845186ae07e2227cfbf088238e21fdc281007a09d400081dd04b60d341fd82952082411c2278431086e019c220847306ba394405986d6889f07743ff880321ae15e488785c50c6e411436e869509ce0f6c81c8513181e40ea1fdc25b069a00f413a839f07260a6c0b1834505d607341ab835f86da05d40a083379232258c30d8964854b11542f08450839b0cdc01e81f9002e0fec1af844f054a07345b28958854b2d9448b41cd8e0a076c30e82a511d622d449e89451272073403291c10cf511ce48c89630c3a2552227c59508a90fee1ae836d0b2e11521b6c06712b2245c30d895a85d709d41754345873e0d121a6c281007a09d41cf81dd207e0a540b18ec1053a0d1606f80e30026125c0fc8355012d0a7601e827503ba40fc0b18df1214e0e4c14e80c51cd20bae36b801306aa07e214ec001116e02ac4598233225e23143ff829c857f077482090470dbe4112033c0670c3a1864492406780ce248206ec63b12f502b601e81dd03e607e41168013002e2d8a033c61f12f100f60ed800103ba3ffc06e820d04160a042279017007a375411b901300ce02b40ed901484d71a3434a85410d6508ce2df86d080cf076c1358e4b03ba3ffc06e820b007a375411b9013041a0a343dc829304660b6480b844f050221d475490150002459c31d864710b21d24055806900ce24841ac88ec84d7076c0ee8fff01ba082c01e8dd5046e404c106828d0f720a4c11982d9202e113c12e828110ea3aa4000800d04f209ac21b8093018602ac3a4901510b2459a135c1db202a076c0ee8fff01ba0834105803d1baa08dc8099017089e0a0400080ad8c760faa01ec1db03ba3ffc06e820d089e21d475480ad007a10dc135900d0c820ee2135c03d086e076c0ee8fff01ba21d4754820d0502113c105820f015a0afc0628e4b202e1ee40008449202a0fac2c0863b201e404c2018a1714ca16e42af40f98772025639c87e4807b076c0ee8fff01ba00f443a8ea9041a0a04227820b041e02b415f80c51c96030c80b825d068a1f9c42783d70c6e0bac80786dd0e22025400a826b02f6403478380290e6a1d6407c84bf2022144c34a434583b607747ff80dd007a21d4754820d0502113c105820f015a0afc0628e4b0186405c12e8293051a1ee43988721005209ac049827905b240542b58a7f202509ae09781db01ba09ac00381251e0e04c47ae42eb83b607747ff80dd007a083480b844f05260a3414087b904f20b6480a856b22ce404a15fc0010156009c3988742815b006c0ed81dd1ffe0374105820f041a113c146828110ea3aa4135800107d202b480682bf0796001c00a8e4b01be031445388b101561d0c3988025025e04040928f5c857f076c056900d07d207747ff80dd007a083480b844f050221d47548001086e0afc2248015202a2f248c483eb0ffa18ec3929013079a12ec307901d0d2e1a944149018857f006c0ed81dd1ffe037401e820d202e082c107844f051a0a0443a8ea90ce209ac6748ce50002392c06f80c5114e22c405583690e861d24398873b10b20094037806d0c6a040418582a5068a0bac0cec7ad0f8902b61f481db03ba3ffc06e887507e2403c1f183e50b7202b40a0c48b08e102b60ed803d07e2403c1f481dd1ffe0f9428f8f5d07ee404c2b5801b0a0e0504289901101ba083414687b905260b64273844f04ba0a0443a8ea904d6000415f83b5094a204c89780ab015a030c0ce8f95069a0314725434d84f2063404a42bf91ea24f408088d485670fc41dc42218b6a1b4201ec2bf03b607747ff8293044200f42df8692807b00f40ed87bd203500f615982bf089e0db40ed81dd1ffe405c140901b01ba09ac4a1863712e221641a681070e6e403c7ae83e5025600f410542b383b640740ed81dd1ffe037411083fb04160f7415f82930b721a4c273844f052a3aa480b82812036000436f85c512a6216442a87490ff202ac24182b3046e08d46ea801f1746237a159c1db20260acc2fb897a87f7139c15f844f03b6405c140901b07f6403a110c2bf089e076c0ee8fff05260882227c1db03ba3ffc14a859c86db076c0ee8fff057e) (ReplayFast.packedGroup 6 0x974820845b20720a5c07c87b905b2019c3c782fa823f077401b904108b620f481c4021807a008418c831b03e50466131903f0c761142085c1dd006e410422d903908b20f9c19b80f90f72077412e8297084a019c16c81191ec6017c01b84592082030c05e819b08b640e427385bd03863c2c097810b07c61d7c87381dd04ba00f478582591ca20fa408f903b2302005c81b843f077104be01e81dd025e04c46ee800f047a00fa08fc1dd006e410422d90390ec61d7c3b0876b0e42204c08f442583ba04647b1825d00be00dc22c9041018602f40cd845b20720b7418083e307ce139c289810f20761d8c3af87610ed61c844098f0b023f12a42528425097e14ac81b411984ba077402f803708b2410406180bd08b640e408c812307cd04660ee825d00be00dc22c9041018602f422d9039023e04641f3411f84ba017c01b8459018602f4241811f0015120e0ee80372082116c81c82591ca200f4003801702523c2c81b84e70a2a10fc3eb903a823f077401b904108b640e422c811f07cd09760ee825d006d0cde0ee83372081028e05180a111e50cde0ee803708c23ad402f8459017e030c22d903904b2394401e83e3207e126c220833704c609c422880e50c76103481e433783ba0964728903f088200dc22d903908b20f9c1f1853f208e118475a885d0336017c01e8261065a17f47d3816704be3c2c0058f63001e005c6ee813d054a178a12cc03708b2077401e805b04ee004c12c82612082118422d8eb5207203041f3800b0b7a0dd46124259807a07740bf803708b21ee407c904108c2116c75a9039052e0b6403382fb0be20bf207ec17b01861b5a07cc03703ba0a3c12e403783ba03e47d38001208e1c2c01b87250ff903e60ee80fd207600f407c823f80260c3201bc1dd01fa40ec01e80f9002609dc01b825903f240fc2d582c109ae410c362865c81fb077401b8001208e156c54240f9806e077401e80011ca208fc81b80170b5640fc22084310ffa200c4238725221e03e413181f9058203f482183370cb903e622081dd0c4e03e424145f798261b3a241d043066f1b1482340c78ab6129a01bc4bb0b560cdc0ee90371ca210fc2fb800108621ff4392884721ce1d5c39d83e9007a40fc1528955006e40e41f78b6d207a003c12081f504c6189431c8612806f077481f83e91ca212ec01e803700da031c24180071e1612fc81d84b50c3b07747858ddd0a2a14047b1813d0bc704c446a448383ba00f481f81f503f208ec54d82c1122e07744ac836d0c1e186c34b86610cb2410a063c1dd1bba0fa4000826300de189400f86390bc60cac307406d801e0ae201bc3e9007a077481e83f71bba3c2c0078001018e245c0fa81f90582120c061803700da03c446a4483916a0104032812f01ed031e007800104c601c403780f50186031c49c4337897616ac12cc1dd007a117c009827703f240dc30e8637207e18fc36b82bb03ba00f422f817f002609dc0fc90370c3a18dc81f863f0dae125c22685950f72120c32482d904b20cdc059829a8c7f165c22682230916125419b448383ba4104823903f007a117c0bf801304ee07e481b861d0c6e000421887ff10da17dc1f4805b092e113432485d50b2a0cdc2358471016603541f282610496139c199860f1f4e1a5c41c84832076144c8224637807a004c0ee827700b62554388809705760d5481f8a9b06da16642d4461d83ba10f481f45f7800220aa2d5c1dd007a000400b86f5079e0fa421b84310ffe1ff486b8733108e0f5c81c852b83ba100c81e83e9007a005c81f83ad0c76410211fc001087e26e41de40fd8976200c88780f983ba135c81d84a70ab6411a011c597030d0086033803d03ba0e940bf852b0ae639446ee8007002e3c2c81b8021041e07bc11f8327207a0fdc01185ab01f203140988eb501fa3d8a07cc8cd005201a407c40fd83ba40dc6ee903d07ee3c2c7288067024a06e47d3819302fa239447480690c7e23ac2498422804703942f0849b030e24dc46980ef11d100860ee803d0ae6005c81b8f0b000e14ac6ee817f1ca20e940f982c106460b3482184c90bee008430e80e50bc2179c24d84e5120e2364011894e804303f446688cb01f601a401087590fc20ee207ec01d003e24041dd80650fca1d7407e461d83ba22a4451813100463d8c1dd81250fca06e43ae91011f4d17de0ee8ddd1ca2410475a80df018a22a44518023207e118439f45ab83de0c9c45788a301de03cc45288b90b3b164c0c3457383f20c840fa452b801e08f40fa4451800201bc312874110990d16007823d03ed07361fb83b882ff09dc009845f064207e2033c06702fe07340ee805f04bb3ad42309040839b05fc01e8275000207740e6832d06620d2c7d381f9208e158400980171ca23c2c81b843f02aa10cc3bd8806839b07740bf904100ce116c81c803d04ea11641ce839f207e0f8c1f3904704ba07e40f98013001e092c305840701ca073212ec1dd207e00f416082cf06ae0d5482186c511de0974009801716c60a944ad425d83ba3c2c29f84e7007a0a740058bc111ba03c44b4865d095a21ac3f9903a82ff00f443a8275015a131c033839f0b3a07e41ab84730c8e0db40bf80df00ea0d120bfc067007a09d42ce81f906ae0d2c43a8473015a0e7c323854108f607441b682eb02ea0d54167820d098e)) (q (ReplayFast.packedGroup 6 0x1c3c04e887518a1113e0ea81d3145a076405d8a4d013e316a21cc3a703b2074c0ea83ab03ae2fe4098801d195a049421c8a2d1482090c10180bb089e293221cc1d703a62fe40988cad024a00741d381d9075603bc21c8ac5152a090c10180bb1616113e04f8c5488730e9c1d082d0873b439c87e83bb01e6079a1b6c0f101de10e2176c5eb0bca0bb21afc6d10d190d360038005074e07640e981d50756075c00b8011002a307c5f3834d132628b44e88131003a308c52081250486080c05d836d14990d36008801517ce0d7c107834c86bf004400a8be7183e005c0038005074e07640e983a10756075c1af813101de308c09282d1134a2a545628243040602ec585836d813e30621afc011002a2f9c00b80050f720e9c0ec81d30756075c4c289e513ba090c014872f0e2602744478c18869b00541cc83ab074e0e8400b8c290bde0d3410e8c3b0c92184a1a6cc1f074e0e840eb834c868b0e9c0ea83a107560e640eb8345002e00546148243183e2f9c616821514820d364f280ef05a22b121a2c007009217ac1d381d303aa0e842f283ab0732075c6198d011806004c6768243192208545208a8b13ca051c09880f119a232d4569817105da049a190c32107390bce0b7858d030d0afe20683e2851700fc022849b07d909f61558487036109ee2a2853d07c909662b7856d0b6614341f342578baa1784238425184f609f416c424580ae0a6405d837b041906ae3f1884282170f740858bd30b1e1bd20c9c731004d04be179820c819b13dc252406f8eba1f92033c22b001e2d040fb8163007b082c1bc831900550086033802100de0a54149828d007a1ee422f819304ea0b6406680df801e0d14191812e819b0334033803d08be064c734802100de0a547608251212e0a3432387b9052609d416c80df1be2031445f88a90bf20afc460419380ce00f4066802100de0a54149828d09061ee40fa8005089e0d3416c40cd80ce00840378293051a094401e87b90c8e082c06682d906320372097c03f0356091208fc42307c9037612981f2819b09d422f81f503e6005c1ab82a506d9028e2ca85a880cf00840378293051a00f43dc82290406019c16c40718516118422e908280df00f4051827104ea00845f584830f72000412b80dd025e064c12c811f1be642b4220806f0ffa10cc2a8855b0ac2423c7e080eb02ee12dc2c984fc80df11041289099007a09c413a826300421ee4000873b21ce211c038806f1672189c0bd80c3018a41d43628017215221ec23980cc823f028c06e87b9004200f413a8271025e064c12c82510c8e095c1318beb0002047c22c835f0c7637bc22084310ffa1cec038806f02f6030c0628209019a08a4239c37b05b10d7e000844108621cb4312425984a200f4138864704ee09d42418e6b1cce39c431d82590e8a07162c585a883270df43bb8652825f083401040dd8042083401e80a304e209d401087b901ba0b64114820881bb00f405190a700422fac6f890a104ee39a412882710c8e095c1bd82f506fa429408f86df01ba124407240dd80422314062888f1d81028e01e802117d6120c1288261000a017c030805b0ae607d40fc820d044e191c06f8193014639a48508df1214e3efc2398ec10ac2031409788bd116e23142d9837d0da1028e1b6854106be05d422c80dd038a1b4405140dd88b20dec1be80a3814603720c9c0df004200f43dc835705b216a4179837d0baa178448a8471023e064a241c021007a095412d848309e607d4113803d04aa008412d848309e615cc1a587b905b20dc410644f383de0822241c25b04aa0944010803d0f7207cc0fc82270452004c00b8647041a0a941b8852d05b20cc41a8836d1cd241cc78e8fbf02fa10fc475445187e22f8a227c03d0042109611481f3073b0c6410541939be63b0c7358f7f12823c7a06ecebf1d823b0c0c980dc86d70a4c16c4251807a00841288b4085173b0c22d8eba84a300f4010822d0516184419b825108be1ee41468293052a094c12d82d903ea07cc1ab8017054a0db41a6c47306990a2e01e802104a208b422f87b9073a02b40b181f503e6001c00b831916820a941468293052a096c5e48a9b05b20a2c2f085d90bce12641f18355059e06bc37e8aeb09ca12d417c85ed0ace05bc1b58917116a2554475806509e50e7601e802104a62d021b5cb65089e3b047be836b21190946116800503ea09445a04337845a0afe18f820a84bb093c5a04259929625ec35b8978823f047c0c9c193125e18bc4b141938c5618a4495412f917e18ac456411f92ce25ec31689348233152c2a386f4821705842dc86f50a7a0ec207ccf6301ce3e9a01bc5b1118d00860ee803708b2096419b80f92082116c81c810b023e139c08c80211e16147c283851307c63d8c81d87d7206e10141ff8ddd027a03944b7411983ba09647288441207d0086097810b03ba00dc820845b2072096472884590326299401081192079064e0ee8f0b023e139c0858037066e0974820845b2072017c07c8259007a40dc2128f630fae40ec28081930016003c6ee813d0c3a04c4451849701c9064e0ee833704ba0a5c01b904108b640e408f903709ce3c2c3eb903b0a1a1a4c097839d04b239440758fa7032605f415f88f0884b047c27381dd006e410422d90390a2a40ec3eb8f0a825f047c0ee8037066e) (q (ReplayFast.packedGroup 6 0x28040ec89ab0dfe07242f783ab03620e4422388a111021bc433881b716ce45ac2fa847b16d2181c5a684850a7211ba23dc1d514ba17941d085a916d616140e98a9d0b5e075c50081d913561bfc3dc81c90ce614ec5af882d0d46121423d86c5169a130c5aa83dd1aa106de0e4844710ca075c50081d9135617ac1d3848704fa11bc2fa853b0d622da20d8c1d3153a16bc1b781d7140207644d586ff0bd60e9c0e4831306160c5c1878acd16562da458e813316ce121c0d886b109fa19c43438b5b0de22d7c294881e836317d430681b1169a218c29c882c826717bc1d5860922d503462f283a10b52074c0ea811108da16ac52e8b6b0b0a0d2454e85af06de075c50081d913561bfc2ee81c90bde0eac3248b670556121c3148b5508d611c404d85cd0df61bdc2378729235a034409981b68b9b14bc29c8b5f07ba2d32236c1d303aa1aec35b846c8b57074c0ea86b50887110c5504583894a1fc41eb454581d2001c11b820b008a185418e863c8a831c6c253411f8912047a295c1230b7a070a27ec3250cc61aca26cc2b701c9132e26c84db076112960ee800288e7014c239448987ca12341f3448386a60b42240c40507c911ce23090f28873001c0029184852f1f84887836c851f0a5c14782d8871f0054433438b8cce0c943364389800e057c04b438588020f321b6c4bf094d0d362ad84a722821afa1a2c8370e56459a176c4030c250b6e003809084371e441e541b584d207920d9c0490f8106261d381d30732075c092878f024d061625f88fc828f1b1426482c70cb9027642d809d03b2074c02480bb121a013c02a8c2f074e07640e981d50756075c36b80990122098c1278007001a00540b78bf7048633446648cc719b6085421e899f13ce007c42b407787e201da04ec1d90092074c05e8459086e154404e40a583a6075c0748784813f1a94334409d80021b82045c6c518d501de2f581d903a607542f281d7000a001c1a68c2f0026003403b8993130a266404580f101de26b44d284e50cc6199432689b3136a0c5c29d83490b0a027417681711362052c0c48cd117ee331c3c0836d22be0874351409d83b2074c4cc81d7130a07544c983a707420eac1cc8127135e040c6568bf3196a0db4107821d0c2a2e9a045c1d903a601dc4cc81d7130a07544c98c2f001a004c1a68007000a0e9c1d083ab07322fbc5ec8c9118fe022c04f82ed013a26b463c857f0a6a04940528185028e06cc2d7838f136d051e0ec81d31332075c4c281d5132607240a382db0a820c4c10d8341026a06a63b687c4830b1e243c591450eda062c1c58134814b0e141c385e90315027e0ec81d3133207544c981711362052c63e409d874e30bc1d083990756004c63f800d17de001403b834d1922027410a8c83043607640e9899903ae2614099800701162f640ea899303920bb44d6857f013e15041a0818b05420e440d48344813f07540ec807713260d34003808b05da26b42bf839903a626640eb89850202269c0a381850efa46b4029838f136e16bc1b781b4813b07640e9899903ae261408089a707420e9c1d5839918fe267416d8243040602ec4d180a51899022e0ec81d31332075c4c28127135e040c63c4077800a001c6178013001a01dc045809d17de00741d381d303aa0eac0eb8a2d1482090c04f8203024a294c0808c78813f07540e98a2d03b202ec04f8a4c813b30bc006807717de022c00e83a1074e004c1d5839918fe0d346488007000a074c04e8a8b04860b6c0ec81d300a60d164478c4c813b32441d083a707560e6463f81d903a607542f785e505b602740a38c4d18fa02ec0b7834510ae098c2268098868b07640ea8437049e026216dc7b903b207543878aaf21fa10dc29581e4811730bc03b834d1922075c0ea89d103a627740458147029227fc00282db0f7207641278099086e2aba16dc1d703a627740ec80bb13e6027e04f8c4c8117075c0ea89d1074230bc1d3801307560e6403b8c7f001a2fbc1a6800505b615fc04542db83ae074c4ee8c910f720e9c1d083ab07320eec3ee90e70e5e1c3c014809d042a31344868c82811730bc00983a7074217940eb808b0c9a0b6c2d089f50caa282a045c07703ae07544e881850f061ca43c087af0efa46b4045849f18fa074c4ee8007000a132c2e385cd068a06d41c480ce868b074c0ea81710aa2075c4ee87b9013a0284879408b800a001c0ea81d300ee31f40b885dd0bca159a03bcc2f001a0d3400285eb0bba07640e985ef0bca075c21c89dd08e6027403b8345111e2ed203bc1d703a610e44ee81d513a20d346178473028e02740098007000a0e9c1d08077198e31540b884fd094a32b40e981d502e2075c4ee83a707320bb4503810713f2243417d4077985e00345ff81d703a610e44ee81d513a20d346178473028e027400983a70742120c1dd87dd0fca1cbc3ae802901f60a9c1a081e113da022c50185830902062403b80ce88e7004c68b81d703aa27443dc847301ea1222239c3a70742075c23945418f721c3c87e81d903aa2abc0f484370a57098c04c44fd83ae07544e883a703a60e8409382ed094b2814241c0f508e70b444fa443988720d3468b444f8d4a185221cc005000e30bc009800d087200745ff443988721ee41d381d303aa0eac0eb836d073a28b45208243089e080c0928a530202) (ReplayFast.packedGroup 6 0x7540e985dd0732168c3688110803b01e40e981d5003a28ac0a787b90e3d00762f283a10b5207640ea8079029626441888a5f090e0aac0e982a102221bfc06585a508f203440e484430aee35ec6c1861b0c3218ec5238a5b1ae2007423d83170a7611bc41686cd10fe1a8a00ec1d903aa26442948c17003e007452c860d147d032e0ea81d306de133203cc0790bde0eac065864916cd032e0eb80791402034c5b480f103aa29740ec89ab03a62a740e483a10bca032c2d4878681970aac29d83170692032c0d381a503420e440f191b708d9032e1a48585090e0aac29d831708de174c0d1819f14ae05a40be80ca81a703c403c81d71402075452e81d91356074c54e80d10bd60e9c0e483a10bca04d4069831306160c3c5668b2b163a04cc2be8b670222121c2d781390b421abc36387870ce22d342c28539074504e60eb8a0103aa29740e98a9d03921934331866116b61e1c2bf85350bed03c60688be481a701e40ca81350272075c50081d514ba07644d581d3153a03442f583a703920e842f283ab072245a43e281e3236e05648d38475169a03c4566801d083e2d6c0a485a10d661e1c2fa86070b0a060c1128b6703be121c30d80d315de018c13f40f180f2065409a813903b226ac068813301e2121c5b3419583a62a740ea836f06d204442be8b2a826b075403c8a5d03a62a741d085e506820d2458e827d0f0d03c60eb8a0103aa29740ec89ab03a62a742f581c9072245a48db91a702b22d34363814916b615fc29a80f108de068409a4159a36e078c29c84c28293193432f87870b0a1b3a09cc1d913560a9c1558acd02662d9a03cc0d103b2074c0e481d503620a8c0a4833b133601e42e385cf0b9214d429785390a762ac45598aa5156e04e40a6811102b2065422382a705562a3c27e8ab4832b17ac0e98313061e2a3c54b86630d8d05662f583a703a6228444b86ed0ce21abc326865f02b105362ee83990d061a4a09cc1d303aa0d841b28a990afa044203cc1d3054605240ec899b067606c41d381c903aa0e840a68a8f003a0a9c189819502220c4455a8705090e06a41b08a990afa2adc2fc8139237e034c077874f152e457c23a86a300f219340d6413986260a9c00e81d303aa0e841d5806300ca05f40e5813904fe1dbc0ef834700f106a618982a7003a0e440d481e3077d06560d8831303b2074c0a4899b054e007419d81c90bde0eac37f836503520e440be81e301a6121c165414d83a60a8c0a481d9133606c406881c903aa0e842f28363029a0e1c1858317061e2a6455b8a9702662ad4243857d0222065433886871566169c376889f105a06dc13ec6610b4106560e981d5029215f408881d91336121c19d85eb074e07240ca86b115d606dc55c85f50c9a36243678893112a2cb441686e904f915f62ee83990d0a1a4a0a6c1d303aa05341b284cd82220a862ee83990da1062e1d085e50b510536151814903b2074c4cd85ef0756053415582ca829b0a8c0a4836303b2074c4cd833b036203442f581c9088e1f141c888970eda078c2618aa503162a5c0a68ab70d8e193433081b702b31b3c55c414d854605240e9818b152e06c40ec899b03920d8c19d87c50eda0e440f184c3154a13f455a82a1088e208444b814d0f720e842f2857d0b4219343328ab10afe05620c5c1c9054605241b1833b0f8a1db40d880ef031604e20acc0f102b22abc266457d85460cec0a480d103a607540db8ab903061b3c328861b0c9a2a5c36a81ca89fb17bc1d5860b22d5130e00f848502720efe0be80d286c7074c3828703156a04cc55b418b83a60a8c0a485ef0756062c38282cb8c922ad20c5c2a303a605243dc81b103b2266c0a680030fca007c55280ef067603440e481d507220a840ac82cb03162ac41db83bf1a91062e2f785e50afe062c03184528353007415381a902710a8e2f283a103aa0a8c2d48a7c8547074c0ea8a3506c606c419e84c314f60c5c29d870103aa07644ca81d3146a03442ee81c90bde0eac1cc8d7b05461a4c08885af09fa17d48b58a79055618ec37744fd83a6075451a85af0e0207644ca81c9062229e41558487088e11bc44086cb0d450c462f783ab0c910a8e38081d503b226540e485ef0ce20c442fa86a11102111c15182ab14922d6453c43118ce203446bd870103aa07644ca81c90bde0eac8b58d7114f20aac2fc861b088e290c52488810d3e0c4432686d5149d130e19e870103a6075451a836303b226540d880d10bd60e9c0e485ef0756130c0888d7b09fa45ac35886b31ae229e4338864d0c760aac375889d1142469c22386cf061e15f4527866314e113f60688d7b03aa07644ca81d309fa29e430c861b059629242948c17003e0074533860d148514a60ec85ef0bca075c294860d082a2b4401f452983b20e841d581d7008e01041208ac889fb07540ec899503ae04cc3038a43008e007460b44c38bba0e6434981d303aa28d40d880d103ae1a143418a550256040466240d18bba0e6436880d088f7074c0ea8a9f02962982221c1d303aa110a23cc1d303aa075c4e7814b13b511b60b4817d026906de0a48585157106c60e981d503ae27840a489d481a317941d085a903b2074c0ea85ef022211b42d589ab01a206c415182ab08f22d645b341b183aa29742f283a10b522dac2c2834903a62a742d7836f03ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c1f486cd07161d7c1f2476b80421cd21a4c02106911bc628986f08ed31a2407f83e907ee0f8c1f285b90a4a150c05a8dec8ec71a2407f83e907ee0f9428385d31bd91d7e3738666817317c409580b902211d760d58a7e87031c0c19e85f284670e0411945c98b92039c0748fe28b933d5c0758f88888b111413485c882570be428f812b06750cbe2549115077104ae105832f02551d661a582d48eab0b9c791474f9d7a03ac74a474987ee2aba3a2c13101f51d0e1fb83388b570fdc2d54741887a1c9239fc51307cd11a6234846707611cee28c846907cd1cd621e805515d91cb62a185d28e4b1f8c87887f507710cf63f188190679168e2d183bc8e3706ac313471587d2174a0d9c007001230bc0d985388de30f9437883e687d711841f5470b87d21c1637485d28e072aec27383e507ce0fa422c87d08e0309243fe83e9157d1bfe0298aec8dfb206443946fb968622448738c268817141c20583e48def1f8c40c8b13077519be25d8b43108e1c8487e863b060618040f383b50d2e0b0431086c30cdd1bc61f484590bfe18c434b86dd0d151bbe34886ed86fa08ca204c4090dd7141c1f246e98bbe179c22683c28dcb01542ae90ee8db3130425346d5863e1aca367cfbd01d6422a366cfc301d64242365cf7501ce3eda344c68901d603a47a842ab83b60aaa363cf1901d23ba2360c45d10f21f1a35cc4f70d711afe0758ef68d771aec07580e91e9d1aee7cd80e71ebd1ae62f987ef1032169c254842b0e3d197632e8ee68d6f1c1438186008d6b1ad407580e91ea51ad67ef80e71f0d1a8e4038baa8d271fbc2d042ab897a0aaa028c0511c7d1a267bc80e71f751a162e081c28d07116457d467d9c7219ee0758e648ceb0b1c85146739f7e039c7be466584d21b6a330c4bf097a3d1a32fc4bf097a38aa32ec0e71de9195e026871c815344bc054465189761544328430f89920b1c1874655842a194e3c981e68a5f1b0c297465189ce12c2327c6970c09190616e87688237046c106408f81aa023a31fcee901ce3bda31ec2f1041918de16081e68c6703fc8a8461f8c3e3e52317ceff01ce3bb2316ceeb01ce3bf2315ceef01ce3c02314cfc101ce3dfa313c21714fd187e0738f5c8c3b0a54088461b9ec2039c7d046098412083418d824c8c0f404c10c8ffe8bfb085c62f45fb9736423a1fdc3fb07ad17262f9883716861f8c3b590fd0b920ee2295c52b0c490d8e0f183628bf320cc62f430787e20c1a2e9c0d5000e174a2fbc3f107ad17b626490c08b8f0fcc5f885c68bd310f45f445418aba01542a045e3887a439c15945d3816a054e0a980428b2f17542f0846a80df0b1c26480fb00de0ef201fc597007d174600485a48b9b04c42e682b28b4b03542d285b70179173e25f821d02620fdc0b485cd812a00a22d2c0090b4917262fd86248b8f0fcc2d5c21d0671169e27b83da8b4b035487b80bd06fe070a2d1cb370fbd168627b83d88b2f04ec09f854d008515fe29e84dc8afb023c049859722e115de2d98bd48ae314541f2456f842e08546d1454f811e21dc04b453b864a1aca29cc1d503b2023a270c35506a613841cf835506a6038c047453584620b62297c1e90c4e14ae3b587948a5331141de45098fe20f6227ec51908e113961cb83a5046230da271c3810d19138604b8497011d13361b882d88987083443e820886e70dc41b94487a22e0a0441a81e686e70dcc106447b8baa175c27244799d42116c74c4475863a04fa236c4b508da12e2237c1e7077f0efc762446d8b0e1392223c50108120f92221c3810da110a62c584fa883f0fa41f243bf858e39f21d1c0210723464c4204045846e01121c4c0550e3d0e1e17380d086d713d444843698be6155c3f19111077a10a40014365881214241f243638f32079a1b0c43d08590d2602a8002868f10341f243418aba015438c433d877a10a4253433b8a3e0f9218bc4e30bbe1382189c0550fb10c4621e815c861f076c87f855702ba1e7c88b865d0c3e07a2185c4a50aad0b2e3cf8796855710f45a342a7887a3b02151c55b22210a8688e83d684fb014c3ed424980aa20ea123c37105fd0896029885e81bf08ac06f422383b643fa0f1c1db0e390536245814c839700241c441c9852608220dbc28d10d102d600680b4836309241d28246835b16c437241a980be24320d3c0550e15069602f888e83470ddc11041a186f614aa033c93100cd067e2a586c6832b16542a740878b26021a0c5c5990445060e2a8817d89ce12e20b4c3f707750566105820d0452089c1b54153864e04fa0a8c5910b51053e16781f2829b12341e5414b89ae12d40a4c007079904e61cb83a505f504d62b885d50add04ce260911082230be410640f18e4a1972069c5130971034636f868081971a9430740798d4a184200fc5790c6500760ea81d302e6333400f81d500f200740a981d903a605444c78311146e121c155870503ae272406883a10bde179406585a1147615dc19e82a102220d946bd8619145e034c29a85391462207451640d383a6075c0ea89c90bd6072437b846f11320c2c18b86ed145228e43388aea8197007c0ea8079003a054c0ec81d302a2263c1888a37090e0aac38281d7139203440e4864d031628ec2bb833d0d9e225441685350a5e14ec5188a331472198c0a68a2702220c3c2e8401f80f2) (ReplayFast.packedGroup 6 0x3eb23edc55b0aba3ed23ecc58b0ad918862478bc8856f16242b6427f8ffe15e42e2410f8c42043a040c2b7010209fa3ebc2bb0d0b02ec34280be8d6316fc238439d8e6208541ce8028864b19b4333854b064a1ac23eac4d7096915fe2c384ab0afd1f462c3853d0b620ec23e4c7c907991f3e027843f08651af62ad86bc8f930f3c01b84b68f8f16cc1d847c18b7211c21d4c3cd079614f41d447bf880e2d243074637842a18da3bcc05d0ef11ec600987b08d83014c36047bd800e304206fc3a501bd1dbe02c876e8f7700443ea46fd801a035402146ed897e3be231cc02d0c1114d624c8b5883531b4c0d487af046a14d2319c237041518863b088130951131e31c90d7219a0f5c37e81fc8393131c498822b02c609c40e445ff8c7618842ff462b871218ac37686330f6f12fc1b4c02106d11bb63158f25097e1bb43db90888f731a5c30a462b804218ac25f82a28f6f13dc3cb47b183ee07e411482508f5f0bd414c820c8f2b156c3ca479780422242317c4950c9118ae3cb838900421ebc317862b0ab610f422d86e08f5f008435c87968393072416c47a98c2a192615e86488f2f1bb478b47958f9e202a1c4c02107111e4e35286668f2313dc443478f88b606623c6c2370da51e2e36f86bc81a313e406843c38bc20f0a371c55d0dc5038e15d80e28f1316ec30b40d185ce0342376c02100021bb478e47878aba206c40387c90dc51e162ad836c8dfb083c5d746398c7218d2319c6331de103462ad80d10dfa12a23b6c13102191da621f8e588e6b3e2c0738fee8e03206460746ff845a07d2377c1050051138627082d48dcf0b04327866a8cdf12f4888465d81ce02e2316c43f1c6114ae29581e48c431b9c3104457857606921c3c5bb0da10cbe61c8260807b0be40764001807a1974000432197260eea000c00101d6127c01e81db0d1210f4377874f1f8e3f041978fa7044617cc3fc87e306420ee47e283e905ce1da41f2432f81d603a40ed81df001221d436982950636083c19782ff06e6115a197c5130e761bfa190c51307ca0fa43e5400180021c04197803d03b610f4847866f20760c442f990ff09921f8c3fc9091077218b41f483e307ca139c8458321212a0e1c849445788ae0982337c0010e021bbc3a7803d10ea1b4c18d820f035203fc0ed80091f7619bc17f8393072e155c3bc9117187119be847832f007a1cd416082c7212219bc18845918d4a172c334859109b919be0ed84bb0cde172c8454735807a1c1e0ed87068e031a24000c001065d1b967b780e71f610cbe19780eb0dca3bda37fc78507c90cbe78c832f1e491bbe21e803d03b61bfa372c03d0cbb076c39a463381ce3c12197c55b065d18b60ed82170cdd14be29283e6865f10f41978459085a1ff440190e7221e0ee458884a8865f0f8c1f383e909ce0cba292c3210d4a0f741c8c6ef0d150e06160852e86431a940658615057a2a6a18ac6a50cd6199c1ab82d085131edc14441dd8d2e214a090d0ff01fb1fe4068403d83ba03f43c3831507020c8424f80210746001c1c8862d007a2d0411685ef0bba17ac0d48bc90416184423883e702421a1c2924391800e0ab41c8919316710e466d480e71b550e0601080fd03ba1e1c18a832107221972190c6e501f90c5600087010042001c1568009036e10f407f863306420e043c4887b062a32745768053009e3a0c713829504ee1db218ac43d0be60c543f1855b167236ea3c4c4bd1e411db63b787788e0310f43804703809e38da380c0210eda3c4a156c9310559000625f8000875b18ec1d64321800e0c82372c43d0e021b92000c43d10821f8c38180010be51e1e3c38f06852f21042ad82968f0f03f401086ec8f0b21d4369829505ea1b440e181a5057600ec345860d0c111e0e1ee88888f033e140738fc68b971a943354477831e172a0eec0fd08ee10f40ee83150ab63c923b6c55b062902561fb821902d2025419c476b84ee07e237dc6a50d151bb625f86fa88ef07741c840fd81fa1bb478c42b98ac210ca07ec78301fa1bb423b80070eda1e043b582b901ce0c847b4478180421e023b6c0210ed91e0e07e81dd0e6a1a223c0c7350d691db607e87350d7503f63b686ed08ee008407e42b999aa00f47d640fd887a2bb4027908b000e0ae407e477d880e192207ec0ff01da001c6f681310be619ec39b875b01f91de616c828f0eef0ccc130476f866209e4130476d8dda4042190c22d007a082c0fb81f5053a0e642f783a705aa2d6403c82fe855b131c5f5822b02c6082c0fb82ad06f20c8416c476989ce0342376c76b004203ac23b86891f2a1b3c21e875f1f8a2bb489c804f219a19f422f820f045a2e647d340fd84ee117c0fc820f0582009407e80f6807b2d0411681f7007a07d2015c3210055094e5a0822d04a607d2366c6910d161bb41f3447788ee1b3478c47638ac240b2366c47701d610f477b802100aa1c642b08f2488ef1dac366802108ed1b9e3618b0688ef1b9c23b472d88c2462223bc4770e9d1b9e5a190e70dce2d0c873843d0e3e0ee402787630cf91b9e21e871f0772013c3b4867c816b1cb405a412b8cda199c19286e6817304ac08880b90be217045e146cd8d9a03ac3b58fc08ebf144c1f283e90de300844e346cd8c7600845a18721106e1cac378884721ce17d43b5843d101618841dc84bb0992)) (q (ReplayFast.packedGroup 6 0x154404e8003100e10cc2208c6c80d307640eb88bf00d601a204ec53903a60754024809d036503be0eb82db03b21eec29c80eb000e17ac1d383a10bca0eac077824b03ea0b4410f83dd10520f32077c53901d6001c16d85eb0bca100c4148898814314e407588a5193204c4604401d803a347c29c8061014203ba10fc2db074e0eac12587a70fc220e2077c4e70bba17bc46340a183ae0b6c0ec87bb09ce14e41d381d3075602ec50b81a500ee1dcc125824f0f4e1d4441c407780ee0e9c0ec81d30732069417d401d8142224c00e88730a7203ac3a3809d0e2e20040eb82db03b21eec04e84350866116421b8bff013a2294098885705ba03bc62d8cfd0f36144c44841ad88060f1a077c1d705b607643dd8077074e0eac39f83e7041629940d6880f0499028600e80658a7201740ec81d301d602ec12d88b2803b14e40a282db00ee17ac2ee83a703b2074c0ea83a10bca0eac1cc81d70ace007419680ef0a4623144f089d51316028404d805d112a02f405d800707ba093c3688a0922c627c450d8485079a01941b785af043e12ec6238b750b0a0d32050c8c50bba17942b3853903a6075405088af009206ce02781b302e102860ec81d71316074c4f085dd0bde02842388a10918b075c16d81d900ee17742f580ef0a461eec4528c8902622ffa077c5dd0bca159c4528077074e074c0ea83a10732075c50a8ab314ea040459f82fb191204c40778b2317fe24c416847a78f4e231445248c788e20f9a41cc839181a2fe410b8bfa8f4f22940e981d70f4d23164628107020a4522462c8a503a6075c4f581011519128e4d484a28b4f22ac2d348c388b6069a460c55b08650f1600383c4895f001c25783ce8163003c05841858ab6061216dc5ef0bca113416d406b80d6260a034c1d903aa075c45f89cd00d2260245fc1d503ae274c0ec81d713de01944c348bd8ab61c6245dc5610e310b6e68b853900c20e9c0e981d507420eac1cc88bb013a013c0b882db01d618ac5ba48bb8a72345c45d843d1a5522ee0308717100222e669b843303a607542a8855b02e203ac69247738bba074c0ea85e5003a1dcc0b748b789ee1dd229cc5dd074217941cc83350a71168e25d85a28b070fbc2c148b5a22e155a459c1d303aa01740b748a987d21bd2452c0771961227621e885c91031e94027871c8fa7013c3e943bb877615a63f185f28a7315b400e418987a220ea0aac21503cd029645881fc80ef07640ea8155185e016c0c48c5b00a6029468f845d00ee024421b8881231101de617800d002a2ffc03b8d16814b062462d805302aa30bc02d81d303ae02946928539024e21dc27388b3199914e60528d2502aa30bc07382db199a10dc1a0418982aa30bc02d85dd03b2074c2f281a5017620ec0528189000e039c29c8569113905562ee85e5009e229407380e91912333469285690aba00741968154914b07640e988a518b606940c4883a914b22942a881d303ae22d4666806110ee22a409348b5914a17742f281450ad920ee2ee85ef00be11ac41d48a58e8e2292459c55d0ee922560e981d5112920e645988391a1122ce10a821919e122c638e87a4915f1dd463348ada21e213a455d0d7108122a627380a50d82347a03bc5eb0bde0f4403b4775912e12a20aac1550eea1c5a03bc41b00ed229e1f48508914b00741d0839906691d1e0e981d500c205c21e2c3c5096d02ae055874703f9228e02a88a188b62fd244fc21503f92276127801c9133100c1e648978006206a284c0030a11225602e8170912731942398d5491230b9c699488f8ff2213a446c3d7110f000c3f8488190021c5a43fc3cb07d2160a16dc1d903aa002416d487d88ba0f5a43bc5dd03a607542f2856702e121ce6268473194521c638e8798887713244064021804210ea08bc021022d0dae010836a90d7008452241218042048232bc0210cad0c2e010830a85470084151474980421d22337c0210cdd21a60108870888b008422246b980421ae2433c02117bd0d0601083408a8300842a0431380420c4a099c0210265022e010808a8e3f008438f422580420892239c02108e521960109110868b00841a24863804243ca181c0210605065e01081968cff008433f485f80422ee234ec0210d3921760108aec90b7008459e48598042275a42bc021111921560108b288e270084389470f80421c3a38bc0210e2d214e01091228aaf00842ab484f804243fa424c021168520de01088368be700842f94841804244e2001c021000520f601090dc811b0084046471980421c6241dc1d903a602f241cc21d0432338a41ac021155d1c76010871c901b008488d46e1903243c4406453b80421b8208cc119033e100c29d87e0905b1b7c31847718b1e137a302c3f30c0a1dc41ec437f905a08341bf82d89067150c09f482d84160abc106422f845e0a4410445598ab207142d685a88a87150c2a484b488eb152423a482b857603920f5c1eb0cd920a61e584dc9043082417d481f86b2098240ec05b04ee098240ac271047207d2409c355030d16b626a84b683b7076c1f785ad07ad133618c84cc8f3b0be4105474395c208643ce87428ffb103c30947fb8b0e16d41d847f58fea15742b090b48feb3f442ad8fca8ec71d8c7d2855b1f351fce33c85c1178608323f0c01703ed1f7e83485611f611f6e3ed905f0ac2) (ReplayFast.packedGroup 6 0x1ea4307437d887a202c1dc84bb07d2205a110c6a50df61a441be8220893319a4336854717b90fae029828507d5033e39480ce82eb16240ba856c82cb16340b2441b85f204b203cc6a500f2185424c841a815f00442408405120202bc1f14901829a29a247fc04f087e1d221bfc3ef06fe2e5c1ec48fd843a079a475c64d11d512761f8849c8fc3015445d466180a619822bac0530fc1157e029857484ff014c13f45498a92157a04ec0e701390ae602a82b88467197411948fb89ae2b52146c05b05190ef607383bc91f316cc15b4815801e2052156c00f055923de1a881c48eff16243bf45bb8d4a199c1ab85ca89371a442dd868c81c7126c01d80e28a3b001c1d840cb8796147406586a50bb21ea247ac8c905b523ce1348a4a91e31104477c04f11790a1e1268287036123b62c485b30ace03ac15b48ad915a12a2283c50703a523ae25e84c1099241ba09bd085026e403a266ce6d099a392a242c485019d23a637a82d091cf23346fd82171bbd205e3c988170195239654185f291c722942b281d290f3116c43c8a2285eb0bd417881b291bf001c05783e491bb110442f48db87d20c0a175c0d504ee0baa46cc3f108b6223224ec49d0565235e02b80d50d0923561f78a7e8f43013c21f885a8207040c415849b07951d4e3a985c48c6b119461582850f421cac31a43b188060ec2469c55b011923460048005074d2186134844110c1233e2eb85df0acd23366eb901f04324002298c47d0af614c225ecf191e4212f478a48cb802e094a464c5d90bce148a463c04f0e312316027871e83b300540ec48bf800a16cc2db80c090cf001c17c886691731a940658615057a090a459c285068922be26b84b691531a443468377070d229625c84b70a1a225626981d29127124c2294891802e2262445c3ff03a521de246849b017914761e680cb092a087a285c6a50d22142c28e81d290e717cc2328aa687630f941f183b1015d0ede07483b6878b135c1e383c50799061e08383af069e061a433c12906561a4242bc64f0d2120ee2c781d2907315443604829853204ba3fdc5b10ad91f8621e866085d70bac2be47d180ae2b02341c25f0d06190a3a9c75307b51f26029871c808708dc02147c780a6222a054c04b018a02a438947bb800e1ece28987b1897209ee25a83e7091216cc2c3827b03a51e9e1f386950b7e0ddc368479b8a2611b216cc34b05b11dfe2d9848b03a51df62a586ae81c318543be8610815f16e41b7407580220d1c51e877f057e14f42c785b90762074a022c4030a260f92021c209082a004451e8181008a010c24b800b015e01d407047798002437a3a2c0170fd207d4160820f0e8a0ce425d88a88ee705e40b8834f00451d2e230843f2311042e1f183e50916042a3a3c0bb0b320302316c43d0c5906260b8818902ed168e25a85510b451a3e21e886689bb116c26e467588b62162330c45d10b5022e220808a8c970d2c1b88334864f0c9c12140e185620382305c5b308e1181e02a85ef8ac2218a194d10d05da0ca44de8a168bdb0f3c3a583c68bd714fc0e94375857a0dd2298c531076a45622f2c05310c5177600383ca86eb182c325418986ea071a083c4390229041624981d28207125c0c44101820a04044f5810713c504060808103158d041654689d9020a2a222e1c269088214ae31d852a8057005c104820b0fc207d41bc802a8b5f22ac5a94599892220aa14dc39f07260a6c13045858a9612340e94125837204922bbc607042a087481e455f9bd20fbc6f5445588aa15261f983f720d914e610b8dee89bb22ac1eb44d99082435c185842707ad13361638e1e88eb133423a86610bd9133685990b709823ca2265cf1b058e426a23acf290cc23cf2234c6751e390c8e21f907282770c8c09d443587ce12242d981d280ef049c096854900ed0ef60dc8126876f460c3a6851506ca16cc1d484890ac6074a119c2f90a3e08ca1c1c5c307061b42119c3e707ca0834105800b006a0edc08f860d04661a3a1dbc5d70a96110c347428d84e60a34130427f88c209fc21a401f8c76007c420435d8b320d748b843b189160eae20783ca875312d42bb84b8874f135c00e41d9879611240ec43a18ab6218a1ccc85920510dfe1f783b6803b12d400e87c880570074015436f803a0ea21a6c01d0ff50b6e00e87d085b30074266428f803a0dfa12ac01d0f61094600e8778849f0074234421f803a132a0acc01d02b1086e00e825083e300741474037803a00da085c01d0215076600e855e83af00740f84161803a05820eac01d22f5074e00e83b08367007416c411380a6000a022c633008a044c23a4189810a13620a1c569077903be00687b2814300742c384dd0a2612243e383e6813b06e43218091824e01de18e814280d7159425c401d8a720b6c0ea81d9003a016400a8091086e02740018807013a22e429c406987d20f3200ec01d0bde1794229406588ba462200ecc2f0a7201840ec81d303aa01940d2807700d200742a88173112a20ec05e80bb049e03ba034c18900cb316c032806b003a01a42ad8d3680d314e40e981d5003a15440b9806100ca21dc16d81d903ae352c3dd8c090142031412a806880d714e404e80030fe2018443b800705b6117410d40658a72027407587470aa2000c032880700d6007404e845d086901ae29c80eb0e8e))) (q (q (ReplayFast.packedGroup 6 0x139c472c775118f013c71c4893917a283415142ab8556371a386c9811479128e27a84a311c9196e7ca81550cb61c342fec557222e3ef47e185fd1ded1c367dd81551f2a196c31880e9118e16bc7de465b91261c3430cc65b082a186232dc84f0f3e155c88b8619147a12ec7e18ef7058e317c3dc865a8e1b3eec46884d7147a0adc1f48dc5042a21042c882e7118e3ee4344870d00150ade26b83c502960f1c2d882b6912701d444986199b8a08547e18557222e1862449cfbb0ff7100c26b889314ca23e41e347f385ce0432318c4d70faa22bc49887fa8c33317c77b45f192ba257a0aac1551f6d0f4e36f845b0f1618c430c842c82ab17c40aa87f285cb17cc878884f221e2124873855b087a0d841dc83d3181d05562f8849f02aa1f6c427910f06da3bd20aac5f102aa0b944c2498189760a8a172c55b109e443c1b689811df10aae27a8c0e82ab260c2f881550556156c427910f06da212487382e107d20ee421e8efe85c3261c1f242ab9fe23fdc42485f3087a111487381cd12e505564c2855b1092213c87e910f06da26246d58fbf055608542c881551496118c17082e5067e0b2414f8ccf1996454a4c4c347130f139c60749859fee0e8c78249838dee17c24c0c4f50cd117c62f88fc492ff0854086483188b220c22f8c5f11f4d25f68708e9c92e33f5c4b8896a92e73fdc6e989731c9125e67cc83ef09ba3e822f8cfbb1f2a17c44bc891f9082435c7dc891f1ea125e62f987c901d225e44bdc15d0cb925e67dc8fbf12eb0fc4378491f921e3f022f8c5f30f92247c463859112ee17cc0ae85f112e925de0008fbe8be305742f88dc4923f03a448f49759d3e38246cc897392ce25be00688588d7701947cc8f9b12de1aec4878fa092df3e7c4b78e35009e2b8a4b8c05315c525be7cc8f9f1d2210f487082b31b8525b61f488e4918f0b9c7a8415d887e231c5ce815c92d73a646e390e11c7925a63a0879892cf01243a048b99fca0c3c77d46178c2e0f923f9c369097e3c0a37bcf9f07463bca32ecdc51d2a17c68708e3884f714543a680e904f516be10b80a6825b1bdc2f940b7841a19742f8812d001602dc3f9451987e616ba085c10b17a50bb63528a1705da1efc2b58519046222e410f85ba91cf13d447340fd81fa1fb2176ca650412188417648b985ea06cc271820c8d271a4c2f946e78aae212460d91170e4212ec37381e6871b083c104820b05020b741c64615800e0f94480851906dd0d7e35288b90c2a0e5418d849b06bd259617380a692c7086405347a389f20b9c3b687a31731258645a88f2928b1a9445447b9841e1ee22c8c215014d102620485908c0b03a436482f90972251434a43078ad20c1a275c93502962b6c37d85b503ad077630281dd09d5105e26a841703a5257e49a8adb121a1dfc1f3495d8a26143428084d7126224a40e946178c2e0f8a4adc24f07c1121e0cb84870aad25662ef85d70ada134242cc001001520ee230885883ff0fdc378410d83fe1e9439b87670219054e245883a8083054c02045eb8b6217aa4aac45b0f4104fe2f3813e85e70bcc0bc47558eaa3ba230bc501049d16fe2df861692a7117475249518ab615847dd494f87e64494311494d8c560004846494b8866451c0634949942e2994273845905dd251e30584b88a87150c09e49458b6a2f5236ac68b0daa1a524a1c51501d20242096c51f025905461a8815082c3135c56d8161078d123620783c683ab12340ea494181761704235493f81d214440e08076927b03a48964091812204b21efc48b07bd24ee0068ad887bf124c1ef493981d201da2c7c5890b1e12ca49bc011230101fe15d849700fe00b40724357832a16a41ab87e8926b135c25847598fd215cc3ac48958926106229ec53d11290dd68a6812a857b0af41ba8a9b07c524ce1278a6903a524c609585950b1623ea082c01509ae20244958105079924be2248bd28793005426983c8925b074c495c4d3071d137e2f085e709be24a61ff83c7091629a2283c5190a0d249e2018546924b0f3c01b83cc922f03a4293489388060f12158c8fb11260f1205ed07b0dbe41d2017c11500ba097c05e82b1005d03d625d82c101ea03cc335866d065621bc4e548e78f2e26a42d740f181e22122466c807122d168e28985a301a51dc647388cd0ee2087482447238e460732491c5690771248626481428ee3085446646038432180a041c37906e20e5c1c98082844f089c11481b284ab089c11482550b970b3c0d9410d867204c41f48b0902190e062e583810f2516861e68771079503362d089a90199247e28a83a92305247602a80531c11007e36f801e8a37146c2d983e689d723f4275889a8c0b0874302485789ce215a48dc05308ba2232413c80b087a209a48cc221097120e63ea88af09ce20e2217c4a1085d245e3f28ae2922b09e402d829a810b021458d491380ba0302291c53f0a451f5e1cb87d692232e8402e80591c19243e22d885089a3134428184b0921b100428083e4905f082c106820f050220ba485c0551d252426300869711511bae20086ea920f15742b090948227044c2ab482f868a20bc1814905841a046c304839705fd0f2622583c88d43457c350490380a600e237ec20f0df917e62fc86d88dc31b842f947a986921e1a0acc2f502b119a62ad88ac8c5f1854317860e8a8f) (ReplayFast.packedGroup 6 0x374a03ec70b0e3d001605b869d06da02dc119862b093e04d415980050f5e1cec369816b10ea0a5402f81c3057a1f5c17a8685018218e45e7802d00fe166403e824f0a4a01ec130831706a2166a119c0b7093e08cc1b58fcf09ea1fd4456436b86da0dac7fe855b0c323fd434787251fdd186675289530bc90dae27a85f306d6206425f86188ddb0a4453943a989ea21aa119c0b704660ea47e4869d9fba1bb415143a9816e127c1b683a91f9e1fd47e8866100a61a7474b46bb80a61b8234ec29500be1b4c7e6820f065d19861d085f308b220644c383e6875302dc1b68fc50cc20ace1d482b28cc31b4c107805f052a3f1c2ad8fc1065f1a74424832d21fa0cba310c23711c2103415f86210c25194621f885c8c8b20fc60745758ab611ca1d4c0531d3e0e8c73c42b3825a12fc2f987411dfd08ce05b86f71f2d02de1598fba800b0be41198005016d0ace7db82b3075215d47de86058d1e3efa1d4c2b307523bdc7df85f310920c3c3f1884706fa3f0a2bac8e51f710ea67cf8fa1075210f47cc85f308b61fbc3f1853b14461944405457188ba21cc1f5c18310c50ee628b860485670acc1dc8fcb1f363f7c2f987e31fc21a3c2228b3907d63f4a1dcc2b306da0ee47e78fef0ae23f6c7fa843d0aea2b9475287dd0da61ccc7fc820f11a915c67e7836d1fea00047fc84791d4a18e443a81a10f6111e6029883a87733edc1598f9507723ef423c80e9123d11e62f990f10fc63efc2228b390d1e25c21dcc36d05663e541dc89770be61f8c1b6827b08f21914222874112ce2ce4029891d001600346cc4479852a18e443a811b06f60bfa1dccfeb0be6000421e87e30e820ee4029804f07d23a747208571052a11e231cc1a5052a017c36982bb0c72002a322c9031d3d11e610490e100ae1f5c30442b386da1aec3228fe71f963f4c7f485f30fc643c47f0843d0566019423c8dc88c8b3edc35d864506da1c147ed8ff5087a1c943308ea48e4b10f414a8ff911c2116c2288dd08e0b1c147dc85f31082213c3f787e321e215e43fb8725087a0acc032872508f2373c3b0890f1b7911e611b88e10da60a0423c81971d411d8607483110976373c58a83d28e4b3fcc22d81970bee0a044708dcc83c7014c0f147059fee3f7421e85f30fc643c415980651ba61e3475346bb86da1c147f38fcb1fd23f8421e8fe30be61f8c39283b900a60fa474d83e50d7621d2382cfc51f6e0db432283b71f821d844bb87b109ce04847ac87051e091d862f982dd10ea3efc3a0870b80a63a52382c8410be605743b0876d12e51af641188408c8b19147cb46bb89ce1af2322cfa51f363e8c3228f991f3e10f42f987ef0fc643c435d46dd9156243a322cfa306da3e7c00087b109ce19140298e9110ea3e8435ec2dd024119167cf86358002226230bc1d3080e185a26cc45b07410db60aa8fa68357144c297415582aa0db40d5863509b2191410b884921fa3f1c7df8fc10ab606d418188650c9f38e41f484bb1775191624f8f991f4a1d8c7d0845b054614ec26e84bb086e2a1a26ccfd51fe23fb42ad845b10ca14ec25d84d88c6b06ac0aa849f06da02bc0d881351f7a3e5410b8fc70546156c25d89290c8a2b7c2fecfbf0c763f022d2c7331081104631d863482ab3eec1b681550bfa3e520eac8b518bd05560aa81d506da06ac46884d70d923ee47ca82b707d2256435e80110822202400584370b023ef410b864f126a15440ba88ed0b4a11e429d464f89ce143c1ec81d30fce1654390864f0ccd1af64ac82b70d7a1084003849310111af615b88af0d7a1f520eacfbb06da06ac0aa85130f7617c448683e507ce1b540ea84d3190212c2361c3f307f7116c1fd46bd8a1e140c21086038bc215b21b6c36d02aa180c35e44d9886e0f1c1f484d88d7b127c7e389510d79180e3018fc68d7b3f0c0998ef68c33303c78245eb9fee3fcc3c88f548b17116c2d3436d835605541b68fba86bf01d4201835e86db3e5430c80a389ae0adc2dd87930826103c05184eb15aa162c2f541ab9f6e06ac7e3855b109e443c1b68ef68c0717cc41b8819227e0a8c60784bb09ce1e4c37d86c30dba1af20d5cfb703563eea1f5c9671b9225bc71f41ab8e0a055445c8fbf0ebe06ac0748fb9087a17cc347830b0fc61f2402782b307723a74720870b1b9506ae0d5843d0be6057434787e321e23904159806512fa372a0d5cfd51fb2085c21e863b0b860fac4b583f7167206ac30148b99f3a3e7c3af89788e0b05543828f9b1fc217cc42487e3108e0df445c470582aa1c147ca48f9894a1a8a382c8e51f7e10f47dc85f310920c443f190f1108e12ec15983b900ca0df436483e912f600e40278dc50e0a0c3c77b47059d461c1472248e59f7e0ea6289800107521cfa44cc0031199076e22d81da86431f942a88320904f131c42046778ad2202a2d1c45b17d114a621e80010b450e0621e83810976209c29486c30582027a32dc51701d22462263c579098d146615188db13410aae201884f221e0b820aacfa71f8a05547ca82ab0cb5128e1f482e08557128c33b85191f8e213c88782ab0022239c7dc45199f7a14647dc4677815e371410a8fc71f7a212442785910e42443c1708c0f07d219da251c8991f8e156c7dc84f511ca0054427910f094523962ad88e491333f1c2ad88f9002a260444c48f9942e)) (q (ReplayFast.packedGroup 6 0x2a610e83f70dcd021e0c680870642144c39f83e509121ac434a868b05e2152c35985f101523ae43af8ec08153144c39f84890d621a2c1f2854b0d2a0bc435985f102320fa422c8053057a02a483d42bd80a61ecc07580050e7e11642f741198f6603ac289848907ca0ab408c85f112b2108a08cc51309120f9439f85130d9a11c4305811905790c860c6808702260c841c685f11d7217cc3f184e5055a367459c8ec089cb3aa4760841f8be61f8c59c8001088a259c6ce8af71c1d0e367638ec91d8a2104399886d1d8620dc39586990dbe19fc1c684e7083e2dca190c113010e3afa0d3c00115c503de21b872c8153000c1908862810f021c054806d015a094c3dd80f7088e069a18fc635207d069e8c18679128503de056822d04120de427282ff063e0382054c08701ee02a413d817b1ec902a604380f70152013c0298e0d1d0a1f3448540a98c6a000c40380f7010e02a47b690651f5e460c22c81a681533adc0368f6d1bc6460c1b287cd08b2250c72c819b015105ee00b83b081ef021c036871f0092013c0298d9b1c1a004c13b845f03f208ec160854f02f639ec09880f70eb617ca203c3b30ec10e9626b893086bf0abc3eb42ed85da0d7a1abc59506ad0d66027891c867712ac47a408186b20202105c0eb0b59063e22c879a82c315343d885010c2d021e043818f008a05820c7ca17010d0626194892715360e943574087810e062475a418d82263ad20c4d037208211e481f4087810e0506022833a810f22c422380eb0f660184005827b09ca1ec4273850d0c42063c20387bf07c61a5c10584590d5a021c2a881410bca3acc758867f1d5d050613d818d01d61ecc13d84e500c2002c22387b109ce1434310818f080e1efc1f1869704161164247814109221ab43098087041e15442558eb903121e6487883611dbe3b8c33f8ee480d703ac005818f0a1a01aa0c6c0eb0f661394030800b088e1ec42868621031e101c3df83e30416116435680870aa217920c4c1e703ca0b04131866d0316026400c408781d6018400584b703120064043818d03660dcc1498260831f074c0c78018916709a404548b187120012452c72d112b200441b45ad91c6158c45242358a2a12248c180e9128d082e3578aeb046a082a2a6c0eb0ac616b228fca1714ca135c286892908e10cee50b816194ca143412b814108e2123c0b08328831f016407585d5031e158c0c44033822a147c19d83bd0066153404e480b88c222ca233c80b0be510662338a68878722541e18418915b43846d8489782620092439ce6121c237a223dc47b1c4121c670f91371e290c6e131831a907f398c8708dea829b05344a0455d8aba1a4e4328a0d0e31177627b86930bba1e5a41dce6721c237ba2a0c341141a1502164c2c91916321c8a9482d801a035401f482789ea22b2411c05d2241202e3f790f1026b116c5d5813507ad1fee83e80e91eed1f062ae879b80aa218a2eec3e90bb91e3602786748edb116c41347638f6e423a3b0c4bd11d612fc84846178a1a185a3a0c04f0e15164e0838593030d00be0dc802e8e4b10f447c471ba22e2332385c003100e10fc3e78b9d10191c1600a83b08def105400880ca8dc70a04231469d9b2e01d4740464f95ee365a217c45d00a60da4001891b044a201c1da842e8c33157402a85fd88b6218a2f5c45b0dc5177625d81488b37085c295c8b1173112063f7889a80ef01dc25a40d38a26034c3cd84b50bce182c5df40a18142144c24040a181a6144c20580a109690ace15985f28a4b015418544c788ca0a1426344dd90e206d2253c285132d064e0c9870e893b11446ea448781ce448223dd0e11b5d0db610b81b486d7225c253431b916a079218bc3f706050b4e134852a857b143c23d84b08553013c4314259809e391a0f1c4bf087e050a0e0c3f309b904d621b83e90bb903ee1fb871b167102e63ea8135115d028e1f885f7073a1f9a03fc04f1c7500ee45585f6800b0db4002803b00fe078c016c7af0da621d414a805f05f200b2021c04305da285c1d88a6509be005428382bd04ad01fe03f8005014602e47e38f511f763ee43c88fc08173285c1d88a6509ce005422c8fc71f76231c17740a380fe00141b68043007601140518fb91f8637147ca8f511dee3f042f9871d02620b1c22d87ef0eb6013c07d864f07ad01fe1b6803b05f221d405c83b91f7601c47e3807f1d2906863698875052a017c18d890505fe0dec169808280fb06840e082a8807701f412c8fc71f8a3ee47de88410af23f042fe845b105900b63eb86850c1200b401d80d501b60f2c5a583cc84b301f4002836d049e078e7ca85f303c63a52127c6d3052a017c0578609072e0e7c15a833504c101f603e836d000a093c7ca82591f8e3f147dc8fc10f1e3eea12cc87505ba1b4c107805f052a093c24f8fc71f8a3ee47e0845b0242121c1978ef709fe0b1c2a88689115e3f0a127c043142e0ec453285b9002a1e247e38fc51b8a38e47e086df057a093c12b84711d2a02dc12c8491018a25444df42bd8da621d4233882b03420692159c7ef21e209f2127c329142e299424787c0846713dc334413589ce154443c40c189f2303a05bc7fb0be100160028fb680ff014c1d04005846602dc1b680050c5601f43d786d310ea0a5402f820f05f21a1400585eb018600b421e849d05ca) (q (ReplayFast.packedGroup 6 0x3c7c36f8f24839b39ac73883651c3d062678a8de9017a062207dc04500020edc180803902c2082c11f80fb1efe3df47bd8dbf0c5a073410c83f70eb903ee07d88c51ccd03ee173824516ca03ec1698d92848b3c743a18df0847f3dd47308de920e20b9c15e420b808a017c036800f23020a9440a8647041621647df8e6900aa0c8c42e420b9eea41cc83a907105ce2d9431d8b2e82c340dc728804f063d00e6022823f002609dc17581f5041e00e40b087791efa3efc0b4c0550a5505867ba8f150fe637a201cd0370ef240fa000c039000202de4628e6e80df013c3284001808a00e40009079002a46041c48fc4800300e479190ab203602dc8228f83000237dc0988169213a01bc21e90a480df21740378055215e05847e2416987ee16ac39b88430c4e4292000c04521c2000485240b78072011402f829510ea0f7c202811b214a02dc17f824520f103ee3918ae080d3155c89a82e717321ee435e403980d200e407d8169016e082c7bf8f5d1efa3dec6df8e2f0432170a105c0fb00d205a405b803905ce082c8098dd51c960af64408ae0841700e41738169016e03ec20f416981f601a401c81691eba3df46df8f751c5e23cc027896882d300e403480fb05ce05a480690150832392a0b4c1fb06020c9c1c690731cc225846f440fb80d2011402f839501f60afc22c81691eea1e84717416981f6011402f8069072a00e4173834709ce0a940fd8301064e05a415e843d1662111436f820a888b39c4027885c857b428409090a682d341d4090907a81f7011402f8069072a00e415e81691efe3d747be8f7b01f638ba0b4c169202a392c169c001009e22620b4c2e705a600042229099213e399c0278168888b0b9c2d742d38b5e425a15ed00d20e641d4730907101f7085c2e14069808a00e402f806901f602dc15e8f5d1efa3ba47ba843d1f0a1f841878f5102c23e0215ec447027a02dc01c81fb06020b9c169900d202e40546ea8f07000210f409889fb057a139c090901c85a70b9c0fd8301064e0b4c1c6c591068737cc6f88df9000210f436f838c85a73c544bf8de881f7011402f803900d20b4c7bf8f5d1efa3ba47bd8dbf043203ec0ea8f750be23e02169c04503f60b9c16980152302001402a852b0e3a15dc3d28dd5068637ba169c2e705a611148098dd50e863c1a222c2e7083f029c2c8853885a70b9c0fd8771014d01a6022839521c203ac00286e900aa174c20680691efa00047ba406980d2000480a859b212d01a6806859b20e100e6022841f007210147288ddd207e3ffc820804f088201a405b903d0aee0b4a034c85d206d00e620f8045007202dc00a83df207a46048208fff207e3c2c6ee8005043a0d240ea8845208629fc26b8068848b1de41c98373048a1c241304039808a107c22280391ffe40fc81b8f0b113a0c3c02a904302c23e9a01cc04500be0a5436988750236083c17f839306e6091413087092302002c0028055089a000401c9014889b41ec80690750ac20cba222c3df207a40fc81b81ff1bb9107e022805f072a107c2228621207e40dc20c8e50888b0f7c81e8fff207e40dc2228e50883f011402f839521c203ac37485d3081a0f7c81f8001206d0bc602f823f002609dc0fa82f103f10bae007805f05d5096602a82588833013c44e440580be0a5443a811b01060bfa1f0c0130ed50f7e0d083b780be0a543698875055a046c17f837306f620743a34395808a10148908a6f09a6133c256895a84170afc20684590f42029c37e8e6a816f01142238419041602da1c6cb310242139c15e43658dbe062609889fc816f02dc02284470832062453243278f1216fc1f342f186be2cd2165c2630e8908e611c912a853b0bfc0de8178851f37546d68c5f1be905860758161008902ce10788da808f02cc0234235872a1b420aac1f7053a1aac16a41478596051a070c77d0c21034e1ff892e812b071c23f8393051d021e0898e8680d717cc3f18b16808b08d40898e8702aa044c035808703f6127c38f8049009e0154707874f04ee2bdc04a804501c21d443f48b831669025675c80d3012a06ac75f4169822e2124090855121ce139c57884b282ab021c089806b1d8e0b9c38f80a7009e083c22f8e0e82830b9c4b14119a12e2b846f840a1887a1f8204ace7d0a2612d405084bb012a3672035c15500d6044c7638ec91d523b0c04385f30aae1f8c878913502823a1c28a80e9076e1d343ea84b51d7e154475c84bb0f9e05a408c8e0f1b3a012457b414185ce04842c8834309ce36741a38ebe824f013c70540e18a3e17c2035c08700d6038413d8f7b1efe3df44058e8681c301ac07083b7010e011408981411d1614a474440e180d6021c0fd80e11efe3a1c7c28f8308c20a140cb40e18a2a03a41b2848923060d1c23885c1127a049c575831d05fa0e5c19380e080d701ac0aac0870e3e05060fd805502aa03ac3d9406b80d6021c0fd81410aae0d240aa80eb00c2002c00881131d7e3b04754841f1d71050615f8347081a111c12b850d03a6123c4e1406b810e01ac0a082f08643044c76342f1814e17cc3e4856f1d5101ae043806b02830b9c80d8ec71bee129c855406b8282021c1788447010e03fc0fd855706920554075806100d61ec43df84e70d2e1af2178cec7040242aa15ec58f07be113208cc86310921164873869b07c1) (ReplayFast.packedGroup 6 0x403408882bd0222049c0758015074e116c00e84cf03b217cc3f78a2307ae139c1f484b90daa0f2c224834c83b30054075801d099e076425c8565125a0b2e22483aa83b3143c16581d8824f116c0758183009e392a017c02f201901be14a806e820f06e408a8889034a124403d846b0aca041a017c111005e049c458437f88b60fac1bf412781d62094093434787d60892093c12708b60fac1c6412780a6049a017c111005e0af6002805508b604d6443883d0006218c27388070aa204d425c402f8222116c1e88347005e3ffc80e901b01fa3d72017c347126e03ac02f9137037200bc15e80830aca158c28281d305a621dc1e3434781d60e548c09137068d0e6600a8ad882230e64815811120620e8c784439982220e643159010873304441d0841b1d561194029839888370e84088842f1d66156c1548eac87430e84088845b205219d421e8451009e37648708e4c8553116c15443a18222116c2f9836910d61fbc87884a107ae0ed421642a9887a14ea088c11120560e84088902b0552408407f861b08330154003855c87433d8427b866920690aa6088902b05523abc029845d074240d2154c1112056408489b8e4f206a23c481841118222404415486190c3d04468068111202103f627f82e701fa2142023c4ff008d0aa63c8901c8223162c0884235846a0a8621b853a846b0f3c1e584bb07d20a840634111822240747ff855b08b608d40248862846b116c8908dd505523aa411a87c72026131c3ff42a9a26e0aa47254111883240747ae861d0222156c75482810d82157c273819b0835106680e878f2035047e551811e882b001c206c0550d25102e22d83b687eb18e443a819b0c810f7e455889a877b017c14a81a90662207c0bb43bb80c244821dbc55b0a76283443243af8ace061a1cad13708090e361bf8225024d0dfe22d883c86cb16c42b385df0a410d1e0308295005e1eac0dc80bb117e29421a1c45b0c0d0c9e1f782fc863f014c2b8431d80061a8a180c3f105fb210486b83d9172e0eea018c51705f21e7401882fc8253164c25b4031806204a217ec51710cd0bc622d803a85a7125c3bf83d48597103c29e42bf8a2e12e215ec4cf226e00bc255809c8307218c0c1883c854b0154233429d80aa0012017c0e70b2606e402e8773030e0f1c2f08597005d0a46008841503021bdc31786a90b4109ee23282850ea50966359826b0bae110a122c5f30fde1f8c1bf423f975a0f5211ac465050a253a117c7a90009082e00a8059089611da034c4f900d10736027879710b612ec21b83c682d30ebc0dc851b02d106ae02e83af0539048e369829510ea10140918746833f0cc462441698ace16340b7412f87be02d6369829500be04bc304839f056a0aec13081a503720cd2037c747041101b61988260807302bc01a838900de00e4000894d1f6e1b2c073907300da2314730406d80da41c4000906f08be41d4107907b01a241e41fa830308161c5475c4039871201bc05a800f001600e4030800f001601241c4893b1c7210fc45e8fc6816b003c005800100c23eea037c03507120014037800901ce05a431586cb20f6156c0cf862b068e103415f84e708b21dd415480531cc202d475c419fa01a41ec8388217109217cc4b28463014e43f440c907905020b740f28c0f04c6139c3d3826082d301bc00080fba0de03be000894c80df0e2400288c500de03bc0d58e6080df000483780ef000201bc7324035815e05a401a819f0c5603ea0cfc035001e002c1c482ad00c23e9a01cc0611f6d00d60b48389000a00d431590370c5600e4730804f0c56198483d40398c56039c83a907b0ab611cc75c8039045e0a5443a83df0ede0bd201ac389000a03bc0b4801b033e00d402788730357387c25f818f854639c201ac05d001603bc0c780390da6083c01a83e507c6139c22c82ef215a39c484f90a70b8640720d3c053009e383a0cfc389000a03bc0898eb900de383a0c7d0371ca2078c7854169800241bc1c480011f7601bc732894d01dd0586251830282ab12fc151411f83660466149812e822f045c8464039868e103415f80390c6503ee15690368107017c1de8643063a020c17e400184f60002022cb630ed1000602280010a260f943dd873f0e760e442a58119023e03ec0cf8154823f046402280010a260f9439d873f072216142a587b300121eec8c08459035617c426a811f09620bac2a8816110c601fc02788591c85058602280010e7e144c1c883e50e76161426a84b10aa2063a08cc04500021eec8c088b081f71b5411a86b280ff015403f40c985220d7c104404785ce048201cc23711c203240234001808a017c00083b700723e0c8558f23023241e40bd8395002e42741788df7230239bc7e2825901f6429208cc045023239bc0278003100e1f940d390a48233004c3bc90a48073000402283b700be00e40bd8395002e0bc48c0816102322314717411985ce011400b918102f606240b4804f0e3a1c4c38b870f0f4a1cbc39e875715c2046478d8fbd08821d1413190e282d3399c71c821902d106264628d9282c33c2c7b190411ca240f46ee8fa7207e013c07dc349088218ec389870f109a18943978757059500e60228001076e0c0401c816101f60c9c1058447027a06247ba8e2f009e22747be418985ce06241528343039a10fc4fd8b310262))))) (q (q (q (ReplayFast.packedGroup 6 0xef4021842905ae133473686c513ed049e027913700621ebc0978f7d052a017c43a86d322420b74093817103360242097c04f0da6083c26e41279e3a06ac6f84031877200c48c0410f852a0034118876f035218e41fa816d02f902d683983011be100be006802f01d622c2017c02f001a0a5447080b51161032622d85c480fb06e40b7402f801a000443a81a10c7200bc03e40b580be002c14a811b10ea000401780b5019102be06890168103223c340403d88b61f4a006c03d001a02044a680af028a41bc28e824e815f00f40408295202200e4104820f001a2534002906f211e423428e81cb2116170c33d4081807a02bc040907d112a06b2040c03d02220a54006800700120014040863d0da6083c2ab871f222e013c0f28e6504c61dbc130825122e61f42040c005001a039c14a84050236068426183950ede1bb419981bd021209440d2808102e502be84a803d90ea02bc006862b021e1fd4806907b007a1b4c10782950c56002483a832f20f1043e14a811b0da602bc006862b021e1ebc83d907311e239843b781b305760a340b381a4821f043c01c80af001a18ac09380e70da6083c14a811b025e1014376876f06360942093c0d1204102f605e9078815f043c0068009015e147414a86d3049e182415d82b5034a059c130412181a240d2087c00d0c5604848369075024e18740874121801a001c1cd81c32112156c206829500120014073812110ea1b4c10682610662059c22b82f4841b083c18d41218242420a0e1c00d0386241c20a41c3801a070c119855b000e18a422d8234838700342ee8780835b230c847417180be0a5434285991056070c44441118222408a0b4ce6120ea41cc2e1907082af41b46f58e6311fe41fa093d07b0f223dd2087d07b0f1e41e2064c0c903720242084c5970699032610684c306f60242021c04306761bea048c05d122602ec2cc820880871ebc376856b0b7606ca006c00d01220424021810f211e043c0649016821f001406880c900aa423444e906e81930a54002803900be0324304890700aa0a54104820f00be09243c3860d0ef6445c0f2826304c20cb41b981570986066c3c186cc82130244006803902d2042480b90ad1e3e37cc850908f1efe42642e788f10835042600681690c720a5401c819b0122083416e80d1021e3de478c8ded026204243b28222821f03440b4800d052a00e4104820f021e3c6c6d68f1d0b860c5c438410f801a05a431c805f052a082401c8287056a09840ad819b0122002c08783eb01a20a5401c8209050e116415d82b5041a0b7410781270ab605c4150809882e305c42f988630ece013c08481311b2505c67be8f7b0b8638ba093cf85024e37e20b4c00d00be002c048810f0e760a5401c81a9077a1dbc2b380190b12161c0d6410f852a046c1068405016b0bfc19982308123017c00682950072082410780b50c3a043c002822f211e02440684043801a00e489b8042821f017c1988168801b00344584091a12a424c483832e801b0034847800d1e320034123816b0736024411b86d3041e3de483e908b211a116c2e385c31bda24ec732400d848e05ac0b8810f1e6e3d2c77784f70ab6303c45b8811009e439c7149137001a3cac7a28ae91b6d043e0b8824702d60c1404882370c7221d40cd82dd21063dfc2ad810e82e3091c0b88f251e2e1e44774439b8222104a182d0ad02e305c4458412190ea0b74090908682e30344123816b060a156c04886d3041e08dc1cd879120fe42042e183a302e10e6e7be8f7b1eee0aa42e18f75226e38ba11bc6d300be0a540d486ed046e0ef43b788bf0742159a182c2472112162c7c24091848e0a5404881a0848f017c14a87ab0372165c05d849108d6175c2d985b9033e035404e4121824213d427c8f76835704c41cd885282e341b489b8e6281231bb4106811b11c202441ca82470b2e0d340d5409180ba06e4048830502e1106e83a91371cd5051e0a386da8827034481240e181c2184a110c57f04410fae3d7863d041a208430482bb017d0f2e2f386a90826151a1d5c4cd03cd0e862f0859701ca02fa1cac88312250d96167866c821f13dc087417182f214b40b8430586ca159c2eb809c812317542ef85210121050e21b8142838717640e142bf81d20afa139c011074d034600e80d10002403a118c2950ede1ef414681bd023606ca091c0550dc1034606888b08087017c1278a170086048a068c0d100720e32068c38d20223c1c80e830501a2403425f8795202903460a282311ffe404480a88f11c9644dc139861f01a2406a118d0110396392c4789014816b1b4c05a8231023d09ce00a8981063d072e00a83b1104a0a540978609063e18541468273190a072a1c6c01d201d0e161c787930b7616a21a6c5b30acd067e030819f02f1049e0988126863f0f341c2838f0e76222a182d011203a15d475442bd8ab61aea11fc23f04bd049e08487670be5041e26b8809131a0c1200ec01d202d00be0308107037200bc037401d803a044409380eb08b6001402a88d9057a0154431888d0ac20fa41f78ddb0a8a40ba15ec05508b6218c2b0834c824f049c00e8111063e0af21a6d0330e4a402a15ecead055204a62f985510fde05f45114127803a116c80a843d093a43843c68e4a81b715842fe402f8f5606e409485b3034a036c235401d805e) (ReplayFast.packedGroup 6 0x50c59a406380c60f840bf845f05aa083c1a582fe80c7018c0bec8c51c3d050e00083470651024e1f0817f09c1018e049801300c60c140a1818f03960e8c25f90bd049e3b840be805306d5072e85d824f0e3e014c76e418f860a063c83b4143860a024c13b806303960ecc18383a302850c1e86089750d1e380405890be8397016c13b8013212241dc22f87e9039605fc107881d21620b5485482810ab60d5422d81fd012e1e9421b8804860b018c18284c90cee0da48464305831e018c83784c1054641ea0c7c34d0125050e23a8369216d028683680391bd1024e04988c51cd9024e46280631cca13040c7406b8e3e015402781a71c72399408a86b91c5d018e1a7800100c601ac84290811f720c14836406b80c60d3c0359077214642c40508fc280d70c5c1a7806300b609dc009806b07c205fc16a83550286025a035d07b20ea0d0c7db4063869e000403185690645018e075834f00c641dc85190a9061610f422d805308a23b144ab806a80c70c5c1a780eb002609dc031830700d602c4049406381d6018c000907320f641d41ca86c508b621ac19d895710e6139c2a18f75097211b409885650852179c2358a12872b066c75c434f862e0d3613b845f0396083c17f40dba0ea036c7db4317869a0c5c027830a869b000415cc34f093e0ae407585f321e20d344628e6b118619f215cc017056605ac76182b91c1d0dbe7358d930382399a1a7c8c51cc50d3673886571f8d0d1e00b83cb0806168219ec0ef21bd0cee0748b18811f015c04742afa10a41f484482af1e2d0cce6f688931bf10c8e8409085162e41b2035cdf11bea01ac6f4431f9cca39a418dc3a31cc10c5e70f8e6d1cd239845b28920828713240a14235802608d2182c43d00aa10ea17ec04f05f90bfe371881c85fb015471f42ef9192148c1b74187830e177c04e41bd837a02ea011c59d00460f3a11cc1b3043608e2078c6c501e10b5e1f483ac8573013c15c42d38542108215cc45b11f210dc43f42af8ab61b62150c5d70a7e15b449a429d802e0e9a147c23f092e0f52143c0610eed09c6029804f1c35093e077816a816b09c40fa82af04c1024e13b805b0336092421b843d012602d406a8ec084930c040cd82451bde255c75f424790763afa11bc053009e385a0d0c053034108d610d81f4809b1b7c5ab402d805a0132119cf7f09ee420a067c0cf083908c639d86eb1265083622f827704760942066c841109e443c86b80cc80df017c037420b802a0c7a022c3b30089082600084de8397005c3ac407d81ce01f20e3c5e705a5070e2f0820a81bf037c04d4153801a4012044c1df0111006600c809a805f00bc04d400d801a026a028c11300a102660a9809881a3034480341b589ae0e120d6c001071906ae2f984ff090106a60688f60825f13d42f9881909521fbc1ed842b0e3d02e62db81c68137026c00e808982263b2404d8089025e02e475c85f321e206a400287c31c1e255476141a991863b0a097c113013604bc75e8ec918b231741e88ec3109e210441b85f3221e435c400807109b205542ad833d0cde12a421683d709de14c2097c0b902263ae205cc089022604bc05c8ebc825f044c760809b011204bc00883d11d8617cc87880710b161f4c7438d311c1d04be08983891d2902e609788b08113026c0898d9d07a201c40d588b1035203ac0898ec301360f440388089035a02e406281a6835b3b047648ec50be61b143f790f107ae1f4c1f48e0f07920efc16b84fb164106a6089809b07a201c46ce81a9035700ec75c41a982263af4761809b07a201c44588ec90ab61e4474380e7104a069c43141a1809e38420cdc05308ba0d1a0c1c6a50cce16ec2ac417da18a156c860416988ce02e20a2c30105fa0fbc6d1404d9d36013470a409b828a026c209414581360004808901d0ab61aec754409b8136044c75d412f81d60eea093c7d3174a218203cc50300f1043e45a88fc813700040898ec91d7a026c75c81551cf9026e08980011d7a3b2404d8a1714ca1c142738459034e0bba04dc1130072367476480011d7a3afc10e809b002a3b0428c8ec28137044c76480011d7a156c0d386e08097012c04d40c5802a0e9a04dc0c5032502466f6862b1bd101460688eae80870344784402d8096014200cc00d003203ac0028055005a00bc074800700121ebc24f829510ea1b4c31e8685041e0d7c0d980c30086024446b8279049a09841a4871d0e260d44325834f100e1e64397809f012e0a3c21b889705723c92048c0551ce2036c735404380aa17ec06d8f8480631cdc2f9402d803a018c006801901d203ac01787af009e1c743cc82950da605c410788e1036a00b484b90a120e60c8c2d14019801a00bc0188043012200647be816b1cd2428422d837f00aa043c7df4019805e1b4c107800d0062049c21e812f0032438404d8f1f1be60fc42e6409b801a10f40b5802f0136116c1bf845100aa043c32e401982d60a5473580190b46006c470883a825f10f47bf8e2f08b643842288dbe824f00340b5802f006241d47ba8e6108b6060c087829c8123010c027800d01221c2c8394091809e0074031800d052a05ac3698019041e23840da871b02d1010e00e800d005e00c43d78001226e049c7178e6b1ce20a5402f86d308b618f48908e691c3e20cc6c981710262171c0488e670706)) (q (ReplayFast.packedGroup 6 0x236a0a0c04f026904860ef855706220aa41a484bb0aa22ecc002407b88b6210486b855b054614ec25d8437150e0f5a00fc1df005e4104822807b007237748238001207615d475a805f0ab6077c81f8223221e303c2738121206e285c81e8577003e04ee140832e8243000481d81551e1501ee0ef802f208240e403d8f6303be00bc36e904480f7077c017903f03be00bc820903908b6077c0179045208e088c2f98841032e1fdc87887c90af20a0446187d31d6a0f4c7d38e51122204542a8888500f610e2083c7ef15ea1f5207ec04f09b9038e013812081b722b474040d98cbe2dda03cc0791231034e2d881d30a4e071c24640b5858e03c2034c6c90a2e0afc49f893903722f52031d0730c564232016c02d0e3d01067dd862b1f6d009e01380631e3a010478a843d016a004c069800100721de478c8dad1cfa0d0402987c9101a3bdc41a8749109612ec69883e91e36205c77480691e45034e0138f15087a3c5c3478f1b04ee3c7c058845b08a236b2020c027016a010406980391b5a03640bd8f1a81b3000478c8017043203642a089651cfa18fc86f40d38082009c78b80d31e323c7c3c78f2481a7005c031849f074e135c35f86c7079a015427f88a6808302d401380631e46010406981071cfa036602980011e32005c4498f24808302d40138f1d00c63c5c1f0845f1e3e3c94167820f01c63c6c02083fb1e32234c1f98e7d01b236b205ac17d004f02d4013800100c603f400980db164e0e4c1f0813b0616014c02a8141049e3b0476482971d7905067db820d1d7104ee06988910cc6249a07ec027016a00040bd80fc820f1cec08340f7802609dc02d83e108be0b3c59a82bb0af902d601380f7002600e403181fb0e3e012413b83e108be0b3c59a8397057602d419a917322c5041e10f820a81ef009c07b80010e3e015402781a71cca39a471c831b002e045207bc0270072000407b81890276041c38f804f1c5e0504737413ba11608647328f792126013c29540f7800203dc07ec8c5063d03de000801701ee03f40838219118a39a4735871f0606069c1f4861502d5041e733909711e2427a07ec8c51cc903de6c9804f0665038e06d86a5072e038c1f080ab1039038e1bc84e281570b644a240418026010440484d711a20d5c1b282770156117a06dc013164e086c11a81f90476172a02bc0d500ae053487b40c7941a031a020c01300820292055c3a709ae03ac1e680e30af9010606a80570026072c8c082b90482010440484d706ae0d940f5857c814b0e9c40484d7125603ac22482d30799009e0c7801300c6009c052827707c2117c167820f01b202aa052c0272112063c00980631bd609dc1f0817f08be42041679083041e02ac0f8881d014a41f42ad83a320da15047dc820d04a2045483f8b330fa23ddc09d863b02ca04c450c40a5831e004c13b806308be083c05583e1059e37ac06d80a48157420c75d807100a630ac14280ab0f4a030c87880f70e21036e22f820f02fe016c13b8013067608347bb8fb90afa0154061870f0e62225a052c06307c20b3c22f817f00b609dc00981fb04960aec186857c804f063c009806304ee0f840bf845f059e083c01380b10472036403880fd014a02c4083805301b61f243d28c2b03c6423a083ceb91d7a3afc7608ec3047a0d1416a8e9481fb018c1f082cf01b205fc11c82770162117c107801301fa02960838053014a160c1429098820f3afc2f48ec081fb041c03140dba0e641d4208907081b320540bf827704a20baa013c18f02be009c031818f02fe0f84167845f02be08ec0d980fd0026036403880db00a6000c38987f1100e131c13e907481b73ae475e8ec91d860b2c3e081990f223a547638e8703860bdc28540d988be083c1f082cf02fe016c13b8013041a07c42be881d0186036432586490492036c02a8fbb1f823f1c3c789451f89036e0c983e90c1e198c1e680da849337a46f98dc5047a37b20afc18f00b6018c00983e103f6117c59a80b505761b5c167827722e615f207ec18f00c60f8416781fb01fa057c013c02700e209241f885f712361f9c2f18ec0849337c46f98d9d087a014c47c402780c6117c10783e1059e05fc02d8277002608342be80c304920fc401381930e5e01543ee87cb1f7d09266f88df31b8a10f402a88f882bf117c1f0805b04ee004c59a82bb0e2215f421b80eb049103f6031845f041e0f84167817f04ee004c0fd815f047606cc07e8107820e127c02980551d721d3c1d34107814a041c16ac281050d03f603183e1059e05fc106833b020e01547db8fc11ea23f1c0da845b01fa3f12083c003020e036e06d907a82bf117c10783e1059e016c13b8013166a0aec05a86d70afa057c1d3907320ea37a4838845507f50ae619d882c8083004c19d918101aa1ba41e1804083c7224c856418f831e078c731906d2112420415c829720f90ae621f804f11761c2c0758fb884bf0a041c8825e8253116c094853a83c7063c15c81e30636013c478885520f5078e83981e31cd10ae60c788c51cd239845b282ff1c720b5400782b885ff015445d8e7085ab399433d88992302069a15cc9751b25041e40387f1002e041c031423d88b617ac3ff880321ae443c1eb89a90df1072e11e8b1e831f231415c801700d6398a049c05b0026024a0a1c27708be034c3f486491706) (q (ReplayFast.packedGroup 6 0x420c33f9086810b07ec047807d09ae03a425a85050a2222bc4689121004e00fc000854d03a6034c20783c7092a18bc3fe86ad04860ad41cf808511d219b203ec4d701d212d428880c5115e00fc468812b0316026c2ac88f706b601f414d408f80e6009c458408b9eee37ac84382e70b2100de039803f11a2135c0008631056e001c4048037126a23b407180a50ba20c940ca8085838a23dc14d4037856e00fc31880071012124c46884d7000204ac1d2853f06ba16a401b819508420d44047829a80e700fc26b800101d615341d388af096a16c429385e70a7e13c201fc4d7007e03ac0c18001053a0e34139854d013e1b244688085071619b4168848310260e4c1cf834b049a02e413086d3050201ca042c4d7007e03ac0c18001053a0e345d9809f0d922344437855911ee0e4c1ad80b904c20a0414a8073803e0004139829d071a01cc0428c6303fa15dc6f7408584e61e9404281071be502163d28001053a0e3426b84b509ce0774083909880e7022c231403f89ae256401f84eb0f26143c0da809a807f135c0338959056e000403984e70a1e041404d86670d0e04e421b8493084200fc43a80850fc20012042c4d70002009c0be9038807f000403382b712b201cc2878139092610841e0843709ae041404d866d07160fa436488d1010a05a41688027007e05142c086071f5505a61a9834b053504e626b800111f6180c2f6409b856e00dc3ec88fa806f00dc2ca82b080e7256415b84d70d9200043ea893515ae001c4768c8101c6075c05285d10b6a021403985a911ee2452039c38b0cda1a5409c82fb06f20b641c9881d05a1019e04d8067053a000400c908880cf026c03984d70002001c0a4880900ce058c00c801f204d058e24988cb055a1082033c4d7029203ac033409b80e6000482b84d70136001c00a88af096a397c2a884e7009e21e4834409b80e6000482b83a701d63ed402a816920d1021604d8163045621ec04240738002422401384d700e600541868809079a001421b83e90626139c49a855102f5038e0758175095d01ce2ab818901c6063c6ca80731c09063e88b8e7111e6429a0c4c27301d6129402a8fc682fb24dc0be800512da1bd20bec0550a12000c1f4880702922c54219417b80aa1c620b6c0550e05050e1f788a0822b063408a88c51cb9045608a801f2011045608a8fb3028605b482a411582864154833801320d604548c0905c822b1e4408a8f70828700e400f900902f63974009833d028641320bdc04f00024174370855b20d505b60b6905d0c32419a0b6d06b000241541a1906682b7156c4a54151886e0b5a05cc177017205ba0a2c45d08c2414a0a0c01f00390486090801d803a400a09fc43d20b104d621a82db1249047e6cf81c11d9903762d28bb0816b130405a40ab80023b7c76c8ecf018a3864039c04f02d1019e2ef82a0807f00fc00380271d6a21ec0e4403f804e3ad406e80670de6058c115800f059a002c0558073007d019e033829d0002047c7658ed71b420fdc3788ed8823f0a74033814507123a5a033c001004e3ad4033829d1d723aec6ce82a700e2114206ec29d00020e2474b8e9901ba0c9c74e40dd804e3ad45a0822d036e0374167811e82370fc401d8923084e1c7a085c21305be194a02cc0590e4d03f6000810b001903e6009887b04aa08d206fc22b0392003c0fb80df06320a5410240d7803e0e32042c085007d02ae01f828b027e0fb204fc0eb0189026638f80531d9101d603a84030002430c1f283e30e0a139c22c81cd1ced01d603a80e312c21c14738407580ea100c28e8e030be643c43e48da707c644dc22c87d31b29022e10b82151bf902260458f6d01123dca045cf651ece3db40008f6907463b9a044cf6701123dac00f8f5b002e022c25d880f0dea10dc1f48f6f10921c8442383ac81173d9c00082a31ed1022628e80011ed2022489b8e2d009e25247b9408980023da47428f6f0aea3dca00fc1df003e022c006801901120004369820f2102026407e8e628133077c00680010032022430e86d3041e1ebc14a80f901323c5c6f59085026e317c3cc8363021e1f8c02a907f064607647dc4099801a187414a87af01f2046c43a805f01320bd43048279062a09840a880ab013d0266369805f052a187406b835f056a0a340d280bf01d605b40df815b096e134404c40f98f86235a045d03f026a3944027904101f240dc0458001207609a446e903d1292411a09ac0f9206e022c01c8ddd002a0ec481f81350282410a0a6c4371149050681e810f058e3c2a09ac0f9206e007c04580391bba000481d904103be0bb481e9047054605344d040f9811640fc000903b1e1612fc3ca90468117410400f81df207204840458135207603e4728804f09b2411a07cc1df026a40ec00a90470aea03e40b58eb4826b116c09a81411ca104d681f8ddd026a07640b2c3891f4d04d681e85770d85022e0909041207240fc045903b026a394422088ef208d04d68209039024240fc045903b08b6016c2f985a721e23d8c2f584871f4d03e63c8838901f1022e0b29043026a3944134808b208d04d602d845b02f63ad4029813482f724dc89082a51f4d0596008827309ae20240758149086e3e9c1f488a2824340dc81c8121207640fc17290468243410481c8121207d057e1768209142e13f4532414d843a) (ReplayFast.packedGroup 6 0xe400c849f005603fc076821712ca17d40fd81b1000e00242d785f31092118c38f82dd0e6e43f414081e504c62404130816700d6014c02e891311be10041ee813d020101ae00391730056002404b91630896030c0358df7112e3c8a035c5070f4d011e10a853880330e2400c802700de011a01bd0d70e66215c1ec4019808e01ac07580191f4e411c1a1904080330064156804700e6022400c80eb011e00dc7e282a5215500de01584ff10d600da044c0070032094c044871e80e71c7c003801904a601cc044c0550d9d01ce02a804701d618147db406b81d6000403940478112011c81d804b804e4042023c04720fa3c64077804a808f00ac07f80ed012602548088f190056012c84a908f008e424c003800903b6116c84580a31bda1db41408285013e3af40b380bb01aa01aa04fc04b07660024130826300c6051c1c09090812b024c0a980891e1a012c1d983d10241024e044802720750226015800d011e022404984ff2125024e00682ad011237b4003825307be422a044c08920f9023e0038253001206dc05f81f503f215cc0478393059e0d2c130820304d6096424d86d0811f06dc0ac408981f6008e006802b01fe008a042c027035901ce1c48fb880df03ac002405789961c1a025c04b20dd013631d82170c4e180429b869e8097077c006903b00560024025908b042e16bc231884905ba0b9c14090fd0e42424c0f28263211a423c130863b1211012e0ef800d2076425401580090a3a41f4847822310921fe487e804d21260a446f68215149616442318c5f04c60b74140909100832514130402d8a3a00ac07f80070d4a126c177869080570104016805701d2012c0158027022100ae016802b00ae03a481d404b80ae039c0ef88b080830104013805701ce22c2020c02d00560212016c0410832012c015802d008201bc01c8057000e0ec407380e9000a3bd42f988190fb61b6407b811480df012c015800700ae039c0b6804101d21f6c349405d804e014475f8e0f06da3b02025c027005a015c073822e8083015c016804101d218ac01380e7000a1fd40914041805601ca016c389005a015c0138040805b00b4015805701ce001c3158fa90dca116c1db8fb48083039c002402d805a015c073802b01363eaa016c62b083241b2015c04100ae03a400682ad005a022407e802b07d2083c037805d011e1064074800d0056083c07e83e9000e094c02580b3211d012e76d8e73009637fa047c05d01d200341568df11d82012c734408981121fec0208419005b022402b80e71f7219cc020805701ce03a4006800704a600ac047806f00ba0324016408f9ff602cc7f8405d81d20034156805d012501be074800d055a0a5443a8829023a089c03783e106962072044c38900ae03a400682ad00ae039c074800d018a010400380891b92102c6e7408980ae039c074800d018a001c12980890d6a234c7f68e9d0f1e187404a408980ae039c074800d018a027c02b80e701d2003406280410b92023c46980890c3a3a8204fc3f30082001c22d809f07ae156c3f587ed1002443c063842c818b001c1298ff1055a3fec0e08dd2813f0704020805701d200340038253054a1ad204ac05701d20034003825301ce1cd40e08dd08113015c07380070a823fe2020c05701ce03a41c4804080bb046407c405780ae3dd43158689014a015402e801906163d8a02ec0571eea18ac3448055014a001c0138f631efa094c21e8f7f02863dea02bc05707123d4202bc0eb1ef2015c7c8805d00ae02247c7405780ae3dfa044c45b000e0eda02bc05700ba116c07580070be60edc3f78f8d07520f5c7c983e90796027a02bc05d08b60f4400381c10be60d1408983b721e20a0401e8e331b82015c747405d9eee03140138089004700ac00080ed00460dcc1988226804700e4015800101da01740658229000e034c2ea81c304ae0f9c04a81730322008a069c0cb005608a407e83ff0802001c0e980d302e6038c13a82770045038e003800903f209842628813052603e2069c5c10b7a0f9a065c0fd07fe10040038c810269017611481b7000e002414a806d044e094402e8277020501b613a806c8193001c06440c583523e140038f77076203140448f7d014a3dec10b884f221e05847bf40c9909e0edc8878644818b07ec00f81a8816703f4059802a817f09d40ac40a59ef200047bb403180620ce204fc0cb0b41026e0138004811f001c4734085800240ea03ed03b00e718ac81b405d80ba0a640de4067800210f40338eb5114a3c42033c0271e1a18ac58c88c51c3900fe19b8610806f06ac6f9401d89ae0004033801d02961f5449a8ad701d203ac2c4801f05420e340b18357006e05d4333860d08bd007603e8067007e135c0008073003a17542ec85b1078a007c1c6835708a60dd422f40738a7e141403982b6803b00fc03e808500ce23440008527020a074c0749121091622bc14e8175051e00bc00e8eb51072051472a9051024e3782042c0010bbe245c2ed407d80ce00fc26b8001101e00bc0a04067804e07ec01f806711a2135c000838d011e03a489088af096a0314273851100fa021415b856d0136027c1f4840f0b2e0e2c33683d905a21fac3f8839f02d21cac89a80e5017e0a040fe82151bee03246f9409f811e03a426b84b50a22139c0628001007e019c04d86670d2e)))) (q (q (ReplayFast.packedGroup 6 0x1f40898e7c8027000478a82f11e2d00460008f17001a02ec78a400f89ce21aa006cf1f0006003c008800d004e010c00e80170006085400e80271092007c87e83aa801f0034009800f003601cc0c08437106e2004396869d0032381a007c003004e003c02140179b76005c6c7400f80e600740018021001e365a010c841219a212487e8215185611ba00fc84921fa000c00f8dbb11e63d2200fc84921fa00740018017042a23cc23481e6802f36e44598db48027000c00580270086389c42490fd0026017c0498db311e63cfa009c00b0be6389c0108e82801b00040058015001a004c1598f3280270034009814d0301004e001800d050a009c0218015132e003e00082b31b6100360478e7c8017000c0138043042e118c42490fd03ca0a7c0f3833f04c616bc18487210d6e0a041b387310be61c740248261009e1f24006841d00160a22006c1d1039e312c0128bed00fa3072005c33f0612000c0138043042e212439086b705ba1f1420e87ad0f6a09b431d86010d2e22a43aa80ff05920374174400783460ddc1c3806a80071c7c0018007001a000406b4007809201640018049001607240038359052a01cc5a080170da607b40f7826110ea0dc40b8822705f20d4424c800f0002013c03f82fd01b204b2007c157118a0dba005c007000608a40bf86d306b1001e00181b70092001c116845f001609d412e800f03660a4c103837b01a1003e01f83370a6a06ba005c003000e08b436981b7009207cc00580ad0dfe1d4427982d9063206cc0a7835500ce02e402e81bb08fe1e740708bc90bc2179c041856680170a4c143400780060124156800f0026001c0058017009e014c11b81a11c3207fc6c64013836e0a54022842504a1003e001800f005a07b4369400f800609dc06f8263009e014c11b82711c3236340e0885f1c2610f40598e108007007c38f804f0062000c0158013001e394c72c89751b2100c60b28061018500ae039818c8033013c18e4003803e40e40ef80030032005c0398eb500a6198401540038062034c72b804f20b6039c00b80731d6a000c23088070fa64162073c03101a6395c0279037027e000c403843108b20f8c1f486f120b1034e02d80598026002a018c001207200040a080590062018402f8fb11d6a1f7c43440318062016482580c3802e002a02cc0590103013c064405988b600c42f980c70fde43c475a886b07ae139c1f4806b0aa210b421b8bd301a6394a018c03100b2030c05d80c71d6a02046f140c390d60aa4058c4e70aa201aa02cce5b04ee418c21e8975018637940589060800f001c02c40b9800e02e2072c007064d02ae00380aa81b7001c06d4079800e01e2071c00702490356003812881a7001c58c40d1800e0bca066c007048d032e00385428193001c1bf40c7800e066a062c007030501de00380768187001c12240bf800e067a05ec007104502ee0038300813f001c41f4097800e11ea04ac00710e5024e00391208123001c327408f800e44da045c00712310226003815c8107001c2364081800e255a03ec00721c101ce003816a80df001c25a406d800e12da035c0070971019e003816e80c7001c0bc405d800e05da01fc229007d00c600387408057001c015904f00ba000482b88c51cbe00c40cd8eb480bb00ac82f8f130f6e413a018c00721c200c46f3405180021022022c06100d900d6003893a805f00bc041403185e241a2005c007001500b6003917e8057008c4628e5e8047001c1cc4019a06e006406880071632008c70e8045030a397a011c04f087e008c25f83a302b64192011c0671e1d006675a802300a6000c40d8807005610fc3a58018805738743c28e5e8047001c02d872700a1006646090688013009c1c64007803218ac24f802b0046018c003807d201a41ec004906d0be61cdc40c80a1181e0b8410a859107d21bba004c5f30056006427b862b000e1c0483d40078012008c00c802b000e0ec4037802b000e00640668035005603fc0048007076200c400c849f1bd6420478b9089042a02d404580a7210a0b7401640358012001c1d88063071900c600480070762006451e84bb00d60a8c8444009801200c401a803920fd00d600480190c56017483840318012006431590710056001c01a80090032008c81e862b20e23c6c0319013008e00ac6f787a3213a18541f4803080c700ac00c8023004e002481e8007093e01f41d880cd2071008e00480190c56127c0158007001a094c8388023006b033483f4023803218ac0048007093e0034129802320e1002600c849f0056001c03180350012003404780732106421c840884909f21c844238797097605240a883ce80e7006402e8062801300d40318009003200ac037c5dd207100d6004806f006a007e00f8ffe806b00240378f0b006a3774015806300121c7c2f9804f0e6e1d6c72882770e8901be03180238032127c011406380120064315849f005601f400682ad011e41d4048907900c617cc27c87ef113641b441782dd017a0202035c02b0bba006202ec5dd005500260158019001213dc315805d0cd241ea02ec02b00321774004c019093e00ac31580ff000e0024844906d054621242f984bb0e42211c40c8149079e0abc60783e9086e08cc2ff90808013009c0578019093e18ac10b800920f617cc40c82e120ea236c0314009804e) (ReplayFast.packedGroup 6 0x740079075000200d405d8df2801f008400e80030002001c021845b001e3dd405180811b7e01f4717400f8042000400980810006009c1c480050372007400080950036003a009c003004e0e2400281b90002116c010804303b6028c040803f0cb6004c01a800f801e01da009c003004e004a010c003004e0e2400280110002001c0218f812152116c015907701460204010402b80be000c00080270126023c0348013801e00ba008c003004e0104021802b0112010c0158045002613240084013808600ac02283b30c9a0c4400980351be100ae01680610086000400380031092011406390fd005600dc04980691b3900b60308043000600040038027005a210442490d721fa00dc04980450076023c01784e7144637ca022c84921fa000c10a8c5f001500ee42490fd0be643c442090d71b5a2ff46fc8c011bee367462f808d044a21f403282170b3e154c276847d07f900de7748c5f042a024c6df402d808600ae42490fd00063c540ea82151bd200d4730866520e500060018043000200ac83f82171e2e0754842801d20da00b401a80891cc500b601580010006010c83f82171e2e0754842801d20da37ac2a4839d109100ae0168001210e000c02190890056007483690830112155c731913500b600d46f58215113e0a04840832f0622154425d806c805700b4000908721020004842884f0fee000c84486c5005612ec03685510f16420a015d0852112009c015402d8006001c01380011eee4224840865b0d92421425d802b826e03c2003c0070002000c021802d05ba16bc83f802b014e083c013803b009204da016c0430056000c01685af004e155c1a48005000e00ec0008036805b00ac00180270aae0d24002884921fa001c01d8043000200b40f28217006f41fc02e8136805b000400380031a3a348416f82e300562104866872f0086078419f8463053e107484187291856420475d8269013e3c5c44b8485067100ae00180270aae0d24002884921fa213c3cf8007007619c402180010216079c0f48217042200ac16e82e32112348468e907f00ba420484282670d8a03c43e286590a661a82015c84921fa010c0f4800303ce08540038001210642041008269013e3aea003c0450086031c00383b301760224009802b005a0c3c73e807d1b5900b60108ec4805700b476040139cda00ac70f40078006031c0228043000e41dc75c90750192013c04a821503aa004a003c0030e3e013c00380270aae0d2400285f321e200ec063803708b621ac273806b00de154425d842d086e015c00d81810199015e0018007004e155c1a48005008a00ec0218059008e015a02cc003004e07647348e6d1ce2133407840379cd6076484c40078006009c2ab8349000a018442490fd1082433486b803b018e010c10b85af01ca318c0f282dd0502098c01b826107e6001c34a84e714463b0c83a80bd1be5011608988c5003a00ec0018043004e155c1a4800500b20b7402e8063042e03940228eb880c7033405d907080bb018400e86a5018a251434682210706018a02cc003008616bc0538591041e0162024c01d0002012202cc01d0076000402480cc80771c7c02780530086000c02c805d00ce41e48558e6f1d8e116c03e803b1bed019e17384ff009e014c2c8886b1cd63b0c03e8df280bb1c7c02780530086000c00090871d760b9c2c8809e80b3000c013871f009e014c0218001003a002c02c82e700ba04dc75d8655013d017602c805d0dba0b1c854405d80b20b9c36e8e6b1d8601f432a8df280b342bc7378ec703aa01f410a8df6809301e404580c5089e143c2818416808b3c5407f802703f60004730809500fa04c422a826f0362032c4f24043810a000a020c525000900860108df4807f399c01a8dee807b0a1413f80b104f500c6000908e805b01f46f8402b9cc20c3c734402180fa39b200fd091211a0c3c83740198c861a0c273825b143e12a2005c00d1e32005c0058003004e010c78f801f0042213c887802b1e2a006478d402b8006002c00b8f1f004e010c00f80211e2e1e3c03d8f2e8043007c0018f431e9a3cc403a83a91e75007e7928f230006301c400855b0f9e1f1c427910f1092439c3c7801f0042388c71389891b1d008602d809100fa36c46da843d10620d8200fc003042a118c140832f00b6387a00bcf1f1e4a005c00f807b1e4a007c2ad801708b6003441b884110d6200486b84ef09d20a8c21683d7076a11f42bd8c93191e00ac8ac4017801a3c6400180270086005c792884921fa1934006800b1e360084015870d1b62085409b81e680430034010802b8c9a12f41b48f1480430aac7924017802e007e0068f18802f3c94005855b106e213c400910f0f8e005c7998f411d0601cc79f82e1095223c42738e270d9a122400a807d0d4e108a00bcf250ab6000c41b88010f8e2104866884921fa009c02180170e1a0aac79c8e811b62017c10a8a4b0b2207f413182dd0502010200cc40305c1005e7928003109e443c42490fd004e010c00b8f271e5a26246d7863700a1005e424884721ce005c79c837d1e69005e792800d109e443c2ad82a30952139c29784068023387c01a8dac801b004400680030002009c02180171e4e00042f980891c461f2406d4017906e2004008800d002e3cac0638e7f012e00f4794401780223c7c6d689551c3e)) (q (ReplayFast.packedGroup 5 0x1400d800f1bda085400a82ed2116423401885c30046399200ac0010036001401c8ded008a4242002c0030072005400d8047000a026415e866105463afc7618ec1034e12ec46d8bba802b00140078003004e057a002c8c5001e006c0018039004e001401986eb027a01cc00a800b046207ec6c98e711c5e08542ad81310bf239b417684db0362399c4f480f5021d003e00b800f004201cc00a80b680430c84007c001002e003c00fcfbb00c2024c0008003004e40446f680231cca2584846400f801e04bc004400f8006006c00b8027000a17cc40c806100721f2400f8df91b3a303c060807309ce36fc00a800e803f000c41b913f0be620642ab9117108243342c884a5113e292c027828104c60984196801f1d92023c738401f981e156c2aa4017802e0004003906e802f005c00f80070006009c806907b0ab6017c83990750aae23c489a8095042a04ec44f401f800e41e200bc017000e044c2ad8ed4803b001c75c88d320f5005e00380170012209c76988d32171005e00386bb1d71003604d8002800f000400680171bf2001c6f640178002002c3b180010072007400b8ebd08f2423200bc01700110076000800b0072002403e87b712aa399200dc003004e02ba00bc8c50026005c01a8e0e802f231446980351ce1004e6fc88d31b39003600680010236004c00b80a5003a00240018215003616442ab870705ba44d4160908d006219dc61584bb1d7a101c335832b01c500760008003004e001484a89510002015408b40178ad2005c00080130006164442482e7108e424c054908d06fa422a00bc0010006004c1d9859105ce424c00f80168027000402580028023000405e808f047e17842ec83ae801f000404e88cf030d002600780130012000c0058011004e42242ad870d0546155c0998deb097644d42529085042a227c02a804f0e0e0a040028e63058219b43b7838f0b51004e0018009001e002c0088d1d1a424224841907f0ab6085c2ba855710ca1c1c75d8739226a03cc16182c500be024c6f585910c461294014802506ce0a0c02783f9019d002600480028023000483e400f800241f4836800d8f6e002a003c1550015000600080c70026008400680111d8a0074003802b1da2003c746402b80223b1400e800101920354435843d09ce06840458035023d004e00681130025008600680010006008476090a1214e00f48524021801a0004420884f0be6031c86b85790fee43c47648ec31d8e288c05883d2802700440008ec5002602ac05d80351b49004e00880431d8a386404480aa801f1b2425d83110085003600680430042007400790750026022473540138042) (q (ReplayFast.packedGroup 3 0xc00280071f6e003c83a886b0eda139c12f40118006003c00d8005000e3edc019800920e221042f985af21ae206416e8018801b0014003907b0ab63ae400e80530dc20022005c0050036001c83b907b20e602d478a40058002007c0068001000a002c009808f0021004e002800900c2024c001801b0aae445c38f800f0d7200dc0278f851efe36fc7c08e2f0546070425d83851ef5002e0028009001601c42d380868017018407f84870016001400480130036000c10a800f0ce2155c2f985910e0e118c88b87c906120d9c1628a4b18b2317476082e904ca0672008c1b9002204242cb80be800b000400180270072) (ReplayFast.packedGroup 2 0xe240008007000a41bc0018007000a00347ba801b1e2a002c3268d151a32003c33880110012028410a810d20e641d4383846306ce0b7c42082c1058a0a0c3e2873300a2457c02690708023001c002800d0d723dd2006c005000e003c0058fb7001a00cc00480110d4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34305 : (runProg 6 (evenMask 217) (s34305,get4 s34305 0) p34305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h37 h50 h51 h57 h67 h74 h85 h89 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s34305 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3665,Z7491,(R u1 Z13 1)⟩,⟨(R (R Z962 u3 3) u51 51),Z5007,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1846,(R (R Z5987 u25 25) u89 89),Z1846,Z1846⟩,⟨(R (R Z2650 u50 50) u51 51),Z6866,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z287,Z3864,(R (R (R Z7700 u25 25) u89 89) u118 118),Z287⟩,⟨Z1148,Z5188,Z1148,Z1148⟩,⟨(R u48 Z2045 48),(R Z6180 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7044 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z518,Z4253,Z518,Z518⟩,⟨(R Z1410 u89 89),Z5501,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2217,Z6410,Z2217,Z2217⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7198 u74 74) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z689,Z4733,Z689,Z689⟩,⟨(R u96 Z1607 96),Z5785,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2362 48),(R Z6696 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3454,(R (R Z7350 u25 25) u89 89),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z160,Z3715,(R Z7527 u119 119),Z160⟩,⟨Z1010,Z5055,Z1010,Z1010⟩,⟨Z1869,(R Z6036 u74 74),Z1869,Z1869⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6907 u74 74),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z309,Z3886,(R (R (R (R Z7723 u25 25) u89 89) u118 118) u119 119),Z309⟩,⟨(R u32 Z1209 32),Z5266,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2084,(R (R Z6216 u74 74) u118 118),Z2084,Z2084⟩,⟨Z3077,(R Z7078 u119 119),Z3077,Z3077⟩⟩,⟨⟨Z554,Z4353,Z554,Z554⟩,⟨(R u96 Z1450 96),Z5630,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2236,(R (R Z6499 u25 25) u89 89),Z2236,Z2236⟩,⟨Z3327,(R (R (R Z7245 u25 25) u74 74) u89 89),Z3327,Z3327⟩⟩,⟨⟨Z737,Z4812,Z737,Z737⟩,⟨(R u96 Z1650 96),Z5826,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2403 48),Z6739,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3501,(R Z7407 u119 119),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3794,(R (R (R Z7584 u25 25) u89 89) u119 119),(R Z189 u67 67)⟩,⟨Z1031,Z5078,Z1031,Z1031⟩,⟨(R u37 Z1934 37),(R Z6088 u119 119),(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2865,Z6940,Z2865,Z2865⟩⟩,⟨⟨(R Z352 u67 67),Z4037,(R Z7824 u118 118),(R Z352 u67 67)⟩,⟨Z1307,Z5312,Z1307,Z1307⟩,⟨Z2146,Z6284,Z2146,Z2146⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R Z7123 u25 25) u89 89) u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z616,Z4505,Z616,Z616⟩,⟨(R u32 Z1531 32),Z5697,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2274 112),(R Z6552 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3380,(R Z7280 u74 74),Z3380,Z3380⟩⟩,⟨⟨Z768,Z4899,Z768,Z768⟩,⟨Z1751,Z5861,Z1751,Z1751⟩,⟨(R u112 Z2436 112),(R Z6778 u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3564,(R (R (R Z7440 u25 25) u89 89) u119 119),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3830,(R Z7619 u119 119),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5145,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R u37 Z1993 37),Z6130,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨Z2985,(R (R Z6982 u25 25) u89 89),Z2985,Z2985⟩⟩,⟨⟨Z403,Z4121,Z403,Z403⟩,⟨Z1369,Z5409,Z1369,Z1369⟩,⟨(R Z2186 u74 74),(R Z6348 u125 125),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3223,(R Z7164 u118 118),Z3223,Z3223⟩⟩,⟨⟨Z651,Z4629,Z651,Z651⟩,⟨(R u32 Z1573 32),Z5739,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u37 Z2315 37),(R Z6636 u118 118),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3424,(R Z7316 u119 119),Z3424,Z3424⟩⟩,⟨⟨Z894,Z4932,Z894,Z894⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z5934 u118 118),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2478 112),Z6809,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3637,(R Z7469 u118 118),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,Z7498,(R u65 Z28 65)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5016,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1852,Z6002,Z1852,Z1852⟩,⟨Z2672,Z6886,Z2672,Z2672⟩⟩,⟨⟨Z291,Z3870,(R (R (R Z7704 u25 25) u89 89) u125 125),Z291⟩,⟨(R Z1172 u21 21),Z5196,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2053,(R (R (R Z6190 u25 25) u74 74) u89 89),Z2053,Z2053⟩,⟨Z3044,Z7058,Z3044,Z3044⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4289,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),Z5508,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2224,Z6426,Z2224,Z2224⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7211 u74 74) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z695,Z4745,Z695,Z695⟩,⟨(R u32 Z1629 32),Z5805,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2376 112),(R Z6710 u125 125),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3462,(R Z7379 u119 119),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3760,(R Z7547 u118 118),(R (R Z165 u2 2) u3 3)⟩,⟨Z1017,Z5061,Z1017,Z1017⟩,⟨(R u37 Z1880 37),Z6046,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2795,(R (R Z6913 u74 74) u119 119),Z2795,Z2795⟩⟩,⟨⟨(R Z322 u3 3),Z3985,(R (R (R Z7727 u25 25) u89 89) u119 119),(R Z322 u3 3)⟩,⟨(R u32 Z1219 32),Z5280,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6228 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3086,(R (R Z7084 u25 25) u89 89),Z3086,Z3086⟩⟩,⟨⟨(R Z562 u67 67),Z4377,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1457 96),Z5652,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2243 48),(R (R Z6512 u25 25) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3335,(R (R Z7252 u74 74) u118 118),Z3335,Z3335⟩⟩,⟨⟨Z741,Z4848,Z741,Z741⟩,⟨(R u96 Z1654 96),Z5831,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2408 48),(R Z6748 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3510,Z7413,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z194,Z3813,Z7591,Z194⟩,⟨Z1039,Z5097,Z1039,Z1039⟩,⟨Z1963,(R Z6100 u125 125),Z1963,Z1963⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z6945 u125 125),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z357,Z4053,Z357,Z357⟩,⟨(R Z1330 u25 25),Z5362,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2156,Z6298,Z2156,Z2156⟩,⟨Z3167,(R (R (R Z7127 u25 25) u89 89) u125 125),Z3167,Z3167⟩⟩,⟨⟨Z621,Z4529,Z621,Z621⟩,⟨(R u32 Z1535 32),Z5706,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2281 112),(R Z6566 u125 125),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3388,(R (R (R Z7286 u74 74) u118 118) u125 125),Z3388,Z3388⟩⟩,⟨⟨Z777,Z4904,Z777,Z777⟩,⟨(R Z1760 u97 97),Z5865,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2461 48),Z6786,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3591,Z7444,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z263,Z3847,(R (R Z7629 u119 119) u125 125),Z263⟩,⟨Z1114,Z5157,Z1114,Z1114⟩,⟨Z2021,Z6144,Z2021,Z2021⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R (R Z6987 u25 25) u89 89) u118 118),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4149,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1383 u25 25),Z5416,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2191,(R (R Z6359 u25 25) u89 89),Z2191,Z2191⟩,⟨Z3228,(R (R (R Z7177 u25 25) u74 74) u89 89),Z3228,Z3228⟩⟩,⟨⟨Z658,Z4665,Z658,Z658⟩,⟨(R u32 Z1578 32),Z5744,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2343 u101 101),(R Z6656 u118 118),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3430,Z7325,Z3430,Z3430⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4945,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1818,Z5956,Z1818,Z1818⟩,⟨(R u112 Z2482 112),(R (R Z6829 u25 25) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3644,(R Z7473 u125 125),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3697,(R (R Z7515 u25 25) u89 89),(R u65 Z65 65)⟩,⟨Z990,Z5031,Z990,Z990⟩,⟨Z1857,(R Z6012 u118 118),Z1857,Z1857⟩,⟨(R (R Z2676 u114 114) u115 115),Z6891,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z295,Z3875,(R (R Z7715 u25 25) u89 89),Z295⟩,⟨Z1180,Z5211,Z1180,Z1180⟩,⟨(R u112 Z2065 112),(R Z6194 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3049 u115 115) u121 121),Z7068,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z539,Z4321,Z539,Z539⟩,⟨(R u32 Z1426 32),Z5558,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2228,Z6444,Z2228,Z2228⟩,⟨Z3318,(R (R Z7223 u74 74) u119 119),Z3318,Z3318⟩⟩,⟨⟨Z707,Z4757,Z707,Z707⟩,⟨(R u32 Z1642 32),Z5812,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),Z6718,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3488,(R (R Z7391 u118 118) u125 125),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z181,Z3764,(R (R Z7557 u118 118) u119 119),Z181⟩,⟨Z1022,Z5066,Z1022,Z1022⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R Z6060 u25 25) u89 89),(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6927 u118 118),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z334,Z4001,(R (R (R Z7731 u25 25) u89 89) u125 125),Z334⟩,⟨(R u96 Z1235 96),Z5293,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z6250 u25 25) u89 89),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3103,Z7093,Z3103,Z3103⟩⟩,⟨⟨Z567,Z4409,Z567,Z567⟩,⟨(R u85 Z1500 85),Z5679,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2253 48),(R (R Z6524 u25 25) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3351,(R (R Z7256 u74 74) u125 125),Z3351,Z3351⟩⟩,⟨⟨Z746,Z4863,Z746,Z746⟩,⟨(R u96 Z1658 96),Z5837,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2428 112),(R Z6755 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3527,(R Z7419 u119 119),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3820,(R Z7600 u118 118),(R u1 Z205 1)⟩,⟨(R u85 Z1071 85),Z5126,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨(R (R Z1973 u101 101) u118 118),Z6106,(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨Z2959,(R (R Z6960 u25 25) u89 89),Z2959,Z2959⟩⟩,⟨⟨Z378,Z4077,Z378,Z378⟩,⟨(R (R Z1354 u74 74) u89 89),Z5370,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2165,Z6310,Z2165,Z2165⟩,⟨Z3182,(R Z7133 u119 119),Z3182,Z3182⟩⟩,⟨⟨Z628,Z4581,Z628,Z628⟩,⟨(R u96 Z1549 96),Z5721,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,(R Z6582 u118 118),Z2295,Z2295⟩,⟨Z3395,(R (R Z7296 u25 25) u89 89),Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4911,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1765,Z5869,Z1765,Z1765⟩,⟨(R u48 Z2467 48),Z6791,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3616,(R Z7452 u125 125),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3855,(R (R Z7691 u25 25) u89 89),(R Z272 u2 2)⟩,⟨(R u85 Z1122 85),Z5173,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z2027 u101 101) u119 119),(R Z6156 u119 119),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z2999,(R (R (R Z6991 u25 25) u89 89) u125 125),Z2999,Z2999⟩⟩,⟨⟨Z472,Z4185,Z472,Z472⟩,⟨Z1395,Z5473,Z1395,Z1395⟩,⟨Z2201,Z6378,Z2201,Z2201⟩,⟨Z3236,(R (R Z7187 u74 74) u125 125),Z3236,Z3236⟩⟩,⟨⟨Z666,Z4689,Z666,Z666⟩,⟨(R u96 Z1599 96),Z5748,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2347 u101 101) u125 125),(R Z6670 u125 125),(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩,⟨Z3437,Z7329,Z3437,Z3437⟩⟩,⟨⟨Z926,Z4961,Z926,Z926⟩,⟨Z1822,(R Z5964 u74 74),Z1822,Z1822⟩,⟨(R u112 Z2487 112),(R (R (R Z6834 u25 25) u89 89) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3651,(R Z7478 u125 125),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3704,(R (R Z7519 u25 25) u89 89),(R Z87 u74 74)⟩,⟨Z999,Z5047,Z999,Z999⟩,⟨Z1865,Z6030,Z1865,Z1865⟩,⟨Z2748,(R Z6896 u118 118),Z2748,Z2748⟩⟩,⟨⟨Z299,Z3880,(R (R (R Z7719 u25 25) u89 89) u119 119),Z299⟩,⟨Z1191,Z5253,Z1191,Z1191⟩,⟨(R u112 Z2073 112),(R Z6206 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3054,Z7073,Z3054,Z3054⟩⟩,⟨⟨Z545,Z4337,Z545,Z545⟩,⟨(R u96 Z1440 96),Z5586,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2232,(R (R Z6495 u25 25) u89 89),Z2232,Z2232⟩,⟨Z3322,(R (R (R Z7241 u25 25) u74 74) u89 89),Z3322,Z3322⟩⟩,⟨⟨(R Z723 u74 74),Z4774,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1646 96),Z5816,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2390 112),Z6733,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3495,Z7402,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z185,Z3771,(R (R Z7579 u25 25) u89 89),Z185⟩,⟨Z1027,Z5070,Z1027,Z1027⟩,⟨(R u37 Z1927 37),Z6076,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨Z2840,(R (R Z6935 u25 25) u89 89),Z2840,Z2840⟩⟩,⟨⟨Z346,Z4021,(R Z7768 u125 125),Z346⟩,⟨(R u96 Z1242 96),Z5305,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2135 u97 97) u121 121),Z6268,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3115,(R (R Z7118 u25 25) u89 89),Z3115,Z3115⟩⟩,⟨⟨Z591,Z4433,Z591,Z591⟩,⟨(R u32 Z1520 32),Z5685,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2260 48),(R (R (R Z6532 u25 25) u89 89) u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3359,(R Z7262 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z761,Z4875,Z761,Z761⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5855,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2432 112),(R Z6761 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3536,(R (R Z7435 u25 25) u89 89),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3824,(R Z7613 u118 118),(R u65 Z225 65)⟩,⟨(R u85 Z1082 85),Z5138,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1977,(R (R Z6125 u25 25) u89 89),Z1977,Z1977⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6966 u118 118),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z383,Z4093,Z383,Z383⟩,⟨(R (R Z1358 u74 74) u89 89),Z5389,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2176,Z6328,Z2176,Z2176⟩,⟨(R Z3207 u125 125),(R Z7140 u118 118),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z645,Z4605,Z645,Z645⟩,⟨(R u96 Z1559 96),Z5731,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u37 Z2310 37),Z6592,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3417,(R Z7306 u125 125),Z3417,Z3417⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4921,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z5887 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z6799,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3620,(R Z7457 u119 119),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z282,Z3860,(R (R Z7695 u25 25) u89 89),Z282⟩,⟨(R u85 Z1129 85),Z5183,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2038 48),(R Z6170 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3018,(R Z7038 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4233,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1406,Z5493,Z1406,Z1406⟩,⟨Z2205,(R Z6398 u125 125),Z2205,Z2205⟩,⟨(R (R Z3261 u119 119) u125 125),(R Z7193 u74 74),(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨Z670,Z4713,Z670,Z670⟩,⟨(R u96 Z1603 96),Z5767,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2352 48),(R Z6684 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3447,(R (R Z7346 u25 25) u89 89),Z3447,Z3447⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4992,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1837,Z5974,Z1837,Z1837⟩,⟨Z2646,(R (R (R Z6838 u25 25) u89 89) u125 125),Z2646,Z2646⟩,⟨Z3658,(R Z7484 u119 119),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3666,Z7492,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z967,Z5012,Z967,Z967⟩,⟨Z1847,Z5990,Z1847,Z1847⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6877 u118 118) u125 125),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z288,Z3866,(R (R (R Z7701 u25 25) u89 89) u119 119),Z288⟩,⟨Z1155,Z5189,Z1155,Z1155⟩,⟨(R u48 Z2047 48),(R Z6182 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3031,(R Z7047 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z519,Z4269,Z519,Z519⟩,⟨Z1411,Z5503,Z1411,Z1411⟩,⟨Z2218,Z6412,Z2218,Z2218⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7200 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z690,Z4736,Z690,Z690⟩,⟨(R u96 Z1608 96),Z5788,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2363 48),(R (R Z6698 u119 119) u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3455,(R (R Z7351 u25 25) u89 89),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z161,Z3756,Z7532,Z161⟩,⟨Z1014,Z5056,Z1014,Z1014⟩,⟨Z1870,Z6038,Z1870,Z1870⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6908 u74 74),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z310,Z3973,(R (R (R Z7724 u25 25) u89 89) u118 118),Z310⟩,⟨(R u32 Z1215 32),Z5267,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6218 u74 74) u119 119),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3078,Z7079,Z3078,Z3078⟩⟩,⟨⟨Z557,Z4357,Z557,Z557⟩,⟨(R u96 Z1451 96),Z5638,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2237,(R (R Z6500 u25 25) u89 89),Z2237,Z2237⟩,⟨Z3328,(R (R (R Z7246 u25 25) u74 74) u89 89),Z3328,Z3328⟩⟩,⟨⟨Z738,Z4816,Z738,Z738⟩,⟨(R u96 Z1651 96),Z5827,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2404 48),Z6742,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3503,Z7409,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3799,(R (R Z7585 u25 25) u89 89),(R Z190 u67 67)⟩,⟨Z1036,Z5083,Z1036,Z1036⟩,⟨Z1940,Z6092,Z1940,Z1940⟩,⟨Z2866,(R Z6941 u118 118),Z2866,Z2866⟩⟩,⟨⟨Z353,Z4041,(R (R Z7826 u118 118) u125 125),Z353⟩,⟨Z1321,Z5323,Z1321,Z1321⟩,⟨Z2153,Z6288,Z2153,Z2153⟩,⟨Z3158,(R (R (R Z7124 u25 25) u89 89) u119 119),Z3158,Z3158⟩⟩,⟨⟨(R Z617 u74 74),Z4509,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1532 32),Z5701,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2275 112),(R Z6556 u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3382,(R (R Z7282 u74 74) u125 125),Z3382,Z3382⟩⟩,⟨⟨Z773,Z4900,Z773,Z773⟩,⟨Z1753,Z5862,Z1753,Z1753⟩,⟨(R u112 Z2437 112),Z6779,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3566,(R (R Z7441 u25 25) u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z247,Z3831,(R (R Z7623 u118 118) u119 119),Z247⟩,⟨Z1095,Z5146,Z1095,Z1095⟩,⟨Z1995,Z6132,Z1995,Z1995⟩,⟨Z2988,(R (R Z6983 u25 25) u89 89),Z2988,Z2988⟩⟩,⟨⟨Z404,Z4125,Z404,Z404⟩,⟨Z1377,Z5413,Z1377,Z1377⟩,⟨(R Z2187 u74 74),Z6350,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3224,(R Z7165 u118 118),Z3224,Z3224⟩⟩,⟨⟨Z652,Z4633,Z652,Z652⟩,⟨(R u32 Z1575 32),Z5741,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2328,(R Z6640 u119 119),Z2328,Z2328⟩,⟨Z3425,(R (R Z7321 u25 25) u89 89),Z3425,Z3425⟩⟩,⟨⟨(R Z904 u2 2),Z4940,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5942,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2479 112),(R Z6813 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3639,(R Z7470 u119 119),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3675,(R Z7500 u125 125),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5019,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1853,Z6004,Z1853,Z1853⟩,⟨Z2673,Z6887,Z2673,Z2673⟩⟩,⟨⟨Z292,Z3871,(R (R Z7712 u25 25) u89 89),Z292⟩,⟨Z1173,Z5198,Z1173,Z1173⟩,⟨(R u112 Z2058 112),(R (R (R Z6191 u25 25) u74 74) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7063 u118 118),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4301,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z5511,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2225,(R Z6432 u118 118),Z2225,Z2225⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7216 u25 25) u74 74) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z697,Z4746,Z697,Z697⟩,⟨(R u32 Z1632 32),Z5807,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2377 112),(R Z6712 u125 125),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3463,Z7386,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z178,Z3761,(R Z7548 u119 119),Z178⟩,⟨Z1018,Z5062,Z1018,Z1018⟩,⟨(R u37 Z1886 37),Z6048,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2796,(R Z6914 u74 74),Z2796,Z2796⟩⟩,⟨⟨(R Z323 u3 3),Z3989,(R (R (R Z7728 u25 25) u89 89) u119 119),(R Z323 u3 3)⟩,⟨(R u32 Z1221 32),Z5281,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2110,(R (R Z6232 u74 74) u125 125),Z2110,Z2110⟩,⟨Z3087,Z7088,Z3087,Z3087⟩⟩,⟨⟨(R Z563 u67 67),Z4389,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1458 96),Z5658,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),(R (R (R Z6514 u25 25) u89 89) u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3337,(R (R Z7253 u74 74) u119 119),Z3337,Z3337⟩⟩,⟨⟨Z742,Z4854,Z742,Z742⟩,⟨(R u96 Z1655 96),Z5833,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2409 48),(R Z6749 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3512,Z7414,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3816,(R Z7593 u119 119),(R u1 Z195 1)⟩,⟨Z1040,Z5101,Z1040,Z1040⟩,⟨Z1968,(R Z6101 u74 74),Z1968,Z1968⟩,⟨(R Z2892 u118 118),(R (R Z6948 u25 25) u89 89),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z359,Z4057,Z359,Z359⟩,⟨Z1333,Z5363,Z1333,Z1333⟩,⟨Z2159,(R (R Z6305 u25 25) u89 89),Z2159,Z2159⟩,⟨Z3175,Z7128,Z3175,Z3175⟩⟩,⟨⟨Z622,Z4537,Z622,Z622⟩,⟨(R u96 Z1546 96),Z5707,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2285 112),Z6574,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3392,(R (R (R Z7289 u74 74) u119 119) u125 125),Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4905,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1761 u97 97) u114 114),Z5866,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u48 Z2462 48),Z6787,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3613,Z7446,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z267,Z3848,(R Z7631 u125 125),Z267⟩,⟨(R Z1116 u21 21),Z5160,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z2024 u101 101) u119 119),Z6148,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R (R Z6988 u25 25) u89 89) u119 119),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4153,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1384 u25 25),Z5417,(R Z1384 u25 25),(R Z1384 u25 25)⟩,⟨Z2193,(R (R Z6360 u25 25) u89 89),Z2193,Z2193⟩,⟨Z3233,(R Z7182 u74 74),Z3233,Z3233⟩⟩,⟨⟨Z659,Z4673,Z659,Z659⟩,⟨(R u32 Z1580 32),Z5745,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2344 u125 125),(R Z6660 u119 119),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3433,Z7326,Z3433,Z3433⟩⟩,⟨⟨Z920,Z4946,Z920,Z920⟩,⟨Z1819,Z5960,Z1819,Z1819⟩,⟨(R u112 Z2483 112),(R (R Z6830 u25 25) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3645,(R Z7474 u118 118),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3699,(R (R Z7516 u25 25) u89 89),(R u65 Z67 65)⟩,⟨Z991,Z5034,Z991,Z991⟩,⟨Z1858,(R Z6016 u119 119),Z1858,Z1858⟩,⟨(R (R Z2677 u114 114) u115 115),Z6892,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z296,Z3877,(R (R Z7716 u25 25) u89 89),Z296⟩,⟨(R u85 Z1185 85),Z5217,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2067 112),(R Z6195 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3050 u115 115),Z7069,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z541,Z4325,Z541,Z541⟩,⟨(R u32 Z1430 32),Z5560,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2229,(R Z6448 u125 125),Z2229,Z2229⟩,⟨Z3319,(R (R Z7226 u74 74) u125 125),Z3319,Z3319⟩⟩,⟨⟨(R Z718 u74 74),Z4758,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1643 96),Z5813,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),(R (R Z6720 u25 25) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3489,(R Z7397 u125 125),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z182,Z3765,(R (R Z7560 u118 118) u125 125),Z182⟩,⟨Z1023,Z5067,Z1023,Z1023⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),Z6062,(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6931 u125 125),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z336,Z4005,(R Z7749 u118 118),Z336⟩,⟨(R u96 Z1236 96),Z5298,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2131 u97 97),(R (R Z6252 u25 25) u89 89),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3104,(R Z7094 u125 125),Z3104,Z3104⟩⟩,⟨⟨Z573,Z4413,Z573,Z573⟩,⟨(R u85 Z1506 85),Z5681,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2254 48),(R (R Z6526 u25 25) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3352,(R Z7259 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z747,Z4865,Z747,Z747⟩,⟨Z1712,Z5849,Z1712,Z1712⟩,⟨(R u112 Z2429 112),(R Z6758 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3528,Z7420,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3821,(R Z7601 u119 119),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u117 (R u85 Z1072 85) 117),Z5128,(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,⟨(R (R Z1974 u101 101) u118 118),Z6112,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z2962,Z6961,Z2962,Z2962⟩⟩,⟨⟨Z379,Z4081,Z379,Z379⟩,⟨(R Z1355 u89 89),Z5375,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2167,Z6312,Z2167,Z2167⟩,⟨Z3184,Z7135,Z3184,Z3184⟩⟩,⟨⟨Z634,Z4585,Z634,Z634⟩,⟨(R u96 Z1556 96),Z5723,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u37 Z2303 37),(R Z6584 u118 118),(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3397,Z7301,Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4912,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1770,Z5870,Z1770,Z1770⟩,⟨(R u48 Z2471 48),(R Z6792 u125 125),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3617,Z7454,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z276,Z3856,(R (R (R Z7692 u25 25) u89 89) u118 118),Z276⟩,⟨(R u85 Z1124 85),Z5177,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2028 u119 119),Z6160,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3005,Z7016,Z3005,Z3005⟩⟩,⟨⟨Z475,Z4197,Z475,Z475⟩,⟨Z1403,Z5476,Z1403,Z1403⟩,⟨Z2202,Z6380,Z2202,Z2202⟩,⟨(R (R Z3258 u119 119) u125 125),(R Z7188 u74 74),(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨Z667,Z4693,Z667,Z667⟩,⟨(R u96 Z1600 96),Z5749,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2349 48),(R Z6672 u125 125),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3439,(R Z7331 u125 125),Z3439,Z3439⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4969,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1828,Z5966,Z1828,Z1828⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R Z6835 u25 25) u89 89) u119 119),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3652,(R (R Z7479 u118 118) u119 119),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3706,(R (R Z7520 u25 25) u89 89),Z141⟩,⟨Z1001,Z5050,Z1001,Z1001⟩,⟨Z1866,Z6032,Z1866,Z1866⟩,⟨Z2749,(R Z6897 u119 119),Z2749,Z2749⟩⟩,⟨⟨Z300,Z3881,(R (R Z7720 u25 25) u89 89),Z300⟩,⟨(R Z1199 u119 119),Z5257,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2074 112),(R Z6208 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3073,Z7075,Z3073,Z3073⟩⟩,⟨⟨Z548,Z4341,Z548,Z548⟩,⟨(R u96 Z1444 96),Z5597,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2233,(R (R Z6496 u25 25) u89 89),Z2233,Z2233⟩,⟨Z3323,(R (R (R Z7242 u25 25) u74 74) u89 89),Z3323,Z3323⟩⟩,⟨⟨Z724,Z4779,Z724,Z724⟩,⟨(R u96 Z1647 96),Z5823,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2399,Z6735,Z2399,Z2399⟩,⟨Z3496,Z7404,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z186,Z3773,(R (R Z7581 u25 25) u89 89),Z186⟩,⟨Z1028,Z5071,Z1028,Z1028⟩,⟨(R u37 Z1929 37),Z6078,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨Z2841,Z6936,Z2841,Z2841⟩⟩,⟨⟨(R Z347 u67 67),Z4025,Z7779,(R Z347 u67 67)⟩,⟨(R u96 Z1244 96),Z5306,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2136,Z6270,Z2136,Z2136⟩,⟨Z3121,(R (R Z7119 u25 25) u89 89),Z3121,Z3121⟩⟩,⟨⟨(R Z612 u74 74),Z4445,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1522 32),Z5686,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2261 48),Z6536,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3372,(R (R Z7264 u74 74) u125 125),Z3372,Z3372⟩⟩,⟨⟨Z763,Z4882,Z763,Z763⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5856,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),(R (R Z6763 u74 74) u125 125),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3538,(R (R Z7437 u25 25) u89 89),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3827,(R Z7614 u119 119),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u117 (R u85 Z1083 85) 117),Z5139,(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,⟨(R u37 Z1989 37),(R (R Z6126 u25 25) u89 89),(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6967 u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z386,Z4101,Z386,Z386⟩,⟨(R Z1359 u74 74),Z5396,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2179,(R Z6330 u118 118),Z2179,Z2179⟩,⟨(R (R Z3208 u118 118) u125 125),Z7152,(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨Z647,Z4613,Z647,Z647⟩,⟨(R u96 Z1560 96),Z5733,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u37 Z2312 37),Z6596,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3418,Z7307,Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4926,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5914,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),(R Z6805 u125 125),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3632,Z7459,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z284,Z3861,(R (R (R Z7696 u25 25) u89 89) u125 125),Z284⟩,⟨Z1133,Z5184,Z1133,Z1133⟩,⟨(R u48 Z2039 48),(R Z6172 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7040 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4237,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1407 u89 89),Z5494,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2206,(R Z6400 u125 125),Z2206,Z2206⟩,⟨(R Z3262 u119 119),(R Z7195 u74 74),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z671,Z4717,Z671,Z671⟩,⟨(R u96 Z1604 96),Z5779,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2359 48),(R (R Z6686 u118 118) u125 125),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3449,(R (R Z7347 u25 25) u89 89),Z3449,Z3449⟩⟩,⟨⟨Z936,Z4993,Z936,Z936⟩,⟨Z1843,Z5978,Z1843,Z1843⟩,⟨Z2647,Z6842,Z2647,Z2647⟩,⟨Z3660,(R (R Z7485 u119 119) u125 125),Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3668,Z7494,(R u65 Z20 65)⟩,⟨(R (R Z983 u67 67) u81 81),Z5014,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1848,Z5992,Z1848,Z1848⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6880 u119 119) u125 125),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z289,Z3868,(R (R Z7702 u25 25) u89 89),Z289⟩,⟨Z1167,Z5191,Z1167,Z1167⟩,⟨(R u48 Z2048 48),(R Z6184 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3032,Z7055,Z3032,Z3032⟩⟩,⟨⟨Z522,Z4281,Z522,Z522⟩,⟨(R Z1412 u89 89),Z5504,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2219,Z6416,Z2219,Z2219⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7201 u74 74) u125 125),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z693,Z4741,Z693,Z693⟩,⟨(R u32 Z1627 32),Z5791,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2364 48),(R (R Z6700 u119 119) u125 125),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3456,(R (R (R Z7352 u25 25) u89 89) u125 125),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3758,(R Z7535 u119 119),(R (R Z162 u2 2) u3 3)⟩,⟨Z1015,Z5058,Z1015,Z1015⟩,⟨(R u37 Z1873 37),Z6040,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6910 u74 74),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z314,Z3977,(R (R (R Z7725 u25 25) u89 89) u118 118),Z314⟩,⟨(R u32 Z1216 32),Z5272,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6220 u74 74) u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3080,Z7080,Z3080,Z3080⟩⟩,⟨⟨(R Z559 u67 67),Z4361,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1452 96),Z5643,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2238,(R (R Z6506 u25 25) u89 89),Z2238,Z2238⟩,⟨Z3331,(R (R (R (R Z7247 u25 25) u74 74) u89 89) u125 125),Z3331,Z3331⟩⟩,⟨⟨Z739,Z4828,Z739,Z739⟩,⟨(R u96 Z1652 96),Z5828,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2405 48),(R Z6743 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3505,(R Z7410 u125 125),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3800,(R (R Z7586 u25 25) u89 89),(R Z191 u67 67)⟩,⟨Z1037,Z5087,Z1037,Z1037⟩,⟨Z1943,Z6096,Z1943,Z1943⟩,⟨(R (R Z2887 u118 118) u119 119),Z6943,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z354,Z4045,(R (R Z7847 u118 118) u125 125),Z354⟩,⟨Z1324,Z5342,Z1324,Z1324⟩,⟨Z2154,(R Z6290 u125 125),Z2154,Z2154⟩,⟨Z3163,(R (R Z7125 u25 25) u89 89),Z3163,Z3163⟩⟩,⟨⟨Z618,Z4517,Z618,Z618⟩,⟨(R u32 Z1533 32),Z5703,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2279 112),Z6560,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3384,(R (R (R Z7283 u74 74) u118 118) u119 119),Z3384,Z3384⟩⟩,⟨⟨Z774,Z4902,Z774,Z774⟩,⟨Z1756,Z5863,Z1756,Z1756⟩,⟨(R u48 Z2456 48),(R (R Z6782 u25 25) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3572,(R (R Z7442 u25 25) u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z261,Z3832,(R (R Z7626 u118 118) u125 125),Z261⟩,⟨Z1108,Z5147,Z1108,Z1108⟩,⟨Z1996,Z6134,Z1996,Z1996⟩,⟨Z2991,(R (R Z6985 u25 25) u89 89),Z2991,Z2991⟩⟩,⟨⟨Z405,Z4129,Z405,Z405⟩,⟨Z1378,Z5414,Z1378,Z1378⟩,⟨(R Z2188 u74 74),(R (R Z6357 u25 25) u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3225,(R (R Z7166 u118 118) u125 125),Z3225,Z3225⟩⟩,⟨⟨Z654,Z4641,Z654,Z654⟩,⟨(R u32 Z1576 32),Z5742,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2334,Z6648,Z2334,Z2334⟩,⟨Z3427,Z7322,Z3427,Z3427⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4942,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z5951 u125 125),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2480 112),(R Z6814 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3641,Z7471,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3677,(R (R Z7512 u25 25) u89 89),(R u65 Z62 65)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5028,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1854,Z6006,Z1854,Z1854⟩,⟨Z2674,Z6888,Z2674,Z2674⟩⟩,⟨⟨Z293,Z3873,(R (R (R Z7713 u25 25) u89 89) u118 118),Z293⟩,⟨(R u85 Z1175 85),Z5202,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2061 112),(R (R (R Z6192 u25 25) u74 74) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7064 u119 119),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4305,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5554,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2226,(R Z6436 u119 119),Z2226,Z2226⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7220 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z705,Z4750,Z705,Z705⟩,⟨(R u32 Z1633 32),Z5809,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2378 112),Z6713,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3465,(R Z7387 u125 125),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z179,Z3762,(R Z7551 u125 125),Z179⟩,⟨Z1019,Z5063,Z1019,Z1019⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z6050,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨Z2797,Z6919,Z2797,Z2797⟩⟩,⟨⟨(R Z326 u3 3),Z3993,(R (R (R (R Z7729 u25 25) u89 89) u119 119) u125 125),(R Z326 u3 3)⟩,⟨(R u96 Z1229 96),Z5283,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2113,Z6238,Z2113,Z2113⟩,⟨Z3093,(R Z7090 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R Z564 u67 67),Z4397,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1466,Z5671,Z1466,Z1466⟩,⟨(R u48 Z2248 48),(R (R (R Z6516 u25 25) u89 89) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3339,(R Z7254 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z743,Z4861,Z743,Z743⟩,⟨(R u96 Z1656 96),Z5834,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z6753 u25 25) u74 74) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3514,Z7416,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3817,Z7594,(R u1 Z199 1)⟩,⟨Z1041,Z5105,Z1041,Z1041⟩,⟨(R (R Z1971 u101 101) u118 118),(R Z6102 u74 74),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨Z2946,Z6952,Z2946,Z2946⟩⟩,⟨⟨Z365,Z4061,Z365,Z365⟩,⟨Z1348,Z5368,Z1348,Z1348⟩,⟨Z2162,(R (R Z6306 u25 25) u89 89),Z2162,Z2162⟩,⟨Z3176,Z7131,Z3176,Z3176⟩⟩,⟨⟨Z626,Z4549,Z626,Z626⟩,⟨(R u96 Z1547 96),Z5712,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2286 112),Z6576,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3393,(R (R Z7292 u74 74) u125 125),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4906,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1762 u97 97) u114 114),Z5867,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u48 Z2465 48),(R Z6788 u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3614,(R Z7449 u119 119),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3852,(R (R Z7688 u25 25) u89 89),(R Z269 u2 2)⟩,⟨(R Z1119 u21 21),Z5161,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z2025 u101 101),(R Z6150 u118 118),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z6989 u25 25) u89 89),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4173,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1385,Z5453,Z1385,Z1385⟩,⟨Z2197,Z6362,Z2197,Z2197⟩,⟨Z3234,(R (R Z7183 u74 74) u118 118),Z3234,Z3234⟩⟩,⟨⟨Z660,Z4677,Z660,Z660⟩,⟨(R u32 Z1581 32),Z5746,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2345 u101 101) u125 125),Z6664,(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,⟨Z3434,(R Z7327 u118 118),Z3434,Z3434⟩⟩,⟨⟨Z921,Z4956,Z921,Z921⟩,⟨Z1820,(R Z5961 u74 74),Z1820,Z1820⟩,⟨(R u112 Z2484 112),(R (R Z6832 u25 25) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3647,(R Z7475 u119 119),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3701,(R (R (R Z7517 u25 25) u89 89) u118 118),(R u65 Z68 65)⟩,⟨Z992,Z5042,Z992,Z992⟩,⟨Z1860,Z6020,Z1860,Z1860⟩,⟨(R (R Z2678 u114 114) u115 115),Z6894,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z297,Z3878,(R (R (R Z7717 u25 25) u89 89) u125 125),Z297⟩,⟨(R u85 Z1186 85),Z5237,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2070 112),(R Z6196 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7071 u25 25) u89 89),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z542,Z4329,Z542,Z542⟩,⟨(R u32 Z1431 32),Z5561,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2230,(R (R Z6493 u25 25) u89 89),Z2230,Z2230⟩,⟨Z3320,(R (R (R Z7238 u25 25) u74 74) u89 89),Z3320,Z3320⟩⟩,⟨⟨(R Z720 u74 74),Z4763,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1644 96),Z5814,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),(R Z6730 u125 125),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3491,(R (R Z7400 u25 25) u89 89),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z183,Z3767,(R (R Z7563 u119 119) u125 125),Z183⟩,⟨Z1024,Z5068,Z1024,Z1024⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),Z6064,(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6932,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z340,Z4013,(R Z7753 u125 125),Z340⟩,⟨(R u96 Z1238 96),Z5303,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2133 u97 97) u121 121),Z6254,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3108,(R (R Z7096 u25 25) u89 89),Z3108,Z3108⟩⟩,⟨⟨Z588,Z4417,Z588,Z588⟩,⟨(R (R Z1515 u89 89) u125 125),Z5682,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u48 Z2255 48),(R (R Z6528 u25 25) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3355,(R (R Z7260 u74 74) u118 118),Z3355,Z3355⟩⟩,⟨⟨Z748,Z4866,Z748,Z748⟩,⟨Z1723,Z5852,Z1723,Z1723⟩,⟨(R u112 Z2430 112),(R (R Z6759 u74 74) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3531,(R Z7422 u125 125),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3822,Z7602,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u117 (R u85 Z1077 85) 117),Z5133,(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,⟨(R (R Z1975 u101 101) u118 118),Z6114,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨Z2965,Z6962,Z2965,Z2965⟩⟩,⟨⟨Z380,Z4085,Z380,Z380⟩,⟨(R (R Z1356 u74 74) u89 89),Z5377,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2168,Z6322,Z2168,Z2168⟩,⟨(R (R Z3205 u118 118) u125 125),(R Z7136 u125 125),(R (R Z3205 u118 118) u125 125),(R (R Z3205 u118 118) u125 125)⟩⟩,⟨⟨(R Z643 u9 9),Z4589,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1557 96),Z5727,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u37 Z2306 37),(R Z6586 u119 119),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3399,(R Z7302 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4916,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5871,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2472 112),(R (R Z6795 u25 25) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3618,Z7455,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z277,Z3858,(R (R (R Z7693 u25 25) u89 89) u119 119),Z277⟩,⟨(R u85 Z1126 85),Z5178,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z2029 u101 101) u119 119),Z6164,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨Z3006,Z7019,Z3006,Z3006⟩⟩,⟨⟨Z478,Z4217,Z478,Z478⟩,⟨Z1404,Z5480,Z1404,Z1404⟩,⟨Z2203,(R Z6388 u119 119),Z2203,Z2203⟩,⟨(R (R Z3259 u119 119) u125 125),(R Z7189 u74 74),(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨Z668,Z4701,Z668,Z668⟩,⟨(R u96 Z1601 96),Z5752,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2350 48),(R (R Z6676 u118 118) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3445,(R (R Z7343 u25 25) u89 89),Z3445,Z3445⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4981,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1832,Z5968,Z1832,Z1832⟩,⟨Z2628,(R (R Z6836 u25 25) u89 89),Z2628,Z2628⟩,⟨Z3654,(R Z7481 u118 118),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3708,(R (R (R Z7521 u25 25) u89 89) u125 125),Z158⟩,⟨Z1005,Z5052,Z1005,Z1005⟩,⟨Z1867,(R Z6033 u74 74),Z1867,Z1867⟩,⟨Z2750,(R Z6904 u74 74),Z2750,Z2750⟩⟩,⟨⟨Z302,Z3882,(R (R Z7721 u25 25) u89 89),Z302⟩,⟨Z1201,Z5263,Z1201,Z1201⟩,⟨(R u112 Z2076 112),(R Z6210 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3074,Z7076,Z3074,Z3074⟩⟩,⟨⟨Z550,Z4345,Z550,Z550⟩,⟨(R u96 Z1445 96),Z5603,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2234,(R (R Z6497 u25 25) u89 89),Z2234,Z2234⟩,⟨Z3325,(R (R (R (R Z7243 u25 25) u74 74) u89 89) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z735,Z4789,Z735,Z735⟩,⟨(R u96 Z1648 96),Z5824,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2401,(R (R Z6737 u25 25) u89 89),Z2401,Z2401⟩,⟨Z3498,Z7405,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z187,Z3774,(R (R Z7582 u25 25) u89 89),Z187⟩,⟨Z1029,Z5072,Z1029,Z1029⟩,⟨(R u37 Z1930 37),Z6080,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z2843,Z6937,Z2843,Z2843⟩⟩,⟨⟨(R Z348 u67 67),Z4029,(R Z7788 u118 118),(R Z348 u67 67)⟩,⟨(R u96 Z1245 96),Z5308,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2144,Z6272,Z2144,Z2144⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7121 u25 25) u89 89),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z613 u74 74),Z4477,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1523 32),Z5692,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2269 112),Z6544,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3375,(R (R Z7273 u74 74) u118 118),Z3375,Z3375⟩⟩,⟨⟨Z764,Z4893,Z764,Z764⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5858,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2434 112),Z6764,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3540,(R (R Z7438 u25 25) u89 89),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3828,Z7615,(R u65 Z231 65)⟩,⟨(R u117 (R u85 Z1084 85) 117),Z5143,(R u117 (R u85 Z1084 85) 117),(R u117 (R u85 Z1084 85) 117)⟩,⟨(R u37 Z1990 37),(R (R Z6127 u25 25) u89 89),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6968,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z398,Z4113,Z398,Z398⟩,⟨Z1360,Z5407,Z1360,Z1360⟩,⟨(R Z2184 u74 74),(R Z6332 u118 118),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3211,Z7155,Z3211,Z3211⟩⟩,⟨⟨Z648,Z4617,Z648,Z648⟩,⟨(R u96 Z1561 96),Z5734,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u37 Z2313 37),(R Z6600 u125 125),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3420,(R (R Z7309 u25 25) u89 89),Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4927,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1796,Z5926,Z1796,Z1796⟩,⟨(R u112 Z2476 112),(R (R Z6807 u25 25) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3633,(R Z7460 u125 125),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z285,Z3862,(R (R Z7698 u25 25) u89 89),Z285⟩,⟨Z1138,Z5185,Z1138,Z1138⟩,⟨(R u48 Z2041 48),(R Z6174 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R Z7042 u25 25) u74 74) u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4245,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1408 u89 89),Z5499,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2208,(R (R Z6406 u25 25) u89 89),Z2208,Z2208⟩,⟨Z3264,(R Z7196 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z676,Z4721,Z676,Z676⟩,⟨(R u96 Z1605 96),Z5780,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2360 48),(R (R Z6688 u118 118) u125 125),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3451,(R (R (R Z7348 u25 25) u89 89) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5001,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1844,(R (R Z5985 u25 25) u89 89),Z1844,Z1844⟩,⟨Z2648,Z6850,Z2648,Z2648⟩,⟨Z3661,(R Z7488 u125 125),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R Z7497 u119 119),(R u65 Z21 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z5015,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1850,Z5996,Z1850,Z1850⟩,⟨Z2671,(R Z6884 u74 74),Z2671,Z2671⟩⟩,⟨⟨Z290,Z3869,(R (R Z7703 u25 25) u89 89),Z290⟩,⟨(R Z1169 u21 21),Z5192,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u48 Z2050 48),(R (R (R Z6189 u25 25) u74 74) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3035,(R (R Z7057 u25 25) u89 89),Z3035,Z3035⟩⟩,⟨⟨Z531,Z4285,Z531,Z531⟩,⟨Z1413,Z5505,Z1413,Z1413⟩,⟨Z2223,Z6424,Z2223,Z2223⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7204 u25 25) u74 74) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z694,Z4742,Z694,Z694⟩,⟨(R u32 Z1628 32),Z5794,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2375 112),Z6704,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3460,Z7377,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3759,(R Z7538 u125 125),(R (R Z164 u2 2) u3 3)⟩,⟨Z1016,Z5060,Z1016,Z1016⟩,⟨(R u37 Z1875 37),Z6044,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6911 u74 74),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z320,Z3981,(R (R (R (R Z7726 u25 25) u89 89) u118 118) u125 125),Z320⟩,⟨(R u32 Z1218 32),Z5277,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6224 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3081,(R Z7081 u125 125),Z3081,Z3081⟩⟩,⟨⟨(R Z560 u67 67),Z4365,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1456 96),Z5649,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2240,(R (R Z6508 u25 25) u89 89),Z2240,Z2240⟩,⟨Z3333,(R Z7248 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z740,Z4839,Z740,Z740⟩,⟨(R u96 Z1653 96),Z5830,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2407 48),(R Z6747 u125 125),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3506,(R (R Z7412 u25 25) u89 89),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3810,(R (R (R Z7587 u25 25) u89 89) u125 125),(R Z192 u67 67)⟩,⟨Z1038,Z5091,Z1038,Z1038⟩,⟨Z1950,(R Z6098 u125 125),Z1950,Z1950⟩,⟨(R (R Z2888 u118 118) u119 119),Z6944,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z356,Z4049,Z356,Z356⟩,⟨Z1327,Z5357,Z1327,Z1327⟩,⟨Z2155,Z6294,Z2155,Z2155⟩,⟨Z3166,(R (R Z7126 u25 25) u89 89),Z3166,Z3166⟩⟩,⟨⟨Z620,Z4521,Z620,Z620⟩,⟨(R u32 Z1534 32),Z5704,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2280 112),Z6564,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3385,(R (R Z7284 u74 74) u118 118),Z3385,Z3385⟩⟩,⟨⟨Z775,Z4903,Z775,Z775⟩,⟨(R (R Z1759 u97 97) u114 114),Z5864,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2457 48),Z6784,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3575,(R (R (R Z7443 u25 25) u89 89) u125 125),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z262,Z3842,(R Z7627 u119 119),Z262⟩,⟨Z1113,Z5152,Z1113,Z1113⟩,⟨Z2010,Z6142,Z2010,Z2010⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z6986 u25 25) u89 89),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4133,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1380,Z5415,Z1380,Z1380⟩,⟨Z2189,(R (R Z6358 u25 25) u89 89),Z2189,Z2189⟩,⟨Z3226,(R Z7175 u74 74),Z3226,Z3226⟩⟩,⟨⟨Z656,Z4645,Z656,Z656⟩,⟨(R u32 Z1577 32),Z5743,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R Z2342 u101 101) u125 125),(R Z6652 u125 125),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,⟨Z3428,Z7323,Z3428,Z3428⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4943,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5954,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2481 112),(R Z6817 u125 125),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3642,Z7472,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3694,(R (R Z7513 u25 25) u89 89),(R u65 Z64 65)⟩,⟨Z989,Z5030,Z989,Z989⟩,⟨Z1856,Z6008,Z1856,Z1856⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z6890 u25 25) u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z294,Z3874,(R (R (R Z7714 u25 25) u89 89) u119 119),Z294⟩,⟨(R u85 Z1177 85),Z5203,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2064 112),(R Z6193 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3048 u121 121),(R Z7067 u125 125),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4313,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5557,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2227,Z6440,Z2227,Z2227⟩,⟨Z3317,(R (R Z7222 u74 74) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z706,Z4751,Z706,Z706⟩,⟨(R u32 Z1636 32),Z5811,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2385 112),(R Z6714 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3467,(R (R Z7388 u118 118) u119 119),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z180,Z3763,(R Z7556 u125 125),Z180⟩,⟨Z1021,Z5064,Z1021,Z1021⟩,⟨(R u37 (R Z1893 u33 33) 37),(R (R Z6058 u25 25) u89 89),(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨Z2807,(R (R Z6921 u25 25) u89 89),Z2807,Z2807⟩⟩,⟨⟨Z329,Z3997,(R (R Z7730 u25 25) u89 89),Z329⟩,⟨(R u96 Z1232 96),Z5284,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2116,Z6240,Z2116,Z2116⟩,⟨Z3101,(R Z7091 u119 119),Z3101,Z3101⟩⟩,⟨⟨Z565,Z4405,Z565,Z565⟩,⟨(R (R Z1487 u21 21) u25 25),Z5676,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u48 Z2249 48),(R (R (R Z6520 u25 25) u89 89) u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3341,(R Z7255 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z745,Z4862,Z745,Z745⟩,⟨(R u96 Z1657 96),Z5836,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2411 48),(R Z6754 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3515,(R Z7418 u118 118),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3818,(R Z7596 u125 125),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1070 85),Z5122,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1972 u101 101),(R Z6104 u74 74),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2958,(R Z6955 u119 119),Z2958,Z2958⟩⟩,⟨⟨Z377,Z4065,Z377,Z377⟩,⟨Z1351,Z5369,Z1351,Z1351⟩,⟨Z2164,(R (R Z6307 u25 25) u89 89),Z2164,Z2164⟩,⟨Z3181,(R Z7132 u118 118),Z3181,Z3181⟩⟩,⟨⟨Z627,Z4561,Z627,Z627⟩,⟨(R u96 Z1548 96),Z5720,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2287 112),Z6580,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3394,Z7293,Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4910,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1763 u97 97) u114 114),Z5868,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u48 Z2466 48),(R Z6789 u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3615,Z7451,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3854,(R (R Z7690 u25 25) u89 89),(R Z270 u2 2)⟩,⟨Z1121,Z5164,Z1121,Z1121⟩,⟨(R (R Z2026 u101 101) u119 119),(R Z6152 u118 118),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R Z2998 u114 114),(R (R Z6990 u25 25) u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z471,Z4181,Z471,Z471⟩,⟨Z1394,Z5459,Z1394,Z1394⟩,⟨Z2200,Z6364,Z2200,Z2200⟩,⟨Z3235,(R (R Z7184 u74 74) u119 119),Z3235,Z3235⟩⟩,⟨⟨Z665,Z4685,Z665,Z665⟩,⟨(R u32 Z1582 32),Z5747,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2346 u101 101) u125 125),Z6668,(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,⟨Z3436,(R Z7328 u119 119),Z3436,Z3436⟩⟩,⟨⟨Z923,Z4957,Z923,Z923⟩,⟨Z1821,(R Z5962 u74 74),Z1821,Z1821⟩,⟨(R u112 Z2485 112),(R (R Z6833 u25 25) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3649,Z7477,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3703,(R (R (R Z7518 u25 25) u89 89) u119 119),(R u65 Z71 65)⟩,⟨Z993,Z5046,Z993,Z993⟩,⟨Z1863,(R Z6026 u125 125),Z1863,Z1863⟩,⟨(R Z2680 u114 114),Z6895,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z298,Z3879,(R (R (R Z7718 u25 25) u89 89) u118 118),Z298⟩,⟨(R u85 Z1188 85),Z5242,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2071 112),(R Z6200 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3052,Z7072,Z3052,Z3052⟩⟩,⟨⟨Z544,Z4333,Z544,Z544⟩,⟨(R u32 Z1432 32),Z5583,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2231,(R (R Z6494 u25 25) u89 89),Z2231,Z2231⟩,⟨Z3321,(R (R (R Z7239 u25 25) u74 74) u89 89),Z3321,Z3321⟩⟩,⟨⟨Z721,Z4767,Z721,Z721⟩,⟨(R u96 Z1645 96),Z5815,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),(R Z6731 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3493,Z7401,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z184,Z3769,(R (R Z7578 u25 25) u89 89),Z184⟩,⟨Z1025,Z5069,Z1025,Z1025⟩,⟨Z1924,Z6074,Z1924,Z1924⟩,⟨(R (R Z2813 u51 51) u53 53),Z6933,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z342,Z4017,(R Z7760 u118 118),Z342⟩,⟨(R u96 Z1241 96),Z5304,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2134 u97 97) u121 121),Z6260,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3109,(R Z7102 u118 118),Z3109,Z3109⟩⟩,⟨⟨Z590,Z4429,Z590,Z590⟩,⟨Z1519,Z5684,Z1519,Z1519⟩,⟨(R u48 Z2259 48),(R (R (R Z6530 u25 25) u89 89) u125 125),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3357,(R (R Z7261 u74 74) u119 119),Z3357,Z3357⟩⟩,⟨⟨Z749,Z4867,Z749,Z749⟩,⟨(R (R Z1734 u2 2) u33 33),Z5853,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2431 112),(R (R Z6760 u74 74) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3533,(R (R Z7434 u25 25) u89 89),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3823,(R Z7604 u125 125),(R u65 Z221 65)⟩,⟨(R u117 (R u85 Z1078 85) 117),Z5137,(R u117 (R u85 Z1078 85) 117),(R u117 (R u85 Z1078 85) 117)⟩,⟨(R Z1976 u118 118),Z6116,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6964,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z382,Z4089,Z382,Z382⟩,⟨(R (R Z1357 u74 74) u89 89),Z5381,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2170,Z6324,Z2170,Z2170⟩,⟨(R (R Z3206 u118 118) u125 125),Z7139,(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨(R Z644 u9 9),Z4601,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1558 96),Z5730,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2308,(R Z6588 u119 119),Z2308,Z2308⟩,⟨Z3412,(R Z7303 u119 119),Z3412,Z3412⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4920,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5872,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),Z6796,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3619,(R Z7456 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z281,Z3859,(R (R Z7694 u25 25) u89 89),Z281⟩,⟨(R u85 Z1127 85),Z5179,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2035 48),(R Z6168 u125 125),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3009,(R (R Z7030 u118 118) u125 125),Z3009,Z3009⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4221,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1405,Z5487,Z1405,Z1405⟩,⟨Z2204,Z6392,Z2204,Z2204⟩,⟨(R Z3260 u125 125),(R (R (R Z7191 u25 25) u74 74) u89 89),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z669,Z4705,Z669,Z669⟩,⟨(R u96 Z1602 96),Z5760,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2351 48),(R Z6680 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3446,(R (R Z7344 u25 25) u89 89),Z3446,Z3446⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4989,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1834,Z5970,Z1834,Z1834⟩,⟨Z2645,(R (R Z6837 u25 25) u89 89),Z2645,Z2645⟩,⟨Z3656,(R (R Z7482 u118 118) u125 125),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3710,Z7525,Z159⟩,⟨Z1008,Z5053,Z1008,Z1008⟩,⟨Z1868,(R Z6034 u74 74),Z1868,Z1868⟩,⟨Z2754,(R (R (R Z6906 u25 25) u74 74) u89 89),Z2754,Z2754⟩⟩,⟨⟨Z308,Z3885,(R (R (R Z7722 u25 25) u89 89) u125 125),Z308⟩,⟨(R u32 Z1203 32),Z5265,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2083,(R Z6212 u74 74),Z2083,Z2083⟩,⟨Z3075,(R Z7077 u118 118),Z3075,Z3075⟩⟩,⟨⟨Z551,Z4349,Z551,Z551⟩,⟨(R u96 Z1446 96),Z5624,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2235,(R (R Z6498 u25 25) u89 89),Z2235,Z2235⟩,⟨Z3326,(R (R (R (R Z7244 u25 25) u74 74) u89 89) u119 119),Z3326,Z3326⟩⟩,⟨⟨Z736,Z4790,Z736,Z736⟩,⟨(R u96 Z1649 96),Z5825,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2402 48),Z6738,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3500,(R Z7406 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3793,(R (R (R Z7583 u25 25) u89 89) u118 118),(R Z188 u67 67)⟩,⟨Z1030,Z5077,Z1030,Z1030⟩,⟨(R u37 Z1931 37),(R Z6084 u118 118),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2864,Z6939,Z2864,Z2864⟩⟩,⟨⟨(R Z349 u67 67),Z4033,Z7820,(R Z349 u67 67)⟩,⟨(R u96 Z1247 96),Z5309,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2145,(R Z6276 u118 118),Z2145,Z2145⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7122 u25 25) u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z4481,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1530 32),Z5693,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2273 112),Z6548,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3378,(R (R Z7278 u74 74) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z765,Z4897,Z765,Z765⟩,⟨Z1749,Z5859,Z1749,Z1749⟩,⟨(R u112 Z2435 112),(R (R Z6768 u25 25) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3542,(R (R (R Z7439 u25 25) u89 89) u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3829,(R Z7617 u125 125),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u117 (R u85 Z1088 85) 117),Z5144,(R u117 (R u85 Z1088 85) 117),(R u117 (R u85 Z1088 85) 117)⟩,⟨(R u37 Z1991 37),(R (R Z6128 u25 25) u89 89),(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨Z2984,(R Z6970 u125 125),Z2984,Z2984⟩⟩,⟨⟨Z400,Z4117,Z400,Z400⟩,⟨Z1368,Z5408,Z1368,Z1368⟩,⟨(R Z2185 u74 74),Z6344,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3222,(R (R Z7163 u118 118) u119 119),Z3222,Z3222⟩⟩,⟨⟨Z650,Z4625,Z650,Z650⟩,⟨Z1570,Z5738,Z1570,Z1570⟩,⟨Z2314,Z6632,Z2314,Z2314⟩,⟨Z3422,Z7313,Z3422,Z3422⟩⟩,⟨⟨Z883,Z4931,Z883,Z883⟩,⟨(R (R Z1812 u97 97) u115 115),Z5930,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2477 112),Z6808,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3635,Z7468,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z286,Z3863,(R (R Z7699 u25 25) u89 89),Z286⟩,⟨(R Z1147 u118 118),Z5186,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2044 48),(R Z6178 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7043 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z512,Z4249,Z512,Z512⟩,⟨(R Z1409 u89 89),Z5500,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2209,(R (R Z6408 u25 25) u89 89),Z2209,Z2209⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7197 u74 74) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z688,Z4725,Z688,Z688⟩,⟨(R u96 Z1606 96),Z5784,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2361 48),(R Z6692 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3452,(R (R (R Z7349 u25 25) u89 89) u119 119),Z3452,Z3452⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5002,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1845,(R (R Z5986 u25 25) u89 89),Z1845,Z1845⟩,⟨(R (R Z2649 u50 50) u51 51),Z6863,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3663,(R (R Z7490 u25 25) u89 89),Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34305 ok34305)
