import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s20541 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 6346391615862070296604) (lf 1597579) (lf 1597579)) (node (lf 34637770711055) (lf 1319041) (lf 34637770711055) (lf 34637770711055)) (lf 8120901705) (lf 3178789)) (node (node (lf 26939175854089) (lf 6641584558137745408030) (lf 26939175854089) (lf 26939175854089)) (node (lf 1414164371881811994) (lf 1157554856136638478) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 778329) (lf 3449251)) (node (node (lf 120407194820747) (lf 8043591156435308150824) (lf 120407194820747) (lf 120407194820747)) (node (lf 1450145) (lf 891806195512819754) (lf 1450145) (lf 1450145)) (lf 16040943819) (lf 9371702673355143708688)) (node (node (lf 161631833489447) (lf 9298140893534214635566) (lf 161631833489447) (lf 161631833489447)) (node (lf 990906280989769924) (lf 107760058925068) (lf 990906280989769924) (lf 990906280989769924)) (lf 69826975031351) (lf 9150341748868272947224))) (node (node (node (lf 4899151881) (lf 6715371533333206204444) (lf 4899151881) (lf 4899151881)) (node (lf 7583703057) (lf 945844441561317384) (lf 7583703057) (lf 7583703057)) (lf 50033349713947) (lf 3457325)) (node (node (lf 46732801187861) (lf 7379481342685233922078) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107373) (lf 1157533965818052628) (lf 12685107373) (lf 12685107373)) (lf 2105565) (lf 3441023)) (node (node (lf 85837127663781805736280084) (lf 7896107275837910876200) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 1157552660871446598) (lf 1630279) (lf 1630279)) (lf 139104127393965) (lf 7600959357463881646096)) (node (node (lf 97318121824421) (lf 9371864823832450269238) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436465169) (lf 11006820388) (lf 5436465169) (lf 5436465169)) (lf 115457138711701987074490430) (lf 9150368770466037219352))) (node (node (node (lf 11476885643) (lf 8043564128240474112028) (lf 11476885643) (lf 11476885643)) (node (lf 12148056213) (lf 141298250317836) (lf 12148056213) (lf 12148056213)) (lf 8389369941) (lf 3408201)) (node (node (lf 1252047977422454807) (lf 9150422816960100646942) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228243487) (lf 891801247240732698) (lf 4228243487) (lf 4228243487)) (lf 15638241477) (lf 1144021519950659638)) (node (node (lf 52228882882575) (lf 9371765739143089799212) (lf 52228882882575) (lf 52228882882575)) (node (lf 57729259986953) (lf 115459526410322) (lf 57729259986953) (lf 57729259986953)) (lf 131407411798191) (lf 7600761203478323494936)) (node (node (lf 1342104577880981547) (lf 9298140900131284402234) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 119860996235458) (lf 3350935) (lf 9150404799263056248856))) (node (node (node (lf 43433863667727) (lf 8043681221830785957916) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639449) (lf 10805493772) (lf 3825639449) (lf 3825639449)) (lf 8523604059) (lf 3375457)) (node (node (lf 7969822190145161576596) (lf 8855419026968287068190) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1056829) (lf 1157554857613033508) (lf 1056829) (lf 1056829)) (lf 66528037642281) (lf 8043483056850111528976)) (node (node (lf 1319071) (lf 8043618181331607306286) (lf 1319071) (lf 1319071)) (node (lf 1663051) (lf 747678904554258444) (lf 1663051) (lf 1663051)) (lf 9445818463007429755056) (lf 8855148807692109463576)) (node (node (lf 59926403915789) (lf 9372081008709192351820) (lf 59926403915789) (lf 59926403915789)) (lf 47834326425623) (lf 3277079) (lf 7600977376260437671960)))) (node (node (node (node (lf 303113) (lf 7379409283991684235292) (lf 303113) (lf 303113)) (node (lf 131403384938639) (lf 725160912994074632) (lf 131403384938639) (lf 131403384938639)) (lf 14564384969) (lf 3260711)) (node (node (lf 82209907356971112272592904) (lf 7527028273677414498334) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1548349) (lf 10805690382) (lf 1548349) (lf 1548349)) (lf 1056861) (lf 3187075)) (node (node (lf 981871590655615114) (lf 7822239234749645635624) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1614019) (lf 93469293854762) (lf 1614019) (lf 1614019)) (lf 68727060930637) (lf 6862972500923845558288)) (node (node (lf 127005875314855) (lf 9372080992216517935150) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028197556295) (lf 966668) (lf 61028197556295) (lf 61028197556295)) (lf 113643749955258445145505848) (lf 7379472332187444281368))) (node (node (node (lf 40134926082057) (lf 7895963154052764991516) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686313) (lf 88519813808136) (lf 11879686313) (lf 11879686313)) (lf 122610245001371) (lf 3359035)) (node (node (lf 117110136348821) (lf 6862999530218191224862) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058205) (lf 1157552657516003348) (lf 12685058205) (lf 12685058205)) (lf 1777825) (lf 878288798956634136)) (node (node (lf 121506572230805) (lf 9371846801737359360040) (lf 121506572230805) (lf 121506572230805)) (node (lf 179226167279687) (lf 13288874054) (lf 179226167279687) (lf 179226167279687)) (lf 9298240007367613317292) (lf 7600977371862391160848)) (node (node (lf 128104984289447) (lf 9372026953419035902006) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436416017) (lf 13154304068) (lf 5436416017) (lf 5436416017)) (lf 1056895) (lf 7379508360984463310872))) (node (node (node (lf 1946296333) (lf 8043591149838238384156) (lf 1946296333) (lf 1946296333)) (node (lf 12685058213) (lf 141298653020172) (lf 12685058213) (lf 12685058213)) (lf 8389369885) (lf 3195211)) (node (node (lf 100066162573463) (lf 7822320294045380313118) (lf 100066162573463) (lf 100066162573463)) (node (lf 12819325103) (lf 88521021767706) (lf 12819325103) (lf 12819325103)) (lf 15906676901) (lf 1144046259834699888)) (node (node (lf 86441664369572614550765582) (lf 8043699245025388494892) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 114912455614661) (lf 15570575464) (lf 114912455614661) (lf 114912455614661)) (lf 9372026984762366017742) (lf 6198817661073102192664)) (node (node (lf 102816082665643) (lf 9372080998813587701818) (lf 102816082665643) (lf 102816082665643)) (lf 12544200348022960848916) (lf 3514795) (lf 7896044216647034552344))) (node (node (node (lf 113809185431691) (lf 9371864809538799108124) (lf 113809185431691) (lf 113809185431691)) (node (lf 8120639513) (lf 725160913396727822) (lf 8120639513) (lf 8120639513)) (lf 8523604047) (lf 3514795)) (node (node (lf 32437673631771) (lf 9372026940224896368670) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564861) (lf 1157518573862993958) (lf 1564861) (lf 1564861)) (lf 136905372803273) (lf 6420178585559972954128)) (node (node (lf 1351717) (lf 7527172397661583638574) (lf 1351717) (lf 1351717)) (node (lf 181425459019851) (lf 909808493555515404) (lf 181425459019851) (lf 181425459019851)) (lf 16711852213) (lf 6346436649659320827928)) (node (node (lf 103915460059301) (lf 9372062998708729348180) (lf 103915460059301) (lf 103915460059301)) (lf 65426780905495) (lf 3473689) (lf 8855364980474223640600)))) (node (node (node (node (lf 565261) (lf 7895918118056491204636) (lf 565261) (lf 565261)) (node (lf 8781505959783715618958) (lf 747686057956655112) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 16711885013) (lf 3457321)) (node (node (lf 936845490254913678) (lf 9150341752166807830558) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 8389107771) (lf 1157509776561881108) (lf 8389107771) (lf 8389107771)) (lf 1056849) (lf 3416479)) (node (node (lf 15944730714125) (lf 7379535391378320605224) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 1157533969039278148) (lf 1613893) (lf 1613893)) (lf 132507057873101) (lf 7895990169053459496976)) (node (node (lf 126456052383911) (lf 7896107282434980642868) (lf 126456052383911) (lf 126456052383911)) (node (lf 61029271330831) (lf 90169885884436) (lf 61029271330831) (lf 61029271330831)) (lf 1711438235534458940) (lf 6862972505321892069400))) (node (node (node (lf 110512261243017) (lf 6420241642551826022428) (lf 110512261243017) (lf 110512261243017)) (node (lf 1523892) (lf 141296773742604) (lf 1523892) (lf 1523892)) (lf 999920078253867162) (lf 3473729)) (node (node (lf 116560313385109) (lf 7896026205547059920926) (lf 116560313385109) (lf 116560313385109)) (node (lf 1564735) (lf 10805739540) (lf 1564735) (lf 1564735)) (lf 1892581) (lf 900827138058944536)) (node (node (lf 1302559) (lf 9372080988917983051816) (lf 1302559) (lf 1302559)) (node (lf 127008023060679) (lf 1071967772794011722) (lf 127008023060679) (lf 127008023060679)) (lf 62129856700463) (lf 9372026932528314974224)) (node (node (lf 6789194545579406164104) (lf 7896107285733515526202) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 16174948559) (lf 2105599) (lf 8043591147639215128600))) (node (node (node (lf 42334217707533) (lf 7379535384781250838556) (lf 42334217707533) (lf 42334217707533)) (node (lf 65425170161687) (lf 111061479538700) (lf 65425170161687) (lf 65425170161687)) (lf 14832853149) (lf 3391821)) (node (node (lf 13745439023113) (lf 9298059819944828796958) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292319) (lf 765702107411333156) (lf 12819292319) (lf 12819292319)) (lf 16040927463) (lf 6420151563962208682000)) (node (node (lf 8191210140627843104918) (lf 9371873825534146887724) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107668906183) (lf 15839010924) (lf 128107668906183) (lf 128107668906183)) (lf 9372026984762097385646) (lf 6715326495137909162008)) (node (node (lf 102816082649227) (lf 9372081006510169096264) (lf 102816082649227) (lf 102816082649227)) (lf 14295916693) (lf 3293455) (lf 7600959361861928157208))) (node (node (node (lf 113811198697611) (lf 8043744272225569259548) (lf 113811198697611) (lf 113811198697611)) (node (lf 16711622839) (lf 1157516373229092878) (lf 16711622839) (lf 16711622839)) (lf 14967070927) (lf 3441009)) (node (node (lf 1270046982769180699) (lf 6641611585233067819048) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 2105535) (lf 945847192018108454) (lf 2105535) (lf 2105535)) (lf 9150666052579048063176) (lf 7600770206279531741200)) (node (node (lf 125906229469349) (lf 8043681231726390607918) (lf 125906229469349) (lf 125906229469349)) (node (lf 129206375243915) (lf 9932275724) (lf 129206375243915) (lf 129206375243915)) (lf 138555109966004) (lf 6862945483724127797272)) (node (node (lf 1062952877965025450) (lf 9372081014206750490710) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 999917878962176150) (lf 3375389) (lf 7896161310237346398232)))) (node (node (node (node (lf 1122313) (lf 9297870667660967264284) (lf 1122313) (lf 1122313)) (node (lf 3288702993) (lf 1157532865501102088) (lf 3288702993) (lf 3288702993)) (lf 16711884953) (lf 3309867)) (node (node (lf 29139004497941) (lf 7527046288075924013086) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009373) (lf 765700457271476244) (lf 4094009373) (lf 4094009373)) (lf 1827025) (lf 3539325)) (node (node (lf 51129237069837) (lf 9371783751342576058408) (lf 51129237069837) (lf 51129237069837)) (node (lf 954875284611965122) (lf 17248583748) (lf 954875284611965122) (lf 954875284611965122)) (lf 132507057627309) (lf 7896026197850478526480)) (node (node (lf 57727112241161) (lf 7822320307239519846454) (lf 57727112241161) (lf 57727112241161)) (node (lf 8191291231262545068174) (lf 882790197279359002) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1153060608667254972) (lf 7822203197156533583896))) (node (node (node (lf 900812294652559497) (lf 9371720694350722990108) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1387141674337476628) (lf 88520752545804) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 6241869901) (lf 3211591)) (node (node (lf 47830836387863) (lf 7822257243650597011486) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341883) (lf 88520753332246) (lf 8523341883) (lf 8523341883)) (lf 1892547) (lf 878304192522305566)) (node (node (lf 34636696870927) (lf 8043564137036567134252) (lf 34636696870927) (lf 34636696870927)) (node (lf 1646665) (lf 17248632906) (lf 1646665) (lf 1646665)) (lf 140203907735727) (lf 6198808653873847435288)) (node (node (lf 8560118009301034107016) (lf 8043708259921224646714) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 50033618231379) (lf 3219847) (lf 7600878297068635340824))) (node (node (node (lf 1171471) (lf 8855274910680699322396) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 141302814277644) (lf 1515577) (lf 1515577)) (lf 16980353181) (lf 3391829)) (node (node (lf 84628054252200188107194376) (lf 8855364983772758523934) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516153) (lf 909817295487451172) (lf 516153) (lf 516153)) (lf 16040911015) (lf 6198808649475800924176)) (node (node (lf 270367) (lf 9372062976718496792620) (lf 270367) (lf 270367)) (node (lf 8560262142083443769540) (lf 1319030) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 111225898279994892218925104) (lf 7600770210677578252312)) (node (node (lf 1417261) (lf 8855419052257054507084) (lf 1417261) (lf 1417261)) (lf 48934106587159) (lf 3490065) (lf 8855337958876459368472))) (node (node (node (lf 927837191354318991) (lf 9371927859933582409756) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416524441) (lf 1157533965415399438) (lf 12416524441) (lf 12416524441)) (lf 17114587343) (lf 3252619)) (node (node (lf 102814874558603) (lf 7379508369780556333096) (lf 102814874558603) (lf 102814874558603)) (node (lf 2105533) (lf 91270270599206) (lf 2105533) (lf 2105533)) (lf 9150666052578913616040) (lf 6420223621556246741008)) (node (node (lf 125356406571173) (lf 8043708253324154880046) (lf 125356406571173) (lf 125356406571173)) (node (lf 59928551710733) (lf 90167872618508) (lf 59928551710733) (lf 59928551710733)) (lf 8523817079) (lf 7822176175558769311768)) (node (node (lf 25841409253391) (lf 9372081032898448162936) (lf 25841409253391) (lf 25841409253391)) (lf 8120901719) (lf 3490077) (lf 9372026936926361485336))))) (node (node (node (node (node (lf 1589386) (lf 6420178592157042720796) (lf 1589386) (lf 1589386)) (node (lf 61026049777679) (lf 88519812939784) (lf 61026049777679) (lf 61026049777679)) (lf 5973286937) (lf 3162407)) (node (node (lf 44531361898505) (lf 6715371534432717832222) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819325083) (lf 1071945231530573838) (lf 12819325083) (lf 12819325083)) (lf 778321) (lf 3473785)) (node (node (lf 120409073901723) (lf 9150395800859894513704) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105521) (lf 909820594022334506) (lf 2105521) (lf 2105521)) (lf 16040943787) (lf 6420241635954756255760)) (node (node (lf 161631833538599) (lf 9371927869829187059758) (lf 161631833538599) (lf 161631833538599)) (node (lf 1062970472298815690) (lf 108859570569228) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 13872528070710259417176) (lf 9297915701458217795608))) (node (node (node (lf 4899282953) (lf 6862945485923151052828) (lf 4899282953) (lf 4899282953)) (node (lf 11879702701) (lf 1157540562082611208) (lf 11879702701) (lf 11879702701)) (lf 12765570287955625000986) (lf 3506477)) (node (node (lf 99516339658901) (lf 7600842271570151194654) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685107357) (lf 945844442366623764) (lf 12685107357) (lf 12685107357)) (lf 1810593) (lf 3473791)) (node (node (lf 85837127663781805736280076) (lf 8043681228427855724584) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1468220762757857351) (lf 1071965573770756166) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 9298240007368016167116) (lf 7896107262643771342864)) (node (node (lf 101716168335525) (lf 9371900852629469298742) (lf 101716168335525) (lf 101716168335525)) (node (lf 7583965261) (lf 7305676356389798494246) (lf 7583965261) (lf 7583965261)) (lf 140754602934462) (lf 9297942723055982067736))) (node (node (node (lf 13624369291) (lf 8855220867485170778140) (lf 13624369291) (lf 13624369291)) (node (lf 1482917) (lf 91270269943820) (lf 1482917) (lf 1482917)) (lf 6241820701) (lf 3424585)) (node (node (lf 100615985504407) (lf 9297996769550045495326) (lf 100615985504407) (lf 100615985504407)) (node (lf 8523341871) (lf 1157552657918656538) (lf 8523341871) (lf 8523341871)) (lf 15638241445) (lf 981891933633462330)) (node (node (lf 86440483642843358226989070) (lf 7527109346167288709164) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 57729259970569) (lf 14094180434) (lf 57729259970569) (lf 57729259970569)) (lf 140203773452495) (lf 7895909108658213191704)) (node (node (lf 163830319906859) (lf 9371927876426256826426) (lf 163830319906859) (lf 163830319906859)) (lf 119861130453186) (lf 3416479) (lf 9371765728147973521432))) (node (node (node (lf 1216014783430656015) (lf 9371846795140289593372) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8120639541) (lf 17247944716) (lf 8120639541) (lf 8120639541)) (lf 6376087583) (lf 3408225)) (node (node (lf 7969822190145161576584) (lf 9150566932148176764958) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 466993) (lf 11007172644) (lf 466993) (lf 466993)) (lf 66527500509225) (lf 9371648630159615164432)) (node (node (lf 1319069) (lf 8855274920576303972398) (lf 1319069) (lf 1319069)) (node (lf 50033081294923) (lf 765693303332175884) (lf 50033081294923) (lf 50033081294923)) (lf 974931) (lf 9150296712871999160344)) (node (node (lf 90671650296583557193433100) (lf 9372026966613175435342) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 65426781003799) (lf 3375385) (lf 7822347312344609701912)))) (node (node (node (node (lf 565257) (lf 7526983236581629083676) (lf 565257) (lf 565257)) (node (lf 7010555477762724118670) (lf 725162012505718792) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 16711885015) (lf 3309863)) (node (node (lf 82209907429036952849072140) (lf 7822176178857304195102) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124085) (lf 17248141326) (lf 4094124085) (lf 4094124085)) (lf 729169) (lf 3219847)) (node (node (lf 981886983952629915) (lf 7896026211044618059816) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1630403) (lf 11409825834) (lf 1630403) (lf 1630403)) (lf 68727060930605) (lf 7379481334988652527632)) (node (node (lf 127005875364007) (lf 9371765743541136310324) (lf 127005875364007) (lf 127005875364007)) (node (lf 43435743043599) (lf 6051225691885624573972) (lf 43435743043599) (lf 43435743043599)) (lf 13872528070709319761976) (lf 7600833261072361553944))) (node (node (node (lf 92919001391241) (lf 8043537106642709839900) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686377) (lf 141296371941384) (lf 16174686377) (lf 16174686377)) (lf 120410684874907) (lf 3375425)) (node (node (lf 98966516727957) (lf 7379508364282998194206) (lf 98966516727957) (lf 98966516727957)) (node (lf 12684992669) (lf 1157554856539291668) (lf 12684992669) (lf 12684992669)) (lf 2105553) (lf 878294296514854936)) (node (node (lf 8117414157133615939732) (lf 7896134297435675148328) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 179226167328839) (lf 17248600134) (lf 179226167328839) (lf 179226167328839)) (lf 1957999) (lf 9371864802941729341456)) (node (node (lf 128105521160359) (lf 9372062982216054931510) (lf 128105521160359) (lf 128105521160359)) (lf 7583965201) (lf 1056893) (lf 7527082313574408159256))) (node (node (node (lf 5167521805) (lf 7896026204447548293148) (lf 5167521805) (lf 5167521805)) (node (lf 12148056213) (lf 107762944606220) (lf 12148056213) (lf 12148056213)) (lf 14832853205) (lf 3293515)) (node (node (lf 117658348617879) (lf 7896107270340352737310) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819325087) (lf 10805788698) (lf 12819325087) (lf 12819325087)) (lf 1876165) (lf 1144052856904466556)) (node (node (lf 122608365592731) (lf 9150503889449974857772) (lf 122608365592731) (lf 122608365592731)) (node (lf 119310502125765) (lf 17248878696) (lf 119310502125765) (lf 119310502125765)) (lf 9372026984762366017710) (lf 6346391613663047041048)) (node (node (lf 96218878664843) (lf 9150539933640156676168) (lf 96218878664843) (lf 96218878664843)) (lf 12544200349672429617172) (lf 3547567) (lf 8043618169236979400728))) (node (node (node (lf 113810124972175) (lf 8043708243428550230044) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639157) (lf 1157509776159227918) (lf 12416639157) (lf 12416639157)) (lf 6375989279) (lf 3539297)) (node (node (lf 50029859676187) (lf 9372062969021915398174) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564857) (lf 882796797234806822) (lf 1564857) (lf 1564857)) (lf 136905372803241) (lf 6862900443329807499280)) (node (node (lf 1315079681447624741) (lf 7600959373956556062766) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 120410416455883) (lf 945837291111350284) (lf 120410416455883) (lf 120410416455883)) (lf 16980287669) (lf 6420223625954293252120)) (node (node (lf 130304812884133) (lf 9372081013107238862932) (lf 130304812884133) (lf 130304812884133)) (lf 118211661586583) (lf 3490073) (lf 9150512885654113337368)))) (node (node (node (node (lf 303125) (lf 8043492070646436053020) (lf 303125) (lf 303125)) (node (lf 3288719405) (lf 1157516372826439688) (lf 3288719405) (lf 3288719405)) (lf 14564368537) (lf 3506473)) (node (node (lf 936845490254913672) (lf 6420241643651337650206) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 4094074925) (lf 738678859507204116) (lf 4094074925) (lf 4094074925)) (lf 106390194915959185433296928) (lf 3441021)) (node (node (lf 33537051025429) (lf 7822257249148155150376) (lf 33537051025429) (lf 33537051025429)) (node (lf 46734412161093) (lf 1157552660737228868) (lf 46734412161093) (lf 46734412161093)) (lf 139104127639725) (lf 8043564121643404345360)) (node (node (lf 126456052433063) (lf 8043681235024925491252) (lf 126456052433063) (lf 126456052433063)) (node (lf 100949364644900102929432590) (lf 882786898744475668) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1711438235534327868) (lf 7379481339386699038744))) (node (node (node (lf 92369178460297) (lf 6862963500321660567580) (lf 92369178460297) (lf 92369178460297)) (node (lf 1523894) (lf 88520618311692) (lf 1523894) (lf 1523894)) (lf 999920078253801626) (lf 3506497)) (node (node (lf 116560313417877) (lf 7379535385880762466334) (lf 116560313417877) (lf 116560313417877)) (node (lf 4228341815) (lf 738678859641421846) (lf 4228341815) (lf 4228341815)) (lf 1925349) (lf 927848735823216664)) (node (node (lf 17044242358287) (lf 6862972516317008347180) (lf 17044242358287) (lf 17044242358287)) (node (lf 1035941177416278210) (lf 1157555959674814538) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 69826438094895) (lf 9372062961325334003728)) (node (node (lf 8560118009301034123428) (lf 8043681238323460374586) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14027432137) (lf 2105597) (lf 6863008534118911098904))) (node (node (node (lf 3020136461) (lf 7527109337371195686940) (lf 3020136461) (lf 3020136461)) (node (lf 65424633159703) (lf 141300800765964) (lf 65424633159703) (lf 65424633159703)) (lf 14832804045) (lf 3457357)) (node (node (lf 31337759285257) (lf 7600977379558972555294) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819226783) (lf 1157518573728776228) (lf 12819226783) (lf 12819226783)) (lf 15638257863) (lf 7895891089861657165840)) (node (node (lf 8191210140627843104910) (lf 9371927868729675431980) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595147913) (lf 17248911468) (lf 128106595147913) (lf 128106595147913)) (lf 62129856946281) (lf 6862900447727854010392)) (node (node (lf 837765199746654346) (lf 8043708269816829296716) (lf 837765199746654346) (lf 837765199746654346)) (lf 14295802005) (lf 3408145) (lf 7822320290746845429784))) (node (node (node (lf 113811198828687) (lf 8855419025868775440412) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622761) (lf 765700456868823054) (lf 12416622761) (lf 12416622761)) (lf 14967070879) (lf 3457393)) (node (node (lf 87421711769739) (lf 7379481348182792060968) (lf 87421711769739) (lf 87421711769739)) (node (lf 1548473) (lf 1157554857747251238) (lf 1548473) (lf 1548473)) (lf 9150666052579048063144) (lf 7895918111459421437968)) (node (node (lf 98967590600869) (lf 9150485876150976970798) (lf 98967590600869) (lf 98967590600869)) (node (lf 120410416439435) (lf 738675003700232204) (lf 120410416439435) (lf 120410416439435)) (lf 138555109834932) (lf 7379454317788934766616)) (node (node (lf 1062952877965025444) (lf 9372026973210245202010) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 999917878962077846) (lf 3391773) (lf 8043744270026546003992)))) (node (node (node (node (lf 1677860873) (lf 9371657643955939688476) (lf 1677860873) (lf 1677860873)) (node (lf 7583703085) (lf 891801246032773128) (lf 7583703085) (lf 7583703085)) (lf 1794139) (lf 3326251)) (node (node (lf 46731190542357) (lf 8043555122140730982430) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107757) (lf 882794047583322132) (lf 8389107757) (lf 8389107757)) (lf 2105567) (lf 3359103)) (node (node (lf 51129237020685) (lf 7527172394363048755240) (lf 51129237020685) (lf 51129237020685)) (node (lf 1026932878649893058) (lf 909835987185123398) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 139104127590605) (lf 9371765723749927010320)) (node (node (lf 57727112224777) (lf 7896107283534492270646) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092566125297806) (lf 107762474844186) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 69826975227999) (lf 7895990173451506008088))) (node (node (node (lf 10403045515) (lf 6862972507520915324956) (lf 10403045515) (lf 10403045515)) (node (lf 1387141674136010772) (lf 141297310679052) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 8389369947) (lf 3227975)) (node (node (lf 47832447000599) (lf 7896044219945569435678) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309039) (lf 141297311465494) (lf 4228309039) (lf 4228309039)) (lf 128658297356482) (lf 900827138461597726)) (node (node (lf 52228882915343) (lf 8855220876281263800364) (lf 52228882915343) (lf 52228882915343)) (node (lf 44535120453701) (lf 1044950573076250706) (lf 44535120453701) (lf 44535120453701)) (lf 132507191861423) (lf 6420169582758764707864)) (node (node (lf 1400875) (lf 8043735281518988918842) (lf 1400875) (lf 1400875)) (lf 120410953392339) (lf 3252619) (lf 7822239225953552613400))) (node (node (node (lf 25840603766799) (lf 9150422815860589019164) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655861) (lf 141303082745868) (lf 3825655861) (lf 3825655861)) (lf 1826911) (lf 3424597)) (node (node (lf 84122774184073) (lf 9371873817837565493278) (lf 84122774184073) (lf 84122774184073)) (node (lf 516145) (lf 945846092506480676) (lf 516145) (lf 516145)) (lf 15503777959) (lf 6420169578360718196752)) (node (node (lf 270365) (lf 9372080991117006307372) (lf 270365) (lf 270365)) (node (lf 7969930299079227113608) (lf 2105462) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507192107241) (lf 7822131139562495524888)) (node (node (lf 24741897609229) (lf 9150666036628746534988) (lf 24741897609229) (lf 24741897609229)) (lf 65427317907539) (lf 3522833) (lf 9150485864056349065240))) (node (node (node (lf 9346855575561) (lf 9372026939125384740892) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622825) (lf 909815644944941070) (lf 16711622825) (lf 16711622825)) (lf 14966972575) (lf 3375481)) (node (node (lf 120407060603019) (lf 7600869298665473605672) (lf 120407060603019) (lf 120407060603019)) (node (lf 1515697) (lf 11141390374) (lf 1515697) (lf 1515697)) (lf 16040960235) (lf 7527028265980833103888)) (node (node (lf 1368103) (lf 8855364992568851546158) (lf 1368103) (lf 1368103)) (node (lf 100344237589254090412032012) (lf 11006148620) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 69827109511255) (lf 7895963151853741735960)) (node (node (lf 61026049810471) (lf 10805583884) (lf 61026049810471) (lf 61026049810471)) (lf 5973401625) (lf 3359007) (lf 9372062965723380514840))))) (node (node (node (node (node (lf 106505) (lf 6641539521041959993372) (lf 106505) (lf 106505)) (node (lf 131403519221927) (lf 141296371073032) (lf 131403519221927) (lf 131403519221927)) (lf 8120901657) (lf 3211559)) (node (node (lf 26939175837705) (lf 6862945487022662680606) (lf 26939175837705) (lf 26939175837705)) (node (lf 12550758555) (lf 1157555955648282638) (lf 12550758555) (lf 12550758555)) (lf 761945) (lf 3506553)) (node (node (lf 120409073868939) (lf 9371756729744811786280) (lf 120409073868939) (lf 120409073868939)) (node (lf 2105505) (lf 1157554858015686698) (lf 2105505) (lf 2105505)) (lf 15772246187) (lf 7600833256674315042832)) (node (node (lf 100617059377319) (lf 9298239972726016966702) (lf 100617059377319) (lf 100617059377319)) (node (lf 1062970472298815684) (lf 115456640434188) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 13872528070710259417144) (lf 9371702677753190219800))) (node (node (node (lf 22541666230281) (lf 7379454319987958022172) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702697) (lf 1157552656710696968) (lf 11879702697) (lf 11879702697)) (lf 121510733373595) (lf 3391797)) (node (node (lf 117108525703317) (lf 8043564129339985739806) (lf 117108525703317) (lf 117108525703317)) (node (lf 16980091067) (lf 1157540562887917588) (lf 16980091067) (lf 16980091067)) (lf 1777873) (lf 3506559)) (node (node (lf 85837127663781805736230924) (lf 9150485872852442087464) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1468220762757857351) (lf 1157555959406379078) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 9298240007368016167084) (lf 8043681215233716191248)) (node (node (lf 92919941079177) (lf 9371909859828724056118) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436448785) (lf 111063828348996) (lf 5436448785) (lf 5436448785)) (lf 1153061708313116862) (lf 9371729699350954491928))) (node (node (node (lf 13624500363) (lf 9371729701549977747484) (lf 13624500363) (lf 13624500363)) (node (lf 1482901) (lf 141298384551948) (lf 1482901) (lf 1482901)) (lf 8389369933) (lf 3457353)) (node (node (lf 118208171548823) (lf 9371783745845017919518) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341855) (lf 1157554856941944858) (lf 8523341855) (lf 8523341855)) (lf 1941733) (lf 1144026468625399884)) (node (node (lf 86441664234464075638292494) (lf 8043618180232095678508) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 99135164195684672269221896) (lf 17248698450) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 131407143362735) (lf 8043483061248158040088)) (node (node (lf 163831125213227) (lf 9372026955618059157562) (lf 163831125213227) (lf 163831125213227)) (lf 102762089264516544363790356) (lf 3449251) (lf 7379535382582227583000))) (node (node (node (lf 1216014783430770703) (lf 7600977378459460927516) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825541145) (lf 1318924) (lf 3825541145) (lf 3825541145)) (lf 8523604055) (lf 3440993)) (node (node (lf 7969822190145161560200) (lf 9298140884738121613342) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1056825) (lf 17248321572) (lf 1056825) (lf 1056825)) (lf 128108608430249) (lf 6198817656675055681552)) (node (node (lf 1319065) (lf 9297996778346138517550) (lf 1319065) (lf 1319065)) (node (lf 181424653697099) (lf 882786895388639244) (lf 181424653697099) (lf 181424653697099)) (lf 16980582613) (lf 9297870665461944008728)) (node (node (lf 90673421238059478307651620) (lf 9372081009808703979598) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 52232641372183) (lf 3408153) (lf 7896134288639582126104)))) (node (node (node (node (lf 172045) (lf 7600770212876601507868) (lf 172045) (lf 172045)) (node (lf 8781505959783715651750) (lf 1157509775756574728) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14564384921) (lf 3326247)) (node (node (lf 82209907429036952849072136) (lf 7895963155152276619294) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124077) (lf 725162013311025172) (lf 4094124077) (lf 4094124077)) (lf 1056857) (lf 3375485)) (node (node (lf 981886983818403978) (lf 8043600163634562908200) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1663171) (lf 17248370730) (lf 1663171) (lf 1663171)) (lf 62129722466349) (lf 7527055287578597376016)) (node (node (lf 1035927981531660455) (lf 8043618184630142189620) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 61028197556239) (lf 7231817312605183361044) (lf 61028197556239) (lf 61028197556239)) (lf 1153058409375531192) (lf 6641611576436974796824))) (node (node (node (lf 110511187435657) (lf 9150341751067296202780) (lf 110511187435657) (lf 110511187435657)) (node (lf 12550856885) (lf 10805641224) (lf 12550856885) (lf 12550856885)) (lf 999920078253867210) (lf 3408193)) (node (node (lf 116558702772373) (lf 7600869293167915466782) (lf 116558702772373) (lf 116558702772373)) (node (lf 16980091053) (lf 1071945231933227028) (lf 16980091053) (lf 16980091053)) (lf 1712289) (lf 878297595049787416)) (node (node (lf 990895282853224602) (lf 9372026945722454507560) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 118211393167559) (lf 1044946175029739594) (lf 118211393167559) (lf 118211393167559)) (lf 69826572574799) (lf 7896134284241535614992)) (node (node (lf 128104447402121) (lf 9372080996614564446262) (lf 128104447402121) (lf 128104447402121)) (lf 14027448525) (lf 1056889) (lf 7600869289869380583448))) (node (node (node (lf 24740957921293) (lf 8043600157037493141532) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 141300398063628) (lf 1499191) (lf 1499191)) (lf 14832853197) (lf 3342667)) (node (node (lf 963870386419859607) (lf 8043681222930297585694) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 17114325179) (lf 17248239642) (lf 17114325179) (lf 17114325179)) (lf 1876133) (lf 5829855753602429288464)) (node (node (lf 7010483411371519295630) (lf 9371864818334892130348) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 128106595147973) (lf 1157555961956515948) (lf 128106595147973) (lf 128106595147973)) (lf 8855513644349823500462) (lf 6420178589958019465240)) (node (node (lf 102815948431499) (lf 9372026963314640552008) (lf 102815948431499) (lf 102815948431499)) (lf 14295916741) (lf 3383707) (lf 9297996766251510611992))) (node (node (node (lf 96217938911371) (lf 9371873816738053865500) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639145) (lf 738678859104550926) (lf 12416639145) (lf 12416639145)) (lf 8523603999) (lf 3375473)) (node (node (lf 50031738724379) (lf 9372080983420424912926) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564849) (lf 891803996489564198) (lf 1564849) (lf 1564849)) (lf 132506789159081) (lf 7379409277394614468624)) (node (node (lf 99517413531813) (lf 7822320302841473335342) (lf 99517413531813) (lf 99517413531813)) (node (lf 113813212455051) (lf 1071938082556772364) (lf 113813212455051) (lf 113813212455051)) (lf 15369674933) (lf 6641584554839210524696)) (node (node (lf 846773498580123812) (lf 9372026971011221946454) (lf 846773498580123812) (lf 846773498580123812)) (lf 999917878962176198) (lf 3522841) (lf 9298086838244058185752)))) (node (node (node (node (lf 565269) (lf 8855148809891132719132) (lf 565269) (lf 565269)) (node (lf 3288719377) (lf 765700456466169864) (lf 3288719377) (lf 3288719377)) (lf 16711885001) (lf 3195179)) (node (node (lf 1220629) (lf 6862963501421172195358) (lf 1220629) (lf 1220629)) (node (lf 4094074909) (lf 747686058761961492) (lf 4094074909) (lf 4094074909)) (lf 1827037) (lf 3473789)) (node (node (lf 51129237069845) (lf 7896044225443127574568) (lf 51129237069845) (lf 51129237069845)) (node (lf 117111747322053) (lf 1157554859760517188) (lf 117111747322053) (lf 117111747322053)) (lf 139104396091597) (lf 8855220860888101011472)) (node (node (lf 1384489) (lf 9372026952319524274228) (lf 1384489) (lf 1384489)) (node (lf 131405532717199) (lf 107762072190996) (lf 131405532717199) (lf 131405532717199)) (lf 14020102025498287898684) (lf 7527055291976643887128))) (node (node (node (lf 109961364504713) (lf 8043555121041219354652) (lf 109961364504713) (lf 109961364504713)) (node (lf 1482805) (lf 81372517662732) (lf 1482805) (lf 1482805)) (lf 1810525) (lf 3522881)) (node (node (lf 1237015) (lf 7527109338470707314718) (lf 1237015) (lf 1237015)) (node (lf 4228341807) (lf 747686058896179222) (lf 4228341807) (lf 4228341807)) (lf 1876163) (lf 878294296783290396)) (node (node (lf 34636696870935) (lf 7527055302971760164908) (lf 34636696870935) (lf 34636696870935)) (node (lf 1035945575462789314) (lf 111061479899210) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 132507192058063) (lf 9372080975723843518480)) (node (node (lf 8560118005452542083208) (lf 9150485882748046737466) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 16174948553) (lf 2105593) (lf 7379517368183718068248))) (node (node (node (lf 5167620109) (lf 7822257242551085383708) (lf 5167620109) (lf 5167620109)) (node (lf 12282290327) (lf 115459526115340) (lf 12282290327) (lf 12282290327)) (lf 14832803997) (lf 3490125)) (node (node (lf 84628054252200188107210772) (lf 8043699237328807100446) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17114325167) (lf 882795697723179044) (lf 17114325167) (lf 17114325167)) (lf 15638257831) (lf 9371630615761105649680)) (node (node (lf 8191210140627843072142) (lf 9150666019036560490540) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107132035269) (lf 15973228654) (lf 128107132035269) (lf 128107132035269)) (lf 111225898279995991998988336) (lf 7379409281792660979736)) (node (node (lf 1053944578930204810) (lf 8855365009061525962828) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 8117540287063797563540) (lf 3440913) (lf 7896107267041817853976))) (node (node (node (lf 783713206245908618) (lf 9150566931048665137180) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416622745) (lf 882794047180668942) (lf 12416622745) (lf 12416622745)) (lf 14967038159) (lf 3482023)) (node (node (lf 102815008792731) (lf 7600842277067709333544) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548465) (lf 1071947981584711718) (lf 1548465) (lf 1548465)) (lf 8855486620552901755048) (lf 8043492064049366286352)) (node (node (lf 125355869667493) (lf 7600977388355065577518) (lf 125355869667493) (lf 125355869667493)) (node (lf 1679437) (lf 882790193923571724) (lf 1679437) (lf 1679437)) (lf 138553767657652) (lf 7527028270378879615000)) (node (node (lf 1433647) (lf 9372063014101892137072) (lf 1433647) (lf 1433647)) (lf 1777753) (lf 3440925) (lf 9150548914451132366872)))) (node (node (node (node (lf 2751602697) (lf 6420223628153316507676) (lf 2751602697) (lf 2751602697)) (node (lf 3288670225) (lf 1157533965012746248) (lf 3288670225) (lf 3288670225)) (lf 51133398278171) (lf 3391789)) (node (node (lf 3556974613) (lf 9371720695450234617886) (lf 3556974613) (lf 3556974613)) (node (lf 8389107741) (lf 1157532866306408468) (lf 8389107741) (lf 8389107741)) (lf 1826977) (lf 3383707)) (node (node (lf 85835946946058649289785356) (lf 7600959370658021179432) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1026937276696404162) (lf 945864784204152902) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 139104127590573) (lf 7600896307069098344464)) (node (node (lf 89464347826477860678582280) (lf 8043681236124437119030) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8781650092566125265038) (lf 107763145932836) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 14093889002893308837950) (lf 8043564126041450856472))) (node (node (node (lf 11476787339) (lf 7527055294175667142684) (lf 11476787339) (lf 11476787339)) (node (lf 11363464596172608667668) (lf 141297579147276) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241869853) (lf 3342663)) (node (node (lf 47832447049751) (lf 8043618172535514284062) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309023) (lf 10805755926) (lf 4228309023) (lf 4228309023)) (lf 15906709733) (lf 900827139535339566)) (node (node (lf 52231030431771) (lf 9297942734051098345516) (lf 52231030431771) (lf 52231030431771)) (node (lf 57729259987013) (lf 1157552661676752978) (lf 57729259987013) (lf 57729259987013)) (lf 140203773485263) (lf 6862891440528599253016)) (node (node (lf 32438747504683) (lf 8855419042361449857082) (lf 32438747504683) (lf 32438747504683)) (lf 981902380739748034) (lf 3285391) (lf 7896026202248525037592))) (node (node (node (lf 43432789811215) (lf 9297996768450533867548) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655833) (lf 130852689133580) (lf 3825655833) (lf 3825655833)) (lf 6376087639) (lf 3359067)) (node (node (lf 6789122479188201341064) (lf 8043735266125826129950) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 499769) (lf 1044925284308811812) (lf 499769) (lf 499769)) (lf 1908841) (lf 6862891436130552741904)) (node (node (lf 270361) (lf 7379508373079091216430) (lf 270361) (lf 270361)) (node (lf 8560262142083443769480) (lf 693635708220506124) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9445818464107209818288) (lf 7895918115857467949080)) (node (node (lf 59926403964965) (lf 9372026965513663807564) (lf 59926403964965) (lf 59926403964965)) (lf 52232641470487) (lf 3211543) (lf 9298059816646293913624))) (node (node (node (lf 26939175854093) (lf 9372062967922403770396) (lf 26939175854093) (lf 26939175854093)) (node (lf 16711622809) (lf 1157536164438687758) (lf 16711622809) (lf 16711622809)) (lf 17114587295) (lf 3408249)) (node (node (lf 120409073885339) (lf 7822230227550390878248) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515681) (lf 17248337958) (lf 1515681) (lf 1515681)) (lf 15906726091) (lf 7895963147455695224848)) (node (node (lf 1324087980348211239) (lf 9298086850338686091310) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 100344827939109294114897932) (lf 882796790993436684) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 69827109511223) (lf 8043537104443686584344)) (node (node (lf 34637770743823) (lf 91270270689318) (lf 34637770743823) (lf 34637770743823)) (lf 8120901717) (lf 3408159) (lf 9372080980121890029592))))) (node (node (node (node (node (lf 172041) (lf 6862900449926877265948) (lf 172041) (lf 172041)) (node (lf 131404458746023) (lf 725157614459142152) (lf 131404458746023) (lf 131404458746023)) (lf 14564384981) (lf 3227943)) (node (node (lf 44531361882121) (lf 7379454321087469649950) (lf 44531361882121) (lf 44531361882121)) (node (lf 855787295844155546) (lf 88520216461326) (lf 855787295844155546) (lf 855787295844155546)) (lf 761937) (lf 3539321)) (node (node (lf 837756402579759242) (lf 7379517376979811090472) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 9445588753034933305504) (lf 1071950180607967274) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1941613) (lf 9371720687753653223440)) (node (node (lf 127005338443943) (lf 9372026949020989390894) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695823) (lf 14093533196) (lf 1695823) (lf 1695823)) (lf 13872528070710259286072) (lf 6420241640352802766872))) (node (node (node (lf 40133852274697) (lf 7600815248872875294748) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686383) (lf 1157554855733985288) (lf 16174686383) (lf 16174686383)) (lf 122610245066907) (lf 3424565)) (node (node (lf 117110136316053) (lf 8855220868584682405918) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058221) (lf 1044923634168954900) (lf 12685058221) (lf 12685058221)) (lf 2105561) (lf 3539327)) (node (node (lf 103914386186389) (lf 9298059825442386935848) (lf 103914386186389) (lf 103914386186389)) (node (lf 179225630408775) (lf 108862456643654) (lf 179225630408775) (lf 179225630408775)) (lf 9298240007368015970476) (lf 9371846788543219826704)) (node (node (lf 128104447402149) (lf 9371927874227233570870) (lf 128104447402149) (lf 128104447402149)) (node (lf 7583965257) (lf 115461874925636) (lf 7583965257) (lf 7583965257)) (lf 2105473) (lf 6715425574329711493144))) (node (node (node (lf 909820593553129611) (lf 6862999529118679597084) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 103915996881045) (lf 93469293232140) (lf 103915996881045) (lf 103915996881045)) (lf 6241755165) (lf 3490121)) (node (node (lf 118209782161559) (lf 7600959365160463040542) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325111) (lf 1157555956453589018) (lf 12819325111) (lf 12819325111)) (lf 15906676933) (lf 1144031966183538774)) (node (node (lf 86441664369572614550798358) (lf 7600977387255553949740) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 99135754527527676485861384) (lf 1157554862176436328) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 140203773255855) (lf 9371648634557661675544)) (node (node (lf 163831125229611) (lf 9372062984415078187066) (lf 163831125229611) (lf 163831125229611)) (lf 12544200349672429731860) (lf 3482023) (lf 7600896311467144855576))) (node (node (node (lf 96216999387275) (lf 8043699236229295472668) (lf 96216999387275) (lf 96216999387275)) (node (lf 8120639529) (lf 2105356) (lf 8120639529) (lf 8120639529)) (lf 6376054815) (lf 3490145)) (node (node (lf 1269787) (lf 9371927861033094037534) (lf 1269787) (lf 1269787)) (node (lf 96718788214909369626001440) (lf 765703206922960934) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 128108474212521) (lf 6346391609265000529936)) (node (node (lf 1319057) (lf 9371783754641110941742) (lf 1319057) (lf 1319057)) (node (lf 181425459003467) (lf 891794094777597964) (lf 181425459003467) (lf 181425459003467)) (lf 16980582581) (lf 9371657641756916432920)) (node (node (lf 90673421238059478307602444) (lf 9372026969911710318676) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 65427317907479) (lf 3424537) (lf 8043708241229526974488)))) (node (node (node (node (lf 303117) (lf 7822131141761518780444) (lf 303117) (lf 303117)) (node (lf 8781505959783715651726) (lf 738678858701897736) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 14564368585) (lf 3424553)) (node (node (lf 82209907429036952849055752) (lf 8043537107742221467678) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124061) (lf 725164212334313492) (lf 4094124061) (lf 4094124061)) (lf 729121) (lf 3391869)) (node (node (lf 1286173) (lf 9371765736944066543656) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 891820489163980868) (lf 1728707) (lf 1728707)) (lf 68726792233005) (lf 7600842263873569800208)) (node (node (lf 126455515512999) (lf 7822320306140008218676) (lf 126455515512999) (lf 126455515512999)) (node (lf 61028197523471) (lf 7231862348601457147924) (lf 61028197523471) (lf 61028197523471)) (lf 1711438235534458972) (lf 6715398552731947221016))) (node (node (node (lf 110512261177481) (lf 9371702679952213475356) (lf 110512261177481) (lf 110512261177481)) (node (lf 1491124) (lf 88520215609356) (lf 1491124) (lf 1491124)) (lf 8191345281055680184474) (lf 3440961)) (node (node (lf 954862087519273109) (lf 8043591150937750011934) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16980091037) (lf 88520619114516) (lf 16980091037) (lf 16980091037)) (lf 9445732885817342951584) (lf 878300893584719896)) (node (node (lf 990895282853224596) (lf 9372062974519473537064) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 127007486189767) (lf 1157554860163170378) (lf 127007486189767) (lf 127007486189767)) (lf 69826572574767) (lf 8043708236831480463376)) (node (node (lf 128104447385737) (lf 7822320309438543102010) (lf 128104447385737) (lf 128104447385737)) (lf 14027448521) (lf 1056881) (lf 7896017195049270280216))) (node (node (node (lf 42333143965709) (lf 9371765730346996776988) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424767508503) (lf 108862456250380) (lf 65424767508503) (lf 65424767508503)) (lf 16980353243) (lf 3375437)) (node (node (lf 1253401) (lf 9150485867354883948574) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 747687708901818404) (lf 12819292335) (lf 12819292335)) (lf 15369543845) (lf 6198790635077291409424)) (node (node (lf 8191075032088930599054) (lf 8855364991469339918380) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 110514274869385) (lf 141303082827884) (lf 110514274869385) (lf 110514274869385)) (lf 9372026984762365821102) (lf 6641539518842936737816)) (node (node (lf 129204227498123) (lf 9372062992111659581512) (lf 129204227498123) (lf 129204227498123)) (lf 117112149942421) (lf 3244303) (lf 7527172385566955733016))) (node (node (node (lf 113810124955787) (lf 8043735265026314502172) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416639129) (lf 747686058359308302) (lf 12416639129) (lf 12416639129)) (lf 14967070935) (lf 3408241)) (node (node (lf 50031738740763) (lf 7527046293573482151976) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564833) (lf 909818394999078950) (lf 1564833) (lf 1564833)) (lf 136904835670185) (lf 7526983229984559317008)) (node (node (lf 125905692598437) (lf 7896107279136445759534) (lf 125905692598437) (lf 125905692598437)) (node (lf 120410282221707) (lf 81371779465228) (lf 120410282221707) (lf 120410282221707)) (lf 138555109966036) (lf 6715371531134182948888)) (node (node (lf 8707709976289488486564) (lf 9372062999808240975958) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8191327264458147414166) (lf 3195163) (lf 9371873814539030609944)))) (node (node (node (node (lf 565285) (lf 9150296715071022415900) (lf 565285) (lf 565285)) (node (lf 7583703087) (lf 882794046778015752) (lf 7583703087) (lf 7583703087)) (lf 14564270233) (lf 3244331)) (node (node (lf 1946361877) (lf 7379472335485979164702) (lf 1946361877) (lf 1946361877)) (node (lf 8389107765) (lf 1157516373631746068) (lf 8389107765) (lf 8389107765)) (lf 1827033) (lf 3506557)) (node (node (lf 33537051025421) (lf 8043618178033072422952) (lf 33537051025421) (lf 33537051025421)) (node (lf 125907840344261) (lf 13154656324) (lf 125907840344261) (lf 125907840344261)) (lf 139104396091565) (lf 9371729694952907980816)) (node (node (lf 22542605918217) (lf 9372080995515052818484) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297862) (lf 7231862351899992031258) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 14020102025498287898684) (lf 7600842268271616311320))) (node (node (node (lf 109962438246537) (lf 9297933718055750565916) (lf 109962438246537) (lf 109962438246537)) (node (lf 11363464596172608667668) (lf 141297176444940) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241869909) (lf 3547567)) (node (node (lf 30238650343447) (lf 7600896314765679738910) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341791) (lf 945844442500841494) (lf 4228341791) (lf 4228341791)) (lf 1925351) (lf 981891931620196380)) (node (node (lf 52228882915351) (lf 7600842279266732589100) (lf 52228882915351) (lf 52228882915351)) (node (lf 1035945575865442498) (lf 13557309514) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 140203907735759) (lf 5829873772398985314328)) (node (node (lf 8560118009301034123400) (lf 8043699252721969889338) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1728595) (lf 2105585) (lf 7527091320773662916632))) (node (node (node (lf 42334217805837) (lf 8043618171436002656284) (lf 42334217805837) (lf 42334217805837)) (node (lf 855785096552431766) (lf 141301337702412) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738461) (lf 3359055)) (node (node (lf 84628054252200188107210760) (lf 8043708244528061857822) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325151) (lf 891802896977936420) (lf 17114325151) (lf 17114325151)) (lf 16040911047) (lf 5829873768000938803216)) (node (node (lf 1318945) (lf 9372026947921477763116) (lf 1318945) (lf 1318945)) (node (lf 128106595131529) (lf 17248927854) (lf 128106595131529) (lf 128106595131529)) (lf 111225898279995991730552880) (lf 7526983234382605828120)) (node (node (lf 1053944579064422538) (lf 9298086866831360507980) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 1761367) (lf 3457297) (lf 8043681219631762702360))) (node (node (node (lf 927828394321764490) (lf 9298140883638609985564) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16711622837) (lf 891801246435426318) (lf 16711622837) (lf 16711622837)) (lf 14967038111) (lf 3506545)) (node (node (lf 120407194837147) (lf 6715425583125804515368) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548449) (lf 1157555957258895398) (lf 1548449) (lf 1548449)) (lf 9150666052579047833768) (lf 6346436645261274316816)) (node (node (lf 125356406538405) (lf 9371864819434403758126) (lf 125356406538405) (lf 125356406538405)) (node (lf 42336231399437) (lf 882795691481792524) (lf 42336231399437) (lf 42336231399437)) (lf 1135043460841767092) (lf 7600815246673852039192)) (node (node (lf 26941189349391) (lf 9372081028500401651824) (lf 26941189349391) (lf 26941189349391)) (lf 5973401685) (lf 3473693) (lf 9371909843336049639448)))) (node (node (node (node (lf 4899086345) (lf 6641584557038233780252) (lf 4899086345) (lf 4899086345)) (node (lf 7583703081) (lf 909815644542287880) (lf 7583703081) (lf 7583703081)) (lf 52232909840411) (lf 3440941)) (node (node (lf 46732801155093) (lf 6862972508620426952734) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107381) (lf 891801246838079508) (lf 12685107381) (lf 12685107381)) (lf 1810649) (lf 3408255)) (node (node (lf 85837127537679366701088780) (lf 7822320299542938452008) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1026937276964839618) (lf 1157540566243360838) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 130307497500845) (lf 8043618164838932889616)) (node (node (lf 89464347826477860678565896) (lf 9371846809433940754486) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5436465225) (lf 115459727441956) (lf 5436465225) (lf 5436465225)) (lf 14093889002892771967038) (lf 8855220865286147522584))) (node (node (node (lf 13624270987) (lf 7600842270470639566876) (lf 13624270987) (lf 13624270987)) (node (lf 12685058213) (lf 90170758299660) (lf 12685058213) (lf 12685058213)) (lf 6241820749) (lf 3375433)) (node (node (lf 1252030385236410391) (lf 8855274911780210950174) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8523341879) (lf 747686059164614682) (lf 8523341879) (lf 8523341879)) (lf 1908965) (lf 927848737299611694)) (node (node (lf 34636696838159) (lf 9371729710346070769708) (lf 34636696838159) (lf 34636696838159)) (node (lf 40136939708425) (lf 1157554860700041298) (lf 40136939708425) (lf 40136939708425)) (lf 140203773485231) (lf 7379400274593406222360)) (node (node (lf 1342104577880981547) (lf 9150566947541339553850) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 117661972979906) (lf 3318163) (lf 8043600154838469885976))) (node (node (node (lf 43433863553039) (lf 9371783744745506291740) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639543) (lf 141303216979980) (lf 8120639543) (lf 8120639543)) (lf 6376087631) (lf 3318163)) (node (node (lf 7969714099905612644488) (lf 8043744273325080887326) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 499761) (lf 1157552658589745188) (lf 499761) (lf 499761)) (lf 66528037642313) (lf 7600761199080276983824)) (node (node (lf 270353) (lf 7600896323561772761134) (lf 270353) (lf 270353)) (node (lf 8560262142083443753096) (lf 738671705165299724) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9445818464106941382832) (lf 8043492068447412797464)) (node (node (lf 59926403964941) (lf 9298276018015710412876) (lf 59926403964941) (lf 59926403964941)) (lf 65426781003847) (lf 3227927) (lf 9371846792941266337816))) (node (node (node (lf 44531361898509) (lf 9372080982320913285148) (lf 44531361898509) (lf 44531361898509)) (node (lf 1531963) (lf 945844441963970574) (lf 1531963) (lf 1531963)) (lf 778333) (lf 3424633)) (node (node (lf 102815008776331) (lf 7896017203845363302440) (lf 102815008776331) (lf 102815008776331)) (node (lf 2105529) (lf 882798996258062378) (lf 2105529) (lf 2105529)) (lf 15906726059) (lf 8043537100045640073232)) (node (node (lf 161631296618535) (lf 8855419035764380090414) (lf 161631296618535) (lf 161631296618535)) (node (lf 8707854109071898132676) (lf 93466407550988) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 66528440148023) (lf 8855193843688383250456)) (node (node (lf 61026049810447) (lf 93469293944874) (lf 61026049810447) (lf 61026049810447)) (lf 5973385241) (lf 3490079) (lf 6198817663272125448220))))))
set_option maxRecDepth 524288 in
private def p20541 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6c00f80e702660634468814d0e9e0bd4174813300360064002800b000e057c041801f01ce0634468814d0e6e058c612875b025a10d4228845708b21d7c3ab876505c216ac2c986930d2a17142e3865b0ca60f24210837a87730fdc1dc8493078a30ae3318c298d221962333c5c90cce124a610c2c918421d4a170c43f05ea0ac40a680190016001c0af80830036007c0738133031a2344170828b0ea603c416382cd0bde1d443b385b90bba03041fb84650b02309e24986610b9a1a6c2ce4c2585ea0ba4099801b0032002c003815f0106007c073818d11a2053439b8c2382c611540964c2185620b3c16a87510ece307e2d48c0685eb04cc00d801900120014005800702be020c040801d003e039c0c688d1029a1cdc0b1874905ea0aa460f812b08ae11645ff87570eca1d2c14d8654983f091417a4c1d887e1434311461f8b6616d42db87650ec61d84220829b07fa142c1e581e70cb61a0430f4c1b89ce0c7a345c31517aa2e3a17ac1330036006400480050016001c0af80830102007400f80e7031a23440a6874f0eaa1d2439b868b05120bd415582af0e961d9432a87570766306460d8315062e05e40dc84ef0aed306e5bb835f09ce05e260cc3f508121054207875d0ec61d6c13184410d751956222850f0c47079c1be86230cd21952345c15f0102006c099818d00320024002800b000e020c00e801f01ce23440a6874f0d161cdc0b18749060e08a4115874b0ec20a4c2d7812d086a115c22c87570eca143c0f385970c4219d434a4c1785ce25dc60ac62b18271a7434d4c11881e02c2345c0070012169c2d885b30b6a1d9c3b28763052e098c11e86250b8618b417382b9057e03c405f85ef0d161772607c5a70b6216cc2da87670eca1d8c1618c0d852e098c44b414d8032002c003815f0106006c00f80e70266063446880b500b205840a6814f05a60ba424a847b025a2f2a605c79300be1f42604c57d0b021fd2603c28b04b6225a602c7a500be1fba5f7c78f00be1ee25f5c30900052f9e3c6805f0f592f2e39d805f0e81234605a805902ca03745e983f5092e127c2098417083210340a788cb1192233c40480a31156098c35d844111a20abc0964897847a0b9c31286910c591aee2d683cb0cb2170c331867d09260f9c2c341fd8452089444b8bdd052608f431286270b861714316861f05ce07f40f1423f89820c720c6cbcb0266039c05a801f00360074040815f00b2001c00580050012006411f82eb17d2043c0c6874904e602ac5af81a316c1063617e82fb05e6043c05a827504f209bc5f78885110e105c06f80b3031a05cc5fc418d96f605dc25884c9099e07c45be81c9031908fe00c8009000a002c003815f0106007400d801f179602d45f3823f02661aec5f58b71021e3004601c0ad04962fe61e98b7697d7006c00c80b517ce04cc00e8009000a002c003815f0106007c5e5823f0d761d240878beb02da2d7c5bb8bf787a602b25f5c019003602d45f3813300120014005800702be020c00e801f179608fc35d810f01562dc235dc2ef021e02d406e8bd307ea104c20b8419081a02cc35d88871196232446784430b5a147c44b829917ed147e17682e902da2ddc0f9831d0a3e0c6211fc133047d2f562668178847f043c5f5874917f230046018a3716be28cc5b0823f17a9300e1208b7a980302ac5b28b5f099e05e25fcc22917f22ffc0558a3716be28cc0f4830697ff08a4153816d17fb290451f830697f308a45fc8bfb84520a9c0b681ec97f302ac51b8a33060e0a841184beb821e02d45e98beb07ea104c20b8419081a225c46588c9119e0a6422185ad17ef04942f985f50b861714331865b07b20f12244c29509112b8e5718ae5060d2fd60b28bd3094e0c1a5f9c12517e308f42fa8bed8d02189a5f5c16517da03725f3c0e700b205840a680e717ce03b45f54bef851e096413a827904de22044418489856608de244823697db05945e984a70826105c0598887054e08a41834beb85de01640a782d3092e11cc23d8bd30f3a017c3f34be982c205325f3c2ef00b2053c16582d3092e11ec5e98be58f8e017c3c84be38bf20b9c5f0c5c90c652a5e54a8a97060d2f7e3c180e3124d2ba65738ae9060d2f7645080e30e992f6e122823097b309040554bb986ca2ee40e24bd7848608ba5eac1a1060d038e0b2841701c52f4e0b280e297a3136c19b4bcf89ae12ea5e6c26b04ad2f2e00e801b026616f40028b8887bb133c25d43d987ba0f642494bc987a20f022dec2530b7916862d484690b4125de2d485a08c1316ac22482e7024a18b434885f28bc30b9c33986750c6116f605f85e10b7a18240c04657848609145af461b8d3a195a244c6250c4e170c2e2862d0bea0b9c24481248c0716dc2d985b11312261c2848976838f07e40e346018c02180a2e0c5c10c352ec65d88326978f17043064bc58c1a0cac5e1c5c10c792f0626584ba977f080c0c14bbd896216dc2da84ab094e134c1ad84f88d130f342b746018d1218025ddc5b50b660f442b749858b6a16cc1218570927b16dc2d9898512792ee630c8bb78cbe192a5dac1e114912ece1b4832b176318e43244baf83b2070a4c2c5b70b6614342878984927b24f4284893a8cf316d42d985708c731a2c31c46178cf2185a4a4c1df06f225225d6c18317571854302c68b0c09) (ReplayFast.packedGroup 6 0x2fc174816103a612540a5812c83a7006c06f80bf05a60024003815f01020b2c5f282d117de0b5c60285a905662f9c00f8c0b02620bc40b080b500b2002c002814f01e603dc1408409082a3024207840917ca2e045bc8309069605b41de8b8303d6074c5c28b7f07c206f43cd4281980a2fbc31282810c120ecc2be82e196de02a45c08b7906120b82140c4af02520d8a098c0bf05960ac406f80f1003600740af8007000a04c439c82810ee104c605f82d305a20b2c17882ed0562037c0b0813101e202d400f801b0102057c02c8007000a006424486290f6211ec2de814e8f630b5c16982d105960bb415887fa8c531cfc3e28281851e04742f885cd0c520a022dec5bd081e001c0058005001202b43d8810d0cae0ebc1cc830d06d62d941708b5e8b7b0ebc25780070016001440e83af0036007400580050032010c2ee839909ca0d340c98b810b7a2df240ec363021a112c05647fb82be2fbc6058c0517ca2f2c2d4828f023a17cc2e1862d05ce097c30484ef048606e2304c7eb00be1e82244c0bf05ae0b4c16882cb05da037c00f801b0102057c02c8007000a002424487cd08f618223e6c81d0fbd182605a81610c12053a3d8c3af00862d943d5c34b07311e2e186836b16be2d940b7831e8caf0c2c0014609800e002c00280190c1117761d785dd06b918261d780ab06c6010c5b28399069a17761978193036d12260af8bef17ca2f2c5f381a984b6122205fc0df02c202d400f801b003a020c0af8059000e002c00c8be902aa125424b8499093611cc23b847b08fa02fc07980f504620aa40d487850efa1dec2d4837b0ef216e6054812e83530aa418380b5044a302c119825703520ee6001830b06b90d8e5f58b64817f02fc00380050012195a170c171063d09261248b5e83d71e1c02f878a817f02d402c816102aa11f423b847308b6037c078801b003a020c0af800700160014004801905c20ab405f876d0e721e043be877b052a07aa156c5a90b5a1fea0f5c43d023a0fe41dc414d8b9619aa05fc009000a002c00380df00b202d45f4816102aa126c0a680190106020400e801b01e20b8423e847b08ee11cc24c8497092a04c40af80ab021a0004020804318022d945af8a3516c62da40ec822902de0c1c14482ad03d60e0c18d83630cba2f2c304811d049a17cc05f85c30bba18b42dc86150386071402f82b50fd6098c173465d8416069c0c3833706b918260af8bef180a2f2c12d82b3057e18243e643638f621eb41b187aa85c302d402c816102aa11f423b847308b6057c170876d0e721e143be877b052a04742d4843d084717c42f985cd0b86197433183d908450b8602c816102aa11ec23b84730936126424b849517d20534170481d8b5217ba312c4ef0b1917be3da87a905661f12170c0ab021a00040218c0116ca2d7c114816f060e07ac1c1831b09de06dc5e8835c829b0584600822905420c1a06fc16101e202d400f801d0102020c0af8059000e002c00280090032053412c82eb05f609d413c826f04fa2fa40aa845b092e11cc23b847b08fa037c31282e101ea02942f7881d05662434485837b1211207648a891706f6244a2f7c90111fa0dec47f42e1803a18940788059000e001400482e10bde0104105820f09b20642312c5a90b5a24ba2f7c0f1003a0204041815f000e001400485ef0c4a0474414881f104220b435ac3f904a1189600380090be617d42e185c50c5a189c173823d120a0afc47b45ef8bde1ad400146238b8a19fa2f7c2951202240c47f843d07f20f1608f83b9892617cc348866285c3057c17083b9052a2fc408e43b9904e017c40e42e191e2017c47d414d82c202d406e8bd3092e104c20b8419081a053c0aa82b105960b4416982d705c203dc05183b9078a05342d485ad139d05362f78437029a2644603899a8bdf264c603899c878b272c4c789990b5a301a1dcc9b50b5a26bc4d889b306f710dc0a642e185620b844888925120e209414785ad04be0bd65f1811c85c302cc176824b036206e426a8192831b10d422884550ebe1d6c0a6c45d077103c60af80830102007400d801f026606340a68059016a039c1758be905c21d2413d87630012001c139874f04da1d442d682b301e217bc2dc85dd01820fe412c82f504a10ace1598c0685eb057c0418081003a006c00f8133031a053402c80b501ce0bac5f482e10e9209cc3a7873705fa0bcc14b8c2485c30bf4179825901ce02d4003800b0012006413a827904de09f43ff888711062204448841701be029444583fd04a20a2c078837b0bde22242dc843f0bba1aec06042518b5a08f431285c30c5a19f417382510b0d05360c6813301ce007c00d801d0102020c0af800700160014004801911a2053439b86a90e921d540b182f505d20bb417882e1078a04ac22a845708b21d6c3ab8765171e05b43a5829b0c452e3e5c781b9079312fc18f43c585c20bd417882ed05d204cc00d801900120014005800702be020c040801d003e039c0c688d1029a1cdc0b187550e9202a43ad83c50e960f243ab8623053630963b284590259188e21f8c1d0ec20ed427685610a0e188a1e4c13300360064005800702be020c00f80e7031a23440a6873705ea0ba41bd43c5815204cc3aa86a901ce05b40dc84e706f60c7c5bb437b82c6115c09642e18032002c003815f0106)) (q (ReplayFast.packedGroup 6 0x2d45478b8b15222e34267817702ea088c1538307059e047e3b780bd0ef6102408ec475065a0fca086c3af016a038c39c810d015602b4207811d0082010c1b18775088e047c2fb85c70ca60df42838bf716ee0d7c12384c302ea088c0f8411d8d56000a086cb7316ea133c120817681e702fc078801f003602040af8059000e001400480f3021a1d5439f805b027e050402e87930fa2061c51b8a3516be28cc11f822503760474183878903d20a8410581850bdd061e39f80ab047e04760dd8bff0f11043608680bf00b2001c0058005001204740d082ef05e2105c5b28b5f02e2061c21182830215061e08e8009082e001400380bf021a06845af817100162d9418480f3016a007c00d801903c60b2408582d7020e010c5b4818708120d2c5b38b6f07160fa43f241878836006400d801f016a02fc0f18007001600145b2830905e20bbc17681ab036e081c0c38b6d053e0e341a4836917622d9a0d5c355069a12bc5b3846f084e0e2c0d58b6a849311c425741a181e602fc05a801f0036001c0028019082e068451b8a3303c609241128306849304740048417000a001c124429f895e0d74237833683c7078c14041a1882e047408680bf003a0164003800b000a002414f830106062d945af81710342108c5b0810b04fe0a145b181f902fe2eac0e3429f946e2d945af8a3302e20c1c14f810b08470c241d7847105ae074c257836b081e0c7a20bc11d01e6002c002800918050ef623784ae8773292c526830686c70c54229838086a31394174c4e709750b4e23883af05e20bbc226836b095e0e6c1cc8351040e06da0d4c7410f5a1f1c0d487b8859b1cdc3a8875303521d3a13bc5b70ac1078e02f805d17b90476079810d015602fc078801b0102057c003800b000a002408e81e303ea0b240858107083601040218c0116c62da40ec81c30c3216fc325827706d1078e17882ef015601641668001008628d45b28b5f03c6133c14182e902150b3617882ef01560164084810718020b3416983af0cae11c41cc84250f16103c25742d383c616a4602411d81e6043405580bf01e2006c040815f00b2001c0058005001204740fa822505a601040218a37146a30045198b6304162da40ec8307030a0a840e1810b0c32106c2df864b06d201743a8875305661d3a169c2250156041c60082a117d62a7454d8306823b02ac02c82d30002010c51b8b6516be300451984cf04520c1c150810b023a0ba623881d305af112c226831e823b28dc51983070512057c5e5811d17cd0b4e055810718020a841148a3714660c1a11dc3b30cae11c41b58398823b04742fa85c50c4e08ea168c2d505920b3c3e642cb8a06152a140c75900b61e5a0bec1f902f909de02e8c210e9d078e158815f17962f9c0f18295023a10542f986090b86098c127c62d05cd08fe1648628846f02f43dc41e385e20ac40af8bcb17ce0a5408e85f30b8618b417382630c4a18220ddc225053204742f885f30bee17342e185c70d3618b431081e30376082c10781850a56151c3da87df0b5225dc12782e6821b03cc0788007000a002408641d3875e1eac257414f8ea2016c3c7410d821a053c5ae41ab87c21f920a7c24116e504360558b5c81e702fc07880b5003e01640058005001200640b280dd17a6125c2528413082e1034079810d0356053c1418106835702cc17680ff0592041c0008241037208fc5bb410d85da03dc12080b281e7006405a8bd3081a105c20984a5093e125c0b280dd017e03c400f80590016001400480f30166043411280ff029e04240d5830b061a0e620d5c00b000a00241208b77063a0c64263836b070504360b280dd17a6104c059841717ea0a7c123810c829f0004021814e81e72f4c20b841302ca037407980b2829f0e641cd84d70669043608381b916ee000411f40ff81fe017c02e88a081ff231c02d896a81ef2e5c18481b9047e2e5a079cb7316ea05c406fc309063902fe07880b5003e006c00e80810106057c02c800700160014004801902c2037c05f825905d62fa40aa845b08e611dc23e80f701ea03cc07f87730f0a1df43bd87710b520ae4086827104d61e043b6857b02970a2c2ce8131982a0b9a086c7850b521dec1bd877905721dbc2c082b30b3a1db434d8277015217343c08b930cc20fe418a849308721dd207fc15f04e609b43e680030932125c184830b06b503de05a805902c20bac0aa847d08ee11cc22d815f01ee1ce43c2877d0ef616a421e8423023d03de05a805902c20bac0aa847d08f611dc2398499092e2fa412c815f04e609b407b810d0d621f3407f8002821b09cc17d82eb0156043400080410cba2d7a086c27305f60bac0868c010392082c0d583b881ef057c6028bcb17ce2fbc14a82bf046d02fe06f8161016a006c00e8059017e0b4c09880f70d561dac02f877708f6053c079800281ef04c405f82d705a60b4416582f105da0ac406f8161016a007c00d80810106057c02c8007001600140048019029611ec0a780f301ee074c35887df0f261ed43e687d70b5211840948281095e0fd417487db0afa097c2ce869b0b9a19ec2c342e98822102c3e9837b0fa90a0623085a907620eb43ec87cf0a5e10e42cf869b0b9a193c336837d0aae143426e878903d705b40dc412988aa115c094831916c9074e1d7865707320c34001414b8262) (ReplayFast.packedGroup 6 0x30ac1e54187875e053c3ce837b0b5616b43d185670f410306154815f00b21aa40f481b50ea2030424f8409082a103c3ae87630eb616b42bf837b0ebe047c07d818681831aa40da875103fa1d6408e875d01821d8c2bf8a6303421d720fec6a9036a1d4411281fd0b4e16c42d985b50b6e1d9c3b287630ec211a415f825f0afa14b44bb869b0b9a18ac33682e70aae0a6c26e81eb0e9507f635481b50ea208941548163060e0ac416a876708d207f431287630afa06343ad83fd040e08dc3af8451077908de2d48437184d07f61548163044a0c1c16a87670b520ac435481b50ea21d742c086250ec60fe40c6875b06f61d7c2288207095e07f407d842905c22fac1c0420788d216a41d983b50eae1d8421f852d092625dc609866083d31aa40af81e303d2125c24f8409082a103c3ae87630eb616b41bd875f021f000c07d8373021d07f6154811e83d30ebc08e875d03d21d8c2d6818d0eb60dec3af814f05e2187c5ff874a831b0aa40b1818c83d30ebc2da8569029e159c3ad875f0eca16ac1bd41a18ec616b41d782a902c6053c3af837b0eb6063622a85b8829f058c11d40b180320024002800b000e020c040801b003e02fc079810d02be0164058813f028201740a78225031a0fd42538409082a103c0f4822b034207f411841a1844a058c10387bd0fea096c2d682b304a21f2414481a0840f08940b180bd0f821eec2d68263040e0dec18386bb0f7e10fc16987b684571acc3f281b5046d07a635781e8831b089405a822b031a030408e823f059e091e0c28256847f058c11f87bd0fea16b415987c905460b2418385b10fee15f4531423f817a1f04103823f0b621f0c120c57b14c508fe0b1830705aa0b243e187b30af6052a11dc4510491081e13185ad0512225a0c6c22502c61acc0da87b904b608ec0c687eb0b5a0acc3e382a3060e16cc10387ec84770b5416487ef183e1f1a115c0b50d5e1eb408e81e98f5e02f43d381b5859e06d20a7c05b02c602d40af805903c61e341d7814f07ea125c24f84a708121054207879b0f421e642d6826306f61aec3ce843f0f2a07261b581d30701053e1d7805b028204fc05a815f01821e842d68263023a1e6c05e814f03d207242d987a3040f0a5c44b41c982c6072425741e988a211543ce837b0f3107261fc82630b5a11e43d2857b02961e440fe822904561e1c3cf829305ce18ac316862f0b9a170c2e2869b0c3a19fc4bb81e70357154c2c4414b84c616b40a540c18b6a1892058c0190012001400580070106020400d801f017e03cc086815f00b21aa43a780b103ea089461081b50ea203040c68762818303cc0b180bf003602040af8007001216b413182b303561d4c03282a30b9e0c1c2dd85b30bbe1d9406082970d6906d61128185041608440db84d10a060ba20d5c2630b5a058c159875305460c1c2d885b30b6e1d9c3b28761057e15f414b852d026216820c6c1630b6a13bc18381b9099a0aac0bc40b18e9e058c05a815f00b2078c5ee80b1031a0fd424f8409082a103c60c875d0ec61d6c3b285ad04c60dec15786bb0ebe04ac21f80fb04761d5a0c6c74f181e0ebc354816303921d740c686250ec616b40f4418d8d5207243ae874f0ea206ac3b185ad05661d4c0c682a3075e058c09580f90cae2fac1ad41ab875e13bc1ae832f0bba064c1148bd5036902c660881630e9e303c05887630b5a0ebc35481c90eba06ac0f4c1e9031a12ba0f4c2630b5a116c23c87670af60b0c0f481fd02961d4a0fec16305460b1c18341e98586098c2d6822904561d2c3b082930a5e305a0e4c3af02c611d419684af06ba0d6c22a8457183506ae3a78163181e02c43b185ad0ea20acc3a98263075e1d741fc81ab0eb61aec1bd843504921d7a0d5c7630ea21d742bf82a3184603e40c3cbeb1701047e0b1812c81630ebc20a84ef06be0f4c058410d82c602d40af80dd17a6038c05180a507ea127c2528419081a043402d811f044a08c415182c917e9047e0af80ff12da25bc35e895d12e6098c2d686bb06f610fc4b8896906d60e0c1c084c70639043e1df842e821b02d45e9840d0832058c06e80a50146038c08788cb1192234445588cf024e098c2d681fd06f62fd446682b101fa22cc145889681e702fc078801f00360074040815f000e00140798259021a047c3b98887104a09d413e813f11f2061c492411f84b209cc13c827b0f521d5439f81ab0fb504360798259017e03c405a801b003a02040af8007000a04340d187490e72016c09f805d0ed61ddc0dd82f5052a1db4135811e83770ebc17f82fb0b5216b42d787850f021dfc2a381a989d2157a0d1c27504de08ba086c0f305fe0bf417d82eb04b202fc078801b0102057c02c800700160014004827304da09e413d810d16ba06ec5b28b5f099e068c0bc820b0392042c166805d084606a20ddc15f029e06ec02d82bb0e6e1d3c0c3876283771d3439d878d0f4206ae09f8187852a16b417a417580be01743a6410d81e609e413980aa81e702fc07880b5003e006c00e808302be001c002801901e604343b98887104a2f4c0a083f50826106448f8925088616b41e2410d81e602fc07880b500360074041815f00b2001c005800500120064071874900b601743b58777021a061c51b8b6516be28cc267817702ea108c1538223021606861648306830f))) (q (q (ReplayFast.packedGroup 6 0x19f40b5c6910d1d04fe2db85b302e2141c2d885b5135626a44d685a709420c1417c816b121e099c10f81a1012a04fc2c5867d0cfe170c2e2868f0ce215642438597053a061a09fc1a902d2068404a85b70b66053c29185250b6216d44d586c10956129c18282ff07f20ff42008405134a268c4cf87c3062a03841f5800306b208cc0e6813e8353068404a85b10b6e26a40b5890f043e16d44d5826702e2141c2d384a7060a0bfc0d5858b091610142ac87c30ce203942e280190c1e067a0d0c5b10b6a26ac0b5890f04ce0edc2d98171135a169c0d481a1035606d42c541bb89560c141818092836b169c2d985b1135a16d44d58171076e05ac4878267035206844d185b71352087c0a785230a0e1b0425584a709160fe42008559134a267c33883150b8a12ec3078331033e00641ad41ab8b6216dc4d4821f0b6a26ac13381710a0e169c2558305060619fc34185c50b8e19c43088559033e0eac00c80930e3506a61fe84410b160f1c614867c834305ac2db85b3029e148c0b885b1134606841e88aa8834316c44d185b50b6e13e418a81a0834708d42b841a1802e2eec54e416b8b6e16cc0a7852503b205c42d886c10b6a0c0c17f82f905e206542b884bb177608d40b681a109aa068c0098a9702d618040c041a386060bfc17c82f115c5068656f8013155105c60a785b10b6a26ac2db89a90d8216cc25584a709ba138426f890f133e131429285230ade05c418a8358831b172c2f64187825e213a0b8c5b50b660c0c17f84bb0ae2136c0b681b2829f12cc2da85b309fe043c2b784fd0b6226ac2db89a909560c0c17c81ed027e14a41b1814b933e137c5a5414181da2b3209fc5b50b6616dc25584a106060be40f685250a5212dc27e84f107020c542b74129960a296c0ed8ae0824f154425b854e823b0104001410f899a2612086cb3f0ac62d3a07cc60d17860ca207bc03b000503ce26280f18b6e16cc27f852281c7038c148828d106d038e419829b10b903062d683f908ba124a05fc6230c5d02c61858336803b0bc424d81528017007c00d801d0102020c0af8059000e002c00c80bf01e6058c058825905fe068c06087490ee6016c09f814100ba1dac3bb81bb075e038c3bc80f707ea125c24f8409082a1dec3c0837b0efa1aec21f81c90ee9038e1d786ab05fe058c22a840f095e11e423a87850ef602f43b7827104d61e043b6857b02961dc406e845505e6047a06ec0f9000503061368273045d02c607980bf01e202d400f801b003a0204041815f00b2001c00580050012006405880c10e921dcc02d813f028201743b5877701ba038c2d385b30b6a2f7c3c081e903421de2071c2a90d56038c0c6877901ee127c204877b06f61df407d811e81bb02d43b680dd0b4e16cc2da8bdf181a1e0206ec76d0ee60ebc355816301c603743bc80f707ea125c24f8409082a1dec3c0837b04c61df435d8441087e1e0c3ba836b07320e6c0e9837f065e150428d84ba81ef1de41d786ab029e03dc3be837b0ef503763b9840f01b9038e2d680e30f0103de1d7816308ea0cb4257835d06b6115c1e440e3875e16a42d787850efe151c11381a881bb1dcc1d78163016a115425784750ef602f43b782cf01ba0c1c111817308aa058c5fc812e81bb1dcc14482ab055e05cc3b48bdf0caa1dd418a868b024e2e5a060c163016a057c02c80dd17a6038c05180a507ea125c25284a70832103444388f9123e2494490805b00ba16b413180bd06f623cc48e86bb120e248c220843f059e249c48d82af06d60c1c1cd820504ad02c60798163017e03c400f801b0102020c0af8007001600140048019021a02c4358875500b604fc0a0805d0f261f4411280c105520474183810f05aa0b3c1fa87df0f6a02f43ea840708161f4c3ed857d046e1f5c07b80fb81f6000a07bc407044a03dc0b8831d173104762d385b30b6a1f743ed8a37015206843e9410f855208943588163060e0b5416482cf0fbe1f143da80bd0faa11d408787db0afa06343e983fd046e1f5c08e814e821f1f141548163060e1ac42b487d3021e04a4257811d87620eb43ec87cf023a147c3c4411d851a3072087c0f702e20c741258b8c818308940b187a905a2030418385a70b6616d43ee8c0d0fb5030615182308163006400480050016001c04180810036007c05f80f3021a058c05a815f00b202c415480c1027e050402e811d07ea125c24f84a708121054207810f044a08ac18382d5059e07f40c387bd0fee302411b87f305a60b820c3c2d5059e0ab411280bd036a1f0c3e082d30af60b82087c05b016a057c0f186ad0f361e843cc85ad06f6043c3ce411d80ba050409f80b502be01640c381ab0b4e16cc2da81e9040e04743f587ed0fc606861fe81a0840f0bc405a82470b6a16c410387bd0fee302453142078b6a16c405e87c304821f020fec7bb017a1fc20f4c0a9146d06ae11282a902c602d418382d5059e189415681e9023a1fbc3dc87eb0afa097c0c687e307fa08dc3f3845108de12bc1d983b50fc21fa421f84930cc2198c33285cd0b86171434d86510cfe25dc0d5837c83d30aa40b18225060e0b541678625055a08ac1d7814f031a06d43de87f50fee1fc43f983fd181208da0dac0bd0f760dec3df41878282016c05a815f03c604743cd818d0f320fdc0c385a70b661e8c0d0c4410926) (ReplayFast.packedGroup 6 0x7f62db85b30b6207f410389f6846f16d42d982450ae108ae1228190844f138c49640a589c224a2051c5b50b6602940518572844b16d42d985b113f215fc4f8421b8926162c3118664840f14344ad40f38b6e16cc18182f901e604fa0fec5b70b6207f2102c33f164107f6284850f12ad06b62db85b509aa06b4279411d821e06a42d886c50b6627842db89dd09420c1418182f903e62534285812903fa1cac07a811d10d107f608781a90b6e16c44ee85b313c20be418181f3129a142c09486c509560c14048803d0005078e2e585da823b047409641bb899a05da0dac16d02de19e20d5c15b17e506a62db85b306060be409f84c501e2064e08781ec832316d42d984c50ae1061e2f986910bc905562e38672829f09a40d0413f8a5212cc29340f381e607b2095c4ab060a0c0c17c8003020605b401b8091007a07c2081c30305f207ca07ac50b009a296a039c4f9096213da035c0fb016e025412e85b70b6a16cc2d885a709420c1417c806b11da23a447584df034204bc40d406b816a03ec05b812b067202ec09f809504ba033c2db85b5094e126c182830305fe0bc40a880f5045e15b40878233050a040c0a783c307e601ac51582531426136c27881b9032101ae24d80b505e20c140aa85b70b6a0c0c17f82f903da061c278833300e601ac0c981b30071061e2db85b3096e136c2928b4f04a62bca0b8ca1d14320cf4512414f8b6e16d42d885a7094e128424d83d507e20c444f689ef09be052e2c583470d0619d432240f581f602d412e80f50b6e16d42d985b10b4e026c4f389eb13d2137c0d040f5830e0bc424d830502a216dc2da85b30b6215bc11984c501ea2d1c43d84df10f904fe2d884a709360c2c18783ef0d8d04ae2db85b109360c1417883a707520e7c474873113c601ac0aa40fb82e216c42db89a90b6a26ac0a7899f09be0e9c2d989ad0d82169c250830505f2052c25f8571027e250410d850b0536156433785c30d1e165c224843b109e269c05480fb025504fe0a584bf0b6a16cc2db814f0ae213e409f830305f206d20a5c5b10b6e26a42da89ab029e052a0b8c5b1029e1b040b884cb063905c62d889a3094212ac09f85b10b6626b42db89a9029e267c0d4850906262c520a7c5b102e226840a7801909560c14181809303c61c6a0b8c14f003216dc2da84ab094e05c40d5831506be2ef425f84f2835716c42db89a90b6a26ac0b8890f09c2099c0a78019027e16cc4d685a70956129c250830505fe268c1fe84410b1619f42e1865903761c6c01287c301ca02541e583110709061e25f81aa82e3053c00c813f0b6216d42d984ab094e1284182830305fe0be40b881fd09ba0d7c0dc8315062e268c2bb824b030e2aaa0fec171027e12ac2508b4709ce06ac0e9c315070906ae2da85b30add05c609f84ab09420e142d885b3135a074c0a780190b6a26ac2d384a709420c1417f82f906220c544d183fd088205c426e858b0cfa170c32c83cb012a061e07287c30136061a0b8c5b30b6226b418a85b5062e16dc4d4814f0032142c4a0830305fe06ac0dc414f827e16c42da89ab0b6e26a42d989ad0956129c18182ff029e1374270890f02e2289c1af81b90a1614242678941134205b418a857682e316c42db89a90b6a26ac0a784e1121e00bc38d81711342078e2d885b7135216cc4d68509027e1b04250830506060be452d804f00a2213c4a0812d023a07c20b8c5b10b6e26a42da89ab029e1384487802f0e3604fc36084ab09420c1417c838507060c5418b817103c62504026884f03d304b4021800283c716c42db89a90b6a26ac270890f027e16cc18182f903e606ae0b6857682e316cc2d889ad0b6a04fc2db89a906060be452d850b0aee06d44a0414f827e16c42db89a90b6626b425584a1035614244d081d302e2053c1c241d38b6216dc4d485b3135a142c4a0813f0b6a26ac18182f904ce098c487898b036b05b40f941718b6a16cc0b88a25097e15ba0b8c5b10b6a26ac4d183fd0b6626b42d3858b0d06171c30885b7135206ac28489a10a16250409f84ab09420c0c17c8171070a07cc18b8169033e15dc0b6890e835716c42da89ab027e289c0e98b4706ae16dc4d48171035619c42e2860f162a06d420287c30062243c00b819e83a7099c134890f00621f0a0dac13f144e2d1c1ab85b10b6e26a40b881ab0ce2171433f85b51356169c2c541ab827e16c42db89a90b4e12ac2508559074606a61c289a082e3087c110890f005e1c6a0a7c13f0b6216dc4d485b3135a0c544d08509144e0d5c5a3413f898a053c2d885b5135616dc2d984a70942148c09f817107fa100420289a3133e1f0c18a83d5014e15c20b8c1710a0e16c42da89ab0b6e26a42d989ad0b4e12ac18283030352213c224829d0342165c171826704d21a3c48787c30b8619bc2ac83a70756267c38d8031012506a60d480950b6e05c428385b10b6a26ac4d485a70356162c33e867f0d0a170c2e285c90d1e19c42f581b50f86057406c801903761c6c0e4c221075615620dac5b30b6226b42d380a50146268c4c58441052e165a0d5c26904c61f0c051898a835316c4250830505f2061c0b885070b6216d44d585b7135216cc4d685a7094e0c1417f8449053a165c0d0868f05c6099c13485c3121e1f0c33780e50ab200c41d3899e83430a74224858b0b2e)) (q (ReplayFast.packedGroup 6 0x11240ad84ab094e128418282ff02921fe40708095024217d42e2865b07960c441c0810c82930ff40ad82690136051606c81870241036e2d885b701b6010c36480028287097c15d82e681b701f405a85b70b62126c18282f102a223a406d82a713e5036e03e80b50b6616c42db89f7053a11240ad85a70956129c250830505fe050c0a287f901c2025409085f9021a172434b80db0b2d05162d885b70b6a050c2d9810313ce026c11d8a90828716c42db82f1093601f405a830502a223a436482f901d227140628286820716c42db82f1093601f405a830502a223a425380b913da0eec1f8410185f20c0c0f685b70b66047409f81fd0251036e28383850942126c265829f086101f62d985b10b6e27dc14e84490b4e01f42e1868f04e6036c08785b70b621b2425584a106060bfc17c82f103e60e0c4ab810102062ff40ee80c51491040e08085b10b6e0be4181810f03e6255c25084ab01b60e0c36481df03c2031456941018b6216dc03e85c30d1e16cc4fb829d0892169c2cb40db821e16dc2d8830305f204740d481f312ae07f402b8a5a818b011400140c1899e0c72044c5070956128418182f90082010c0f88083870607f408e407f84c608f203ec5b30b6216dc4fb829d02b616d44fa85a70956129c18283030bca19f403e899500fe1fe4202826901ae035400c809b0126279c3988025004e24b44e6808302d205b44ab804d011209f41af408984320c4418a811d074a1952041c5a706060bfc13e81b880ff16c42db807d132a129c18282ff00fe0914070407f8cfa16c42da85b713ea169c2558305060602244f683f900fe1cc4049822b01b600ac016892d00e6099c52c8aa90b1204440a2407f8b6216d42db89f5011227b41fc807d132a198c2fe85b313ee11240ad85a70206031416c826704be24b407d80c10186036c474846709260524041807f1409031633e85b10b6e01f44ca85b513ea02244f683f9020618b42d989f7053a056c2d382e70b0e15fc07d80c311d20adc11689c481830c1417f84a701ca00642d885b50b6e27d41fc86630ba616cc4fb844902b61b242d38031139a0ea424980c1011a119c4f9805911d200740808002811316c42db807d132a19f431685b313ee0a740ad85b513ea169c25583050606031406388e901f6097c15e82e70112036c053809313ce1cc41fe821d0432162c496895709ba07aa044c5b10b6e01f44ca85fd02b616d44fa84ab094e0c1418182ff01ca0224081873100560244115807300b22aa452c81110285040e2db85b10d92087410c8215125a255c4c38bfb0143072c00140898b6e16c401680310e620874496407d8c5a17f42f285b30b6216dc4fb829d02b616d44fa85a709560c14181826305521fe4044848107f20ff420089ed13ce273408180c5018e23a407d82bd05ce052402c80910e6201f405041038b6e16c436484a7060a0bfc070810d07a609bc001407d8b6e16c425382ff05b6087403e892d029200c447480c517a502862d885b70b6a27d40448401139a0fe44f684810bca0aa43fc82630c5a17f42d989f7053a056c2d38a3b018a031c47480fb057a0b9c0a4821d010224b40188a04811316c42db85b513ea179415487f904c608d433e85d302b61b242d384a7060a0bfc2c58103012a028407289e70032000c0cd822b0e620644044808e832316dc2d883a5075204744e6831504dd022600c85b70b620c0c17c82f1043a086410a892d12ae261c01881cb139a07b41d4819101120164105422b805600b4052419b860a0bfc2d885b70b6a27d42f282a90ff2129c081809501c2098c2d989f70b4e19f42c3862d0bfa0a740ad84ab060604440a289ed018a031c47480fb057a050c173805900fa066a0a2c6630bfa16cc2d885b713ee11240ad85b513ea169c2558305060615fc07d80c311d2119c249814500b201fc0cdc0910e61040e2d885b50b6e27d413185a70cfa161c2c585e505521fe411a819b045616cc2da8573060a0bfc25380e50032198c32085b10b6e27dc224815b0d9227d42d3849b0006040c18884cb079a2a941558315139a029401587310752124c1a283db06420fb44f642ab8b6216dc364811d0636013c0168730820719e413784cd098a047408181fd155508ae2d985b5046a12ac2508573021a06ae1e9822b0709066e26e85b10b6a16dc4fa82630b6627dc14e844906060bfc51b8a3b0356036c0b48a050372066c49642a984c6056c202809901a90a9e0758acc853f16d42d9868885371a042f342938c5e0b9a144c4c109e10a0e2db85b109ae0b2a13ec4dd0b1502fe2c580bf05cd09ee0ae80d9011e09e62f386810ba909d625584a1021a2eec26284cb06fd09ce283859684df16dc2d884ab09420c1418182f907020dbc01f804306da27cc048812d003a278c398887b11d201740758a6a84d71a14120c6690bd5081610b8558824b0a740924171840a05c458883411625089e2da8240814b16dc2d880a509be089a052c5b70b6202944e641eb86060bfc0f5425d8b6e16cc12dc4c50a4909662db85b50b6612f427884b70a4907a6250830505f207a405642518926092e2f386810cc909262e385d6848316cc262856e847f1a742fd410d821a16cc2da823b848a15ca0c8c1a5037504361e8811d021e09140c8810303fa0432103c10303f908160b883430409) (q (ReplayFast.packedGroup 6 0x1ac2d384a709362aa459e858b013619fc34289eb0d0219a418a86650bd6278406b83a3088e02d41ec83ef13e104961a7801901ce056c03f85b30b6216d44fc806b0b4e00b40188735126208841d584e1167a2c8408685850cfe15bc34083150baa2784027808e821b16cc2d884a709360f7c1f689f082070e9c26f8401029503c603f85b50b66068a03fc4cb014a16cc2d8830509420be403f80f1025e256c4f0808700ae21fa052c5b30b621b2c0868103046e12c425980a4824702a44d6410380fe08da05dc449024a02ec2cb40fb87d6032a043c5b70b66021c08e40f1895612841c0838509fa0972073c4cb053d02a62d985b1044a02a44f840db82ba09a420280d504d6162a05dc6970cd217e2054c0bb1575029625584a104ba12ec2658384812b025443c885f01de206a04ac0f3118a03ac4e1407f86060be426684c503e5019e52c8ac302222aa201bc65706060be401b803d0326019a038c0ef159901a6250849b0865019e01b803f007a025402c84a105f20c1403f812d061616dc2da85b30b6212ac24d82f100ce12cc25b856f014a141c09f838106c610cc143829f06660cd4034806f00e2022405480e701b6294c5248a3d14ae06f421089c281b701ac2da85b30b62169c253830505fe036c072804d0e661cd439386d509be10040a740e78b622274153895281b7056c03582170b6a16cc2d885a7094e0c1417f8019006a038406380fb01b60eac026808d12b625642ec829d17c2050a06dc06b0b6a16cc2d885a70e661cd4393825f09be10040d040a98b6220e406d81bd10bd029601e803f061612ac250830506060e0c08e80a703fa024c0348b2f14b60ccc1bb834f1629019e01f803d012a128417c8305025a16c4255825d0706047405381fd01e201a4033884500d616c40548b4d0a6221b201bc4a105f20c1403f812d0b6e16cc255830305e2024401b80a5008a029c1b7836d06e202a4107810304b6039a081c4a105f20c14096806b0b6616c4081887f0a1620e2081c305003a12ac181809100d616cc2d881030a161cd44c489e5009a017c518410380d616c44a8893f113a254c29880eb158d039e18182f1041e12ac18280910b622c1452d8a81169a07fc38b8845009a24fa053c5b70b66047409f81fd014d02962558303060a024425082f9025a16c402380e70706047408681fd01e2296c05286e281e32b1452d81111555039e2db85b3098a13fc29240db80d616d42d985b10b4e0c0c17f887d10fe1b8c41c885f1036038c0af83ab0442142c15b80db105e039c34786950b86171c316866f0c420b9c2ac81e504d2137426f81690e8e06e4018886281cf16cc2d8887f0b4e128424d8597087610cc43c40db89c2099c051c5e10ab100de03f830509560c0c04884a105f204b403585b50b62126c17f80a3008a072c0e68283073603c408781f301b613141c080e7053e06cc01b8b4b0246040c43e84e1105d048e03585b50b621ccc2708700806f0d3c01b41038942126c2178305003a16c45a5810301e628f4535807b1419040e03585b50b62271c270891881e703b407488e681cf0c2c2db85b509a613cc199834d01cd03c605180450396073c18584db031e2f04073c4ab09420e040da80db86060be407981f2811316c40448844815316dc2d884d70a9102262d889830282259a03fc4ab09420c1418182f90112010c01d804101220254097807f023a06a4053c5b106060be452d81f1014a1b8c02b8706814b013c028883880ff12840218041095600ec2db85b30706131403f8363014a028c29240a5861612ac24d84b709f60e6c19940a386060be40c9407f894212ac03f409589561284086838307020f4c113407d869e00d2035c07d0b6216dc035887b05f21284182812f0b6616d42558095035615ca04ac5b10b6e01ac43d82f909420c1409780a300fa1b2425580a903d201fe113838280fb16c42db830509420be4035887b021a04ba035c5b10b6e12ac182830305fe0be4178807d016a01ac0498bf50e621fe403f811d009e2814068810d146d021e09f81fd14b5020e18182f903d605b45fd84e701e207ca03fc4ab01b612841c08383098e141c2d885b50b6e27d418182f105f20bfc03e80b500d62fd43fc8269080a0c1404987310b6627dc14e844902b6169c253849b053e165c34785c30cc619f42c383f113da0f8c1f38a571446021c249406b81b601f405a85b30b6216dc4fb829d08921b242da89f50b4e12ac25384a109360bfc17880190292279c073807f0ff210141348083012a04741b183830702273428383cd00d6165c0d0868f014a170c33e858707e2095c4f6818907c60fa419a8b1e812b056c2d985b10b6e27dc224829d003205244f380e7012a048c18182f900ae255c053810f03e5029e1ba81a8812b17e42e486970b6216dc2d989f708920a742d385928107056c0a2407f81ce036c03e80b50b6616c42db89f7053a11240ad85b513ea169c25584a709420c1418182ff05f203840538095132a04842fa85f90b8a1724313869700fe165c0b4850703e6020a073c0db00fa02d42db85b1094e128424d830505fe0bc4073815111d203ac4f9842f02061fe413a80e08293036c03e80b50b6216dc250849b060a0bc40a480e702a223a4075843313e505262d885b50b6e27d41fe85b313ee036c03e80b5053a) (ReplayFast.packedGroup 6 0x36e1c6838b15ee136c592406d80da036c037c0e506c204bc01d806f01ca2c3425b84b10b6e16cc0808525023504be255849b019e0e6a036c06d01b7036c545412b8aa601ac2bc895481b700fc59c406d820201b406d412594be077c5a6412394be0de45a6406d8246128417c8305007604b425884b70b6e16cc29284ab06c20e0c0728b0d09360bc41438433021a04945ab812b00da040a095c36101e1049608e85b713b2274c2968b56824700ec25884b70b6e16cc29280e5161a16c4093806d80da046e17c82f1050e04341b084a1093610cc255838314ce2b345a9894903be250c0778898821b299c1bc8b5281b704041b080e5161a0c0c17880cf041e2a1425884b70b6e16cc2928a8106c212ac25080db070628c40fd81df06f224d2080c0e506060be408081ec8207040c299853100d5040e2db80890a5a258c0a08842820312c44c240f98e1a1ca403086ee81b712ac25084b1096e16dc2d985250706126c5188a7d14e22a0426c84db06f20e6c5428a790712036a072c03d0082011407285b70b6212ac24d84d70732049c0e584b1096e16cc2928a8b09420e0c2198305003a2ce425082f9060a04b45338acd16562d4c1c5837913a6219407588d281cb011459c803d01ca2a2c1c68b5681e703cc37a80610e2503ce02e805f11490396022849b007a12ac1cd8b57008a1284020849b08660c1401e801d05f204b418184ab01222a2c56680f10396073407080e50e3a03a436f40f194ce12dc25885b70b6612ac250852507062d4c1bc80da81cb038402d883f01d625e2070c5b70b62236c46c852f1145036e08e85b70b66275429689470a16275a067c4b70956126c06184d70731031e07f8720818716dc2d8830305e2049c2a484d9041502a60ad809b04ca0362052cbab0381024e1d9844d095d021e2d7855681070bdc25183050b3101fe1878bc880e709a4202849304960352034c0f90301019e18c831d098e0e0a01bc5b70b6a134c1a68288806307b41c0813e805f19a42ec402d84420eac045402b805e137403f80a50b6616c42da89f90b4e0c1425384a109360bfc17c82f1006e00640d6802b06a604bc43f815b005a1ff413484050b161a1433485eb01ae02d41f98257024500b62d985b105f202942508305025e21fc0ad802f006e00ac1ab801909ba01fc2da89f90d9612ac181802d00621cd4498856f04ce000c033804d009e256c4f08363008a26140f6406780d60eac11085a70956128418182f9011e176433486130cee067c0e481690a0e07cc1c2808680570be4052802f006e16dc2da8073035e01fc2d984f109a2134c2d886cb00d60c1425584a109360c0c178812f10fe019c3fe800300561cd404181ed008a00f402081cd03960e5c0a989c900d226244f280f30a622b1a041c5b30b6212ac250895b04b201340438a5b14820e0c0ee80451491019e01780370b6e16d403981af00fe16cc2b885b113a200644fc86cb00d6169c18284ab09420c0c0678269006a040c0488311000600f401f8bfb070204044ad40378956129c0338083006e0d6a041c5b30b6216d44fc830505fe029425380e50ffa1014134802f09ba169c2c586850cd217ac0ae80a9016a035c03384ab09420c0c17c80c3062a2784097809310fe1cd41548025009e265c4988083010d030e2d985b10b4e00bc26e830505fe029425380e50ffa16d44fc80a9016a036c25082f913d6026c097887e815300dc03385b30b6216d44fc830505fe029425380e50ffa09a401784dd0b4e10142c5867f0d0219c403f806b0b6e12ac24d82f106b6039c1f789850ade0c544f083a3015226b412b84d509e606144c482050a0e081a033c5b505fe00bc03f85b7060601cc27884d5130a06c2017c0a5060a128417c812f0b6216cc25584a7005e019c1af89d1006e05c2033c02f0b6216cc2da89f900d612ac253806709be030c4e840678b6616c42da89f900ce1014134801910fe056c2d3858b0d0a19a42f580d7016a19fc3408665014a00bc5898aa90956129c24d803714b20d64590811b13a20cec24983e507e627c2033c02f0956129c03380c3806e0d62033c0a50b6216cc00c80f1132e21fc2da89f90d9601ac2d389d1074e137c20080671262087c133858b0cfe1a0c34086750ce218442ac819f0a0e04ac4ad81e114b1019e2d885b30ffa265c365802b00061cd403385b30b62010452c8bfb009a256a017c5b10b6621fc0ad80a50b6a27e403585a7060a129c17f831101ce00bc4e883a709be10045548b3d021a0064081834705b20b8c12f826704d218fc3238643135a24c43fe869d0cd21a0401580e10bf61a142ea8735016a031c0618583011e27c4476811107b6051a086c06b0b6616c42da89f909be0c1425584a706060bfc0728a250ffa009c0498734805f16c42d9887f0956129c017803706b900be2d985b10b6a27e4017826704d224c401887fc805f0d3c00c80e7014a16cc2d885b513f201ac2d384a7093604943fe840502861384498802f0e6a08841d581450b0e0fb44f8814913c20c544f5809b154a0434550414982b6111c027808f0bb6175c31b86750cd617a424983e701ad051603583ab044216cc2d885b513f210140ad867f0d0a1a0433485d50bd6023c06c804f0136278418a89ea828716cc2d885b513f204943fe8405069e0064073815b014a))))) (q (q (q (ReplayFast.packedGroup 6 0x9e4046418984d2062208dc4db023602c4204835e8477113c070401d88de007211ac47108ea040200ec409003908a61c68368806f09b401b40458a0a011201bc229054200da115cab3141606960b381650349039e0b0816501cd07560b08163050a041a0d2c1a50065062e0b1816517b101c60b3872d02c21bcc0308711025602dc03880b505fa0bbc12b8185031602c42b181d483fb058c0b280ac83ab2c9c1c58b35164e0f84095816702c2058c0b2824b025228a401280d10de62abc0998ac90156010c11681068257059c0b081650fca1b4c02e875c8253059c0b280328237136c08d410f881603d2086c485091a123c15c81fc81271124035c16b02b10196268855b0a99007600e8092806f00741834031847a2392015c0eb10b90076015830d00d600c400e85b70b6a0c0c17c8b53006e2d2c5ad810f097614042828b57025207bc095403780ca043408780370469043658c806b003a16dc2da84ab094e13cc278835b035e0752015c10d0055077616281908057043c01581dd006216dc2da84ab09420c0c17c838303e608ea086c10d167100ae115802a84c7204405b874284bf219c46a80e9136d0976400889b01da225208ec05d00b6072a015c4ab094200c40ee83830056047212dc339064d09661f4825300d1092e446892b00ba1bf211ec9c101d221da11dc9db0b6a16cc4ef850b129501ae26584cd046900ae0358509005508de0cb8068846b2c640eac01715c9011602281d483af01140eb41df87162ec41b2410d806204320eec03116a5068e2bc8192825300c4094414983460522094c12903ba2b4c0ef8a4083bb07745da422b8af22d6a073c255019102461c38062806300c42b18b5a806302445a280e7045613fc018422b861e08aa0e5c1cb06c9087e10f815284570074113c4c5097500c60878030844b05ac0a4406596b6039c032406d80da070a10fc1550d4500c62db85b30956128418182f900610246262830d09fa024210bc4c90975081e34b8158840b0ce427a41cf839e18ea0fec18102d6093a0f5c4d1097503de18780f683d3295c52a830683cb0fb406541e18c46066a098c1310321072e0e5864c839f185c0e241ab8c2e06aa0e5c5c1038507261c4832282a305440a241c183f2060a0decbad038506d618484c1097506b60fc81c2835709fc0e241a98cfa068e0b5818082bb199c352415b87160caa033c30900cd01ce0ae80728177056c05d41a18b5606820bac175050102a61ff80a8833716b42c5412182b604820c9c5a90b3906462d4859e831316b42c3415f8b561642047c15f011d022e0af808a830f16bc2ac40d982ba036206ac15d01a9035e0ae80d6830316ac2c941718b56163a0acc5ab0b29054e2d7855482a319a42ff414f8cea194a0a6c6750c41052e33584928293198c24941478cc2124a0a2c63305cd050e31882e6828305640a3408d82be0232016c15f005904fe2d781c8825f16dc2af412d8b6e1572092c309063d048e18783be82370c2c1994103861e0f02080c30f078503d62da858c81e316c42d240e58b62168a070c5b30b31036e340860e819f0b9c249814d0c69031617386370c69030e10181ff1745029e126822e8123007425d4089861a0312038c8b100ba1c62037c1f9175d01b631c861480cb158c5a24063978a060a00ec01d0972000a00ec30300da016417880e500ca083c0378b0d096e12c42db85b30956128400e804314a604bc59981ff020214941c18b2f0c06077c061401d860601b402c82f101ca01941078b0d096e12c42db85b3060a12ac250849b05f20a1c038852502460244096801d073a0db41b984db16ae036c0ff811b00da03945868065093612ac02c8071096212dc2db85b30a4a048c00e839d09b60c0c178820f06da0dcc17c8287060a128409680db01e22d5c0ff8387046609340318bbe803b128417c8305025a016418184ab01220bc4143820f0b6e00741b78b5703fe040c04480c30e1e20fc0268a66803b128417c8305025a016418184ab01220bc400e820f0b6e16cc0538b5703fe030c067897b12fa1c3c07a883e819f14b438a805d114d030e49d852d126d01c6036805901ca12dc25885b70b660c0c17c8071025e0db40614071819e0be407282f1050e0c140368059003a0c0c032820f094204b40928b57020603844bc807112bd040e04485b7020614b44bf412581ca01940368b0d03fe2d5a091c0e500da016402340cf81ca12dc25885b70b66128424d830305f210cc1b780c38a4607c2032c06d00b2039458684b7096216dc2d983050956128418182f905e2136406780c30a8a010c1b68373012204b429181f1050e036c07881f900ca046e4b1883b12ca03d4384406580da039458684d900b2033c2db84b10b6612dc061836d0a461514021837306060be40f882f1050e0c14250812d01b603c40fc8387046609340c180638c16197c2e8806300ca01c42db85b312fe260407a884081e329140ef8af281b70c1402c801d15fa07e449a8939112624cc49e80ef158901be036805901ca2c3425b84b10b6e16cc18182f106c201bc067820f0202149406d80f10b62046c4a840f181e2049208dc4ab06c212841c185b7128e253c49b852f0245036e2558361094212c425b85b70b6614941c1830300da016417880e5019e083c586838d01b6048c09281f91269) (ReplayFast.packedGroup 6 0x58c09e80db026a05ee23082e882bb05840b185a905d1036e0b080bf02c601cc15e84a905fa0ffc1fd8403117222ec45982c9012a057407a8139058e058445f813d02ce1bac24e82f7095a0c0417784dd09de22140128265011e175401780db0cee06740cf808702f605a4295852f0a5a227c45b820d065a0e5c0f9804482bb05840b386eb02c6201c25684a3009e074c45a4139895a0c0409c413d82c2059c37584ad06020eac1d488bf116604e62748276826b01cc0b08163017e201c21e81570cce052c34b818d00e605840b180bf100e10f415e816102ce1bac0b1880704e6230c2b28567117222a413082e6817f0bdc25180e1017e059c0b1807301d61b7409a88590756058416480950b52118c15e8157005610ec5a88b550a1614242a9883310a62d2409c82bf04d2101410d413982ce058c36e82cf145a009c012885109de208a05fc16702c601cc07586dd026a21641d58161059202542d480bf08c60af40ab82f7094614ac0c886a501c200ac21d8667080a0afc34f816b0d4a055c0b1843b0302199c14b83ff108e15a442a413582c2058c1648095017e059c03980eb0dba118c15e84ad0602059409682770a5613740c886a10c4604d415f82ad026f13a41658822826b09a4202819a817f058c0b082f280e705840b180bf117a01cc4de8135058a0b0404a82cd12c104d60b180bf10ae058445e84ad060201cc4de812d010608f414e84490a5605943e5815d137e10141348a0102ce1c7c0ab8135012a11b40c886a50d4e199c06283a1042a26e429d8960826b12b4180812d02ce1c7c0b088bd02ae0b3429b89611372085423583a1019d044623681dc81ab06a40cd407382ca02fc3e5815d137e28040b1885702ce1c7c0b088bd02ae0bdc251807301c208f2016c111075608840678145022a04640178241005a04cc06a411184420442039c221080a09a414e8073022304f409d8137028a00bc12082ba80e70a7422483ab0442101413480cf029604e409a81e3005a0444039415d940202fc0b287cb02c6059c38f8161117a0bc40ae826504c2245c4c682ad059226f404a83ab08da05943e5816310ae058445e81570ad2159c4dd823d08860ffc0a4415d817e0bd4178815d02ca1f2c0b1885702ce1c7c0b088bd02ae0514127824102d60bb448b802501520b5c4dd42ed817e0bd4178815d02ce1c7c15682ed075626f217ac161117a058c179c2c505d10bc60b180bf10ae058445e8295053a26342b3823c85db05943e5816310ae058445e8157028a093c120816b05ae26ec22183ff0136033c09b80d485d70904017840305a90b5e2b2823d089206020aec1670e3e08741108917055a26f205fc16702c2055c15780bf01d20a3c37a815d091a12141ff8403080a237446688e303c20b4416c80c5043a088444782d711c10b660b082610ad222ba168c1610d32159416c41e182c2058c175415d82c202fc074816302ba223c17482af04ca059c0b080e90dea0874012828f02ae12b418085a905720784062814502221a9c017808f09060eac0c888e10a5604b20aec161017e03a415782d102ba09a413088e3115e0ab4470826782c2058c07482c9012a059c37a83ab051e12a417e81570ace03d415888e509ba2d640c086950d2e0554333859b04cd05760b0816302ba0bae15c82e985920252170c49d05de03c2166c4ad060214e4096415d817e03a4168816702c21bd40ab816305ee12b42518301059a085411088a511c204b416b852b0a7614e446688d7012a0ea423480e103220ac40ae42cd817e03a40b082cd115e0abc0b386f502ae0b4414782930536031434c82e10ad60b9c46e42cd82ae02fc07482d1051e0a4c14d82af01320b3406c42e78136006c06c42e1817e0a3c074816105620b660c088e485af12b418084ed04ed0b5601383a905a70364088808e85a305842d785ad11c20ab447142cd817e058407482af02ce006c37a4275862a2c5a0f0c025043a09d406c40bf89460bdc0b180bf01c221da05fc16102c6204c15b82af05220b3443a8269080a16ac0b181670dc20584409849d02ae12b418082ef16a2039404a846d017e137413b88730442154c09840bf82c616ac0b386e102ae07844398221017d07860b08163102611b42568301025a14ac0c881e10d410b3615784a905fa03d45a8816302ce1b840b082cd10e61424285825f106a0b3c5168027004a2184277882a859f12b425182cf06ae0e12167c16705ee0c040b28039035e07ca166c16302ce1b840b282ad09d220ac165c039004a28b2164c49d05de0392163c16702c21bac11088be857f05840b188c101d6216a015c16102c600aa15ec16102c6059439e80eb0ea50aee016811101a90ace43a80e911c50ac6074844911c90abe0b0816302ca1d7c0748744855b12b418084eb04ed00ae01588c28557003c00b837c855311341c141bb8a6a0ec40974037858e05e401b81ba81830c2406042a789960492150c4a9093a05840b281e4853f090c0dd428987ae032a142c56314c10a0e1ef83e115710a060b3816100ed09f65108341167509e619c8034847f0d4c0d940fb82c2059407d41218242050411f85f084eb0a6c1494273853a0602137c4a9093a136c1f9426d82ce05940ca80250072280a135c6f3016e1b4a0f5c4bd03d5099e11083ab010d092e134840501ae)) (q (ReplayFast.packedGroup 6 0x215c03985070a5614ec088821f027102ee0b5815e8127151c170408b82c600b442b816110260adc0b2874502ce1b8435b808300e6141c0ab83010922121c1d283ab0742097c09c886b0a32144428a803101c6056434c80c504ca09a4415810d09d606ec113402d810600b404980bb03c2022a05dc16702c2020c01680e90dea01cc2d785ab0272239428a88d5009e27ea049c16702c2020c01680e90dea088409c807302c6086412e851911aa013c532408b82c2020c01680e9051e0abc0ab808b090a0ffc20288dd021a0b6406282d081170584041802d01d20abc045826904c20434457813504ce04e2045c16702c2020c01680e90dea0a3c15780730a0e12a40ab8163095a050c062824f028a05340a781550d32090417588cd0126022c05d80cf0562111c08a844304be036446e851500320c5409c835f09ba028a05dc083005a03a40b088cd051e01cc283847f01e2054c09c80bb02ce0584041802d01d21bd414780730a0e058c28b851504ba235402682ab03cd03c602c8161010600b4074849d02c612b4177852b0722235c1ce832d11be119407880948117055c016828f049e024c0628699028609240b38161010603a437a80730a0e058c08c808b08fe0134027825d04be148405dc1590061024e0b38161010600b407486f5051e01cc2838163074a0eac12f81390a2a024c018402d810601cc0b3816102ae058c256830102ca1b0c45e87cb0e3e044c05d8117021a16b420284c505920254162802d137a04b426e812f09f605c44dc81bb097505c60ab808302c222f40b3871f02ca1f2c08b810d0b5a101405d811302c601cc1648095058a00b44de846d0a0e0e8402e81190432251428b80310892199c10341198286033c1248119011504b62d685070342066c4e086870a2e031410c8944822f020c17a80bb0226059c38f81650f96058445e80730a0e055c0b182c9012a16a409689bd044200b4062848507fe1a644dd81590aca270205dc11302ce1c7c0b287cb02c222f404180730a0e055c0b182e504d20984086898d0592025423685670ad200c44dd844907fe026c0ac80bb0d2e01340278667128a097c1d585191379044e041807305ba0b7c14c8117052a044c14e8945131a270428b89bd02e2059c38f83ab02ca1f2c13d83ff080a26ec2b4810c82e325140398513131a059c38f81650f961b0c17e8301003200940138917136605760b68351037105260ac83a50449028e11083ab014504fe0b181670dc2215c04180730432088441a8517027104f60b08163010604f409b80eb057a05942b28567015e22e404d8ab0826f020c09e82bd00e6141c0b18165026e15942b380af10aa027c423413782c6059c36e82bd09520bf40b2802b087605c434a815501ea137409f885909d604da09ec0730106141c25482fd02ce05840b1816501da03bc36b8737027a2064148815f0d2a055407a84dd027e205427584e905961ffa09ec16102ca058c39b85650ace02bc4078805013f027c558413982c2058c43980e911c104d604184a905fa03d4157816702ca13ac2748039026228b401280290e4904c60b08163105603a4447412d89520bf407a81670e3e05943e584eb09d20b2c48b410d810604344df4031810605840b18030821b05840b182b2821713440da40e182ce058446b872f00b625e206dc4fb03d502fe18782330976040412a826e810f0e340ff81ca80e701cc041c16102c6042c565407381b6058c039808701de059c0b080ed0dae02fc40a83ab044216bc0b2873702ae020c40c843b0522060434b866707fe101440788170ad20b24402809504c2043206dc07302c2058c0bd40bf80e6021c07680ef02c2058c2568301025a02fc230845f012a14dc40640bf80e6021c07780ed01b602fc0b0816301062064148843b0b56055c0a440db82c205940b18737080610144048139102d02fe043816100e603bc0768163095a0c04096808310320a442d5852b02ce1b5c0b2873702ae120c1d083a9101a202409a853b027202544018817057208541348130810f01cc0b3816102ae058c17b84ad09460c0415e80bf100e1bac0ae80db057e09a4043848307560e8445f88b7025a04d429d80e10a56025444f802b0586085414e8130810f058405f8073057a058c40380db057e10140ae843d02ae021c04a846101ab199c34285790311021e24e82ef01e2057403982bd01b60afc202816102c602fc403843d02ae04f4333868504d212b4180808704ee13740cd408782c202fc0ce88b70a56057403982bd01b60afc2028163100e10f40ab813d029606340f181470c36199c33b826902ce1bac35c84a905fa12b418088bf058e035404382d502de13844598019110a06e41af835d099e0c8426b839300be227c29f84ba833b14ac0ae8073057a036c15f840502c2058c05f8807087a055c09e814b031a078c333867704d2059c37586b909520bf42568301026a14f42a188bf058e035404382d509c222cc442816f003206e41ee835e82df06340f182d2827b01cc06d82bf02c2058c05f86b905ee128c180841f08be22dc09a88bf01aa0b8429e85470a8603845a88b37169200ac28581d709c2097425d888502de07ba06ac4dd017e058403982bd01b60afc202826902c6201c21e808300560a7406a4135895a0c0429b812c81b705740b080bf00e6) (ReplayFast.packedGroup 6 0x2edc1168bbf00562bbc20d822881af0bbc04680d585fa095c5eb40cd85fa0bdc18082ef0199033e0b081650662032a012c49d095a14ac02c839b06020bbc10682fd05ee2c0c50a8ae9071a080c01240cd83fe080c574402582ce05943cb870f004a23d2063c16702c203cc07040c587120e3453b40bf870e0a02046c2f7060207b2020c49d09460734020808c8177042414340b7850e00aa058c30d042d02a60b38161015102be1ca820c815700540088a32815303fc054870b00c21bb2054c16702c2031a052c0a5150629bc0fd8389039502961c58087039607e457a40a381ea043c2088122806f090c01b40a183f605fa04fcb9b174e10845d2409d84662f34118409b88b2047a01bc0370461007606f8125003a040a04cc33f046d024e31c8605064e024c0bf409582ee05e40ca81d9014a05fa049c19504090236217802a81170934066408587162eca041c195006502061f0832880e705940b180aa80d708d41cc4037899a00da032c4fb00c9018e26d80b0808b01040ea4031871e080c031402d8446082a015c16102c6020c1748031010600b401580ed02c205940b180ef0e6e09a420281670dae16b4039850702ae118415c8045103210ec14881590d2e1a6433380c5074a0eac10c880b102a146412e404580560ae401684610062020c076816102ca058c077873704d2059c36b85ad00e6141c2548157095a011421c84371016203c28a8521102a0974110828d0146031426e84df0d4e20240c88193062a14b42bd8359101a0cb4408404580e6020c016802b01da03bc02282b908c200c40b0816502c61cdc20285ad02ae051c60981a2808b058c0b381610dae0e941d5880b0a2a2052015c0310b5a00b404180730a0e059c0b0815702c60af42028269010203ac21e86eb059202542308085004e0ea403580450cce0b7c10c869702b2097428b802a810b00b40b081630106020407582c9012a11840b386eb087a00c415e84050b5a055c04283a501a902160168083010203ac0b088b302c601cc26286b905920254230843d00620af413484050b5a141c25484ad060222d4042808b0622011428885150056068426e8359179e04ba022c16102ce1bac0ab88bf058e0eac022408b82c2020c016808101d610f401882bd04d2101404582751171022e04d80d9079630a42f2408582c2059c00d86ea8103020c01682bd02ce058c36e801b02c2058c041807305920254016880708c6059c36e8031057a09a420285ad0a0e055c045808d10b2020416f82191066146428b8853029200aa040c16302ae0af40b386dd02c2201c231808d10b20b140408084811b08841d580848117058c041802d057a10ec21b841d005621545a1856b00fe211c04e8ab0810b02140a581e3011902060b381630dba141c0ab8487074a214c28c851501c600ac062869902b101ae01383a9008b05bc0a5403180d600b4041803101d6058407688c1087a01cc2838163095a0c04164813d012a00ac230829d02b21a34609804505b60b1c0c884eb0a5604ba022c031010600b407680eb02c2230409e802b053a10f4039850702b21a540aa806b02ce1bac25482fd01ea13742758045030e22fa035c02d010600c4075816101da23040b2875302ce1bac21e80730a0e22141328025027a00ac14e81590d260a6c5f680a9117215a44548099047101161d583a9117e13a44594031805a020c09b816102c60afc0778816805b020c25482fd02ce058c01688570dc2011410e8221105604e4018810d09d603d2018c02d008a020c0b1885702ce1b84110813901020874415821510820b8c0b0881302ca1d1417e82ef080a00c406b80b5016e091c4264031805a011409f803102c6059c3708219106a01cc0418857044204e428c8867088a0b7c283806b0bc90216099813b04a2035a040c16302ce1b8410e882b042a21040b2874505fa12b41808019004e0214040886109da06dc0978209145d01160b08163005a204c0b2874502ce1b8442b86b7010601cc17e8301008a0284099809f05ba0a3414588351092144c2b3810d080a022c06b8019004a009c415815d10c1022e0398163005a0114050805902c2204c0b386e100b6210402e886b0126215c04f828b1092159c0868083051a20d428b8139012a04ec04582b70a0e178c2f48c1302aa02bc0c384e1026102be0b1830105de064c0c8857d0a5621340c282108143058c01681650e8a059c370801b0141027e0b28163005a1d14022809f021a09a42d6885702c2204c15b81570526188c0b28163005a1d1404f810d080a058404182c9031215e404a409f82ca058c01687450ace1594424886f015e027a050c0450116058c016885702c2204c15b81670dc2055c046802f0176043405085671092280414581448177058c0b3802d0dc2022c046802f008a215c0b08813056e05943a280730952127417e815705de16b4134824b028a02d405b80b9051a2134438883504ae0fc4289851d017d02860b28163005a1d141308567109101160458163005a059c37080450176028404640bb82ca058c3a2816700361b82050c163005a215c018829100e6141c05d85d2808b05840b1802d1026059c37086b7093a12b418082ef00b2016c02e884110d6033c107839b01420112067c02d02c6058440981670dc20174435805b1082020c16480950116))) (q (q (ReplayFast.packedGroup 6 0xd7404186050c7205f41948aec80bb0ce41ab80db00b22a7c0038a1a806b059c0b2803480b3016453d81c915050166050832480af058c0b283cf015901460b38165006600d40ca833900d1011e0b38165006600d41ab8058805b059c0b0802700f603e2013c16702c2009c016804700ae1b9c0308702808f059c0b081630db6018436b402d82c2058c028805d009e2002013c027009e03a2013c16702c61c1402b86de804b0bf417b830105de280c527833f07710006000802501ee02da012c001093a05840b184a3016e10b4005c03b0211000604680250952127417b84ad0602039c005830b00020fc4031839b004e07c2000c0250016136c185808d05ee0c041778001031e037c1074001804a002c26d830b011a069424e84ad034e000c023800102060e6c1e6811a80170094073808d031605a4005822b000e2a32005c08d03160094073802d095212741f984ad07320694032800b1452158c510400b80da062c0038a6900162a8a036c3e107d22d02032ca1b14ee2c9c54f8b1d01a20f8c095402d89520094073849d07e600b40804047811a05b40438230805b0c3c04682430462021c001402789b20352005c00b00e10096046818b004a023c012804702ca059c0138033054200d419c8195005a2adc5788259168100b6013808d02ca059c01981af008e062c012816d054208c413f8035067207640168065151a003451c406587c2029c02c402d95ce2ad40e78080804f0234016818b004e0bf4180829f036e1344000405985fa059c1808165032a06dc13c8068808f011c05b80f71511011e01281d902c2059402c80470192032c12683d7161601940458aed010a056c20d863b035600aa032c08b15dd011e012849d05de00b425483f3013a04040828046804f00940ec806502c2059401380cb01220f5c5778ae715ea2bb40ad80cd00d9009e0b38161093a12b41cb830105de083403c806501420254049802703f207fc57a402782ce05840b281c30f2e1c3c45186150c720c9c1958339004e02e401a8a0a81270c04177820d02c6059459180c301262a7a050c0a11636031459140a187160e3c598409586020bbc106849d095a0e5c0b1816516062c1c5808a9907160334049c83f012e1e5a048c16102ca0324065824d07ae022c58380311601022e0d68bab038101960b38161093a12b41cb830105de083403c806514dd021e08280b680cb2a0c0508a728003000417b830101bd00b601284a9093a059c0b08165010e00b40458075050215042a280cb00ca0fb2045c08b004a2bb4573802d03b22ad457c83e9012209fc0e286150c7202fc195409185de0272045c025011602340c5808f953e0034527408b805a021c04681d902ce058403a807703ea151429d83870a82022c015827f0316035c25a8309061e023c0df80950c2a05b431c809302520cac193828304f9023e54c801515fd022e06c8065861e035a01cc1f5012100be0b081650c721814195818307ae022a016c02f14f6029457781f903b2070c0178a7b014a2bbc0fc8025093a12b41cc82ef005a021c17b83010c2a18140bf81950252287c0cc8b2d00ca07c2017c08d004a0bbc016849d095a0e64052802f011a062c534800d145d00be0ec816702c2058c017838b15da06b40fc8619176e00e437486db011e0d9c20d80eb02122b02047c055149d00e60fc838b02c2058c0b2817500ba200c04b818b153d00be0ec80e301d203845dc81cb06ca047414782b503f207dc3248aed0c7201240b0816502ea0c9c4fe816702c2055c0b28339004e0ea4508808f007200bc0b6814504c222b2070c0e902ca05840ba81d9009e290c52781ad03f2185431c860501c103a60b08163107e016c40640e383b2059c0b081630e1e1bc436f81f901c6015452140e382c2058c5dc827f01d2041c55f40a5804a1274256839905de00b40438b03160229cc0718b010716058c0b386df02c20bdc18081f1148e029402a80f8814b127417780a481c7038c1c5849d02c2058c17b830105de016c40681f1148e013c05288d281c70e2c0b3870f02c620fc24e82f706020bbc0f88a47009e25d4052c51901ca049a043c025093a0bf40b3816305ee12b418082ef02ca0e5c1068281010e2c0c5838ae9160229cc52380c5040620fc387807b009e285413c81de810f12742568025072e0a0418082ef041a07640b38163014a021c0718b2315ea2a0c52e838b03f203b2071c08706020bbc106816702c603140718a6f145e07ec076c83f009e1c3a071c30105de08340b3816302ca03340e1883f0f2e1c3c30a804f0c7218145218a4f01c305fc12d826c814b1274256839716362bbc5988a7b071e080c35f8002810f029453b8087164502de24e82f709460bbc05b4025811a062c01282f7060207c40708aad001a2972070c30b09ae035206fc1f101ab13ec10b40b7850e10cc0154025811a0384012803b05de035424e82f709460bbc07d842f016d00960ec8025011a062c06f40e183b20094046818b06020bbc295820d02ce058403a80df94e629bc050ca6903f6070c30a860502ce059400380a10106281a06bc08d05ee0c0410b81f0804b035c06681d902c20594064824d004a08c413f80df177e2bea06fc6070c2e06fc58540d9893a128c2164025849a033404681d902ce05940b68033004a070c30a86190c0a) (ReplayFast.packedGroup 6 0xf340b2801502ce01f40058001095212741f78023006200541e980c0803700540b381651466280c02b807d004d00260b081650012006c00f8754804f0bbc17e82f7060207a40058001095212741f78a4f07c2009a015c02502d200ac0168019005e0054005816702ca001c501807d149e0f841e68a54805f0f5c00a800b02ce05940178007140601f452783e102462952017c01500160bf417b830105de28cc02b81e907c62982016c015001a00140168315005d00c654f83e1154500be1eb8169002a002c0b381650316048c504803900fa0f8454f402d82ce05840b1802d0dae012c405402d82ce058402a80490ddd00ae0128015000212a424e816702ca00b400680050046062c0158a08805b00940138015000212a424e816702ca00a40038a03005701f41f9402982d20062013c16902c2058c0b288110eba025c00c4025804e003c0098a3305de0bf417b8301002a015c0124027802a0bf40b182f706020bbc0b28bfd001a2fdc549402382ce05840b186f30092204200ac015162d00861e882450ae900560088015002e0066519818b147d002e0008abc8013059c0b081650dda0084366400383162822000c00300020ce401a8a2c8007006400080e705fa059c1808165000a0084003801f00461b3c519818b0361000600080030316002c0048a3e801700140004003800603ec0058aa30ac62aba012c28503d1002e00380008007002c04740018016000401280031406003c5074025949e003c56b400381ce0bf40b3830102ca00d411f80328003039c0008045093a05842518165031602ac047830b01f6032c0648089000610bc01e8041005608b40e881790086133c01a8a75013e0cb4063400b82c2059401d80e7004e002c0128a95031600245674025800e009a005c16102ca0a24013801900160c8425484ad065201a431e8199032e2f1c0c1802d004a00c4003802f06b600a401ccadb03162a8a017c16702c21c8c02d88ca804b00940178a7e805b009c0128321095212741f6802d005f014c0038a68805b12a4190849d07da0ca431e8bc7030607d401380690332009400c8001095a00c4003802906b602a4044806a8053000402b8aad154e140c085402786420a840b081650512009c5018011001a285c02b8a08804f039c0288a430022003457580e7008e015c54a4025800205840b2803d007600b2005c16502c212a4190849d076e0792000c001004a00ac0b08165019208b40398a3305de0bdc18082fd000201640098bfc800300fc0128001016e05840b1800a800301740008005140d000602e8059007e000401280b505fa059c0b0815702c60bdc18082ef02ca039c10581b1004e27fc5748a1515a2065c03d86ff0db21b3c37286f90dee10f414c80eb08c6084c10081210282034c0a840278602016417e805d01ce06c4177820b009a009c01f8001004a00ac13f816702ca013c5678a0f005e07e403d8ad70df21b440148039069a1c2a027c16702c2058c0ed8005142207e438188931062013c08e405d804e016417e81670602059401a803306ae039c0d9404d80b200fc0078ad8804f016401f8001004a00ac13f8167095a128c18082ef0702039c105805d00be009c1c3806300c22c0c5778a1f009a2b62030c37700c1018e0b38aff15d6285c56a804d83f20132030c30105fa06c40b38061159e283c56881f900f61c32030c2fd02ce0bdc18082ef00c22ba450a819700f61bea030c1db1771017e18082fd0362128c25683810002281c5368a6f14e629ec53a81db032e0ddc477405d80b20174536801714e901760b28161007e032c18082ef01ce082c25184ad0702000424e802707320cb401a4059807e0004012802b02c20594064822d17a9010e17e830102f205cc26181b6805f0e2c0fc81c7005e185201fc02500560bdc177803f00860a1a01fc02500560584177816305ee02ea01cc19703322b72012c16702c20c0417780e7004a00e401f8075015e01da01cc0391511014e0c5805714da026453a403980720164073802508560bbc17b828704660934180820b061a014c001836f06e601740e086070c2e2994037802680bb28540028a4680a701640298039004a03ec21582ef05ee0a1c119824d00a22ca202cc0e715f5014e0b081650511013603d81db0e0500e60b08165007200ee12680c8807300e401282f7060207c427e81ed01ce12a424e82fd02c2059406583ed0162033c2698035036e0a7a01cc03b06020bbc073820b004a0c34001836f06e600e42b18a7e807300e4013c16702c2058c01380f900a624d4026883c80a7016c02f88d280770c0417780e7041600945848af9150e29840fc830d02c6000c1b78373004e06f4029883c804b12742518025085900e62b18a54804b039c0b0816501f6009458d8aef019603241eb824d00a229440028a1e804b00940b0816501960eec0fe8a47001a2a62012c30f0006009424e84a3007610ca016c16702c201d401c8076804b0c0417780e704160004544849d05de058407284ad01f601ac18780e70836058c2518165019603241eb83bb049a02b402e838100b200d40548025005a021450d4059883612a40b384ad02ca0ce41ad8359006606bc276812701420da4324863900b22b5c00b8b0e80bb12b42518067054e0ce420d84a902ce12b40b2837505520d9c324863900ba)) (q (ReplayFast.packedGroup 3 0xc2411880b3054a037404d400180022f5a001c3cd0006048a000c001006d000e00e8001802a0004254849d02ce05940128003000e0034002818b141201f41f9800d000a28240b2801502ce01f454f800b001200641f48aae803300340028a09034a000417e82ef04ae059c0b1884b00921c62004c00b02ce05840b18165017a098c024826a800f00940048a4f02ca00540b3807d1406001c0144009804a05a400c8025000e280c0d28a430642002c00084a9093a0bf40b182ef02ca095c53083f307d2094c42580970f79000e012801502ce059401580c10012000c0068a0300fa0f3401340038012006c00180150182) (q (ReplayFast.packedGroup 2 0x32005c00b174d003e007801316e100662b18b88802b00542b18ba0802b00540018b9e801b2e440068b7a802b2e740088b7a8013008412283d10206131425f823100120052002c24500090056117857304e2028a005c563175100161e9800480130a9411d40038996000a003c2a301fa026a002c4cb0aea) (ReplayFast.packedGroup 1 0x5000600040098017000e2e52002c00500160044006400797b6091400483d100fe001c059400180020052006c019170d00160028001001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20541 : (runProg 6 (evenMask 217) (s20541,get4 s20541 0) p20541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h61 h67 h70 h73 h89 h122 h123 h125
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s20541 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z5058,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1165,(R (R Z5951 u61 61) u125 125),Z1165,Z1165⟩,(R u48 Z2259 48),Z3488⟩,⟨⟨Z359,Z5195,Z359,Z359⟩,⟨(R (R Z1489 u25 25) u61 61),Z6152,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,(R u48 Z2457 48),Z3861⟩,⟨⟨Z659,Z5347,Z659,Z659⟩,⟨(R u96 Z1655 96),Z6458,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2719 113),Z4798⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5579,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1972 u70 70),(R (R Z6999 u70 70) u123 123),(R Z1972 u70 70),(R Z1972 u70 70)⟩,Z3018,Z4949⟩⟩,⟨⟨⟨(R u2 Z156 2),Z5076,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨(R u32 Z1221 32),Z6002,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2313,Z3531⟩,⟨⟨Z478,Z5225,Z478,Z478⟩,⟨(R u96 Z1547 96),Z6200,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2479 112),Z3883⟩,⟨⟨Z694,Z5376,Z694,Z694⟩,⟨Z1765,Z6580,Z1765,Z1765⟩,Z2780,Z4860⟩,⟨⟨Z1016,Z5679,Z1016,Z1016⟩,⟨(R u48 Z2039 48),(R (R (R Z7566 u61 61) u123 123) u125 125),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3236,Z4976⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5110,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u89 Z1341 89),(R Z6048 u70 70),(R u89 Z1341 89),(R u89 Z1341 89)⟩,(R u48 Z2360 48),Z3653⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5265,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),Z6314,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u113 Z2551 113),Z4512⟩,⟨⟨Z742,Z5453,Z742,Z742⟩,⟨Z1828,(R Z6646 u123 123),Z1828,Z1828⟩,Z2829,Z4913⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5745,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,(R (R Z2134 u73 73) u121 121),Z3328,Z4999⟩⟩,⟨⟨⟨Z320,Z5152,Z320,Z320⟩,⟨(R u32 Z1425 32),(R (R Z6094 u70 70) u123 123),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2404 48),Z3758⟩,⟨⟨Z614,Z5303,Z614,Z614⟩,⟨(R u32 Z1635 32),Z6384,(R u32 Z1635 32),(R u32 Z1635 32)⟩,Z2646,Z4763⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5537,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1871,(R Z6904 u70 70),Z1871,Z1871⟩,Z2892,Z4933⟩,⟨⟨Z1114,Z5816,Z1114,Z1114⟩,Z2204,Z3427,Z5021⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z5063,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1193,Z5962,Z1193,Z1193⟩,(R u112 Z2273 112),Z3503⟩,⟨⟨Z375,Z5199,Z375,Z375⟩,⟨Z1519,(R (R Z6166 u61 61) u125 125),Z1519,Z1519⟩,(R u48 Z2463 48),Z3866⟩,⟨⟨(R Z666 u73 73),Z5356,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6486 u123 123),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2748,Z4815⟩,⟨⟨Z971,Z5586,Z971,Z971⟩,⟨Z1989,(R (R (R (R Z7036 u61 61) u70 70) u123 123) u125 125),Z1989,Z1989⟩,Z3077,Z4956⟩⟩,⟨⟨⟨Z161,Z5082,Z161,Z161⟩,⟨(R u96 Z1238 96),(R Z6022 u123 123),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2336,Z3589⟩,⟨⟨Z504,Z5236,Z504,Z504⟩,⟨(R u96 Z1557 96),Z6212,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2483 112),Z4056⟩,⟨⟨Z704,Z5381,Z704,Z704⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6598 u61 61) u125 125),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2786,Z4868⟩,⟨⟨Z1022,Z5704,Z1022,Z1022⟩,⟨(R u48 Z2048 48),(R (R (R Z7768 u61 61) u123 123) u125 125),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u48 (R u32 Z3274 32) 48),Z4981⟩⟩,⟨⟨⟨(R u2 Z258 2),Z5122,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨(R u122 Z1351 122),(R Z6056 u70 70),(R u122 Z1351 122),(R u122 Z1351 122)⟩,(R u48 Z2364 48),Z3663⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5270,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1600 96),(R Z6342 u123 123),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2555 113),Z4720⟩,⟨⟨Z749,Z5476,Z749,Z749⟩,⟨Z1845,(R (R Z6670 u61 61) u125 125),Z1845,Z1845⟩,Z2834,Z4921⟩,⟨⟨Z1070,Z5752,Z1070,Z1070⟩,(R Z2161 u58 58),Z3337,Z5006⟩⟩,⟨⟨⟨Z330,Z5164,Z330,Z330⟩,⟨(R u32 Z1432 32),Z6102,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2409 48),Z3763⟩,⟨⟨Z621,Z5309,Z621,Z621⟩,⟨(R u96 Z1643 96),Z6404,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2671,Z4770⟩,⟨⟨Z883,Z5542,Z883,Z883⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6909 u70 70),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u122 Z2988 122),Z4937⟩,⟨⟨Z1126,Z5851,Z1126,Z1126⟩,Z2209,Z3436,Z5032⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z5067,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1199,Z5978,Z1199,Z1199⟩,(R u112 Z2280 112),Z3512⟩,⟨⟨(R Z403 u70 70),Z5205,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u32 Z1523 32),Z6176,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2468 48),Z3875⟩,⟨⟨Z676,Z5363,Z676,Z676⟩,⟨Z1712,Z6536,Z1712,Z1712⟩,Z2763,Z4820⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5611,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1997,(R (R Z7214 u61 61) u125 125),Z1997,Z1997⟩,(R (R Z3180 u58 58) u61 61),Z4968⟩⟩,⟨⟨⟨Z187,Z5088,Z187,Z187⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6032 u70 70),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,(R Z2344 u125 125),Z3617⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5252,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1572,(R (R Z6230 u61 61) u125 125),Z1572,Z1572⟩,(R u113 Z2506 113),Z4084⟩,⟨⟨Z724,Z5417,Z724,Z724⟩,⟨Z1799,Z6614,Z1799,Z1799⟩,Z2797,Z4900⟩,⟨⟨Z1036,Z5711,Z1036,Z1036⟩,(R u112 Z2064 112),(R u112 (R u96 Z3300 96) 112),Z4986⟩⟩,⟨⟨⟨Z263,Z5138,Z263,Z263⟩,⟨Z1379,(R Z6070 u70 70),Z1379,Z1379⟩,(R u112 Z2378 112),Z3672⟩,⟨⟨Z567,Z5275,Z567,Z567⟩,⟨(R u96 Z1604 96),Z6354,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2602 113),Z4737⟩,⟨⟨Z773,Z5487,Z773,Z773⟩,⟨Z1852,(R (R Z6686 u61 61) u125 125),Z1852,Z1852⟩,Z2838,Z4925⟩,⟨⟨Z1082,Z5788,Z1082,Z1082⟩,(R u122 Z2172 122),Z3388,Z5013⟩⟩,⟨⟨⟨Z342,Z5178,Z342,Z342⟩,⟨(R u96 Z1446 96),Z6120,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2429 112),Z3828⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5327,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1647 96),Z6422,(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2675,Z4776⟩,⟨⟨Z924,Z5546,Z924,Z924⟩,⟨Z1907,(R (R (R Z6916 u61 61) u70 70) u125 125),Z1907,Z1907⟩,(R u122 (R Z2994 u121 121) 122),Z4941⟩,⟨⟨(R Z1145 u70 70),Z5862,(R Z1145 u70 70),(R Z1145 u70 70)⟩,(R Z2238 u123 123),Z3451,Z5036⟩⟩⟩,⟨⟨⟨⟨Z141,Z5071,Z141,Z141⟩,⟨(R u32 Z1215 32),Z5992,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2287 112),Z3524⟩,⟨⟨Z471,Z5213,Z471,Z471⟩,⟨(R u32 Z1533 32),Z6186,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2474 112),Z3879⟩,⟨⟨Z680,Z5372,Z680,Z680⟩,⟨(R Z1760 u66 66),(R (R Z6568 u61 61) u125 125),(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2776,Z4843⟩,⟨⟨Z999,Z5665,Z999,Z999⟩,⟨Z2025,(R Z7451 u123 123),Z2025,Z2025⟩,(R Z3208 u125 125),Z4972⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5101,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R Z1330 u25 25) u58 58),(R Z6038 u70 70),(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,(R u48 Z2350 48),Z3644⟩,⟨⟨Z519,Z5261,Z519,Z519⟩,⟨(R u32 Z1576 32),(R Z6286 u123 123),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2513 113),Z4212⟩,⟨⟨Z738,Z5426,Z738,Z738⟩,⟨Z1818,(R (R Z6628 u61 61) u125 125),Z1818,Z1818⟩,Z2822,Z4905⟩,⟨⟨Z1041,Z5727,Z1041,Z1041⟩,Z2084,Z3320,Z4994⟩⟩,⟨⟨⟨Z300,Z5144,Z300,Z300⟩,⟨Z1413,(R Z6080 u70 70),Z1413,Z1413⟩,(R u112 Z2390 112),Z3708⟩,⟨⟨Z591,Z5288,Z591,Z591⟩,⟨(R u32 Z1628 32),Z6370,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u113 Z2614 113),Z4752⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5507,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1865,(R (R (R Z6710 u61 61) u123 123) u125 125),Z1865,Z1865⟩,Z2866,Z4929⟩,⟨⟨Z1095,Z5807,Z1095,Z1095⟩,Z2193,Z3397,Z5017⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5186,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1456 96),Z6136,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2435 112),Z3854⟩,⟨⟨Z652,Z5342,Z652,Z652⟩,⟨(R u96 Z1651 96),(R Z6442 u123 123),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2680,Z4785⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5561,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1934,(R (R Z6957 u70 70) u123 123),Z1934,Z1934⟩,(R u57 Z3000 57),Z4945⟩,⟨⟨Z1160,Z5872,Z1160,Z1160⟩,(R u48 Z2248 48),Z3456,Z5053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z5059,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨Z1167,(R Z5954 u70 70),Z1167,Z1167⟩,(R u48 Z2260 48),Z3498⟩,⟨⟨Z360,Z5196,Z360,Z360⟩,⟨(R u89 Z1504 89),Z6154,(R u89 Z1504 89),(R u89 Z1504 89)⟩,(R u48 Z2458 48),Z3862⟩,⟨⟨Z660,Z5349,Z660,Z660⟩,⟨(R u96 Z1656 96),Z6462,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2720 113),Z4799⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5580,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1974 u70 70),(R (R Z7007 u70 70) u123 123),(R Z1974 u70 70),(R Z1974 u70 70)⟩,(R Z3073 u58 58),Z4950⟩⟩,⟨⟨⟨(R u2 Z157 2),Z5077,(R u2 Z157 2),(R u2 Z157 2)⟩,⟨(R u96 Z1229 96),Z6004,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R Z2318 u61 61),Z3533⟩,⟨⟨Z497,Z5227,Z497,Z497⟩,⟨(R u96 Z1548 96),Z6206,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2480 112),Z3884⟩,⟨⟨Z695,Z5377,Z695,Z695⟩,⟨(R (R Z1786 u33 33) u51 51),Z6586,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2781,Z4862⟩,⟨⟨Z1017,Z5692,Z1017,Z1017⟩,⟨(R u48 Z2044 48),Z7569,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R Z3260 u123 123) u125 125),Z4977⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5111,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u122 (R u89 Z1342 89) 122),(R Z6050 u70 70),(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,(R u48 Z2361 48),Z3654⟩,⟨⟨Z544,Z5266,Z544,Z544⟩,⟨(R u32 Z1581 32),Z6328,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u113 Z2552 113),Z4536⟩,⟨⟨Z745,Z5455,Z745,Z745⟩,⟨Z1834,(R (R Z6650 u61 61) u125 125),Z1834,Z1834⟩,Z2830,Z4915⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5746,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,(R (R Z2135 u73 73) u121 121),Z3331,Z5001⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5156,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),(R (R Z6096 u70 70) u123 123),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2405 48),Z3759⟩,⟨⟨Z616,Z5304,Z616,Z616⟩,⟨(R u32 Z1636 32),(R (R Z6398 u61 61) u125 125),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2648,Z4767⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5538,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1873,(R Z6905 u70 70),Z1873,Z1873⟩,(R u57 (R u49 Z2907 49) 57),Z4934⟩,⟨⟨Z1116,Z5834,Z1116,Z1116⟩,Z2205,Z3432,Z5029⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z5064,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1195,Z5966,Z1195,Z1195⟩,(R u112 Z2274 112),Z3505⟩,⟨⟨Z377,Z5201,Z377,Z377⟩,⟨(R u32 Z1520 32),(R (R Z6168 u61 61) u125 125),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2465 48),Z3868⟩,⟨⟨(R Z667 u73 73),Z5357,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6490 u61 61) u125 125),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2749,Z4816⟩,⟨⟨Z980,Z5597,Z980,Z980⟩,⟨Z1990,Z7188,Z1990,Z1990⟩,(R Z3078 u58 58),Z4958⟩⟩,⟨⟨⟨Z184,Z5083,Z184,Z184⟩,⟨(R u96 Z1245 96),(R Z6024 u123 123),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2339,Z3614⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5237,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1559 96),Z6216,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2484 112),Z4060⟩,⟨⟨Z720,Z5391,Z720,Z720⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6600 u61 61) u125 125),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2787,Z4875⟩,⟨⟨Z1024,Z5706,Z1024,Z1024⟩,(R u48 Z2050 48),(R u48 (R u32 Z3280 32) 48),Z4982⟩⟩,⟨⟨⟨(R u2 Z260 2),Z5132,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨(R u122 Z1353 122),(R Z6062 u70 70),(R u122 Z1353 122),(R u122 Z1353 122)⟩,(R u112 Z2375 112),Z3668⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5271,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1601 96),(R (R Z6346 u61 61) u125 125),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u122 (R u113 Z2556 113) 122),Z4732⟩,⟨⟨Z766,Z5478,Z766,Z766⟩,⟨Z1846,(R (R Z6672 u61 61) u125 125),Z1846,Z1846⟩,Z2835,Z4922⟩,⟨⟨Z1071,Z5771,Z1071,Z1071⟩,(R Z2162 u58 58),Z3339,Z5007⟩⟩,⟨⟨⟨Z335,Z5167,Z335,Z335⟩,⟨(R u96 Z1440 96),Z6112,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2410 48),Z3764⟩,⟨⟨Z622,Z5311,Z622,Z622⟩,⟨(R u96 Z1644 96),Z6410,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2672,Z4773⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5543,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1899,(R Z6910 u70 70),Z1899,Z1899⟩,(R u122 Z2991 122),Z4938⟩,⟨⟨Z1139,Z5852,Z1139,Z1139⟩,Z2230,Z3437,Z5033⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z5068,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u32 Z1203 32),Z5980,(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u112 Z2281 112),Z3514⟩,⟨⟨(R Z405 u70 70),Z5208,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u32 Z1530 32),Z6178,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2471 48),Z3876⟩,⟨⟨Z677,Z5366,Z677,Z677⟩,⟨Z1723,Z6548,Z1723,Z1723⟩,Z2769,Z4821⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5612,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z2002,(R Z7255 u123 123),Z2002,Z2002⟩,(R (R Z3181 u58 58) u61 61),Z4969⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5091,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z6034 u70 70),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,(R Z2345 u125 125),Z3618⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5258,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1573 32),Z6238,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2507 113),Z4092⟩,⟨⟨Z735,Z5420,Z735,Z735⟩,⟨(R Z1814 u67 67),Z6616,(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2807,Z4902⟩,⟨⟨Z1037,Z5712,Z1037,Z1037⟩,(R u112 Z2067 112),(R u112 (R u96 Z3306 96) 112),Z4991⟩⟩,⟨⟨⟨(R u2 Z264 2),Z5139,(R u2 Z264 2),(R u2 Z264 2)⟩,⟨Z1380,(R Z6072 u70 70),Z1380,Z1380⟩,(R u112 Z2385 112),Z3675⟩,⟨⟨Z579,Z5277,Z579,Z579⟩,⟨(R u96 Z1606 96),Z6356,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2604 113),Z4745⟩,⟨⟨Z774,Z5502,Z774,Z774⟩,⟨Z1854,(R (R Z6688 u61 61) u125 125),Z1854,Z1854⟩,Z2841,Z4926⟩,⟨⟨(R Z1089 u81 81),Z5791,(R Z1089 u81 81),(R Z1089 u81 81)⟩,(R u122 Z2182 122),Z3393,Z5014⟩⟩,⟨⟨⟨Z346,Z5183,Z346,Z346⟩,⟨(R u96 Z1450 96),Z6122,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2431 112),Z3829⟩,⟨⟨Z646,Z5330,Z646,Z646⟩,⟨(R u96 Z1648 96),Z6432,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2676,Z4778⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5548,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1912,(R Z6932 u70 70),Z1912,Z1912⟩,(R u122 (R Z2995 u121 121) 122),Z4942⟩,⟨⟨(R Z1147 u70 70),Z5865,(R Z1147 u70 70),(R Z1147 u70 70)⟩,(R Z2240 u123 123),Z3452,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z5072,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u32 Z1216 32),Z5994,(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2295,Z3525⟩,⟨⟨Z472,Z5217,Z472,Z472⟩,⟨(R u32 Z1534 32),Z6194,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2475 112),Z3880⟩,⟨⟨Z689,Z5373,Z689,Z689⟩,⟨(R Z1761 u66 66),Z6570,(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2777,Z4848⟩,⟨⟨Z1005,Z5666,Z1005,Z1005⟩,⟨Z2027,(R (R Z7452 u61 61) u125 125),Z2027,Z2027⟩,Z3228,Z4973⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5104,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1332 u25 25) u58 58),(R Z6040 u70 70),(R (R Z1332 u25 25) u58 58),(R (R Z1332 u25 25) u58 58)⟩,(R u48 Z2351 48),Z3645⟩,⟨⟨Z522,Z5262,Z522,Z522⟩,⟨(R u32 Z1577 32),(R Z6288 u123 123),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R (R u113 (R Z2521 u81 81) 113) u121 121),Z4216⟩,⟨⟨Z739,Z5427,Z739,Z739⟩,⟨Z1819,Z6630,Z1819,Z1819⟩,Z2823,Z4907⟩,⟨⟨Z1042,Z5733,Z1042,Z1042⟩,Z2110,Z3322,Z4995⟩⟩,⟨⟨⟨Z308,Z5145,Z308,Z308⟩,⟨(R u32 Z1414 32),(R Z6084 u70 70),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2401,Z3710⟩,⟨⟨Z593,Z5291,Z593,Z593⟩,⟨(R u32 Z1629 32),Z6374,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u113 Z2617 113),Z4754⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5508,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1866,(R (R (R Z6712 u61 61) u123 123) u125 125),Z1866,Z1866⟩,Z2867,Z4930⟩,⟨⟨Z1101,Z5811,Z1101,Z1101⟩,Z2201,Z3399,Z5018⟩⟩,⟨⟨⟨Z354,Z5189,Z354,Z354⟩,⟨(R u96 Z1457 96),Z6138,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2436 112),Z3858⟩,⟨⟨Z653,Z5344,Z653,Z653⟩,⟨(R u96 Z1652 96),(R (R Z6446 u61 61) u125 125),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2708 113),Z4790⟩,⟨⟨Z936,Z5562,Z936,Z936⟩,⟨Z1946,(R (R (R Z6958 u61 61) u70 70) u125 125),Z1946,Z1946⟩,Z3005,Z4946⟩,⟨⟨Z1161,(R Z5879 u70 70),Z1161,Z1161⟩,(R u48 Z2249 48),Z3460,Z5055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z5060,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1181,(R Z5956 u70 70),Z1181,Z1181⟩,(R u48 Z2261 48),Z3500⟩,⟨⟨Z365,Z5197,Z365,Z365⟩,⟨(R u89 Z1509 89),Z6156,(R u89 Z1509 89),(R u89 Z1509 89)⟩,(R u48 Z2461 48),Z3863⟩,⟨⟨Z664,Z5351,Z664,Z664⟩,⟨(R u96 Z1657 96),Z6476,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u113 Z2726 113),Z4805⟩,⟨⟨Z967,Z5582,Z967,Z967⟩,⟨(R Z1976 u70 70),(R (R Z7020 u70 70) u123 123),(R Z1976 u70 70),(R Z1976 u70 70)⟩,(R Z3074 u58 58),Z4951⟩⟩,⟨⟨⟨Z158,Z5078,Z158,Z158⟩,⟨(R u96 Z1232 96),Z6008,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2330,Z3564⟩,⟨⟨Z498,Z5230,Z498,Z498⟩,⟨(R u96 Z1549 96),Z6208,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2481 112),Z3885⟩,⟨⟨Z697,Z5379,Z697,Z697⟩,⟨(R (R Z1787 u3 3) u33 33),Z6588,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2782,Z4863⟩,⟨⟨Z1018,Z5697,Z1018,Z1018⟩,⟨(R u48 Z2045 48),(R (R Z7747 u61 61) u125 125),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3261 u125 125),Z4978⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5114,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u122 (R u89 Z1343 89) 122),(R Z6052 u70 70),(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,(R u48 Z2362 48),Z3656⟩,⟨⟨Z545,Z5267,Z545,Z545⟩,⟨(R u32 Z1582 32),Z6332,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u122 (R u113 Z2553 113) 122),Z4620⟩,⟨⟨Z746,Z5459,Z746,Z746⟩,⟨Z1840,(R (R Z6652 u61 61) u125 125),Z1840,Z1840⟩,Z2832,Z4916⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5749,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z2158,Z3333,Z5002⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5157,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1430 32),(R (R (R Z6098 u61 61) u70 70) u125 125),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2407 48),Z3760⟩,⟨⟨Z617,Z5305,Z617,Z617⟩,⟨(R u32 Z1638 32),(R (R Z6400 u61 61) u125 125),(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2664,Z4768⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5540,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6907 u70 70),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u122 Z2984 122),Z4935⟩,⟨⟨Z1117,Z5837,Z1117,Z1117⟩,Z2207,Z3433,Z5030⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5065,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1196,Z5972,Z1196,Z1196⟩,(R u112 Z2275 112),Z3506⟩,⟨⟨Z378,Z5202,Z378,Z378⟩,⟨(R u32 Z1521 32),Z6170,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2466 48),Z3873⟩,⟨⟨(R Z669 u73 73),Z5358,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6492 u61 61) u125 125),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2750,Z4817⟩,⟨⟨(R Z984 u81 81),Z5603,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1993,Z7192,Z1993,Z1993⟩,(R Z3103 u123 123),Z4966⟩⟩,⟨⟨⟨Z185,Z5085,Z185,Z185⟩,⟨(R u89 Z1281 89),(R (R Z6026 u61 61) u125 125),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R Z2342 u125 125),Z3615⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5239,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1560 96),Z6218,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2485 112),Z4068⟩,⟨⟨(R Z721 u70 70),Z5414,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1796,Z6606,Z1796,Z1796⟩,Z2795,Z4877⟩,⟨⟨Z1025,Z5707,Z1025,Z1025⟩,(R u112 Z2058 112),(R u48 (R u32 Z3283 32) 48),Z4983⟩⟩,⟨⟨⟨Z261,Z5133,Z261,Z261⟩,⟨Z1360,(R Z6064 u70 70),Z1360,Z1360⟩,(R u112 Z2376 112),Z3670⟩,⟨⟨(R Z561 u73 73),Z5272,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1602 96),(R (R Z6348 u61 61) u125 125),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u122 (R u113 Z2557 113) 122),Z4734⟩,⟨⟨Z771,Z5480,Z771,Z771⟩,⟨Z1847,Z6676,Z1847,Z1847⟩,Z2836,Z4923⟩,⟨⟨Z1076,Z5785,Z1076,Z1076⟩,(R u122 Z2170 122),Z3341,Z5010⟩⟩,⟨⟨⟨Z340,Z5171,Z340,Z340⟩,⟨(R u96 Z1444 96),Z6114,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2411 48),Z3826⟩,⟨⟨Z628,Z5312,Z628,Z628⟩,⟨(R u96 Z1645 96),Z6414,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2673,Z4774⟩,⟨⟨Z920,Z5544,Z920,Z920⟩,⟨Z1901,(R Z6913 u70 70),Z1901,Z1901⟩,(R u122 Z2992 122),Z4939⟩,⟨⟨(R Z1142 u70 70),Z5859,(R Z1142 u70 70),(R Z1142 u70 70)⟩,(R Z2236 u123 123),Z3439,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z5069,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u32 Z1209 32),Z5982,(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2285 112),Z3519⟩,⟨⟨Z459,Z5211,Z459,Z459⟩,⟨(R u32 Z1531 32),Z6182,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2472 112),Z3877⟩,⟨⟨Z678,Z5367,Z678,Z678⟩,⟨Z1749,Z6552,Z1749,Z1749⟩,Z2774,Z4822⟩,⟨⟨Z989,Z5649,Z989,Z989⟩,⟨Z2019,(R (R Z7256 u61 61) u125 125),Z2019,Z2019⟩,(R Z3182 u61 61),Z4970⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5097,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1307,(R Z6035 u70 70),Z1307,Z1307⟩,Z2348,Z3619⟩,⟨⟨Z512,Z5259,Z512,Z512⟩,⟨(R u32 Z1574 32),Z6242,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u113 Z2509 113),Z4128⟩,⟨⟨Z736,Z5422,Z736,Z736⟩,⟨(R Z1815 u67 67),(R Z6622 u123 123),(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2819,Z4903⟩,⟨⟨Z1039,Z5714,Z1039,Z1039⟩,(R u112 Z2073 112),(R u112 (R u96 Z3309 96) 112),Z4992⟩⟩,⟨⟨⟨(R u2 Z265 2),Z5141,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R u89 Z1400 89),(R Z6074 u70 70),(R u89 Z1400 89),(R u89 Z1400 89)⟩,(R u112 Z2387 112),Z3677⟩,⟨⟨Z588,Z5280,Z588,Z588⟩,⟨(R u96 Z1607 96),Z6362,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u113 Z2605 113),Z4750⟩,⟨⟨Z775,Z5503,Z775,Z775⟩,⟨Z1856,(R (R Z6698 u61 61) u125 125),Z1856,Z1856⟩,Z2864,Z4927⟩,⟨⟨(R Z1093 u81 81),Z5792,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z2184,Z3394,Z5015⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5184,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1451 96),Z6130,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2432 112),Z3830⟩,⟨⟨Z647,Z5332,Z647,Z647⟩,⟨(R u96 Z1649 96),Z6434,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2677,Z4779⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5551,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1924,(R Z6936 u70 70),Z1924,Z1924⟩,(R u122 (R Z2997 u121 121) 122),Z4943⟩,⟨⟨Z1148,Z5870,Z1148,Z1148⟩,Z2242,Z3454,Z5044⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z5074,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u32 Z1218 32),Z5996,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2302,Z3528⟩,⟨⟨(R u2 Z473 2),Z5221,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u32 Z1535 32),Z6196,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2476 112),Z3881⟩,⟨⟨Z692,Z5374,Z692,Z692⟩,⟨(R Z1762 u66 66),Z6574,(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2778,Z4851⟩,⟨⟨Z1014,Z5667,Z1014,Z1014⟩,⟨Z2028,(R (R Z7530 u61 61) u125 125),Z2028,Z2028⟩,(R Z3234 u61 61),Z4974⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5106,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1333 u58 58),(R Z6044 u70 70),(R Z1333 u58 58),(R Z1333 u58 58)⟩,(R u48 Z2352 48),Z3651⟩,⟨⟨Z531,Z5263,Z531,Z531⟩,⟨(R u32 Z1578 32),(R (R Z6290 u61 61) u125 125),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2549 113),Z4384⟩,⟨⟨Z740,Z5429,Z740,Z740⟩,⟨Z1821,Z6632,Z1821,Z1821⟩,Z2827,Z4910⟩,⟨⟨Z1044,Z5743,Z1044,Z1044⟩,(R Z2131 u73 73),Z3324,Z4996⟩⟩,⟨⟨⟨Z309,Z5146,Z309,Z309⟩,⟨(R u32 Z1419 32),(R Z6086 u70 70),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2402 48),Z3733⟩,⟨⟨Z612,Z5293,Z612,Z612⟩,⟨(R u32 Z1632 32),Z6378,(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2628,Z4757⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5511,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1869,(R Z6902 u70 70),Z1869,Z1869⟩,Z2890,Z4931⟩,⟨⟨Z1102,Z5813,Z1102,Z1102⟩,Z2202,Z3424,Z5019⟩⟩,⟨⟨⟨Z356,Z5191,Z356,Z356⟩,⟨(R u96 Z1458 96),Z6140,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2437 112),Z3859⟩,⟨⟨Z654,Z5345,Z654,Z654⟩,⟨(R u96 Z1653 96),(R (R Z6448 u61 61) u125 125),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2713 113),Z4793⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5564,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1950,(R Z6961 u70 70),Z1950,Z1950⟩,Z3006,Z4947⟩,⟨⟨Z1162,Z5903,Z1162,Z1162⟩,(R u48 Z2254 48),Z3462,Z5056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z5062,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1192,Z5958,Z1192,Z1192⟩,(R u112 Z2269 112),Z3501⟩,⟨⟨Z366,Z5198,Z366,Z366⟩,⟨(R Z1516 u125 125),(R Z6162 u123 123),(R Z1516 u125 125),(R Z1516 u125 125)⟩,(R u48 Z2462 48),Z3864⟩,⟨⟨(R Z665 u73 73),Z5353,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1658 96),Z6478,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2734,Z4812⟩,⟨⟨Z969,Z5583,Z969,Z969⟩,⟨Z1977,(R (R (R Z7021 u61 61) u70 70) u125 125),Z1977,Z1977⟩,(R Z3075 u58 58),Z4952⟩⟩,⟨⟨⟨Z159,Z5080,Z159,Z159⟩,⟨(R u96 Z1236 96),Z6012,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2334,Z3566⟩,⟨⟨Z501,Z5231,Z501,Z501⟩,⟨(R u96 Z1556 96),Z6210,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2482 112),Z3886⟩,⟨⟨Z703,Z5380,Z703,Z703⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6594 u123 123),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2784,Z4867⟩,⟨⟨Z1019,Z5701,Z1019,Z1019⟩,⟨(R u48 Z2047 48),(R (R Z7753 u61 61) u125 125),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3264,Z4979⟩⟩,⟨⟨⟨(R Z244 u70 70),Z5116,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1350,(R Z6054 u70 70),Z1350,Z1350⟩,(R u48 Z2363 48),Z3658⟩,⟨⟨Z548,Z5269,Z548,Z548⟩,⟨(R u96 Z1599 96),Z6336,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2554 113),Z4692⟩,⟨⟨Z747,Z5473,Z747,Z747⟩,⟨Z1844,Z6656,Z1844,Z1844⟩,Z2833,Z4920⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5751,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,(R Z2159 u58 58),Z3335,Z5004⟩⟩,⟨⟨⟨Z329,Z5160,Z329,Z329⟩,⟨(R u32 Z1431 32),(R (R (R Z6100 u61 61) u70 70) u125 125),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2408 48),Z3762⟩,⟨⟨Z618,Z5306,Z618,Z618⟩,⟨(R u32 Z1642 32),Z6402,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2670,Z4769⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5541,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6908 u70 70),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u122 Z2985 122),Z4936⟩,⟨⟨Z1121,Z5849,Z1121,Z1121⟩,Z2208,Z3434,Z5031⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5066,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1198,Z5974,Z1198,Z1198⟩,(R u112 Z2279 112),Z3510⟩,⟨⟨Z379,Z5203,Z379,Z379⟩,⟨(R u32 Z1522 32),Z6174,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2467 48),Z3874⟩,⟨⟨Z671,Z5362,Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6534,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2754,Z4818⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5610,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1996,Z7205,Z1996,Z1996⟩,(R (R Z3179 u58 58) u61 61),Z4967⟩⟩,⟨⟨⟨Z186,Z5087,Z186,Z186⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z6030 u70 70),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,Z2343,Z3616⟩,⟨⟨(R Z508 u73 73),Z5242,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1561 96),(R Z6226 u123 123),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2487 112),Z4072⟩,⟨⟨(R Z723 u70 70),Z5416,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1797,Z6612,Z1797,Z1797⟩,Z2796,Z4878⟩,⟨⟨Z1031,Z5710,Z1031,Z1031⟩,(R u112 Z2061 112),(R u48 (R u32 Z3284 32) 48),Z4985⟩⟩,⟨⟨⟨Z262,Z5137,Z262,Z262⟩,⟨Z1370,(R Z6066 u70 70),Z1370,Z1370⟩,(R u112 Z2377 112),Z3671⟩,⟨⟨Z565,Z5274,Z565,Z565⟩,⟨(R u96 Z1603 96),Z6350,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2558 113),Z4735⟩,⟨⟨Z772,Z5484,Z772,Z772⟩,⟨Z1848,(R Z6684 u123 123),Z1848,Z1848⟩,Z2837,Z4924⟩,⟨⟨Z1078,Z5787,Z1078,Z1078⟩,Z2171,Z3385,Z5012⟩⟩,⟨⟨⟨Z341,Z5173,Z341,Z341⟩,⟨(R u96 Z1445 96),Z6118,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2428 112),Z3827⟩,⟨⟨Z634,Z5318,Z634,Z634⟩,⟨(R u96 Z1646 96),Z6418,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2674,Z4775⟩,⟨⟨Z922,Z5545,Z922,Z922⟩,⟨Z1906,(R (R Z6915 u70 70) u123 123),Z1906,Z1906⟩,(R u122 (R Z2993 u121 121) 122),Z4940⟩,⟨⟨Z1143,Z5861,Z1143,Z1143⟩,Z2237,Z3443,Z5035⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z5070,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u32 Z1210 32),Z5990,(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2286 112),Z3521⟩,⟨⟨(R u2 Z470 2),Z5212,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u32 Z1532 32),Z6184,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2473 112),Z3878⟩,⟨⟨Z679,Z5368,Z679,Z679⟩,⟨Z1750,(R (R Z6566 u61 61) u125 125),Z1750,Z1750⟩,Z2775,Z4825⟩,⟨⟨Z992,Z5652,Z992,Z992⟩,⟨Z2024,Z7401,Z2024,Z2024⟩,(R Z3184 u58 58),Z4971⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5100,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1328 u25 25),(R Z6036 u70 70),(R Z1328 u25 25),(R Z1328 u25 25)⟩,(R u48 Z2349 48),Z3620⟩,⟨⟨Z518,Z5260,Z518,Z518⟩,⟨(R u32 Z1575 32),Z6266,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2511 113),Z4172⟩,⟨⟨Z737,Z5423,Z737,Z737⟩,⟨(R Z1817 u67 67),(R (R Z6626 u61 61) u125 125),(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2821,Z4904⟩,⟨⟨Z1040,Z5720,Z1040,Z1040⟩,Z2083,(R u112 (R u96 Z3310 96) 112),Z4993⟩⟩,⟨⟨⟨Z267,Z5143,Z267,Z267⟩,⟨(R Z1411 u123 123),(R Z6076 u70 70),(R Z1411 u123 123),(R Z1411 u123 123)⟩,(R u112 Z2389 112),Z3680⟩,⟨⟨Z590,Z5287,Z590,Z590⟩,⟨(R u96 Z1608 96),Z6366,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2613 113),Z4751⟩,⟨⟨Z777,Z5505,Z777,Z777⟩,⟨Z1860,(R (R Z6700 u61 61) u125 125),Z1860,Z1860⟩,Z2865,Z4928⟩,⟨⟨(R Z1094 u81 81),Z5794,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z2189,Z3395,Z5016⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5185,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1452 96),Z6134,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2434 112),Z3831⟩,⟨⟨Z648,Z5340,Z648,Z648⟩,⟨(R u96 Z1650 96),Z6436,(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2679,Z4784⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5558,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1931,(R Z6949 u70 70),Z1931,Z1931⟩,(R u122 Z2998 122),Z4944⟩,⟨⟨Z1151,Z5871,Z1151,Z1151⟩,(R u48 Z2243 48),Z3455,Z5046⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z5075,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R u32 Z1219 32),Z5998,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2310,Z3530⟩,⟨⟨Z475,Z5224,Z475,Z475⟩,⟨(R u96 Z1546 96),Z6198,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2477 112),Z3882⟩,⟨⟨Z693,Z5375,Z693,Z693⟩,⟨(R Z1763 u66 66),Z6576,(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2779,Z4854⟩,⟨⟨Z1015,Z5671,Z1015,Z1015⟩,⟨(R u48 Z2035 48),(R (R Z7551 u61 61) u125 125),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3235 u61 61),Z4975⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5107,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1338 89),(R Z6046 u70 70),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u48 Z2359 48),Z3652⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5264,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),Z6298,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u122 (R u113 Z2550 113) 122),Z4392⟩,⟨⟨Z741,Z5430,Z741,Z741⟩,⟨Z1822,Z6636,Z1822,Z1822⟩,Z2828,Z4911⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5744,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,(R (R Z2133 u73 73) u121 121),Z3326,Z4997⟩⟩,⟨⟨⟨Z310,Z5147,Z310,Z310⟩,⟨(R u32 Z1420 32),(R Z6088 u70 70),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2403 48),Z3756⟩,⟨⟨Z613,Z5298,Z613,Z613⟩,⟨(R u32 Z1633 32),Z6380,(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2645,Z4760⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5534,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1870,(R Z6903 u70 70),Z1870,Z1870⟩,Z2891,Z4932⟩,⟨⟨Z1105,Z5814,Z1105,Z1105⟩,Z2203,Z3425,Z5020⟩⟩,⟨⟨⟨Z357,Z5192,Z357,Z357⟩,⟨Z1466,Z6142,Z1466,Z1466⟩,(R u48 Z2456 48),Z3860⟩,⟨⟨Z658,Z5346,Z658,Z658⟩,⟨(R u96 Z1654 96),Z6454,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2714 113),Z4794⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5577,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1971,(R (R Z6980 u70 70) u123 123),Z1971,Z1971⟩,Z3009,Z4948⟩,⟨⟨Z1164,Z5907,Z1164,Z1164⟩,(R u48 Z2255 48),Z3465,Z5057⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20541 ok20541)
