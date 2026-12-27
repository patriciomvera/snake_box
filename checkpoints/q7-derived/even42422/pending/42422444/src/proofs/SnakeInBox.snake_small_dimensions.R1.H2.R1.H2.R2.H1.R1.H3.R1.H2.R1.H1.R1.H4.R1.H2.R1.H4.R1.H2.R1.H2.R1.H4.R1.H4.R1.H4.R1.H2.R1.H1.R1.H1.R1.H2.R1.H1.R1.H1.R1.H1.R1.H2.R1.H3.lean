import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s25709 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9371729699350954491928) (lf 286725) (lf 286725)) (node (lf 1378131176279400482) (lf 14093533217) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 65426915254355) (lf 1107967979624628246) (lf 65426915254355) (lf 65426915254355)) (lf 3187075)) (node (node (lf 13892968591) (lf 6862963501421172195358) (lf 13892968591) (lf 13892968591)) (node (lf 33539064487963) (lf 137448081276936) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810525) (lf 137447141310500) (lf 1810525) (lf 1810525)) (lf 3260711)) (node (node (lf 12550643867) (lf 9371873826633658515502) (lf 12550643867) (lf 12550643867)) (node (lf 1564861) (lf 9076599801972504543244) (lf 1564861) (lf 1564861)) (node (lf 66528037642313) (lf 137452242026566) (lf 66528037642313) (lf 66528037642313)) (lf 3539287)) (node (node (lf 100067236446375) (lf 9298276025712291807322) (lf 100067236446375) (lf 100067236446375)) (node (lf 5167947789) (lf 7305712371992677990414) (lf 5167947789) (lf 5167947789)) (lf 140204444672183) (lf 1144001175226703902))) (node (node (node (lf 9740205152083120300036) (lf 7600770212876601507868) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 31339772796967) (lf 1157562555134066738) (lf 31339772796967) (lf 31339772796967)) (node (lf 122609976631447) (lf 945840589646364698) (lf 122609976631447) (lf 122609976631447)) (lf 3178761)) (node (node (lf 7674638256168252850312) (lf 8043618172535514284062) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1126004373065261210) (lf 9224479997138087886856) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16980353237) (lf 115459861659686) (lf 16980353237) (lf 16980353237)) (lf 3309875)) (node (node (lf 14832345229) (lf 9371900852629469298742) (lf 14832345229) (lf 14832345229)) (node (lf 46734412161093) (lf 9076870017950147264524) (lf 46734412161093) (lf 46734412161093)) (node (lf 2072749) (lf 945853783786160178) (lf 2072749) (lf 2072749)) (lf 3178857)) (node (node (lf 96768366002312) (lf 10805673996) (lf 96768366002312) (lf 96768366002312)) (node (lf 131406606491847) (lf 945833994053369870) (lf 131406606491847) (lf 131406606491847)) (lf 140754200232120) (lf 1135039055815114787))) (node (node (node (lf 15944059559941) (lf 9371720694350722990108) (lf 15944059559941) (lf 15944059559941)) (node (lf 105015642841255) (lf 6124958618387998687240) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385241) (lf 945840589646626842) (lf 5973385241) (lf 5973385241)) (lf 3162391)) (node (node (lf 1252047977422454807) (lf 9150566932148176764958) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091067) (lf 84671790792716) (lf 16980091067) (lf 16980091067)) (node (lf 14967038159) (lf 91267250290726) (lf 14967038159) (lf 14967038159)) (lf 3178821)) (node (node (lf 87421577519247) (lf 9298276008120105762874) (lf 87421577519247) (lf 87421577519247)) (node (lf 14362935495) (lf 84671925010446) (lf 14362935495) (lf 14362935495)) (node (lf 140203773255855) (lf 9224480020227832070194) (lf 140203773255855) (lf 140203773255855)) (lf 3277173)) (node (node (lf 11142328850567662002190) (lf 10066599958) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5436416017) (lf 891795194289356822) (lf 5436416017) (lf 5436416017)) (lf 1144052860663316666) (lf 9150287701274697891856))) (node (node (node (lf 918828892453732493) (lf 7896125283639350624284) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825639449) (lf 74771354386440) (lf 3825639449) (lf 3825639449)) (node (lf 6376087579) (lf 13288128548) (lf 6376087579) (lf 6376087579)) (lf 3326235)) (node (node (lf 12416393367) (lf 9372026945722454507560) (lf 12416393367) (lf 12416393367)) (node (lf 12819325103) (lf 9224119711366920847372) (lf 12819325103) (lf 12819325103)) (node (lf 1827033) (lf 130853829984306) (lf 1827033) (lf 1827033)) (lf 3162443)) (node (node (lf 1319057) (lf 9372062994310682837068) (lf 1319057) (lf 1319057)) (node (lf 114362699792520) (lf 747675608032788494) (lf 114362699792520) (lf 114362699792520)) (node (lf 66528305913909) (lf 1107994367904088134) (lf 66528305913909) (lf 66528305913909)) (lf 3375485)) (node (node (lf 3288719377) (lf 17247830052) (lf 3288719377) (lf 3288719377)) (node (lf 185823505596499) (lf 108861718052886) (lf 185823505596499) (lf 185823505596499)) (lf 140204578824415) (lf 9371864802941729341456)))) (node (node (node (node (lf 4630585349) (lf 9371864807339775852568) (lf 4630585349) (lf 4630585349)) (node (lf 12215287987) (lf 1319016) (lf 12215287987) (lf 12215287987)) (node (lf 65426781003799) (lf 9224263832052555104278) (lf 65426781003799) (lf 65426781003799)) (lf 3252619)) (node (node (lf 9346855575561) (lf 6862972508620426952734) (lf 9346855575561) (lf 9346855575561)) (node (lf 67623924949019) (lf 74773770567688) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241869853) (lf 1071972167417741348) (lf 6241869853) (lf 6241869853)) (lf 3375405)) (node (node (lf 120409073901723) (lf 9150666020136072118318) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105535) (lf 76972793823244) (lf 2105535) (lf 2105535)) (node (lf 1621361844068098088) (lf 135254024044626) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3408225)) (node (node (lf 1384489) (lf 9372081032898448162936) (lf 1384489) (lf 1384489)) (node (lf 120960239378572) (lf 9076599803072016171022) (lf 120960239378572) (lf 120960239378572)) (lf 139654621749430) (lf 1080959575597105187))) (node (node (node (lf 110512261177481) (lf 9150296715071022415900) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424633258023) (lf 17247928424) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804653068487) (lf 10335322138) (lf 135804653068487) (lf 135804653068487)) (lf 3178765)) (node (node (lf 14295670941) (lf 9371783745845017919518) (lf 14295670941) (lf 14295670941)) (node (lf 4094124085) (lf 9076437672385918910476) (lf 4094124085) (lf 4094124085)) (node (lf 6376087631) (lf 135251071254566) (lf 6376087631) (lf 6376087631)) (lf 3506487)) (node (node (lf 17044242358287) (lf 8043681238323460374586) (lf 17044242358287) (lf 17044242358287)) (node (lf 1459208065542299652) (lf 9224479999337111142412) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 69826572574827) (lf 1107983372787417138) (lf 69826572574827) (lf 69826572574827)) (lf 3342697)) (node (node (lf 1417261) (lf 1157507577135939598) (lf 1417261) (lf 1417261)) (node (lf 1071978771065200838) (lf 78073111052302) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 69827377979451) (lf 5829855753602429288464))) (node (node (node (lf 42334217707533) (lf 6863008536317934354460) (lf 42334217707533) (lf 42334217707533)) (node (lf 135801968418983) (lf 7305550239107557474312) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564384981) (lf 891797395594592282) (lf 14564384981) (lf 14564384981)) (lf 3293463)) (node (node (lf 118209782161559) (lf 9372080983420424912926) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091037) (lf 747674506507878412) (lf 16980091037) (lf 16980091037)) (node (lf 14966972575) (lf 9076743931454231822374) (lf 14966972575) (lf 14966972575)) (lf 3293509)) (node (node (lf 8191075032088930599054) (lf 9371873840927309676616) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 48933166964805) (lf 9529753614) (lf 48933166964805) (lf 48933166964805)) (node (lf 1144046262788145326) (lf 130849266532420) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3211639)) (node (node (lf 131403519221903) (lf 1157560354231730198) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948559) (lf 1125982378402283542) (lf 16174948559) (lf 16174948559)) (lf 68727732084829) (lf 7526983229984559317008))) (node (node (node (lf 43433863553039) (lf 8043708243428550230044) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639513) (lf 7305658325498614562824) (lf 8120639513) (lf 8120639513)) (node (lf 8255135771) (lf 950308) (lf 8255135771) (lf 8255135771)) (lf 3473693)) (node (node (lf 14563877001) (lf 8043618180232095678508) (lf 14563877001) (lf 14563877001)) (node (lf 12819292319) (lf 115458116829196) (lf 12819292319) (lf 12819292319)) (node (lf 1810649) (lf 13288128580) (lf 1810649) (lf 1810649)) (lf 3293515)) (node (node (lf 29140078370853) (lf 9150666037728258162766) (lf 29140078370853) (lf 29140078370853)) (node (lf 6107553869) (lf 8781397854696597929998) (lf 6107553869) (lf 6107553869)) (node (lf 1675405039931916340) (lf 1108016358136594536) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3473789)) (node (node (lf 7583703081) (lf 17248337958) (lf 7583703081) (lf 7583703081)) (node (lf 14363033811) (lf 10067279894) (lf 14363033811) (lf 14363033811)) (lf 9445881521099197104318) (lf 5829873772398985314328)))) (node (node (node (node (lf 1122313) (lf 6198817663272125448220) (lf 1122313) (lf 1122313)) (node (lf 31339638579237) (lf 1319028) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748167) (lf 1125982378402840598) (lf 119311441748167) (lf 119311441748167)) (lf 3326211)) (node (node (lf 82209907429036952849072136) (lf 8043564129339985739806) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001394393267) (lf 891787499989942280) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369933) (lf 1108016358136594468) (lf 8389369933) (lf 8389369933)) (lf 3522861)) (node (node (lf 33537051025421) (lf 9371765743541136310324) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105533) (lf 7748524300655548481548) (lf 2105533) (lf 2105533)) (node (lf 909419) (lf 16509747304) (lf 909419) (lf 909419)) (lf 3514795)) (node (node (lf 57727112241161) (lf 9127075848) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302181903) (lf 1071934784022282254) (lf 5302181903) (lf 5302181903)) (lf 2039929) (lf 1080966172666970147))) (node (node (node (lf 109962438246537) (lf 8043537106642709839900) (lf 109962438246537) (lf 109962438246537)) (node (lf 93694038668630720082395158) (lf 6124949611188743929864) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191327264458147414166) (lf 130852219371546) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244303)) (node (node (lf 14228553880) (lf 9371864810638310735902) (lf 14228553880) (lf 14228553880)) (node (lf 4094074909) (lf 675616914483101708) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 8781451911086266007590) (lf 8523604055) (lf 8523604055)) (lf 3350935)) (node (node (lf 52228882915343) (lf 9298086856935755857978) (lf 52228882915343) (lf 52228882915343)) (node (lf 47834058006599) (lf 6567716508253387145230) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856700463) (lf 1071954575231877170) (lf 62129856700463) (lf 62129856700463)) (lf 3342703)) (node (node (lf 11879686285) (lf 17248141326) (lf 11879686285) (lf 11879686285)) (node (lf 1071978770998018190) (lf 9224443971639603740686) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 13946297033705294348346) (lf 5829873768000938803216))) (node (node (node (lf 9887797121271134789636) (lf 7527109337371195686940) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 135801968320663) (lf 639585921662042120) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368585) (lf 11140382756) (lf 14564368585) (lf 14564368585)) (lf 3473689)) (node (node (lf 117659959230615) (lf 8043618178033072422952) (lf 117659959230615) (lf 117659959230615)) (node (lf 8523341883) (lf 91268860657676) (lf 8523341883) (lf 8523341883)) (node (lf 778321) (lf 1071947978564812838) (lf 778321) (lf 778321)) (lf 3227975)) (node (node (lf 1318945) (lf 9371927884122838220872) (lf 1318945) (lf 1318945)) (node (lf 57729796874309) (lf 945833992576598030) (lf 57729796874309) (lf 57729796874309)) (node (lf 111225898279995991730552880) (lf 135247850012740) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3342711)) (node (node (lf 855780697969049742) (lf 1157540563290570778) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948553) (lf 7748380190965030502422) (lf 16174948553) (lf 16174948553)) (lf 16980599005) (lf 6862963493724590800912))) (node (node (node (lf 1216014783430656015) (lf 9150566931048665137180) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16711622839) (lf 97865662087176) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139035) (lf 1071954575231434788) (lf 138003542139035) (lf 138003542139035)) (lf 3178789)) (node (node (lf 50029859676187) (lf 7822230230848925761582) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325151) (lf 135249326424076) (lf 17114325151) (lf 17114325151)) (node (lf 1777873) (lf 950340) (lf 1777873) (lf 1777873)) (lf 3359055)) (node (node (lf 10773096719422698307588) (lf 9150548947436481200212) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 181425459019852) (lf 9530015758) (lf 181425459019852) (lf 181425459019852)) (node (lf 69827109511223) (lf 1126030756914561134) (lf 69827109511223) (lf 69827109511223)) (lf 3383707)) (node (node (lf 11879702673) (lf 11945787425) (lf 11879702673) (lf 11879702673)) (node (lf 48933972369477) (lf 801723204023762966) (lf 48933972369477) (lf 48933972369477)) (lf 1056893) (lf 9150287705672744402968)))) (node (node (node (node (lf 40134926016521) (lf 6715326497336932417564) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416622771) (lf 16778215457) (lf 12416622771) (lf 12416622771)) (node (lf 119311441649815) (lf 1125982378402938902) (lf 119311441649815) (lf 119311441649815)) (lf 3482023)) (node (node (lf 114908697043081) (lf 8043600158137004769310) (lf 114908697043081) (lf 114908697043081)) (node (lf 138001528610971) (lf 9224263824355973709832) (lf 138001528610971) (lf 138001528610971)) (node (lf 14832853197) (lf 1126035154961088548) (lf 14832853197) (lf 14832853197)) (lf 3162419)) (node (node (lf 10537361549) (lf 9372080995515052818484) (lf 10537361549) (lf 10537361549)) (node (lf 1450145) (lf 945832894541742092) (lf 1450145) (lf 1450145)) (node (lf 16980517069) (lf 137454926381166) (lf 16980517069) (lf 16980517069)) (lf 3228003)) (node (node (lf 89462576903014139050622984) (lf 88520081571852) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 100949364644900102929432590) (lf 891790798524825614) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140754200477912) (lf 1080977167783411747))) (node (node (node (lf 1269901) (lf 7895981168451274506268) (lf 1269901) (lf 1269901)) (node (lf 135802102669491) (lf 8781280757807751200776) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 801725400631099418) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3440913)) (node (node (lf 47830836387863) (lf 9371873817837565493278) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107741) (lf 8781325796003048243212) (lf 8389107741) (lf 8389107741)) (node (lf 14967070935) (lf 891803990382641190) (lf 14967070935) (lf 14967070935)) (lf 3473729)) (node (node (lf 52231030431759) (lf 9298140900131284402234) (lf 52231030431759) (lf 52231030431759)) (node (lf 179226167328839) (lf 8781325797102559870990) (lf 179226167328839) (lf 179226167328839)) (node (lf 13503584176538449985582) (lf 1071954575634579506) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3482023)) (node (node (lf 26941189316623) (lf 88520216444942) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465169) (lf 693636810550755350) (lf 5436465169) (lf 5436465169)) (lf 139105067032763) (lf 7379400270195359711248))) (node (node (node (lf 13758603405) (lf 9150422815860589019164) (lf 13758603405) (lf 13758603405)) (node (lf 3825655849) (lf 7305586267904576503816) (lf 3825655849) (lf 3825655849)) (node (lf 14564270233) (lf 91266444738596) (lf 14564270233) (lf 14564270233)) (lf 3195163)) (node (node (lf 10330573028833030774806) (lf 9371864816135868874792) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4228243487) (lf 7748380185467472363532) (lf 4228243487) (lf 4228243487)) (node (lf 1056857) (lf 11945934898) (lf 1056857) (lf 1056857)) (lf 3408201)) (node (node (lf 270353) (lf 9372081006510169096264) (lf 270353) (lf 270353)) (node (lf 114912455614601) (lf 1107963581577854990) (lf 114912455614601) (lf 114912455614601)) (node (lf 16174948529) (lf 108859436630086) (lf 16174948529) (lf 16174948529)) (lf 3244411)) (node (node (lf 1071961176664227982) (lf 294945) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618231379) (lf 9076545764274534137878) (lf 50033618231379) (lf 50033618231379)) (lf 69827243729007) (lf 9371765723749927010320))) (node (node (node (lf 13892722831) (lf 9372080982320913285148) (lf 13892722831) (lf 13892722831)) (node (lf 12416524441) (lf 9127657480) (lf 12416524441) (lf 12416524441)) (node (lf 999920078253867162) (lf 115454224400420) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326245)) (node (node (lf 10404369013426501156891) (lf 7600959373956556062766) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 499769) (lf 7748434228663000907788) (lf 499769) (lf 499769)) (node (lf 1712289) (lf 13288407110) (lf 1712289) (lf 1712289)) (lf 3277139)) (node (node (lf 1324083581899038754) (lf 9372026971011221946454) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1679437) (lf 130851414065166) (lf 1679437) (lf 1679437)) (lf 1684415537923153974) (lf 711654505380560924)) (node (node (lf 16174686377) (lf 1318980) (lf 16174686377) (lf 16174686377)) (node (lf 14564368595) (lf 945838390623371286) (lf 14564368595) (lf 14564368595)) (lf 2105597) (lf 7822131139562495524888))))) (node (node (node (node (node (lf 17314365444) (lf 9371765728147973521432) (lf 17314365444) (lf 17314365444)) (node (lf 1378133375302656034) (lf 14093918290) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 65427317907539) (lf 1125982378402545686) (lf 65427317907539) (lf 65427317907539)) (lf 3195139)) (node (node (lf 113811198828687) (lf 7527046288075924013086) (lf 113811198828687) (lf 113811198828687)) (node (lf 67624059232283) (lf 801715505026449416) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241869909) (lf 1071965570347876388) (lf 6241869909) (lf 6241869909)) (lf 3309863)) (node (node (lf 14698127515) (lf 9150539919346505515054) (lf 14698127515) (lf 14698127515)) (node (lf 1564857) (lf 9224173754562449391628) (lf 1564857) (lf 1564857)) (node (lf 66528037642281) (lf 14093713490) (lf 66528037642281) (lf 66528037642281)) (lf 3359067)) (node (node (lf 11678318759) (lf 9372063002007264231514) (lf 11678318759) (lf 11678318759)) (node (lf 12249052440094493409292) (lf 7748434229762512535566) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 136905775308983) (lf 1144006672784883747))) (node (node (node (lf 9740205152083657170948) (lf 7895918118056491204636) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 65424767508503) (lf 137449758998596) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 1125984577425539098) (lf 135804116164807) (lf 135804116164807)) (lf 3211529)) (node (node (lf 12147990681) (lf 8855274911780210950174) (lf 12147990681) (lf 12147990681)) (node (lf 1126003273486450842) (lf 78074720927756) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14832803997) (lf 11140923430) (lf 14832803997) (lf 14832803997)) (lf 3326259)) (node (node (lf 14832607389) (lf 9372026953419035902006) (lf 14832607389) (lf 14832607389)) (node (lf 46734143692805) (lf 9224443970540092112908) (lf 46734143692805) (lf 46734143692805)) (node (lf 16980222125) (lf 97863514751026) (lf 16980222125) (lf 16980222125)) (lf 3211625)) (node (node (lf 101166412513416) (lf 801717702841606156) (lf 101166412513416) (lf 101166412513416)) (node (lf 122609439662223) (lf 8781596013080202592270) (lf 122609439662223) (lf 122609439662223)) (lf 2056315) (lf 1144046255204073507))) (node (node (node (lf 24740152582149) (lf 6862972507520915324956) (lf 24740152582149) (lf 24740152582149)) (node (lf 105015642841239) (lf 78074452492296) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901705) (lf 84669375217690) (lf 8120901705) (lf 8120901705)) (lf 3211543)) (node (node (lf 10256777044239291973655) (lf 9298140884738121613342) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12685058221) (lf 7305604284502109274124) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 1107976775717650470) (lf 17114587351) (lf 17114587351)) (lf 3195205)) (node (node (lf 122606218076311) (lf 9372062984415078187066) (lf 122606218076311) (lf 122606218076311)) (node (lf 14362984647) (lf 7305604285601620901902) (lf 14362984647) (lf 14362984647)) (node (lf 139654084813006) (lf 115455700910148) (lf 139654084813006) (lf 139654084813006)) (lf 3309941)) (node (node (lf 11142328850567594819598) (lf 10067386390) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583965201) (lf 82470351699990) (lf 7583965201) (lf 7583965201)) (lf 138555311210682) (lf 9371648630159615164432))) (node (node (node (lf 1171471) (lf 8043699236229295472668) (lf 1171471) (lf 1171471)) (node (lf 8120639541) (lf 91268592222216) (lf 8120639541) (lf 8120639541)) (node (lf 8255135827) (lf 14093533220) (lf 8255135827) (lf 8255135827)) (lf 3375389)) (node (node (lf 14563877015) (lf 9372062974519473537064) (lf 14563877015) (lf 14563877015)) (node (lf 12819325087) (lf 97865930522636) (lf 12819325087) (lf 12819325087)) (node (lf 1827025) (lf 11946328114) (lf 1827025) (lf 1827025)) (lf 3195211)) (node (node (lf 303139) (lf 9372081008709192351820) (lf 303139) (lf 303139)) (node (lf 118760746303624) (lf 7305658328797149446158) (lf 118760746303624) (lf 118760746303624)) (node (lf 68727329169461) (lf 9224480031222948347974) (lf 68727329169461) (lf 68727329169461)) (lf 3391869)) (node (node (lf 3288703017) (lf 11140382753) (lf 3288703017) (lf 3288703017)) (node (lf 120410953392339) (lf 115458787917846) (lf 120410953392339) (lf 120410953392339)) (lf 140204578824383) (lf 9371873810140984098832)))) (node (node (node (node (lf 2483134469) (lf 9150539907251877609496) (lf 2483134469) (lf 2483134469)) (node (lf 12483723443) (lf 2105448) (lf 12483723443) (lf 12483723443)) (node (lf 65427317907479) (lf 1071939182069088278) (lf 65427317907479) (lf 65427317907479)) (lf 3260675)) (node (node (lf 44531361898509) (lf 7600842271570151194654) (lf 44531361898509) (lf 44531361898509)) (node (lf 11584834534455804051482) (lf 1071931485487398920) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241820749) (lf 1126015363751493668) (lf 6241820749) (lf 6241820749)) (lf 3391789)) (node (node (lf 14698373275) (lf 9372026949020989390894) (lf 14698373275) (lf 14698373275)) (node (lf 1548473) (lf 76973599129612) (lf 1548473) (lf 1548473)) (node (lf 1621357445551554600) (lf 137453047332946) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3440993)) (node (node (lf 31338833174565) (lf 88520082333708) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 891790796243107854) (lf 1695823) (lf 1695823)) (lf 136356019486902) (lf 1116988373152940067))) (node (node (node (lf 110512261243017) (lf 9297870667660967264284) (lf 110512261243017) (lf 110512261243017)) (node (lf 65424633258007) (lf 141303753916520) (lf 65424633258007) (lf 65424633258007)) (node (lf 122609976533143) (lf 108861986488346) (lf 122609976533143) (lf 122609976533143)) (lf 3244301)) (node (node (lf 12080873624) (lf 8043681222930297585694) (lf 12080873624) (lf 12080873624)) (node (lf 4094124077) (lf 6124994649384040972300) (lf 4094124077) (lf 4094124077)) (node (lf 8523604059) (lf 137450094542886) (lf 8523604059) (lf 8523604059)) (lf 3359035)) (node (node (lf 34636696870935) (lf 8043699252721969889338) (lf 34636696870935) (lf 34636696870935)) (node (lf 1459212463588810756) (lf 675618011847245838) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 62129856929839) (lf 1125997771565334578) (lf 62129856929839) (lf 62129856929839)) (lf 3211631)) (node (node (lf 33538124849165) (lf 88520215789582) (lf 33538124849165) (lf 33538124849165)) (node (lf 999913480378695822) (lf 1107963581578412046) (lf 999913480378695822) (lf 999913480378695822)) (lf 68727731871803) (lf 6641512492847125954576))) (node (node (node (lf 24740957888517) (lf 8043600157037493141532) (lf 24740957888517) (lf 24740957888517)) (node (lf 135801968418967) (lf 7748272096877392019464) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564384969) (lf 891797396399898650) (lf 14564384969) (lf 14564384969)) (lf 3326231)) (node (node (lf 118209782210711) (lf 9150368779262130241576) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341815) (lf 9395535884) (lf 4228341815) (lf 4228341815)) (node (lf 17114587295) (lf 1071947978162110502) (lf 17114587295) (lf 17114587295)) (lf 3342661)) (node (node (lf 8191210140627843104918) (lf 9150539933640156676168) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259987013) (lf 801718802353258510) (lf 57729259987013) (lf 57729259987013)) (node (lf 139654017433774) (lf 7785480260) (lf 139654017433774) (lf 139654017433774)) (lf 3252619)) (node (node (lf 105015105872015) (lf 10335035418) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448465) (lf 91269531746326) (lf 14027448465) (lf 14027448465)) (lf 114852675792889672658288700) (lf 7822131135164449013776))) (node (node (node (lf 43433863667727) (lf 8043735265026314502172) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639157) (lf 747672311913824264) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608357357961242) (lf 16509747236) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3490077)) (node (node (lf 7969822190145161576584) (lf 9371864818334892130348) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325175) (lf 9396092940) (lf 17114325175) (lf 17114325175)) (node (lf 1810641) (lf 14093533252) (lf 1810641) (lf 1810641)) (lf 3342667)) (node (node (lf 24741763391493) (lf 9372026966613175435342) (lf 24741763391493) (lf 24741763391493)) (node (lf 7181295693) (lf 747675611254013966) (lf 7181295693) (lf 7181295693)) (node (lf 1675407238955171892) (lf 137447141703784) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3506557)) (node (node (lf 7583703057) (lf 141298385092646) (lf 7583703057) (lf 7583703057)) (node (lf 14631469267) (lf 135249997512726) (lf 14631469267) (lf 14631469267)) (lf 9445881518900173848766) (lf 6346382606463792283672)))) (node (node (node (node (lf 13745036271621) (lf 6346391615862070296604) (lf 13745036271621) (lf 13745036271621)) (node (lf 33538661834789) (lf 2105460) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804250415315) (lf 1071939182471790614) (lf 135804250415315) (lf 135804250415315)) (lf 3350935)) (node (node (lf 82209907429036952849055752) (lf 9371729702649489375262) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 138001394393243) (lf 8781541966586139164680) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241755165) (lf 1126030756914511908) (lf 6241755165) (lf 6241755165)) (lf 3359023)) (node (node (lf 51129237069837) (lf 8043618184630142189620) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515697) (lf 891789699013197836) (lf 1515697) (lf 1515697)) (node (lf 1007723) (lf 16778215528) (lf 1007723) (lf 1007723)) (lf 3539297)) (node (node (lf 57727649128485) (lf 10805641224) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989263) (lf 78073110757390) (lf 6375989263) (lf 6375989263)) (lf 66528440393833) (lf 1116994970222805027))) (node (node (node (lf 109962438312073) (lf 6862963500321660567580) (lf 109962438312073) (lf 109962438312073)) (node (lf 93696104730989123407757334) (lf 76974940848136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 10335715354) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293455)) (node (node (lf 14228553884) (lf 7896134291938117009438) (lf 14228553884) (lf 14228553884)) (node (lf 8389107765) (lf 7305586270103599759372) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 801732000922091558) (lf 6376054815) (lf 6376054815)) (lf 3375425)) (node (node (lf 52231030431771) (lf 9371873833230728282170) (lf 52231030431771) (lf 52231030431771)) (node (lf 1468220762757857351) (lf 7305586271203111387150) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 69826438324303) (lf 97864320352306) (lf 69826438324303) (lf 69826438324303)) (lf 3408241)) (node (node (lf 12684992653) (lf 801729253887852558) (lf 12684992653) (lf 12684992653)) (node (lf 1712209) (lf 1107963581578510350) (lf 1712209) (lf 1712209)) (lf 13946306040904549089338) (lf 6346382602065745772560))) (node (node (node (lf 10537279629) (lf 7600896313666168111132) (lf 10537279629) (lf 10537279629)) (node (lf 9076653869361651925158) (lf 9076437670186895654920) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 91264028819492) (lf 16711885013) (lf 16711885013)) (lf 3490073)) (node (node (lf 963870386419859607) (lf 9297996775047603634216) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228309039) (lf 6567788564747913576460) (lf 4228309039) (lf 4228309039)) (node (lf 761945) (lf 9076870032243798425638) (lf 761945) (lf 761945)) (lf 3260743)) (node (node (lf 270367) (lf 9372026963314640552008) (lf 270367) (lf 270367)) (node (lf 57730333745221) (lf 78072305188878) (lf 57730333745221) (lf 57730333745221)) (node (lf 13577380161131920359472) (lf 1126035154961088580) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3449251)) (node (node (lf 1071961176731410598) (lf 141297579786266) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027399313) (lf 747680008495218710) (lf 14027399313) (lf 14027399313)) (lf 16980598973) (lf 7379472327789397770256))) (node (node (node (lf 1216014783430770703) (lf 9298140883638609985564) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622761) (lf 9127362568) (lf 12416622761) (lf 12416622761)) (node (lf 138003676356819) (lf 97864319909924) (lf 138003676356819) (lf 138003676356819)) (lf 3195173)) (node (node (lf 50031738724379) (lf 9150395804158429397038) (lf 50031738724379) (lf 50031738724379)) (node (lf 516157) (lf 137448349712396) (lf 516157) (lf 516157)) (node (lf 2105561) (lf 16509747268) (lf 2105561) (lf 2105561)) (lf 3162451)) (node (node (lf 10773132748219717271556) (lf 9372026969911710318676) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 181426532761676) (lf 108861181181966) (lf 181426532761676) (lf 181426532761676)) (node (lf 66528440148023) (lf 9224480053213180903534) (lf 66528440148023) (lf 66528440148023)) (lf 3473791)) (node (node (lf 16174686383) (lf 11946696754) (lf 16174686383) (lf 16174686383)) (node (lf 64327135158341) (lf 801723204829069334) (lf 64327135158341) (lf 64327135158341)) (lf 1056889) (lf 9297861658262689251352)))) (node (node (node (node (lf 40134926082057) (lf 6862900449926877265948) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685058227) (lf 17249026170) (lf 12685058227) (lf 12685058227)) (node (lf 135804250415255) (lf 9224480004834669281302) (lf 135804250415255) (lf 135804250415255)) (lf 3514795)) (node (node (lf 114910844559501) (lf 7379535385880762466334) (lf 114910844559501) (lf 114910844559501)) (node (lf 138001260109979) (lf 1071931485487693832) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353243) (lf 97867675353126) (lf 16980353243) (lf 16980353243)) (lf 3195187)) (node (node (lf 12684861595) (lf 8043618185729653817398) (lf 12684861595) (lf 12684861595)) (node (lf 2105521) (lf 945832895347048460) (lf 2105521) (lf 2105521)) (node (lf 16980517037) (lf 16509747316) (lf 16980517037) (lf 16980517037)) (lf 3260771)) (node (node (lf 97318121824393) (lf 747674506507853836) (lf 97318121824393) (lf 97318121824393)) (node (lf 131405666967751) (lf 8781541969884674048014) (lf 131405666967751) (lf 131405666967751)) (lf 140754200477880) (lf 1117005965339246627))) (node (node (node (lf 1269903) (lf 8043555121041219354652) (lf 1269903) (lf 1269903)) (node (lf 101717107859607) (lf 630578722407284744) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401685) (lf 7305712378589747757082) (lf 5973401685) (lf 5973401685)) (lf 3457297)) (node (node (lf 47832447000599) (lf 8043735266125826129950) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107381) (lf 675616917704327180) (lf 12685107381) (lf 12685107381)) (node (lf 14967070927) (lf 945847186716393510) (lf 14967070927) (lf 14967070927)) (lf 3506497)) (node (node (lf 86441664369572614550798358) (lf 9371927876426256826426) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 118211393167559) (lf 675618017215954958) (lf 118211393167559) (lf 118211393167559)) (node (lf 140203907735759) (lf 9224443991430813040690) (lf 140203907735759) (lf 140203907735759)) (lf 3506545)) (node (node (lf 34637770711055) (lf 141296774578190) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583965261) (lf 10066624534) (lf 7583965261) (lf 7583965261)) (lf 140204578660539) (lf 7526974222785304559632))) (node (node (node (lf 13758734477) (lf 9297996768450533867548) (lf 13758734477) (lf 13758734477)) (node (lf 3825655833) (lf 693629113969360904) (lf 3825655833) (lf 3825655833)) (node (lf 16711884953) (lf 1125991174495322148) (lf 16711884953) (lf 16711884953)) (lf 3244315)) (node (node (lf 84628054252200188107210760) (lf 9298140890235679752232) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341871) (lf 8781397853597086302220) (lf 8523341871) (lf 8523341871)) (node (lf 1056849) (lf 108863597101106) (lf 1056849) (lf 1056849)) (lf 3424585)) (node (node (lf 1319071) (lf 9371900864724097204300) (lf 1319071) (lf 1319071)) (node (lf 119310502125705) (lf 1125977980355772430) (lf 119310502125705) (lf 119310502125705)) (node (lf 1153054011731607728) (lf 1107994367903989830) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3277179)) (node (node (lf 1450033) (lf 1318948) (lf 1450033) (lf 1450033)) (node (lf 1522266157846528083) (lf 9224119716864478986262) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 115457138711704186634616894) (lf 7527109330774125920272))) (node (node (node (lf 96217938927759) (lf 6862945487022662680606) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622825) (lf 130851011411976) (lf 16711622825) (lf 16711622825)) (node (lf 1126021967399051418) (lf 6979878948) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3162407)) (node (node (lf 1270064576834273307) (lf 8855337970971087274030) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 499761) (lf 801717706465624076) (lf 499761) (lf 499761)) (node (lf 9445732885817342951584) (lf 130855172161606) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293523)) (node (node (lf 1324087979945549858) (lf 9372081014206750490710) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 5436448837) (lf 9530408974) (lf 5436448837) (lf 5436448837)) (lf 1684412239320891446) (lf 927828389891694622)) (node (node (lf 1466419) (lf 2105412) (lf 1466419) (lf 1466419)) (node (lf 14832804051) (lf 82470351962134) (lf 14832804051) (lf 14832804051)) (lf 2105593) (lf 8043492068447412797464))))) (node (node (node (node (node (lf 872488965) (lf 8043618169236979400728) (lf 872488965) (lf 872488965)) (node (lf 1378133375436873762) (lf 17248698450) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 65426781003847) (lf 891795196571336726) (lf 65426781003847) (lf 65426781003847)) (lf 3219847)) (node (node (lf 927837191354318991) (lf 7895981169550786134046) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 34638576115739) (lf 7305712368694143107080) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241869901) (lf 1126008766681628708) (lf 6241869901) (lf 6241869901)) (lf 3326247)) (node (node (lf 12550660251) (lf 9298140893534214635566) (lf 12550660251) (lf 12550660251)) (node (lf 1564849) (lf 891789696731480076) (lf 1564849) (lf 1564849)) (node (lf 66527500509225) (lf 130855977467986) (lf 66527500509225) (lf 66527500509225)) (lf 3318163)) (node (node (lf 12215189671) (lf 9372063014101892137072) (lf 12215189671) (lf 12215189671)) (node (lf 14027432077) (lf 801718805977251854) (lf 14027432077) (lf 14027432077)) (lf 140204310192311) (lf 1116987273641295907))) (node (node (node (lf 92919001391241) (lf 8043492070646436053020) (lf 92919001391241) (lf 92919001391241)) (node (lf 34638307680295) (lf 141300532576326) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211661586583) (lf 91269800181786) (lf 118211661586583) (lf 118211661586583)) (lf 3293449)) (node (node (lf 14295474329) (lf 9150422816960100646942) (lf 14295474329) (lf 14295474329)) (node (lf 1126004372998078618) (lf 6567680478356856487948) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353181) (lf 130853024677926) (lf 16980353181) (lf 16980353181)) (lf 3359031)) (node (node (lf 8117414157133615939724) (lf 9372062982216054931510) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 46734412128261) (lf 1107962482066882572) (lf 46734412128261) (lf 46734412128261)) (node (lf 138554572898476) (lf 1071954575231582258) (lf 138554572898476) (lf 138554572898476)) (lf 3260777)) (node (node (lf 828759099802173576) (lf 801717708143345676) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 131405532684431) (lf 9076743918260092289038) (lf 131405532684431) (lf 131405532684431)) (lf 69827377979499) (lf 1144050653250650147))) (node (node (node (lf 24740957921293) (lf 7527055294175667142684) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802505322675) (lf 6567680476157833232392) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973286937) (lf 1125984577425801242) (lf 5973286937) (lf 5973286937)) (lf 3227927)) (node (node (lf 1252047979033067543) (lf 9371927861033094037534) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685058205) (lf 693631316213841932) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 891803992664358950) (lf 14967038111) (lf 14967038111)) (lf 3227973)) (node (node (lf 122606218043535) (lf 9371864833728054919240) (lf 122606218043535) (lf 122606218043535)) (node (lf 1646665) (lf 9076491716680959082510) (lf 1646665) (lf 1646665)) (node (lf 139654084812974) (lf 1108000964973576260) (lf 139654084812974) (lf 139654084812974)) (lf 3342709)) (node (node (lf 97318524477583) (lf 17248206870) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448525) (lf 1071939182068531222) (lf 14027448525) (lf 14027448525)) (lf 139654822838458) (lf 6346391609265000529936))) (node (node (node (lf 25840603766799) (lf 8855355975473992138780) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825541145) (lf 6567788562548890320904) (lf 3825541145) (lf 3825541145)) (node (lf 6107586587) (lf 852004) (lf 6107586587) (lf 6107586587)) (lf 3391773)) (node (node (lf 119307280507017) (lf 9372080988917983051816) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325179) (lf 9395798028) (lf 17114325179) (lf 17114325179)) (node (lf 2105567) (lf 135251876560946) (lf 2105567) (lf 2105567)) (lf 3244363)) (node (node (lf 319523) (lf 9298140911126400680014) (lf 319523) (lf 319523)) (node (lf 972891882211819656) (lf 7748380186566983991310) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1675407239156768852) (lf 1108000964973854802) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3416479)) (node (node (lf 3288702993) (lf 11141390374) (lf 3288702993) (lf 3288702993)) (node (lf 119861130461395) (lf 10067181590) (lf 119861130461395) (lf 119861130461395)) (lf 9445881521099734106302) (lf 9372026932528314974224)))) (node (node (node (node (lf 4630618117) (lf 9372026936926361485336) (lf 4630618117) (lf 4630618117)) (node (lf 12483739827) (lf 17248927854) (lf 12483739827) (lf 12483739827)) (node (lf 65426780905495) (lf 82471157563414) (lf 65426780905495) (lf 65426780905495)) (lf 3293443)) (node (node (lf 82209907356971112272592904) (lf 7822203200455068467230) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11585104751533025091610) (lf 1107960283043233800) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8389369941) (lf 135247849914404) (lf 8389369941) (lf 8389369941)) (lf 3457325)) (node (node (lf 981886983952629915) (lf 9372062977818008420398) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548465) (lf 1107962482066489356) (lf 1548465) (lf 1548465)) (node (lf 1621361843598065704) (lf 15972810856) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3473761)) (node (node (lf 22542605918217) (lf 17247830049) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465167) (lf 945833992576860174) (lf 5436465167) (lf 5436465167)) (lf 1144050661371592886) (lf 1144009971319816227))) (node (node (node (lf 92369178460297) (lf 9371657643955939688476) (lf 92369178460297) (lf 92369178460297)) (node (lf 65425170161703) (lf 5534653800828964536328) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804116066455) (lf 115459056353306) (lf 135804116066455) (lf 135804116066455)) (lf 3293453)) (node (node (lf 14228357272) (lf 9150485867354883948574) (lf 14228357272) (lf 14228357272)) (node (lf 4094124061) (lf 82472767504396) (lf 4094124061) (lf 4094124061)) (node (lf 6376087583) (lf 801731997700866086) (lf 6376087583) (lf 6376087583)) (lf 3473723)) (node (node (lf 52228882915351) (lf 9371864826031473524794) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459212463857246212) (lf 6124994650483552600078) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 69826572574799) (lf 891810590539431986) (lf 69826572574799) (lf 69826572574799)) (lf 3244399)) (node (node (lf 1351112876781576228) (lf 1157516373229092878) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 1071971074416623758) (lf 1125977980356329486) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 69827243499579) (lf 7526956208386795044880))) (node (node (node (lf 42334217805837) (lf 9371765730346996776988) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015642742935) (lf 639585920856735752) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885015) (lf 9224263834251578359834) (lf 16711885015) (lf 16711885015)) (lf 3408153)) (node (node (lf 100066162573463) (lf 7379517376979811090472) (lf 100066162573463) (lf 100066162573463)) (node (lf 4228341807) (lf 76970377641996) (lf 4228341807) (lf 4228341807)) (node (lf 778333) (lf 91267250585638) (lf 778333) (lf 778333)) (lf 3162439)) (node (node (lf 8191210140627843104910) (lf 9150566955237920948296) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 40136939708425) (lf 78069889269774) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 135247849914436) (lf 1974385) (lf 1974385)) (lf 3277175)) (node (node (lf 131404458746023) (lf 10805788698) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432137) (lf 6567788570245471715350) (lf 14027432137) (lf 14027432137)) (lf 14020102025499227422780) (lf 7895918111459421437968))) (node (node (node (lf 1215997190170869775) (lf 8043744272225569259548) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12416639145) (lf 747672312719130632) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139091) (lf 16778215460) (lf 138003542139091) (lf 138003542139091)) (lf 3359007)) (node (node (lf 1269787) (lf 9372026947921477763116) (lf 1269787) (lf 1269787)) (node (lf 12819226783) (lf 130851279847436) (lf 12819226783) (lf 12819226783)) (node (lf 2105565) (lf 852036) (lf 2105565) (lf 2105565)) (lf 3391821)) (node (node (lf 29139809902597) (lf 9372062995410194464846) (lf 29139809902597) (lf 29139809902597)) (node (lf 7181393997) (lf 9076545759876487626766) (lf 7181393997) (lf 7181393997)) (node (lf 2023543) (lf 1126035154961088616) (lf 2023543) (lf 2023543)) (lf 3539325)) (node (node (lf 11879702701) (lf 141298385190950) (lf 11879702701) (lf 11879702701)) (node (lf 14631485651) (lf 137449020801046) (lf 14631485651) (lf 14631485651)) (lf 2105473) (lf 6862891440528599253016)))) (node (node (node (node (lf 22541666230281) (lf 6420178592157042720796) (lf 22541666230281) (lf 22541666230281)) (node (lf 64324987412517) (lf 16509747233) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748119) (lf 9224443976037650251798) (lf 119311441748119) (lf 119311441748119)) (lf 3416479)) (node (node (lf 97316511015049) (lf 7896017198347805163550) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015911276699) (lf 891787500795248648) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389369885) (lf 135247850012708) (lf 8389369885) (lf 8389369885)) (lf 3457327)) (node (node (lf 10478164998020239958042) (lf 9371864822732938641460) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1515681) (lf 891789699818504204) (lf 1515681) (lf 1515681)) (node (lf 2072817) (lf 15972860014) (lf 2072817) (lf 2072817)) (lf 3162467)) (node (node (lf 57728185999397) (lf 9127862280) (lf 57728185999397) (lf 57728185999397)) (node (lf 7449731087) (lf 1107963581578117134) (lf 7449731087) (lf 7449731087)) (lf 66528440393817) (lf 1117002666804314147))) (node (node (node (lf 900812294652559497) (lf 7379472334386467536924) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 101717107957927) (lf 6567671468958578475016) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 135250265948186) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3375377)) (node (node (lf 1237015) (lf 8043708244528061857822) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 7748308127873434304524) (lf 4094009373) (lf 4094009373)) (node (lf 6375989279) (lf 9076599816266155704358) (lf 6375989279) (lf 6375989279)) (lf 3408193)) (node (node (lf 34636696838159) (lf 8855419042361449857082) (lf 34636696838159) (lf 34636696838159)) (node (lf 179225630408775) (lf 7748308128972945932302) (lf 179225630408775) (lf 179225630408775)) (node (lf 69826438094895) (lf 1107983372787712050) (lf 69826438094895) (lf 69826438094895)) (lf 3441009)) (node (node (lf 103365905588364) (lf 141296774479886) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436465229) (lf 1125977980356427790) (lf 5436465229) (lf 5436465229)) (lf 140204713140443) (lf 6420169578360718196752))) (node (node (node (lf 11611021453) (lf 8043618171436002656284) (lf 11611021453) (lf 11611021453)) (node (lf 9076653869361651925142) (lf 6124994647185017716744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368537) (lf 891803990382395428) (lf 14564368537) (lf 14564368537)) (lf 3522841)) (node (node (lf 117659959279767) (lf 9371783751342576058408) (lf 117659959279767) (lf 117659959279767)) (node (lf 4228309023) (lf 747674508521160716) (lf 4228309023) (lf 4228309023)) (node (lf 761937) (lf 1125991174495961126) (lf 761937) (lf 761937)) (lf 3293511)) (node (node (lf 270365) (lf 9298276015816687157320) (lf 270365) (lf 270365)) (node (lf 57729259970569) (lf 1071934784022020110) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194321) (lf 9224317901636362715206) (lf 16175194321) (lf 16175194321)) (lf 3187075)) (node (node (lf 1071953480082833550) (lf 141297579884570) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16174948497) (lf 8781397859094644441110) (lf 16174948497) (lf 16174948497)) (lf 1153060609606779068) (lf 9371720687753653223440))) (node (node (node (lf 10671497359) (lf 9371927859933582409756) (lf 10671497359) (lf 10671497359)) (node (lf 12416622745) (lf 108860778528776) (lf 12416622745) (lf 12416622745)) (node (lf 138003407855771) (lf 1107983372787269668) (lf 138003407855771) (lf 138003407855771)) (lf 3260709)) (node (node (lf 50031738740763) (lf 9371756733043346669614) (lf 50031738740763) (lf 50031738740763)) (node (lf 516153) (lf 801717704049704972) (lf 516153) (lf 516153)) (node (lf 1777825) (lf 16778215492) (lf 1777825) (lf 1777825)) (lf 3195219)) (node (node (lf 10773132750418740527108) (lf 9372062998708729348180) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 181426532859980) (lf 115458251046926) (lf 181426532859980) (lf 181426532859980)) (lf 69826975031351) (lf 3539327)) (node (node (lf 11879686313) (lf 17248436274) (lf 11879686313) (lf 11879686313)) (node (lf 64327403610181) (lf 9076599807470062682134) (lf 64327403610181) (lf 64327403610181)) (lf 1056881) (lf 6641539518842936737816)))) (node (node (node (node (lf 9740061028098951421956) (lf 7379409283991684235292) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 103366442524850) (lf 1157540564901183538) (lf 103366442524850) (lf 103366442524850)) (node (lf 122609976631495) (lf 10335059994) (lf 122609976631495) (lf 122609976631495)) (lf 3547567)) (node (node (lf 114910844559497) (lf 7527109338470707314718) (lf 114910844559497) (lf 114910844559497)) (node (lf 855787295844221082) (lf 74774576168968) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853149) (lf 11140628518) (lf 14832853149) (lf 14832853149)) (lf 3227955)) (node (node (lf 14832345243) (lf 9371846809433940754486) (lf 14832345243) (lf 14832345243)) (node (lf 2105505) (lf 9076743917160580661260) (lf 2105505) (lf 2105505)) (node (lf 16174915757) (lf 16778215540) (lf 16174915757) (lf 16174915757)) (lf 3309923)) (node (node (lf 101716168335497) (lf 747674512614801420) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912858267791) (lf 891790799330131982) (lf 114912858267791) (lf 114912858267791)) (lf 1153058410315055288) (lf 1144027563506122787))) (node (node (node (lf 10335928460) (lf 9150359765465805717532) (lf 10335928460) (lf 10335928460)) (node (lf 135802102669479) (lf 9076428662987640897544) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401625) (lf 801725403047018522) (lf 5973401625) (lf 5973401625)) (lf 3490065)) (node (node (lf 47832447049751) (lf 8043744273325080887326) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107373) (lf 9076473701182937939980) (lf 12685107373) (lf 12685107373)) (node (lf 17114587355) (lf 91266444984358) (lf 17114587355) (lf 17114587355)) (lf 3522881)) (node (node (lf 86441664369572614550798350) (lf 9298239979323086733370) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117661570236615) (lf 9076473702282449567758) (lf 117661570236615) (lf 117661570236615)) (node (lf 140203907735727) (lf 1107983372787810354) (lf 140203907735727) (lf 140203907735727)) (lf 3539313)) (node (node (lf 61026049777679) (lf 1107974028549603342) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448785) (lf 801723200399769622) (lf 5436448785) (lf 5436448785)) (lf 139654890217690) (lf 8043483056850111528976))) (node (node (node (lf 112710479126669) (lf 9371783744745506291740) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639543) (lf 747672307484622856) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 11945787428) (lf 1794139) (lf 1794139)) (lf 3277083)) (node (node (lf 10330573028833030774792) (lf 9371927866530652176424) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341855) (lf 747674511742386188) (lf 8523341855) (lf 8523341855)) (node (lf 106390194915959185433296928) (lf 115460666966066) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457353)) (node (node (lf 1319069) (lf 9371927886321861476428) (lf 1319069) (lf 1319069)) (node (lf 118761216090310) (lf 91268994875406) (lf 118761216090310) (lf 118761216090310)) (node (lf 68727597867093) (lf 1071965570750857286) (lf 68727597867093) (lf 68727597867093)) (lf 3309947)) (node (node (lf 3288719405) (lf 1056804) (lf 3288719405) (lf 3288719405)) (node (lf 185823237144659) (lf 97866601611286) (lf 185823237144659) (lf 185823237144659)) (lf 115457138711704186097745982) (lf 8043618164838932889616))) (node (node (node (lf 113811198713999) (lf 7895963155152276619294) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622809) (lf 9127755784) (lf 16711622809) (lf 16711622809)) (node (lf 1126020867820241050) (lf 7785185316) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3211559)) (node (node (lf 1270064576834289691) (lf 9371846805035894243374) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 466993) (lf 8781451896792614846476) (lf 466993) (lf 466993)) (node (lf 876579) (lf 13288505414) (lf 876579) (lf 876579)) (lf 3342675)) (node (node (lf 1324087980348203042) (lf 9298239996915272777818) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 5436448781) (lf 135249460641806) (lf 5436448781) (lf 5436448781)) (lf 1684415537855774774) (lf 1080950779503992862)) (node (node (lf 32439284441139) (lf 13288128545) (lf 32439284441139) (lf 32439284441139)) (node (lf 120960776315090) (lf 1071939182068793366) (lf 120960776315090) (lf 120960776315090)) (lf 2105585) (lf 9150296712871999160344))))) (node (node (node (node (node (lf 2483101701) (lf 9150485864056349065240) (lf 2483101701) (lf 2483101701)) (node (lf 102816619602099) (lf 852001) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834326425623) (lf 8781541974282720559126) (lf 47834326425623) (lf 47834326425623)) (lf 3227907)) (node (node (lf 1187857) (lf 8043555122140730982430) (lf 1187857) (lf 1187857)) (node (lf 67624193450011) (lf 801715507442368520) (lf 67624193450011) (lf 67624193450011)) (node (lf 8389369947) (lf 115455700910116) (lf 8389369947) (lf 8389369947)) (lf 3408169)) (node (node (lf 14698143899) (lf 9371927869829187059758) (lf 14698143899) (lf 14698143899)) (node (lf 1564833) (lf 945832893065232396) (lf 1564833) (lf 1564833)) (node (lf 1621361844068098120) (lf 14093811794) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3375457)) (node (node (lf 12215238823) (lf 9372081028500401651824) (lf 12215238823) (lf 12215238823)) (node (lf 14832738445) (lf 8781451897892126474254) (lf 14832738445) (lf 14832738445)) (lf 139654621749462) (lf 927837185984806947))) (node (node (node (lf 110511187435657) (lf 8855148809891132719132) (lf 110511187435657) (lf 110511187435657)) (node (lf 30239992635415) (lf 1157562556476244038) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164759) (lf 97866870046746) (lf 135804116164759) (lf 135804116164759)) (lf 3326217)) (node (node (lf 14295670937) (lf 9297996769550045495326) (lf 14295670937) (lf 14295670937)) (node (lf 1548349) (lf 639588120685297676) (lf 1548349) (lf 1548349)) (node (lf 6376087639) (lf 11141021734) (lf 6376087639) (lf 6376087639)) (lf 3408183)) (node (node (lf 1302559) (lf 9372080996614564446262) (lf 1302559) (lf 1302559)) (node (lf 1459212463857270853) (lf 1125976880844800012) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1957999) (lf 97864320057394) (lf 1957999) (lf 1957999)) (lf 3309929)) (node (node (lf 101166882300040) (lf 725162012908371982) (lf 101166882300040) (lf 101166882300040)) (node (lf 131406606491791) (lf 1071934784022577166) (lf 131406606491791) (lf 131406606491791)) (lf 69827377979483) (lf 5756068777307456864272))) (node (node (node (lf 42333143965709) (lf 8043564128240474112028) (lf 42333143965709) (lf 42333143965709)) (node (lf 100617327796375) (lf 639585918440816648) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901657) (lf 7748524308352129875994) (lf 8120901657) (lf 8120901657)) (lf 3277079)) (node (node (lf 1252047979033116695) (lf 9372026940224896368670) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091061) (lf 9076491715581447454732) (lf 16980091061) (lf 16980091061)) (node (lf 17114587343) (lf 9076689888258703278118) (lf 17114587343) (lf 17114587343)) (lf 3260741)) (node (node (lf 7010483411371519295630) (lf 8855365006862502707272) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 44535120453701) (lf 747675606019506190) (lf 44535120453701) (lf 44535120453701)) (node (lf 131957436039342) (lf 1126015363751493700) (lf 131957436039342) (lf 131957436039342)) (lf 3162487)) (node (node (lf 131403519221927) (lf 141297311350806) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448521) (lf 1107967979624366102) (lf 14027448521) (lf 14027448521)) (lf 2072701) (lf 6862900443329807499280))) (node (node (node (lf 43432789811215) (lf 9371864809538799108124) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639529) (lf 747672309497905160) (lf 8120639529) (lf 8120639529)) (node (lf 67626072694811) (lf 15972810788) (lf 67626072694811) (lf 67626072694811)) (lf 3440925)) (node (node (lf 12416393353) (lf 7527109346167288709164) (lf 12416393353) (lf 12416393353)) (node (lf 12819292335) (lf 108861046964236) (lf 12819292335) (lf 12819292335)) (node (lf 1826977) (lf 137450899849266) (lf 1826977) (lf 1826977)) (lf 3260747)) (node (node (lf 417827) (lf 9371927887421373104206) (lf 417827) (lf 417827)) (node (lf 118761216090248) (lf 747675610448707598) (lf 118761216090248) (lf 118761216090248)) (node (lf 1675407239156768820) (lf 130849669234792) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3441021)) (node (node (lf 3288670225) (lf 11141128230) (lf 3288670225) (lf 3288670225)) (node (lf 119861130461395) (lf 130851950936086) (lf 119861130461395) (lf 119861130461395)) (lf 9445881521099733975230) (lf 9372080975723843518480)))) (node (node (node (node (lf 4630814725) (lf 9372080980121890029592) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 950305) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 1107967979624923158) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3318163)) (node (node (lf 82209907429036952849072140) (lf 7895990176750040891422) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 103916399648923) (lf 1125974681821151240) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241820701) (lf 137447141605412) (lf 6241820701) (lf 6241820701)) (lf 3506477)) (node (node (lf 1286173) (lf 9372080992216517935150) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 1125976880844406796) (lf 1548449) (lf 1548449)) (node (lf 8255299691) (lf 950376) (lf 8255299691) (lf 8255299691)) (lf 3490145)) (node (node (lf 57727112241189) (lf 17247928353) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731143) (lf 78072305451022) (lf 7449731143) (lf 7449731143)) (lf 139654554370230) (lf 1116991671687872547))) (node (node (node (lf 109961364504713) (lf 6862945485923151052828) (lf 109961364504713) (lf 109961364504713)) (node (lf 65424633159703) (lf 630578717038575624) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 10335617050) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211535)) (node (node (lf 116560313417880) (lf 8043699237328807100446) (lf 116560313417880) (lf 116560313417880)) (node (lf 8389107771) (lf 6567716507153875517452) (lf 8389107771) (lf 8389107771)) (node (lf 6376054863) (lf 801732000116785190) (lf 6376054863) (lf 6376054863)) (lf 3506491)) (node (node (lf 34636696870927) (lf 8043708259921224646714) (lf 34636696870927) (lf 34636696870927)) (node (lf 1630279) (lf 82472901722126) (lf 1630279) (lf 1630279)) (node (lf 69826572574767) (lf 945853785262669874) (lf 69826572574767) (lf 69826572574767)) (lf 3285391)) (node (node (lf 1351112876781576204) (lf 9529729038) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1071978771065200782) (lf 1071934784425279502) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 13946306041455445884986) (lf 7822104113566684741648))) (node (node (node (lf 9887797112474236461060) (lf 7379535384781250838556) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 135802505322663) (lf 8781289765007005958152) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384921) (lf 84670180818970) (lf 14564384921) (lf 14564384921)) (lf 3424537)) (node (node (lf 117658348617879) (lf 9371765736944066543656) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228341791) (lf 945832893064970252) (lf 4228341791) (lf 4228341791)) (node (lf 778329) (lf 1107976775717945382) (lf 778329) (lf 778329)) (lf 3211591)) (node (node (lf 8191210140627843072142) (lf 9298140907827865796680) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259986953) (lf 891790796242845710) (lf 57729259986953) (lf 57729259986953)) (node (lf 13577380161132323012656) (lf 130849669234756) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3309943)) (node (node (lf 131403384938639) (lf 17248239642) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432081) (lf 747680006079299606) (lf 14027432081) (lf 14027432081)) (lf 14020102025498824769596) (lf 8043492064049366286352))) (node (node (node (lf 1216014782356914191) (lf 8855419025868775440412) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416639129) (lf 9076545756577952743432) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439131) (lf 97861098684452) (lf 121510733439131) (lf 121510733439131)) (lf 3490079)) (node (node (lf 32437673631771) (lf 9372080991117006307372) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325167) (lf 9396191244) (lf 17114325167) (lf 17114325167)) (node (lf 1810593) (lf 15972810820) (lf 1810593) (lf 1810593)) (lf 3457357)) (node (node (lf 10773132750418941878306) (lf 9372081009808703979598) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 7181393999) (lf 97866064740366) (lf 7181393999) (lf 7181393999)) (node (lf 69827109511255) (lf 1108016358136643694) (lf 69827109511255) (lf 69827109511255)) (lf 3359103)) (node (node (lf 11879702697) (lf 1157562554328760358) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 7748434234160559046678) (lf 1744981) (lf 1744981)) (lf 1056895) (lf 8043483061248158040088)))) (node (node (node (node (lf 40133852274697) (lf 6641539521041959993372) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325524299813) (lf 17248993398) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804250415303) (lf 1107967979625021462) (lf 135804250415303) (lf 135804250415303)) (lf 3449251)) (node (node (lf 97316510998665) (lf 6863008537417445982238) (lf 97316510998665) (lf 97316510998665)) (node (lf 138001528610995) (lf 9076689871766028861448) (lf 138001528610995) (lf 138001528610995)) (node (lf 14832853205) (lf 137447141703716) (lf 14832853205) (lf 14832853205)) (lf 3506479)) (node (node (lf 10478164998020239958028) (lf 9372026952319524274228) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105529) (lf 9076689873965052117004) (lf 2105529) (lf 2105529)) (node (lf 1974445) (lf 135255903092846) (lf 1974445) (lf 1974445)) (lf 3195235)) (node (node (lf 57727112224777) (lf 141296371826696) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197523471) (lf 7748524301755060109326) (lf 61028197523471) (lf 61028197523471)) (lf 66528440393785) (lf 1144024264971190307))) (node (node (node (lf 1171597) (lf 7527046286976412385308) (lf 1171597) (lf 1171597)) (node (lf 101717107957911) (lf 630578719186059272) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 137449289236506) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3408145)) (node (node (lf 30238650343447) (lf 9150512888952648220702) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107757) (lf 675616916899020812) (lf 8389107757) (lf 8389107757)) (node (lf 8523603999) (lf 9224173768856100552742) (lf 8523603999) (lf 8523603999)) (lf 3440961)) (node (node (lf 52228882882575) (lf 9150566947541339553850) (lf 52228882882575) (lf 52228882882575)) (node (lf 179226167279687) (lf 675618016410648590) (lf 179226167279687) (lf 179226167279687)) (node (lf 13503521126143666798638) (lf 1125997771565629490) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3457393)) (node (node (lf 1433647) (lf 1157555955648282638) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 84672461881366) (lf 7583965263) (lf 7583965263)) (lf 140204713140411) (lf 6862891436130552741904))) (node (node (node (lf 11611119757) (lf 8855274910680699322396) (lf 11611119757) (lf 11611119757)) (node (lf 9076653869361651826838) (lf 82472499068936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885001) (lf 945847186716147748) (lf 16711885001) (lf 16711885001)) (lf 3162395)) (node (node (lf 1253401) (lf 7600959370658021179432) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 7305658327697637818380) (lf 8523341879) (lf 8523341879)) (node (lf 729169) (lf 9224480013630762303526) (lf 729169) (lf 729169)) (lf 3342663)) (node (node (lf 270361) (lf 9372062992111659581512) (lf 270361) (lf 270361)) (node (lf 99135754527527676485877768) (lf 78073110495246) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175194289) (lf 1071965570348154950) (lf 16175194289) (lf 16175194289)) (lf 3219847)) (node (node (lf 1071961176731410574) (lf 1157560354500165658) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1728595) (lf 747680009300525078) (lf 1728595) (lf 1728595)) (lf 2089087) (lf 9371729694952907980816))) (node (node (node (lf 11745239183) (lf 9372026939125384740892) (lf 11745239183) (lf 11745239183)) (node (lf 16711622837) (lf 115457848393736) (lf 16711622837) (lf 16711622837)) (node (lf 1126021967399051474) (lf 1125997771565187108) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3309861)) (node (node (lf 1270064574955225115) (lf 8043618181331607306286) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 516145) (lf 7305712370893166362636) (lf 516145) (lf 516145)) (node (lf 2105553) (lf 115462009143366) (lf 2105553) (lf 2105553)) (lf 3227987)) (node (node (lf 1368103) (lf 9372081013107238862932) (lf 1368103) (lf 1368103)) (node (lf 181426532859982) (lf 9530310670) (lf 181426532859982) (lf 181426532859982)) (lf 1684415537923154006) (lf 1080943082922598416)) (node (node (lf 11879653521) (lf 557089) (lf 11879653521) (lf 11879653521)) (node (lf 12544308438262711230532) (lf 9224173760060007530518) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 2105599) (lf 6862900447727854010392)))) (node (node (node (node (lf 9740205143287027277828) (lf 7526983236581629083676) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1499191) (lf 141299190399026) (lf 1499191) (lf 1499191)) (node (lf 135804653068499) (lf 84666959036442) (lf 135804653068499) (lf 135804653068499)) (lf 3383707)) (node (node (lf 7674638256168252850316) (lf 7600896314765679738910) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126004373065261234) (lf 1107960283043528712) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14832804045) (lf 108862791794726) (lf 14832804045) (lf 14832804045)) (lf 3277107)) (node (node (lf 12684861581) (lf 9150539923744552026166) (lf 12684861581) (lf 12684861581)) (node (lf 9445588753034933305504) (lf 1071933684913651724) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2072781) (lf 137455463252086) (lf 2072781) (lf 2072781)) (lf 3342691)) (node (node (lf 101166882300070) (lf 9395511308) (lf 101166882300070) (lf 101166882300070)) (node (lf 131405666967695) (lf 9076689875064563744782) (lf 131405666967695) (lf 131405666967695)) (lf 1153058410315055288) (lf 1117010363385823267))) (node (node (node (lf 1155085) (lf 9297933718055750565916) (lf 1155085) (lf 1155085)) (node (lf 135802102669463) (lf 5534662808028219293704) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385289) (lf 891797393312874522) (lf 5973385289) (lf 5973385289)) (lf 3522833)) (node (node (lf 1252030385236410391) (lf 8855419026968287068190) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107357) (lf 9224047653772882788364) (lf 12685107357) (lf 12685107357)) (node (lf 14967070879) (lf 1071947978161815590) (lf 14967070879) (lf 14967070879)) (lf 3547567)) (node (node (lf 86441664369572614550765582) (lf 9372026955618059157562) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 13826064583) (lf 9224047654872394416142) (lf 13826064583) (lf 13826064583)) (node (lf 132507191861423) (lf 1125997771565727794) (lf 132507191861423) (lf 132507191861423)) (lf 3178869)) (node (node (lf 11142328850567662002214) (lf 1157560353694859278) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7583965257) (lf 82467935780886) (lf 7583965257) (lf 7583965257)) (lf 139654890217658) (lf 8855139796094808195088))) (node (node (node (lf 112711552868493) (lf 8043681221830785957916) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639465) (lf 9127100424) (lf 3825639465) (lf 3825639465)) (node (lf 6376087635) (lf 557092) (lf 6376087635) (lf 6376087635)) (lf 3293467)) (node (node (lf 10268893321) (lf 9150666016837537234984) (lf 10268893321) (lf 10268893321)) (node (lf 12819325111) (lf 9076545758776975998988) (lf 12819325111) (lf 12819325111)) (node (lf 1827037) (lf 11946229810) (lf 1827037) (lf 1827037)) (lf 3490121)) (node (node (lf 1319065) (lf 9372026965513663807564) (lf 1319065) (lf 1319065)) (node (lf 972891882211819656) (lf 6567788565847425204238) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 68727597867061) (lf 9076870049835984470086) (lf 68727597867061) (lf 68727597867061)) (lf 3342715)) (node (node (lf 3288719401) (lf 2105380) (lf 3288719401) (lf 3288719401)) (node (lf 185823505580115) (lf 10066886678) (lf 185823505580115) (lf 185823505580115)) (lf 140204578889967) (lf 7896125277042280857616))) (node (node (node (lf 13892837519) (lf 8043537107742221467678) (lf 13892837519) (lf 13892837519)) (node (lf 1531963) (lf 135249057988616) (lf 1531963) (lf 1531963)) (node (lf 1126021967331868826) (lf 135247849619492) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3227943)) (node (node (lf 10671595675) (lf 9150512897748741242926) (lf 10671595675) (lf 10671595675)) (node (lf 96718788214909369626001440) (lf 801717707270930444) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 23757406242) (lf 135253218738246) (lf 23757406242) (lf 23757406242)) (lf 3490133)) (node (node (lf 100617059377319) (lf 9372026973210245202010) (lf 100617059377319) (lf 100617059377319)) (node (lf 6241755205) (lf 137448483930126) (lf 6241755205) (lf 6241755205)) (lf 140204444672215) (lf 1116979577059827742)) (node (node (lf 11289668611578937106466) (lf 17248600134) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 1761367) (lf 82471157268502) (lf 1761367) (lf 1761367)) (lf 3162371) (lf 9297870665461944008728))))))
set_option maxRecDepth 524288 in
private def p25709 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19c48588e112d6074401583ab02fe254c197844306ae382c2e781310b26263c4eb41398bfa17dc2fc8987092a0f042f6844302aa1c2426e84b312f21ad431b82b909e60c5c049808f0022005c09c880d05fe378c12e80c9003538ce38886529c6327ec4ff834b141538be2fe85f7039e1512716c0c91bc538ae15c8116923b157c48e49458a0625126e7c4f709da0e226d3c4dd1b33193c3a9870a8c7700e401b8e208c33186431d466d8ee219b2490c0dd1242045a6c4c69b0e931d5c3a449eb863a0d0c067807f01fe388238ac71507be0db427f460b8c16000a4c7c5fb0bee16224b0c0df01a1257e0b18d8c92bb17ec2fc85f7131215cc4bd463f865a1f640b9461d8c3a18fa4adc18d13d5251600a8996925b04a44da49259b1213fa399c03703ad1a2e399868a922b094c114801a92231c5427f48d989fe36641b94809901222c62fc85fd109b21342924809807e17e42fe85251222004448a85f70bf625844b1895f063a28a44c785010a06251446c802900561f844048039006e015c0f582691c4227544dd88671b9e04bc45849158bf617dc4b085f912c6157c2ae891512b602a405388671012055424a82b9022e111c13480dd124319943b2864c922317ec2fb89610bf2258c490855f12222452490c5fd0bf617dc4b0895f06360c5c0d388d90a0628a239bc6190e6d24462fb85f912c617ec4b0855d12b602a443382b9092a17b40aa803f022e19ac30d876b0b9a00e42d185f70bf2258c27684e506220c24150847b125a16ac4ae484d86360c440da480381261d8e31c86170c9e037239ac3370656165e6c886cc803717dc2fd89250bf2249c2f6831706220c2439a8589131a28ac51485970aba157c2ca8921122202a410e80a7109a083440184950572006c06e864d0c2a19943b181150b9a03b42d182a0803717dc2fc89270bf6249439a8a290aba24842af891109e6029c40184f706360c5c008801a924707ac1e18552923b0acc2e748cf8eca1d8a3ecc6770d931c1436447358bee17f449185fb124a140448e8503119e17b427b84f306360c5c1848367033e0044014802b030e1f64401815903d60f0c134844701ba193c30b86390e6a02442a780631b4d195630e865480370d9c0d3891d0036233a360c4ff0d821d5438a4e2985360832713c3e10df3000c37c872f0c1518863aa86209b8b17e42fb85bd08ea232a342c6851b8a0cda712c4250685388e2fb84c709f5040e24e8103024920fe171810502990ade15b82af055620fa15bc833056e216a1afc3cd06bd382e70581169c430c24272814c9c2f057424e8e169c330f1c70c4e1f88ae16862fd85a09c3b057415f82df063d386e1f484789c33130419d83aa9c2f12ec27d4e15893e0e22709c6b505fd384620e83429c1f07bc0d34e059c0a0bfa706c61d0e25369e29381d68c87369c3214e0b89ba19943b287089c131d94345470f8c361c3c26e4e0789c20eaa702c6b30edf1dc43b74e038cb238063ab86429bff00440d34c8b88ca322a2cfc4570b3d37f616f8dfb85c2061a6fcc0fd0dee196e3a5865a9bef0a2466c4df5821e02aa6f9c297048208326f8c7ff0abe1ff26f7c15f1bc613cc18f4ded858607d418f414782b6051a4f9c9f513e60c7a6f5c5e30a8927964f289e9063d37a616f829c9bcf02ac6f380b29b6f36dc3214de788aa378a6f2c15f08b203aa6f1c15f01d537860ad82e3028d377e37286f69bbb01cc6ec86d09bb735fc3714dcf8572373a33fc0730cfe37663a586309baf00246eac00718bd374e21183ec8d571dc43554dd18bbe163a6e7c5f1092a0bfc08b86b50eca19922a8c5f50aa2373617f87370e721ae2399c7650e651d6637b874b0eb11c0e26e87030ee21c1a378c7710de1372e33e81788e2f1c5c27f46478e5e191a6e4c1bd1361232e0bb85fd0bee0c6c18488cb0a86151404081d08dab1c1436a48e391c60dda303c6070005183e001860d8c1e1832309c6130d09371e34283391b8b184c36b46058c0a1b3c19c462f8eae18ba6e1c4f709ca0eac6e0c42501a936fe2028dbd867236ee1f08db98d9e36de3ab86f48dcb1d2c37248cb8bf217dc46585bc9b6b0cb4300c6c10c0217fe2ff80028cf3184c33c4db39b221bca6c5c0031b1605d26d4c1651b511bee38286fa8e371c6c27f4db189fe0f7c38dc71b1b5f1cbc37c48cb919613b427284788cfb13fc33e87570e2d36b61f082051b571bec38286a09b5306f40be4da78eae1a6a6d2c18f02f5368e0b282291b2f13fc6cb82049b4335fc34d4d9f8e3613fa338c7550ce136766cd8d9709fd366e10a82028c531d543144d999b021b926cbc71b0d3f1cbc34f4d7b86ea238e00186e511bf1d2c30346098c120dda465c8cb14191ba638286e891af18241ba48cb82ee0c2418d81d309ee13cc2728317033e232c6c783a906ba27ec6bd8a0b13fe0e3c1a588d6919735ec18b831b02ee067c50b88cb1426164c50548cb8bfa17ec2fb88e311be14bc46546098c121b926cacd870dc5364e3708d918eaa1b026c7c5fb0bee108c2c34d8d82e6000c6c5c6710eaa17fa6c4c7171b0f1d5c36746098c121c6638c84fe9b0b161c12584309b0710941f64d818e961c626bfc7570cf935f60b289e89af7282c0c789de9af305940be41ff82ce07fa100c167040135de18d831702fe067a6bac33b06b9) (q (ReplayFast.packedGroup 6 0x594075487582ce36b2420c5fb0bee13cc27288408d0f17e42fb85be8d0b1a1435285f90bee1a1a0b7c16702dd21766c3869a82df08540b746338e0a18ca426c40d067121066c285888fc722e403287e2901f37144f4480d8bf617e44aa85a71299200e2c9857a8fcf0ce43ebc57b0da61d36397874c8eb71cbc3ad47cd8fae019c449406b80d201ac3e6420582ce081231fc1630c7d1f96231846913a11f562fd85f700b6260c28188dc8fa317f42fc805b12fa16a449a47c39b8e35e22e7c5fd0bee173a3b1c4651b7d1d666bf86c28ea7059c6cb417d82fa1836001860d0d051cae27f80030c1a1c7238fc96d11fe14bc4b4471b8b661d641f0470b86721b3e00186cf0eae180a37fc71b07c119f633e817a8dbf285c18d8309062e0c444f2891513e51b762ec85388db71b8c29c86d98eae1caa35bc71f09fd1a962d685ab00311a1e34289670b522592342c5f90bee24bc49985a71261194e4738833008e1f42326c5350a62016a318c1651b95173e47c89490a5e251a2cac12900e6000c46f863089af005c0f280450331110e25e85ea877f039c05843638486083417180cc86c30d84278836287770f3424c84fa86af0f4c04f431d89421752133c2b90b99098e22584c1078e13ea08bc159008e124c08b423182aa0ad4022811683d317c424685630b9d04de134844709ba366406c4019826a00dc00c413589da13dc1c488b081d71a140bd40bb82b209a422387630121017631d864c803326c400c82670bf217dc2fd898900b60c74272831b062e0c24075850311ca069c014802b0fce203c02e814f11920194033890f12de35dc19d80ba80bb016c18d8317034e099c2fb85f900521f9c0f4805d002217ec4c4802b101e111c13485ed02b2037432987110e76153c293819f06220c2409a8d77048e1adc10e833b13d602aa09ac1d7030d03ae00c85f90bee0c74279831b062e278409a880f026e265c07581a70462256c47241358bf217dc2fd8989088e04d2118c231145217e42fb85fb13120c6c18b8617048e28ac0c28595034e04d43434231945227842fc85f7062e0c4410e8a1f042a246209bc5f90bfa13dc276831b0622037c4e38231036a0e242924135826e004402e8134826f17e42fb85fb1312016c18e84f706360c5c05081a70d4904d62fc85f70bf62624134898d00b617b44cb80dd03d2194c388873b0aa50066133832f0bf217dc2fd898900b625641df8501088600641ab86dd0e7219444c68135101e09a406e41358bee17e409a891900b617ec4c489590a0200644c68997077e110c133832f06ae1b6c3a9870b0bda0c74272830901be029c051814f138e25dc43c88c9026e123c26e41358032016c2fc85f70bf626244ac8501132e263451489e1077e110c133832f06ae1b7439c86510dbe1c4435d85ed063a13dc272831b0612098c10b80dd101e037c0a789c70462232409a809f05fe07ac3f340198bf217dc4ac831d09ee0c6c18b801101421f9c00c81a711c9099e02d85f70bf217ec4c486d90a02256427b84f306b9017e247861e80bb00442fc85f70bf6262402d831d09ee0c6c26b84d507860eec3f38963013e00a4013805f00ba00fc472880f11de21e413382b50c3d07a602d85f90bee07a40f588e500521f9a36cc5f90bee139427b89b5144a0eac1c8896e8d6f17e42fb896f00b6243c29885f90bee25bc2fe890f0a9201a44db463d8e2218f235ac1eb0786023a352c7e7128a2392118c5f90bee08c401c8037119224b44e946878056203a05dc9270b1a17e42fb895d017625ea335c76b0ccb1c4433540bb8176272230dc61b10ea217407a882c8c37186c45480f11275193e4e78a1b051227d2326c5f90bee170231dc5f90bee13b427285bf08f518e66e685528c6f016c2fd85f71286140c46a461b81e603bc46246158c2a1f0c02687d48c2b011c024884080b7185402d8dce8c2b17e42fe805b109904e60aa811680b717f42fb805b0bf218546fa81388c2f17ec2fb82490b1118562fb85fb0bfa261402d880d04d2111c0ab803f0bf2261c30d80370c6e0374326864f0c2a185c33286391c5621dc02b805300b223b43f2880903ca0ef404946378bfa17dc27b831d06360c5c00881a70142238400a87e48c3f055c490461b8bf217dc2fe8987092a123443b80a912e5172e3a9864e84bb1adc17f4231863a18ea0ccc157100504be32787530c71023630d86fe80b7016c2fe85f7006e00e40468877025e17e42fb85fd130e17ec4c2855d0abe25cc0538916825f17e42fb85fd130e0ae424a831d1c42231c05a85fb130a17b427684e506220c244ea89bb01e203bc097897f127e11ec14e85a3119607ec2e589ed0ec2091c30f801b0d4a0974118405b86360c5c188830900b637ba046c5f90bfa023202dc31d0bf217dc2fe84e5061200dc0a788c700b604e643b808d80b2015c292405b82a600e401b8011007e17e42fb85fd130e17ec4c285ed06360c441848495057238ac33286150d0e1ad402d88ed011a238413381e305fe0b6416a82cf1216006c49f81d11bd205dc103819902d2245a046c5f70bf617f44c2802b004a254c3f281e50271016e2fc85f70bfa261c24a8153007e38ac335861b0ed6199430a86d90c6e0ae401c8037002217ec4c285ed09ee139418d830900aa016c3f28809077a024c04681e103ce) (ReplayFast.packedGroup 6 0x139423b803b0b9e39442fb84f709e613b427283af0686006421982490dbd006638f801900b617dc2f682470192032c6e488011126241c47a890102ae111c25a84870d7e0edc46786ba8fcb13b42d184e508ee0c24188864f054239442fb84f7030e00ec1d786df9b92241c480803907120da44044685807204d2327c5630a26173c2fd85f70c9e363c4c78587049228141ff8d7d1205193e2b1820d1426087c28988f31415158e2d185cf1ca20c5c188864f1cb61b7c0c38a13026a08742b1464f86120c4418b831b13e6168c14f85cf0bf617e42fb84ed09ca363c4c7858708ee281410f83ff08c61f4443a864f1306284a327c52f1209158e2d184ed09ca0c5c18482550ac610941f6803908f5158e00c85a306220c2414f85fb0bee13dc27984ed09ca0ff423b85630c9a1a141d7803b0c9e1f9449d48fb93ea143238fc8fb0bfa17ec2fb871e9cc7161c12483ff143635f46cf8daf140a398623183e09207118c37f48f3942e17ec2fb85930bb215e43d288f18e9a367a2b1c56311e2240a2b1c55d0ac623ca482c5a91209397e11387529cbb003c0b848f18abe23c26e4c31b062e0c441848dc913c9396e50d8e598bb2285a02ec29d00b9395e29484fe930717ec2fb80191306157c2ae82011b5736ac1ef4e558ce635fc0bd490d8e261432484c60d02f523f66bf8d928ee71cdc3b948fb8c9a17f42fd85f7121214b448645cf91f613cc27b835d1ca213941d485ce91f7394450645cf9c6217f42fb85cf0c9a23ec29688fc9ca7165c19a4e518bfa17dc2a24e4f8072027a726c125058a02c2725c4a3057e0492724c49708f5391e0ea81d703de0612722c2ed0299390e22884490679390623a83ea9c7f1b3c19a4e3d8b26142242ec85d040138ee13582549c730d141a04e37919e384a71ac40907b938ae1f7845d07d5388610f81849c2b08a40bd4e0d845e05ea705c3ff1c0b0fbc1f44df58b2617142e185d70b8e15dc2b283ff07cb0fbc1f24def88ea0fb26f6c22b040937ae16181ed063d373e2e38d989b9b07346f54dcb869e14326dcc5930a1936961f9856a9b3708a41004d998b26159a340c74d0d01365e2a6850a9b2b06246c9c21f02f5361606f802e92f310244bc4d81880a0cda515c3c9067d28a670285dc944b24643974a1f87ba27d61a283ff068127b61ff833892df11741f683ff12dd27ae10f820893d3181c4c686e506e5278634f860a93af0fac1f48411136d27562e185bf05d6110a4e9c2710b3927462c9822f0af527260c8817a938f0fec1f54373868a0dca4ddc45d07fe0fb24dbc46d08e613ea4dac22f0761265e1a2833e931b180419449898722261e36a8338930b0ddc6ef83de92ff1b5419b497d8bae15f248ac465122925ee115896692f308bc06349779b260ca24b9c2690d7924860c6892092df0e3c19c496d800e183a4b5c66f05fd25a622e83768e971d2c3a74925924a0cda4b3c215040125962bd850502f5258e1a5833692bb037c019495b869e0cda4acc21f12ab06240c249538b2615a24a6c74b09fd25266ca8338928f36e41ee49458012183a4a1c60f127f1a8410049338522082a498c26d04a90a661498299063d24b622d80b0924f0d3419b437386e60cfa491c1971243001c0b8491d86ee24661ff838b0685245e232833f06820e2c1ff891586ee377c397490f839e060a458c1b71161242e123818691ff091c10648f9848e38a2477c189036e060a476c71711cb1d242bd48e187e60f7246fc0df01592376115880291ab164c3b2c21f0af51d5e34a861086e70e2c1b947558536082a3a5c6fb07b91d063018d87066d1cfe1ee8db306591ce635186ea8e5f11941f0472387220ce2390c54f0e6e1c1a388c57d07c2175c22e85c48e0b055470544d78782135a09bc157026d017e220805e84cf17c413346bf8be62472358c2731bd904560aa81148bb717bc2ed45dd8bde17720b8c16302e105d60b1817482e7058c0b9409382b2024a047c159011d154e2fa855281bb055c06e40d982ae036206dc15701b517362f885cc8a9f17d42a746918d7e1a42337c7110cdd000e35880028d471ac435146618d621982325c6b10c95189e35886268cbf1c1432f46498e0a1922316c7050c59189638286248ddf1ce437746958e721a52346c7390d191bb63b286ec8e3b1cbc3a0465d8e5e1972315c74b0c551c4e3ab87228c471d5c311470d8eaa1cfa384c7550e4113fe38e84fe89bb1c4c26e47078e1a137235dc70909b91ae638384dc85ff1aec17f46118d720bfa001c6110005180e30180028277054c09d413d82a604f2048c1590121232e0b38d9a8407059c101417b82ca05ea0bcc16502f104fe0a9813e888717dc221431d8bf20c722cfc5fb0b3d0d5e0b0835683d30acc0f446b582b21ad2464c5f512450d7e228835e82070574081483f82b620fa463c3cd1c2902860b080a0813f058404f412582ba04920a7c15b029d052e0ad814a8ab717f42ad45eb8bee17aa2cec5fb0b39166e2fd859a8b3317ec2cc414982b605220a6c15b029917a62fb85e88bcf17dc2f345e58bee17922eac5f90ba922c62a6838b0a8d1af617f84dd1c1a1af2359c6b305fd1dc617f86bf0d791cb61d28342876305946d243ad89fe360439641d98762138c1d641d583aa0c140ec46dd8a1e1b72349c7710d2521e66c3867290ef))) (q (ReplayFast.packedGroup 6 0x1b2a4ffc34d065127ee13c80cc93e7254428649ef88c626da4f2c41f07d9277e25d84c107d9275e1a5832a939f1d3439249c588960eea4dfc39506ed26de1bb89b19bbe0f824d6c23d054926a617480cb098a053a344c6930d11265e0fa82bd0549263e0b189da93070cb46d983de9303101c6de497582ba057c0564971879214fc0f9855a92af0d2c285833512a31b54393494f898a05224a5c0c70672250632586d6927b177c2c3491f81ae087c068490985c612fc084814a920f144c2348376920b35fc6c383370ae605ea27bc00f09ed240e0b282271211240613885a091eb160c4e948f3889a1672478c44907c610ca476c2c3057a0c2c180820b04a9239e21383e891b709ec2d048d39c1206ba3e9c4c30fa520d604284c501960ba401d814a8fa70bac2c285e68f731ee4023804d0fa51ee641a80490f7120260c8850d101205ea22cc44b08b20342449c11f015504f62168342811719bc387808b027920fe262883e88b7116c2d048878932127c1f5488389d20484440c3fb016602b413a8de290c718bc70080731232031a42dc23d0309006600c8dea908300644eb4837803226da14cc01905310eee00c83ba84c70064131480f8032385a358c0190d6113ee00c8e1c863f006427d42a580320c7a151c2a306020a922fdc5fb11852036078885a8fcb0cb43ecc6c90e851f5637d87428e7f003c19587d902e51cce16e85dc8e370fcc39f467d8cfa0cb237fc76f0bb91b7643188af01de24aa360c8e7106e03bc44146a59026221c07988808d0f062428646858e261d2428689590af519f60b186c08c77059433e4637832205e2075c165081a08bc0754617844e08022fec6c9065517ee49c80ef10e501c631780708bf311941ef45f7801e0ca21d6c3ad0db916361f9832a80b723c402d45779b3e15d634f820089ef0cac3ec8e5c89db046405944e5825203f470180c688ef176438d431b88121bfa184c5a711510a7e00b8198826b08ac476405d8ada176a02dc5d90aed006600c8a1b0a26017414f838b026a277c0b187190dca0ddc2348039139d006602e805b068a00641a0829f06120e944d8838b036e17e42fb84ed09ca27ec09a89df001e058c2de8039139e11e42ca842513890c5e007832c8623063c0bc43098032017414f84f709ca02041d7429f932e016a02ece3100b7282c02e805b053e1a1c00c8309131e286c6bb86368613017402d829f0d0a18ea14fc1fb02ce17ec2fc85f706220c2413f829f053a16f42c3858908ba11d41ff821f1b5a281202dc05d06220c2423b805b0d0a0a8202dc31b062e0c44184858d0c2e016c2ba458d86360c5c188830913e511de02e801906360c5c188830908ee074c30b89f288ef017434387d50e6600642fd85f709da13942fe880d0d4a363c0bf861708ee28742c6846306761f92406c5fd00ba1a1c3ea8733003213dc272831b062e0eac0e7819e8fab00640db85fb0bee0c6c1848a210c2e074c4f786a50b0e16242fe8a2707fe087c1c587c28e671a1c27b84ed09ca18dc23b863b1b1e1ccc2fe803b07551cce31b863b00320c6c184803b03ad15d630b86a5108113ce6d5820280bb1ccc3ea83d70bf617dc27b84f309da0c441848a171426164c4068511141a17f41fe89fb026a0fcc4ba894b06ba0cec3528971081215d44e2891f0072091c02e480d9426277c4fd8163001e0fcc00d48098c261ca23f1c40910051f563f18a1a8e671f8c3998a1a8bfb17f42fb85428e6728142fb85f90b7e0c4418485bd08ea0a7409a8dc5003206dc2fe84e506360c5c4ef89cf13ca058c4fd800f0e6628342a18e2f071626c40a68595138a091c6e1473380320c6c18485270e651f4610f820f041118de3e886368d4b00642fe85f706360c240e981d1074a150a31bc6370d4a1f523e8c5fd0bf617e43e886a50b4e24f44a0850311a51f462fc87d11012140c46d85a911a120262fd85f9130216a449b47e38fc6285c5098513003217f42fb84f709ca164c40485d9141a150c1c5880d039e0eac19d880f02c6277a407c5130e32367c372871d06ee11742d384630aca0f94502480d87160c6c18481d11afa0e9427f864d13fd20262c980190bfa17ec2fb831b06121e946cf84ff0e2e1d3436a87130af2143410f81891012150c1c5818503a20e9419a89fe90130c6c184818503a5200629281a902e11f962fc85f7125225442d4894e8fc7284c50b85a30bf617dc27684e50b26255c406868508f51f363b9854e8e3f251c19c46df8b2615da35fc12900e5193e3ec81748c9b1b5419a45ed8eb616ca2e7c1bd02f1158e37d86c907e602841dbc9f5065502861f983da80371b0419540198bee17e400c85bd09da139400d868508f1006e00d880f0031016e6e289e4803717dc2fc80190b7a16fc09a85cf1ca213dc27684e506360c5c18881870306069c01c84791bd2081c01b83af067e0d0c01583e30161006650d8e51141a158c28985a30b9e17ec2fb80191b1e398c4c740199cb2168c18483110c9e0a842e78e510ac6006401d8d8f0b460c2418882a109ee13941d78e25029e0284103818700360edc02d89ad137e08bc4d443b789ee0c6c72740a189ca0c240a784f706360c5c104825703060cfc4d8805b0052028202dc5f700b61f34480405b8bee19343f140198b460c24188864f0542158c3f2820709da) (q (ReplayFast.packedGroup 6 0x74e0bf81d286130f0c02281af0d1e18f404981a5802200540d2887e85fb056c0b087cf02ba146428d88af00c2011c4d042fb82c2056c4e6811101de1f3c0ae85f50be221bc46185190a3622bc03080471315045e0b0815b139a044407787cf09ce057418381e503c207ac352889110de146c08b82f98a7a0ac62e185e8822f05840ad89cd022203bc3e781eb10de05740f286a50a3a22bc28d8ea90bf60ab418482670ed6199408b426582b6273408880ef055a3a9c0a8815d061e13bc15884cf087a111c45e88c10afe099430d87711d6e168c2ea8ea48563056c4e6811101de3a9c0ae82b104b609a444c88c10b02186c16a85fb1d523a9413387610ede0be425888bd0b063ac217cc5db0ada3ac216ac30f09de0ae62e285d4856305840ad89cd022203bc3e782ad1d4e13d40a884f905fe38cc75c88ab05720372118c53d0ab5066627a83150b4104460af880509ea044412d8269109204ce48088c0822305843ee813311d20794088815f100a27340a8819909b2134c22382311182199416a82fe833305843ee813311d201140f2815f100a13d427c84d712520ac426a8199057300441b342b182c21f740af8805026623a402281e50222056c45089cd09ea0544118861f0cce199400a85cb11a2036446d812b118217cc17f4133822205843ee815f100a056c45089cd09ea0c5415885fb0be2125409982fd03d624d42d0851d118224ac22383bd008e04e43828667025a172c06c4133856217ec0b087dd02b6228427384f9026624d428e892b077a011c15c8619011e018c032806711ee24bc29f83ae857305843ee82b10bf604cc49a851d125604443348116826717c40b087dd02be20140ad88a1139a13d418a81510266168446042b1822205843ee851b0a4624d4495804709260ac43348138856305843ee83c303d6139c27c86190e6e1ad42a78063072a149c1d7892e8223273417c82fb056a044415882b911d2244c49c851b126a22fc0b087dd0786057c40284f50332111c74988c0917f05843ee815f100a0c5418c8011002a069c468463983d60f0c31c486f82b6057443780ef117d23064e688c1126d17ee4e6815b02ba17ea48dcda102f523060ad815d118121264e6815b02ba246c44b80f110911a162c986849d77147c2e149cd82b6057408689cc93630e2c304497383d6153a390c1eb07861c82462c44712e51cce2ec857c863b0c741f546bd93620dd2184c3090b5616a446243098612228212ec65501b904de25b8732826707ac2238269057204dc099812d04b904de15c8495078607ac22382690d7a04ac09b42d582b622840ae82dd05aa186c2c0891a9d7338cc2228eae84cb13d40ad826511b621fa75bc4f5062a1dd475ac5db0ada16722bfc4f5062a15fc2ce4eb382b6057416582d11132160430d4eb189ea0c542ce458189ea0c542c0859c9d5f005c06e40af82ba057c0574ead82b6057407a80f30b5620aa755c16102b61f1c0f588a290b3056c0ae88a501e22162406c15b02ba2032439c16102b61f1c1e183b9114614ec44f487182b605740af87ed01e21fda141c16102a205740af885510e621c43de87ef10de0a0c14385f104d207ac1e187710e7a153a460c87101de2302754c0ef092a230a753c15b02ba057c3fd80ef0fdd25ae05b825b12d604fa752c15b02ba16b42d485fa914f056c0ae85a7101b20344534a0b8492082412485df0b1209dc12485df0b12282c6e84ea384d6095a750ce910dae0cd274fce65063d3a76147820a879b0d9c1e883cd0a491e6674687989d37055c0a98407018124961a589249d33002c00783829d2f12740924e95819613140a54e9384ee1682748c16500053a3e1288a1c9d1b0d041e383429d1704a405f4e898cb603f2743c7130ce527fe00489fe91c70e544714e858d3a1bdc10183df041e3a0e1f780b29d03132c2f34e7f87e6254a73ec20b04d6083273dc32906d60cd273cc297048a0832302c6050de939de20484769b67177c2a1466d82c2057c01740a187e636cc05044778a1e11da331c20f015504ee08a813b0cda198a12ec0d90b9609724f0c9e1040902be1f780ae9ceb0a442df4e73833a377c01a407d879601f2717c2731c5d39c61aa8593065638c42864e6f88ce0f82736c2a5051e0952735c3910e1510e61a58334825f09a422380db025e024221ac43909c210d2734c44b085d069613681ef02fe06926f0ce6b041a3784171814d084239a2735c2e913520534734c4bf07d9399e23383de9ccb114422483409c2311f423d84bb1c21398e26f84eb075d396e1ee8db39b660caa72cc2eb098616142f54e51906a0d0a727c2c7063938c6364872694572884515855a9c5f09ac0c24e1d889a166270bc40707b937ae12681869bbf09bc0c247a1867e0d0c22584328f330d9c1a0479185e2132c0a6478d87de02c203ec1f100fa027a3c4c7910f4616a43d0478787e6260a29ac78d0f0e1e2429a87988f0f14bc29687868f3b12f42dd85e68f1b1e743d185310f19131e2638dc985d6179a4e2c4b9138937161c083289b8713147224dad8e1a1b824c2c463130936ae31186c30655363e1ef87d512a535f61aa83289aef112421b4a2781120082510c3d10ab528760e78186943710b40684a17878a0eba509c16302ce3172506c5890b1e282e22685a0940b131c2f446278c4e) (ReplayFast.packedGroup 6 0x1744388269088e17cc0b0815102ba066425680f10f6e005442b81eb0786010c4198065011e121c242880d0a462142032c05d139a0664078815d10e20584048404380ba27340cc80f110e2045c4e6805d033203c40ae81610f6e005442b83c303d604444388269088e263c0ad80bb00c604a4032806701b6210c4298651025a186439b861b0126153c29480430e5502ee0b0815d0f6e0f0c0f580ba822f05840ae80918f6e13d427c8116802b057402e89cd033203c4256811110e2111c2f9815104b60054417809109ba19544388269088e0c5418c8dff01b9045e008801706ce213a048c05d139a0664078815d02c21edc088887104d217cc0ad83bd07722144429851d106604cc0f2861b05ba06941184015939a0174078825b02c205743db84ad022221c413484470be6139c0ad8151060e02441de83b910a2214c28c880d002a168c2d38116802b03c40ae81610f6e054443884ad04b602441de88510a32203428e82b7002a079c11885cd02561d9c2e580da84b705742438485101a14644284091802a079c047c08f09ba1874048423182c205743db815109aa0ef4428851d0a320adc40687710eda17320ccc111139a01744388269088e05840ad815d0f8e206c244819910f60054118825b077a0f0c44e88a30a3a1a9415a80450c3d08c60ad819910f605843e3811100ba2734273830704620ef41e18873113a228c2f485190b8508c6438815b02c21f1c00a815d1036122413484470be6054412e873d09ba12a444f81e10266228a0f0c503119106660ad81610f8e27340ae84f90632066475581e503c21a94444851d113a0ef4118825a833301740ad815d103612240b087c70222273443882690be605440cc861b034a096c1de83c307722274451889f0a3a14644b886a5101a222415a85cd05b638da12dc9cd00ba056c0ae861b034a12ac40d8489022221c422385f302a20c3c277870f0ed6099c15c880c834b0c3c27785a30baa229a0ccc05d02b6057440d8489022227344388269088e17cc0cc815b02c21f1c27a815109f20c640d288a30ab604cc29388730a7a227c35c84dd11121bc432a825d00d20e647578011065e0d9444d41a5862a054418c83c309ba37fc12e4199939a118402e413389f20c6429d855a8223273402e811101e6056c07881991149044602e89cd09ea0c542d08110826310b41a0411182b6057442c80f5105101764e6816102ba044442a87bd00ba07940f5883b0a2e21ba047c1290262369c06d405d82ba044402e808f00c6056c41281610f7a0194423806710d20b54096c319060e15040eb408f80ba0c3c277808f0b461752009c0130e55023e0af815d02221fbc0b087bd011e00544188011062a0c640d3408f89ea0c54047828702ba058408887bd0266024431e805d10aa056c41282cf02be1fbc0a885f304d2096a047c15d02c204443de8133012218d43b7863d10aa056c41282cf02be1fbc4e6856d011e230409780b7017204b4425886d0bb6161430d408f80ba0574088885502b620941678151011e069412dc2ff0556148441d41a582ba044442a89cd0bea1454437408f82be057408887ef04b6212c2c082d480bb04cc0ae811110aa27340ad8825059e05843de85fb034a13342488265011e186c2e0828305f6024431a82f50ede017217dc15f02ba1fbc0b087bd131e005c009898d14450bd60ae811110aa17ec15785f102b62094167815f0fde13d418a81510c7a0bfc13482878b3a2302141c15b02ba044441281610f7a0c64183806300ca211c0eb811102ba056c41281610f7a019c4348065108e2734047861b034a099409988550a4e14fc09b87cd10dd023e0ae815b139a17ec0d284910dba044441281610f7a139c183808f10d20a0c03288470a823aec2f442838222057404788690bf60694246886b02b6273424886dd099a215415785f102662094167815f0fde05843de815112d6212c2c088c104d2184417f86190cde024409f8011002e02e442f886d06760d7a047c15d022217ec0d2848d10d6056c4e684910dba133442a82af0be204cc41282cf02be1fbc0b087bd02a2019c4b5884b0b02230413486110c3202440478017007e231c42f42658bf6172450841a582ba044442a85fb055e17c4099815b104a0b3c0af87ef02c21ef44e6815104ca16a430d81a510d2019c25a896b118a212c2c088c0834b168c273830702b605744e685fb022221542d4861b0bd2149c27a8315034a1684141426582ba044442a82af0be2056c41282cf02be1fbc4e684f5062a05442e687610eda1dbc3b8825b04d2212c46085810c3612dc75a413382ba044442a815b104a0b3c0af87ef02c21ef44e684f502a2136c26a83bd07860ee436e886f10d2147428c85fb056e06942e6876d0ee2096c1348133109506964e684e702b6057418385a30b52045e30d853b0bd104464e6815b02223a9c077811705f6099417a82871d66230422382fd0bf63aa413387670b9603744e6811101de056c0b087cf1d4e045c17d8265059a224416581a511310bf64e681111d4e03bc08b82fb04ca3acc460844702b60574168861b059a2244165889902c21f3c15684e702a213e417e886f07860c243528523115e011c249843d0e7618f4387808f0726018c45a8541075d10f60b0815b0f9e0f0c18c83070aa625cc281852710fe)))) (q (q (ReplayFast.packedGroup 6 0x15340d483790b8e149222bcb6b16ca0f7437a86f30e921c345b38e7f1006085410f820916bd10565d2839982c6115c4a6422d845e05ec3408802842f10541fc83e880872d24007816305a6010c10b82b716fa0fbc11683ff081a0fa40078163166a02c406b80df14960d340c680230c46188436187170d9a39ea116c3ef065e2dd41f483eb09720e6411680b101be290a116c00f069a063419b86cd0c4208b2242c0d701610e6621b8365889e02c2116c0b101ae008a10bc3ef065e2dac1f98b6507d202c41f583ff089e12e421b80df148204ce1a687408087003c1b2848500862ea40c7834b06561b0c38981328087149c5bb818f06960bfc1cc84f70222085c116804286d31214202845706d112165d98bab031e0bfc0888215043e08245c4447d8696116e729832a88af003c0b183dd06321bcc6c8831686d310140b18d9f09fe096c6d786d507b60da419c4365801e2db45b58b670696164c19586c30d8e1c4c3a4871d0a0e14344a9854d032e08545208b5f0412087c2bd857907fe101420685d716ca2cb42a1854507da00e406f84bb1c8a033a169c2d31692116c1b2845b16e611f423f851316fe374449e890108ae0d0223fc00f02c613fc364844688fb108c5ba445b856e2d7422d8b77031e003c0b184610a260c645bf83171ba223f43614461801e058c395445b801e058c1ff83dd0de6364418b83191299111e71c832a86cb0fbc5b9836516e910f62328d7a8787085430b436588460fa2169cb7b06ca149c5ae81651692003c16983ef16ea2ddc1a583e907fe1d021dec1730ac214321dcc18f042a05ca169cb77031e0d2c1cc82ff022213dc10b82d300850c76007831c8733003c1a5831107271d6419541ff8d3e1c742b585690b8e16442df858904fe087c0ff436596f60fcc5a48b5d16ee063c17f8111042a087c1048b6e86bf144c5bf431d89fe1b2417c832a86330db415a431587fe374200dc34b00350c2623185131b610c1e5bb82ff831e0d2c39f42fd87fe087c2c8858a85f708545bd42f986962dda17bc2050b66087c2eb858e85eb101c179c28908ce21d216ac7d50ad10ae672183fc856f0fcc5bd42b58df20f7a045c1590115010e0ee80428563002473842878a22238a141c1670aed04d60b3813480b7143c02d426782ce389a132c2df1cd907960b18d9c81b7079406d425d82ce000a12dc00f0cf908c60b1896c83470f0c4b941a183460c4c0d041eb897223c20f3c49504cd0056172801483c30ba474a41d385e23a020d2c27d08b5066622688f482b70b943ce4133869604b6482850c825736042028946822f00241aa832a822305941a5817b0d0635fc36a86c90e2e0cd41b58326813f0f2c04f40f3869617da078c47f09be11f205dc0df12c220fc0664093881a0cda048c251030d023e125820880cb126c2ea405d83da0742021c1c10d1206ba00ac5bb097a17a2009c4e702b6057418389cd00ba005407980f50026186c0328043099a13442548821011e20ac15785cd0ed21cdc158815d02c2056c3d885270a7625cc413408f82b605744e6805d002a03d407981610f62147c40f85210d4a018402489a080cb0c3c27785a30baa3ab2021c15b02ba2734009861b0222017400a80f302be03d43f4844702c21ec42f984e702a20c1c02182f3059a20540498065105617343b5870f07860be44134065822217cc4e6805d002a03cc07a815b02be05743f4844700860bcc1658819059a205404980910d220bdc0b087b102a20c64183808f0e0e1cdc05d881f01b61a9428d88270e42078403240db809206ba05dc08f02b6057428c80bb104d024e0ad815d012502ee0ae816102b61ec418c830703c2153c032c8110a4e074a021c15b02ba2734088805d002a03cc0af80f50fd2111c2f9804300ca1a9415580910127121c242882b0a3e207a048c76d02b605440ae84dd0b9a023c415406582ba05840ad87b102a2019426e83bd0786207c28e882680cb056c0ae8090808704444e6805d002a03cc0ad815f02ba03d43f4826902c21ec42f9815100ca1a940218091890e12144158523103d010e4e6815d02b6017400a80f502a204442f980f302c21ec40af87e904d2019435280430a4220aa032c2ab03ca1dc2021c111139a017400a80f302b6057c0ae80f50fd209a422381610f6217cc0a882af0b9a1dc43b581eb03ca1c3c41386a5077a147440f40138222273402e801501e6056c0af815d01ea1fa4134844702c21ec42f981510b5a12ac16880131056121c15785cd0ed61db43878771077a0f0c0f2881f104e14743524013802a0b4402e84ab0b5a04444e680f302b6057c0ae80f50fd209a40b087b10be613d40a884f90026121440f85190a46209c35281eb055618e43b885010eea20742ee85db0a5a15bc1ae88210676208a009c9cd00ba005407980f5011e0b4425585ad0bae04440ad815f02ba1fa413484470be605441878065103a1ae426e876f0caa17742ed856d0ade208c021815b02be05743f481610f62263c27a84e7085e10cc19d80b51042036c2998012811f05740b0815b0f620ef41e1881f0a32209a032c01505a2017425585ad0bae04444e680f302b6057c0ae80f50fd209a422381610f6217cc27a84e702a20c3c00b83c10d7213743b786550bb6036c2b6856f016a208c21980438b8a0c7200ac111139a) (q (ReplayFast.packedGroup 6 0x9d42278de2863b083c5a4800f02c617fc5bd80e116ed0c1e10d8a0b049208340c381cd05410ade1aa81970e7d07fe08780fa80bb2dd415b805d16e5038600784b480bb2d245ba805d1c5e02ec18e80e116dd02ee123820d030a061c05d8e0e80bb017459740af808607fc0578b7316ba0fbc1f483ff041e2d245bb800f031e0d2c0b98879066d02be5b980af008507fe1778043041e02bc5a78b63172e2e640b1800f031e18fc0b986770ce21bec38a40af9692083c1838b5c80af193c18b4043808607fc1f780af076e13b4177851907d2106c1f580b301620324211841d08ba047c02c8057063e145c1058209046a15fa28ec39b0aaa150c2da852489df08ac4bd8d8910050ede05783ef09da02cc0588121023e06941db83e907d60ffc25c80c9089e11ec18f8437022215d45b9847f142624945bb43b7876e13bc5bd800f02c60fcc5d0834b00061cac36b86cb1cf513be5ce83f3172d0f8e12781cd030d0d960c38931030507fe021836503fe146401c84ef0a06106c2118425083a0c7c28e838516920f8c2b1855b023e1484266c09900c10f8e00785030a32106c277841d063e108c1ff858507c60bec2c08b6f08fe0e6c19f8345099916062c08b7c85f70bec5b74581801e0e145098d9f09fe1adc38e874d0d9219e45bb832b022e0d1419f83c90796160403081a91cba06242828765030916061c2811f00ae029429285810baa37d45284585883613bc21185030a32107418f8425016602c41f5811f08ba145e5098517030e061413c81ef1bc60a941ac81cd0b09145e509826f04aa378c17383590a2e161619f847f136114762818519083613bc20e831f08460ffc01c820b041208d46fe821f070a14742448b4902c6003c2bf847f09fe1b241958345067e0f2c03080a50b02160e0b18d9f09fe1d341188a4d14a2200c529458186b200ba2bfc0b307d613ec23d85b90ab21492290c301061a0c2c12a81a7030904d62c9813486d316e41b4441b882239941f44369858217520ffc04303fe0b4c5a4831d16de2dcc070c00f16f62ddc23f8513042a0d2c5bf832b08361b1c2908b7c8193037c07080c9030a383c0c341ff8afe284c5a4836916de003c0ff847e8aff0444104821f16922dcc0078163165e000c5bd8b7716fa1d4420688028aef065c15841ff83fe2dec001821516ee2df43a2895283ff003c0b18b7b0a2608545bf860b0bbe07fa17cc2f916e50c76509831d16e515d62aa85df1b9a15142c481c7135915ae11d89fb0309158e0d9855b9bd237ec14e45538bbe16f22a7c19d030915062a185150b7914fe25f81488a7b150c28a85be8a77155c0e385468a67163c48085868a47175429245218e3a254a28fc5570a851476105820905be08d41cd85550a2e150c0e3851b8fa60a44152451987f604840594517873615542a3450382be057405544ef87d20d0c74683ed07f6399425d880f063e057c05544e7878a0cfa26ec425083a0c7c4de89b9134e25ec4d944db82e615d433a4489836606c41524365808612245ba8b7b1692003c1b28b6f09b3085426984d78d96135633c86a309250d9601c811105a60d941a2832b0d8e36bc1ee83df09aa102459744cd899a0caa26ac4651689134e007831706560de41a28341067e0ffc26986f307b9134e338870d02e605d42b581890352171c0c184d192e214921b2c341067e1304219844906c9133e10a849289132dd40218b4916f62dcc007805d165e0b4c17c832b0d961a8c5b7821509121cfa266c6cb0e7e1a8c24444b58ce236443868173065614142b444ab8bbe1622254c6770d42124e0b9848983123884100441b84a2177c6e881850b12106c46d42d3848e0822088c2490411010e021811109120b4a246c359067d1226230847f8a222de2169c2d307de2d1c5aa8b571c0a059428883ff1b3e13fc3a686e907d611741bb8b53071e2d3c211842516b2274459542d385a60e641db4447801e12321dbcb5707e62d42169cbaf07e62e8a088c3b70a222dec1698b4902220edc223800f02c61adc33c8d9f0e9a12240c78173042a11fc1ff8423084a124c5988b3d11aa0822249c18f045a2df2244c2d3169204441db844702c613fc364800f06560d141a08423084a2eac2498b36888f003c0b18b6b0a222d9c27f86c9088e108c2128b6d09122cb21dbc04316f104460218b49022214445a4836996e6058c18e411196d22ebc5cd8ba7031e0bfc0888215043e08245c342d380862d745a48b7505a62de4288800f02ca13fc4a686c9076d0b4e1cc82d3175e2e6c59c8369174e023c17f8215170d0b4e16983998a221182169cb9b00bb101c1cc404385a6010c5b982ef015e0fbc02e4457831e08b2177c2ef16f5105600186fd0e5d0bbe1f98b7480bb0fa405983eb083a104408c8121063e11ec1cd83850aaa151c2a182ef0b6a017429242d396f60b4c5a4804316e610545be8b5d0926115c2128b2e8927003c117848d0d961ca43a2831706f22ddc0c7859302f638f42b2867b0a9a171c3388800891b058c00144898b26003c0b18d9f09fe1a7c3a686c912f6111c5af83ff0eca0822243c3e9092e3a7a20ac41516fa2d745bd83ff08af003c1a0834506561b0c3898b77031e36e220ac41508ae2dec01c8b75001e2d045bb84650e5e063c2c985630de619dc39387431b2238f40b883170aca) (ReplayFast.packedGroup 6 0x2d2415e83f318d10af609483df0dea1bdc37e8e010cb61a8c74580f70402035c0878662817b1cdc42582bd017a09fc218884381da059c1eb885710b21d862ef84290b8a1d842df44319086059c2188d1c90b3345426c8c669097216445a42bd857a212c44cc3f3194d0af60b382b50c060fcc6bf8d0f0b2e31a214ec2bd05391cde6308cf90e6e33f20bec16702f902f623281671132181c05e860a918b1d6408b48c386aa065c51348c18092008245fc3ef041e02c245ec167082912161078484916b059c2188d1a915f380437a83e08f9f059c3e742fd87e608542b483dd05fa0802455c129044e1862453c405114504ae1a5812a9147003c72d48a18a22320a44fcd890af5227612781cb030d17c60a98157017d16be2f785f10b5d1dbe3b786fc864710141ee405d8daa1bec02e83231c2d226e190833106e1226623282669123003400148838a263402116c409045921fe2898d7090f714442898d3a90eb11941bb48739b6e0f72438c4650dfa1bac512837690df14445f3486d8a223382435c51317d913b627685b290d31444682486384da094a42fc513107d2166204822b02ce182c13386470d3e031c07a8dec9087144c42147338a1e1cca42bc511107d136600783f309b118363068da890ab08a46d448538252218a41fc4ff0df61cbc232883e90a3144c685484f825203f2425c167056921262898d1c8f7b059c3de40bd8cb61a7c05e484388ca210a423c3f30de1210e0b3800304ce1bac48e46dd87e61b7241fc3ff13620d0a41dc3f31b6120d62898511182920ce72a8170906317ac2de482582522094305471b82521c6c305482f8cf2124a35ac6b50b0d1dd632a8774904f003430748258c8e031a399cd9f0e9a1cca411c3f30e2920861448204903b11a41ba48199c5e006240ac27711e5203e0b2872a901b0d1419e4805851231b20bec22702f92006216872c8ecf058c0c787668fbb10b42c547d78476153a3eac1651b691f3e113894280e706f403947cd801a2b3a3e3c09705491ef611389e08f3b00241aa898c89a70d141f7832a870b0e14269476f8cf21a8c267476d8a221ada3b5c5111a291da62118dd08ecf18342e7476587460e7418f43738d921ba41b985f68e6f0fcc0078163042a1cda3b0c49b08f1186630c82048ebf14441ca8608885310a43a5c3a1068519ae28884fe83cf19ac0f3473d8bbe15042de83a10736174418f43ad8a1e0eb239dc21501c11cde07085fe8e43003c62e45a78e5a0e940e78a1d121e00a42d3883480531cb41d281cf143a243c41a8029067d02f607e80bd04091c6e32e80fc8e0f10243834715881208ac383c74b10051c1637d874e882f105c1ad834083a30b9c0e846f99bf20f7a378c6fd0d961b7650f832a8d9f089c6d446b98512340235ac58b05d62812171c2e3029517d6203871a8a1317d42f985088b2b0e442ca46a587222452348c34b00b91a3e367805c8d030fcc2fc45fb825217ea33ec7d7012519b61c589ec8ccf177c2e245398a72163a332c3f31c2d1946565800d18bd193e1a5863d880e0fcc4a3805c813f07dc04f4639805a0d5c019463587e6275a30fc1b70c2118761e18da10b2d186e317806e8c3303f432f86a08c2f164c206822b0fcd18466ee83348c0b087c50e4601881a08ac4a545fb881a031a2f4c18d0bb739540b945cb810e00c22e4c5910a1916e610f894a8b2f063c2cb45ad830e09b40c145a783ee158a29cc5d70a71165e113817a8b0b087c06b80c48b07083c0b94581880e36ec02e457f8012297a2bac1890059158e0c1818704da069a1dec197077914761288184862b094418a451787e6317a276c6a30ebd1056203841489bb0d3419a443187e60ad623282b4876f0d2c72980f2870f07c4152431d880e0ce2187c189121d0bbe20386051c2d06ce1c5845a8177180408b409b8656165c02ec407066d010e26f84e90861004e021820f00ba0c3c71782ef083602ec2118425002608742908301058a0b1c0d98255030e06140c48b49001e05cc33a869f01360fbc056802500c20e141c384dc8137003c39f863f068a0de4268833e80270bbc05d8e2f041e086c009809a8177106c107834106860fa41f68e8d0f320d141f783fb014e12ec18f8161135600b40c4873e8137061c0c2820d031207bc0d38dfd054a19b44d58975068a0fbc39f401385de107421183ff1c5e02ec10d80390836087c12082071692004c24482a501360fbc1f5831d076e220c056831f1c220164276431d812e066c016803101462714030409b883a108c1ff841b063a220c18f83850136156429280610baa02a41f584ed8a3a11fc2c1431d812e066c0c1802d038e028c23f831d00c1004e00981eb12e9134e1c3831e896b0edc05642ef85de2d2410784b516e9133606f89611b86033225ac00f02c617fc6c884d316f50c761bc825a861f010c1078b4902c6003c5ae8b77031e3632183c425068104ce0c7818d149902be12580d080bb010c057805d063a0fbc1f4830702662dca183ce2f0176032417cc21d058a02b2099c05d063a0fbc1f48b490266017418e83ef07d20ffc1f58b491c5e00e425c84b5086e0c1c10e830f058a06cc17c8837070a133217cc16306be13fc17c897e896b113c22580ad00a600ba183c41304920c1c749820d002a1622099c00f02c60ffc0998a42876f))) (q (q (ReplayFast.packedGroup 6 0xafe15f80d71426263c0b18de3033600ac5dd8c65070e0ffc27d82090abf083410d8dfd054913ee5098163043e09240628c6b0c921d3c251c80318d10e1e50983e90682029c088820913a613ea15fca13131e06141238249070e0afc22a8de307f6274c25183ed09f60d0c746878c8abb07b40c144fb82c631846358bbb18d2319420685930f3d128e50982490416091c4c783ff094610dc271835d0062060c13f8a13048e087c4c78163015201dc148828f177630745a48c6d08d21392251c41d10960c7a15fca13070e082c0c28249048e263c1f583e90972113c48e84370166060c15f849d01520c7c224c35900610e1e50981850492091c10f80d702c6029c1f483ff18d62eec63480c50c921d3c4018c648477029c1f441e182c6318a0a8c44d1d25050e2258d7482331124250831e82170ba40688148820f0b1c2ea4105840e38ea080c1011aaa11a4623410188ca118c62640e78ee61772065c0ff029902a61738386813b0b7c12b406585d2218a012ca0f004a280407380cb13c601944e08151015208dc1218101013a041410d89d9054a07dc0198345041e281c4fb818f0e7d040603289c101be00940ab815502b200bc3d387af08a203e625183fc813b01944e080a90496090c11b8a0f02a2041405880ab0202128c07c82a5024a02740fb87550066175422889d3063e050c2ae40f9861a03e2082c06501be270207cc4fb041502a650789f1015203e2080c8930f8d03e603289c1043e27c40128a0101be080435086fb07ba0f7c1ff80cf043e27c4100869b0c5e055c0aa815902a603e43d38075135e01bc1c58343072227f207cc0ff08ca272a065c06513820094500821f047609441268a15141e055c0aa815101be03e406583ff080a033c4fe834106863a34503859f06b6132403f8593063e053408e87f08197032c1ee40f9941e039e1f989f681971bd43a48803140d01960128a01043e27dc2d485f11c021bd43208d9100ca030e4fe86dd141d019674d86470da61a44503402580ca00944f88a0f015308544ec4065843e00944f8806502ae05640a980e71382037c05587f50f5601d402980ff00790196107802513e2055c0aa8153043e019406180f901521fa407389c1019604140838def0fda1fbc50c8e4f0b561fca07cc21f004a27c403280c31c8202b450c82c5015a390408c811d02ae054c08080ff02061fdc3fd85ab0baa1ffa073c15702a6190a061c20f02ae054c06f864313810196107802513e205540a9821f1396019405383eb08ba03dc32d869d0401019601289f11396083c0ab815502a6087c03287e903c20804350865f01ee11741f6406581520b141f5849d1d2e01940f084bf1c3501960ab815902a61962012c21f00ca272c07382190436009406180f901523a5c1f540f982ae05540a8815902a61fa43d382e91bc2025415240c382ae05540a980a701be0fa41f589c107fe11740618e0301ed00964ec81631396055c0aa815902a600dc4d78de101f21fa43d880a701be00941f489c110220ffc412805502d6204a07cc15702b2054c051865881cf01944e5821f041609fc07383e907d602cc05883ff08ba0afc74b80df006e270427289ae81cf0194085820b05be272c0aa815102b2054c10f89f7141e03e41f683ff0332157c16085a90cae392c47187790f62039c06f82a51382025441289ae8caf055c0ac81530cae029432cc0530f51195e0aa815102b2054c05587b101ce1f1a2d4c00f13b103e64fb820b04fe272c0ab815502a6117407c86590cae380431485a9135e1fe43fe80ab01be3a2c4e047fd87f2055c0a8815902a60afc05282a10f52026441b47f9939627dc0a98155041609fc07c86570c5216a44d7899f1c960034055877901be1c6c4e045a982aa056401b899f001a244c027410b841607846f083ed07d200dc4848e4b01be02aa032c06504163a743aa810b07da0fac4e38a0f03321754082855f82aa054c2ae80a5102e20ac2af88288abb055c0a98df10fe901960ab81530436081c507892908ea019450c81070b5202a405183e90ff21ffc0cc855d0ff916a60ab815502a61fa440d882b014e16a41f487d3105924a610383ed07d602a4086803b135124962c983551011236e13788da923b09bc7164913870227da47ec00f06963a8247ac7491afe361c202822912ca3602478c2390ef907360e68dea91d31894364802308620caa321c2010c8602fa471c0ab0162128c09248db889e38b246ac8d508ca11a46a348d5988a118c62048d191a2308c2318c2091a311a464548c98482091c0a5477780ce14b43bb48c7885a1e06125858e81a7239c213824b011e029c069477d843208223bdc7810ef614b43be48bd841a3a8c10548af881222bc063485f8552217a252c4a5024922d610d82a490bf097c359485981be033a00dc00f02c6006a42bc34f1c7d064e0c9817290970d6401883cb067d210e1c0837490470fcc451478d89760c7a39bc34b1cf5198e67781bd193918360b2860c8c7f06f46704013807e004a2c0c00f0c7d12160628485040110c606b878c817b02f4218834b08ca1602218c431117a02f2218c00f18c90af60078aca817b1cdc15e80bd001e00340b38c651596119401b8b490252217c6368c6907e6208c37c8c6b04fe210a15ec0bd001e314405e800f001a2b2c2328227006e) (ReplayFast.packedGroup 6 0xe2c172477b8a2627ba3bcc34504751dde33c844e8ee7013c31584ac8edb085426d475f87fe16723a0c3ff0d6d1cce1ca851110e91cae6bf84fa8e371b4c3a688028e3336bc220471787de0c5a387cd8707451c2e00781728d6f1a3c1f046af86fa24fa13bc27700c11a76003818d12bd1a3e00186fc8d1306241a288768cb30ddc37284ac8aeb164c40444f9900613de3a6844089eb0cd400186d684ef27e40d4815d02be19644ed80ad141205840af83ef04ee13d433b802f0d92045c4c944f589ea058427c815f068a0d9c2ba84f68cd70e4419a465993f2003c4ed427784ee05d232bc37d0ced000600088568c870004448464180021cca316c001104d183e000883e86130004184460b80021e72304c0010ed9181e000883a8637000418d4603800220922ffc0010ebd1776000866a8b5700046c54595800216522cfc0010d1d02ee00080ba887b000421e42b580020ad220ac0010829167600087408633000418c459b80021caa2b3c0011cd50a1e00082868abf00046d8453580021822296c00112990eb600083ac80b7000402d451b8002235a282c0011cad13fe00089e889fb000446c44fb8002180a261c0010bfd12b6000860689430004305444f80021ada220c0011b3d10ce00089108863000438c43bb800213fa1d1c0010e2d0df6000860e8007000400142e580021c2a161c00112890abe10783ef0b010a9e000871a85170d3411d4277841e140a11dc001131907860008db4835b1b244ff41658fb2254a0b1c2e505410326260843280030004509816302ca3144064823504f606120b3c59f06810326000816701921674229892c82cf032413b859a8193284c4c7816302ca23c462882490222083410d81e102c6284c0b2815b18a100060b1816518a2058c0008c6902c6284c0b381110191059e509816318d2059c12480c882cf058c5098c69043608644c78167041a1624172815b0549059e0b180c998d6164c6324001942606b43c782190436000406440f5869e14344a88336819305940b18c511426263c0f78187054a0b84106408b83de061c17682a48003284c3c7816318d227744ec816518a203240b38001043e091c1248207177631ac3c984090af61d3c3a3862d0c921bec38680c5018e0f841ee856701ae0b3c07a84ad07de110424182af183a0a2c05680390d5e043c565870f01160df402741ad841e284c1048a13041e06b4088816318d6032410f8247177610242bd874f0c921bec062843107b9078611d8186835b058c0b28c508193058c0b280c918a101f603e8034819307842278a1301920a9c1248111035a0eea153c59d11e6098e22983e8835b284c0adc24903dd03262278a13131e032412481110b12083415d82e50745041638e8724819307840b18c6b18ca03241318c6918be164c08281c70a76060c0cd82c306c20f1c20d8366820b056c22781051426263c0c28241116904160b18c6b18ca284c1318c690b26149c0ad844f131e05941dd8241048e04140bf82a50d621e4c3c582a70f0a077416681ad0d1206fa1ddc44f1426263c2af426382b6284c131820d1bf6284c10682bb089e263c1d1c2a503df06140f781868587058c3ca835514be066c019426382c6319c0ad820f18d631942278a13131e13f41208247020a110c250838b04c60b0c15283bb0b8e0e8c2ec8c6d0b8a117463483771b5a36621d1c7a50f2e140428283a30f450eee0b18c6718d6275463685d90f4a1e5c28085050f120e8e0fc87828587058c6338c6b058e31a42c987a50bb22754636426382c631940ad84a1142609041238c6b089e263c1d182a514420b1c1618525110e098c1f683e9097611441dd43a3878e058c5dd898f098611540e28a5f0306062427d8c6106760e8c24383ec89870f1c4c78e63075e098c25d83ec8943058c50982470482110c0828c6718d6113c4c784a10bb231b44ea85c5058e145423a847318d20a9429a814b0b2607140f8877b0f361ddc5a444a182c6146a22ac19b038a060a0adc16318d631942278a13131e082c10482df043e056c63084a107160cfc1a1834507fe115449982a50a76319c2218c690b26200c3d287470a5a1c24283445582c6056c63084a107160d0c509820918d6319463687d308aa16ac6334455942608240b1815b18c212841c583430fa60b4c5dd820b18d63194227898f0b4e2d244d4854b038e099422a8c1c8943058c0ad8c611426082410582df05a631ac632844f131e106c261875512660a942ee85a7038a319c221818303f214d43b2839d08da210425085bc8bbb058c60e8bbb1692051c22ac12908aa1dfa261c16302b6318450982d31776082410582df04fe31ac632844f131e31b42618c1d04ca17740e3818303f2151c2f5c5450742179a2eec16318da284c104820b05be31ac63384430b57176428dc4550f49130e0b184fd120e11a4373865d0eb6213c2d98b490bb2169c633415b82c6284c1698bbb0412087c6358c65081a056c22a87e682b7058c1c585ab0986284c104820b05be113c4c781cf121e152c2a3815b03f2146c1f645ab82c60e445a444c3871e319a221c5eb0886130c1f644fb881a058c1a783370d9a1c2428684558b2631a2227ca13046a1df2064ca13019208d415fc275041108ee17082a481930e1c15f80c914260e1c15f823b05a50e1e227845507d1)) (q (ReplayFast.packedGroup 6 0x144c41249478a262612497c1f5033d1116124844485bb0b744974811801e20424a2c00f0655050e1e38142858309b41604943874a0cfa1b4c49b06d100960128a0082b7056c4fe4057801e015a1dec007077924fe00480ba9273091c068483185d620c249bc1a7034209b40c349358e320f82498c3c90a9524be25b813e911b174c2df44bb957a089c58040698f520fb2033c06700d2223224cc499097611e2496c9011512063c533492b801a057a3cac24b0f2a109c00a858e82c7177c0b1424f88ca0a1a11ec24f047a0a9225ac4b507d113b62768dec91131b2437d86dc8c5305ec16dc7d10e15043e1c084fc80a318a46c88051065a043c74142d185a20b7416d888892530a4c2df490194c231ec0c88c528bdf17bc514485f831a063c53c451798c6145c63446ff8bde0b4437f885e90e7091c405485d92920dc2423c18f0bb520b649e87f11ba1202e104877304191fc60cc826312011dce15d8dfd03de0e822d4c21b12650f964168952874338bc152435b8d0a13ea0aac34b10ae258a064c34101920cfa00fc153004a28041f48155068a27dc1ad89910012055c0ac83ef003d0d6e0ad89fd02a60094500815506b20d6c1f683e9092e1fcc18f415582b627f41a0815393ee056c4fe8025140210944e083ff02ae05540ac815307420034060899f0c8a191c01c8dd90cb600dc4e589af01ee01bc1b784408743056c4fe8025140210943f889c082b727dc2d483a107ca056c4d743e58ee600dc4cf43a18ee60e844cf4333869a002473d833306ee0ffc22e83e506551fc61ff815702a621723f4c0df01991dce4fb800d02aa05643b9415b82b2054c0ad43a187220e8238fc5130fd10e8601b89ae804b00944fb41e78742079a2ccc40910e625e224fc49f063d0f7628983910fd100965078025132200240ab815907e60f744fe834d003f36ac00f43dd804a264400480c38006211a012c02507e6283a012c0c3138200944b083ff07ba1bcc6c889d901862704012896107fe16644fe83170e3e0dac2964599818627043f88419085a037c2cc47f1804a25822ccca15140e0f5c0ab8155141e16641f98593101603e43f840c38186276242ec4fb1c020302061c00f02ae054c27d80031c021bf436580c1080e030a3b9c3810ee507ce20287e706721c7c2b0885c83a336cc2a581f303a1247611581291006031c3258750922700240078a5e8fef0d2c3fb48af84a2374233ec593081a08ac33e482786963602411c3250abd1b6e28886db0c351bc62788e068c3714444df4587845622ba0adc61b09f5044647881110492056c1068827030d15ce2da858684030fcc0078823042a0cac37886c70d461c7410085730ad11216323869f09091a3e34783dc922307140c0490d88260c7a479c593121a0e8a46cc26b04a60c0410e48d7840e2752414c82902f1232611489c8820b164c6cc81050a1922d61a08859019e038c1b343d588b21e62176cdeb049a0bb406643cf87aa0f3c29241b387de06cc2a1489181be0d76019802d07a60d7217cc2f90161218e1aa886290eb0d540cb870b1d0e1432431c2290ae9215e1ff8e05065521061868313043903fe06f80ad0162046c07f821d04d60332326c38f0c9a177241fc18f0e1520261c589568bfb272440486830ac217f241dce0b10051e76213879d11cd20de212848688df11bc4e3482d8e1a10ca415ce4d015920a60348020890f121c1f647a586863a343d2481981be206416941098212378406947af83f209b4152413b855a03bc05c813a8997177c2a244458996074c3aa88c885d70a5c2e282eb04190f06180830d03ad0b0616f87ae853f0b04152426187821114130829e904f0aec17082a4904b118c28d481b85ce057240cce2f048e086c04580cc902f08bc20680c4902300240068a2e8bdb17b422047ff828203323fecbf5178e085460b47fb8456089c53747f995062a141a58a86885f131421747f78e1e0cd20f3c39b063d042e085814c822b079c08a47f588ea38a449487548fe712ec1a1467f825219fa084c0d3084e1e5408483ec897f12fc26283ec8fdf066c0ce82a48fdb0c2c13988e28fd3118c29a47d987221c7a193c34b064d1f1e6e381788f630644158415d82ba2062054c15d015104660ae811881170574045438582ba0e123b2c15d0ec91cf60ae873c89130574244426582ba09923d7c15d132d00660ae80188f57057442047a982ba20da14cc15d05311e960ae8e228d630574358431f82ba0c7a152c15d05491e8e21183ed0846121e0ae834309763a34243479f88a606942d0823f01a11e7612881850b1609ec22985a08d0f1d3c39385930d0e14a471e850703120d140c283410f37087c1ff88028d0f164c3a787270dbe15e41ff821f068206141a286868d7b144c23186bc8f2f38a414d821f12fa17123cac24b04191e4e6c884328f171444232851a8e7f144429a4503880e159a18ec4231bdd09de387831c82ff0e3c48341618bbe12ac0bf854482bf0d2c11d415d93f205840ae80091325057613b89f902be057405683ef06f207820b0c16102be27e4017802d03120d140ae8503015a083c1f7873f13b509de4fc878b001e00344cc816102ba09da3c5c9750f160fbc3c7c38103c11e3633c85828f1705840ae827713411e2600681e08f0b101c35b478388c61dfe20486b68efb) (ReplayFast.packedGroup 6 0x139e575845715621ec451640bb87de2bac2738b0d017628f2273c52d012620dc0f583ef083a10441ff8aeb09ce2c2c51d80bb801e02ea28ec0030d95139e57580930b26147440582e1043e1d3c3a386c90ce21c2438685650b8e14c451b81971246271c71e850d03520c7c2a6834509ce1492298c117128a13e41a289c7067e0c7c1cd85111471147628e8ad48a5b121c049451d8aee28c215bcb0d164a28f400783550bfa0ada1b7c24b0fb906ce1f984090d1d026e2e98e748127026c0d9809316322c240078b131a1e2c241f98569080e17d418c852c8127026c049836f0a6214741248b0c8a3b202c29844bb929221e44ad436f8126026c0c9836f15fe0444592436f86de024c0d9809b032612ec57c8111163912ee1a5800f07e618d431e86c30e2612ec5808aaf0a3a09440c4850d0b22267c2c544bb90e6044455e436f8126026c0c98af702222c5a049c1b30136064c0498af7162221cc58a8b051566164c1f984091c6a1bd43a488a2812706cc04d809316162c1c2988593080a202c10f880309f21f9c3a786fb06de0f82049c1b30136064c007834b0976229c57c887301262ad2453c3f3114d024e2c9834b081a024c369874d11471c942bd44bb86962bfc58d88730b3e2aea0d9c1b315dd124600781731cba142c10781a90a9a082c1b48524836712ec5788ae50136064c24885690b2606cc57b8aaf069620ec393850d0312065c2e68a34836721cc559834b036620ee36a86c905fa0cda0d9c34b10e6164c00787270e9e0eec283854d1016087c401857907fe175c29483e903662ae22b4c1930ad112465758ae50136164c573840d0696258c36686d30e121d34286895910050d466c8870d0aca251424885a506a20ace35d88cf05651c9610f880a81eb065c07a453183262bd225dc09b0222064c57140af8696167204dc98f0a622bac0c98ad315ba026c56c80af15ad068639387250d921d3441d8944815f2b5400781a107de02ba0d0c34b0ebe0fa2057cad50037003c00d80030975026e56b8ad5001e0fcc31a86c71b5e02bc56a800f15ae0d2c1f9809b155628c40d08361032e0ac4466824b15bd02be007834b01362aac06f800f01362aac451832307fe02bc56f498f95ce14c45758ae50762184c00789558976113a298c53115d524164c786d68a6314c456845618a261182298c19315ca087c007818f120a082457f8af7069614c433986c302e618d44a28af90ac227cc0aa4905831e083c385867315ce14c66bf8179036e1c4c6c3834b12c60cd4286850b07fe0e2c2c889050a9a14c42c5854716410af647087051005064e0c982bd15c9064e0c98ae489771b2c36b873685fb0ffc7028944832b0e4427a419395de2b2c4ce8aeb159625540c78189032a085410f8185032603841f783f309760fa456c4193832a2bac5658955031e062410f818515ae1a64379819304562b7c3d18ad911121d0c17e4193832a2bac5658955031e06240c28ad7155620dc56c81930db925565658941842a257a25dc4bb044e08ac56b8ad908462b7a25dc21f09762c4456c8ab504521f7458e44bb897620dc4738ad704522c5a25dc1fb15562acc114842309750656565821515d60d2c0c9858d128a0fbc4aa8941043e06540c78ad0928308544b384db0d36063c6c3894115b125565658955133b259c4cdc37d0d4125565658aeb0696064c4a283ef0b1a085410f8955032b05cc3398d870e2614342c88593032a162c1f48b1c92830fa40cac3ff12c5064e565821515d61b2c36486790d4605cc0ba81931196259c0c7819505560b2c0d78e09095226744cd8e128b43175c36f40cb81be361401981f700ea067c1818273019602aa2c2c183030a161403b40f9816202ac73280f884f7024c11789410bf506960d285a104f60d723eeca1b034a1f724cfc3ff11450d5e128896083e3063c11785da80ef00cc016807703e20d5a488c40507761bec737489183362442263c7d3098d17ae152853b038e060c3d785ea898f131c1a146cf84363a7233fc1bd0cfe1b3a2e6c217112115a655b887315f50fd641685df1b66104c2a085550f510d261fa834906550ace2b48565056617324ccc06f0182021c06b802e932f0e444c9c34d09e926461ec83708caf195c490498f8c2619e431441518fa205ea047c08f049605423cdc20f1b9e235a170c80b0f36121a14fc2e1053d26361368273041117f610789eb0bf9147e3f7818289330a5c1488369054a147c2ab84990a8a07b429242bf84de0afa4c5c59309ee15e20a8c5df1ba205442c449339266082411a82a4930b08342e1820b058e09ac15242378b520a9410c8237041125fe1a584f48b3304a42cc497d800e29c20a4c94f029213241a1427984f2377a48dc0030c1109560c385ad0ac60c1412a489f8b261024115889f12f51cf6114891a8b0f04a42c3447188e21cf24bcc4650bfd25d61c2852492e733bc4b8c5110c1d25b64a482310ced14e610f85388e231d246d787109237246c4b3496b800e29ca4b2c4631269198e3318b70896b12d40594957842a252247dc59311f6200a4a8c42d027a216406f84c9021517a600385e8929b2b04571828915e5054e0ad81530685039e07381a28c170e04305432786960c9c70583369293065c003817282770b3c09d47d987e61f62145c00905151b6e1ca86da904b))))) (q (q (q (ReplayFast.packedGroup 6 0x114c29945a592321ada1c9c17b06960e4a24fc3c5093d161604b819b00590f9e21283e68aa30e3c08744378a5e15421cec4c109e20e7421b457b88221d922bbcb2f07222f8229fc53f129e0fb2067c10b019d014610780508ad30d6418f44a598c62eec6c18c60860712fc72442c9859212920d3c1a70606391a2b2c42d01a914c61738548896b114422583e8889b127425a4263863e113413144ed8bb213b2296ccdb0d7230aa295c6df0b2614c2294c39b0b76150c1e8833e83ff07fc059450788da271a210c31f0f5210841f644fd800e195a1c3c92d12020e1c0cb8cbc82c7083410481631d26162225bc00f0f99126667a8df7185112563a487130b261b7c28385d70a9a150a1e7c3cf0016001453043cf959a001c51b4387831a24020ccc18d0e15059e0cc827102cd0d6e47989f509f1048e27884e312e9046e0598123023611e208ac49502290d4e202872285c712fc1714351831e02ea16dc60313760a9a16ac3f305aa2382064c3f30e0d02de25c83ff0b260cbc1a58963086e1b4c1c3844b0e9a201c40180b7043e22b4484820c812708bc206871b12c50206565807d95de2b940498aeb00fa064c571809f001e032416d872b01010b6e064818f001e19cc6bf82bf8762087c104820f12bd03e633c86130101032608887a315b1027e00780c28103063c16d83b080fb2bac0c9807d15fe2bd4580800f0b26020451a8355032e143400187288103064c03e809315d62c0404f8af9106e2abc57f8af5001e121c1ff845715a602041ad83ef07d611741a28321067e0e2c1b884fd0dd21a1c2898afd16060e6c3d54081832601f45808aeb15fe024c04f8af9106e2abc24383ff08ae2b4c57a80810d0a1b0c4a240818326024c575807d15fe2c0457a809f15f220dc557848707fe115c56989a3134a0d141a9833f0716032455289430102061c436821f09f103262c9800f06fa12b427d81e1098611843a78dd91c021b7c4cc84b706a1027e57a800f15fe222457f8af507e615dc51a800f0e86254c10783d715ea2bfc07c80df03662aba03ecaef15d60f3c0c781970312027c03e8093019228f451b8a310b26003c439880b145a087c20488890e9e15ea064c52907e6003c44482bf15be21cc0c1807701d2032400183450d96163215fc74f0e86164c4a983bb0aca083c2e38209041603e410f82df057e037c401857904ae10242eb85a50d0e2afc55c8755093216f2294cb0d15aa164c439880b1562087c204857b0e9e19242c243cf813e2bac0498aef15e20f3c572407980f225721e7c00f111219dc393874f02e61f4447d42b781be03e2158c78d0411027e03e8ae880f30cfc6c28079013d06a6384867106aa065c1de82b0813b003c1aa85fd10e901f657580930a5a01f457883eb082202740c48197031e2b940d4821f101628c442587a9056d06a6007841103521ea429582b683530ffc4258a3b0a52200a04ec09315d614b403e8af107d60ffc0d4846d079e02742958b0b161e144c27c452b801e124459382e185c214a600187508923000c273409d81262bac296807d15e20fac0d4846d079e0ffc41b82b7013a05ec593861309cd0f3e0498837043e202c15b822f15622afc1c4c51301750ade56a856115c106a657580930a5a2bc420e841107fe20dc18f82b70352087c104820f0712164c1e78ad50e1621d4339867114621c4c3a4843306b238f436f833f0a520e6c56d43cf95d6164c10f8209041e024c41b822f15621c2c43a80bb0ce628b46bf871306b20c4471e833f0a560e6c55c4389957608bc56e41a9856e024c296841d08220c7c575807d15e20fac1ff8837013a2c2c55d8add001e38340f888330d0619ec10781a90d9219c4384820904160b7c1b48257079e0afc13683890bee0de4248438996160d141aa8035147502762c988030e8e1d4433887090c2614340bd8ad506aa1c2c518820f0412082c1df809c856f024c296841d08220c7c5758af107fe202c10f83890eca0e6c15b803d09f21fd4289851116450ade049883716162aec553800f0c060adc3fa8ac48713024c40582350a5a1074208831f15d601f457883ff106e0cfc1a2835907a237941c4882a8a63273c2864389843e1fd46e48543056e068457242b7964e190458f41a18b26068428640bb8866113c33886130c5101f6049852d017601f4586800f07f620dc55e841d08220ffc18f8359067e14c43b283cb101609045548031043e180c3f786cf158d01f604980bb0a5a2bac03e8ae5083a10441c48411083a20dc0f582b707f614c619d841d082220dc18f83cb058300c4017898d033e029c182825704110ade2c983ef10160b843a787470d921c340708317128a15941078379068a171c105833f138e0c7c1e583c900620b04292407d95d6024c05d852d106e10742088b0b1576003c15b8add00fa0e2619f83590a61081e1e2838880fb0cec2b482070312082c0c180a700f915a619f880b106e07ac20e82070416083c0b9867909ce2c9c2e285c31cb20e6c08c44e78a26113a103c80b083a10441ff820709ce14c61fd831e89cf0cfc405821f04820e6c1e58b1f006219040cd8933164d0ade00783ef106e05dc0c78e0d03e21a0c10786c90412082c4a282df068a095c15f826d006502ee1f7852d07fe024c41b8aeb0176063c15b84e716162aec51d88c51c19) (q (ReplayFast.packedGroup 6 0x36bc4a7cced0d02343a4a4cce30d0233624a0c17b12be083c0fe81fe925b063c70a48339a5a35844198a949257352c693859717fd24260c789408c4f230c3138d7c80a301442614905844e180a480c3ff10ee31aa3e1c2270f851f461f981e083e708a40f94393880e252a158c755056238a217fc18f07261f4417f48e98dba3252460c76717cd07fe1f783d903fd20a6007896a8d5f08a435740ab8cee1a0c05544fd801613ec311818d069a13f4460828a8c5305e4679426d81be09b4471821f0c510afe0c782be89bb003c0c684dd069a20a2191c3f30645239620688768b77083c2dd412d9d2213ec394812c88331834686405180a216aa072c41901ca033a470c00b000e28ca46cc00f00162c22466c6831c29231610a869c916b002c57340359cd200d2456ccf9114f063c0a8c37d12be1a0c0a848a3801e33aa2e7c007031a1cac2e74879801e002c5724877845e180a25dc18f069e12ec3e8887681f3144407c464d869e1932417c511105d0c9e1c083269067063470a482f871e0eec29a86d512dd201e00380008b1f0e541d64565869e0652178c40712c9020e0488251027a10b42b2858f05e2132404147e784561d4a3eec4050d6d1e66206879593120eea3bec4091cc114362c981970a191dde10a82828eb3002c2cd40b7816e30a2342c00312a902de60e8685016d16962d286588e6b144c1a1471b842a001c11884a886871c7c1dd838b0df61e541a146b5870213fa33dc71f12323982336c463050d02de05b8c2c861f085418740b7816e30a219ac45b066a0fbc36883eb0dca25a205bc0b70d69038e4dd8534816f02dc0718c288bd30b944dd86588b930d2c007846109ea0dac11d40e381c6044460e85c9001e17a43bb8657905a0fd41ff877c8bd30eec2f4834b107517263d18c2a816f02dc616430f8882113c34f882e823f086c08f8519091a379a05bc0b718690b8610a837d095102de61480e305c202dc2e48777183a30bc6158c33184e003c1a58215032a16ec1878b408b93172460e45e9801e113c33c84410d3e313c2678c3c8b93003c227867908821a7c61984cf184d02de4398c1d185e30ac6198bb7001e0d2c206873507de0fac1f48e1d016d0b860718c1d001e30bc61985e905c2164461342e19866003c1704591842a12f22c5c8e5074512f611586ae876f0e3c38f40e381c630920bccd7f1b0e177c0bd8179043e06dc6e8866d0a950c0e25e85328563087c18140f9871e09da071c657076e0ac407c871b183e31146218c390a26063c21983a308821c246bf8daf0b2e39845dc83ff01c630fc1d8821f0b1625842c88dcb14b5038e07181310cf60d142e4471b876e1ad660e8561186d038e21688010e363a3421480e3021622d2158c3b70cae0f5c07c82b1183e23546228c430a2611046d783a31afe0ec4730821f07fe163c2eb85ed04fe0832158c3b705623072279c21507e613ca33dc13d085a1ad232bcc29076e03e460e8799185a1d6415886570cf630ba158c75905611f361c788fc8f331e8c61643b7876e30a238dc42d100225443cc43b78e360eda3bbc511186108fe21681310fba24f411f8e1e885f0e043ea43b7885e30b2079c34b01e60edc361838b0e26365c6d9442f885e30a2262c5df105a0fd41ff841307161f1c28a81b7099510be07c8c1d085e131233dc34b10760eea262c4c50bbe20b41ff841307ea145426581b7185e1ddc33d83108a2b14541e487a90b791dde0c78c2b120a258a32bc7770cad19ee00786830cf61b54364867102aa195a03ac42700e913161cc8c308897087c2138dd0885f1e8c07c426d8fd22584065844b085d032e13687e912c2131406547b1889e19e40c68007072e1f440b9478d8a261e32158c00f185e063c158437387020dca3cac3ff1cc11e36202896488b33894212839b0682258422c83668f13003c1aa8949032e083c47447598a2630da2f4c5e9185903e661480f90e371a1460e4629841e211a2fac355047503e661a80f90be9096e1c0851b1c56096a07ccc1d184a003c10f871b01f218a238dcc2d185e30cc615818f0e0f0d2c0d046b9968600dc56140f9985e30cc07c818f0e521d4447d40f981f230ba347c38112551a160078c330ceb0fcc31e426f84de0d022fac5f5186918f62cd831903c117d62fa863d184919ce11482830c7605b4407463d98523074007863d0c51195e6248c4b1876085441f463d8412083c6178c2b1866063c1a585ba8beb17d461a8c251852307431e800f0c5318a4619463d8412083c617883f0cea1c7473f8c328beb30d461485f5184918e6401863787fe121a2facc1d001e30cc2fa8629984e30bc2fec229042a063c26d45f5801e08241078c2f185a07c42f4c837176d10ae1c08788872f063431d4303841e17a2158c63b089e087c15842e9872e06f43e3426d9b0a09b44ae42539b0a2574129826d83ee09b40cf425392c21fa421580ca84971634069ce311b7102ae0bd87d1033100561f683e9041a163c25e80150bbe392203ac3ed07d21e5412580d31ba20c0a029c85901be2584174802d11b2094c03a80ab0626014c31c45c5869a25122ddcdb91d0e1c2a2bdc1170eb218da137c57b067d0536104820b05be095c136826f0065020e041814c87cf0fbc22e83e680ff10b409e895100fe2162246c31f03ce1232229c5df127a) (ReplayFast.packedGroup 6 0x2e441a7812d02f22e52131c2bf0daa0b6a0c5c34d000e000c2ce86cb026f0ffc70285c4826700042648133017e000402c81370216098c32b8908826f000413340dd9c1a08bc2068817031615f406380dd0eea04da099c00109920ba402c80bf000203b428382170842138c0bb837d09f6042c34182ff02660b940bc8a4e85ff037c0658633019d0ba602c80bf000203b46f0868914850b965298a450266385216dc2ff1c16258a085c38f0a2217a205fc00100b202fc5b9883705b6001c131842307d2114c08542db800e099e4538b768217001c48d8908817f000405f800f148e003c000805902ee042c28384e5171e198c0c7847f0c61042e0078b8a817f000402c80bf149204cc5268837147e229c4818a44817f000402c80ed017e099c08587a304c70b6c131837d12061a840c783c317510b6e5988b37167a17f459d42678a0e03b45c08b99031e240c59980df042e108427180cf084e2e7c11484db042a2e7205fc0590a0e000405f84e508fe229c2308b8e817f000405f426397122e145988261831e06e63958e0c817f229c5cc4001800202fc4144123884620b2082c5550245000605f8059000613ec36b86231afe04140dc826109ba0e44000869d042a352a130c4fb1afe000c36b84a10d3e0e4439185e907fe14441f4826108a6098c1148a9f098a2a32131c3b112ce2a72130ca9b098a2a2a0dcc10503f613ec6bf80bf00b206e40c685cf1c2a098413188370d3a085468785971392087c3b487fc84c713ec6bf818d1c2a0df433b826312ae1e8c6b742638f4635a2130c4fb1afe063470a85cf03f60df433b850704c2099c4ab8311139206dc10f88330bbe132c6e884ab0a96107c1e4826284cf356c36c854884c3355c4ab8d5c837313ec6bf81b910be38543d18a7e837313ec6bf8a91031e1d9c2cb8e1502f62a4c52c844b152d041627d8d7f0c46000c36b80bf020a0e4433581b909ba000467641b9865e06e43fc410589f635fc02c82610b9e099c66d818d106e186c66f89c9020a087c3b44267914e099c41b869d041e0824105821f04fe0b6c5f24261817e29c40dcc8a714f104166728e0d17b902fe02c80ed05ca02fc0078105072206e4130839105d204a4113867f12960ffc1f483b908a6352430e8d4e8773353430e8d5085d30e442838bfb1802063c1dc83ff083e104c17487c7063e2ff40db85df1262132a1dcc3e907da114c22e85ff17f909861c881d117bd06e60bb8689078e032c09383450cc61842082c05905ca02fc00781b9001e141c08284e517be19fc67741b981da042c67440bf85ca07ec02c8177094213ec1be869f1afe19dc0dc83910ace06542f483ff068a14441f48261019602fc1dc892b08a60f0c60040bf8ace0ffc1f6845d07d20e442f48511098a14dc05f8c0f08a6302a130c32f09f635fc250869f045238544728967076206242e68c0c8373016417284fb1afe128434f850701da06e413086db09f635fc2ca46db89ca13ec6bf86db044e165c20c46db91822f922caccf90b2e2f82130c5070216037c10b842109c6033c2138cfe8373141c11488551c2a259c0c78d5909ca359a05fc195072213ec31784a10c8e04a41138595017e1f3c03781b904c119fe1ca867e8a93128434f8c05078635621e3c50702ee085c34480cb08421e441e383d109c639142a446d9884e239c3cf893c8a6f0e0442e837107fe1b841f48d910e2d0b9629b82e519be3364262c39111f90b9629b805901da3784172800f07221a240768de1065e05dc5ef8ced0252063c36c86db098a33ca36dc40d045e252a36cc1d903aa198c44542e580b203b46f086890722229c17285e917ca0ffc28888e507d234342298d108d130cbc0bb88590fd217341ff80cb043e1a22319c3450ebd14de29b86d900b2141c27280ed0216003c0bb866319da0c44341863317be33bc1ca86be8db3041429b463f8b9a1fb40cf830d1082238a29bc53704cd186e31f83111a6114de02c853701da042c27d8d7f19be2f740c78e0d0f46339229bc0ed1bc214da300cda91bb6186a29bc8a70a0a1e8c5f28d110c6e21da085cd83084a037c282847302151416212885889cb106c243841d0919099e4568cda80b3016413384c9801e2dc20e8c1290c01016602c88a304cd01661338059000e003c0bb839108ca14144c08dbd1b7e0ffc0768cef14e62f7c67980df10b225842ef810b099207420b1c391130101660b1805904ce04142328007001e139466c80ed14e625443b08bdf04fe22aa272c00f045a33cc676818f06c71cf4678422d801e33620b1c53704cd016602c82670a6e001c007810508ca177c46380ed14e62f7c20b85a90ec214cc0b1827f07fe087c2724105801e33a202cc2670a6e119413380070016003c0bb8ced19d233cc5728a73031e33c402c822d17bd016606580df056e0d141b1820f0432041411b84891b1e171c2ab83ef0a4a016405645378a0a003c677450588ca1ccc0de83950a221b8c37486db0db2141429b49419a0633744968d0892132e9c5c38909175d0ee66a483b91a9d099e133894119ba340c0c7895f042a341a4a0c2670b77229c681409d9a06063c0bb8d0719d6023c6848593013a29dc12982b7068a16ea15fc683057d099e4ac8465094236bc32e837d0d0625244a78267031e250415a495986fa1a0c15f89558942))) (q (q (ReplayFast.packedGroup 6 0x14940fa855c822b0c7c08e888081e70a940e48557099503ae382872e81bb008c633409d804631aa047c02318bd016663180238682027402c802306fa13ec33b808f021603ac35780dc81d7008c02c814081bb3444686817902ea1b640b4409d80b2008c0478cf90f46343c10a86af1a21023e0bd805980460004031801f00b101d6434859a8047008c03a82e90001008e03a8cd900ea023c011809d031e0d2c07583810f9a33940798ce0813b337c03ac001056201d44538cec80eb023c04e800100ea138c0478023013a000431686430d061d3c36584fb1c0213f403a85a31a1e042c1c083491a1a1f5406e83ef1a220fa41f584130f520e7c1fa409d800204541ec81150b75023e04e8001011e003c0058318811f027400082e902e2049404e808f19b2141c30583b914e213944364171813a336a092c09d022a337204ec0010562229c047c17b000233e401b8aeb001633b41c083b9047614441a2817080470274011808f00020ba43478cd8811f337c011c08f013a00040118be505ca002c15f86d50d920c9c5ef4023813a023c09280750002008c0c9c03715c901d60078262804704943fa8075007e002c15f86d50c4a0b6c2d4818f02ee33cc678802314e6037c25580ca8047063c25d834f0aea0ffc48f8022824b1fd40008ced09c60cbc01f83810b52141c0928193040206b453c420181be237c15788e2832706242e6885e811f045466e811517c602740c9817b0002045468283c70002094c047803b022a16a410087b114ed094e00582bf0d921b5408a873719d50806005803f065e05dc136419382f61f3408a8cea82f70454681409d82f602740c98201106e2f72100c17b013a336c0c9c001032608045f38be512861cb41d2834507fe108c5f58bdf05ca0e042fb86c3092a2fa2100c83703270004260800b1159027608a8cdd02f604546828cf717c6045404e417b832605ec5ee883719b505ee0c9817b000208040c785110a0e00dc1298aad15de0dbc212821715e21d9440688f284a7144441b825b17bd0806293803703830ec4674419382f6045467b8cdd022a2f8c08a836f1a12063c28881771a0e23cc3d8834504a629da0bdc1151a062f9441b8cf882e3250c6864059831e257c1be8211042619dc34187270bba05c4188817b03ba08940e0869300b104561a08115000200dc0c98330822b0cc408a84fb1afe165c3e78141842a343a08ac33104023a4427d8115031e172430488f50c5233ba08ac20100022f94676811509fa02dc0a08a7884030cc4100818f000210fc5ef8ce9123633bc400836319e510fe00083810a1210fc4a1872d068a0ffc19486c71b5e1cbc253443f887e1f52284c0010a1200ec05b8465064114261c08508840300045f28cf919da0e042848d0d1002250c68883450402343a284c0010f16129a271c03715d50cc6198822d0662000466c82e9070210643ea4331866200042718955094d138e01b88d889bb101449a4115801e119408a44c5801e2f7a198c0010562229a08ac11506621ada260c03715cd12ae1a288e3041e36e47438172894f00ec05b44838eae0702235c51119dd112e10a8be887b710fc0f0414186fa1a0c0a083db1b2a1fa221fc3f319f910661f98ce287b705044ae863310b10f6600583c7806e2ba20d6c1ad015504de36a86c9026e249a055c18d01550f0e48d8cfa8773000c3758381108638ac0f043b199f62b9c1a3c51104b50d06158800086633a4436586eb0dae1194407889b1cf50c8668a80370f0e0e045764319806e2bd217fc4050e321cba17dc405080e3002174c03715c50b9601b8aac856300dc43c426b87021e1a122c3f3056906ae01b8af0822b260c74883190cb21bf436583db06622512027c0c50c8e1102000c04f0002021c05b405186fa2332027c05116e2000405b8039009e07ec0bb8aa316ee0e040c785f51206290c59780cb068a17dc365867905f620fa03ec039016d014600080b70072014403e40b1872218f400181950ace1bac190899080a30004027805119da063c4af821519e101461be868300061b2c0fd80b70b460e042fb81e1068a0fbc720811500a2340c4a08cf70b2e04c45f1405187020784261862106fa19dc1f98cfd00a229f44618d0e80a30e040f083ef00061b2c2fb834502ee014412981690e16083c05980b109fe0cfc1a0811d01d21304246890310dd05a60c781690f9e2f9208ac025087e000c37583910ace0d1c1b884a707b2120c2358a030e05013e00080b7009e021e01c887880af0e5422e8658809f013c5b7804f000202dc0438cdf022a337418e8056822b337467284751bde0ffc671845717ba360c02b4087809e338c33a8cd880af33642628cda809f000405b8e29043e1d54107884716ee000405b87551c52087c10787f5108e340c00080b71c52087c3aa826b05360b9402785df048a16fc2e982a50aae132c0db872b1af1013e00080b71c52087c3aa820f108e33b4714821f0eaa083c42382b10bb606243aa820f0b4629e46888d0f00720fcc0d98aeb17ca0e0406f832d00ae00b436286c70356021c315871d009e04546d242e5816e38a410f8755041e211c20c426790da166a0c5c4050fb104ce3878352825b119405fc38f0e7d016628486b28003016400080bf0266062c09640f58b2603d2096c0070216001c27d818d171e) (ReplayFast.packedGroup 6 0x144402b41bb8046317411481ba823b005409180bb0046047411781bb8c1a319a08ecc75023a3242091c0bb002a048c0d8c023169106b60ef82cd02fb0aa412f8482824702ec00a817d024620dc0118bbb0fea02dc0118901090d05f600a80bb0246023c00a80bb106e008c5dd80150176008c24383ff035a05f405b41ad817639041f78015007210bc040417d920a21dc63a40bb8f4602ea0bac51319e9041e5e28107179105c628885131a3102ee0d68171017604562898d1e8177005408a81711a22063c05d8cf282e3045441b801502e205d4435883717ca0d445ef41758b36144c689863708ad05c641b8d0f031e098460c838917fd050610081bd17f904760de817c823314442898c92822b1e8c00a8119106e050408a811d02e1046608c801502ea06c463b83e718dd06c60d88307068a063c0dd85131a8234fc6dc87290c26364c22c41bb860e0d1421983490e1234a46dc8d26836334dc1f38d2282eb05d42488c7682eb05d40c7859b0a262fdc0dc8d4082eb124469b4119802a04640ba81ad8b3605ee2898c6c82eb05d410a859b0a2605ec423821f08b105ee3578d6c82eb21242cd4119802a05d408ac119022a144c5d68bb50c3a2d6a0bac52702ea166c2898c1b179230442fe8c1882eb089c3e787bd06fa13ec15486830e9e38042f8859b120605f4289825f03be06ec0ba8c8f1932325c2c988030af2102c2f741758b2e08546b54171906a166a0a0c87b0b350476113860d0f9e319c10a887f0b35046659e8b3b16562cfc11482150a260a0a08ac227087d041e1ca81bd07590056083811503da0054243841d0822202c3d1811d024a066c42587a9063e04644184125846a090415782a5058e235a08ec01503da1e8c08a880b043e121c1ff8837023a04945f5886f09f22fa2092c11d03da0054243880b11b6041c3d187f5016e045410f83ff063211fc0ba812516ae29444b688bf127d049627c8b7c823b07b400a8107090e1fd405b880b043e0ffc41b81d6820f041c08a801503da202c10f848707fe20dc3d181ad016e04740a08319024905060bd8b7c823b1444289811c820f045400a810703d904960d88bea820f121c405841d106e1e8c0a08125067e0ebc50b8e630792041a0a0c4871016090420e841102e2050419f4171875e285c73183c902e106c627c8c130c8230620bdc4f9175e19045da4115802a07b408a880b046a090424384110b52141c15281e70a75045600a81ed101608d412087a30bd6045441b8487083a202c2088235023d05d65ca84f91725047e08f803c822f0a940e3851e822b202c11a8241090e107420888370d9e0a9429d81c70736147c08a401583da05d408b812308460c7400a823907d20fbc6e9845d1cf21fc42d483f902f615cc15280690ab207841bc83810a4a06c40404117822e32720f5c20b0f36083208bc36f03da20dc0ba850709ca0df4001874f0d960cf4208841d03ce0c7c651811707d614a445e85e30a79045e1ff83ef03d6045c5378a6d0b42150219ec3e9067a0fe40f3433d87d2134c19e4331830e060c10f818906b5094e2898caa83db1e8c19883b104a607b41338487083a106c0f684c319c6339462e8cd90352121453841ed83da20dc597848707fe2df45a484ef16f507b60f6883708de126e4378be9061e2eea0f6c46f090e107420d8837177607b4242c507091911be24383ff06fa1d3c24280b708de33c413188dd18fd1216301822b1a36098c635446f9c8200e41f7878f0101094e66f883704a50bde234890705121b9c34f875b05ed10fe1418b7b042a2d221f3c51306910f662898d1287630cc41d8859b079f144c67343b186fa1a8433b859b0a2634741d8849318d90ec610a8c6c86df246c65240cf8e96033a1a4c3bb0d920c1c712834507160cac1f3853486631e8c1b78c5306620dbc1a48cad19860df4350874319820854465896712f6254c6cc827f07de171c2df8bcf043e39043c88dc086df31441a4833106de32d465984610a2232c426181a906c629921b7c3490662166c288836f082210742128ca706fa19dc350895712ce141c1d88bd5091a29521d8c22b0ff61234669436f89860fa41f7873b194d0d8e28384e4869331646578ccf199a085425e883717a50cc63d1883706610d06115848486630d041988348868312445ed433186620d021a4c49119ad0d062488cb6866308ac2488c5b133a335218cc48710160ffc10f860285d7003431340e589c2039216dc2eb130904ee259813a8233137c08c42bf90f21942157cdf312650a3e25c87f2850f20441e74273801235f2136c273125d0996289881c84c7085425441ad906e06b43d18cdf04a731945f28d110b22343a11dc51308d213b2100cc0117fa163c60141ed97ba295c38d8be8835b328c439848710160ffc10f81d7035a02da0ebcb770c062f920d6c1ad1016090411a87a30d9e17aa0d6c80b043e121c3d183ff1a2634343208d1082f732fc1438b6082eb1244655417182e20f040eb81ed0a4505c60c18937061a07d4291416982ba221c08c852482bb23b424481b503da147a08cc49b02320faa0a0c36709d605740c1893703ea0c340a0415d86ce13ac1e081d703da05062ea83cc823b30543018bb0820f090408e820b020e14940ae86b103050496243841d08220d64237831e823b08d414782650baa)) (q (ReplayFast.packedGroup 6 0xb0c519411f806e000206ec0530002327467684871016169c1ff821f19de144427c8cf081532bcc5568aed045e1902052c0a5000200dc05480dd023b0afc56583810002029c2888c670ef2250a06ec023000200dc06e83d910d6014c0008023001e05dc0f8820f0412082c16f8257061600ec15041078a262bca06ec44f0c26096c55689b509c502a605280a9017733b45ef8c5f031e08bc0ba863a8153023c052c06f014a327462880a904a6096a054c363068e3292052c00100de00dc568406f80a60004243880b0b4e115451580a9083a08d412084eb02d1014e0528bdd014a0004029872d07fe01bc64d8cdf19ca08bc05d83cf09f2338a05dccd901760d8c53840a7801a0ee2052c0a70002014c39683ff00de029408380dd17d22fac5f2886b045213e206ec06f00a6000439683ff014a041c1d2822701ba30d468f8289040103760a983ff0a4e018c06e83d902a60ffc293806301ba212430e817a820f329c5e58ca31952094c09a40dd844e368c2c5863b07760a0c1d185f30c9235fc0638d79059e077c0be40a580021cb41ff8943068a0e9406e810717be2fa45f58be510c6125452b82e50d86003405241078046319463582270046317c634892506c6297a06ecca71796328c654849504561a6c4b38c5080a7014c6708053000233642ee862d05d102ee4e482c30d05014e0298be700a62fac0378bcb04522f7c5f28be9000214442ee84f90dd20ffc1f682e508ba210a029c06f00a632946868d150c3a319a029c5110002166c01b863700a501be00085a700de338400085a700de2f9c03780010b4e345c6868d1518ce08ac4bd869b0e9218e2056cd1d12ce31b2054c487083a1044000856904dd029e01d800080df01bc253800080df01bc5ee8bdf0a4e2eec007849a8147003435a406f81461444000806f1a3e33cc6358469001e19641c5833f068a06ac1c08977108501be05180a719ce01bc62e40a7800200dc0518511014e03b43f3880504b62532053c0ed093233d411d8cd8814b0d141ac832b07de1eaa051c0ed0002141c01b848704de104420e831f06b2028c12a8521038a072c1d088e2814709e46f1407793360812037c50f08c23362034c6c904c5013e03b8182805f07bc0d38184804f083445e87d30a61000600082a8802b15fc0f3400183da005401c800100d2378428280b7005e009c2438411083a12344e383fb093a146422e80ad0432035c02781ba80cf30040078bc6809f000424383ff0f46005403381d706be01bc117804e80df2d640078b9480cf121c1ff87a3025203043228dd90cb6213c13f820d117a131c18282e7033e152c1c5833b0b9601ba013c02f000200e46f085050f46121c208841d004e0fac4e380bb063d009e0008487083a0ffc01781d500d205c400a8039016e378428287a3007e1174724847b0902127473180ad067e035c01381b100ce2f2c0a0800f020e2f1a033c1290182191432d86e5109e03dc1ba8377055a0e3409c86690dde0e0c19280670f9500be00080391bc21414243880b082210741208235005e047c08b402f8002202c11a8241090e1074208803900d2378428287a301460fac4e3831f06b2026419f802f093e05740528060814700044058241090e107401c8e111c92221c24e85191cc602b410d833f004e147c40d806080d3000401c8de10a0a1e8c2d48507015201a420e8411063e0d640a68099005e029c05183ea80d31e8c1f483f900d202ee1ac80990581028e23980010b52141c05483630072378428287a3090e10443d483590132053419f802f0062028c50b826d00c102a6243880b1be6104420e82350a3e1fbc18f80a9089100063d1800080a7014c0068aeb15da2bbc288813515e1014e235825e8003005406e81ed01760d8c28380150002121c41b8411083a0c7c1ac833f079600bc0188e7301ae066c029811d016e053c0d8cb71001e2d220a7c48707fe053c5ef8129018219242ee8cee829f003c5dd800f02520304325860918cd04767208475053202940864053829e26a4180808a800307b405d8363002a014c00081b103ad000600a82a9007202dc08e800f0002327208ecbbb023a3142154c2bf00290986629800b15a9097e6768cf1026a33ca05dc7a3017508e6640822d800e2a3a05dc83701750806289875280cb244c533800515a9014e212850512c2019402941ed802a244c0f3cdd514e502ee05d8b490176132400a41d7968e003c5b041bd837a2a340068a3c837b00140048b0c8177005405d81bb898a2eea0b3c5ff196103761168c5c8177005405d87211a5631bc289800b15ea00e405b8499025211a47448430817702ec679801501ba048e01c82be81bb08ac05b82a3029212640948ded112e1a6c26381671c0222a4452856f018d02ee00a800f057e31b46358039045602dc094880508d21862039c7930655015e0ba859a802b005405d80231692048c00a80bb00e60374039805701761fd46f0801500460f5c1978bbb094a370422e821f0c0103760118837178901ce00a80bb00ae1fd405b8129095a3764039812301b9015e00a81230176008c02b8423106e06ec5de8bc504ba14441ca81bd0c1a1cc429c41bb863a02dc0118129095a376403981bb18e101ce1ca807283770c7405b8023023b19fc6334057802a048c05d8023023a06ec5e38c911b06) (ReplayFast.packedGroup 6 0x3294214848d08e2094a066c029019e02dc01c8081019a0e0400680dd0fa231a206ec511082e136468a8429091a11c442440cd819a317a067c029019e02dc051c0390145033e0148c5f016e033c00780390d6a0202067c0b7019b00e4040800b01770b8467840a381460202050c06901423274628800f1952328c6538889042a1d0c73f40a1805202dc01c80a1017602040068c6911121d0c63483f3000231ac63287151cfe01d603a8bba817700a405b80a109b200e4040800d01760fbc07f8be90942346c2048340817700e4054c081001a18f2050cc5f007202040058cf119e633b409a821517be13543a2895307de03fa034c02900d2028405b800110d210a420b800110a221a4238848c8143000405b8039014200e400080a900161ad467540a980022ba2034c0690175028663c8acf096e1ad203cc029016d01a60148001016e00e40408079068a002c6758ca11a0e01a40154079805202dc01c8081001600046838d09042a12f403c8be2805700346e240298152119401580cd12861cb4014834507fe1cbc3798d91019e00dc15f80a106520e0457740cf8c1e009e0138174819b02a401580cd006e119415f860f0a220c82066c973015300ac00080cd005233ac054885100b23282066c02b019a0472054c001015103360008869015300dc25b859a8107119428d8823101d01fe07282f680eb083c15b402b80ea00ac03f83cf0c1d01fe0008cdc805702a403a80cf0056020c05e80ed00fe2fb2015c0750152033c04180a900ea00ac6368461001e094c1be868307b224b468f402b80ea02a406780dd08ca31b42898289122e21c433086a301fa0814093821f030a00ac06680e081bb183c26c8848819f02ec2b080011a1502a603a811d02ea183a041c5130c1d01d60678075010602a406e84170bbe119408d85330e421d0208dc0ed017a01fc5dd40dd8152020c03a80cf082e0374216813d1cc61e9429940e1817a2eea06ec465036a02f45e28979165502a662f80838152003c041802300ea1194067841701da000406e8b5f02ce177c3b0827f054e03845e640dd815201d4041802308ca033c0768001017a03743b0827f09e601fc5eb40dd817a008c076807f12e22f52054c083004601d40678cad00462d84232841701da00044bc8cbf085212343b085d104fe154c24e80a9047e2f3a054c84f0cb63a12041c07508ca033c0768001010602a400780dd0ec209fc08d8bdd054e2dba08dc0ed010602f426c8be881cb0ffc48a40dd801e03744b882b507e634e206ec0ed010625c405e8be68153033c0768075082e00040548429091a1d842e88553092e156c15d811a815302a44b88b90815325e467740758176033c20b80ed0002008c03a84290bbe1d84246827f0ba2154c22e8497093a03740548b65001e0a9c5e880e1885a14ca06ec27f01da000404180dd1a422e0c5f7800f054d0376076808304fe000406e800f16ea0a9c5f140dd84fe00045fc8b8d0252186410f8773016501d608e8001001e01d2067c11f0272038406e80e502fa033c63987210489033e0768c6b18a231a46328229057a0ffc06f80ce81cb03b40be80e50fae073408b8465000231a40cf814f1595037609c811f02a6008c0be8465193632a465180dd194d054e0708153023d038609c811f02fa03840d841b598e217fc5a541b18c1e069e2888c66833f003413540e181c221b430740e1804611940cf81a707e61a0410a86070de614440708cca834f2dac2ff8cd0833f13643b5860e82fb336462f8023193a1f5c2328cf1042a33cc6768d8f02d30fbc0b2c0df05f104e6000813919b905761768585054904e60008c63023e047401181390046000465081538fae073408b80ed0002039401e814f8ba6037c17c889307fa125c15d85c2827304e40008ca0827304e4007800110d20c3a0a6c165065904e60008d06823f047c09c814d0e422f7423282450efe34f20a6c0bd08ca2eec0118be907e6136410a8bd31b1e2f6209cc11f000233740008be3000204e4631414183be1bfa09cc001001e008c09c8cc905c2359209cc5911a0d047e66c811d17be119408f813518fe31ec5a68409123904d6676889f19e5047e5c985871aa104760008cea81bb0fcc10a8d8e8177000463140a99976008c63c409d801e0034564406f806e0a1a029c5111949009e0478c9c800320dc3d18027000200dc0378053013a31ac5788d1f0a26096a037c06f00a6009c0008037037a32a42d38af11a2e02961c0851109fd01be0138053000200dc0378ca9007602dc63582bf15e2000c01183810dd6099468f405399e6009e02980a501ba000401b80a90e5a0ffc0bb811f0176250c25a836707a20e94013841d050e047442f813502720a542f38542827312d41b384eb083a0f4c000847b05c60fac04283ef037206dc2bd8be4826b295c53c845714f9047e0298001128612d41b383d1074a00dc2d485430a8e178c0e488bd036a16dc1e640a9814a047c0528001006e037405483ed051e00ec23d8023023a05dc1c38287004606e45df40a987fe000401b80dd0176047401180a902e2096a05dc08f0175047e1fd844d138d0376029800101ba314463284870b4e202c1ff8c67043e144427c8c6881bb03740528001023e04d42d38a631946182c5684135826a29ec576860b1a1904d628883bb04b6)))) (q (q (ReplayFast.packedGroup 6 0x140218131143a282c10f8c6b080a317c63482bd18c9010e0218cdd00e6010c631890f0312287410f8ceb001e1db46834073808633dc0218d050a2233ac2a883c68087001403980b3008602fc66d4043921e28740e7889d1d1e132c2ef807f0f5e152c2e983a70b7a11e427480430a6502fe50e821f007602dc6718ce508ca10141f086f50e92200c66f40b380e600ec05b8cdb08ca02fc670407380e602cc075ca1d121e087c0c48c6119fa085426d800b098102ce01d80b708ca01cc67d851119fa181c674407f839e16b44878a1d113a132c2ef80ea80e701cc01d80b700fe02cc50e890f1d1e087c0c4803710f2105422584da8167119405f8cef1a2a003c3b7868080ff001405b846501f6073c50e85ad043e01fc09583ef02d20d9418085e305be087405980370592040c2e0412b87be1bf435189671a3633c40958d0e80ff158c2ab85450a8e175c1c5807f14fe201c68840fb816e119405f8d171a1a345420284dd0b26085416a846a81d7155c3d78299111902461498299047a153a046c5d3125101fe20280eb0af901ce0028131039e243c0c48c6500e6132c2ef854d0a96202462f40738262319450e821f18d6101401d80b70e5e1bd43a484a280bb36fc679404b87e601ca002c04b000a214401b875915d1012e63180058076012c002803b011a044403f8a1d016e091c02e8037012234045f08cff033a2b9a048c00f0122119c3c2878d17d50246007841517d9017605b8c6102f62eec02e8414811b00ec002807f143a087c0468883020214b401b8cdb15ce081439c8842811b00140ac803b00fe02dc50e821f011a02447478467001e1e145ee8077851201da048c00f0f1a0df4350882119c902360028159007601fc05b808d1d1e024405e8bec8123003c20a8bdc811b003c232819e80ff00140be817108c1001601d804b000a00ec03f80b7011a28741238111006e024423380fb19fe2f84573800b0efd03ee28989110356054c5f540919a020244232886b15e6002c3c2409185fe2ca40a98c1a811b05c4088808d08ce024467f831b01ab21cc5f0409192220edc68b408d82e202342328d63063621cc604408d88ca0bfc0a7407f8076001408888d100fe05f450e824718c205ec1788bba80ff3264642817b09b9001601d80050097169c0b380b6800b04b401d800501e2018c0bb82a3006e01fc29381cf143a243c05b821f0312012c66d83cf15c6002c20a8bdd01220bfc672404b88ce0a2410282f30c3223dc350869909660b640e1865f0df619c434b80fb1cce19bc046848f087604fc1fb840702de2b9c025837c80ff00ec0028037054604b405b807f19c20edc66d407f82e203c406a807f15ce002c1e1407f8ada05fc03f8aec82ff0a24233806302ee002c1be84150d421d7410182050b6616c410882d704661aa4353866f119e0b740f486f881ab0a24233817102fe33ec67f84770bb239dc1ff893b01aa2f820bfc17f00160bfc578417f85120df43508203041e05fc17f8d1682ff0a24233838f02fe26dc4a386e70cba07fa096c03b000a00dc6808c3715e61194005841517da04b4747819f8fba347a002c03b02b200dc2d38119016e00a45658a5f10e2001400141598076067c05b815918c1067e01d8c6d18ba31ac6308c1d080a04c430282f281ab074c2f2824d01a9067620483810d7906660508cdc806709e4717819d00660efc228835c830b0c6c5f0417d826231820b3c1710c1d04b60968d1882b304c46368c5d143a3a3c10f82f51775054e0058414829f02fc6b9402f848e00bc485407386aa01ca03fc38f00fd04f602c8c56827309442668090826304c463341358dae1bac3658332826314441c78c5f023f1fdc632411d806e2b2a08dc009069a0e8c6c383371c1601ca083c3eb1aee0fb202ec05d0775022620386a480e30014044807109f503f61a580fc81ff17345dd40fd898616746c8885681bb1bec33d40d9826210b412883d480a302840fd80690c1e166c05b8039050d008601d860f016d0076010802301420cbc06e805101fa347c007863d07e20634289846308660e5c1dd84410c6218843388225044e088437d875b03322484730821303fa07742f685af0962103c38086550ee203640ac801c81fb003c01181fb00d212445504051801e03f40c6805081fb008c0fd806908c203962898a8081bb008401180e51aa6144c0fd806901ba166a072c02103f601a4114802302ea0e5c53940dd8046001c11c8a8d0a2619ca010c0a101ba008464e8007194632a40cb83550496329a06dc60f00f9008606e800704621c6c33b86a10e4e03942498213000e130c31080030d96166c2888d0f000e065c1aa892304e6008428580db0d16068a072c0dd01c31c6c67840dd814207ec0348a6303f601a453984d914f9032e1c082ea814300046318001014232840fd806914ee231468340a183f605dc0148001194229dc0008c6300021c6c683408787e6053203cc91b1a4900a601480b7007201e40348c5d19b2021c57183810832078203cc00119ba01a6050807901ba01a401c82bf019a041c1c083d902f605dc0c7890310d61de406540dd80d202840118029183a00e4000805900460afc067c5170c79033601c80a28143028408e8175068633d2051c2bf0b3502860478069805201a405080cd016e32740518511082e) (q (ReplayFast.packedGroup 6 0x38203ec2bf00250176009800f003a0174675800f07221c7c67a405d803a01c400980bb001e0174675800f011a02dc232816302722f7a02ec01d0026003c675800f057e0e4402e846500f902ee009800f017633ac00e8013001e01c4235800f072209dc3ca80e317bd02ee009800f19d6004c007846b0026003c00e813319e502462888aec80f30e443b1405d80ba33aa010c02119e1004e075801306be166a009c0eb16de03e40388079002603b423a866701220c4c05d40ed80e203e403c80130bbe0074197882d07ea0f8c209841f1c320eac28a83c50796132c73981170ba616fc14e84d0802703b407c80eb002602040818e4107de2df45bb8b7b070208540a6410381d6004c01e40f981d62dbc0758b75003a03ac0768b7716f6085426b863481d703e4075801d01da337c00186cb06960bf42ce40f981d6337403c807101f203ac00e837d00061b5c37e86cb19b2040c1e783ba8207040c046c5df011903e603c80eb003a02dc00186d719b203e41c884391a5d03e60018cd90d961bf436b810501f20f3c23040f98e5e0c5407c410580061b2c37e86d7020503e607c8bf30c6a2fc2081c1031a6a0c8c69941038c6a209c69e40f98d22199469940ed81d6336203cc0eb00f221b423040eb803a0df43508677099e33c42e48d0e81c70ffc1ab40bb852637f408b407180e202ec01c88e080e301c45b780e3003a0e44038810281c701c466c40e18722038c3ca407181d6007405d80ed065e05dc1c8837d0d42038410a859b1196259c2d5895f1236144c0ad82cb03c60aac12c828d0d5a1aac34686950d6606bc0df8071132903860708cf0817702ec4be80bb01f22dba081c99314e103e600e80bb14e2338c1c88cd9069a03e466e8003026903ee1a7850c81f314742c640bb905202ec075c2e116f502ee00e80eb04ba02ec1708a7d072204d2075c01d016e02ec1be86a104ba1b2c37e832f02b6038410a88cb12ce16ac4af82850502078c12c868114ee280c1a68e130056234a070c99714f903661b584f481a70e4448340d1800e29d2064cd1d0187118c28985a4815b122421085d3020902361f1808d0fde216c08b407b8e2636e200ec01d19b6007462e8cd9001e000466e80c319c501a634383ba803b0074630800118c6317c034891300061bf436586dd18d101de4bc8c06803b01ec0568077033200a406480d1007202dc26c80bd0039032657284d915dd02fe06f87d702b902b603d80ad017e0324068c0e114e503260cc84d914fa2dec0658d0e803b2fa406c801c817f00a4056c07b19ee33a4005838107b501ee000807799d2003c261837d0ce21a842678cfc806b00d40218005015a01dc1748ce10a2204c4005807a815b00d41e782e9000a00d4056800b0772336203dc07b19c102b601a8c5c80f70e3c2f44035800a010c01a8077006e0afc001810b0dae1b2c5768cef064e343203bc1cf0996177c2a5882d0826145201ac03500f6287410f8037057e00ec03b80b6806b00dc03d8a1d043e00d4579800b06fa1a84056407b82e201ce01b80a280a3003c0058b0e806b00d40984043800a00040218cdb0086001462e8ce500a22874487821f0312336466f834b0342338a028c043006e2b8c62e800b04cd010e0218005000203ac0218005000200dc0e0804b80023182021c043143a243c10f8189006e012c040800b09b60854687868519e1012e6358c65159631a462f834b01a600aa021c131006e010c0258d0d15da002c342846a809704c42278aed0016000a021c82f000900d650e821f007602dc40282050d46139c636402197be33cc30b8cec800b001401a85a70042010c088880b043e04940e28183031207dc728838b10d2012c0288037021e0202028cd4506b6350a025c0211a0d010e01081990069008600280350b4e0084088880b024a071422a818300de0624021804b00a201cc1f983170b021b1c1078daf0eaa1a0405b40739a1e345453e85110f2609ca028cc6907e60cb436485dd18cd012e00280350b4e0084088880b024a071422a806f00860e0405f40438306062423580430c1e113c05b86790b061d52021cc7b18fa0cc463f4021806a169c01480210086003c028886d19c629c40258cde80a313643b58050808700d42d3846b00a23362010c0350b4e319c2888020806b00140218073006a073c50e890f141621cc120809b0312175c67b8d0919d6340c5f18d0706961034295403580e633dc6828005008604446848d03071e19342ee8a770daa00d44268be2806b37cc47f82d3052200d2039c0730086044403d8a1d10e6087c67f8be119d233e40648cfc80ff13dc2be407b80860444039800519f633fc67e8cf90a22177422086fb0e3a21cc0f58be1053610243978c2a80e701cc00280431be6044403d81cf143a243c439809b00fe346c6888beb0c9e33ca03fc5d7121e062450e821f080a15f43a3867100fe083c1588172817f00dc040407f8bae287410f81cf121e0abc22281f7010a0e2c03f40b38b52045a04dc54501361eba03fc4050afa261c3a7407b80860444039800500f6345c688807f01f22faa03fc1111be623fc1698291041e00d44b68a7e80f701cc03d807f001600dc17280f915d901fe01d80b705fe1054437407b90e6010a01ac247022222443f782a5030209d42b580d1028a01ec01a407398c2) (ReplayFast.packedGroup 6 0x2d2200ec0190262318400c803d007200746448c79159e12dc052401d802600e400c801d0232028a00ec2bf003900f600c8c630032319c4bc80b6805f102405b87250c0500961238054803b23e4714829b043e2eec00186fd0d9602244748c7e8033004c088802f0032007401e802516e22df420680af16ed00f600e84c8805f0074027402580022dca00ec0130222004c00c8873004a00f43fa801d10d6038200ec019004a00bc028840d072233cc007801d1a2101460178795004900be009802f007a00643fa8025022a103442483d901ea03944058241046a1b3c08b403d802600644398025000202dc01e8beb0aee01441ff83e907de2f7c5f2800f08f9014639186d30e9a21cc5f48be50e4a200a01ec03d081a33cc2e48d10807b04a41c88725129500be0098019004a00bc01e8051001e042a028c87317bd00f64398be6805f004c0888019005e0094679800f0216345a017c025003210341c887230da6191c017840d02e21e52017c00103b2103405a80130fea37cc29f80b7088604a42fd88b91166087c2b88209102a22da012c02500260064088802e804b004c00c806b00a200942b080011a0100960008025001e130c67c8cfd035200f2035c0510032003c00083c280bb00045f04051804a0062017c00119fd00960008ce8803300945ba8013022200946848051005e103400c800f0acd0146012805d002500be0128051005e009400c885108c100be012801300ba004c00c802500d633dc405821f001e341c6818593005e02dc3aa820f10ea022c53b406b804a21a42308018805f000c27d87290ea2214c47788fa804b00bc012804f809e004a017c0130222009400c801316fa1024405821f16ee0af45bd40258026044400c800f005e140c012801310e62faa017c0250032004c03e800f022200bc68f80c319fd00be505806b19fd009600c800f00ee004c00c8025005e03540128019001e027c064402f801e00bc3c18d00805f003c06181b31a3900960098873005e2f8401780130032026405b802510e61d54107880b043e003c230808d06da2fa40438be48133004c405821f10e60064007802508ca02364e185a317d22f941f988890f0e0af42c9874306fe0dec2018401056500be009802f00321024007880b043e180c05b829b0eaa083c007877f12be11740c482db038e060a044c40909f61c44250407d805e0064007801300fa33fc67d82490cda093c1068d01053602da03ec11100d712842618daf1b221b7468d402f8032004c03580d5003200bc5f385110776183c1b980b700722ab2035c00f073206cc68a4055899a242a028c01302223422027c873165d00666758b7100d2006403e800b000e013c1c8817500a2015409980391619015600988d5016e36fc48a8a8d00aa3002028c391080e02243bd80b700720142027c07d000e0064009804f10e60bec1c8806b06a636fc369845d08ca1d343cb80b680d7022c54640678722058c1c9845d024e04341628039022e0a1a027c07d0032004c027887308d604cc033404f80260064035807d011a02dc714829b0eaa37cc10f82350722058c391839308ba1b4c093810d0c8e0b140628039054a035c143819b009d0236235808880fb0064009887305f6159a03bc4fb1b0e0d4a035c40519e501764398be280af103407a401980ae017400c405587fe037c49c40198026044467b8cff00260064003803d1106015440c8879007204040c24055952e2a641dd86fb10e61df452c403d811629d200cc01301a2006445a8b7302e2206401c80b7077601dc37486fb0079006600980d1001622d400c847f173e206401c86b908ca0c6c5994019802622d406881d9103200e42d48df3086a02dc0a387ef00ee04a400c840912f2357a00cc87d116605ac0b68885112a015410c801900d6223a02ecceb0026015c02e81e7011605d403e408b9be6202c11a80b280bb004c088802f00ae004c675805d08d601f61dd80db01ba014202eccf3001611ac30780b71c5200e410f88d91562102427c8b0a80af017402b40698222004a017c013005e242c123854f0782022c3f4405d80ba004c4398ceb17be202c10f8a0b00061d446768cf30fc633c202ecce9002604446798cf119da33bc1be8068807b1cbc39984091abd00761a583348027004c62e8013003a2d22019cc5f02f600ca018c0d318d90076009803102f6007462f80338722047a018c0bd0246023400e8013026201f405e8913065e00f401985df105a0fd4209841f028614540d283ab02c2026401840338722244c098832f006602b402e40bd811a0074009807d04ba319405dc6cb0dae0552046c01318ca0074009808d18be048c1a58194811b023400e8013016e02fc05d8c870722119405e8dbf178604e464640bb803a004c05b80bf0176318c00e834b016e0e44232866b0da21b4c3728daf06e20c942fc40bf826231e41c8846502c636f46df8bbf07fe22bc63f40bb8176317a046c01d0026005404680bb81621a14643408d98f61594530407d8026317a038cc6d07ba318a02ecc6b18d2319430b8bba80432eec4268c6a8027008426480128043004c0078cd9003a01c4009805d001e01f401c80b700421264007817503ca33c2010c391001e0cbc0468033015a2f7c0108129105a177c1ff85b9141902b62838217039a02b405f408d88d6))) (q (q (ReplayFast.packedGroup 6 0x2eea015c02b0019014603c805102e2014c01181a680a3017c028802300e1017e03c805f15a232741c08253001a014465180cb032e0d541398b5d0d861b2c3898679194e255c6dc8c9b00aa32a2028c077001a05ec03381910026017c00e8acb18be01441c0835500aa09cc63586c300f631a203bc07918a101c603c817500fe094a02fc079004e01e402f8071193e000403b8ca080e301e402f8c51001a00241a68077194200dc0388ca716ba328c33c83910f12116c39383bc80ef0034004807680bf017c03fc01d001a0024011818d02a20f3a03ec037000501e643980050f3a00ba02cc87300b101de44c863c80b30164001406b8076000a028c3cf00a231740118c9b00b33a3c0174051879e000c0098023193500b609b80aa80570d3406c828a804304c4450400d80560034010802300263184000803700b20afc0678c5e805700340108023002604c40158a5f18ba0154033802318be0d2c0098c5d18d601a45dd8051046e037c6348095005a06246dc80370e4e18b45654069804631ac0338c5f012631a2015c00d007a00860068175004200040b8817b11060f640c7800f069602ec41d86130e4e0c4428588b111f90086428817502f6003c035400d80d2008401580750a26144400280030222003468c8d011a3e05ec50e890f1092087c0c483d90e0e33d2006c005000600dc03a8511011633ec6868091001a33ba015c51114f629cc4898005005629d407e8a78804314440108a7b005600c453a40218a2201d40028003006200bc01b803b19f6220c2ef83f50042073c28a854480eb00040024073805e000c4058455024901c605d8ca280d332740348ca1113201c42158ad080e332740348ca1006e00e46538c250d021bf4223801280d33274030c001193e328c03085c90025018601b8001193e3274651868f15a1013e009801d00e500f600e803d0046013c631813113ba0cbc0ad85270026018c2d183a30882361c6d7806918d6177c0bc8061043e089c6e8858917760ffc19c872f07c20e2c05b845d0a961ffc3338553039209f414f4061874635fc3a98061050501a6220869f074635fc11484dd080a368c70a8d9b1af2117c0a0807e80c306b46bc404f803a008c0098c5f014e047201ec5a300c2008c0fd803c803b07ec289806900460074030803d807a00a46348c5f002a19d200ec07100d2008c098801318c6141c00e8c6b07ea20b4027839f121900766348c6518be0d2c197801303f605dc114801d0cfa297c5dd803b006e037c31f407180e2023c034407180d20f5c01180130a2e18f401b82be80d3144c689817502f601a428985c91a0101a6050851318da07ec014806900d605d2036c00110a201ae33a884880d3008c007822c80cf008c632406198c2008c68040438086019c021806100d211846754069807e118467480e10049019e030859b0046003c67a8ce907ba00dc5b84061857e203a021c05f18ca31845658c5f057e010a02fc037002501562d488f11cf203ca028c29704860832027c04f13c9008607484e90041013e27084b90605010e1c0815e803b002400e89c8804b064c5b8400d801a0092020c381010100f60008198806b00040834033813a0982018c035000500be02180028057169c0014005800a000a012c6430175004e5a4802b002600bc630802518be145c018802914be002431e403198be009428b80a9006600c4632851118ce009428b8c5f18d200e405b82b50d0200243798a5f0e1a00f46358e7f0b3201d201ec5a91cf223c42148417054a12242468385012e04840304033814600e405b808318bd00c6636873518c200be0128003005e04f40018c51005e00c40198c5f18d2062c63540338262177c1c88c5f18d20fcc3ec8c5d05de0ffc3c08bba80630e44018802f004a04c40fd839118be02c40048c690a2e297c3ec82ef07fe2eec49e8dd108a609c40b2403198d207cc635402f804a01c2015cc63004b00046308c5f0066009401583910262177c000800318a20fd441686f10a2a0ffc21384cb177606dc3e1402b872204c42ef800118ba0fd408487f50de214546328bbb016e132c1a581290c3d009662f8025000600046288c6b072231941a5866b0d9a1b5c6c88613005638544648acb0312297c01c80b703a203fa012cc5f0066000c0008c5118d631743fa8c65016e0d2c335827b0d9a2eec3848c691b7206240c885cd14bd00861fc882a803b184c05d401398a2000e00c8b49003a006463180030032012a001c01918be0064009803d003201a40098025005e02d40988391016e008400186d112261b940458030805f1fd40bd879918d5000e1c8800312fe1b5c4268c8c804b0064631801d8026044400c8b49003231ac1eb801d0032004c012802f00f202da017c04f1c52087c14d8e7d0eaa37cc01e80670a0500961eb8019005e00940bd80cc804b0f5c0178019016e01040bd8c5f00a2244c012860f17810096012801280a300641eb802f02f623442d28c608083006405b802f01e2234405a840902521dfc1f086f50dee18bc700865b018e030442780f7043e088c1568c610292061c0db86bf00da0e2c0208dd70f42017c26f82b9117500be00e8019002600bc04588731776317c4898e29043e0a6c044402f8026007400c808b10e62eec00a802e809f05ec099403d90e62eea00ec01d0032) (ReplayFast.packedGroup 5 0xc088879d0062002c66d4003800600bc6f980150886022c0064015805e000c4058015038a073c0924015805e202c11a87f110e637cc0148003016e018c2d180010306026c039812506c2076c18681f503f207dc01b80190102052c01a8015010a11b474b83a9040e0ecc278839d0a4a378c1b482d100361ee400e8653002e011c07787c4802f20e4409883d0fd61ecc05c8017025d007602680490f4e1edc3df87c10f6a055c13482ab0a0210da00dc2d10d82006c40f87bb10ca211443084b30a5e039a00dc113008a1eb43ef87c902761f6a00cc4bf13be021200ac14b006a02142368e97040e18544758867008a1f82006cdf3121e073c50e809b0bae17842ef800d00b2000c01a890f039e11b42da80370ac614ec0fa81f9040e1492006c00d0002329c00a8cc714de01b466140158002005400c801b197229a40d48cc480370074389801b197a03ec533401b803a1d240368a6b0036382c36f40198002297462a806d18a50036006806f0011002e025800119d20004035800b006e0062005c00b0002327c015807519d100ae000803d00ba07ec02a80390a59002e0fd804f005600cc0058ad0806701dc015c05d044e07ec019802b007a34740208011016e33c4316803915dd017e1f7805e80bb2f7c0fd805d0062019203ac00100d7001c5734065804e013e0198c508017002c004404185120152019c04f18b900a60208029006501060118041007a3172014c177008200c40144033807200cc0044029807201ac03a804100520194004406b80d6327a020c0390fea01040118acb0a2e0afc3c78c5e80831fd40028c9d00f200e402040798fea001401c8ca7193a00140198755041e0a6c03c845d0b86171c65083f30fca369203cc005006632843c38c9c80ef00dc0388b5c800f001c0534071800e0382036c007023501a6003858a80cf001c12d405f800e0f9202bc007131501560038e5e80a7001c21e4051800e0792021c0070abd00b600384408057001c3bb4027800e1182010c0070085007600383a2802b001c2194011800e0eea006c023002500262cd8007802a14440068011000e0024000888319f633e467e8ce9000631841aa8a1d039e065c10f85630342155c2658cfe80130014003c015000e327c0008ca1194e327400680090ce900560068015001200aa00ac02700a200340ba846b0062282c6798cf118be2f7c02b8cec800f00740298021002a008c006800702ea0f3c1a6802d0b3e2142029c01500460034003817500da220a010c0150046014443540158026007400a802100a605ec62e8c6100aa01a200ac001001a00446318517002a18f462f405380a2)) (q (ReplayFast.packedGroup 3 0xa4655802d1b5e0c24412871f1cc2122c25783b508761aec3768e990011001e0008ca1016e119464e88990085000e65080018006000403e800701010006001800100c1000e0058001193a0444679800319ea00546778ced0bb233c402b8593043e016c10483ff041e017c1f44015802a002c0008c9d022233cc02c8ced101633c45ef8593043e1034034400180020082005c00b002b0004006cc61004e33a2005c031009e002c66c800f01fa337a005c003004e002c24c805119e1002e038803b16e1000e0018c5f000e002a001c00300ce002a001c00300463272005c00b0046000c64e80270017047400940038002) (ReplayFast.packedGroup 2 0x40028003002600ec01b8c1d057e2b2c1c08052800300040018c62800b317c001c003057e0022001c00100060044675800f06f9000e00080050006008c003802719e9001e013803f005a36bc01283dd1cc21c7c48c800c8007001c00189e7003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25709 : (runProg 6 (evenMask 217) (s25709,get4 s25709 0) p25709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h57 h66 h67 h73 h74 h85 h101 h114 h115 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2554 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have u54 := (R u118 Z2734 118)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s25709 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4978,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1278 u9 9) u57 57),(R (R Z6465 u21 21) u85 85),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2192,(R Z7360 u98 98),Z2192,Z2192⟩,Z3318⟩,⟨⟨(R u69 Z342 69),Z5211,(R u69 Z342 69),(R u69 Z342 69)⟩,⟨Z1472,(R (R Z6828 u21 21) u85 85),Z1472,Z1472⟩,⟨Z2348,(R (R Z7530 u82 82) u98 98),Z2348,Z2348⟩,Z3503⟩,⟨⟨(R u69 Z652 69),Z5565,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨(R u96 Z1643 96),Z6990,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2645,(R (R Z7659 u21 21) u85 85),Z2645,Z2645⟩,Z3724⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5866,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u37 Z1931 37),Z7119,(R u37 Z1931 37),(R u37 Z1931 37)⟩,Z3032,Z4249⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5065,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1362,Z6532,Z1362,Z1362⟩,⟨Z2228,(R Z7404 u82 82),Z2228,Z2228⟩,Z3351⟩,⟨⟨Z404,Z5263,Z404,Z404⟩,⟨(R Z1516 u85 85),Z6883,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2386 112),(R (R Z7571 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3560⟩,⟨⟨(R u74 Z715 74),Z5692,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1723,Z7032,Z1723,Z1723⟩,⟨(R u118 (R u114 Z2778 114) 118),(R Z7690 u98 98),(R u118 (R u114 Z2778 114) 118),(R u118 (R u114 Z2778 114) 118)⟩,Z3793⟩,⟨⟨(R (R Z1038 u82 82) u116 116),(R (R Z6054 u21 21) u85 85),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z2020,(R Z7152 u116 116),Z2020,Z2020⟩,(R (R Z3104 u116 116) u122 122),Z4713⟩⟩,⟨⟨⟨Z258,Z5101,Z258,Z258⟩,⟨Z1397,Z6735,Z1397,Z1397⟩,⟨(R u48 Z2255 48),(R Z7446 u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3422⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5304,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),(R (R Z6934 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2432 112),(R (R Z7594 u98 98) u122 122),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3632⟩,⟨⟨Z761,Z5750,Z761,Z761⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7070 u21 21) u85 85),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2833,Z7732,Z2833,Z2833⟩,Z3847⟩,⟨⟨(R Z1172 u21 21),(R (R Z6245 u21 21) u85 85),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u48 Z2048 48),(R Z7311 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3155 u117 117),Z4765⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5159,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1425 32),(R (R Z6796 u82 82) u98 98),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u37 Z2310 37),(R (R (R Z7503 u21 21) u82 82) u85 85),(R u37 Z2310 37),(R u37 Z2310 37)⟩,Z3449⟩,⟨⟨(R u74 Z594 74),Z5414,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1600 96),Z6970,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2473 112),(R (R Z7639 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3661⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5815,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z7097 u98 98),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2962,(R Z7794 u122 122),Z2962,Z2962⟩,Z3873⟩,⟨⟨(R u32 Z1209 32),(R (R Z6380 u82 82) u116 116),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7334 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3251,Z4875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5028,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z6470 u21 21) u85 85) u116 116),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2205,Z7369,Z2205,Z2205⟩,Z3322⟩,⟨⟨Z354,Z5224,Z354,Z354⟩,⟨Z1485,(R (R Z6842 u98 98) u116 116),Z1485,Z1485⟩,⟨(R u48 Z2352 48),(R Z7548 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3527⟩,⟨⟨Z660,Z5581,Z660,Z660⟩,⟨(R u96 Z1647 96),(R (R Z6995 u98 98) u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7671 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3759⟩,⟨⟨Z989,Z5872,Z989,Z989⟩,⟨(R (R Z1972 u98 98) u101 101),Z7126,(R (R Z1972 u98 98) u101 101),(R (R Z1972 u98 98) u101 101)⟩,(R (R Z3047 u115 115) u121 121),Z4405⟩⟩,⟨⟨⟨Z186,Z5070,Z186,Z186⟩,⟨Z1375,(R (R Z6664 u116 116) u122 122),Z1375,Z1375⟩,⟨Z2232,(R (R (R Z7424 u21 21) u85 85) u98 98),Z2232,Z2232⟩,Z3372⟩,⟨⟨(R u74 Z504 74),Z5267,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1520 32),Z6899,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2403 48),(R (R Z7576 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3578⟩,⟨⟨Z735,Z5712,Z735,Z735⟩,⟨(R (R Z1735 u33 33) u50 50),Z7036,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2789,(R Z7695 u98 98),Z2789,Z2789⟩,Z3800⟩,⟨⟨Z1095,Z6108,Z1095,Z1095⟩,⟨(R Z2024 u101 101),(R (R Z7160 u116 116) u122 122),(R Z2024 u101 101),(R Z2024 u101 101)⟩,Z3109,Z4734⟩⟩,⟨⟨⟨Z263,Z5127,Z263,Z263⟩,⟨Z1401,Z6739,Z1401,Z1401⟩,⟨(R u112 Z2269 112),(R Z7455 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3428⟩,⟨⟨Z548,Z5312,Z548,Z548⟩,⟨(R u96 Z1561 96),(R Z6946 u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2436 112),Z7616,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3639⟩,⟨⟨Z772,Z5767,Z772,Z772⟩,⟨Z1820,(R (R (R Z7083 u21 21) u82 82) u85 85),Z1820,Z1820⟩,⟨(R Z2838 u115 115),(R (R Z7755 u98 98) u116 116),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3852⟩,⟨⟨Z1184,Z6288,Z1184,Z1184⟩,⟨(R u112 Z2064 112),(R Z7319 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3164,Z4775⟩⟩,⟨⟨⟨Z310,Z5167,Z310,Z310⟩,⟨(R u32 Z1432 32),Z6809,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u37 Z2315 37),(R (R (R (R Z7509 u21 21) u82 82) u85 85) u122 122),(R u37 Z2315 37),(R u37 Z2315 37)⟩,Z3455⟩,⟨⟨(R u74 Z606 74),Z5459,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1604 96),(R (R Z6975 u21 21) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2477 112),(R (R (R Z7643 u21 21) u85 85) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3668⟩,⟨⟨Z894,Z5832,Z894,Z894⟩,⟨(R u37 Z1873 37),Z7103,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7838 u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3877⟩,⟨⟨(R u32 Z1219 32),(R (R Z6404 u21 21) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z7340 u21 21) u85 85) u122 122),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3261,Z4904⟩⟩⟩,⟨⟨⟨⟨Z141,Z5057,Z141,Z141⟩,⟨Z1309,(R (R (R Z6482 u21 21) u85 85) u122 122),Z1309,Z1309⟩,⟨Z2217,(R Z7387 u116 116),Z2217,Z2217⟩,Z3327⟩,⟨⟨Z378,Z5230,Z378,Z378⟩,⟨Z1499,(R Z6850 u116 116),Z1499,Z1499⟩,⟨(R u48 Z2362 48),(R Z7562 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3534⟩,⟨⟨Z679,Z5597,Z679,Z679⟩,⟨(R u96 Z1651 96),Z7002,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u49 (R u37 Z2693 37) 49),(R (R (R Z7676 u21 21) u85 85) u116 116),(R u49 (R u37 Z2693 37) 49),(R u49 (R u37 Z2693 37) 49)⟩,Z3763⟩,⟨⟨Z999,(R (R Z5981 u21 21) u85 85),Z999,Z999⟩,⟨(R u37 Z1990 37),(R Z7133 u98 98),(R u37 Z1990 37),(R u37 Z1990 37)⟩,Z3052,Z4537⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5083,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1381,Z6718,Z1381,Z1381⟩,⟨Z2237,(R (R Z7430 u21 21) u85 85),Z2237,Z2237⟩,Z3385⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5284,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1531 32),(R Z6922 u98 98),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2407 48),Z7584,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3613⟩,⟨⟨Z739,Z5730,Z739,Z739⟩,⟨Z1770,Z7057,Z1770,Z1770⟩,⟨Z2797,(R Z7719 u116 116),Z2797,Z2797⟩,Z3825⟩,⟨⟨(R u118 Z1137 118),(R (R Z6124 u21 21) u85 85),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z2029 u101 101),Z7169,(R Z2029 u101 101),(R Z2029 u101 101)⟩,(R Z3130 u57 57),Z4751⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5139,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1406,(R Z6745 u122 122),Z1406,Z1406⟩,⟨(R u112 Z2279 112),(R (R (R Z7489 u21 21) u82 82) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3436⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5368,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1576 32),(R (R Z6959 u21 21) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2458 48),(R Z7627 u122 122),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3645⟩,⟨⟨Z777,Z5782,Z777,Z777⟩,⟨Z1830,(R Z7088 u82 82),Z1830,Z1830⟩,⟨Z2865,(R (R Z7766 u98 98) u122 122),Z2865,Z2865⟩,Z3857⟩,⟨⟨(R Z1195 u85 85),Z6324,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2073 112),Z7325,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u118 Z3192 118),Z4802⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5184,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1446 96),(R (R Z6818 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2331,(R Z7518 u82 82),Z2331,Z2331⟩,Z3488⟩,⟨⟨Z622,Z5514,Z622,Z622⟩,⟨(R u96 Z1608 96),(R (R Z6980 u21 21) u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2481 112),(R (R (R (R Z7649 u21 21) u85 85) u98 98) u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3680⟩,⟨⟨(R Z906 u50 50),Z5840,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),(R (R (R Z7108 u21 21) u85 85) u98 98),(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨Z3006,(R Z7850 u122 122),Z3006,Z3006⟩,Z3881⟩,⟨⟨(R u96 Z1235 96),(R (R Z6449 u21 21) u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2138,(R Z7347 u116 116),Z2138,Z2138⟩,(R u48 (R u32 Z3280 32) 48),Z4918⟩⟩⟩,⟨⟨⟨⟨Z160,Z5061,Z160,Z160⟩,⟨(R u74 Z1336 74),(R (R Z6489 u21 21) u85 85),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2224,(R Z7396 u122 122),Z2224,Z2224⟩,Z3335⟩,⟨⟨Z392,Z5253,Z392,Z392⟩,⟨Z1508,Z6855,Z1508,Z1508⟩,⟨(R u112 Z2376 112),(R Z7566 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3553⟩,⟨⟨(R u74 Z702 74),Z5652,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1655 96),(R Z7016 u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u118 Z2774 118),(R (R Z7684 u21 21) u85 85),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3769⟩,⟨⟨Z1010,(R Z6046 u82 82),Z1010,Z1010⟩,⟨Z2002,(R Z7139 u116 116),Z2002,Z2002⟩,(R (R Z3099 u116 116) u122 122),Z4633⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z5096,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨Z1390,Z6727,Z1390,Z1390⟩,⟨Z2241,(R Z7434 u98 98),Z2241,Z2241⟩,Z3394⟩,⟨⟨Z519,Z5291,Z519,Z519⟩,⟨(R u32 Z1535 32),Z6928,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2428 112),(R Z7588 u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3617⟩,⟨⟨Z744,Z5745,Z744,Z744⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7064,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R Z2813 u51 51),(R Z7727 u122 122),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3830⟩,⟨⟨Z1154,(R Z6158 u122 122),Z1154,Z1154⟩,⟨(R u48 Z2039 48),(R Z7297 u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3141,Z4758⟩⟩,⟨⟨⟨(R u69 Z282 69),Z5145,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨(R u32 Z1418 32),Z6770,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2286 112),(R (R Z7495 u82 82) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3443⟩,⟨⟨(R Z588 u10 10),Z5389,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1580 32),Z6964,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2466 48),(R (R (R Z7633 u21 21) u85 85) u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3653⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5788,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1851,(R Z7093 u82 82),Z1851,Z1851⟩,⟨(R u118 Z2882 118),(R (R Z7784 u116 116) u122 122),(R u118 Z2882 118),(R u118 Z2882 118)⟩,Z3869⟩,⟨⟨(R Z1200 u85 85),(R (R (R Z6353 u21 21) u82 82) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2084,Z7330,Z2084,Z2084⟩,Z3222,Z4848⟩⟩,⟨⟨⟨(R u69 Z330 69),Z5192,(R u69 Z330 69),(R u69 Z330 69)⟩,⟨(R u96 Z1456 96),(R (R (R Z6823 u21 21) u85 85) u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2343 u101 101),(R (R Z7524 u82 82) u98 98),(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z3496⟩,⟨⟨(R Z642 u5 5),Z5543,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u32 Z1632 32),Z6985,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2485 112),(R (R (R Z7654 u21 21) u85 85) u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3703⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5859,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1924,(R (R Z7114 u21 21) u85 85),Z1924,Z1924⟩,(R (R Z3021 u51 51) u57 57),Z4121⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z6454 u21 21) u85 85) u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2166 74),(R Z7355 u98 98),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u112 (R u96 Z3306 96) 112),Z4930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z5001,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R (R Z1279 u9 9) u57 57),(R (R Z6467 u21 21) u85 85),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2201,(R Z7361 u98 98),Z2201,Z2201⟩,Z3319⟩,⟨⟨Z346,Z5213,Z346,Z346⟩,⟨Z1476,(R Z6829 u98 98),Z1476,Z1476⟩,⟨(R u48 Z2349 48),(R Z7535 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3505⟩,⟨⟨(R u69 Z653 69),Z5569,(R u69 Z653 69),(R u69 Z653 69)⟩,⟨(R u96 Z1644 96),Z6991,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2646,(R (R (R Z7667 u21 21) u85 85) u116 116),Z2646,Z2646⟩,Z3733⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5867,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1950 u54 54),Z7121,(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z3035,Z4309⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5067,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1370,(R Z6566 u98 98),Z1370,Z1370⟩,⟨Z2229,(R Z7410 u82 82),Z2229,Z2229⟩,Z3352⟩,⟨⟨(R u74 Z497 74),Z5264,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1517 u85 85),(R (R Z6889 u21 21) u85 85),(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2387 112),(R (R (R Z7572 u21 21) u85 85) u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3561⟩,⟨⟨(R u74 Z716 74),Z5704,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1727,Z7033,Z1727,Z1727⟩,⟨(R u118 Z2780 118),(R (R Z7691 u98 98) u116 116),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3794⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z6057,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z2021,Z7154,Z2021,Z2021⟩,Z3105,Z4717⟩⟩,⟨⟨⟨Z259,Z5104,Z259,Z259⟩,⟨Z1398,(R (R Z6736 u21 21) u85 85),Z1398,Z1398⟩,⟨(R u48 Z2259 48),(R (R Z7447 u98 98) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3424⟩,⟨⟨(R Z535 u9 9),Z5305,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1556 96),Z6937,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2433 112),(R Z7595 u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3633⟩,⟨⟨Z763,Z5751,Z763,Z763⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z7073,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7748 u98 98) u116 116),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3848⟩,⟨⟨(R Z1174 u21 21),(R (R Z6247 u21 21) u85 85),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u48 Z2050 48),(R (R Z7314 u82 82) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3156 u117 117) u121 121),Z4767⟩⟩,⟨⟨⟨Z300,Z5160,Z300,Z300⟩,⟨(R u32 Z1426 32),(R (R Z6806 u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u37 Z2312 37),(R (R (R Z7505 u21 21) u82 82) u85 85),(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3451⟩,⟨⟨(R u74 Z595 74),Z5416,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1601 96),(R (R Z6971 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2474 112),(R (R (R Z7640 u21 21) u85 85) u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3663⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5816,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1868 u98 98) u116 116),Z7098,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2965,Z7796,Z2965,Z2965⟩,Z3874⟩,⟨⟨(R u32 Z1212 32),(R (R Z6401 u21 21) u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2110,(R (R Z7336 u21 21) u85 85),Z2110,Z2110⟩,Z3252,Z4882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5039,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z6472 u21 21) u85 85) u116 116),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2208,(R Z7384 u116 116),Z2208,Z2208⟩,Z3323⟩,⟨⟨Z357,Z5227,Z357,Z357⟩,⟨(R Z1487 u21 21),(R Z6844 u98 98),(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2359 48),(R Z7551 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3528⟩,⟨⟨(R u69 Z664 69),Z5583,(R u69 Z664 69),(R u69 Z664 69)⟩,⟨(R u96 Z1648 96),(R (R Z6998 u98 98) u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7672 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3760⟩,⟨⟨Z991,Z5879,Z991,Z991⟩,⟨Z1977,(R Z7128 u98 98),Z1977,Z1977⟩,(R (R Z3049 u115 115) u121 121),Z4409⟩⟩,⟨⟨⟨Z187,Z5071,Z187,Z187⟩,⟨Z1376,(R Z6668 u116 116),Z1376,Z1376⟩,⟨Z2233,(R (R Z7425 u21 21) u85 85),Z2233,Z2233⟩,Z3375⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5272,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1521 32),Z6919,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2404 48),(R (R Z7577 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3589⟩,⟨⟨Z736,Z5720,Z736,Z736⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7054 u82 82),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2791,(R Z7696 u98 98),Z2791,Z2791⟩,Z3820⟩,⟨⟨Z1112,(R Z6114 u82 82),Z1112,Z1112⟩,⟨(R Z2025 u101 101),(R Z7161 u116 116),(R Z2025 u101 101),(R Z2025 u101 101)⟩,Z3115,Z4738⟩⟩,⟨⟨⟨Z264,Z5133,Z264,Z264⟩,⟨Z1402,Z6741,Z1402,Z1402⟩,⟨(R u112 Z2273 112),(R Z7458 u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3430⟩,⟨⟨Z557,Z5337,Z557,Z557⟩,⟨(R u32 Z1573 32),(R (R (R Z6947 u21 21) u82 82) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2437 112),(R Z7619 u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3641⟩,⟨⟨Z773,Z5771,Z773,Z773⟩,⟨Z1821,(R Z7084 u82 82),Z1821,Z1821⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R (R Z7756 u98 98) u116 116) u122 122),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3854⟩,⟨⟨Z1191,(R (R Z6301 u21 21) u85 85),Z1191,Z1191⟩,⟨(R u112 Z2065 112),(R (R Z7320 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3181,Z4777⟩⟩,⟨⟨⟨Z320,Z5173,Z320,Z320⟩,⟨(R u96 Z1440 96),(R Z6812 u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2318,(R (R (R Z7510 u21 21) u82 82) u85 85),Z2318,Z2318⟩,Z3456⟩,⟨⟨Z616,Z5480,Z616,Z616⟩,⟨(R u96 Z1605 96),(R (R (R Z6976 u21 21) u85 85) u116 116),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2478 112),(R (R (R Z7645 u21 21) u85 85) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3670⟩,⟨⟨Z895,Z5834,Z895,Z895⟩,⟨(R u37 Z1874 37),(R Z7104 u122 122),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7841 u116 116) u122 122),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3878⟩,⟨⟨(R u32 Z1221 32),(R Z6428 u116 116),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z7341 u21 21) u85 85),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3262,Z4906⟩⟩⟩,⟨⟨⟨⟨Z152,Z5058,Z152,Z152⟩,⟨Z1312,(R (R (R Z6484 u21 21) u85 85) u122 122),Z1312,Z1312⟩,⟨Z2218,(R Z7392 u122 122),Z2218,Z2218⟩,Z3328⟩,⟨⟨Z379,Z5234,Z379,Z379⟩,⟨Z1502,Z6852,Z1502,Z1502⟩,⟨(R u48 Z2363 48),(R Z7563 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3536⟩,⟨⟨Z680,Z5603,Z680,Z680⟩,⟨(R u96 Z1652 96),(R Z7003 u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u49 (R u37 Z2698 37) 49),(R (R (R Z7677 u21 21) u85 85) u116 116),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,Z3764⟩,⟨⟨Z1002,(R (R Z5982 u21 21) u85 85),Z1002,Z1002⟩,⟨(R u37 Z1992 37),(R (R Z7134 u98 98) u122 122),(R u37 Z1992 37),(R u37 Z1992 37)⟩,Z3054,Z4541⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5091,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1385,(R (R Z6719 u21 21) u85 85),Z1385,Z1385⟩,⟨Z2238,(R (R (R Z7431 u21 21) u85 85) u122 122),Z2238,Z2238⟩,Z3388⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5286,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1532 32),Z6923,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2408 48),(R Z7585 u122 122),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3614⟩,⟨⟨Z740,Z5731,Z740,Z740⟩,⟨(R (R Z1787 u3 3) u33 33),Z7059,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2801,(R (R Z7720 u116 116) u122 122),Z2801,Z2801⟩,Z3827⟩,⟨⟨(R u118 Z1141 118),Z6126,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2030,(R Z7170 u122 122),Z2030,Z2030⟩,(R Z3131 u57 57),Z4753⟩⟩,⟨⟨⟨(R u69 Z275 69),Z5140,(R u69 Z275 69),(R u69 Z275 69)⟩,⟨Z1408,Z6746,Z1408,Z1408⟩,⟨(R u112 Z2280 112),(R (R Z7491 u82 82) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3437⟩,⟨⟨(R Z563 u67 67),Z5371,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1577 32),Z6960,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2461 48),Z7628,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3647⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5785,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1832,(R (R Z7089 u82 82) u116 116),Z1832,Z1832⟩,⟨(R Z2866 u54 54),(R Z7768 u98 98),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3861⟩,⟨⟨(R Z1196 u85 85),(R Z6328 u116 116),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2074 112),(R Z7326 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u118 Z3193 118),Z4803⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5185,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1450 96),(R (R (R Z6819 u21 21) u85 85) u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2333,(R (R Z7519 u82 82) u122 122),Z2333,Z2333⟩,Z3489⟩,⟨⟨Z628,Z5518,Z628,Z628⟩,⟨(R u32 Z1627 32),(R (R Z6981 u21 21) u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2482 112),(R (R (R Z7650 u21 21) u85 85) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3697⟩,⟨⟨(R Z907 u50 50),Z5849,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u37 (R (R Z1894 u5 5) u33 33) 37),(R (R Z7109 u21 21) u85 85),(R u37 (R (R Z1894 u5 5) u33 33) 37),(R u37 (R (R Z1894 u5 5) u33 33) 37)⟩,⟨Z3009,Z7851,Z3009,Z3009⟩,Z3884⟩,⟨⟨(R u96 Z1236 96),(R (R Z6450 u21 21) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2144,(R Z7350 u122 122),Z2144,Z2144⟩,(R u48 (R u32 Z3283 32) 48),Z4919⟩⟩⟩,⟨⟨⟨⟨Z161,Z5062,Z161,Z161⟩,⟨(R u74 Z1339 74),(R (R Z6492 u21 21) u85 85),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2225,Z7397,Z2225,Z2225⟩,Z3337⟩,⟨⟨Z395,Z5258,Z395,Z395⟩,⟨Z1511,(R Z6870 u116 116),Z1511,Z1511⟩,⟨(R u112 Z2377 112),(R (R Z7567 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3555⟩,⟨⟨(R u74 Z703 74),Z5658,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1656 96),(R Z7019 u122 122),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u118 Z2775 118),(R (R (R Z7685 u21 21) u85 85) u122 122),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3771⟩,⟨⟨Z1021,Z6049,Z1021,Z1021⟩,⟨Z2009,Z7141,Z2009,Z2009⟩,(R (R Z3100 u116 116) u122 122),Z4637⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z5097,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨Z1394,(R Z6728 u122 122),Z1394,Z1394⟩,⟨(R u48 Z2243 48),Z7435,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3395⟩,⟨⟨Z522,Z5293,Z522,Z522⟩,⟨(R u96 Z1546 96),(R Z6929 u122 122),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2429 112),(R Z7590 u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3618⟩,⟨⟨Z747,Z5746,Z747,Z747⟩,⟨Z1796,(R Z7065 u122 122),Z1796,Z1796⟩,⟨Z2821,Z7729,Z2821,Z2821⟩,Z3831⟩,⟨⟨Z1165,(R Z6160 u122 122),Z1165,Z1165⟩,⟨(R u48 Z2044 48),(R (R (R Z7308 u21 21) u82 82) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3147,Z4759⟩⟩,⟨⟨⟨(R u69 Z283 69),Z5146,(R u69 Z283 69),(R u69 Z283 69)⟩,⟨(R u32 Z1419 32),(R Z6783 u98 98),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2287 112),(R Z7500 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3445⟩,⟨⟨Z590,Z5410,Z590,Z590⟩,⟨(R u32 Z1581 32),Z6967,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2468 48),(R (R Z7634 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3654⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5801,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1853,(R Z7094 u82 82),Z1853,Z1853⟩,⟨(R Z2891 u116 116),(R Z7785 u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z3870⟩,⟨⟨Z1201,(R (R (R Z6354 u21 21) u82 82) u85 85),Z1201,Z1201⟩,⟨(R (R Z2105 u9 9) u33 33),Z7331,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3234,Z4850⟩⟩,⟨⟨⟨Z334,Z5197,Z334,Z334⟩,⟨(R u96 Z1457 96),(R (R Z6825 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2345 u101 101),(R (R (R Z7525 u82 82) u98 98) u116 116),(R Z2345 u101 101),(R Z2345 u101 101)⟩,Z3498⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5547,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1633 32),(R Z6986 u116 116),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2487 112),(R (R Z7656 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3704⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5862,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u37 Z1925 37),(R (R (R Z7115 u21 21) u85 85) u122 122),(R u37 Z1925 37),(R u37 Z1925 37)⟩,(R (R Z3023 u51 51) u57 57),Z4221⟩,⟨⟨Z1254,(R (R (R Z6456 u21 21) u85 85) u98 98),Z1254,Z1254⟩,⟨(R u74 Z2169 74),(R (R Z7356 u98 98) u116 116),(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R u112 (R u96 Z3309 96) 112),Z4932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5007,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1280 u9 9) u57 57),(R (R Z6468 u21 21) u85 85),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2203,(R Z7364 u116 116),Z2203,Z2203⟩,Z3320⟩,⟨⟨(R Z351 u67 67),Z5216,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1478,Z6830,Z1478,Z1478⟩,⟨(R u48 Z2350 48),(R Z7538 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3506⟩,⟨⟨(R u69 Z658 69),Z5579,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨(R u96 Z1645 96),(R Z6992 u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2648,(R (R Z7669 u21 21) u85 85),Z2648,Z2648⟩,Z3756⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5870,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u118 Z1966 118),(R Z7122 u116 116),(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z3044,Z4357⟩⟩,⟨⟨⟨Z184,Z5068,Z184,Z184⟩,⟨Z1371,(R Z6580 u116 116),Z1371,Z1371⟩,⟨Z2230,(R (R Z7411 u21 21) u85 85),Z2230,Z2230⟩,Z3357⟩,⟨⟨(R u74 Z498 74),Z5265,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1518 u85 85),Z6890,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2390 112),(R (R Z7574 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3572⟩,⟨⟨Z721,Z5706,Z721,Z721⟩,⟨Z1730,(R Z7034 u122 122),Z1730,Z1730⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7693 u98 98),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3797⟩,⟨⟨(R Z1040 u116 116),Z6059,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2022,Z7156,Z2022,Z2022⟩,Z3107,Z4725⟩⟩,⟨⟨⟨Z261,Z5106,Z261,Z261⟩,⟨Z1399,Z6737,Z1399,Z1399⟩,⟨(R u48 Z2260 48),(R Z7452 u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3425⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5306,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),(R Z6943 u122 122),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2434 112),(R Z7599 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3635⟩,⟨⟨Z768,Z5760,Z768,Z768⟩,⟨Z1818,Z7080,Z1818,Z1818⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7752 u98 98),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3849⟩,⟨⟨Z1180,(R (R Z6248 u21 21) u85 85),Z1180,Z1180⟩,⟨(R u112 Z2058 112),(R Z7316 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3157 u117 117) u121 121),Z4769⟩⟩,⟨⟨⟨Z308,Z5161,Z308,Z308⟩,⟨(R u32 Z1430 32),Z6807,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u37 Z2313 37),(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3452⟩,⟨⟨Z600,Z5417,Z600,Z600⟩,⟨(R u96 Z1602 96),(R (R (R Z6972 u21 21) u85 85) u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2475 112),(R (R Z7641 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3665⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5830,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1869 u116 116),Z7100,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7830 u122 122),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3875⟩,⟨⟨(R u32 Z1215 32),(R (R Z6402 u21 21) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R (R Z7337 u21 21) u85 85) u116 116),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3259,Z4900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5053,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R Z6480 u21 21) u85 85),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2209,(R (R Z7385 u116 116) u122 122),Z2209,Z2209⟩,Z3325⟩,⟨⟨Z375,Z5228,Z375,Z375⟩,⟨(R Z1490 u21 21),(R Z6846 u98 98),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2360 48),(R (R Z7555 u82 82) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3531⟩,⟨⟨(R Z667 u73 73),Z5585,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1649 96),(R Z6999 u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7674 u21 21) u85 85) u116 116),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3761⟩,⟨⟨Z992,(R Z5930 u116 116),Z992,Z992⟩,⟨(R u37 Z1981 37),(R Z7130 u98 98),(R u37 Z1981 37),(R u37 Z1981 37)⟩,(R Z3050 u115 115),Z4417⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5072,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1378,Z6715,Z1378,Z1378⟩,⟨Z2235,(R (R Z7427 u21 21) u85 85),Z2235,Z2235⟩,Z3378⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5274,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1522 32),(R (R Z6920 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2405 48),(R Z7578 u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3594⟩,⟨⟨Z737,Z5724,Z737,Z737⟩,⟨(R (R Z1737 u33 33) u50 50),Z7055,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2795,(R Z7702 u122 122),Z2795,Z2795⟩,Z3821⟩,⟨⟨(R (R Z1117 u21 21) u54 54),Z6120,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R Z2026 u101 101),(R Z7162 u116 116),(R Z2026 u101 101),(R Z2026 u101 101)⟩,Z3121,Z4742⟩⟩,⟨⟨⟨Z267,Z5137,Z267,Z267⟩,⟨Z1403,(R Z6742 u116 116),Z1403,Z1403⟩,⟨(R u112 Z2274 112),Z7460,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3433⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5353,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1574 32),(R (R Z6949 u82 82) u98 98),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2456 48),(R (R Z7620 u116 116) u122 122),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3642⟩,⟨⟨Z774,Z5780,Z774,Z774⟩,⟨Z1822,(R (R Z7085 u82 82) u98 98),Z1822,Z1822⟩,⟨Z2840,(R (R Z7757 u98 98) u116 116),Z2840,Z2840⟩,Z3855⟩,⟨⟨Z1192,(R (R Z6302 u21 21) u85 85),Z1192,Z1192⟩,⟨(R u112 Z2067 112),Z7321,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3182 u54 54),Z4778⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5178,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1444 96),(R Z6815 u122 122),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2327,(R (R (R Z7511 u21 21) u82 82) u85 85),Z2327,Z2327⟩,Z3460⟩,⟨⟨Z618,Z5505,Z618,Z618⟩,⟨(R u96 Z1606 96),(R (R Z6978 u21 21) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2479 112),(R (R (R (R Z7646 u21 21) u85 85) u98 98) u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3672⟩,⟨⟨Z897,Z5836,Z897,Z897⟩,⟨(R u37 Z1879 37),Z7105,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2999,(R Z7842 u116 116),Z2999,Z2999⟩,Z3879⟩,⟨⟨(R u96 Z1229 96),(R Z6440 u122 122),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z7342 u21 21) u85 85),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3264,Z4910⟩⟩⟩,⟨⟨⟨⟨Z158,Z5059,Z158,Z158⟩,⟨Z1316,(R (R Z6485 u21 21) u85 85),Z1316,Z1316⟩,⟨Z2219,Z7394,Z2219,Z2219⟩,Z3331⟩,⟨⟨Z385,Z5241,Z385,Z385⟩,⟨Z1504,(R Z6853 u122 122),Z1504,Z1504⟩,⟨(R u48 Z2364 48),(R (R Z7564 u82 82) u122 122),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3540⟩,⟨⟨(R Z694 u10 10),Z5624,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1653 96),(R Z7006 u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u118 (R u114 Z2771 114) 118),(R (R (R Z7682 u21 21) u85 85) u122 122),(R u118 (R u114 Z2771 114) 118),(R u118 (R u114 Z2771 114) 118)⟩,Z3765⟩,⟨⟨Z1004,(R (R Z5983 u21 21) u85 85),Z1004,Z1004⟩,⟨(R u37 Z1993 37),(R Z7135 u98 98),(R u37 Z1993 37),(R u37 Z1993 37)⟩,Z3055,Z4577⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5092,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1388,Z6720,Z1388,Z1388⟩,⟨Z2239,(R (R Z7432 u21 21) u85 85),Z2239,Z2239⟩,Z3392⟩,⟨⟨Z512,Z5287,Z512,Z512⟩,⟨(R u32 Z1533 32),Z6925,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2410 48),Z7586,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3615⟩,⟨⟨Z741,Z5743,Z741,Z741⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7061,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2807,(R Z7721 u116 116),Z2807,Z2807⟩,Z3828⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z6148 u116 116),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2032 48),(R Z7171 u122 122),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3134,Z4754⟩⟩,⟨⟨⟨(R u69 Z276 69),Z5143,(R u69 Z276 69),(R u69 Z276 69)⟩,⟨Z1409,Z6766,Z1409,Z1409⟩,⟨(R u112 Z2281 112),(R Z7492 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3439⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5372,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1578 32),(R Z6961 u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2462 48),(R Z7631 u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3649⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5786,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1834,(R Z7091 u82 82),Z1834,Z1834⟩,⟨(R u118 Z2869 118),Z7781,(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z3866⟩,⟨⟨(R Z1197 u85 85),(R Z6340 u122 122),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2076 112),Z7328,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3207 u122 122),Z4812⟩⟩,⟨⟨⟨(R u69 Z328 69),Z5186,(R u69 Z328 69),(R u69 Z328 69)⟩,⟨(R u96 Z1451 96),(R (R Z6820 u21 21) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2340,(R Z7520 u82 82),Z2340,Z2340⟩,Z3493⟩,⟨⟨Z634,Z5520,Z634,Z634⟩,⟨(R u32 Z1628 32),(R Z6982 u98 98),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2483 112),(R (R (R Z7651 u21 21) u85 85) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3699⟩,⟨⟨(R Z908 u50 50),Z5851,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u37 (R (R Z1896 u5 5) u33 33) 37),(R (R Z7111 u21 21) u85 85),(R u37 (R (R Z1896 u5 5) u33 33) 37),(R u37 (R (R Z1896 u5 5) u33 33) 37)⟩,Z3018,Z3886⟩,⟨⟨(R u96 Z1238 96),(R (R Z6452 u21 21) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2150,Z7351,Z2150,Z2150⟩,(R u48 (R u32 Z3284 32) 48),Z4924⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z5063,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R (R Z1355 u82 82) u122 122),Z6508,(R (R Z1355 u82 82) u122 122),(R (R Z1355 u82 82) u122 122)⟩,⟨Z2226,(R (R (R Z7399 u21 21) u82 82) u85 85),Z2226,Z2226⟩,Z3339⟩,⟨⟨Z398,Z5259,Z398,Z398⟩,⟨(R Z1513 u85 85),(R (R Z6871 u116 116) u122 122),(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2378 112),(R (R (R Z7568 u21 21) u85 85) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3557⟩,⟨⟨(R u74 Z704 74),Z5671,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1657 96),Z7020,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u118 Z2776 118),(R (R (R Z7686 u21 21) u85 85) u122 122),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3773⟩,⟨⟨Z1023,Z6051,Z1023,Z1023⟩,⟨Z2010,(R Z7142 u122 122),Z2010,Z2010⟩,(R Z3101 u122 122),Z4645⟩⟩,⟨⟨⟨(R (R (R u69 Z244 69) u85 85) u101 101),Z5099,(R (R (R u69 Z244 69) u85 85) u101 101),(R (R (R u69 Z244 69) u85 85) u101 101)⟩,⟨Z1395,Z6729,Z1395,Z1395⟩,⟨(R u48 Z2249 48),(R Z7438 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3397⟩,⟨⟨Z531,Z5298,Z531,Z531⟩,⟨(R u96 Z1547 96),Z6930,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2430 112),(R (R Z7591 u98 98) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3619⟩,⟨⟨Z748,Z5748,Z748,Z748⟩,⟨(R (R Z1812 u97 97) u115 115),Z7066,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2822,(R Z7730 u122 122),Z2822,Z2822⟩,Z3832⟩,⟨⟨Z1167,Z6162,Z1167,Z1167⟩,⟨(R u48 Z2045 48),(R Z7309 u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3152 u117 117) u121 121),Z4763⟩⟩,⟨⟨⟨Z288,Z5147,Z288,Z288⟩,⟨(R u32 Z1420 32),(R Z6793 u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2295,(R (R (R Z7501 u21 21) u82 82) u85 85),Z2295,Z2295⟩,Z3446⟩,⟨⟨(R Z591 u10 10),Z5411,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1582 32),(R Z6968 u122 122),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2471 48),(R (R Z7636 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3656⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5810,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z7095 u21 21) u85 85),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2958,(R Z7791 u122 122),Z2958,Z2958⟩,Z3871⟩,⟨⟨(R u32 Z1203 32),(R (R (R Z6355 u21 21) u82 82) u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7332 u21 21) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3235,Z4854⟩⟩,⟨⟨⟨Z336,Z5202,Z336,Z336⟩,⟨(R u96 Z1458 96),(R (R (R Z6826 u21 21) u85 85) u122 122),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2346 u101 101),(R (R (R Z7528 u82 82) u98 98) u122 122),(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3500⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5550,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1636 32),Z6988,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u49 Z2501 49),(R (R (R Z7657 u21 21) u85 85) u122 122),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3706⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5864,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u37 Z1928 37),(R (R Z7116 u21 21) u85 85),(R u37 Z1928 37),(R u37 Z1928 37)⟩,(R (R Z3025 u51 51) u57 57),Z4237⟩,⟨⟨Z1255,(R (R Z6457 u21 21) u85 85),Z1255,Z1255⟩,⟨(R (R Z2183 u98 98) u122 122),(R Z7358 u98 98),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,(R u112 (R u96 Z3310 96) 112),Z4934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z5018,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1281,(R (R (R Z6469 u21 21) u85 85) u116 116),Z1281,Z1281⟩,⟨Z2204,Z7366,Z2204,Z2204⟩,Z3321⟩,⟨⟨Z353,Z5217,Z353,Z353⟩,⟨Z1482,(R Z6833 u116 116),Z1482,Z1482⟩,⟨(R u48 Z2351 48),(R (R Z7546 u82 82) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3509⟩,⟨⟨(R u69 Z659 69),Z5580,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R u96 Z1646 96),(R Z6994 u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z7670 u21 21) u85 85) u122 122),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3758⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5871,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u118 Z1970 118),Z7124,(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R (R Z3046 u115 115) u121 121),Z4389⟩⟩,⟨⟨⟨Z185,Z5069,Z185,Z185⟩,⟨Z1374,Z6600,Z1374,Z1374⟩,⟨Z2231,(R (R Z7423 u21 21) u85 85),Z2231,Z2231⟩,Z3359⟩,⟨⟨(R u74 Z501 74),Z5266,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1519,(R Z6898 u122 122),Z1519,Z1519⟩,⟨(R u48 Z2402 48),(R (R (R Z7575 u21 21) u85 85) u122 122),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3574⟩,⟨⟨Z724,Z5707,Z724,Z724⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7035 u122 122),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2787,(R (R Z7694 u98 98) u122 122),Z2787,Z2787⟩,Z3799⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z6106,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z2023,(R Z7159 u116 116),Z2023,Z2023⟩,Z3108,Z4733⟩⟩,⟨⟨⟨Z262,Z5110,Z262,Z262⟩,⟨Z1400,(R Z6738 u98 98),Z1400,Z1400⟩,⟨(R u48 Z2261 48),Z7454,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3427⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5309,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),Z6944,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2435 112),Z7603,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3637⟩,⟨⟨Z771,Z5764,Z771,Z771⟩,⟨Z1819,(R Z7082 u82 82),Z1819,Z1819⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7753 u98 98),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3850⟩,⟨⟨Z1181,(R Z6272 u116 116),Z1181,Z1181⟩,⟨(R u112 Z2061 112),(R Z7318 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3158,Z4773⟩⟩,⟨⟨⟨Z309,Z5164,Z309,Z309⟩,⟨(R u32 Z1431 32),(R Z6808 u98 98),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2314,(R (R (R Z7508 u21 21) u82 82) u85 85),Z2314,Z2314⟩,Z3454⟩,⟨⟨(R u74 Z605 74),Z5455,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1603 96),(R (R Z6973 u21 21) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2476 112),(R (R Z7642 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3666⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5831,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1870 u98 98) u116 116),(R Z7101 u116 116),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7837 u116 116) u122 122),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3876⟩,⟨⟨(R u32 Z1218 32),(R (R Z6403 u21 21) u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7339 u21 21) u85 85),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3260,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5056,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1307,(R (R (R Z6481 u21 21) u85 85) u122 122),Z1307,Z1307⟩,⟨Z2214,(R Z7386 u116 116),Z2214,Z2214⟩,Z3326⟩,⟨⟨Z377,Z5229,Z377,Z377⟩,⟨Z1498,(R Z6847 u98 98),Z1498,Z1498⟩,⟨(R u48 Z2361 48),(R (R Z7556 u82 82) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3533⟩,⟨⟨Z671,Z5586,Z671,Z671⟩,⟨(R u96 Z1650 96),(R Z7000 u98 98),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u49 Z2692 49),(R (R (R (R Z7675 u21 21) u85 85) u116 116) u122 122),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3762⟩,⟨⟨Z993,(R Z5942 u122 122),Z993,Z993⟩,⟨(R u37 Z1989 37),(R (R Z7131 u98 98) u116 116),(R u37 Z1989 37),(R u37 Z1989 37)⟩,(R (R Z3051 u115 115) u121 121),Z4457⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5077,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1380,(R Z6717 u82 82),Z1380,Z1380⟩,⟨Z2236,(R (R (R Z7428 u21 21) u85 85) u116 116),Z2236,Z2236⟩,Z3384⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5280,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1523 32),Z6921,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2406 48),(R Z7582 u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3595⟩,⟨⟨Z738,Z5727,Z738,Z738⟩,⟨Z1765,(R (R Z7056 u21 21) u85 85),Z1765,Z1765⟩,⟨Z2796,(R Z7712 u116 116),Z2796,Z2796⟩,Z3823⟩,⟨⟨(R (R Z1119 u21 21) u54 54),(R (R Z6121 u21 21) u85 85),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R Z2027 u101 101),(R Z7167 u122 122),(R Z2027 u101 101),(R Z2027 u101 101)⟩,(R Z3127 u57 57),Z4744⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5138,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1404,Z6744,Z1404,Z1404⟩,⟨(R u112 Z2275 112),(R (R Z7476 u116 116) u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3434⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5362,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1575 32),(R Z6952 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2457 48),(R Z7621 u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3644⟩,⟨⟨Z775,Z5781,Z775,Z775⟩,⟨Z1828,(R Z7086 u82 82),Z1828,Z1828⟩,⟨(R Z2864 u54 54),(R (R Z7763 u98 98) u122 122),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3856⟩,⟨⟨Z1193,(R (R Z6304 u21 21) u85 85),Z1193,Z1193⟩,⟨(R u112 Z2071 112),(R Z7322 u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3184 u54 54),Z4779⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5183,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1445 96),Z6816,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2328,(R (R Z7512 u82 82) u98 98),Z2328,Z2328⟩,Z3465⟩,⟨⟨Z621,Z5508,Z621,Z621⟩,⟨(R u96 Z1607 96),(R (R (R Z6979 u21 21) u85 85) u122 122),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2480 112),(R (R (R Z7648 u21 21) u85 85) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3675⟩,⟨⟨(R Z905 u50 50),Z5837,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u37 Z1885 37),(R (R Z7107 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z3005,(R Z7849 u122 122),Z3005,Z3005⟩,Z3880⟩,⟨⟨(R u96 Z1232 96),Z6448,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2136,Z7346,Z2136,Z2136⟩,(R u48 (R u32 Z3274 32) 48),Z4916⟩⟩⟩,⟨⟨⟨⟨Z159,Z5060,Z159,Z159⟩,⟨Z1325,(R (R Z6488 u21 21) u85 85),Z1325,Z1325⟩,⟨Z2223,(R Z7395 u122 122),Z2223,Z2223⟩,Z3333⟩,⟨⟨Z391,Z5247,Z391,Z391⟩,⟨Z1505,Z6854,Z1505,Z1505⟩,⟨(R u112 Z2375 112),(R (R Z7565 u82 82) u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3542⟩,⟨⟨(R Z697 u10 10),Z5649,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1654 96),Z7007,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u118 (R u114 Z2773 114) 118),(R (R Z7683 u21 21) u85 85),(R u118 (R u114 Z2773 114) 118),(R u118 (R u114 Z2773 114) 118)⟩,Z3767⟩,⟨⟨Z1005,(R Z6008 u116 116),Z1005,Z1005⟩,⟨Z1996,Z7138,Z1996,Z1996⟩,Z3056,Z4585⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z5093,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨Z1389,(R Z6721 u98 98),Z1389,Z1389⟩,⟨Z2240,(R (R Z7433 u21 21) u85 85),Z2240,Z2240⟩,Z3393⟩,⟨⟨Z518,Z5289,Z518,Z518⟩,⟨(R u32 Z1534 32),(R Z6926 u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2411 48),Z7587,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3616⟩,⟨⟨Z742,Z5744,Z742,Z742⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7062 u116 116),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R Z2810 u51 51),(R Z7722 u116 116),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3829⟩,⟨⟨Z1148,Z6156,Z1148,Z1148⟩,⟨(R u48 Z2038 48),(R (R Z7295 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3135,Z4757⟩⟩,⟨⟨⟨(R u69 Z281 69),Z5144,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨Z1411,(R (R Z6767 u21 21) u85 85),Z1411,Z1411⟩,⟨(R u112 Z2285 112),(R Z7494 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3441⟩,⟨⟨Z565,Z5374,Z565,Z565⟩,⟨(R u32 Z1579 32),Z6962,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2465 48),Z7632,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3651⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5787,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1843,(R (R Z7092 u82 82) u122 122),Z1843,Z1843⟩,⟨(R u118 Z2870 118),(R Z7783 u116 116),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3868⟩,⟨⟨(R Z1198 u85 85),Z6344,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2083,(R Z7329 u122 122),Z2083,Z2083⟩,Z3211,Z4825⟩⟩,⟨⟨⟨(R u69 Z329 69),Z5189,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨(R u96 Z1452 96),(R (R Z6822 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2342 u101 101),(R Z7521 u82 82),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3495⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5537,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1629 32),Z6983,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2484 112),(R (R Z7653 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3701⟩,⟨⟨Z936,Z5852,Z936,Z936⟩,⟨(R u37 (R (R Z1897 u5 5) u33 33) 37),(R (R (R Z7112 u21 21) u85 85) u116 116),(R u37 (R (R Z1897 u5 5) u33 33) 37),(R u37 (R (R Z1897 u5 5) u33 33) 37)⟩,(R (R Z3020 u51 51) u57 57),Z4033⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z6453 u21 21) u85 85) u98 98),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2162 u10 10),Z7352,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u112 (R u96 Z3300 96) 112),Z4926⟩⟩⟩,⟨⟨⟨⟨(R Z163 u3 3),Z5064,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1360,(R Z6512 u116 116),Z1360,Z1360⟩,⟨Z2227,(R (R Z7401 u82 82) u98 98),Z2227,Z2227⟩,Z3341⟩,⟨⟨Z403,Z5260,Z403,Z403⟩,⟨(R Z1514 u85 85),(R Z6872 u116 116),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2385 112),(R (R Z7569 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3559⟩,⟨⟨(R u74 Z714 74),Z5690,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1658 96),(R Z7031 u122 122),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u118 (R u114 Z2777 114) 118),(R (R Z7687 u21 21) u85 85),(R u118 (R u114 Z2777 114) 118),(R u118 (R u114 Z2777 114) 118)⟩,Z3774⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R (R Z6053 u21 21) u85 85),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z2013,Z7143,Z2013,Z2013⟩,(R Z3103 u116 116),Z4681⟩⟩,⟨⟨⟨Z247,Z5100,Z247,Z247⟩,⟨Z1396,Z6732,Z1396,Z1396⟩,⟨(R u48 Z2253 48),(R Z7444 u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3399⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5303,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z6931,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2431 112),(R Z7593 u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3620⟩,⟨⟨Z749,Z5749,Z749,Z749⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z7067,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2823,(R Z7731 u122 122),Z2823,Z2823⟩,Z3842⟩,⟨⟨(R Z1170 u21 21),Z6164,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u48 Z2047 48),(R (R Z7310 u82 82) u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3153 u117 117) u121 121),Z4764⟩⟩,⟨⟨⟨Z289,Z5152,Z289,Z289⟩,⟨(R u32 Z1424 32),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u37 Z2306 37),(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),(R u37 Z2306 37),(R u37 Z2306 37)⟩,Z3447⟩,⟨⟨(R u74 Z593 74),Z5412,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1599 96),Z6969,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2472 112),(R (R (R Z7637 u21 21) u85 85) u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3658⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5813,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1866 u98 98),Z7096,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2959,Z7792,Z2959,Z2959⟩,Z3872⟩,⟨⟨(R u32 Z1206 32),(R (R (R Z6356 u21 21) u82 82) u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z7333 u21 21) u85 85) u98 98),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3248,Z4870⟩⟩,⟨⟨⟨(R u69 Z341 69),Z5203,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨Z1466,(R (R Z6827 u21 21) u85 85),Z1466,Z1466⟩,⟨(R Z2347 u101 101),(R (R Z7529 u82 82) u98 98),(R Z2347 u101 101),(R Z2347 u101 101)⟩,Z3501⟩,⟨⟨(R u69 Z646 69),Z5563,(R u69 Z646 69),(R u69 Z646 69)⟩,⟨(R u32 Z1642 32),(R Z6989 u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7658 u21 21) u85 85),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3713⟩,⟨⟨Z967,Z5865,Z967,Z967⟩,⟨(R u37 Z1929 37),(R (R Z7117 u21 21) u85 85),(R u37 Z1929 37),(R u37 Z1929 37)⟩,Z3031,Z4241⟩,⟨⟨(R Z1275 u9 9),(R (R Z6460 u21 21) u85 85),(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2189,(R (R Z7359 u98 98) u122 122),Z2189,Z2189⟩,Z3317,Z4935⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25709 ok25709)
