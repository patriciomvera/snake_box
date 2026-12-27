import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32870 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 82473304604694) (lf 57349)) (node (lf 101166882300070) (lf 1080977171206242382) (lf 13288128562) (lf 101166882300070)) (node (lf 59928551710733) (lf 837756397881344030) (lf 59928551710733) (lf 59928551710733)) (node (lf 16174932143) (lf 1062938032812687382) (lf 16174932143) (lf 16174932143))) (node (node (lf 5033385995) (lf 734173610880778264) (lf 1062958373643583558) (lf 5033385995)) (node (lf 134153036538004) (lf 954842291611795472) (lf 9224281871739832057924) (lf 134153036538004)) (node (lf 14027432081) (lf 6715425585324827770924) (lf 14027432081) (lf 14027432081)) (node (lf 136905775554745) (lf 747678911131074568) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 97316511015049) (lf 89620801568798) (lf 891795196571336726) (lf 97316511015049)) (node (lf 4094074909) (lf 7822338305145354944536) (lf 4094074909) (lf 4094074909)) (node (lf 16711885013) (lf 6863008549512073887796) (lf 16711885013) (lf 16711885013)) (node (lf 1056881) (lf 9224479997138087886856) (lf 1056881) (lf 1056881))) (node (node (lf 3959644171) (lf 918833290969448500) (lf 13556596772) (lf 3959644171)) (node (lf 9445588753034933305504) (lf 7822239228152575868956) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777825) (lf 954865381355978810) (lf 1777825) (lf 1777825)) (node (lf 3195187) (lf 909808498119360526) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 91269397528612) (lf 4630585349)) (node (lf 1433647) (lf 1135039058432458864) (lf 115462009143366) (lf 1433647)) (node (lf 130306155323533) (lf 6715389554328785485864) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577896691) (lf 91266444738593) (lf 16577896691) (lf 16577896691))) (node (node (lf 81000833945388945089052676) (lf 918841536568459288) (lf 137448886583400) (lf 81000833945388945089052676)) (node (lf 135802102669463) (lf 711652309779857432) (lf 8707809069770579001418) (lf 135802102669463)) (node (lf 12544200349672429731908) (lf 9371765739143089799212) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204713140411) (lf 9076473698983914684424) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 117110136316053) (lf 927833893154439208) (lf 9224480004834669281302) (lf 117110136316053)) (node (lf 1564735) (lf 9298239960631389061144) (lf 1564735) (lf 1564735)) (node (lf 12765696389844770045978) (lf 9371846808334429126708) (lf 12765696389844770045978) (lf 12765696389844770045978)) (node (lf 3514795) (lf 945832893064888332) (lf 3514795) (lf 3514795))) (node (node (lf 34636696870927) (lf 918834390481076278) (lf 1062957271447273508) (lf 34636696870927)) (node (lf 8412670170696942895236) (lf 9298059818845317169180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134156258156740) (lf 954875276960628812) (lf 134156258156740) (lf 134156258156740)) (node (lf 3440961) (lf 882783596853886990) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764852231) (lf 3441023) (lf 945847191145693222) (lf 4764852231)) (node (lf 7583703085) (lf 7379400270195359711248) (lf 137453047332946) (lf 7583703085)) (node (lf 114912858300615) (lf 819747496929968168) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664576213) (lf 16778535034) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7527046286980775231620) (lf 810737553593761820) (lf 945838390623109142) (lf 7527046286980775231620)) (node (lf 3825639449) (lf 9297933715856727310360) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206549) (lf 918828887755554860) (lf 134705007206549) (lf 134705007206549)) (node (lf 114852675792886373586534460) (lf 91268592222216) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10256777031044749778950) (lf 837764099630121004) (lf 409626) (lf 10256777031044749778950)) (node (lf 12819292319) (lf 6641584557038233780252) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 7379535399074901999670) (lf 14832738461) (lf 14832738461)) (node (lf 3375385) (lf 9395650572) (lf 3375385) (lf 3375385))) (node (node (lf 270353) (lf 102265520832570) (lf 137447141605412) (lf 270353)) (node (lf 57729259986953) (lf 9298239962830412316700) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846266603) (lf 9372081013107238862932) (lf 16846266603) (lf 16846266603)) (node (lf 3457353) (lf 115458251046926) (lf 3457353) (lf 3457353)))) (node (node (node (lf 110512261111941) (lf 900827137522073616) (lf 107762072191026) (lf 110512261111941)) (node (lf 168228903354419) (lf 9150359758868735950864) (lf 945864778902454322) (lf 168228903354419)) (node (lf 5436465229) (lf 9371864816135868874792) (lf 5436465229) (lf 5436465229)) (node (lf 69826975031351) (lf 666609719791681544) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 113811198697611) (lf 1134996726765027356) (lf 115458787917846) (lf 113811198697611)) (node (lf 34638576115739) (lf 7822239225953552613400) (lf 34638576115739) (lf 34638576115739)) (node (lf 103367511432038939215151174) (lf 7822230230848925761582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093889002893577470046) (lf 135249057988616) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 84122774184073) (lf 819750800632234030) (lf 909835981346619418) (lf 84122774184073)) (node (lf 401441) (lf 6641611578635998052380) (lf 401441) (lf 401441)) (node (lf 17114587295) (lf 9371873831031705026614) (lf 17114587295) (lf 17114587295)) (node (lf 3473695) (lf 9224254819355742208012) (lf 3473695) (lf 3473695))) (node (node (lf 95668787273890) (lf 1135017070347386952) (lf 1062940778772709414) (lf 95668787273890)) (node (lf 972888033719779464) (lf 7822230222052832739358) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104396091597) (lf 9933168666) (lf 139104396091597) (lf 139104396091597)) (node (lf 3424597) (lf 8707754993589701623822) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 945838395052670998) (lf 1204357)) (node (lf 101166882300040) (lf 1080980469741125716) (lf 15838576690) (lf 101166882300040)) (node (lf 100344827939109294114947140) (lf 9371783745845017919518) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139654084772046) (lf 2105370) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 111060205011083) (lf 774708756306296856) (lf 111060607369290) (lf 111060205011083)) (node (lf 65425170161715) (lf 5829873772398985314328) (lf 9224317900536851087428) (lf 65425170161715)) (node (lf 1728595) (lf 7600869300864496861228) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284664) (lf 81372988112904) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 114910844559497) (lf 878296496611885096) (lf 909809595080851478) (lf 114910844559497)) (node (lf 8389107741) (lf 7822347312344609701912) (lf 8389107741) (lf 8389107741)) (node (lf 16711884953) (lf 819754093999734836) (lf 16711884953) (lf 16711884953)) (node (lf 2105585) (lf 81373255991308) (lf 2105585) (lf 2105585))) (node (node (lf 85837127663781805736280076) (lf 954870335466537012) (lf 16375513124) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 7527109337371195686940) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 1144016568389910586) (lf 1990885) (lf 1990885)) (node (lf 3326259) (lf 1125981280233537550) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 111060607123492) (lf 9463472261)) (node (lf 105015105872015) (lf 5756068777307456864272) (lf 135253218738246) (lf 105015105872015)) (node (lf 130306960629901) (lf 9371720700947792756776) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577880275) (lf 17248600134) (lf 16577880275) (lf 16577880275))) (node (node (lf 112709673787531) (lf 89620398915608) (lf 82465788215318) (lf 112709673787531)) (node (lf 135801968320663) (lf 6715371531134182948888) (lf 9224434997425697816650) (lf 135801968320663)) (node (lf 119311307530389) (lf 837764094462738476) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144052860663447738) (lf 74770146344968) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 7822122132367603810436) (lf 107213658701864) (lf 6979616794) (lf 7822122132367603810436)) (node (lf 8523341883) (lf 6420178592157042720796) (lf 8523341883) (lf 8523341883)) (node (lf 1024093) (lf 9298077846437966217268) (lf 1024093) (lf 1024093)) (node (lf 3260681) (lf 747674506507878412) (lf 3260681) (lf 3260681))) (node (node (lf 86441664369572614550765582) (lf 1080963977066709046) (lf 1062958370958917668) (lf 86441664369572614550765582)) (node (lf 5302198343) (lf 918820091662532636) (lf 5302198343) (lf 5302198343)) (node (lf 974919) (lf 1144026463994560588) (lf 974919) (lf 974919)) (node (lf 3547567) (lf 1107963581577854990) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13745036271623) (lf 878285499884830736) (lf 1107976777731325990) (lf 13745036271623)) (node (lf 11879702701) (lf 6862900443329807499280) (lf 16778215528) (lf 11879702701)) (node (lf 14027448463) (lf 7600896320263237877800) (lf 14027448463) (lf 14027448463)) (node (lf 136905641074869) (lf 945863682545041476) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 43432789811215) (lf 878304192388087836) (lf 91269531746326) (lf 43432789811215)) (node (lf 8120639513) (lf 7822203197156533583896) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834406036) (lf 9371873825534146887724) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139105067180253) (lf 7453232278088559411208) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 100615985488019) (lf 918841537910636588) (lf 14093533210) (lf 100615985488019)) (node (lf 17114325151) (lf 7600815248872875294748) (lf 17114325151) (lf 17114325151)) (node (lf 778327) (lf 7527172402059630149686) (lf 778327) (lf 778327)) (node (lf 3490073) (lf 115458116829196) (lf 3490073) (lf 3490073))) (node (node (lf 1319057) (lf 1135014320964337722) (lf 11140481062) (lf 1319057)) (node (lf 99135164195684672269221896) (lf 6420241643651337650206) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846250187) (lf 74769206878216) (lf 16846250187) (lf 16846250187)) (node (lf 3244363) (lf 135249460641806) (lf 3244363) (lf 3244363)))) (node (node (node (lf 110512261243017) (lf 954852740864573456) (lf 129752305074226) (lf 110512261243017)) (node (lf 31339638579237) (lf 7379508356586416799760) (lf 1062960569982206002) (lf 31339638579237)) (node (lf 5436448841) (lf 954855485751328808) (lf 5436448841) (lf 5436448841)) (node (lf 140204310421687) (lf 7231754255613330292744) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 927837190414786698) (lf 756694358199435294) (lf 135249997512726) (lf 927837190414786698)) (node (lf 11585104751533025091610) (lf 7527109335172172431384) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1777753) (lf 7822257252446690033710) (lf 1777753) (lf 1777753)) (node (lf 14093889002893308837950) (lf 74773770420232) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 101715094446217) (lf 918841538044854318) (lf 1098989367538040858) (lf 101715094446217)) (node (lf 1564857) (lf 6715425576528734748700) (lf 1564857) (lf 1564857)) (node (lf 761889) (lf 1135007169977696310) (lf 761889) (lf 761889)) (node (lf 3195173) (lf 9002920912068589207564) (lf 3195173) (lf 3195173))) (node (node (lf 31338833174565) (lf 954875282128011340) (lf 9002902911963730853926) (lf 31338833174565)) (node (lf 5302231115) (lf 7379517371482252951582) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590573) (lf 107762072690756) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424599) (lf 909805197034340366) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335435) (lf 3539313) (lf 9932406810) (lf 1335435)) (node (lf 11068532865974057410572) (lf 1144030866671910996) (lf 111063828348996) (lf 11068532865974057410572)) (node (lf 114912724082829) (lf 8855337962174994251806) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577380161132188991568) (lf 91268122460196) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 15944059559941) (lf 878300893584719896) (lf 1126010967450140746) (lf 15944059559941)) (node (lf 65425170161703) (lf 7526974227183351070744) (lf 9224281872839343685702) (lf 65425170161703)) (node (lf 116562394103954) (lf 9150395803058917769260) (lf 116562394103954) (lf 116562394103954)) (node (lf 2056315) (lf 675614713312362504) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 819747502097350696) (lf 945838392099880982) (lf 10134659219)) (node (lf 16980091067) (lf 9371873814539030609944) (lf 16980091067) (lf 16980091067)) (node (lf 8255152155) (lf 7527109350565335220276) (lf 8255152155) (lf 8255152155)) (node (lf 3260675) (lf 1098959682335047692) (lf 3260675) (lf 3260675))) (node (node (lf 121508719730837) (lf 1116991674574110772) (lf 108856349179940) (lf 121508719730837)) (node (lf 1459212463857270853) (lf 8855274910680699322396) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1925315) (lf 954873077937373256) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 9529671694) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 134150351650852) (lf 13221601413)) (node (lf 855780697969049742) (lf 7822104113566684741648) (lf 129755928952906) (lf 855780697969049742)) (node (lf 8707854109071898132620) (lf 7527082322370501181480) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727597867061) (lf 17248698450) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112710479126669) (lf 1144003925751349272) (lf 82470351618070) (lf 112710479126669)) (node (lf 1107986675685179542) (lf 9371702677753190219800) (lf 1062964968028962898) (lf 1107986675685179542)) (node (lf 134704470319301) (lf 7822320301741961707564) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727732084845) (lf 9127100424) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7822230220957885309060) (lf 1144006675268616232) (lf 11140382746) (lf 7822230220957885309060)) (node (lf 4228243487) (lf 7600770212876601507868) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 9298086853637220974644) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 909804095509135372) (lf 3211535) (lf 3211535))) (node (node (lf 999887088878010510) (lf 1144014371850010678) (lf 1062960569982205988) (lf 999887088878010510)) (node (lf 13423403202) (lf 9371873816738053865500) (lf 13423403202) (lf 13423403202)) (node (lf 7584161865) (lf 9371900865823608832078) (lf 7584161865) (lf 7584161865)) (node (lf 3260741) (lf 7453232281387094294542) (lf 3260741) (lf 3260741)))) (node (node (node (lf 40134926016521) (lf 878294295977984016) (lf 13288767558) (lf 40134926016521)) (node (lf 11879686313) (lf 7600815242275805528080) (lf 135256305746036) (lf 11879686313)) (node (lf 14966972619) (lf 7822320299542938452008) (lf 14966972619) (lf 14966972619)) (node (lf 9150688575524852891828) (lf 945864778902454305) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 81605370651179753903570950) (lf 918841536836894748) (lf 747680008495218710) (lf 81605370651179753903570950)) (node (lf 16711622839) (lf 6862999526919656341528) (lf 16711622839) (lf 16711622839)) (node (lf 65426915254355) (lf 1080958476085805100) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664395965) (lf 9076545756577952743432) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 100066162573463) (lf 94568939438124) (lf 16509747226) (lf 100066162573463)) (node (lf 516129) (lf 9371702679952213475356) (lf 516129) (lf 516129)) (node (lf 6376054863) (lf 9371846809433940754486) (lf 6376054863) (lf 6376054863)) (node (lf 3375389) (lf 135249326424076) (lf 3375389) (lf 3375389))) (node (node (lf 1315079681179164676) (lf 927851485340483656) (lf 115459861659686) (lf 1315079681179164676)) (node (lf 110514274869385) (lf 9297933719155262193694) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722466349) (lf 74773770280968) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359055) (lf 945833992576712718) (lf 3359055) (lf 3359055)))) (node (node (node (lf 900812294652502148) (lf 1080953530431176720) (lf 909834886801080388) (lf 900812294652502148)) (node (lf 93091568025198314593337380) (lf 7527109330774125920272) (lf 1126015363751493682) (lf 93091568025198314593337380)) (node (lf 5436416017) (lf 1134999473396301864) (lf 5436416017) (lf 5436416017)) (node (lf 139654554599606) (lf 9224002615577585745928) (lf 139654554599606) (lf 139654554599606))) (node (node (lf 26939175837705) (lf 878300893987373086) (lf 945838390623223830) (lf 26939175837705)) (node (lf 16778756283) (lf 9371783742546483036184) (lf 16778756283) (lf 16778756283)) (node (lf 5973401625) (lf 8855337970971087274030) (lf 5973401625) (lf 5973401625)) (node (lf 17114816735) (lf 7748524298456525225992) (lf 17114816735) (lf 17114816735))) (node (node (lf 7969822190145161576584) (lf 1135002774548742190) (lf 11140382756) (lf 7969822190145161576584)) (node (lf 1548473) (lf 7600869292068403839004) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 900822185827434554) (lf 1827037) (lf 1827037)) (node (lf 3424553) (lf 9076861010750892507148) (lf 3424553) (lf 3424553))) (node (node (lf 57727649128485) (lf 1080976071694614604) (lf 9002920926362240368678) (lf 57727649128485)) (node (lf 8634004080183119200394) (lf 8855256897381701435422) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855504637150434525356) (lf 10805739624) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3391835) (lf 945833994053369870) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 873787397950750852) (lf 3252619) (lf 111060607123482) (lf 873787397950750852)) (node (lf 103365905588364) (lf 138551552344150) (lf 134153572876356) (lf 103365905588364)) (node (lf 130306960629963) (lf 9371900839435329765406) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175177937) (lf 115454224138273) (lf 16175177937) (lf 16175177937))) (node (node (lf 42333143932933) (lf 878304192119652376) (lf 1126015365496651858) (lf 42333143932933)) (node (lf 93696104730989123407855638) (lf 6641539518842936737816) (lf 9224317901636362715206) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 7527091331768779194412) (lf 1744981) (lf 1744981)) (node (lf 8523833403) (lf 7231799291609604079624) (lf 8523833403) (lf 8523833403))) (node (node (lf 99516339626131) (lf 900812295390167080) (lf 1125982378402840598) (lf 99516339626131)) (node (lf 12684992669) (lf 9371900836136794882072) (lf 12684992669) (lf 12684992669)) (node (lf 5570650139) (lf 9371783757939645825076) (lf 5570650139) (lf 5570650139)) (node (lf 3350935) (lf 76968230076428) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615890572) (lf 1144021519816441908) (lf 134148203626532) (lf 8117414157133615890572)) (node (lf 117111747322053) (lf 7600959364060951412764) (lf 117111747322053) (lf 117111747322053)) (node (lf 1089999767986520226) (lf 1080973869248593992) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3522875) (lf 78072305106958) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 91269397626918) (lf 2617319431)) (node (lf 3288719377) (lf 6198808649475800924176) (lf 14093713490) (lf 3288719377)) (node (lf 43435743043599) (lf 6863008542915004121128) (lf 43435743043599) (lf 43435743043599)) (node (lf 1675405039931916340) (lf 16375513121) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 6346382602072256233604) (lf 756694358065217564) (lf 82466727821334) (lf 6346382602072256233604)) (node (lf 3825655849) (lf 7527046284777389129752) (lf 9224471044914414518380) (lf 3825655849)) (node (lf 119311307415701) (lf 9298059827641410191404) (lf 119311307415701) (lf 119311307415701)) (node (lf 114852675792889672658419804) (lf 909801896485879816) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 47832447000599) (lf 810742501865848876) (lf 945847186716147738) (lf 47832447000599)) (node (lf 12819325103) (lf 9150296715071022415900) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 9371900851529957670964) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 91268860657676) (lf 3490065) (lf 3490065))) (node (node (lf 1318945) (lf 918836589504331834) (lf 1062964968028782628) (lf 1318945)) (node (lf 48933166964805) (lf 9371900838335818137628) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642281) (lf 1080980466318360660) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227975) (lf 9224119712466432475150) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79791760605864921497911300) (lf 819744752043212816) (lf 15838904428) (lf 79791760605864921497911300)) (node (lf 16174686377) (lf 6862963493724590800912) (lf 909834881834975282) (lf 16174686377)) (node (lf 13893165199) (lf 9371846801737359360040) (lf 13893165199) (lf 13893165199)) (node (lf 69827109511255) (lf 1108000964973576225) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 96217938927759) (lf 89620667351068) (lf 10066739222) (lf 96217938927759)) (node (lf 12416524441) (lf 810731501582188568) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003847) (lf 9372080991117006307372) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445872513900345000124) (lf 115457848393736) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10330573015638421454856) (lf 1135001675037114412) (lf 137447141163034) (lf 10330573015638421454856)) (node (lf 499745) (lf 7822194192156302082076) (lf 499745) (lf 499745)) (node (lf 6375989279) (lf 9298077847537477845046) (lf 6375989279) (lf 6375989279)) (node (lf 3490077) (lf 1107962482066341900) (lf 3490077) (lf 3490077))) (node (node (lf 30239321546759) (lf 109964249710664) (lf 135251071254566) (lf 30239321546759)) (node (lf 119310502109321) (lf 9297942726354516951070) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127639757) (lf 10805673996) (lf 139104127639757) (lf 139104127639757)) (node (lf 3277139) (lf 7453367389375915655182) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1812045835) (lf 1144003925214478352) (lf 1107993270405742660) (lf 1812045835)) (node (lf 134702859460757) (lf 900799096083251216) (lf 7748542345840383574084) (lf 134702859460757)) (node (lf 16174948559) (lf 7527055302971760164908) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955258445950812216) (lf 639585920856735752) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 82209907429036952849072140) (lf 918841536971112478) (lf 7453367393773962166294) (lf 82209907429036952849072140)) (node (lf 4094124077) (lf 900803494129762328) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 9298113871936450363438) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099733975230) (lf 9002956938666584981512) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1946378251) (lf 878301994975412276) (lf 1107976775717404708) (lf 1946378251)) (node (lf 1515697) (lf 9371756723147742019612) (lf 1515697) (lf 1515697)) (node (lf 1810649) (lf 7822338323837052616762) (lf 1810649) (lf 1810649)) (node (lf 3359023) (lf 747678911533727758) (lf 3359023) (lf 3359023))) (node (node (lf 89464347826477860678565896) (lf 1144026468625399884) (lf 9076743931454231822374) (lf 89464347826477860678565896)) (node (lf 44535388921925) (lf 7379535385880762466334) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114734827) (lf 137449759211642) (lf 17114734827) (lf 17114734827)) (node (lf 3440993) (lf 9076897040647423164430) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90119) (lf 3309933) (lf 882788000269369366) (lf 90119)) (node (lf 96768366002312) (lf 1117005968225271886) (lf 13556596786) (lf 96768366002312)) (node (lf 59928820162629) (lf 8855274911780210950174) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114685647) (lf 1125988427595989014) (lf 17114685647) (lf 17114685647))) (node (node (lf 9597722763) (lf 878288798956634136) (lf 1098987170662613062) (lf 9597722763)) (node (lf 1499191) (lf 8855391997673941401616) (lf 945863680867319876) (lf 1499191)) (node (lf 16174948553) (lf 6862999537914772619308) (lf 16174948553) (lf 16174948553)) (node (lf 136905775325369) (lf 9933225992) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 114910844559503) (lf 1134996726899245086) (lf 9002902903167637831702) (lf 114910844559503)) (node (lf 8389107765) (lf 918817892639277080) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 7379517383576880857140) (lf 14564368537) (lf 14564368537)) (node (lf 2105599) (lf 639588114645499916) (lf 2105599) (lf 2105599))) (node (node (lf 10404224882845128286218) (lf 918841538447507508) (lf 14093533220) (lf 10404224882845128286218)) (node (lf 1614019) (lf 9297978754052024352796) (lf 1614019) (lf 1614019)) (node (lf 1712289) (lf 9298113878533520130106) (lf 1712289) (lf 1712289)) (node (lf 3227955) (lf 945837295138390030) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 1212452) (lf 2483134469)) (node (lf 11142112670088899641358) (lf 1135043456478969976) (lf 13288407110) (lf 11142112670088899641358)) (node (lf 130306960629957) (lf 7527046293573482151976) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846332147) (lf 409633) (lf 16846332147) (lf 16846332147))) (node (node (lf 81000834017446539126980612) (lf 927831143637172248) (lf 1099008061383540844) (lf 81000834017446539126980612)) (node (lf 105015642742935) (lf 9297870665461944008728) (lf 1098989367538286666) (lf 105015642742935)) (node (lf 12544308438262711230546) (lf 7379535393577343860780) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139105067229371) (lf 9224047651573859532808) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 117110136348821) (lf 954855490918711336) (lf 294938) (lf 117110136348821)) (node (lf 4228341815) (lf 9372080980121890029592) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 7600977391653600460852) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 76972793479180) (lf 3547567) (lf 3547567))) (node (node (lf 52228882915343) (lf 927841589735833654) (lf 909835981346619428) (lf 52228882915343)) (node (lf 8412670172895966150788) (lf 9371846795140289593372) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 974953) (lf 9298113888429124780108) (lf 974953) (lf 974953)) (node (lf 3473729) (lf 891790796242845710) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617434119) (lf 3506559) (lf 91269398069286) (lf 2617434119)) (node (lf 3288670225) (lf 7526974222785304559632) (lf 15838576744) (lf 3288670225)) (node (lf 14027448523) (lf 9371765736944066543656) (lf 14027448523) (lf 14027448523)) (node (lf 139104933028069) (lf 17249026170) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7527046286980976582788) (lf 878300893853155356) (lf 82470351699990) (lf 7527046286980976582788)) (node (lf 8120639541) (lf 9371720692151699734552) (lf 8120639541) (lf 8120639541)) (node (lf 134704470204565) (lf 9371864818334892130348) (lf 134704470204565) (lf 134704470204565)) (node (lf 139105067245805) (lf 747672308289945608) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10256777044239291965446) (lf 900814494413422636) (lf 13153894426) (lf 10256777044239291965446)) (node (lf 17114325175) (lf 6862945485923151052828) (lf 17114325175) (lf 17114325175)) (node (lf 16980353181) (lf 7527109351664846848054) (lf 16980353181) (lf 16980353181)) (node (lf 3408153) (lf 107761535320076) (lf 3408153) (lf 3408153))) (node (node (lf 1319071) (lf 1080966176089964602) (lf 1108015258624950308) (lf 1319071)) (node (lf 57729796874309) (lf 9372080982320913285148) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 1135039055815114838) (lf 15906726091) (lf 15906726091)) (node (lf 3490121) (lf 9530310670) (lf 3490121) (lf 3490121)))) (node (node (node (lf 92919001391241) (lf 918823943845543952) (lf 108861583835186) (lf 92919001391241)) (node (lf 168229171789875) (lf 9297933711458680799248) (lf 108858631045170) (lf 168229171789875)) (node (lf 5436465225) (lf 8855364989270316662824) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672243) (lf 630578717038575624) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 113811198828687) (lf 1135014318951071772) (lf 10067181590) (lf 113811198828687)) (node (lf 67624193450035) (lf 819738700836945944) (lf 67624193450035) (lf 67624193450035)) (node (lf 103366625961301253300994070) (lf 810743596210094126) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14093889002893577470014) (lf 137448081276936) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 119307280507029) (lf 837765199141748782) (lf 945864778902454298) (lf 119307280507029)) (node (lf 1056817) (lf 6862972507520915324956) (lf 1056817) (lf 1056817)) (node (lf 778333) (lf 954863182332723254) (lf 778333) (lf 778333)) (node (lf 3490079) (lf 9076689873965052117004) (lf 3490079) (lf 3490079))) (node (node (lf 100066833784994) (lf 1144024267454660680) (lf 7748524314949199642662) (lf 100066833784994)) (node (lf 972891882211819656) (lf 810734800117071902) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 139104396091565) (lf 91269398274086) (lf 139104396091565) (lf 139104396091565)) (node (lf 3490133) (lf 9002902898769591320590) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 82473305047062) (lf 1335429)) (node (lf 1417261) (lf 1135023665269669972) (lf 16509747250) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 7600959365160463040542) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139654084772014) (lf 10804936730) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 1155085) (lf 878296495538143256) (lf 1062960572666839114) (lf 1155085)) (node (lf 30239992635415) (lf 6641530511643681980440) (lf 1062957271447568452) (lf 30239992635415)) (node (lf 5839167571) (lf 7822230229749414133804) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812229816) (lf 1098959682066612232) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7674638256168252850316) (lf 783718705078321192) (lf 9002920917566147346454) (lf 7674638256168252850316)) (node (lf 12685107381) (lf 927825091894034456) (lf 12685107381) (lf 12685107381)) (node (lf 1117012018828214424) (lf 9297978767246163886132) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3162371) (lf 9933258764) (lf 3162371) (lf 3162371))) (node (node (lf 10478164998020239958028) (lf 98966985949236) (lf 16509747236) (lf 10478164998020239958028)) (node (lf 1613893) (lf 7600896313666168111132) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 9298077857433082495048) (lf 1876163) (lf 1876163)) (node (lf 3391797) (lf 82472901722126) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3244411) (lf 115458653700132) (lf 10000343173)) (node (lf 12819226791) (lf 5829855753602429288464) (lf 137452242026566) (lf 12819226791)) (node (lf 8707854109071898132676) (lf 7527055300772736909352) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846315731) (lf 13556596769) (lf 16846315731) (lf 16846315731))) (node (node (lf 112710479093899) (lf 1080953530968047640) (lf 747680004065935382) (lf 112710479093899)) (node (lf 855785096552431766) (lf 7527028270378879615000) (lf 9076897073632771997770) (lf 855785096552431766)) (node (lf 121510330785989) (lf 8855274919476792344620) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135045111048913082) (lf 74773770223624) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 7822230220957885309074) (lf 1080956280485314600) (lf 129749620129818) (lf 7822230220957885309074)) (node (lf 4228309039) (lf 6641539521041959993372) (lf 4228309039) (lf 4228309039)) (node (lf 761885) (lf 9371864822732938641460) (lf 761885) (lf 761885)) (node (lf 3178765) (lf 9395535884) (lf 3178765) (lf 3178765))) (node (node (lf 122606218043535) (lf 1116992774085738550) (lf 1107994367903711268) (lf 122606218043535)) (node (lf 5839069255) (lf 9298077833243826683932) (lf 5839069255) (lf 5839069255)) (node (lf 974887) (lf 9372081008709192351820) (lf 974887) (lf 974887)) (node (lf 3178821) (lf 91268994875406) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13745036271621) (lf 734172510832263184) (lf 1125991176240840742) (lf 13745036271621)) (node (lf 11879702697) (lf 7379409277394614468624) (lf 134156257230956) (lf 11879702697)) (node (lf 122609439695047) (lf 837761895439482920) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104664461525) (lf 1107993268392067105) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 43433863553039) (lf 900809546141335580) (lf 7305658333195195957270) (lf 43433863553039)) (node (lf 12416639157) (lf 783709903817916440) (lf 12416639157) (lf 12416639157)) (node (lf 9002984002601856041108) (lf 954857684774584364) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139105067180221) (lf 7748380183268449107976) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 819742003801809042) (lf 927836092177694764) (lf 851994) (lf 819742003801809042)) (node (lf 516157) (lf 7822176177757792567324) (lf 516157) (lf 516157)) (node (lf 778319) (lf 7822320307239519846454) (lf 778319) (lf 778319)) (node (lf 3522841) (lf 9396092940) (lf 3522841) (lf 3522841))) (node (node (lf 1368227) (lf 1144016570873266234) (lf 107763280150566) (lf 1368227)) (node (lf 99135754527527676485877768) (lf 6641602572536254922782) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941613) (lf 747672307484598280) (lf 1941613) (lf 1941613)) (node (lf 3342667) (lf 137448483930126) (lf 3342667) (lf 3342667)))) (node (node (node (lf 756688309946753156) (lf 954870333050617872) (lf 134150351650866) (lf 756688309946753156)) (node (lf 33538661834789) (lf 7527082309176361648144) (lf 1107996566926999602) (lf 33538661834789)) (node (lf 7583965261) (lf 9298113868637915480104) (lf 7583965261) (lf 7583965261)) (node (lf 139654621749490) (lf 630578721601978376) (lf 139654621749490) (lf 139654621749490))) (node (node (lf 927837191354310794) (lf 774708756708950046) (lf 137449020801046) (lf 927837191354310794)) (node (lf 12752224443) (lf 7822257240352062128152) (lf 12752224443) (lf 12752224443)) (node (lf 5973401685) (lf 9297996778346138517550) (lf 5973401685) (lf 5973401685)) (node (lf 17114816759) (lf 1107960283043086344) (lf 17114816759) (lf 17114816759))) (node (node (lf 119307280490633) (lf 927837191689322542) (lf 115455700910106) (lf 119307280490633)) (node (lf 1564849) (lf 6862999529118679597084) (lf 1564849) (lf 1564849)) (node (lf 729169) (lf 1144014369366655030) (lf 729169) (lf 729169)) (node (lf 3260709) (lf 8707809035685718540300) (lf 3260709) (lf 3260709))) (node (node (lf 22542605918217) (lf 954875284275494988) (lf 9076689888258703278118) (lf 22542605918217)) (node (lf 1486230763086635018) (lf 7527091324072197799966) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 139104127393965) (lf 111061480144970) (lf 139104127393965) (lf 139104127393965)) (node (lf 3490135) (lf 8707773007988211138574) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597579) (lf 3178869) (lf 1212442) (lf 1597579)) (node (lf 90673421238059478307602444) (lf 131952334995542) (lf 115461874925636) (lf 90673421238059478307602444)) (node (lf 121509793849541) (lf 7822338308443889827870) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577380161132188794928) (lf 294945) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 24740957921293) (lf 819744752580083736) (lf 115458653880402) (lf 24740957921293)) (node (lf 65424633159703) (lf 7822122132363240767512) (lf 945864780378947654) (lf 65424633159703)) (node (lf 1089987672217763986) (lf 9297969755648862617644) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 8523849851) (lf 6124994647185017716744) (lf 8523849851) (lf 8523849851))) (node (node (lf 14161191059) (lf 878301994170105896) (lf 9076743922658138800150) (lf 14161191059)) (node (lf 12685058221) (lf 954846689658306584) (lf 12685058221) (lf 12685058221)) (node (lf 6376022091) (lf 7600896326860307644468) (lf 6376022091) (lf 6376022091)) (node (lf 3293443) (lf 1107966881589805068) (lf 3293443) (lf 3293443))) (node (node (lf 990879889489035404) (lf 1135006073083625524) (lf 111055640870948) (lf 990879889489035404)) (node (lf 1459208065542299652) (lf 9150422815860589019164) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1925283) (lf 8855392028460266979400) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 78068681228302) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 135249863295012) (lf 13221666949)) (node (lf 1450033) (lf 684626313969074192) (lf 134153975529546) (lf 1450033)) (node (lf 8707854107422429315212) (lf 7822230227550390878248) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528305913909) (lf 852001) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 112711552868493) (lf 1144021517937393688) (lf 1107967979624284182) (lf 112711552868493)) (node (lf 1107989974220062870) (lf 6641602569237720039448) (lf 1108015258624950376) (lf 1107989974220062870)) (node (lf 117112149942421) (lf 900814489246040108) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727732084829) (lf 74770146426888) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1237015) (lf 1144021519011135528) (lf 91262820859930) (lf 1237015)) (node (lf 8523341871) (lf 7822131141761518780444) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 9371873829932193398836) (lf 8389369933) (lf 8389369933)) (node (lf 3244303) (lf 76972793561100) (lf 3244303) (lf 3244303))) (node (node (lf 999903581619609750) (lf 1144021519950659638) (lf 1107996566926999588) (lf 999903581619609750)) (node (lf 13826056386) (lf 954848888681562140) (lf 13826056386) (lf 13826056386)) (node (lf 8121032777) (lf 1135020364117229646) (lf 8121032777) (lf 8121032777)) (node (lf 3293509) (lf 7748380186566983991310) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40134926082057) (lf 774708755769425936) (lf 13557203018) (lf 40134926082057)) (node (lf 11879686289) (lf 756683908007133200) (lf 137455329034356) (lf 11879686289)) (node (lf 13893197967) (lf 900812290222784552) (lf 13893197967) (lf 13893197967)) (node (lf 9298262528114529304756) (lf 1098987168514752545) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 81605370723245044590043142) (lf 927831143905607708) (lf 8707610882799672016918) (lf 81605370723245044590043142)) (node (lf 12416622761) (lf 7379508360984463310872) (lf 12416622761) (lf 12416622761)) (node (lf 48934106587159) (lf 1135001672419557420) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104127525053) (lf 107761266884616) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 100066162565266) (lf 107213927137324) (lf 16778215450) (lf 100066162565266)) (node (lf 1056831) (lf 6641602571436743295004) (lf 1056831) (lf 1056831)) (node (lf 8523604055) (lf 7600977392753112088630) (lf 8523604055) (lf 8523604055)) (node (lf 3391773) (lf 137448349712396) (lf 3391773) (lf 3391773))) (node (node (lf 1315079681447600132) (lf 954873083104755784) (lf 11140923430) (lf 1315079681447600132)) (node (lf 114912455614601) (lf 6862972508620426952734) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792233005) (lf 88520619294732) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457359) (lf 78072305303566) (lf 3457359) (lf 3457359)))) (node (node (node (lf 900812294652559497) (lf 1116982327450206224) (lf 945863683820109892) (lf 900812294652559497)) (node (lf 11363716799950966136882) (lf 7600896307069098344464) (lf 135247849914418) (lf 11363716799950966136882)) (node (lf 7583965201) (lf 1144006672785260584) (lf 7583965201) (lf 7583965201)) (node (lf 2039929) (lf 666610819303325704) (lf 2039929) (lf 2039929))) (node (node (lf 44531361882121) (lf 819744752982736926) (lf 82470351814678) (lf 44531361882121)) (node (lf 16778772667) (lf 7527172385566955733016) (lf 16778772667) (lf 16778772667)) (node (lf 5973385289) (lf 7822338317239982850094) (lf 5973385289) (lf 5973385289)) (node (lf 17114816703) (lf 891787499989942280) (lf 17114816703) (lf 17114816703))) (node (node (lf 7969822190145161560200) (lf 1135014320159031342) (lf 91262820859940) (lf 7969822190145161560200)) (node (lf 1548465) (lf 7822230220953321111580) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 9298059835337991585850) (lf 1827033) (lf 1827033)) (node (lf 3522857) (lf 9224434963340837355532) (lf 3522857) (lf 3522857))) (node (node (lf 57727112224777) (lf 1117004868713644108) (lf 9076707902657212792870) (lf 57727112224777)) (node (lf 1053954476615417994) (lf 9150404802561591132190) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298240007368015970476) (lf 134150351650849) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3318163) (lf 1098956382189453326) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1089541) (lf 3408249) (lf 9932963866) (lf 1089541)) (node (lf 129754989985965) (lf 139648916504662) (lf 135253084520516) (lf 129754989985965)) (node (lf 121509793849485) (lf 1134993975838162974) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177905) (lf 135247849357345) (lf 16175177905) (lf 16175177905))) (node (node (lf 42334217674757) (lf 900809545872900120) (lf 129752305074280) (lf 42334217674757)) (node (lf 93696104730989123407757334) (lf 6862900447727854010392) (lf 1062958370959196230) (lf 93696104730989123407757334)) (node (lf 48933972369477) (lf 7822239236948668891180) (lf 48933972369477) (lf 48933972369477)) (node (lf 1702429936701104186) (lf 7305586267904576503816) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 117110136283283) (lf 900827139132686376) (lf 9076861016248450646038) (lf 117110136283283)) (node (lf 16980091053) (lf 1080947480969527320) (lf 16980091053) (lf 16980091053)) (node (lf 8255070235) (lf 7822320306140008218676) (lf 8255070235) (lf 8255070235)) (node (lf 3416479) (lf 9395453964) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 837769597188259894) (lf 135247849472036) (lf 1302559)) (node (lf 8412670172896167502018) (lf 7822320292945868685340) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 1135017065582346312) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 1098956382188814350) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 882796796362391590) (lf 4764803079)) (node (lf 7583703087) (lf 6346382602065745772560) (lf 129756465823826) (lf 7583703087)) (node (lf 12322848423588720623686) (lf 7379517376979811090472) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1675407238955171892) (lf 16509747233) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7526974222789667537028) (lf 878294296783290396) (lf 882787994900398102) (lf 7526974222789667537028)) (node (lf 3825655833) (lf 7822194189957278826520) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771093) (lf 9371846803936382615596) (lf 134704738771093) (lf 134704738771093)) (node (lf 114852675792889672658419772) (lf 945830694041714696) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 47832447049751) (lf 878300894926897196) (lf 1098969576328445978) (lf 47832447049751)) (node (lf 12819325087) (lf 9297870667660967264284) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 1135006070466068532) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 7453232280287582666764) (lf 3522833) (lf 3522833))) (node (node (lf 270367) (lf 918841538850160698) (lf 1108000964973576228) (lf 270367)) (node (lf 57729259987013) (lf 1080949679992782876) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 1135023662652112980) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260743) (lf 107761669537806) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79791760605869320014209030) (lf 837759150552727568) (lf 16375775348) (lf 79791760605869320014209030)) (node (lf 16174686353) (lf 7379472327789397770256) (lf 945863679390810162) (lf 16174686353)) (node (lf 14966972559) (lf 7600977385056530694184) (lf 14966972559) (lf 14966972559)) (node (lf 69827109511223) (lf 135247849914401) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 113810124972175) (lf 107212853395484) (lf 107762206408726) (lf 113810124972175)) (node (lf 16711622825) (lf 9297969744653746339864) (lf 16711622825) (lf 16711622825)) (node (lf 47834326425623) (lf 6862999539014284247086) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445872513899808129212) (lf 9127657480) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10330573028833030774806) (lf 1144008874291871788) (lf 909834881834975258) (lf 10330573028833030774806)) (node (lf 466993) (lf 774704903586414620) (lf 466993) (lf 466993)) (node (lf 8523603999) (lf 9371864823832450269238) (lf 8523603999) (lf 8523603999)) (node (lf 3522845) (lf 7453367388276404027404) (lf 3522845) (lf 3522845))) (node (node (lf 3691323431) (lf 1080973872671359048) (lf 137450094542886) (lf 3691323431)) (node (lf 972891882211819716) (lf 6715425577628246376478) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 139104396091621) (lf 882782501436162060) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293523) (lf 882783599270068238) (lf 3293523) (lf 3293523)))) (node (node (node (lf 5033271307) (lf 1144021517400522768) (lf 1126007668915257412) (lf 5033271307)) (node (lf 103366442524820) (lf 8855337954478412857360) (lf 909834883848290372) (lf 103366442524820)) (node (lf 14027448465) (lf 7600842279266732589100) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445145505848) (lf 675621317093015560) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 82209907429036952849072136) (lf 927831144039825438) (lf 882787997316579350) (lf 82209907429036952849072136)) (node (lf 4094124061) (lf 8855337958876459368472) (lf 4094124061) (lf 4094124061)) (node (lf 5973286937) (lf 9371900848231422787630) (lf 5973286937) (lf 5973286937)) (node (lf 1056895) (lf 1098953083654569992) (lf 1056895) (lf 1056895))) (node (node (lf 3959660571) (lf 837768497676632116) (lf 409636) (lf 3959660571)) (node (lf 1515681) (lf 6863008536317934354460) (lf 1515681) (lf 1515681)) (node (lf 1810641) (lf 918836584336949306) (lf 1810641) (lf 1810641)) (node (lf 3506479) (lf 9933275150) (lf 3506479) (lf 3506479))) (node (node (lf 97318121824393) (lf 954876381639639118) (lf 9224317884044176670758) (lf 97318121824393)) (node (lf 51132458688581) (lf 7527109338470707314718) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175161551) (lf 10066599958) (lf 16175161551) (lf 16175161551)) (node (lf 3473761) (lf 82473304490006) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 141837671120900) (lf 3285391) (lf 891795199524126742) (lf 141837671120900)) (node (lf 101166412513416) (lf 1144027565989544014) (lf 14093533234) (lf 101166412513416)) (node (lf 44535388872717) (lf 9150422816960100646942) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114685615) (lf 270362) (lf 17114685615) (lf 17114685615))) (node (node (lf 13624254603) (lf 756694357796782104) (lf 1107994369917370438) (lf 13624254603)) (node (lf 31339772796967) (lf 9298113855443775946768) (lf 9002956971651933814852) (lf 31339772796967)) (node (lf 14027399313) (lf 7379508371979579588652) (lf 14027399313) (lf 14027399313)) (node (lf 136905641107641) (lf 81372987670536) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 97316510998665) (lf 1144003926154002462) (lf 9224263832052555104278) (lf 97316510998665)) (node (lf 4094009373) (lf 9298077831044803428376) (lf 4094009373) (lf 4094009373)) (node (lf 16711885001) (lf 7527091336166825705524) (lf 16711885001) (lf 16711885001)) (node (lf 2105597) (lf 78074720927756) (lf 2105597) (lf 2105597))) (node (node (lf 1286173) (lf 927840490224205876) (lf 852004) (lf 1286173)) (node (lf 1630403) (lf 9371765730346996776988) (lf 1630403) (lf 1630403)) (node (lf 9445732885817342951584) (lf 9371900854828492554298) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3277107) (lf 81373390766094) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 107762072191012) (lf 4630618117)) (node (lf 11879702695) (lf 1144050655733727352) (lf 129755660517446) (lf 11879702695)) (node (lf 121509793800333) (lf 7822194198753371848744) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662547) (lf 13153894433) (lf 16443662547) (lf 16443662547))) (node (node (lf 81000834017453136196747268) (lf 954852741401444376) (lf 1126034057194324084) (lf 81000834017453136196747268)) (node (lf 135802505322663) (lf 6346436649659320827928) (lf 1126010965705162826) (lf 135802505322663)) (node (lf 12544308438262711230532) (lf 7527109346167288709164) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1144052860663513322) (lf 74769206820872) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 117110136283269) (lf 954870334661230632) (lf 111055640756250) (lf 117110136283269)) (node (lf 4228341807) (lf 6198817663272125448220) (lf 4228341807) (lf 4228341807)) (node (lf 761941) (lf 7822338320538517733428) (lf 761941) (lf 761941)) (node (lf 3211529) (lf 1062926485121351692) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614550798358) (lf 954863187500105782) (lf 945864778902454308) (lf 86441664369572614550798358)) (node (lf 1630279) (lf 7600977378459460927516) (lf 1630279) (lf 1630279)) (node (lf 860231) (lf 9371900864724097204300) (lf 860231) (lf 860231)) (node (lf 3506497) (lf 909805195020763150) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764917767) (lf 3539327) (lf 1062940781457539110) (lf 4764917767)) (node (lf 7583703081) (lf 7822122127965194256400) (lf 16375513192) (lf 7583703081)) (node (lf 14027448519) (lf 7379535391378320605224) (lf 14027448519) (lf 14027448519)) (node (lf 139104933028053) (lf 135247849472033) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1171471) (lf 819744752848519196) (lf 1107967979624366102) (lf 1171471)) (node (lf 3825541145) (lf 7379481339386699038744) (lf 3825541145) (lf 3825541145)) (node (lf 9003002018649834406084) (lf 7822347323339725979692) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139105067245789) (lf 7231871349203642138632) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 100615582834835) (lf 900827139401121836) (lf 13288128538) (lf 100615582834835)) (node (lf 12819226783) (lf 7379454319987958022172) (lf 12819226783) (lf 12819226783)) (node (lf 1135028616360984732) (lf 7822257256844736544822) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 3424537) (lf 108861046964236) (lf 3424537) (lf 3424537))) (node (node (lf 1319069) (lf 1116994973108994106) (lf 1126034055449444388) (lf 1319069)) (node (lf 44535120437257) (lf 6715371534432717832222) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056427) (lf 1144052852273938518) (lf 2056427) (lf 2056427)) (node (lf 3539273) (lf 129751902421006) (lf 3539273) (lf 3539273)))) (node (node (node (lf 110511187435657) (lf 918841536031588368) (lf 115458653700146) (lf 110511187435657)) (node (lf 168229171806259) (lf 9371720687753653223440) (lf 1107994367903711282) (lf 168229171806259)) (node (lf 7583965263) (lf 9298086847040151207976) (lf 7583965263) (lf 7583965263)) (node (lf 136905775538359) (lf 6124949611188743929864) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 783713206245908618) (lf 1144003926019784732) (lf 129752439291926) (lf 783713206245908618)) (node (lf 67623924949019) (lf 9297978751853001097240) (lf 67623924949019) (lf 67623924949019)) (node (lf 103367511432038939215151126) (lf 9297969756748374245422) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 115457138711704186634616894) (lf 882780298319118344) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 119307280507017) (lf 900815593925050414) (lf 108858631045146) (lf 119307280507017)) (node (lf 96718788214909369626001440) (lf 9297942725255005323292) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778321) (lf 9298113876334496874550) (lf 778321) (lf 778321)) (node (lf 3522847) (lf 7748542315054057996300) (lf 3522847) (lf 3522847))) (node (node (lf 100067236438178) (lf 1144024269602144328) (lf 891803992664358950) (lf 100067236438178)) (node (lf 972891882211803272) (lf 9371756724247253647390) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 132507057627309) (lf 1212449) (lf 132507057627309) (lf 132507057627309)) (node (lf 3539285) (lf 9076689875064563744782) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1098960782383546390) (lf 1597573)) (node (lf 26941055082509) (lf 1135023667417153620) (lf 16778215474) (lf 26941055082509)) (node (lf 100344827939109294114897932) (lf 7822320294045380313118) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131957100495022) (lf 108860308766746) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 24740957888523) (lf 783715955561054232) (lf 1098989369685868618) (lf 24740957888523)) (node (lf 65424633258023) (lf 6862891440528599253016) (lf 1107993268392362052) (lf 65424633258023)) (node (lf 185823237144659) (lf 810742496698466348) (lf 185823237144659) (lf 185823237144659)) (node (lf 1153058410315055288) (lf 1107966881321369608) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7674638256168252850312) (lf 810740302842593320) (lf 9076707893861119770646) (lf 7674638256168252850312)) (node (lf 12685107373) (lf 8855364980474223640600) (lf 12685107373) (lf 12685107373)) (node (lf 8255152211) (lf 9371765743541136310324) (lf 8255152211) (lf 8255152211)) (node (lf 3195139) (lf 882786900220870668) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 107214464008244) (lf 16778215460) (lf 103914386137229)) (node (lf 46734412161093) (lf 7822257242551085383708) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 7822347338732888768584) (lf 1876131) (lf 1876131)) (node (lf 3424565) (lf 7305586271203111387150) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 9932963876) (lf 13221568645)) (node (lf 11745419407) (lf 7379382255796850196496) (lf 115462277578826) (lf 11745419407)) (node (lf 8117504253868195217548) (lf 6715425583125804515368) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007157) (lf 17248632906) (lf 2007157) (lf 2007157))) (node (node (lf 112709673787525) (lf 1116982327987077144) (lf 10066542614) (lf 112709673787525)) (node (lf 1107989974287311014) (lf 7822176175558769311768) (lf 9224471026222716846154) (lf 1107989974287311014)) (node (lf 134705007206611) (lf 9297996777246626889772) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144052310303654074) (lf 1098953083653931016) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 7822230218758660702340) (lf 1116985077504344104) (lf 135247849357338) (lf 7822230218758660702340)) (node (lf 4228309023) (lf 6862900449926877265948) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 7822347327737772490804) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 882782497342259212) (lf 3244301) (lf 3244301))) (node (node (lf 122608365592719) (lf 1135007172595253302) (lf 945866977925742628) (lf 122608365592719)) (node (lf 12027664488512367419398) (lf 9371864809538799108124) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 581671) (lf 954876376472256590) (lf 581671) (lf 581671)) (node (lf 3195205) (lf 747675606824828942) (lf 3195205) (lf 3195205)))) (node (node (node (lf 22541666230281) (lf 878288798419763216) (lf 1212466) (lf 22541666230281)) (node (lf 11879702673) (lf 7379454313390888255504) (lf 135255768875116) (lf 11879702673)) (node (lf 13893198023) (lf 9371783751342576058408) (lf 13893198023) (lf 13893198023)) (node (lf 9298276040563618513108) (lf 1126007667169984545) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 43433863667727) (lf 900827138327379996) (lf 7453232285785140805654) (lf 43433863667727)) (node (lf 12416639145) (lf 9297942723055982067736) (lf 12416639145) (lf 12416639145)) (node (lf 9003002017000365523092) (lf 9298113870836938735660) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664527069) (lf 747672311913824264) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86871620378770) (lf 954857689941966892) (lf 15838576666) (lf 86871620378770)) (node (lf 516153) (lf 756690505076899868) (lf 516153) (lf 516153)) (node (lf 1040479) (lf 900819986804178998) (lf 1040479) (lf 1040479)) (node (lf 3244315) (lf 129751768203276) (lf 3244315) (lf 3244315))) (node (node (lf 29140078370853) (lf 918844286085726280) (lf 108862791794726) (lf 29140078370853)) (node (lf 114912455614661) (lf 6862963501421172195358) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930637) (lf 747672313591545864) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391821) (lf 891790796242960398) (lf 3391821) (lf 3391821)))) (node (node (node (lf 900803498022609028) (lf 89619862044688) (lf 135249863295026) (lf 900803498022609028)) (node (lf 64324987412517) (lf 9371756716550672252944) (lf 1126010965704917042) (lf 64324987412517)) (node (lf 5436448785) (lf 9371900844932887904296) (lf 5436448785) (lf 5436448785)) (node (lf 136356019716278) (lf 8707493781512778776584) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 1187857) (lf 783715955963707422) (lf 882787994900512790) (lf 1187857)) (node (lf 137451705696443) (lf 837753099346460696) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401673) (lf 7600959373956556062766) (lf 5973401673) (lf 5973401673)) (node (lf 140204578889951) (lf 7453367386077380771848) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 7969714099905612644488) (lf 954858789453594670) (lf 1098993765584617498) (lf 7969714099905612644488)) (node (lf 1564833) (lf 7379508363183486566428) (lf 1564833) (lf 1564833)) (node (lf 663585) (lf 9372080996614564446262) (lf 663585) (lf 663585)) (node (lf 3309861) (lf 1107962482066784268) (lf 3309861) (lf 3309861))) (node (node (lf 57727112241189) (lf 112161125482572) (lf 7748542329347709157414) (lf 57727112241189)) (node (lf 1053955576194228418) (lf 7822239229252087496734) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 9298240007368016167116) (lf 115458653700129) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3539287) (lf 9002920913168100835342) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335443) (lf 3277173) (lf 107762072191002) (lf 1335443)) (node (lf 130304007577741) (lf 136350381572182) (lf 13154189380) (lf 130304007577741)) (node (lf 130305886871749) (lf 954849988193189918) (lf 130305886871749) (lf 130305886871749)) (node (lf 13577380161131920359472) (lf 3355738145) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 42333143965709) (lf 878301993096364056) (lf 1098993767732379730) (lf 42333143965709)) (node (lf 93694038668630720082395158) (lf 9297861658262689251352) (lf 9002956972751445442630) (lf 93694038668630720082395158)) (node (lf 1089987672217763986) (lf 9371756731943835041836) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 69827377979451) (lf 82472499068936) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14161207443) (lf 837761900606865448) (lf 1062931982680129558) (lf 14161207443)) (node (lf 12685058205) (lf 8855392002071987912728) (lf 12685058205) (lf 12685058205)) (node (lf 8255168539) (lf 837768492509249588) (lf 8255168539) (lf 8255168539)) (node (lf 3318163) (lf 1125981280099319820) (lf 3318163) (lf 3318163))) (node (node (lf 990895282853224596) (lf 1135014320561684532) (lf 115454224252964) (lf 990895282853224596)) (node (lf 1459212463588810756) (lf 9297996768450533867548) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1990851) (lf 9298113886230101524552) (lf 1990851) (lf 1990851)) (node (lf 3522871) (lf 909805195020681230) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1006706695) (lf 3473789) (lf 137448886583332) (lf 1006706695)) (node (lf 3288719405) (lf 9297843639466133225488) (lf 135253487173706) (lf 3288719405)) (node (lf 8707854109071898083468) (lf 810740297675210792) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727329169461) (lf 2105448) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95118293049477) (lf 734173611149213724) (lf 747680004066017302) (lf 95118293049477)) (node (lf 1515577) (lf 6715389545532692463640) (lf 1108019656671527016) (lf 1515577)) (node (lf 134704470319253) (lf 8855337969871575646252) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727732084797) (lf 882780298319003656) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 30238650343447) (lf 783720904101576748) (lf 891803990382395418) (lf 30238650343447)) (node (lf 8523341855) (lf 711654508803112988) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 954862082821095476) (lf 6241755165) (lf 6241755165)) (node (lf 3440913) (lf 1062926485121433612) (lf 3440913) (lf 3440913))) (node (node (lf 999903581619609742) (lf 900822190994817082) (lf 1126010965704917028) (lf 999903581619609742)) (node (lf 1646665) (lf 8855392004271011168284) (lf 1646665) (lf 1646665)) (node (lf 8121032745) (lf 9298239990318203011150) (lf 8121032745) (lf 8121032745)) (node (lf 3342661) (lf 747675610448707598) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79790579942186610048679940) (lf 783715955024183312) (lf 14094073938) (lf 79790579942186610048679940)) (node (lf 16174686381) (lf 9297915697060171284496) (lf 137455463252086) (lf 16174686381)) (node (lf 14966972615) (lf 8855337967672552390696) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 945866981079924810) (lf 2023543) (lf 2023543))) (node (node (lf 81605370723245044522893318) (lf 954852741669879836) (lf 9076545764274534137878) (lf 81605370723245044522893318)) (node (lf 12416622745) (lf 7527082313574408159256) (lf 12416622745) (lf 12416622745)) (node (lf 52232641470535) (lf 1144008871808516140) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445872513900345131228) (lf 108860778528776) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1253401) (lf 1080958479508570156) (lf 108856349179930) (lf 1253401)) (node (lf 499769) (lf 6862963500321660567580) (lf 499769) (lf 499769)) (node (lf 6376054815) (lf 7822338321638029361206) (lf 6376054815) (lf 6376054815)) (node (lf 3440925) (lf 909804095509250060) (lf 3440925) (lf 3440925))) (node (node (lf 1368103) (lf 954873085252239432) (lf 129753513033766) (lf 1368103)) (node (lf 119310502125705) (lf 7379481342685233922078) (lf 119310502125705) (lf 119310502125705)) (node (lf 1639371844329504812) (lf 81373256753164) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3162451) (lf 1098956382189010958) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1138699) (lf 1134996725959720976) (lf 107762072485956) (lf 1138699)) (node (lf 11363716799950966136868) (lf 7600959357463881646096) (lf 1108015258624950322) (lf 11363716799950966136868)) (node (lf 14027448525) (lf 9298239969427482083368) (lf 14027448525) (lf 14027448525)) (node (lf 66528440393833) (lf 7231763262812585050120) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 44533509398537) (lf 837759151492251678) (lf 1107967979624480790) (lf 44533509398537)) (node (lf 1548349) (lf 7600959361861928157208) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 9298077843139431333934) (lf 8120901717) (lf 8120901717)) (node (lf 17114783967) (lf 909801898499457032) (lf 17114783967) (lf 17114783967))) (node (node (lf 32437673631771) (lf 1144009973803499566) (lf 882796790993436708) (lf 32437673631771)) (node (lf 1548449) (lf 810733700605444124) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 9371846811632964010042) (lf 1827025) (lf 1827025)) (node (lf 3506477) (lf 9224470992137856385036) (lf 3506477) (lf 3506477))) (node (node (lf 89462576903014139050622984) (lf 1135019267223158860) (lf 9224281855247157641254) (lf 89462576903014139050622984)) (node (lf 1053955576127045770) (lf 9297978755151535980574) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9298226494919463764140) (lf 135249863295009) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3375457) (lf 1107963581578412046) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 872488965) (lf 3424633) (lf 129752305074202) (lf 872488965)) (node (lf 129754184654988) (lf 139651063988310) (lf 137452107808836) (lf 129754184654988)) (node (lf 130305886871693) (lf 9372080983420424912926) (lf 130305886871693) (lf 130305886871693)) (node (lf 16174948529) (lf 11140382753) (lf 16174948529) (lf 16174948529))) (node (node (lf 42334217805837) (lf 900827138058944536) (lf 134150351650920) (lf 42334217805837)) (node (lf 101717107859607) (lf 7379409281792660979736) (lf 1107994367903989830) (lf 101717107859607)) (node (lf 64327135158341) (lf 819749695953223724) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204713140467) (lf 675614717875765256) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 99516339658901) (lf 918826693899681832) (lf 9076897045045469675542) (lf 99516339658901)) (node (lf 16980091037) (lf 1134990677303279640) (lf 16980091037) (lf 16980091037)) (node (lf 8255004699) (lf 900818887292551220) (lf 8255004699) (lf 8255004699)) (node (lf 3449251) (lf 76969169600524) (lf 3449251) (lf 3449251))) (node (node (lf 17044242358287) (lf 900819991971561526) (lf 945863679390810148) (lf 17044242358287)) (node (lf 7822338331541218279556) (lf 900805693153017884) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 9298239987019668127816) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 1125977980355690510) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1543626759) (lf 3383707) (lf 891803995617148966) (lf 1543626759)) (node (lf 3288703017) (lf 6641530507245635469328) (lf 134154512400466) (lf 3288703017)) (node (lf 12322848423588720623630) (lf 7527091329569755938856) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139104933028083) (lf 17248993398) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7527046280383705464964) (lf 774708756574732316) (lf 891795194289356822) (lf 7527046280383705464964)) (node (lf 8120639543) (lf 774702704563159064) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206597) (lf 7600977387255553949740) (lf 134705007206597) (lf 134705007206597)) (node (lf 114852675792889672658288700) (lf 74773770305544) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 47832446984199) (lf 819749701120606252) (lf 1107976775717404698) (lf 47832446984199)) (node (lf 17114325179) (lf 9371657643955939688476) (lf 17114325179) (lf 17114325179)) (node (lf 14832803997) (lf 1144013269855027252) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 8707610877302113878028) (lf 3211543) (lf 3211543))) (node (node (lf 270365) (lf 927843788759089210) (lf 1126015363751493668) (lf 270365)) (node (lf 40136939708425) (lf 1134992876326535196) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 1144030862041071700) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342663) (lf 108861181181966) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605869320014209028) (lf 878304191582781456) (lf 16509993078) (lf 79791760605869320014209028)) (node (lf 32439284441139) (lf 774698306516647952) (lf 107759119401010) (lf 32439284441139)) (node (lf 8191291231262545068174) (lf 7822338313941447966760) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528440148023) (lf 1126029660020228204) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 113811198713999) (lf 1080953531236483100) (lf 108861718052886) (lf 113811198713999)) (node (lf 16711622809) (lf 9371756720948718764056) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003799) (lf 7379508373079091216430) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445872510601273245884) (lf 129751499767816) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 84628054252200188107210760) (lf 1144021519279570988) (lf 945863679390810138) (lf 84628054252200188107210760)) (node (lf 466977) (lf 9297933718055750565916) (lf 466977) (lf 466977)) (node (lf 17114587343) (lf 7822347328837284118582) (lf 17114587343) (lf 17114587343)) (node (lf 3359007) (lf 7748515293456293724172) (lf 3359007) (lf 3359007))) (node (node (lf 100617059377319) (lf 1117002669690388552) (lf 891803990382493734) (lf 100617059377319)) (node (lf 7969930299079227113608) (lf 6862999530218191224862) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057823949) (lf 78073982910478) (lf 132507057823949) (lf 132507057823949)) (node (lf 3342675) (lf 9076680867865308987406) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1812062219) (lf 734172511369134104) (lf 945864783331737670) (lf 1812062219)) (node (lf 134153036562613) (lf 7822338300747308433424) (lf 8707773037675025088580) (lf 134153036562613)) (node (lf 14027432137) (lf 9297942734051098345516) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955257345633878072) (lf 81372987473928) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 82209907429036952849055752) (lf 954852741804097566) (lf 9002893895968383074326) (lf 82209907429036952849055752)) (node (lf 8389107771) (lf 9298059816646293913624) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 1135002771931185198) (lf 8120901657) (lf 8120901657)) (node (lf 1056893) (lf 1107960283043528712) (lf 1056893) (lf 1056893))) (node (node (lf 2080595979) (lf 900818892459933748) (lf 13153894436) (lf 2080595979)) (node (lf 1450145) (lf 7379517370382741323804) (lf 1450145) (lf 1450145)) (node (lf 1810593) (lf 9298077849736501100602) (lf 1810593) (lf 1810593)) (node (lf 3522863) (lf 81373390323726) (lf 3522863) (lf 3522863))) (node (node (lf 101716168335497) (lf 954876383787122766) (lf 1107976775717945382) (lf 101716168335497)) (node (lf 59928551710789) (lf 7600896314765679738910) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114734799) (lf 882787998994300950) (lf 17114734799) (lf 17114734799)) (node (lf 3490145) (lf 747680011448008726) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 1138821) (lf 3375473) (lf 909809598033641494) (lf 1138821)) (node (lf 828759099802173576) (lf 116559171993684) (lf 852018) (lf 828759099802173576)) (node (lf 59928551661581) (lf 9297996769550045495326) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114456239) (lf 1318938) (lf 17114456239) (lf 17114456239))) (node (node (lf 13624270987) (lf 878294296514854936) (lf 945866982354993226) (lf 13624270987)) (node (lf 34638307680295) (lf 9298239956233342550032) (lf 9076743947946906239044) (lf 34638307680295)) (node (lf 16174948497) (lf 7527082324569524437036) (lf 16174948497) (lf 16174948497)) (node (lf 1153058410315284696) (lf 945837294735736840) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 114908697043081) (lf 774711505823563816) (lf 7748542320551616135190) (lf 114908697043081)) (node (lf 8389107757) (lf 9371864807339775852568) (lf 8389107757) (lf 8389107757)) (node (lf 14564270233) (lf 7822239241346715402292) (lf 14564270233) (lf 14564270233)) (node (lf 2105593) (lf 81373255909388) (lf 2105593) (lf 2105593))) (node (node (lf 10478164998020239958042) (lf 954862087988478004) (lf 15838576676) (lf 10478164998020239958042)) (node (lf 1663171) (lf 7379535384781250838556) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 1135009369000951866) (lf 1925349) (lf 1925349)) (node (lf 3309875) (lf 1098959682469265422) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 108861583835172) (lf 4630814725)) (node (lf 11879702671) (lf 1144052856904466556) (lf 134153707094086) (lf 11879702671)) (node (lf 130305886822541) (lf 774711500656181288) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846348531) (lf 13288128545) (lf 16846348531) (lf 16846348531))) (node (node (lf 86321394720907) (lf 954870333587488792) (lf 1126035156705951862) (lf 86321394720907)) (node (lf 135802505322647) (lf 6641584554839210524696) (lf 9003074068540780544074) (lf 135802505322647)) (node (lf 119311307530437) (lf 7822257251347178405932) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372081034555501134010) (lf 9127018504) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 6641530511650192507012) (lf 92369916182568) (lf 115454224138266) (lf 6641530511650192507012)) (node (lf 4228341791) (lf 6346391615862070296604) (lf 4228341791) (lf 4228341791)) (node (lf 761933) (lf 918833285802065972) (lf 761933) (lf 761933)) (node (lf 3227913) (lf 1098955282677186572) (lf 3227913) (lf 3227913))) (node (node (lf 86441664369572614550798350) (lf 100066497577014) (lf 108858631045156) (lf 86441664369572614550798350)) (node (lf 47834058006599) (lf 7822338307344378200092) (lf 47834058006599) (lf 47834058006599)) (node (lf 860199) (lf 1135019264605601868) (lf 860199) (lf 860199)) (node (lf 3522881) (lf 78072305188878) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 734170311808974864) (lf 1098969578476568614) (lf 1122313)) (node (lf 7583703057) (lf 9371648630159615164432) (lf 16509747304) (lf 7583703057)) (node (lf 114912858267791) (lf 7527109343968265453608) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104933028021) (lf 945863679390810145) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 25840603766799) (lf 837759151358033948) (lf 1125982378402283542) (lf 25840603766799)) (node (lf 8120639529) (lf 7527055291976643887128) (lf 8120639529) (lf 8120639529)) (node (lf 8117540287063797563540) (lf 927836087010312236) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139105067245757) (lf 7305658325498614562824) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 100615985504407) (lf 918828892922937388) (lf 13556596762) (lf 100615985504407)) (node (lf 17114325167) (lf 7527028272577902870556) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 837769592020877366) (lf 1826911) (lf 1826911)) (node (lf 3473689) (lf 111060070252556) (lf 3473689) (lf 3473689))) (node (node (lf 1319065) (lf 1135009371618508858) (lf 1126035154961088548) (lf 1319065)) (node (lf 57729259970569) (lf 756691604588527646) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925323) (lf 81372988317704) (lf 1925323) (lf 1925323)) (node (lf 3162443) (lf 134149948997646) (lf 3162443) (lf 3162443)))) (node (node (node (lf 110512261177481) (lf 927831143100301328) (lf 9932963890) (lf 110512261177481)) (node (lf 1482805) (lf 7379481334988652527632) (lf 111057654333490) (lf 1482805)) (node (lf 5436465169) (lf 9371873823335123632168) (lf 5436465169) (lf 5436465169)) (node (lf 140204444672183) (lf 76974940848136) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 927828394321764490) (lf 1144021518205829148) (lf 134150485868566) (lf 927828394321764490)) (node (lf 11585104751533025091634) (lf 9371765728147973521432) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 103367511432038939215052822) (lf 9371756733043346669614) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14093889002893577273406) (lf 891787497708077064) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 119309428007063) (lf 900827139535339566) (lf 1126008766681628698) (lf 119309428007063)) (node (lf 1564861) (lf 9371729701549977747484) (lf 1564861) (lf 1564861)) (node (lf 761937) (lf 9371900852629469298742) (lf 761937) (lf 761937)) (node (lf 3178789) (lf 8707773006888699510796) (lf 3178789) (lf 3178789))) (node (node (lf 1384489) (lf 927853684363739212) (lf 8707755006783841157158) (lf 1384489)) (node (lf 1663051) (lf 6863008537417445982238) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 107762072191009) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359063) (lf 7748542316153569624078) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3506545) (lf 1107967981638303766) (lf 1204363)) (node (lf 59926403915789) (lf 1144030864524427348) (lf 108864805060676) (lf 59926403915789)) (node (lf 114912724082885) (lf 900806792664645662) (lf 114912724082885) (lf 114912724082885)) (node (lf 139653681889454) (lf 91262015537185) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 42334217674763) (lf 810737553325326360) (lf 1107996568940625994) (lf 42334217674763)) (node (lf 65424633258007) (lf 7379400274593406222360) (lf 7748542346939895201862) (lf 65424633258007)) (node (lf 133055135768770) (lf 8855247897879028072492) (lf 133055135768770) (lf 133055135768770)) (node (lf 1153058410180837560) (lf 1125981279830884360) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 7674638256168252833928) (lf 878300894658461736) (lf 9224281846451064619030) (lf 7674638256168252833928)) (node (lf 12685107357) (lf 9298086838244058185752) (lf 12685107357) (lf 12685107357)) (node (lf 6241804315) (lf 7379535397975390371892) (lf 6241804315) (lf 6241804315)) (node (lf 3227907) (lf 909808497985142796) (lf 3227907) (lf 3227907))) (node (node (lf 121506572181645) (lf 1080962877555081268) (lf 107756703334436) (lf 121506572181645)) (node (lf 46734143692805) (lf 837755298369716252) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990891) (lf 8855365006862502707272) (lf 1990891) (lf 1990891)) (node (lf 3506485) (lf 747675606019424270) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 129752305074212) (lf 10000375941)) (node (lf 12819226767) (lf 7600743184681767469072) (lf 13556842570) (lf 12819226767)) (node (lf 8707800064226900869260) (lf 7379508369780556333096) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727597867093) (lf 14093533217) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95118293082253) (lf 1134996726496591896) (lf 82466727739414) (lf 95118293082253)) (node (lf 1107989974287310998) (lf 756688306053644312) (lf 9224480033421971603530) (lf 1107989974287310998)) (node (lf 121510330785941) (lf 9371783753541599313964) (lf 121510330785941) (lf 121510330785941)) (node (lf 2072701) (lf 747672307484622856) (lf 2072701) (lf 2072701))) (node (node (lf 7822230220957683957892) (lf 1134999476013858856) (lf 137447141048346) (lf 7822230220957683957892)) (node (lf 8523341879) (lf 7526983236581629083676) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 927840485056823348) (lf 8389369941) (lf 8389369941)) (node (lf 3293453) (lf 891789696731217932) (lf 3293453) (lf 3293453))) (node (node (lf 855771900802154638) (lf 1135014320695902262) (lf 111057654333476) (lf 855771900802154638)) (node (lf 113263121064130) (lf 8855364982673246896156) (lf 113263121064130) (lf 113263121064130)) (node (lf 8121098345) (lf 8855392031758801862734) (lf 8121098345) (lf 8121098345)) (node (lf 3227973) (lf 7305658328797149446158) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40133852274697) (lf 756694357259911184) (lf 13154549828) (lf 40133852274697)) (node (lf 16174686383) (lf 7527028265980833103888) (lf 137454792163436) (lf 16174686383)) (node (lf 113813078204559) (lf 7600959370658021179432) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298276040563618513076) (lf 1126007669787672644) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 81604190059559036492267526) (lf 918823944650850332) (lf 7748380190965030502422) (lf 81604190059559036492267526)) (node (lf 12416639129) (lf 6715425574329711493144) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834291348) (lf 9371900847131911159852) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664527037) (lf 9002758780282980319240) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 100065759912082) (lf 954870334929666092) (lf 16375513114) (lf 100065759912082)) (node (lf 516145) (lf 9297915703657241051164) (lf 516145) (lf 516145)) (node (lf 778271) (lf 9298059833138968330294) (lf 778271) (lf 778271)) (node (lf 3293467) (lf 134149814779916) (lf 3293467) (lf 3293467))) (node (node (lf 1315075283132653572) (lf 918844288233209928) (lf 111061815083046) (lf 1315075283132653572)) (node (lf 119310502125765) (lf 7600833264370896437278) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930605) (lf 9127075848) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457357) (lf 909805195020877838) (lf 3457357) (lf 3457357)))) (node (node (node (lf 900812294115631236) (lf 107212048089104) (lf 891820488291565636) (lf 900812294115631236)) (node (lf 11363464596172608782372) (lf 7527091316375616405520) (lf 1108000964973576242) (lf 11363464596172608782372)) (node (lf 7583965257) (lf 1080956277062549544) (lf 7583965257) (lf 7583965257)) (node (lf 139654621749430) (lf 9076428662987640897544) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 9346855575561) (lf 810737553727979550) (lf 891795194289471510) (lf 9346855575561)) (node (lf 137451705696443) (lf 9297996766251510611992) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901719) (lf 7822320302841473335342) (lf 8120901719) (lf 8120901719)) (node (lf 140204578889919) (lf 882780300735184904) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 7969822190145161576596) (lf 95668451065902) (lf 1126034055449444378) (lf 7969822190145161576596)) (node (lf 2105535) (lf 7527082315773431414812) (lf 2105535) (lf 2105535)) (node (lf 106390194915959185433296928) (lf 7822320309438543102010) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326245) (lf 9003074034455920082956) (lf 3326245) (lf 3326245))) (node (node (lf 57727112241161) (lf 112163272966220) (lf 8707773021182350671910) (lf 57727112241161)) (node (lf 927853687049044106) (lf 819741999371829278) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9298240007368016167084) (lf 115458654085202) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3359067) (lf 9076707889463073259534) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597587) (lf 3309941) (lf 108861583835162) (lf 1597587)) (node (lf 130304812884109) (lf 138549404860502) (lf 129755526299716) (lf 130304812884109)) (node (lf 112713566560397) (lf 9298113863140357341214) (lf 112713566560397) (lf 112713566560397)) (node (lf 111225898279994892218925104) (lf 8657453092) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 42334217707533) (lf 837759151089598488) (lf 1108000966987137106) (lf 42334217707533)) (node (lf 93696104730989123407855654) (lf 6198817661073102192664) (lf 9076743949046417866822) (lf 93696104730989123407855654)) (node (lf 133055068520594) (lf 7379517379178834346028) (lf 133055068520594) (lf 133055068520594)) (node (lf 8389615675) (lf 675614714251886600) (lf 8389615675) (lf 8389615675))) (node (node (lf 115458788458643) (lf 878304193193394216) (lf 1107967979624923158) (lf 115458788458643)) (node (lf 16980091061) (lf 9298113859841822457880) (lf 16980091061) (lf 16980091061)) (node (lf 8255070283) (lf 9297996781644673400884) (lf 8255070283) (lf 8255070283)) (node (lf 3326211) (lf 82472767504396) (lf 3326211) (lf 3326211))) (node (node (lf 990895282853224588) (lf 1144013272338382900) (lf 6979731492) (lf 990895282853224588)) (node (lf 1459212463857246212) (lf 9371783744745506291740) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1990819) (lf 9371900862525073948744) (lf 1990819) (lf 1990819)) (node (lf 3391803) (lf 945833992576516110) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543577607) (lf 3506557) (lf 11141283878) (lf 1543577607)) (node (lf 3288719401) (lf 5829873768000938803216) (lf 137452510462026) (lf 3288719401)) (node (lf 1695823) (lf 9371756729744811786280) (lf 1695823) (lf 1695823)) (node (lf 1675407239156768852) (lf 15838576673) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 112711552966797) (lf 878288799225069596) (lf 10066624534) (lf 112711552966797)) (node (lf 3825655861) (lf 7379472332187444281368) (lf 9076897092324469669996) (lf 3825655861)) (node (lf 134704738771141) (lf 9150485875051465343020) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727732019261) (lf 891787497707962376) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 47830836387863) (lf 878297596391964716) (lf 909818389160312858) (lf 47830836387863)) (node (lf 12819325111) (lf 8855148809891132719132) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 9298113875234985246772) (lf 8389369885) (lf 8389369885)) (node (lf 3457297) (lf 1107962482066227212) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140627843072142) (lf 900827140340645946) (lf 115455700910116) (lf 8191210140627843072142)) (node (lf 44535120453701) (lf 9298113862040845713436) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 9372081009808703979598) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211591) (lf 9076545759876487626766) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760533807327459983364) (lf 810737552788455440) (lf 1212520) (lf 79791760533807327459983364)) (node (lf 11879653521) (lf 6641602564839673528336) (lf 891820483057057842) (lf 11879653521)) (node (lf 122609439662223) (lf 9298059825442386935848) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523817079) (lf 115455700910113) (lf 8523817079) (lf 8523817079))) (node (node (lf 87420906365067) (lf 954870333855924252) (lf 9224119716864478986262) (lf 87420906365067)) (node (lf 16711622837) (lf 7822230218754297856024) (lf 16711622837) (lf 16711622837)) (node (lf 65427317907539) (lf 9150666019036560490540) (lf 65427317907539) (lf 65427317907539)) (node (lf 9445872513900345131196) (lf 111059801817096) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10330428900450345598984) (lf 1116987276527599660) (lf 135247849472026) (lf 10330428900450345598984)) (node (lf 499761) (lf 7527046286976412385308) (lf 499761) (lf 499761)) (node (lf 8523604047) (lf 918834385313693750) (lf 8523604047) (lf 8523604047)) (node (lf 3473693) (lf 1062926485121548300) (lf 3473693) (lf 3473693))) (node (node (lf 30239724216359) (lf 109962102227016) (lf 134151559610406) (lf 30239724216359)) (node (lf 114912455598217) (lf 7822203200455068467230) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104396091627) (lf 9395511308) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195219) (lf 1107963581577969678) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1006739467) (lf 1135014318145765392) (lf 1098986071150985284) (lf 1006739467)) (node (lf 134702591025301) (lf 7822320286348798918672) (lf 7453376426261984362564) (lf 134702591025301)) (node (lf 14027448521) (lf 6641611587432091074604) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955258445950943320) (lf 7305550239107557474312) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 82208726765350394861289480) (lf 878304192522305566) (lf 7305793441184017317910) (lf 82208726765350394861289480)) (node (lf 4094124085) (lf 7822320290746845429784) (lf 4094124085) (lf 4094124085)) (node (lf 5973385241) (lf 954858784286212142) (lf 5973385241) (lf 5973385241)) (node (lf 17114783935) (lf 945830695518486536) (lf 17114783935) (lf 17114783935))) (node (node (lf 2080612379) (lf 819754099167117364) (lf 91266444738596) (lf 2080612379)) (node (lf 2105533) (lf 9297969746852769595420) (lf 2105533) (lf 2105533)) (node (lf 1826977) (lf 7600977394952135344186) (lf 1826977) (lf 1826977)) (node (lf 3522861) (lf 81373390209038) (lf 3522861) (lf 3522861))) (node (node (lf 89464347826477860678582280) (lf 1135019269370642508) (lf 9002956955159259398182) (lf 89464347826477860678582280)) (node (lf 1679437) (lf 9371765731446508404766) (lf 1679437) (lf 1679437)) (node (lf 9298240007367613317292) (lf 135249863385206) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3408225) (lf 1125977980356329486) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 2483101701) (lf 3449251) (lf 135249863295002) (lf 2483101701)) (node (lf 129754989961356) (lf 1117024659922944112) (lf 111063962566726) (lf 129754989961356)) (node (lf 130306155323589) (lf 6641602578033813061672) (lf 130306155323589) (lf 130306155323589)) (node (lf 1153054011597390000) (lf 11141390374) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 80999653353768227677749252) (lf 918823944382414872) (lf 135249863295080) (lf 80999653353768227677749252)) (node (lf 135802102669479) (lf 7822131139562495524888) (lf 945866979402203210) (lf 135802102669479)) (node (lf 102762974726248130400632900) (lf 8855256905078282829868) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204713140459) (lf 9002686722688942260232) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 117108525703317) (lf 918841537642201128) (lf 9224470997635414523926) (lf 117108525703317)) (node (lf 9298010295745849426076) (lf 1143997876692238360) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 12765696389844770111514) (lf 9298059832039456702516) (lf 12765696389844770111514) (lf 12765696389844770111514)) (node (lf 3482023) (lf 882782497342177292) (lf 3482023) (lf 3482023))) (node (node (lf 34636696870935) (lf 900827140072210486) (lf 107759119400996) (lf 34636696870935)) (node (lf 8412634141899923931268) (lf 8855337961075482624028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 9372081006510169096264) (lf 16443547845) (lf 16443547845)) (node (lf 3408193) (lf 9529753614) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617368583) (lf 3408255) (lf 909818394126663718) (lf 2617368583)) (node (lf 3288702993) (lf 6862891436130552741904) (lf 135254024044626) (lf 3288702993)) (node (lf 12322848423588720590862) (lf 7822239234749645635624) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 136905641320661) (lf 16778215457) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7527046286980976582794) (lf 783715955829489692) (lf 909809593067274262) (lf 7527046286980976582794)) (node (lf 3825639465) (lf 8855211858086892765208) (lf 3825639465) (lf 3825639465)) (node (lf 121510330671253) (lf 7822338316140471222316) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852675792889672121417788) (lf 1107960283042971656) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10256632915856673923078) (lf 878301994438541356) (lf 1125991174495322138) (lf 10256632915856673923078)) (node (lf 12819292335) (lf 6346436651858344083484) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 9372080995515052818484) (lf 16980353229) (lf 16980353229)) (node (lf 3277079) (lf 9076545758776975998988) (lf 3277079) (lf 3277079))) (node (node (lf 270361) (lf 954865386523361338) (lf 135247849914404) (lf 270361)) (node (lf 57729796874311) (lf 1144000075715493916) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941739) (lf 9298239993616737894484) (lf 1941739) (lf 1941739)) (node (lf 3424585) (lf 111060204470286) (lf 3424585) (lf 3424585)))) (node (node (node (lf 92918464454789) (lf 900809545336029200) (lf 16778428538) (lf 92918464454789)) (node (lf 1378133375436881971) (lf 8855211853688846254096) (lf 1107993268392067122) (lf 1378133375436881971)) (node (lf 1712209) (lf 918826688732299304) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 1108019656671526945) (lf 8523800663) (lf 8523800663))) (node (node (lf 113810124955787) (lf 1116982328255512604) (lf 111060741341206) (lf 113810124955787)) (node (lf 1531963) (lf 7527091320773662916632) (lf 1531963) (lf 1531963)) (node (lf 65426780905495) (lf 7527082325669036064814) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 134149546344456) (lf 2089087) (lf 2089087))) (node (node (lf 10330573028833030774792) (lf 810743601377476654) (lf 1126007667169984538) (lf 10330573028833030774792)) (node (lf 1056825) (lf 9371720694350722990108) (lf 1056825) (lf 1056825)) (node (lf 14966972575) (lf 9298086854736732602422) (lf 14966972575) (lf 14966972575)) (node (lf 3440927) (lf 9002893890470824935436) (lf 3440927) (lf 3440927))) (node (node (lf 819750800968704162) (lf 1135017068199903304) (lf 91266444836902) (lf 819750800968704162)) (node (lf 936859236700815496) (lf 7527082316872943042590) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507057823917) (lf 9529729038) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391829) (lf 891790798524825614) (lf 3391829) (lf 3391829)))) (node (node (node (lf 5033287691) (lf 878287699444989976) (lf 108861584113734) (lf 5033287691)) (node (lf 134152768102548) (lf 9371864802941729341456) (lf 9076707919149887209540) (lf 134152768102548)) (node (lf 16174948557) (lf 9371729710346070769708) (lf 16174948557) (lf 16174948557)) (node (lf 136905775554777) (lf 81372987555848) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 79724190736521) (lf 954870333990141982) (lf 9076680872263355498518) (lf 79724190736521)) (node (lf 4094074925) (lf 9371846792941266337816) (lf 4094074925) (lf 4094074925)) (node (lf 14564368585) (lf 9298239972726016966702) (lf 14564368585) (lf 14564368585)) (node (lf 1056889) (lf 1125974681821446152) (lf 1056889) (lf 1056889))) (node (node (lf 3959676955) (lf 900827139937992756) (lf 13288128548) (lf 3959676955)) (node (lf 2105521) (lf 7527091322972686172188) (lf 2105521) (lf 2105521)) (node (lf 1777873) (lf 9371864826031473524794) (lf 1777873) (lf 1777873)) (node (lf 3162419) (lf 891794099609845774) (lf 3162419) (lf 3162419))) (node (node (lf 828759099802173576) (lf 113260637110350) (lf 13153894450) (lf 828759099802173576)) (node (lf 42336231399437) (lf 7822257243650597011486) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114734767) (lf 88520753217558) (lf 17114734767) (lf 17114734767)) (node (lf 3514795) (lf 10067542038) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p32870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfce1c383f28dbb1c1436e468f8e0e1a3a0f1c1cb03c5077e0e581de8d1b1c1c346468b8e0e1a2a344c7070d111a1e3838686836b070c0da46f98e061be236dc7050db51b6638286d88daf1c1436b46d58e0a1b52997c319265d1e861b287a10ee3207c3b847a786ca15bc99987a68f3b1e741b253dd86ca1ea43d353db88b20eca399c07d0e651de641e8778a7b3045415752cd805a0f8a388c71100091cce0ce803d01aa00149668732a7af06f4162815e8c97013c11f809326d91906320864b0b31185e38082450b76185a9eac25302150f860b4812c87bf0f7c2bf83e0a7a70c7436d46158e0218529e8c48502154f3e11d8612833307140cc53cd86121afa3b2c75d0e8104c629486fd0a9e06ec17e869702fe0c9c3b286be825704c4004812aa79716741cf53c98b3a0e8a9e3c5bf0c1d4f161c6846908194e1e2b7938703514f0e0bf869704ba45621e4c4f3071a0f229e0c1bd05f605ec0c353bf89e204dc0ad53bd8382025429a818aa7771bf429786350d811d36002874d03054ee63128389022612d424a53b7859213f439bc56f0e6e056a9dac08507dd4ece0198018a6d7070416484fd26d603ea1d0c39d07421674218480b90160e520fcc2c703f11f1631492c88e771cec3d487c4a76314c49bf53af901e1ce63ff8738a75b091c23980f8a75714dc9c493a50d814ea61c2802d07a20e7a9c6c1bf059213f40ad938d0cf94e9e29b83090d82061c9d2c8370eb31ffc3ac53a38c4216629d0c3d100e104961bb836f05d5046e08d812500314e762cf8598967b4e745cb817f16794e760bd817718114ba61c281150c4a125a3b2c839034e1c8e391876496bf4ba430b4a4796be291c04e8a6496bf025404b8b5ea73306f49ce471d8e3a4e629cfc4f5037a0b249cec15f0ea6061a9cdc02b00314e663f084a2a6ff06fc9bf539784864db29cac04704114e4e1b2815d0f421d1640f8744a7231e841b25351a6a20d929b6c1bf26d91f8e3a2881f0e691c8625187210fc51e5639187948f2320f43c8538f837a05dc2a79331a66206229c6c8230e931ffc3a4538b810e00629c4c3090315124e0898492a6cb18c49b253878eba1fd29c2c56f0e6f1d1440f87f88e3f1c7c39b475d907a1d729c1c3830b3a4e0601983a2a6ff057c3a9818aa6fb0584088814ea6f7072c1005379872e4d7e9af81d0a6ef1c8c39d5313837a4c4a9bac28725d5202e9af81ce8ea71d4c41887428bef1c7c40545f38bee161c2f947c1901a1f023b9c7230ee54dce0178018a6e300841c9536f810a00629b6c0fd26d71cd438e874502bd4da634882eea6cf091c2398616a6cb0c0c3605363861214dc33e86c1103620be418882ea6c318bc27a852f0cfa128c3ef881aa6bf1db43d9c7f30f651d2e391874aa6bb018400c46a98b8a1aa29adc07f07d51f6600287d9100a1c429acc7030aba16129abc52b0a924d3a5aed35705fa0be45ae535796aa0c1c5ca535589de1bfc15e832b0cba4d4e1b2867b26a320743d0531788fa4c5a9a7d33103154d360ee8230a65715bc99584a48f1715bc3c586e4a69715bc977878ba6421fd238dc71b0f1609d29a4c24b03ba081a9a3d32325e120ee41d883d10594d161878195838a06529a1c1c5061e0cdc1c0532585fe4c9295fc37906d24afa9a0c37106d20baa99fc6230b314cf6554813b155d4c5e1cc83dc99db1c2498b461f8e12187a605c62725f11e7e3cf836497ab302c06580c917a9302e60580c719d94cee1258208a6730e0c1d05323a6460d9299bc1cb03fd06c60e181b0a0930a2c8245335a6421d42999c72310014c9e0ee82aaa5af0cbc993473da5ae1cf240ec71d10394cc62b7875310621fda996c5250a924cb2137c32304dd4cbe0e28541016e065a996c4eb091615bc250932b8fee1f7e41887de8ffb1c843fe856ea65315cc22e5327856e1984992c36525de4c8e3ce9321907a20ea98fc8290e7907960e581e4a63746f428c91b484df0bdc15b825d06ca4c6c137531d90621e2a98dc78b10621e7a98cc5050d194c5e241861ea62b09441898218a627062c13a87550f1b207c3c653118c4e1662987c31304f94c361898251070106be0e181aea61711f4984c39907c94c1e2e08598a60b14fc36e51b3866e0baa8d7d1b30b4646ba981c59d0b3105c60e3850702e14c060e38170a5ff070c19d81aea5fb0e0c1c38f5aa5f7206439946e98df6154c37452f98b8a166297bc6eb0ce10ebe1c283aea5eb1bac2e28608a5e71f3c4068756a5e31bec2ab86e8a5df1bec37452ed90621d4a975c7010c2a4ba61b2880b101a1e8a415c81910551f9e2d392068fb720f43f347d1907a1f421d9c38507651c563ed863b0e2a205a39fc8050e7d1c3e38780048e9b4b343a652d581064b52389c0050e2a1c4a973c6270cd51cc64148730a5cb04540a952e3805a00623e4c8190f911dbe01381d28e331c643b752e1870e00c420b83a2a5bf1eac3ea52c3800a4b0c0e952dd8fe61f6a96dc11100314b663ed87f30f0d4b5e4148780a5ab00c400c52d3851a0992968c77f0ecf209c3b352cf84da098a395c8270e551e164028784a59b206438752cb804e073a3e3c3930f8e1eae41387aaa5931c1c381866aa58f0744962c00525871d9c413870aa583020c00c47b790521eda95fc1cb04614af623782450b76185295dc1dd0401) (ReplayFast.packedGroup 6 0x12529a1c42728411fae29c84948e13030405d82530219049609294508e0704949f94585824a1faa1c0c12526850bce092858485e304941c0428185e20d9c179427f85020dc413f436f91aa05ec4df412586de04942c7947b29050dfe0bb8b94824b0dbc1c381250e121c0c2e3860b0b32072c1bf535fa5ba205a5e6c02726be0e52593c92f1256173c483478b8ab60cd43c547c5866a1b9a382d3210dcd0dde593817b17990dbe3e287050e060ddc1b782eb0d51390e2c9859705d61a9a3e2c7c51c85521e07f806c9c6b0b2427e867b1c631854716c5f710411f1671687c5290e38d2716ce311c5938a630a93af01f538261458260824b38a471681251c86147470441258e061c142c38589024a1a9a39dc73b07954b2601383929c7b1e141304e298b12161ca3d8e29259216a471e549b805e4b6e2c6858b25b5526604380eaa92f30045f3813915355256042841707e1524e027936ca923072c2cc5331812a4cc2a47c1bd060a0274998548d804e0e5aa45d2df091938c628b8e30a74f008c9d354898b361662a43c5a31c7952162df859886ff1c24381837f06de08c42298608a90738a42d28e34a903072c988547f84da51f60139378a8f71c24381844d0c1151e63c38264a8ef01f43895475893a510ea218394a8e705240d95471905e1e929d5c077275551be2e18085083a0fc2a36c2d10d1951ae0e087f70fea1c7c3a280fb06b6057aa34c193032e0c54096546781c6518aa32c1b3036a04449c55463868a06d2a30c06905b205caa2fc2cf05594f3e11093cea8bb20bc3cf545b87fa0e5c24c8494a8b30a0c0f1545786760baaa2ac03d276d514e30f83730db9514618982490701513e01a93b6a89b127431d544b88fe187aa24c49d208d0e461c887af0f924f341f5544788f20ebaa22d3230dcd508e2d5942287230e44a21c3b507614ede38794130f924edaa20c26501871e1438840bf8186001c05f543f888a502aa1ec6ad0d4a0c4436e543b805201c2a1cc3170db950de147826485670f441d842b185660da41585435892a1264a19d401072d50c608984af092950be2cf84b1074550b6315942b8966124aa14c393276f4edc1f55427851a3a5aa12c48309fe0f6aa11c5a90b464792a10c031073d507e2cf839ea83b12c4a0dc495283300241d154178c56125aa0ac2770ca1504ea008392a82317149ce540f851e500aa06c2f70f4d1f1e1d983b1086e0ed43e383eaa8170f341d7540980660e729ebc1eb27ad4f1600f93c4a80f1d8c1b247d38fa61fdaa02c02b00e1500e1368260a8031eac002538da71a1b9a9ffc28303ce078a9fec6750c714fee39f8710a7f300d438953f78e261e1c13053f5859a0aba9f9c6230b8a1ab435586f30d8e0e029f8c50902594fbe34e8598a7db150c18e8198a7d71bc430453e9903620bc35e53e7884a0e8a9f2c78904c14dc61fe9370a7c7136426e90bca7c311e412c861ea7bf07cc9ebc01f039d4f3e14181e4a79b10dc1d953c5806e1c4a9dfc22d03c14ede1da8437075d4ec631186c50d554eae01a80ef003a1c3c39680a2a74f09b413093a1a5a2074a9cfc023039d4e761c1862327394e3e0b08128a71b1ff44215389805e04ba9b2c61326c717dc3fb534f837a4d3a9abc1bd26ad192e238864a87430e0c1d05361837e4eda993c1bd27554c4e1809312a6331bf49b1530d8a564e3a41ec4f7276120c6298939e905306f49d348278dfa4d8240fc4f727ad206638093ce87c300ac1f048158dfe4e321e4c4690791204e01693a0901b06fc9df48058a5a4f12400c6fd27991ffe37f93648fe706f49c447eb85a64c323d4c2cd264d19f637f867c8cf71bfc33d46778dfe19da0c4c1bd0311061e0de8186831706f40c546e58df61b92373c6fb0dcd1b8637d86e08dc71bec37140f7838203da33cc6ff0cf11aee37e86ba81fb070407e40f9838203e2308c7010c21057e0df815e82b306fc0ac415b837e056a0abc1bf02ad05760df815c8d7b1bf435e46c18dfa1b0235cc6fd0d711afe37e86be8c271c0430947998f521e623bec7a90ef91dde3d487768eb71ea43ad47c38ffe1faa3cdc7ff0f851d8e3ff87628e2f1e6c38b47898f361e223a7c7f30e9d1cbe3f9872e8fa720343e947cf901a1f3a3f4c81f0fd11f8640f87e08f7f207c3df4793903e1e4a3f8c8310fe11f3641887cc8f2f20c43cb47ef907a1fba3fdc80510291cb640c872c8e4b20a439247f9904e204a2b7c8010add1fde3fd856e8feb1fe42b747a58fee15ba3d1c7f50add0d963d283648e171e8c1b240058e16001238bc71700091c363868004a5ab0e0c96a41a5837606920d3c1bb034d03ee0e080fa835306ec0d4461788de185a383c70726314f4e38293d2a7ab07249ea53d183924f429e5c38327954ed61c393b4a7770c0c9dd53c987064f229d6c1c127594f0629593c0a6cf1c049b3538187064e02249c38909254c5e27f9316a60b1c14982533385a64c3a087c1c9021d04360e4810c873f0e0c1cf410b8392042a0c9c1c50325065e0e2819687e30e1c1f841b7838606da0d9c1c303650e761c1839c87470e0c1d1449187121242247c389091d4af638092bc87370e0c1cd43b1870a0ec224ac3890929125e1c4849687db0e1c1f643f5870e0fd20b9c1c702e505b60e3816c82df071c0b741e1839607821f7c38707dd)) (q (ReplayFast.packedGroup 6 0x16041bd81b906ea15f45c786550dd61b6c72e8b3b0a520bf42e787a50fea0ddc417881d0d7a18b43478b390b725294592933316552e3e0e281c30b020dec34685af16712cd60e281c3038e2a242788b348c0b06840bf817b038607142a48b34834307240e1858306fa06845248c070b060df430f81c303422e3c54d8605172613f40e28b2d0a5606e470187fd101e300ca9a85af0c2954fe3a5815e9c07070c0d08c008c0b2e3c0e181a11c0654fc3028c018a9230025c7c1c30342160c1be8701171d54fe0e181a1153613c46004e0383860724524858306fa301e2398b8e8c0b070c0e281a1165a14ac0dc87fd0f4a15bc41b92ed0fbe1d2c3024b8f8c3e300a302c1c3038a068459681790a562a6c28a858106f61814316868e8c0b070c0e48a49038a2cb41ba857d29e6301c36e86450c8e2ffc5ee82c1060254f4a9f41a1839207140bb8a3f2a5a2e4423981c30c0a2cf437d81a10a9e2a6c28a858106f606e41ba857d0dce210c5ca86db06fe14a43fe84fd17262e3c3474b9586ea15f42e286a8971f18b441f882f108606e40e285290d7a1ff418184f716d619245c64605838a05dc2c1837d0c0a187c5c84605834207140bb8a9b0a2a16041bd81c3038e18145c78b932a862dec0a881351c061bac3464b8f839207140bb8a3f16c6031c23982470e02153c54d81b909fa2e3c3fe877b101e088c2d38614971f07141ba857d0a522e545c786da8c0b06843024b8f8d3e551a302c1c9038a05dc51f84730e02153c54d81b90c0a181c5c580c92a8e55045c9954316f62e3c09a84f1270d550627e9540aa8f071446488c706ea15f42948525172a2e3432086dcaa8307240e28a3f08e6091c38085810372160c3fe87a30ade203c3e893770c2a10fc07d85b7074a011c1f18b86834307240e28177147e2a6c0e1834f066a06840cf8331065a2cf45b18b7b0bfe550c5c88b9308e61f8c026954116851f162ad87c4a7d34fa433e5539858a54e2aa2c58106f61a32aa1c58106f6199c346554183ba0dec1be8200aa7f057c9de84a50092012ca09553d809e057aa9dd39502bd54e602682432a6f53dc0af552f8cae1b9235bc79d0d6b1e4414c45158aee0db4348952f0df21ad433386910aee0db437c86550afa0dd436d81c30372071c288851b0a2a54c454d837f0dfa1adc0bb9533292e30042788e018fea1fb63f484e48d6f1bf40e181c702a207240dc81c5165a28fc5bd8b8f026a0aec19684f109ca38043f687db0d6e1d2c3ce87a301ea0572a98c1c3038a54c235ad52f0afa0dd434886db0386071435a953182fe05ec34b8b3a8d6b1a442bb836d0df219540e481c5172654c435a953302ee28fc2398467172217f45c546b5953613f4164857d06ea1a4436d837f0dfa145428881c9037207142c1837d0ffa208c30f86790d6a1e9ca9a8177147e091c5c855358392070c5248247180554c62be83750d221b6c1bf8a9b0aee0db437c86552a6a54c25c9c1c3038a30140bb8b9286ff070c0e2837eaa6b07240e2953302ee0cc451f8b6308e617fc5c855338392070c524847308ce300c2fe8bfc9537070c0e281c7151a05dc54d5531869e0d341a985150a22070c0dc81c50b060df427e87fd1046203c30f86790d62184c6018177172154be2be83750d221b6c0e181c5167a1a64a95552d8b060df430f470b8e3e1c2aa03c1350576501c0d4552b83860714349837f86fe301aa94d03129b312748124e45aa365362710c1bf0376136c0a04dd185aa048428181729b9738846e881ed1b9538860f581f31c41386e722826d1c35549e27685510add50ee085943b02195496129810eaa4701f438b5521896e12f4179551f882a0fcaa8ec2a92989546e1d8847707655466189827aaa2f067409f54898c425222a8ac31b04920862a89c6270b821ab2a88c3f308ea0fd2a87c5c10c461b0c355550d805a0e72a61c0212985542e24c812eaa1308744a355078ac21be29f3c03127cd50f62e4943caa0b0f3c99c55038b8e0fd2a80c02925814e7e107939ea9ff07240e3802900d953f630f860ca9f7061c0d2875d0ea153e60ad94f78e8a4e42a7ad47b031553ce18486bca9e30c941b2421f85a60b2c0f1421d843a0dcc10f54bd808210e4a5e870ea9df091c23986148fc70b2427e815d0fc603ea1fdc0c7066206a21fcc3f907f61fd29a4c2cd269153b61648678a9d70e3c24654e98ac206daa73c4ff07614b7e24692df0729511e67694470c3d53962e49310a9c7171ca70c45307e1537e15181e4a9bb136c24654db859e078aa6cc3e50761535e1a48561036953561dd83928d531aa435686230db9534e2ae94d186861be2a67c609299b183ca65c24f0c3d53262a08198a98f03bc02c54c5845a0792219d263077a4972217c4330af610baa61c3bd0725530616d82088f431e840fa54bf85a251b4347866529111ebe3d794bd8f924d6a209c413079e0bcaa5dc55f0ac2183aa5cc251061a0bc2a5bc4b3092952d6375866aa7c3182c30793e103c1202e013880aa9670c640ca54b1810e52be2e483f2a95b0b4434754a38b9e528aa55c2db0d1d52a6278815aa94f0c8c15b879e82df051c0b754a5858618c433c54a38482184aa50c25b021d527e283814ea93b14240b75483831a00bc093547b8ea6056aa28c5090d1d50860b583d900d94fce31583f3001e) (ReplayFast.packedGroup 6 0x5ec0bf80f50652153434c8b250386071c0e28a8909fa1bfc0dc87a3264254ba07ac1c50392070c51b846d08e62cbc2f08b3680932c9437f8e07034207240e181b9038a2a6c27e82c9033e166ca8780f502ee14ac52488f511ee15dc59e854d1802070c0e28e070342067c2cd950f01ea05dc47a88f70aee2cf42a681c9149214ac3168b25153613f437f81b9009211b43fe88230529012670380f502ee070c0e281a1033e166ca8788f511ee15dc59e854d039229240bc852b0c5a2c9454d82c909fa1bfc5fd8049034617941bb830501264dfa0d1c1c3039229240dc8c0308e62e4a0bec15f094a012e3ef87428093070c5fd8bf90392292427e85810b06011c025804928260dec1f2881b07321f7c2528bfe81eb06840cf950f1c0e2a6c0e481c3038a28fc596817d0346013c0258049170e03d429385250a222e24a098e4f171903d670381c3038a2cb40e48a3f153606840cf859b2a1e231c4648577167a0cd42a7862d164a0b2427e86ff037203d41bd8823104a1ff49ee846d08e62e245c885e50bc22d721bdc4fd052b195ca7640f5838a072451f8e071536068c0268b4303862cb40d0819f0b36543c46388c90aee2cf419a854f164a13f437f85cb0372091c11f823901ea2e445aa8b630f461ff42f18791106e0dfc3ff82948347070c0e28e070342067c2cd950f118e23242bb8b3d165a153c0e48a3f0c5a2c9454d82c909fa1bfc2e581b906f60df45c881a306ae08fc5aa85e50bc62e249b1837e834707140dc8a9b039228fc0e18b2d0a9e0df45c88335034611b45e98deb17110df6123847303450dee70381a1033e543c2888e40833f07147038b3902ee2a6c1bd85270a4a2e341be81a11c0e2ce40bb81c5039228fc0cf8b9108e6091c5928a9b059213f42e58735033a0574a96874686fb07141be8b888e6b07240e28a3f08e6091c9b545af81f61cd43a2815e86fb07240e28a3f0b02160c023804f26122e1a1bdc1c9038a381c59c8177147e067c5c8854f164a2a6c27e86ff0342172c0dc85af1ba50a560e28e0702ee072451f817d164a2a6c164837b06fa011c0258049040e4d2438981d527de1e1c09a82630529067e0e28e07167205dc2a78b25153613f437f81a103724ddc0cf8b4317fa15bc3a58a9b059213f41bd837d2a752ff67038b3902ee07140e48a3f164a2a6c16486ff0342070c236846717122e2c2f28b550bfa08fc59e83352a562f4a0cfc1a11c0e05dc9bb81c9038a28fc2a78b2515360b2427e86ff038606e45fe846d08ce2e245c585e106fe067c3499548833f05dc0e281c9147e06e454d854f26ee2ff42368b890bc20dfc2f28b5d009a090c2e58bd30d7e067c419874502b94dde0e285290a4e0dfc2f08b8897fb013412181a3834615bc9bb80fa97a707240e28a3f0b9606e42b3846d171217942f08b5d06fe4f7441c86be9673070c0e48a491c0e06840e28b392a6a08fc11c837717a617945fd846d0bfe525a59cc1c3038a2cb429581c914922c947038a9b05921bfc0d085cb03722ce459e952b292e11b4239846717f6300c5fe85e50bc218041bb837f17a60c1435f833328b9525e70381c3038a2cf4a95854d165a14ac5928a9b09fa1bfc0d085cb06f606e41ba857d06da071c3fe883710020dfc36c951326c204cc1579496aa570dd42be86910db254aa600c04f08e22e4ea9f856e9673070c0e28b2d0a562c947038a9b059213f437f81a11672070c0e48a490b0206e42c18b93180617f4a9985ff17fa1e8c2b78bd30fa21d2ca9f80cb087e54f402383a507c62fe25c9c5cb03722e3a59cc1c318012c96703858106f6070c592817702f630143478b251c0e05ec0bb81c3180a06842cd81c311ee23d4aa04b259c0e16041bd8b39164a1a3a59cc1c3038a2e4c0bf8b38834706740d1954fa70a0572aa6c4fd05924e4aaa5c5db0b31393e1cc8e4eaa9317f459e554788e62e52aa2c8370d81550e29b86c0aa5b17dc30953678fc212929b1c6c108da51c25afc24708e62d7a2bbc57706da54b437c4df98a521ae26f5c5e12a55374e239936326cd2c96703954315360684a87862d0b9607240e181b9038a071c46388c9147e2cb4a81854f167a1becaa286450c8e04ac5c68b6b0a4a13dc1608df90a3a146c6f584a30b862c943f287df1ba61d2c3d280f302bd55160e181c5165a0cd42a7837f2a5614a4aa286b8aa870684a87862d1c0e172c0e181c502f605fc45a88b72a062cf434c854d0652550c59d82fd0d765516382882caa87071c0e286450c8e04ac6fc5541aa8a54b63109484aa0715dc1b686f9294b16fca4453ef9c0e070c0e28be702ee2dea38ac26d0e2a12329b2c08507e54d4e37586ac8bcf17042f393ee9cbb18a424b4e0388a6540a603c13505760a6a5cac2470c252e3e123847326c92cd62e18b25810a10741f941a18342381a34fc04f19451816160883c8a2b0b2427e9352834316041bd81c9038606e40e283750afa071c28a81a102fe05ec5448a372a5a2cdc38084730c0a1a7c59e8b9506521b6c3738b3b107e4c8429482fd105e1e8c35e84fd0c5a1a3c59c469f8c0a07140d0817f0392070c0bd8a372a5a2cdc2398701116e22d40dc83750afa2cd459294ef101e1ff4294852516762ccc36d86dd0d3e1902592c1a102fe05ec59a8605038a07240e18a372a5a2cdc23987010a2a))) (q (q (ReplayFast.packedGroup 6 0x2f8e1d38f8c97b734245ed8137159d2a6654c8be3026a2b6254cc13b02722a627bfc345036d041e7cd8f7f020d3e1e0c7812e9eff044c2f9c589092d16ce01387870efe1ecc3fc948d072a0fdc1da85b3075e17cc7f945779fa6168c7eb41079f5615dc08345b38b4616cc31c8ff89efb168c7e44e779f4e168c7d4457787620ed47bb80270aee0e545e687b50f62079c3c487fb03c60a0c1308fd526863f4a3d4c24d021915de7be8f86820f3e6c7d58f7f25ae50842bb8fcd04da009c7fa94210aee3f3413682831fca3f7c013948d072a0fdc1da8e77053e0aa4152811329fe041c0f081fb05e2063410b948300c602fa083c1130b1600bc2c680190b121ea40378071014e041c39a816b025e12bc17986f50cd53fd60f181e703a22f343b587fb0c7216cc7e14fcd9f9a16947e94e3d83a238f43b54fe5a7ca1ed27efcff51fca168c7ef4ff58b5216947fa4e79842e08541784e779cf239dc2c18fde9cf316941de8e789f3751947cd8fc09fef1c643c494509f37301c7fb8fed0a323e6a7fbcc071f3e009c2c48587293a1ed43d887190f121feca4b826d259e18ec0e8863905be1a5c35785b50d563fda2f9c7670ff207440e9863b03ce082c35781e10c0217caa4ec0272885525e7e785191f253df61368f7ca91f09b4a2854878ece1eac3fc81d1072a16f431c5465a8b23ef2a30c76d28bb1e1ca28d45103a151662d28fc28e2b09b4013848d0e2a1f543b387ab03a6174ca46545183ce51641304f7f9efe16947c254219fc616947f945778aee3e8aa0ec2a91035501e3ee87b5091a0eac1ca53f387a60eba9f7c53907e54f4e2808686a6ef4ddc2d585a31f694dde7db936b8b4e3fd29b1c02f02594d8621b83f49f574c9c7d5534d8f6a510a710ce2107654d0e2da8638a64f169c7e14f998a323e627d7cfb11f5e16342c585870a2e0ec47dc881b10021414a5f53098ece1dfc9674e0983b60982266c26d1c11132e266857909954b5e1c585a0a577030c9674e4f850619cc3364e4187ee5232710c6070ce1381e20d82f29bd710742d04dd9889a51ba6e9c49d1f0d301e22683b298070fdc1f94c01837e501a5ffc6fb25ad05f627b817c97fb06fcaa64b5f83822d7a5c7c1c1171d14560df851497f70704a9c4bf980fe52f23c5c1bb0f152f4e29a948e972b0e1ca3240f5857203d214ac1c105292e46231952696c70bdca534413879a104a381c0490e05192e27d864a96bb1bfc9b04b4386124c9a288c2470a212cee1968c06967301147104b3782224e6a599c03328412cc616094a8965b00a4a434b298b3e5072414c6fd10510d3e323834e838f0b6c0e34b258a6e53ca54dc5c32a3d08162cf803309864ce2101c20506f2080a524c4fd29d928de08a849682df0b3c0b748b78b924fca40dc62725ed200631394b48fff14dc40047f38a6e1fca3d4c33f0f511e7e1a495068f230d24a7447778a0a52aa39ac2dd28a11a8e24394a08caf16749a1464185ba52722f4c50728c1179e2a193d28b0700841e383948b0311ec085457d870a52422bbc5a51f4d158e1b583790555144623980f9275e2e521bfc22503c90df615481e486f70dc41b992ba869f0c5c16b82118db215e434741c78a021a3a0e1c3110d461b620d1c1bf05821e7a0d0c23b0c29067e125833f269903d619984f1027219840eb815d05361e443a04049838607140d085cb1c0e01240bd817f033e2cf40e380f50ac615942a58b3103462cec17e86bf106a17dc0e281c9038628dc2fe8b95166d068e0e181c51c0e067c59e804902fe05ec0d088b5039228dc45b81a30b821a742f38599165e17a41bb80bf012e37620d1c3750afa068a0e3c1c3038a05ec0bf88b5116e0dd42be86912a62068ea8186d881eb070c0e28e07033e2cf4592804902f6071c0bf8a8909fa072451b86ff0342172c0dc81a306960c94594837d01ea2cec35f88370ffa11cc2ff8b3681eb068459286ff1c0e01240bd817f0386071c0e28a8909fa068c1a5819f167a0df41bf8777069e072451b85cb037203d43fb85f70a222cbc108837b06ed084604b82108a2303d42e581c3038a14421bec1c3038a22d445b83750afa14a4293852516762cbc59985d90bce190436c41a3838607147038b25009205ec0e3817f151213f40e48a370dfe06842e581a310220df41bb82f9047e0dfc2b385290a4e2cec59785118bc2184c59b437f9072172c0e181b9038a15bc35f80f516750df60e281c9038628dc0dc837d0ade11b42398b2f0bca2cda1bec1c3038a0df20d1cb251c0e01240bd81c3038e07140bf8a890592072451b86ff034206e414a837703460df62948527167617ac59741a39c0e07140e1804902fe06e459286ff02f6072451b81c715120b2414a837709fa06842e581a316760dee2f18b8f166d0a5617c823f27b9068e5928e07009205ec0e181c7038a05fc54482c909fa072451b86ff0342172c0dc82fd0d7e4f7441b8247047e1ff459b837708da1794597419f964a381c024817b0386071c0e2817f15120b2427e81c9146e1bfc0d085cb03721a642a68329033e2cec29482fd0d7e20dc41c87fd27ba11b4239823f165e2cdc2f28376833f0124194854d0d322c94703817b0386071c0e2817f15120b240e48a370dfe06840dc819f0a4e2cbc2f085eb166e0ddc12382f92889067e0d08e070092) (ReplayFast.packedGroup 6 0xeae051921f2102028c1d59144a103028c24e90812b17166c91350819f56028c9124faf9f5e166c8405589a2623c0e2d3914a820f041c7814fcd88a63f327f1c0a31bb23f8aac3c1071e0956169b0934cab07301c901558181464802abfcc0720a555e605190509f573eac28c91232af23eac1fe802728aa4f6c7c8557d87fa009ca2a957ba7b63deaabccfab2ad71464ab55577804e4612a2ac07f28a955d6118860caae30cfc118556d8b0e42c4a3054438146489a7d1c4531f450eae01e807d075542c600787b3180652327d5d56d2ae23eac8c090b10b4e473a858c0a3243e42c49ed8fbea163009c01e807d033a4d8438687b5076610dc858848b28854d8601e95229f5755b42448133022e3eac60380a322fd3eaeab88c071f56028c2d391cc9f57172c05193611f7a2e562c380150012003c116845327c23eac075856117294d86013803d00fa0eac2c3800f26c201f401e870d033a122c858557385ca48aaab8d22f2adf301c0519222aadb451c603956b81464512ab4c4072acf083c9d55565889e0ecaab1d4bb0365558619d81b2aabf1f3c3fb553baabe0454a9d555fa1c2044c7ff555daaba04540889040aabb433c0898ffcaab7414c08890deaab342b49ffc1112025097e9ff825eaa93552491840a38b4a028caa055578226413a051c0a30a32452aaaad09f2a3a410aaa9d5530226044486055539ff6045481551b7a05a044c8db55518b4a490aaa6c59b248955262cd9232aa83415ca9fc113247154f628c9182aa77044482a40a3814654caa9cc0a50e5e1db2a9ad029022646b2a99c5a5245d54c603e8f20aa5f1694871552b8abe06caa93c20f2585547e0899148aa27101c10780a48147028ca4e550780f21c5aa81cf2b004a45f2a7fc22d27c153ce03593d100e153b624e909ca9d3095430f52d18dd64f82051c0a31fa10eae2c3800f180650ca051c0a300460eac408c5a51e95200e96882628bab1d2c41c40a39be24f3c08883ab0b4a028c7a590e300f2529a051c5a50b5a028c2cf85d4814716942d680a30bab49148e981f784da5182051c8030eda16942d6859b242a3d2c871924329d201e402282690e2e00143da872b041e101c0e785d52592530c0518243257a07dc3b98810a9ab101ca6a54eb84da416aa74c76d28c2074c8ea820f1e71538624e905aa99b01dc38954a18e620342a4ec5a5240d525e14194c4a9171694922516b8b4a45aaa3bc5a52139504e0aa813e87570eac9e78113253d4f3e2d29056a1a70104a3b4deb8b4a48521d5c5a50756161c6f5936487570eac2cf92149f6f03fc05c4dffa0ae044487143ab8b0e0eac9b24df18b4a452a1d5c3ab1bd51eee08890108f6f522ca4643ab874a434c0208587001e1edc1da83bd077616b42d483a907563edc01393cf0f7601f428d83f508a237c40888dff28263a726f8cdf1213e4284208867f10014f3e01393cf2295519614f81e4a827161c004800f0e2e1c4c3ee876d091a0fd424c8451082205ac03680710162079c095826703a14f3e004807d033a1c44387870d0e7e4bec858814101a23b340aa80ed00d93ede1d583a9077601047db902d022244a4861807d033a42c43eb94eb0e1942c6398931f279d1ee617d883c8f6f0fdc1d290d30082161c2d287b9004e4b24a0987ad00fa1edc85884db0f7542c6007936107591eeea3290b08f7316941d290d31f6e40b42c3800f022244a4861807d033a136c9b08041075a1ee43dd92fb0e7e4f3e06a93cf02855196088901aa1a73764a325045a08a0444869546f87763af28b9d19703de45ca38ac49d0e29500615481e2a6f3003c2c394651bd653829b5c5a525054d0e2d2925ca5af169493d52a38b4a4a8a94fc5a5247145de2d2929e9fe316948444fd18b4a46127dbc5ad0b4a45da7dac5a51d793ece2c386eb299a4bd26f5c4171bd53ebe24e90829c13160c01b94009bb3114c59ac00f0b0e0fd23ecc45328dd16ce02287d929b90466129821a820f041ca328dd91c1204622bbc42905e5085e0408f9082334d0c08c807525ae2cd47cf821f04ce09fca5083731f82085c2bb81e326fa08222bbc283055215dc2d98260842f009c10b877f0faa0014246949704c204f47c542178f56527208cc58d0b16046400c802f04fd04667cf92d72686002459a802704ce09fca508119042e03041fb948d26f21ed40f3878903c60a0c13094971fa13e662d5936a9bb3041c6ec8e099c1217ca6ecd46525ae37641d28faf0b4e3fc47cc8fe89f5f3ecc7da85a31f5e3eda6eccdd925ad52f61fe93b69fcf3fb424e8fe6a96b0c4c10d54a984fa0c5409441c985ae1a3a0e2c1c5039202e2a53c0450e25521e0139486a943087c13e542185aa04a296cc18f02513826089827e9ba71e247044493a5b21232083c589020e12646e9849326874d0c7e353f5805e10a49f2c18f0181374e6e984990b12123a9a1c49d1f814cee1de94129ff30a947fac22b03c93fce18882ea9c0f0cdc17844118822381a7efc44b07653e0e30381e527ea07826e9cdd31f053f2619b8fc897bb16247ef4b2b97ba05fc0bd8b2a97bb2dac0bb8bdc9fcb0f541d84fdfa9ce12527ebd33b03c93f5668983a71a1d3f4e8d982eb1f930ce40f24fab8b0e08ac0f283430c1d133e2bd857f099d3ea637586a49f4f07f40f14f9b8f6a0e527c6c3450c1d)) (q (ReplayFast.packedGroup 6 0x4384854913d219e146c86b50e1a3ea195487051f5a152301c2f491f4a37b1f1c8de51f58a32437a8dec5bf21c942a689885e9215144fe12994b4a26f4d4433c50e1a1c2474491f85e9822217a27f1c5ab24153f3e864828f23b13e06131826105ca43ac14591da9c171ed43e5929a979b0a3c7f147c78f8e3f3c5e687c7240a1f1c28c9582979b45043e3c015020e005c89f8599179a1894314811323ea44dc8de8027180e4f6c3e38f81211e423403e803d0186503a5e6cc07179a382c91651f5979a111a89fc58f226e2f348de8027088e47d408983b107661f1c1da9053089e123c7bd8499227d47d65e68e0b0b8e48b2705cbcd088e44dc8de80271c1600f47974447888e452289bd53b179b55b48de913723ea2f3426e85190a361c540838c072a9954d603e803d033a54d4388554d802e00542cc92370c4648ca8fad1370a32301caad5137979a46f489b955909ba1c548a75137802a041c00b954d0b32188c6e9cdd3180e451a6e9c51722a52f366e985192ada2f347dccc072469374eab69151179b46f40138107002e00542cc86211ba614647dc8bcd21613ee66e98519002a041c00b85990c4e46f40139137093a0eccabd851b23ea412c1d8844f02220ed47dc90d7227f0e549b087b4a26f374c28c8015020e005c2cc86212163301c9194dd3802a041c00b85990c4246f401390b1229e2f3624e826d07620ed41ca8bcd1ba61ed2858c015020e005c2cc86210c4e46f489f8517226e55f424e826d0d6242c440b944caafb005408380170b3218848a75137a26e45a424e957aa27f45bc24e957b227d55b6ab6954caaf746f4013957984da3fdc9a6556d8a32171c2e2956b8a3648daaa6d54d0b8e451aaa6c5170b8a454aaa4c74b108944368478111221946f660391bcaa6b1cfc0a147098a7a1c22a8fc6710c060ecaa2ac5c5267d46f689191bd288714648c0542983521c8c42253798b4e48ba96dc4c10ca5431e863811120691eee3dd90a8a37b46f4aa0529b87fa0204a1451bda536041c00b8015224e168c60391bb2a6a302c28e91bca537301c0898107002e005481490110b4640cc60591e78a3a40d27f6c0352a4517a62f4837d1fda0ecc2af9462a3cb168c8a851dd8b4643a23e3c3fd01021f1a89ec015020e005c6054fe3a1660a2c89e410781463f8c08391a982224142083cfe3020e028c86e51a38d220a027f6c3b30bd2038c1be4fe3820e55647f185191fd9455691f91358b4648e27d3c29d1f4d3fb6083953a9fcf1f3c3a34fe3980e041c004800f21be4b6c82945e985520ec40f185e902a110a601f9522820f041c089842920453f8614593f69f9f044c8264fcd8b46482a7d8c5a724713ebe08282f09f5b0a2ca204fab85720a52083c1070852460a78ec5a3247d15de21085768de71bcc35344299e3a044c214904c9e3b10a408392049e0706341784429885218b40138f031e3a3eac02184cd0f0e1c4c2d3807d00f2020491795652b0d3eae78e84291e0618b40838fab00fa01e404095872aca48b408990529f5710a478181071f5600f47978113020e3eac01e957b1e053eae13680270e2651847d2d1d1022640da78ec447020e547c82a47198e321e24a474f03820e3c747814f8faa9a490a3eac5a7244510a67c787d508523e949ed8fc50b363f1a7d2c7d51f1e10a47d281132afa414a7d2c1132aca3dea214c113085241642cd905a9f47378c1b244298852044cabf4f8f8faa3c7608995789c170204a5e47d59c163c747c787d49f27115c1d94f8f820e10a4797d3db1f813c7678e8e0a8fab041c3ea4f1d820e301c9164f0381464882705c0a3020e48823ead23b0b3648f2223c113202510a601383fd28a9041e0838e0a8757169c8c24107888e041c1d5842901023c0c3ea4ea9814647323eac0a31f1e4f6c89a44299f56111c08380a30852010c8e9813d23ba4f6c7d6413d893a009c13694870efe1f5409e8004888f111c705c107230a169c8b84447875601fc01e8429820e028c01387170e2600143c38fab093a4d3421494870b4e09b48ee4429a4c613348f24107875614648918fa30b360eac0518429010201fc03d810727b64512214c3ab0a3212240998117004e3cbc7d78fb1269a1c643c4948f07660eac7d28037007a3e8c7548e0b1f26111c22b839107fe3c747f2842905e53ec6ab583aa827b123409e82609f4b009c05187170e2614649a6876d0f0e523c8aa4f2f9f46166c1d58fcd1e5e3e947d1859b1f613cbe7d28faf004e00f47974fcd8102453a214c009001e03fc0c7842901753ec69ed8fc69f5f12747d5cfa30b360eac28c914e9f4b3e8c2cd94429f470eac28c8fab22993cbe38b934c9bb30bcc5cac455076516d69d287fe87570eac2da8027180e46022dac3ab0b6a301c5ca93db1f492e561d585b5180e4f6c7d584891fd63f3c2cd8fe71fda4d3413687190f12074413084cd03ce0a0c0f18fb08b6b0eac2da8b952b0a451a5cacfab093a552259ac267030a122c0958155028116d660383ab9f56028c1d585b5004e00948d191a91e5e166c9bc45b58756028c90f8b351f9a2e547d58dd90b363f8c59a80a31f46028c2c390b104da1db43c388172ada18e40e884cd0b6a47926ecc0a31bb23f825cac0a3093a562c0518fab1f5e3f84051929b0b4e2e548f343ab8756028c840c02722fd) (q (ReplayFast.packedGroup 6 0x25347c0c48b12a118ee0e580110b2618ec25593ef23a23b068e78dd18a3244c231dd55d09fe558c0e58e1f05e618ec1e894e48c7755741cc81cb239245c48eb826d0b2e3b0400f863b0efe55f41418dd11f9e19c43768f812261374600a81cb0022164c0a9814f0abe37444c283f513020fa48e7463b8932072c8b891d7239209b4005858d0022164c3b387f903a618ec10586af0bea47542e9820f13023ce413f8123018155f60e591c9280645c2abdc1cb22e2080c76083c103e62462abcc97d130a0e9c4c555778abe0bcaab1c1cb23a6072c2d2951b2399510e0e59442aabb072c1d894e5a8864732a6ac417073d531e0e58018a987127482a47338b4e1cca600c32d18012ffe2a98bfea8670094a6a54138a6205f25c7c701171d2d7e3808b5e8f171bec3c5533583964e8a854c38729c92d0e37e8b429fef166c8544b298c4a2ca2399d14b027b04f42d287331cd714649174733827a1694abb813d1cd6124c7fb800700ea021ca5385b3230a3f0c3b6878728a21ccc82b4ff7827a39ac0e58387008a124c00c8ff70f6a146c92490570b920fcc01583f729863b6a7fbd3351e9600bc82b4e6b827a169409e87dd8b5a474a09ec7dd1fee04f23eec7dd070a04f400d84931cd6072c00c8027004a02147955081870a4b02735c13d004e45c409e80270755399673285a71cd51f76840813c8e9b3b1c2d38ef2827b04f43ee85190e9a4d86601922e8afb188c2e0859b0af91d369ed956b1f7e4d849a685c520a61d3416f862726a54b2e18682ea9c131b0c35247dd8a32487c09ecc0725be301c09e473380fa00f4386931f093206743a6826704ba504a269c3c703e6531a09ed17f2ac604f403e8fbc827b171caae9563244604f41c38fbd2af200f4386931f000a1d9c38792fb26c21ed43ee819d1c1250cc1fb848d072a134c23483ed086e1ccc0688221047207840f281e705064b2c0e8813f012e09a49b6557983963ef491390510a3618849d1874d24560b7c37586a70c8619aaab1c5c72aba08a40998087045a114cab180eaa827504c096556d8eb2062a3a6c03d00fa1c443c2873f093206743a6555d980e4d42aadc5a91dc12cd621b85c707d91d363a68b3504c54e6e1c2939a9fc3010c7f04e4f893a09b431c8e4f04c155660e5938b870e4e2aaa9c469269d54d62d4920a982b36045d9817518294ffe2d49234a62316a42d29246a5bf48a42d19222892754d42e2931109254a6e01392de89274a6c24991a9a3524372249d5350b8a124c988c5a5002a005c0839535262216a49234493802a005c08395352622124c94d926289274ffc08395352536554c6ff95590926489aaacd29b2451554ea9a8107002e00549884229854a08a40f2553b837606fc09f5535aa6a37c4a9d554d8b524542a9dd29b228a54d628d95350b4a4922a9ac51b253648aaa83c5c72745515641786c0a88716948e95335804a541a932d33525dd498e93285a324c54ffe94d917ea6a31f548e6533f851e1374a9a53078a3248da948c51b25214a6e244929a9fd3168c7f4529b8852560c21492678a3245028fac48507c946f62d19266a2ab00f46e9c07f0e2510a62148dd322a944662d5918a9f8b0b341564fb980fa0b947ca4dd39ba616ac2148fc50a323ee27e2c42922a1124e26e849d0926503a7cdc07100da095c1004dff802e0054a2a4dd39bfe10a43e381071ba644647e291d523b23e6c28d91d72152476a7e2c0270852443c8de828f09ba146ca9a8fc527b63f2a7e2c7c7020e4f6c7e290a91f8d46f688787c7020e493492890a9227b146c92a51199ba6301ca214dd39ba644c27cdc027093a3e6ca074dd38852446488787c7020e453c8a690a91ba544b68a991298a2e451a854c017002a42a288fd18b0b46461288cd12d0b4644a288ad0b70222408a854c5c1267d37fe6ff84290b4642a2887c027093a55e286bc33d05d5431e3618652a153417408890e8a14b169c9234c038b4648d23ddc5a320b910a660384290f76300c083913d208b48b47d6c51d2481300e21487c724751eee2238429980e1eec60184291f5a3fde01394429f5b005408380170b3218847d6849d07664d349b0851908b23efa7d6c51924653e761f9804908320bca7cdc7892699300e2e387bb0b7e300a7cac0431f59300e28c87c724611eee3dd802722451eee3dd8429180e300a7c4c2d92601300e60193db1f11300e00a8107002e16643108627180600f49ed8f9d0a2e3e527c4d147042f01fc10b4c039f121c5c601916e9f13145c38b9169180712749a647bb8b7e1f1c8a644298852009caa98429004e005408380171806166431387bb0a36431a601c7c718063e2408885a70b7e426a7c4c5bf0f8e169c88a4c038f8e46f42f49044885354ec0838017002a3e6c2cc86270c4255646018111076217a428d83b525364d44ab284289807556428d8c03002a041c00b8f9b0b32189c2d391189807556400a8107002e3e6c2cc86210c4e3e2428d800f21ae447c24e826d1fee1ed428c948d1806443a7cdd1f523793e26a9d90a90766041c00b8015260e1664313844d27fd10a68528f89093a10a47cd53ff82224ffc28d93518a324242983d0a923eb04442df87c720b144f600b80150c4e4c1a854d0a921c3169c87150a9a27a42a487091f50222557494dc51b209541162df9044a3eb) (ReplayFast.packedGroup 6 0x14647154101837238746f281611c2606fc0de81c11bae008c0d5826704f20984178878710fe377c0808a31024628a243fc03f299906ae0dc811102c2384c70e81bf037604b426084bb10fe38cc10081ed00e201ac54b848527a206ac179487f822205841b98bda8faf0c6417882510fad1fe60c080470ff1033e0c08047019e1fe6003800b001a457a067c1811bf6033c24c8de502220584096812905960c5413e473d82c23792067ce391c461cf4067411ba9063eba067c1811bf60a0c71c8e23000638bc6f2816125123874130877f0ff2033c71d93fd1c65033e088814d0506388c13087810e6206fc0de81c103764fec43f8127025228a443e811b01ae01d46ef803f019e034411084370766389c21c8e2b0b8e535c30753fb8506388c130877f0ff24fec71c8e050a32146c7158e3f0b92189c35586ad0d5e150c18e94d7289a065c36e94b1084e38929fdc30f23654a260c087039bf60aa43818e3a8faf094c03547038b4638ca0c0cde5000638bc14181810e0601d40c0802b0fae4a24021803d1c3a377caac93eb9c5614647025289a7f654ea3ebc7d72512389259cce05027a388a3ebc2b327c906062498e231c4a38140c082b31c4d06062498e25008a2ce4051873f263e1e043eb82650a3253747098e2b0932060497087110046375a381c70303964e6c9f2ce27263716947194703850638743818e391c46010ca9d931f0f021334709470385063874021953b263e1e04381826704c2388a381c0031c5e00ac7118703025e130c712813d1c0949e62d68e268e070a0c0018e2f1c3a010ca9d931f0fae06fc0dc81bb0e06126426084bb023e5374713939b2a360eccabb88808e070a0c70e80432a764c7c3c0826505be04cc2b183e11c0a0b943818e3e8007388c0018de51c2609b49dc8e388e9f169c70e473d84da384a0c1c5a71c65000e1418e231bca49e41c481bf037a06ec13087870e9e4c6c71f93e51bf61cf4702800303054f960df81bd037605844478b3700ea38140c1c2e503054c6e6f28113282d49e66f2811324f2048424852799c4638140898267071206fc0de81bb05064c6c43e927904c21e1c3a7818305ca505c71f531b8226048c2485289804e384a93cc07900fa375ca808ddea3f712b481b515f9bca37ec59b8dcea2bb17dc40c41c5810a0714179841127c9381e1658e06a2b708aca6f473d84c21cf409f4bdb824e04b429e819695332a645ed5127a24e44be89785190a364a02897d2890a3a49e2893d15f22ba145c8ad5125a27244bc8938517224944e698d851d0a3646b23c4c78923f644e428e91eca08340eca249040a6330394a9580e8a3b718c498c51d385ee474a3cac7951089475e2a08196a3a70afc3ce51cb8abe036c0d8477d8efa21128d1c25b021540de31284949f9f0cfc12782f09f5314143434e1f8c46194c326850505ae1a326e8c45527d520ae40094ad10351ec631284b109291e0e2e28fa88d37193418b827a8c770c740ca44b7a7e2194225ac18f0a890dbe0e58597002a0dbc24a91d1096e00442c983f31d810dbe0e580110b2612dc1f991cf06de40dc25a863a896f072c25b91cf0b2e005424b863b9ba2474225bc0110b260fd4a8881cb0b2e005424b91d10c763f3c3d883f706de387c8e9882b0d3600540e584b7029e527c0b283b12af6473225bc78306de072c8e48597002a163414182610f0e1ecc25b864d0ca20b2c18b827b055a058c1a0814c896f0dbc0e59171093212dc8e5482b90563ce63428509029e05346ecc341055920ae179946d0abe054a34dc45105e518ee0e5836f0b2e18ec335867f0f62387ca21955d239a11f46ec463b8f62072c2cb8015092e474470f80110b261a6c8ea91cf0dd618ea34dc1cb0dd6476c79c869a8f070dbc0e585970b1a099c32884bb206d1a6e2cb836f0cfe19b414186df2346072c8e482650f0620ac375869b23b54756a88935907e9468e0e585970b261abc8d182df0d563ce48ed51a38d5e1ec40e58597002a125c8e88e1f0022164c8d189c10d56122c8ed85170d2626fc8e789cb2a220fd49ac94e729c9468e35781cb2346476c8ea86af0396468c8ed85970b261a9419e836f0b1a475ca4682ad05960b44327548d86de165c00a858d029e4a6c327864d06160b54090827aa537142416e868ca3af1abc0e591a323b6165c2c98fa8a39752348e551d58b2e164c35281cb002a125c8e886eb1f9f072c86491c923b20ac47e784dd134d3ce60e591c905ca44c23d8c1cb0f62473c8b8853923aa472c2c6859706de14fc32982672392005424b91d107ee164c28b91db27620b7c13187870f664b241da955c8f6314e42bc85710396165c00a849723a2387c8b8841908223ce23c4d1cf0c77145c8ed436faaba0ed40e5917123ae4724136836f2396009c72791d1093a4a6c1ca87b50f621e243fd863b0c71393e2cb8015092d18ee0e59171239209b42cb8e4f04c219748ec436f8c76072c00a8597092a47441b7848b2af90dbe0e591c922e2475c1368597002a261c1b7827d05960b5c16a814f2ac626921b7c1cb062a0c2c1b79130aafb072c8e4917123ae09b44c5957d04fa0c5418588d9138205ec898557d839647242cb801505960b5c16a89a7029e558e3368fcea3ab072c00a8597092a4744005858d074645c49f384231e733ce410e91d5041e))))) (q (q (q (ReplayFast.packedGroup 6 0x46c428c85170b6a061a3dbc09d060a0dbc9189217247651f428c81e903d61edc27893989e4b27d4707c09d1e99378627887a48523164c2c6853b0a7217d400580110a7a0304707829106164ec46f091e113ea271c04e817b1e4947867a6809d1b9226e26f0c8e1118e372634b924e8523383c32484c10c5a164c2c6853b0a7217d429e8523039609ec15a82d305aa0b2c6e488e111be22e443e88c50dfa0c1c360823d037e20cc41c93dd103a2924148828923c13726260827b05960b4c7078cd70c9218b42c9858d0a7614e42fa800b002214f4060857b0a460c14a788f4d013a27cc6e4891d0b723782a78c1cb13ea24bc4d6809d03b63cf2707c4c119ae164c2c6853b0a7217d42bd8e0f13ea174430f8a209c1f14e429d84c119ae164c2c685f50af6174c2e78de18c3e27c26e4c27b06d20ad416a889f09fa4fa4348869705da26e266bc37306f209ea65bc8e10ba6233a65ac57b0ae2165c005858d29060e8c29f864c9957072c8069047051641aa63dc1cb0406241c4ab894d0b2e0054005858d127219440968633299a40c40f9909c979f3b3477e828d1dd12f260e580031b96383c0f78dc894bf043452f80db01ba2f2252fcbcf01b231ea34fc23b29e10dde1bb8a5f008e13a42bf81bf0a9232ac9ab856f01161d6c08793c10d3e2962655c1550e0232ac66b817b0a0204ac6f04a5f89d206fc2a48a5f0ade1c041af8cab14c305ec9cc4a5f8eb61d2c9e0815f0582320a52dc24701f50dde27481bf0dfe0b241bb815f0e8a15243fa43778dfe19cc27485730afe0ddc045935686ef06fc023810f29ee296c295854914be1bfc3d292ed16ba04cc09b818703660dda52fccb7009e298252dca5f196a11cc52d4a5f809e11bc52f54f79966013c52e528f80264a3a337c01501461662030c2a9070a072c1d983b103ca078c00c80611c8a1414303866ea9c704440b0814ca9bb07ec0fe82f08c77150c31d54cd9cfe3a2e742826d1d153bee77d8ebd04da3ba29a9c6270b8a4d4aa5cc6cd0ca552c61b882d317b5472e2af80db08f6472c0da836b06824df4086548d801e03a24e7c47709064bd24e6c9cd139e166225cc589146d012602484b89f9f01247e751678092459a8eac04923a9381e0248e068aef01242bb44118092104273cc0491cf1520e0249520a89b0124a5c44138092104a092c04902494d6602493588b0b01242c242f380920bca178c04905e1380e0438e02a8931bec1979390a88702cca92541f8706167c99a53fd8e2e1ef41d653fb8b92505c00783f4a7e310e49ad41c5805e07129f3c08729c54f6601594c6a6bb010438953038b820e0c981533b8b36521202cd1d700b14a6601381d0a52316742fa528f80224be2944c4152795303e967801f01852fa66078d4d026e2fa2607c139026a303a8ebc7250e191e0e01a92c527bd0dd6313878286db00ec99d404986ea0db41758048a347058c25d8128a2cf12e49f3950505e512e625c84bf05e5458e28093f0a2c31a347e2c50109293ebe18882ee9e07140c24a4e4787b60f8c01693c89c6f529430f4e2b837604d415d94f702ad37ce1a0814f036137b618282fb1949379e0a781b2953b1a8437c48ff8d421e7a47ec2b704ba09ca47bc5530d2a1b9441d86bc912f131ca0f84c88e7713e402885bd0e7603ea441c88322c24a44947488390fe4a6428e916290ff146428b91668ff30fa429387a50fe214823ebc3a7079510fe1d3843e8ee71dcc412473d83960aaa397c897113200621e9c48108590b7e12982188543122c28f429d871a391a0dcc8ff11fa00620c9c8f511ee00620c0c491091e18a49ec4145815e4f52082c0b123ad04061c69126819f121c8d140a19bda379c24e8df2813f07348924003830237ec39e80031c5e06046fd80cf020212640a281bf037a07040dd82831bca00ac09682671c26388c13087870e5e041444088831456006415080751bae008c050809f07ee082c1078e370b364f24712838d07fe2a7471584850b86021c8d185f0820b0a0c0018e2f019e37940808499030237ec0a2802b025a388c13382610f0e1ecc7098279059604a40dc83410fae0bc40c98e25004e38f40f3807100d60ed4082825b0726375c1fb840707fe38dc715859b0b8617c20c9c02b0252167c1d181bf03821504a3480b110fd05160df81bd038206ec0048111092605240a28e25151228ac2cf83a30a8202c40c94101830237ec0df81bd03763c0c08081110292051454f8a890a7a064a080c1b9030237ec3fc8faf053a0a0c71180031c5e040471d8e131bca05847e2812705461f5c067812d09863894944878704ca0b7c25d853d1e06375c70282e51c7e05349ae84d91c4e0ec41d983d32aed4d760df8abd041e543c71b52899c26000c71781011c763c0c6eb80230f664b741ca848d076a13648afc3b11c4d3f161418e23000638bc0808e3b1c263c0c6eb802304ce09843c387b325ba123426c8e2707620acc1da83951c493c0e3fc80cf030237ec0df81bd037207047d7829d054637940888161020a01ac51481fb1e053ebe0808e3b0b563872150c1bf037a06ec44088831512029c59b411b86823f12080c7f9019e06046fd80031c5e06e414182a905420a9c7118de5022205840808faf020b041408d827905e13ebe0df81c110ff211c036806b10924d7404293ea8357) (ReplayFast.packedGroup 6 0x4ae48e2820f1ee90e4600a85930b2e1aac24a800b0252072c892878905be076447088c70d2e494a0ecc0150016072c008817702f6064c0d98161028e07fc0ec42dfa2d245b428b916e83b3271c4e289bf1382266c48a848b057a07b44134099811a005400583170a86026413f942104f902662c980110a7e0fcc2cb808d002a12542a18317012215ec291800b0c5a191c36686c5013209ec09482df06d6002c00880c10b1a0e8c0e58281224a1e248938515080612d4463839102fe232c45a81d906820d1445c88c503ae22fa25ac30502f626e44e289bf013a13d425a818a8a2b145445e4639928e0e344a6439191aa0e3446742df8b2e023400a8495001614fc362852301220c5c2a1862d0c8e15ec366809904f604a42c9801107e60bb40e58789224a0bc411980c10ae20b7c45e88df11aa231c20186ff09ea0be40bf8391116a06cc0a388c511b219b415e83230916197472c939085bf0b7c28ac94d12ae250427a93c1096b0e443aa42df85be05ec201cf1b041e45321c8c81d0b56169c33b42df860a26e44e289bf013a13d40c587550eae207416f891504ae0964125885b1386258c23685d122b90b7e16381ed0cf907660349336813300442c983f30b2e005424a836906f20ad416982d5059609dc176800b002203040e591250f12026445e88df117221f446288c70dfe08f40f581ed06460be428a829317f902662c6800b0746449c0ec810f008e026412882df13e6227c6f689b902f620c216fc3ff080e422a128c94d013a27a20ecc1cb0f1244940ec885310c621a4423884f060a02740f5883c83b302640bcc093012a251a04ccf0f1e2a147478340918132024429f85430d9a100a04cc313011a0054005827f261e0de416a92d904310246189808d0b2e163432682d704f6024425a812081230c4c2bc8571012252d42bb821881230264189862d01220dac129817910ea1fcc3ac8837164a1a4434b82ed10b505e604680910626165c0bc809904a20b7c20d823306d606f400a84950c5a07643f987570eb21c7c41b8b250d221a5c17689c308e61fec07e41d9811a18b42918a0b03b2288216fc253037a18b4291821d0b962d0c5058a2110ea076638084730522285a04cc1790a8218b418985790ae207642e5857705be08641b58233013107662a0817911ba238437e808d11aa18b4291821d0166212c0e08473052223620bcc2550bca52d2090c58d0b26076410e40918626022c98a82df043a172c10c836b0466092412a837904fa18b436685930b1a17b42a084190132023466b800b002a04a42cb87eb0416099c0488829125e282c4b88121135a075c0bc42918a92122c275871d0fe905e62cb80150fd6072c2c982eb27621e22090c97110ea072c0088563028e285c07289030916031c7cb40918b2e00543f58571001600442c9817b02ee0bac42d8193276202440d9814702f10266470884b11ba1c542398df92a5a20d2046c58d0b2614e429d80990242022c046821d062607662f682550431048614883910a7a14ec29c859300224fbc2c68639024217d431684c10c9254641898369056a0b4c16a82cb03b2238443e88df118a1c546fc8833103a292432e88d883b318b42918cb503b22d7451141d98c5a2d0a0bcc1cb02f605e489c8789133624540ec92c2996b00540058011115e0c2436088370eb206240bd87b785d61cba148c53d0a72172c148840388060872090c27f02420e4404c853d0a7614e42c9801127de0054005858d0c7217d4189930f26660da415a82d70f6e32d45ae88af0fe61d6441b87ff0d221a5c176872e996b288c3f98759106e1ffc348869705da27125aec5230b2e164c27e8b5d125e32d465bc2eb0d5532d60e582ed138e44943c482fb03d64dfa5aec52306121fcc9bf8759106e1ffc34882ed0ff71a440e58697224a1e240f589148f6f148c470887d1172237c38a87b710661afc17e82eb118d1fe62a584610ff11ede27e857b0af21d140af804700a60f9446547158d221a5c17688c68c7314f429c8f4d0807002c00880bb227e03021c8c597002a50c48fd827e813315ec2b89483009209fa046c08d0a72251c14885930b1a14ec2fa91a10b2600449f7858d0a7614e42fa8291011a251c792853d117a026424c82670a46072c8f7926924fa10140e9876d0ed64b743c287fb072209fc95384af0242133495088890c722d742a4848c8723164c2c6853b0a7217d400893ef0522130484542918a7a023429d8539128e164c005801101824fbc148827f0c9232d42568391080e100483843919e8e25642e689550b2e164c1fe83e91eba252c28b8402852314f404688bd0a76256418486fd0a72251c00580110182164c9f7857b0ae2130402484af02422224148871507223cc238ac9590b9a25542cb859307fa0fa47af894b0d62100e7b085fd0d490e467b48f5b1eca3d5438a840309e24d5a148c40708024842046c00b002214f429c80c10a76164c9f7849904ce15ec2b88523052209fc02484af02421edc65b91e1011a0274107836f230245f42d6839122fd4786795830506de3d1c7a48f431e823d3c1fe947d0e2a227c0f481eb09e24dfa3dbc5930b1a17d4005801101821edc46791b99e9a46c691891a187fe485a792d1a107fe46c23dbc5930b1a17d400580110182099c1828f251e9a027444f87b72372)) (q (ReplayFast.packedGroup 6 0x15042a1812113020e8c1f985f52371024604681ff0b2e163404883ab0ca61b3482c409183fe165c00a84950121106e8ff921d05ca450a048c08d03fe261c20c809120b11066a61904e83ff0234005858d0022164c29c853b0a7a2604460841903fe24e42fa80c11c1d106646089930b2e164c4bd86ab09690eae2cb801524960eac91e87eb092a14f404688c10b1a164c29d85f503fe19244bd43aba496165c2c680110b260eac9f785390a7648cc2fa851703fe1aac92943ab811a261c0488391a9c2486204cc09921390b8618d85e305bf095410d4285a0d209b485141ff8b2e164c0e4c30d05bd047623083e90879026613690668123002c2c68423074502362cb80990392164c41881ff050a1a5c142811d0a8a209c140809103fe0eac28a808b002a165c3f58099011a16340e4864d0ae2231c049885b05c20e4420c840322450b860458015001600442c9851d0a3605dc0c994d70f3e0d2406c80db0cce06cc1fa860d1bce421c0b086a2850b04742a288270502024400880150b2e1fac00591530836148c41381ff060e072431686bd107202448a986fd04ce0dbc71f920d231a0b84011820d0509145647284b513950eae0ff8693104e07fc18380910022005408e85450502165c3f581c90c5a148c00586bd105a4c848a983ab0837231c049817710b6064c00885932482417c28c91cb07ea48da1d5c3290a9a1b9a0ffc099011a282c2a28015023a0a042cb87eb138e07fc4704091802a04742a282810b2e1fac04c808d0122238450589c703ff05ec28a4091850202340ff8091096a26fa0ffc015023a151414085970fd6231c34b91531ea6106c0e2d3072481024640e86970b2e0264046858d0392193416b881d03fe024413d8367104e0c1c14085710a4623d4349854f02ee272c0c486f90ea2195433387db1382266c245813b09d61392048c0150a8a0a0441385970fd6072431680910af615e42b88b430b961a5c47a8177075607141c8d1470a2e45220ffc81d104e072431681ff04f22d0c2e585cf0d2e00441408597013202342c681c90c9a0b5c2bd89c30d26272ca6b834905e2532c12d85fd01d107fe40e8827060e005408e85450502165c3f58099011a16340e4864d05ae02442b885230396335c13d8367036a06cc09987150722106c45a81ff0ff6288e3a192ed03151fee34b80150016004439789150ff6207a1c8c307002a002c0e5801103161d545118745008e07fc1c8872f122a13dc162815a9447005400580110eaa1d141c8872f09ee056238ac571023a165c04c808d0b1a072432682d704f60d9c0da8827060e18b404885790a4605cc45a871503120eac3ac85cb2a891c562cb8099011a16340e4864d05ae09ec1b38cd7103a209c18386fd002a151414087eb07222704349851d0a3613ac4e587151ec920764138307039218b4291881c916b002c0088fb6904f047404c809112b222d441348dfa74a2c9245ac0990b2e07242c98831a7621a9418590d6904f209c1408940904f22f425ac17b0969151608e8099011a151240ecb252ada20da2dac8311e850eae2018f18850b4f740f482851c79076610783ab06dd04762cb8099011a16340e4864d05ae18b404885230b260c542a0827b031e04740ec82df85d60a0419e86a483b3164c00883f30b1a17d400583a30b2e1aac16f8941137216d40ec91b11ece14747b942df8b2e005424a85930b1a17d400583a305be256440e88b485bf164c2c685f50b2e005424a800b07460b7c45a88271b910b7e17e8889129a1a5c27b86bd10661f847c084a283930264048808d0a46165c00a858d039600442c9827f03920c542a0818f023a09f42fa849507e60da415a82d705a60bac35582df12b222244a6894112ae241c3c491250d2e13dc17e862f082307b49f442df8b26165c355801107e6005424a858d00160e8c0e58411116a207416f8827106646c43a289e9113e24743c4912509ee07ac0af481d8b2600441f989f5103a46c245ac59300220fcc7a68f530d2e27d4893883187fa3d1a208c58d00160e8c4dc85b5082246c47b742df85f20b7c41386970d7d209e2c9801107e62076107912485bf3d3416f8f528fe73c7c24e8f208d630d943ac81868b6b271c2e989b887233d041728f1a85bf1ac47a741d9880644aa0e4c08d04fe002c00a812905aa09f418582f506e60d9c04c80910af615e42b885230b2e072c0088593092a151435583910b964fd47ce8423224e072445e88e111aa231c16f86fd0d2e05fc35f88b5107206cc0b0814703fe043c46288b910960c8c7d541c98b2e023400a84950b260b5413e830b01321aac0e5857b0af200442b88f9d0f12449413f85cb06e60d9c2da82df0392076216fc2df093a45222daca0b137e4f0434b85b487230e442bc81c88e3b16b44414391802a023413f800b02520b5413e809907221c7446f88e10c5e235238ec08d01320c2c20885930b2e1aac00a849502f612d45058515a292122c50b44b58d2e454a208c9c7138a18bc4df4391802a023413f800b02520b5413e830b0b26165c04c86ab0a8a0bd41b98367012215e42b88391082214543248941138e27144df86fd09ea1c544e5869309691c56008859307ea15ec2b884530bfa042c0da89c310b623d42398093261919260bd914e8a2b164c2cb86ab117a23844638697096b) (ReplayFast.packedGroup 6 0x157435283f305da065445a81d9112625844d088c5135a269c479853306120cc409b881283b3076441348b581ba4afa413c88d117e25c44b788ed061214dc09c832d102705dca7d47a1811a002c038806b090a0bcc023801506e20de41b48e4f10261e842638127030a22d44858961111a25c437e83030766157c22b858111da209c196823d1c5522d60c28e4f0b2e164c1d9855f0aba115c2c0844b0d4a0bb40ec8911013e22d20ecc5930b2e1a940ec87b9925e23a49e1891483b3072c0eb878881eb0234005807100d612141798047056a25dc447890d132607641ed87a112be0ecc4c5855d01ea265a3d0d3db257d076637e888f037e25dc2a38047002a072c1cc83d109622604299814f131604e4278815d0e8a068c3fa81d708c211ac4af89850c02263a0d1d0cb21aa136486740b38d0a0b7400582db00d6011c3408597002a163416b82d1056a0dc41bc83690ca604b405981d901fe4afc0d187b90f41231e0e5903a8f73022c3168015001600440c285310182086c36182ed0f720c040c5883d0eaa224c397878d11f91ee644787b912f51e8631687a112ee257c48681d706dd1e86005806b008e072c3d08911110a242c45c81bf09ee0cac057815f120e1d0c3a482ff046a4c741b282731bc60a346fb47a183961e84449887d111a075c0578889039a40823d0c1cb037e13dc0af87430e924c743d082ff104e22d40eb903904d640823d0c1cb04ea073441382370f4222d649e80af1189209e49a80af117d1e860eb832b1f45068e0458015001604b40358047039626944c38923114a27a44b681bf046e075c19581a311aa02bc4a681cd05fe38443d041a3860214d40c58de325da068a0ecc2dd00160b6c038806b090a1a142c682d105ae1a0405983a307b6023417983791f264f42059c015001604b4038806b090a15ec023862d056a0dc41bc80b327a20864a6481d907160f44413814f116a281c4d28987129a231c45248b5802a053c45a9413118a22f446088d9118f073409c8ffa916b223c44488a9039a40cc9f1902a83b302341ed9565085902ce2cb858d0ca6002c038806b008e18b415a837106d2022c05980b101fe4afc46f81d90bc21b0c17688b512462214486890711720bfc41e48b5938e22d445f88c5117a230446e887d11ca231a45ac531139620f445a49cb85f60c141808c82938f25b44d28987129a282445289bf11cb08ec0e68701037e09ba46fc015001604b402381cb0716209c0a788df12da269445288e1140d237e00a814f0396237c45f88c511b221f4470c1d702723ff246fc531282622d6447888910630734989482792462214a0988b8903b31a42968c5e8ff7169c93946978b2e005434b47eba14a0dba254c597002a12a424a47158b5a48a235ec2cf06860ab234dc5ad06dd1a5e27f84948c931114179457b8b2e005424a454f839643542a2c5a7222d12be0e58047009a12ba28ac48b1c924cb225ac1cb008e07ac257c203121912b62cb858d04fe0b5434d41d9811a11f41ed81d9085510f60e582028847072c81090251cfe40b41e381ef123110061ef821d08023ad475b83bb075510060e5821d03de45d41e383ab93ba16e44ed421d925624b42db891883b3023423e81c99fbe0bca090ca03074e2772048cdf3036902362c9808d0a76163429c8121039217d400580110a7a03049f78091043a46048c3840103b2542210ec08d0a7204840e4800b002214f406080911e550486090821d0756147404684af0b2600449f7809120510eae0468121095e165c2c9853b0d56024481a421d811a04842578091202107262c9808d0a76165c0e441218b26004404693ef0a760244090408d8b2e02340488015001600442c99023025e150489183f3092a54f48c041ffaa5240aa090c5970b261aac8924091812207fa08cc36b05d5024609080910b960234005858d0022164c29f853b023226041f983a3043a24e410785b483ff0dbc09080910b9602342cb8015001616344c981ff13021fac2a085390ca6261c097905b0c5e10644c8842526721ddc10e890d127207b41078f4a83ff023409089930122172c2bd85cd0ba6263ca7489388243063c048808d0b2e1634136843d096a108c25683ab0ca607fc0908f4e875712b425a8423087a063c135826d012215ec2b885230a7a012426084af24320eac91e44ad896a108c21e818f04d609b4048808d0a46165c2c694eb0ca612f4256853d209e41541d5c3fd0a2e14644fa83ab119d12d621e80910b96023400a800b0a7e14ec2a18119025e0484785443d811a005400580110b2610f429f853b0a860fcc0979052887b063c13680110b26108c1f9808d0b2e163482992db2465108e0c7808d0b2e0054005858d0a8214e4097865329d50eae46f818683ff023400a800b1f0d04862e5820f0802542208cc00b0022150c06080bb06360462048c0110b26024409093ef0a7214ec0ff84c1095e0eac136920324ce48121d5d233247a0eac28b92528757164c2c6924b0bea165c35586a5061a435a0ffc1210b2600449f78091031e53ac82984ad20aa1464809418f8fce0dba090c091024241640c794eb2099063e04685970b1a52e2090c091011a165c00a800b0b1a164c097818f032215042a181210ca617d4904826d24950246046801500161634008859303fe0244097818f0322))) (q (q (ReplayFast.packedGroup 6 0x22be423824303820ad41b88379115e1bf4181853319da222410d82190b96022c360883510721c7c9ee80f90656031495f888c99db0fdc005858d0022164c10581cd012e174c05e85f51e6927fe0ec80b30d021a1431681cb05b60b5c16882dd06e20de44ff8ced12222434490884f08ce37dc10c890705fe37cc48e80971baa19144978ded0ba63cf47ab828d1ee137560468015001604b4491819909ee14b445c8dd5269d37de16d8ced12420764427846713fe02cc3428df71be624726fbc08b05b6213c16b890d05a224440df80b30d0a18b40058011056a0dc41bc836907ee02f410d8ded0c8a1b0c170892305da24ac27b852d122a1c041238df69bdb172c1fb858d0b2617b4707892e99db33b44ff81d901661a14316800b0b1a00442c982d705a20ad41b8837906d2013442c885710ce37b40458df310c602f4230821b0b9637e432288750bda383e181853309061b041f2883507161f3c2064df990ae06fc2cb858d0ca621a436182e109ee14b4176887110b61c041228df7864650326f9c47d01e937b642b81cb0432214c0e6917304ba0bac42d4ced93fe07640598685002a002c2c680110b260b5c16e837106f233b409684c30c8a0f9423e84830bda086c05e8bda9b9307b475c4ced81661a0416d82d1193e244465b8e84993f327c74481ed1cfd32de65b8c9f83963a024ffc1d901661a04005858d05b60b441d789ff2672130c6e4899d1232280c64f8bcf19da378e0f68eb29b933724029804f109d37261d78c9f19da3bac2d48ee699db335c65b891103da3a2266bc5ad1d6d327e1d781cb1da216a476349ff875e0764059868103960b6c16889ff1492327c488884f009e2f3c6688cb71d01334677283bb1dcd32de1468e8c979f072c5e74cb583da3b141dd8ec6993f072c5018b251d122ff60f68e80964b3adca378eb4949302cc16d82d705a2267448c897d14064d044da825d11a7234c75949ff837e0764059862d002a002c16d82d705a20b7415a837106d204b43228a49140627fc4ce897d13be217c37e8243164a2d7617589b4964b09bc12e88d293ff280c04680150016049c1d785970b2613ec4ff82eb032e022c3558b2510b626f42339396964b0dbc55f8eb103da3aaa55fc2e51dc52926488890d123224bc42784fb0606013c0af8743263a23f4505c2eb1229280e026805310bd076605986810d0a005400582db05ae0b4416e837106f20da40ec812d024e130c32291f5075e280c505848709020ebc2c9858d0bda086c48185970b2632da505d1f50b2e164c08780af05d61aac4814a039126223c4428015001600441d7889b13fe1ede12e87b693ff27a421988d293f713dc27d89d292070bb44818977121a25f40298eb111a60dbc0f6828d1df9234e0e588d29207240c4888919122a09742198ee51dce0eec774443388660f041e3925693d33acc8c883c1232d240e0e589031282266c4da81cd00a63acc4b5cebf051a3aba481c1cb120626b4029825d128607348b9490383963ac40e6893d04ba234e76181ed1dd1076672781d8918f242c0e6893483b302cc3408685011a165c00a80110b260b6c16b82d105ba0dc41bc836903b21204a2182f3021a231c1d9814f07c6234c2b080d907ea0bac356890312de25ac4b289e7874e220a481c36f120626b40eb89c712e240024e3c28b051a403a4d6c91100a62672481ce7d11cb3a1c28d8e8e91a702cc34281d909020b741688681002a053c16b82db2886231c46e81cb1ffa169c80548c7911e221444481cd104f228c44980150766053c45483e311360e9c8d590bd051e46420ecc0b30d021a14316808d002a002c2c682db05ae0b4416e82b506e207641cf83af112e053c41388931136227c45288a911460e341d388c721ee0a2c92b4827875e1634005839f002a053c41388bf0e9b072c469897100a61d32413c3af0b1a002c1cf808d2af222fc4138813033202bc46f88e5120625c64888139124d240e02981cd1f6923964a583a712a122fe0e5899d1232275c09c81a3117e108a46fc8e5074e248446f894a91cb249c4a888df80a6073474848c591ba234c46248dd91ba269c09a890091bb04dc09c88f291a743dc88083c71d3523160e58be91232275c0d190bd03d63a6a45fc1eb1cf522d612e9000904f22d41d3892113ce209c4fd48b5924e281c4f6882780a60e34a094813919623641d388d28f4341bc83e900520c604f480b41d981661a1424280f587660f8a059c6810d0a18b404680150016072c16d82d705a20b7415a837106f2011c0358071090a0bcc2a380b30c8a03d43d083db07160e6425884c3029e07644098827142e22bc497813909e2068c0ae81d70e8225c43ae92bf01b20314481832d0351209e005807106e20de418188b5104e227c451853308c221f445f86c1081a1f3c41a48bf8b9617342e98ced04362afa43ec08d011608640cc8889013a21f245ac08d06e20de44ff89ed0a66118445a86c1106a1f3c206808b043206644a8809d11b122d61b883790b9617342e98ced04363342413c1bf008e0ad41bc813909e205743a18745105e14a437e87f50d82172c676882713ce11944f8482788c211ac5004813912626844d689a7134606fc29984610dfa0c0c27887a5105e1b042e585cd0ba633b410d8c9e83b3151c04685970022164c1b883690abe) (ReplayFast.packedGroup 6 0x273e122823d12a922fe00a814e895f072c4f482931dd5108617680b7011a0b74023842105e612bc45f884700a203d444d48bf85da023421082f3095e011c05b80f51405108602380b70166165c00a800b0b1a0b6c16b82d105ba1a0c282850122c60ecc0a79339092a108427dc053117d10860e583e5112622942109040895f0de41768047021a12bc05b81cb05b60b4416e837106d20f9427d87b700a626b412e8b5c8f6f0054005801106e20da43db8892895f011c17680b7011a0b5c16e8379111e12bc029885712fa043428282f309f714147c983e285db02dc16b82dd09f60bb444784af00a6215c242897c89f70b7416b82db0d6e13ec44782d112ee02dc00a814f131604e44de47b9a57e031471446b7801601ac242807085db1ee424282dd05a20b6c05b86b70afe02cc00a800b039600441b883690d0e0f944e7825d05da216c026872e8f730b7416882db016e1adc2bf80b303960dc41b4868707ca09743dc8053140626d424392f505d91ee600a800b0022226c397805105da211c24392f48e9b228c02989d08d6f224c4d6804d090a216227dc1cb0166076405b8efb03da3ac20eccec31d9e09b475740b7816613ec34380b705ae0b6c48680b300160b4416e850500e2076227dc68305ae0b6c48682d1122202cc046800b05ba0dc41b484fb0d6e01c424282f30e9a1bb42b086d905da1ee23a6c2d10b2e19c235bc0b705ae0b6c48680b305a20b740ec44fb85b602dc16b890d0166002c16882dd00d607664428015029e25c47488e9704da3a7a05bc2db05ba22140df82d7121a0b4448882b506e20da405b81d90caa13ec2428483109e24ac123870112e20bac48a825d06460bdc35b44fb910a1114488800b0b1a0ebc48c804f109e12041cf843304ba282a0ecc1d901661a1a22bc28d04d743bc26c90f0816f0764059868705ba0b4416d80b305ae24340ec80b7008e248404682f30b2e00540088593076619c449383e30dda24641fa849713cd02de046859726b219c405b41d9808e0b6c16e8885002a002c2c682d10a0a14040a7897112320ec499c874d077a0f0487d40b7910a2444046801505e64d642af893102962374493866121ea4314136911c8167023400a82db05a20b743428681016e07641358911110a02cc22282f30abe052c46e89270cc243a2222c47b08ee213c13ac04f123102ce16d82dd04d622140ec80b701661a04342808d05a21114179845f08f609d423b84fb123111164428911002a157c0a588dd124e1984750427584d60b6c42782dd110a02dc05982b506e20de423c84751256091c13a832b923a24ac427800b0b1a00442c980bd120e17c404b85d11cd909ae0ec80b701661a04342862d05b60b5c16882dd056a0de41b4832b08ae09ac222487d940621644ce89a9048613ec2dd8ebd039a24f413ad36d01160862135c47b08ee280c469858d001611d41cf84790aea00540e5951b029e21f44de826b11ba06dc07189e9134e13c413a49e9851e0a2c7684457811a0054179855f0296115c4498881115204ec4b24457811a0bcc2af88dd12ca26f402689ad10b20f8c22b810c937b072c4de8e9c92cb072c4b28bcf137b3a440f68e9292cb072c1f28421216a12d60f990d0884307ac210432b811a00540e58977111e0cac179855f02962a644c5866121aa431425a8ea0865711ec23b8479140625f44b2898e83b302dc05986810d0a0b6c16b82d105ba0ad40ec89bd08f611dc23c84450656280c4be898f12ca25da4dec08d0b2e00540e582f326b2157c45889b10296125c46e8a1b08aa0f8c0d189e300a6234c1468ea0865702dc23b83b1065525962dd8bce865702cc15a82dd05a20b5c16d86850d0202dc0ec847b08ee111450188d30b1a002c23a839f039621f4135832b13c626c465a8bce90fb072c75f8eaf164a0a344ce4445816e11d423d845f05ba21f444f432b8d0202dc303858d08ee002c23a839f08f211ec059862d05a20ad413a80b708ee11ec27d8a4884eb280c0af87430e8e4c742fb82750656267495e89a88657280c0e58bcf196a07b442f89651b9a0cac5fd41d9811a002c2c68911110a243449881bf26b2181c23d8477088a11e423a890b109e2464495839f065608e427d804f164a1c045e78cd104d654da05bc2db016e07644908551124d076605b82d703b226142a8898a83b30da416e82d1016602dc0ec8685011a151c179837113d227fc46989a304ba0bac4de49ff8a9602da4f4c053009a152c413c9d1090a219a210c1ef051a46fa1f2d17303d607cc8ef41d98a96228a05bc0b30d021a1400a800b05b60b5c16882dd06e20de40ec89ff1126221442388a308ce21f444f88271112086c10c80b7084e108409383e516be25ae028889a904f0b744ff81d91146211c233887d113e0b6c44282d7111e0b4444980b30d021a142cb858d03960734413865326160ebc44d805112d627a2413c2db05ba27fc44282d7111e0764451884708ce21f444f82d1112602cc3408685002a002c322812d104e2d7e65b88d2904f0734028889b08fa209a457d02103de40b243ec2dd108e0b6c44282d7111e0b4444980b30c5a00540058011056a0dc41bc836907ee22bc322812d10fa2d7c44480bd039a3c225afc0150016072c008821b05c2172c36188ab05da1cbc12e832305ee234c5af81f322e5)) (q (ReplayFast.packedGroup 6 0xaec09c8736835f0c5c18d893912761c0437d86ff191e325464881a586e604341b8861f0b7e1b3c2cc86630d1104362ed861e81e7191434740c9862e0c6c1888c83063a2d4c0bd85730a8e15c40788c85037a0bd40648a5701e62f2c193810d108a06940d7856f08c632249ac8c01192906be18b831b0622320c18e8b5302f615cc2b88c850df632549ac8c89191a0e9c1d78e0c834b0c6c18b84ed1919043617a83730eb61c8c0c481a70116031408540f382f606f42b0855f192a322464686990df60ca45c8879905d1032617a831d06360c5c5a98311190605ec0788c85030e11c46418b530ae6151c2b881bd0ea21d6c0799321035e2f2c0648c8926b2325464686fb09da15ba078c31d06360c5c5a9831119060bd41f7810d14ae03c40bd818719062d4c179817b0a8e1d44990875d0fde03cc0d78bcb064e03240d28c8926b2323464a86990dca137428f41af8a8e158464a8329180103ce3a887ef0eba4c843ad8c8316a605ec2a381bd191a069c5e585610abe325464486fb06521a6437284670a3e13442b740f1862e0c6c0868a57063a2d4c1888c8305ea0dcc1b3857309d214142838c91191a2acc16480f3018a03c49bf815f012a1d1c643871f12d6323c0b8c5e10c3d03ce0bd81870eaa1d140ad880d026606dc5e540f1862e0c6c2838ab30a0a324416486ff191a0c745a984e9037a0c44641837105ea0dcc062817101e203cc9e087550eb24bb43a283650f4a20341928551179631dc0718c8882e3141c559804d183e011c2828c9105923234274818b0ea21d543bc874502b604e46409349040e31dc0ea83250472088a086c31d06360c5c5a981bd12720c44641893b05ea0dcc0b88ab3035e13a42828c91191a1bfc16483dd008e043c086808b03161d543ac875b0e8a20345e580d901b631dc644869f0aa2323c2b78461179d0f761648a60835f0c5c18d893b127205c4559831d06220bd41b981af021e011c0338c1f058a320c5a9817b273213c464641af87de0bcc18b831b127624e40b88ab301160f74023806701fe307c162831b062e0bd418e8b530622320c1b3817b03121d443aa875d0e8a1b4c5e581af191a04cc278815c8da7151c18d8311062e320c19381a5026e32321eec3ef062e0c6c49d893902e20dcc08686d305e624e496a83dc8da70fbc179808301160c5c18d8ab3063a2d4c17a800901821b4c64584f703161d543f08c8d07ba0e2c24584a087bb3e4c1ee41a7864e069a369cf93262d05c61b883730a0e01940b8810f02e60434088802f25810fbe18e831b062e2d4c1888c8306e20bd41b985790a7e14ec36886d302f6061c3aa87570e8a1c7c3f983ef00ca05c4087817302224e221f7cc8316a605ec6458c8702562acc6e6810f021a020c0608031202a0f7480e83fd2032113c1f74dcd808e019c40f8c1e8fe72d4c6438c8302f602fc52b809508da1fcc0958f068fe7320c5a9817b191637340b88173022204bc0198f2709221fca6e6c04700d203f41218c1e99db114c2184cb7a5da1e942778c8c98031a643734bcf990e1784a254bc788d21e949768189011602540858a5696bf14ac2938525174d2d7609a82bb02b915660dd84670192156254ec48b0a9238022acc559270d2a5e16e85092601296e0a38a498ac206ca505ca0b267a04d409b8c4094172f1c54b8139178911ae2358612887f154421f4a05837e13f43fe49ff874e04e427349e9867a2a724f3d3bb0a5e18d49b3883292d711cc52d48fba2fe48941078f44917f0b040af487d826e05723dcc4710582524a0d4c5290d8103d601080251cc502de29481bf0c6a0a42059c2d10b2e02cc07a80b70ae615743388686816f03d404682db05a20b740d48893084226b405b44218a0a11dc17940b785ae0b440d4897705ba224c07a80b70166023400a800b05b60ad41b8837900e253348b182f308be11ec23c887c835303d405b80b3011a0b6c16b82d105ba1084179845f08f611dc23c86b70f6e06a442b898f0f7216ec4be47b98486072c76687b903ae257a0d4c8d3002a072c0ec828b03511ede501896b108d108605b80150016072c16d82d705a20b74341850522c6053c038896502ae0f94196c28f2091055e0e589e911a503d605b808d002a072c16882dd05da10844f3815711a603d4179868313d206a60a789bc81eb108405b815711a6279c17680b303960b5c16882dd0ae622fc07a89bd075e0a2c0ec95791d8d055e4f3842105da02dc059808d00160b6c16b82d105ba0dc41bc806b00e214147d482f30caa151c524861f0dea4f1c95f80d9018a03fc10c8a0b02ae228c502894b11f61bec17f823d1801055e15a8157065a06fc09a81a8865b22c444488810df60cbc97882ff047a06ec9914157818a023417988bf0a8e0ad40ab88890f6e073485c4157837e055c0d4c90511d61bec19789fe82af0cb40d4875f0e8a055a505c88f130a265c477832f25e204d4a1449e788420bb405b80b3011a002c0e582db05ae0b4416e889312ee06fc4f38a0b03b1279e16e82d1112606fc16b897705da02dc059808d00160b6c4f38a0b80d601c42828fa905e6282c524c5930dea1822505c65513460ad41b883790c3e1bd49e389b1257e036437d80ff11e6086419a893d13ff4bc417f823d2645279e16882d712ee108405985a71df512be25794271d41) (q (ReplayFast.packedGroup 6 0x37869be8de49bab07cc71947738e521cfca9d41f98b7a13e4076877303f137362d18eea9b8f1bdc1528670996f009c0108eb0992308ac9f0834303c9323e2d28eda991302fc31d85f4983f0e1c9b74c018c560e2497c4be98a3614749164bcf8b5248fa5e5c57f26512f1ea0f873494c301dc01a80ef29421c321d6c48b0759297e82081eb03fd296e11e82ff06c90e8628385030afe15e41d0842c94af0aec09c815a949305dc0c347f9837e37823f9c30b1c0d1fbe236933089c7154427881bf08c60e9c3d187db09c51d4e1808b310ea6061a345c5050d151ea6280866c8f3317249ce477d86ce0dcc11844bb8c461a1425d941481bb03743d4477985960ab41b3827c8e6f1fa4420472385520df4a3181528dab3a941368eac8547537c151834502951216038806b090a0f6a369d4a902590426038806b29e604241ed46d186e60de413e469f8e6a19b2334c3bb0cd119ee8d2826d252919de75d826d1df119a61e38ef08bb716b42d485a52aaa3e122d8d469025115ae1d9951b26b1159e2b5856729e9152e1a48a488a57096416682f085f70bec0ba813729f51346298947b030d0d8e2a686fb037a0bec1b1443f84b238dca5543ef8dd6171430543dd88c610fa1bbc6fb05ee0d8e34c944486bf4bbc3be8222852f1b943ca8296865b271c1968ffc863712ac18d435b8bda54542f8431b891e12442c4941883931134a0584ab094e0722161c3a3259a0e6a150c389070e449211cc0951cc106bea7793af12d50696a35835f06c616ba0d0d547101e1d240ad815f009e2fa20c4c3092a8505c62ab84630ff904160de853728e21ffa07ec4f3071a4caa078c31d020903b6161867c81930c6c18b80c901da295c0788c8b090e323c380831119060c745a980fd0a62117c0de81a506360c5c06480ed14ae11ec0b840ed81e2032418b831b063a0c44641837105ea03b40c48c8508ee05c20c4c2f5063a0c5c18d8311190603240788b53191614c422f817b030e1d5c2fb8189191e091c2d8861483130bd418e831b062e03c418880c919060dc4076847902e332242a88c8c81db2d4c07e8c8b0a62117c0de817101da323c38081a481db03b45a98c8b0a62117c241847f190a321c05f838d012a4d3ca048dda82e32d4c07e8c8b0a6215fc0b88173156606243808dc7191e013c2418c848313117c0de818882e32d4c645853108be06f40b88c8f0e0206262b7875b02f6061a0b8c0ed19162d4c241847f190a543464380bf071a025478640fd991613ac64640f1863a0c6c18b8b53019203c4647847f190e14d423c8c89090e295c2418c85037a0bd49de87570eb61c7c07e8b91191903f618e831b062e2d4c06480f1191e11fc643848714ae02542418c8508be1bfc1b18c9101fa19140e38051183d03c618d831701e2152464640f186360c5c0788c91062e0c6c1888c83063a2d4c064845f0e0214ac0de8cb72781056604a934e81e303242bf837101e5032618d8317063a2d4c295831d06360c5c5a9831119060dc40788c85019206bc0b88c8f02b20bcc29d86d10d1e32442db81a107ba32220acc31b062e03c46428171191e11bc18e8b5306220bd41b9836702b214241bb8c8c82b30c6c18b83ef191613a40ac8c9501e232140b88c8f08de03240d7831d16a606f41b38c910b6e06243fe87a31046203c3f78c8d04721be432a861506b619ea11cc31d06360c5c5a9831119061a440bd82a083130c6c18b80f102e2323c1f78159192a323418d8317190a32442db831d16a606f417a83670aa215542858c891796181c63b823b26aa296c64041598192062417984e906360c5c0788c8502e2323c23781af063a2d4c1888c8305ea0dcc1b38159192216dc26882390b9606f43fe880f0c21056627481bd0a12323455985530fea15bc9a787450eb6022c0c38175179606cc0998159008e013c0878a56831306bc18d831701e2321418e8b530622320c17a83730a7e14ec6438c8b09e60622268c31b062e03c464284f9019206bc18e8b530622320c17a837309a20bcc29f8189190d134618d83170622320c19480f1190a13e40b88c8f08de06bc18e8b53037a15e464685530cb21ff442188230dca19dc348862d0da9068618d831701e232140b88c8f08de03240d7831d16a60c4464182f506e60bcc29f853b190e322c2798189192a181c63b81a1101e1d649e04467808e297a1f7c31b062e03c46428171191e11bc18e8b5306220bd41b98367191a140c1bbc37715650f7664584f308de06f42a581a58ade1d6c9e0417186360c5c078837302e232542fe81a50c3e0c6c18b8c8b191232142f085db190e0e6c1c68c8d075e0e9c90741a586360c5c0788c8502e2325406485fd1912118c2fc81a5192213e40d7831d16a606f449c893b06e60d9c29d82f3191a140c559861f0aa21b2c2ed87f50df216643f486550cd227fc640417186360c5c1b983dd02e2321a1eec31b062e08e418d831701e23214234831119060ca40d28c9109f206bc18e8b53037a1e8c99092ef0cb232320d3c38d20f5062623481bd02f61a643fc854d178e32242b780c50eb61c8c0d381891796025406d8a56864f15349c642398aa632320d2c1af06360c5c0788c85063a2d4c0de893912760dc41b9810d0c3e069436785e1192a1a3c39a8689190e13a455994850cca11a46468c810aa6) (ReplayFast.packedGroup 6 0x2dba0accc5b174a348c6bb82bf06520d8a05fc0bf16be1954177815904c20fa40e18a731a262e2c0d58c4883870fa42a686fb06521a64977883f26421e5c13e81c303be2dc213ec2f902f60ba2130cf47013a025c51f8a3d14721a640e691b48357025c0d541df839a384c8e941598caa153437d815906521a640ef92ef107e1fc4290851f07d2331c2458cc482b332a452c8b55194e13ac23689cb02b1077e2a6869902f62d4c59f8a3b0382191a0e1c3e9169104fe05f8b5f027e06040e18c61175a09f469541c3948e09840e18f4707d2077a0e1c1c31a6509f653f8cc304df0afc0e68093262509865328cd5199e33240e0846d09160fa472a829083bf2ec463381ab857e20c209fc1df05de04fc05f81ab1ab6358452381c387d23d1a0d5c0bf035631846268a4704ba3d020d5c0bf16be06ac6bf8cc304ba07348bd41ab856e291c0e181d70355070e63f883116cd06ae79d8f2907d20734664413f817e30dc6958d0d19ce34cc52381d707d23cea071c13f03561a3434485790c7a16642eb861f06e6171407141ab827e1abc339837906e20ad416e82d705b60b4430f85d70bc2178c2cc863d1f521a1c2bc84e90a021b640e1839b0d221a7431581ab04c209f41378d19186e34846958d0d1a7234f417c8323047a11a4293838d0a92122c72487a684df14541378d511ab6359c1938d6a8a2b31846368c5918e60c9e234838d0a2909be11e81cd04de36146ba8d891afe122c1c6919c84df097470b826e84fb06fc5738add15622bc40e6825d1c290986130827d064e15b432486611c36397a324c1bf15522b840e6848b1c3115b617f85530df615b411e8bff0c8e350c6a28469071a4cb2323c6fb06521c148e9456d8df611043738843108a4f7411a856d0bb3149c2928c5c8adb1bec3fe817108d2316c3008c2a88830ca41978c38864f154c37d848d0dce210c22083271862149c2b4c4690ff911060df85690ada2b3c56a8ad7071a1102193c23d0aa6123437388450df64f7417c8ad100a60c9a246c329065e3402193c5530df61b9c42088450e8a4f740ae82f90272340213ec6fb064e08f413e8d2715b234542a6852708d206fc19482f90f4d0c9e37d8c4118be2074557832f08d206fc193427d85fe08f40e6827d1a8e2b8c194854d037e0dda13ec6fb065e09f46bd8aed0a9a149c23481bf0f4d09f612e918f2332465424e848d26be18da130c6fb04c2353468e8af91ae2314c0df823d039a09ba130c6fb0aa609846818d0f185e2b4c19782f9047a06fca22426184fa311461d826118a109f617f823d039a09f46a58af7096f06fc5ff427d8aa6122c8dd8e190cc235041948376835706ac6508c9519aa330c6578cbb199e0974245838d24b506ae0d58c97196232146598261194506ae37d81ab157a332c6138cc1191a06fc029852d08d215349c288be83571bec2a9827d08d206ac23486fb071a14b42208ab5037e4cb2220c5530df60cbc3308e4b269509f665f8c99194a321c130c48b0cc2097493741ab99362aec1978661037e149c9a5418388d20284402852d2abd04fe321810d06f21a22071c6d90db618f499d40dd8a7e176436d40d385ae191c13e40d18c46166c863405787122004a428057103501a631185c11c11016e220940a80af16342c585890b0e3f14a5f4037807238bc08a849100d20ed498d8e27006e389402d8dcf004206fc0e08499072a1eb43928057006a4f6c6ef4069a636457a02dc0031bc24c6c7138003037e07040dd81831c3a0ec41d981e303ca019c0348a2b0abe038c7bf4037a636389c159931b1c4e00e471781c10376373c01b8dfb022a060c70e83b10766016c21b872725f603440a981e501c608846ef803501a503460c18e1d0e0600de6e78de5006e00e47178033022612cc24a85890c52388c99c8e3b051e1dcc02d405d877a00841ca8499092100e69f280391c4a06fc0dd805d1bf60ec41e883cf1c66373c01b805b0e4e1ca497d873f027e0a0c3a78dfb1b9e00dc0df81c103760ecc0f181e5086e088406e80d31bbe038c7c48a2a811f1154324405d80ba04446f2405b837e07041da808f00b5017601c8e25037e0704068814f029a38cc14180031b9e50fc1d883b5079e0ecc2af8e2305e606ac394805b03e6384a02dc05d0002016a0d5c0391c4a1e1413082671bca064601984bf025903466f28e05007238940e081bb0066058406881910396384c6e5820311d2213c8e583b28323373c01c8e250706006403a81530356375c0c88ddf01be0eca0c8c01d037e07040dd803514c21c3421b8725075e0ed402b40d182c2373c01c8e25006638141c181471c66034400c84b7032206ae04281aa896f4e2c0d541919bae00740dd8ddf279a2982068c1bb03962f2410188e8807337946f68dcf0042124c0df81c100720dbc98d8e27070a0ec41d983b5086e064402e872725f603446ef956527d503460e081bb006a29840688dd700ea4dca0c8cdcf011f3754709405583220bc201cd2791bda373c2498b391bf637dc71c8e13037e008401c81c103d60154392876927ae082c94c82670e1a01d43d68df309320e2c2d58e3b076218841da92c907ee023c6eb802f293602f425b91f49bef37b46e7849d1c2637ce01c8021037e07040f580550e4a1eb41ca83b5077a457a06ec47b01b937b60018b391bf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30d40718a5283871beca2241598c8a4f4a09fc2db0401043637d83330aa61e9a084c52d09e61fdc3e7880481c7025c3dc40dda91a379a064c419072248f205fc0e3017e189c064837306f203743478579027e1b7206ec0bf01c6190c60540c9817e038c0868c0a817f038c32a8673069e02fc2c785890c4218a433186650e6a03742e585e10bc60564084836705ea0dc4188831d0d1e15cc27485010a0a04ac1cd81df03e203240e18261053209746b8827d1af50a666ab827d1a990986832906b093a41820e1c0a1047a070c130827d871a418483b907304da5362130c53104c232ec57f8d51013a288c52b42618a62154c1308c971a8202741949265031509862988213107e210497687450316295c04e8ab6838709f41308af30386352213ecb071ab635fc1608a5702720c8c12e86b50e81098629886fb0aa6098464c8adf1a860b04194864b25de4d2c17d8a6f107e118c5f592ed1aa6036c0c5808b019d0986109883f10824bb43a28a5727822ba211ec23d04c22eb454881c316fd08f65d18b7d170e08f454742618a5a11a41c68183170a2e5c12e906083071bec2a9934b06520cbc5bd40c981420c7418882f5019209f413081831a562b746868d21013a295c7f3880484fb349c5ba8d1d0a5a027440292f3031507c609581f1041a34d20f8c1f117022ecc5dc8a93171a08f615b8213065e04e412e88410f260a620f8c1f1058608f413e42c3837a2bdc58c8b0115d611a437d85530a6a0ca49a5423d847a36940e18d54847b0b0429a809d03164dfc3aa80470e8a081c5988a57101a531409981b717d907c66658da1162636446b18d810a6a0274160825d26fe419c1e3906083bf0e6c18e812b05ea1abc0ef823d199634d46348bb316260afc0e681f0847b0c4411e82e918be310462582ef18a508f618e82f50192349c61a8d0916ea2b6411e8d1c83bf0c74095831105ea1abc0ef80c9041a0284161826196f22dbc5b686fb0aa6123413042c3830634ac61b8add1a1a348411ec09d0572014c41e41838a621bec2a9848d25de20fc42092ed0e8a060c52b818b013a34120c1cad515a602740c1420d95ae34945b98d071a72346c0df8535065e06ae37d85530355077e09581df041a2e045dc8b4b15262e34109832f0df606fc9908b59047a474a106c0a105d22d1c5a88b450a5a1bec2a984410355077e09581df058607fc29882e906ae083415b82c115510d5e6308c4d18863164177c25d071a4182106c1bd0df6154c22092ef107e211497693dd041a062a161c2c318ba31b46288535013a1bec2a99552858706f411e82bf039a07c458c8bff15c107c60f89035205a40c48128637102e1ecc2c1851b0a1a4e620efc1bd0256077c161827d05d307fc04c81ed03c64102161cab515862ae455d8ab70df6154c19782618a5a06ae234934a8213056406e85e30bc21cd41a786550db2148c2bc853b0a8652ac347812b056a04240d581df05862acc55e826115750b0e0df82c319aa2d6c6468ccb193a1bec197830109ee1534977934b17f620fc420884508c22974976874527ba292440f823708cd0b0e27882c3192a070c64042c3825613c40f8848b04fb326c0e18cce8423552410941df985230846138aa5042230920e1c2132a92295a0d5c0dd0bc2178c36c85230af214ec2a18109056a0da409585710caa06ac0e18c37168230d46168c33154e1bec182809d0aa613ac09c81de8387070c5a68b4b04c3122c0f8d02b212a09b483241c385fe172c04e81c303161d443aa875726421d143e7880503e22aa45578ab104270cbc37441f189ee056c0998a0b036e4f6c7238c5314ae30ea0e1c1bd187e31a46368aad0a9a0cbc09c84f10df6159c9a541ab81ba17842f186d90a4615e429d854302120ad409585cb047a070c0f882ff039a06ac0e682ff047a084c0ff8b81152612dc5d94213839a15e41618c07224907c632a81f116ea2dcc5458b6904231534275848b065e04e4977873709c907c60de8305013a062c37d82b506d21d641b28faf0919070e09581c31a7234f45bc8add1a1a13ac2458549060a027409c8def03bf159c9a741c3847a07340e18bb904222efa0e1c2ff03570274109956d0ee9042609581091b5231846958cc31b4a07341084109856a04ac0f881c326ca0fcc1f693e7089a001c30080cf05860424a3282610356077c13e809305d2337c6828d2503ae4102174c1cd299a3ccc0f78f2884fb29f453581cd03fd098611e823f149d07c60958c8716ae32fc6118cc1193206f4180848b17fe40ac0f89092838704ac0e181df04c22dbc5d48a9116fe0bfc25b4261837a0c141308d271a0a349456a944909d609be3a28a5684c30c140de86fb039a09846ab832f22721ac2130c1bd17fe3554108c48b2055077e62f8c31187a2d1c17f81bd17fd070e0958357047a317c61e8c5d168e2aac09c84eb09161344843851d213106ae5b78a4317522dfc17f81c117fd05661b98379042102fe05f80dd027f175caa540dd8c3e0dcc36b40bf869e038c32a862d0cfe190c32286811c6e10fc2cc836b04660dcc12a824f04b6175c06e85e70bf2541c2fd813f0df602fc0ac8c79190e2d5c6118cbd066606f418082bf268d05665af865505de070c0d58158838734446238b8904de29c20d5c6fb06521a64978883f26421e5c13e8b4703be) (ReplayFast.packedGroup 6 0x2fc069838907060e1c4bf8989065a096430f85e10d8604044c1432d817e142406988910a0a25fc3428383070a0034038890f00a62c9419683f187220784127833f08810e4600b8f3905610cb6448890f00a6263400b8383070a053c4bc81e3027232d474e43178232034c05f8017001a458c28285090a0215e41c483830d12514c16d82d10bc201c40f1814f062e25fc4c689891122260c4bc890f071a04e452f8e98862f00340388383070a5334153843303ea225412e8898854f0e241c189d505d2246a0fac383070a10cc029891704ba244a08cc0d3017e005c00691630a0a142428085790cfe1a0c08c866703ea0c7415341f5802e053c08c857928a615cc0fa82a78dd61b620fac3670d9607d208cc0130af2514c2f1800d0bc215cc2ca8389070619c408c86d906ce0c7406081f5055203dc03886a3019208e6006807111ae275445389eb124a21ac029823883eb06cc1509013165602641c48383070a051e2d287a0823316542c886ac81e7186c17840e58df64d2a05fc0bf01a70c5c06940bf817e02cc0468597002a002c0e580e522c61a3407982f3025a1bd408c8671028e0d0415541198166005400591630d1a023417980f3025e1bd418e8547025a1a3c3168593172a07d41ed8119130e265c4be88ef0df606ec07e89810bc210ac22894ce83eb02341798b95001616349c093390bc2512c1f186db06d6058439e881a8233023417980b30d1a2e5437a831d01e615ec2a3868f07b607d4228811902b3178421541198b2e19c418e808d0b26056430f86db02321aa20acc62d039602cc07b82e10d86186c22082a7152e000c0ac89311246246448e86fb01f907d62cb8419278e3f3c3384159a24e44940e686391285039605f81cb016603dc170800b0b1a03940ac81f50a021424282888f111222141d89339113601c40b741f5816602340fa4159816602340ac81f58d1a1bd41794159839602cc07b82e1002a15cc280850502b224340fa867f1e7227a4158891512e222d4488415982aa002c28280710b1a140499c83b1039605644e9894d130e05be0e6834e82b30554005850500e216342809339076200542cb84950166072c0ac86891e720ac427d8c9e82b30554005850500e216342809339002a165c24a81cb0cce19fc0a782e9065a41044de89770516234a072c0bf039602cc07b8597002a002c2c6815901ca05540b785010a0a19fc24a83b1267201c40fa832d299a261c4be81ff196a3bbca768ef6865b002c2c693390396014c52f89d283eb002c2c69339002a165c24a80c9124505be2cb81590ce205540e580b3011a00542c9868f01e60bcc0b7824f0722158a0b7c597011a0bcc33881bf02aa072c07b82e1001616342c9861f0882172c2f08b95067e0e8c723860f090a27ec22d943b02de241c4868923109e249c48e8919047e077a0b7c1cb14060a62072c0bf02de039439a416f817e072c05980f70016223c442816f04b601ac072868f299a14143db416f817e187c2f080b30b2e0054005858d01ca1a3c2808495114a0e8c06440f784b20802072c59702b219c432a82e10166023433f864505e6151c1968133054e110412d824f01ca215c4c58987111e257c275816f11de0fec3af87e909161392072c441049e096412d823302660234179854705c2004407b895b126225d443c88b105fe073415f81c102de0394482833107f6031c3ae8ddd0f3903de37d844104b2096c1198133011a0bcc2a382e101ee231c49a896f121625b442a888d05fe13ac15f81c102de05cc4768047066a0d949c887c30ee2139c2d681f481ef1bec220825b06e608cc099808d05e6151c170833307e205bc0b98047000603dc15f843f264a23ac1fd8852887f0afc37d875d0ec6474c4218a5b0dca4da44a040f784b2096c1b98233120e10fc42788e90ec2031c38f80fb01ee11b40458093123a532445c44418c3e1b3c178443f84b6096442783fb11d10fc600a808d05e6164c1c8d4bb02990cb605981cb0c821cf42b1888f11622224190833f0682080437d82ff111a2204442823503764bbc15f932282b30b840598597002a072c94d81590d1a1a24383916109d23ce431682b1072218041f8832d1152223c44988b11112223433082ff046a37d45ff432d83960ac417081bf065a26944a68a07130e283c4b682ff046a2ffa196c1bf03960ac41d882e1087e286c4a889a7131625bc17f82bb046a07c4196878d04e510fe0df81cb05620b8421f8139127a25844bb89b105fe08d419982c10df6154c1b280fd0e9226841ab85e1289609644d6443f837e072c15881a3087e24f44b0897713620bfc11a833305821beca7c443f938e40021f8c1cb0562278c4ce889b13ae04e4330900e8723072c15885970b1a00442c984190bc20fc41c889cd13a626744e8889b13ae0fa42458139220d0e460088593083217841f883b10016163499c8391114a22a444f88a307d20e341d392768833164ca67439183960ac41d882e10d9e1b0c1c8836b04b6096403989028723072c15883b10016080417893c700e20d1446288dd11be55e21a7c34f164a0f1c1de91a686c71bec2ab856e86af13dc45f434f9d6a467c0f7917485df073473f42999d122ff473f40fd88d214b407e41f18df60ccc9c841df812e14b423487b9100a2ac43e686fb0aa61e92071cc27155e)) (q (ReplayFast.packedGroup 6 0x14d408680951686286451384ed01c9043643b885d10de21ec18488f6818316542c589cd119a030404a886081c70e2400683190a7a0bc41798897023e038c0a2806d1ff2081a071c01308b606b411780ea81a70e241c18595070a00342c5838704b2187c2df82db013e17d410480e3021a194c29c8501284a131c069842d023e02c4036410d85b60034104813f070616541c387350d121a3c3bb806d1b8e15e41e982f101620c7a071c2db001a162c1048047027e0e0c2ca8385070e3f2417882f5061e034c32987350d1e1ddc036857907a6022c5968bcb01c622744bf88cd0c0a2752071c00d002e04bc2c585950ca60e0c1c280e320ea169483740e387120e141c380e320fe424c8448f8529da10e44fe40e3870a0eec82840d38712005c1c1800d00260e1c29c8501098e10b40938063017103064668b4313c102fe2ca86710d11027e08c8311013e0b6c12c813f1f920bc204fc0d3017e005c006809f22c614142848387070605641fc801300e2038c12d810f0c760302071c09f0a12141405f800d00e2034c00b91630a0215e408c8311070e0e0c0ac83f9002602f40eb93ed047204340ec81df0cfe038c2e5945283b3003403883890706078c0fa81d90c5a243c13e891e83bf0b447e7868903c218b40ec890f10a2221c45d82c103bd038e28285010a12005c0069163002602f49f6810d0472075c03884e90af20c441c483830b2a19fc34186d901421a843388fcf066e078417881d90466243c48f80e31211027e08c809f050107d60f181d9121e2144489888711760adc0efc04f2825038e42881df01c507661c18385069e076465a8eee83b30144029884883af003400980bd00de005c1c18385025a4fb411c810d065a0fc41c68b2500a22192086c00d002e04b4037897f128a246c43082ef009a227204fc09f0a8e02fc1c1838903ea0c5c1c283db070e056400680d307f2164434886f103ae1b0ca65861f03c252ec119837904b61a34037865503b2043421f89d4821b003403781e10b2a162c2c88525049e25144e6891b12ce21844f289d905fe0afc0e0846d09d60432127c4f3054e093c234847110c90a9e1c18385126605bc4ae424f8df61b843c58843109a07043fe41d992fe26244c1899911e213cc234852d0f15075e04f86f10a8e02fc1c1838903ea0c5c1c283db070e056400680d307f2005c34387350d1e1954242812d05a207644bf8989130626644bc80a109e611a429681d683b3078c1c48383054e10fc17480a109e6247c2ec8933122611a40ebc32f01c9027e179809f0d8a1b2434783790c3d027e05f801307f20e1c1c18159001a0bcc2a180c1071207d400b80d3025e0c5c1c283db03ae027c48d891f12120cb445d809d1e19075e009800d01820e241c1838712fe26244c1893b118613cc234838d013a44bc6ed92fd1eba144c5e9409f817e00341c1838903ea005c06982f30a8604bc1c283db070e05641fc809f128a0e4483890730a2e41ea04fc0bf07120e1c04f4119817e0e1c1c18159071204640fa81d703b248520fac6450a7613120acc53f02b1075e08c831703ae02fc1c2838307b6003406983f9065a0fc40fa868f0832093c12d81e100de0d3a0fac2dd05a207d220cc1190c3e1b0c05f80d303ae0c5c1fc83f105410c5e16d8259295604fc346844104560c5c0f243f984aa178c30f43f1865a0e440e68989071a260a1c8c94f071a2522196c925071a247a0fac1e3001a0e0c1c28485069e07d448741d982320cb417981d7017e07642ca85910de21ab2196c1d7023202fc0ec86c526a61a1a0ecc38907060e141c381d884e3165433841d9a24e0eec44141d7817e0e141c1811907b6034c00689b712fe0cb44cf825d03ae1cd4a5584851236078c1f28efb1bc607620ebc0bf070a0e0c08c83db01a625fc4db832d133e097417b864513aa075c16d825908823fd409f41d78c5a0e141c183db12fe267c15b83890b2a162c2c883871236078c1f281d70c3e17842f186cd139a251417981cd0a8e463c70a8271232a464c70b849b0f1a0fe20ebc91b001a093c12d896700de075c761432d817e0e141c1811907b6034c4bf89b705ee0034168946d0d1e199c4f28329062e246c1968255049e096c4a281e100de07348c2917103de3ac2196c0bf01a625fc18b891b057e276433389e50aa618b432a861f0bc6251497781cd0e3620fa18bc2d104b21104152813e823302fc00b80d3001a1424282916302320c5c342832d0832276444e89b7037e0b04233839107e209640ee861f0882259c2f18321068625144f282350aa60dda233c89d13b2005c0a78467133d106619683170232034c05f8017001a458c28285090a020e241c1841900e20fc40f181f509a2187c2f085e3087e12dc6e581cd12a60c9c4a444d183ea078c00b814f04aa093c25b81cd127e222c49b88e112a512de00b814f1252245c443891308cf04e445a41f583c60e0c1c2834f164a07d4443443f87060e144a7816f12490fc634283f1017d106619683170d0a034c05f8017001a458c28285090a0213a41c280130b220e1c12c861f088217842f186c3027e082411581e506860d043078bcb0c762cb420c894f11ae06e44f5809d02ee3c6a20cc41913de228447c894911a226ec0bd82c1026e0be4268441987120e0c1c38100865b0c5c08c85050a02) (ReplayFast.packedGroup 6 0x177c24c86530c424a6c060849904b20c84178831902560ec40c140c185b6028404f82590c3e177c24c86530c421a342b98579253603442f285bf01820ec4a6881310632065c9b2822f033d04c604f82590c3e177c05084990ca6188416d80c107621a3494d85e50b7e04c40cf80c5042208be1048b2d0431084624c812b06ce0abc2ed9084838f0dec7e7419f8b7e2f2c0cf860e8263126409583ed089a060a05ac0af016a01b410440c185b6028404f82590c3e177c24c86530c421a342b9929b0c4a03442f2839b01821be43cf836702a20b6c34685792536071c0988196838f12640e3410196de04045b641c7825606e683c909720da403c09e901e8183096430f85e50bbe12641cd80c0830742142d2909e8183172c10480470a4a060c0608233045e071a060c1b9038e077c69e80c11a41071e58f8aff0183122c1c692868143096430f85e50bbe00342e582db013e1cd4344868f038e19542bc839b002618a433186650412011c050831905e20c8406085250306084411981b983724eec41693210d261b8a0dcc23d15b22b4c245829d037108f60df82390aca11a49778d1d1a06210424581390fd908e637d854d269508ce2a692ef10821d1411981bf06ae03942348d1e84672c7405f8afd09160a740ac421184222c8c117cd9f1b8a06fc19342118dfa084456e8d3d1a4234340df846902722a72108d3bb0c6a20cc3a28357163e2bfc245838d2509060e0c18d2b160e077c6d54183830634a46d38b051ab208441ab41df86ae17549dd41838a9a1a4c977883f108220bc3a286bf27760d546938ad51a0a04e40ae40c186320bc419085cb018236946d18d250a52153434992ef060620ec35f40c186320bc419080470b96149c0c180c1015e065a0c1c1831b7636f458986fd0a9a06fc9a541838306370458c8d671a72152437e81bf056e04e4aa741838aa6056497781bf06b220fc58b80d3905e1a4c35f40b7837606fc54f40a184b2187c2f28209008e177c1cd85cb16be04ac06980a1289a0cec19080b7030607665d38bb3177206ac5cd4183840e08342a9815925de21043a2818308d22dfc5488b5d165d060e547835716d9028609581d90142081c106823d03062dbc2348b6c83b3075c5498ba717662ee45cd81bf0355034e09582590c3e17942ef839b01a60c84a2680c903af075c19183291acd075e6c2832f1a89034e12c861f01a604c49ea94c501ed06e656a8ad303562b720a3c30103bd04c673c8ff50401034e0de812b0bca2d7c12c8209008e177c1cd85730262075c03680090052080410c81d5298a0c340488b3d182a07642a9815925de1e5406941318bca096410480470ae6172c09883b100da0024014814f040207fc10c94c5061a0244595814701310516003806c826308bc09883010466061c2a99264826306e4098814515a906e60de81b902b234fc53685490dfa0c243f74233835a0c040ef8b22837311a40dc422f845e34ec6848ad906120aec9cc422f835a0c040ef8b1c841b2dd45d48bbd03ea2e72103cbad17462de45e181f5871a279a0ebc11903ae07d45d38bb3177203040ac41f5823207d46dd8d3516260c240ef41f583ae083418081d903bf0b049cc41d9963228c457b847102b1075e0e081bd1489018e234806283733484534846d02b1069e69e8d151a3a1a540d341ad8c6a20a20acc55301c905161848829030e18d43aa8d2704de3412098cd29160a369c5d58d5902721d4a08cc119026214bc2988baa826304645d385371b45046629685330a6a2eda069c0c118262cec6aa40c188d211b453b40bf960a11a457e40b7837606fc0508a9e80c70e342044013a6f65212006c2590c3e0b6c04f858b0b2a034c2f280630ca61cd4344868f0eee038c2bc857309d202fc0068017025a52cc32a800d002e04b42c585950ca60e241c185cb16be04c406080a1002628744f28a27133227e445986fd08d202da009c017001a004c2a6811925de039441f882f028a4eec4f0846913ed05164bf8469130504661908329066a51340c940c1802e003400989d513d6283450881b908d21a4c3c5406384b2187c0698383070a0b6c04f84990a0250940e3868d018215c4260811900c60aa407b40638c820b6c006820900c601b2098c34104020aa40d9411985b6140434680e304e1043638e878881c70b6c33385ff03ca03da031c2db0d1a0e141c385bf0402082403180e3165a39e422e86f70456183a071c2db04021a341ba820b07120e0c1c2838703ce042ca8e87a10542449c40583bb2126422428c901a81830b6c12c80d30c3e179428083850706509434680e3038e18b41c48017001a027c1798897024e0304031820881831bd42a385e50b2a16fc2e5825905b6030408c82f5061a080410486a7021a27dc46889bb02f620a2086c1d50caa11a409881dd000604341a9852702b21ff441b86c112e60ccc513413188d2051437e853302621b041a888370ffa05661c48383070a0e1c89383b91105051651389af132a272419782b704ba1a6414b411984b20bc408c822b01ed04c6299813110ba232404a8b4282630bf4360882d10664c843c692ef133223f44d9411986421bd42a386550b2a16fc2e594bb0ce20cdc1528207000604344fb886512d223e44dd80c70261043608688c311c6236c47388c90606149c47b410d88d2))) (q (q (ReplayFast.packedGroup 6 0x1f943a484a5078a0d5a0c3c1bf0df613a412c852f0306323468e8307030e20b441b932102e234bc3008ce3034f0ccc2a686930dcd012e6e28d3d03062c7a01bc09f05b6003405082590c3e02d428085090a0a19fc2cd813f015215cc068865301820ec4312862d09d2172c01b860103ba08ac116804a833f198419782bb027205d43ca829a830f14bc36041758cc2084a025c2f105ea1494245815f02ea1bec0258afd15ca2c3c33083a7252d012e0bd804b1a3e138c698417b826604dc09c81b717e905d66b68d3f164604e4025415f8a92122c29286fd035220b44198837105e4c843f0849f02be05d40bd87fd0ff239441d38b10806f13a42b985cb278e0794292848b0a92051401b86fd035220b4419883726421f8424f815f02ea05ec3fe80030cd2395a0bdc3b707864a4a0bacd2103062bfa0afc5490d26197c37040378916149401b8d1f1a7e2b6c37d81bf02be0e040ba415f830e345a01bc145091614940af8037055e0cdc1a0817b037e0b0402584a3026e1f8460e8bd9046a07c20bdc19f164500de0a2854909161494099804b16462bf437d803706ba05ec1c0819f95de061e34c924082f7122c292817582560a4484983bf20f900de292813300962b3411a83330df600dc1c08a95037a1c841b24037959a08d41998aef006e0dda025c2c10946012c0ad415f891614945608cd9197206fc16086fb0522128c23887e514c61d2c406815b17a204cc1a080db036d051617a82f1066e05140af82ff05ee32b20afc14519260be468b4145860e0c0c17e8c82815309642b9861f0b36034432980c10c4a15e405481dd028e05140a4c149199a0bfc69b4149860e0c0c6454145829206fc0a241499632052458b414584b2187c31685cb02be333c6e08d3919f61bf40d482c1046a20e49ee832106620abc0a28c1882bf152437d8149199a34dc67c82c1066608d41b283770e92360c19b82af02662cc20a4c54904b2187c31685cb0d2606a441693210f8a1b9c1908333055e2f5c0a2c1490289051e6dd8ccb1a6a36f45898cf7060e06fc1608333046a153434981c2828b096430f859b0ca64f1c2cb85bf0bea08241a08579028a114c59680df25c610b20a2c5730369046637d8ccd162e33e41608333046a4e4a054c2590c3e16fc2fa94c503ca1804104946302a2046408580ad015202c4a63812b022d04660a2806d005200b408c4131874e118c21d411987ea10b2080c13702722fb2060c5ff29a2079205ac25905b652ac346859b0169028600682590c3e0b6c2ef80c1014213a4a5580b50d19030612c82db0e0e1ddc05ac6210025028612c861f0bca177c00685cb05b6027c050862d018204c432980d10c42189434685790ae64a6c05a8175025604640808d371a4a2b5c68d8d3516e61bf418486c1037e11a441b87fd0aa6154469c85fd1a59040612c861f0bca172c0a3810102be2c6458b8af715262c4c5808aeb0df61a542a984690209057e12c861f0bca04642ef839b0b9605ec17b815f1b4636546e08bb71b7611a437d83290cc2154c9a78d6505f6022c04a81c7182e2a149e380db0215057e17b82c10d8220b441993210e8a1e340c38dbd1b221a54850907b078e057a0c3c18717720ca434a85530dcd061e17b82c1166220a413984dd05ca42620bdc119171a36146bc8d811b0635bc18086fb0aa61b04234882f0ff1040612c85ff29a204020a3c5e50bbe0e6c0a3879f29a205440dc41478bca051c54982c31625051e2f281190bbe0e6c2e581bf02f641e4853909f20da061c0a38dc11b0a0b944144147837e067c34a82e51b2a0f1c0a3419f9af236040d58d6e830f075c17181c71b0a0ccc674417b977207641948b8c82eb04c4068828082630b6c31f801281fb34dc6928be11a3634e4299855b08d20392060c0a10c5a096430f85e50bbe16fc2e582db013e1264329839b01a21884312929b0d1a15e42b980c1016a0a0407e410183ca080205ac319016a065a07ec49904b204ac08c810101fa04c40ba8ae9160a05ec0d6417581fa12640958119026205d418082c10306067c6be817b1b164e641e383bd076241fa0bacb030306369a098c3010262060c0ba8d871b360e34252907b030e41820bac301037a05d46b9848b0946426483281878fca0b943ad8186833f129483987e509ba1d2c598417588d205d2098c1bd026202fc57e8b1d02eb0e346f4932b09ae41ca098c1bd0dfa06245a188330fc212941c6840505222be207ec1bd0932046407e8ad515b62b4c56c86fd031211a41c68833106e1ff43f084d7093d03f624c8119025603f40ba8131033e20a40bd8d1482eb34ac6888d290f3e20a40ba8bde833f12640958131031220cc3f0848b094504c669f8d1f0f3e53441c681511532400a07ec1bd0932046437d81311a52347c69d855301f904c637d86df093204ac0c48b43106620bc3f084a5094604c40d384050aa61fe2098c48b1a4d040624c811904b2083408094d1040e1bec2a9813116de2ddc5b68a8b16d611a417e94550ff104c637d8131037e060c5d580fd1741060e9ca81de82631bec24c811915222a3c54a8a8d08d20e349dd86951c9a51c2080c20d093204ac0988661040e17f43cf83af07da05440808183152a2a249e18a8c830704e480284d9201104c65bf8b7d170607d45b440c185b6028404f82590c3e) (ReplayFast.packedGroup 6 0x2fe20a859d251213fc1d140b7810603fc98c40b583960e1421480188163188c2c6800b011a4ce4217842d0d8615fc23a864d05da1a32054c413074502961c486292909028600787b081370f64599816b021607eca024063803e4fe2025c72b0f5602941cb81852a1500de0f581f32085004e80680bf201100360f980988007027c16d82590c3e172c00680a1016a15cc27485010a12141401b86890caa038c025809b0aa603040ea83b100c6000c30081dd045608b4338881b0c5202a40db8013016e02c45708b0915ee2a7c0ba83a7027621043f484e68163067c0808d5d17da352c19a8463074e056488186b32209004e17882f50162004a05fc49d200502c631a815e802714bc05481b705ea154c00992ef107e210441787e90d7e1a5454c84e705023f52054c1b502a1004e140848c8007018c06081d505b61a24025809b0aa61bec0718655016a1414284850109d215cc2e5825901520df43328145054a004c17885dd2982011c00180b1017e033c199832918ee337466f8cdb08d20424187809d16c1033e297855325de034c41f40bf8a5e1bec0c193bb105a20dc99087fd25de0ccc5628469158d02c62a986fb01622b246778ce119e60b042998469172502c637d833325de210c42280bf046a4f741af80c5036e02c416080fc81632c040588af6817f32fc65880b18a6615a2031c0b50a0a03041d881d505b61a24025809b0aa6038c32a85090a0213a42b985cb04b2033c9e380a906fa19940a282a500261774a6080470006018c06280e50162333405f8cf881cb324c67280bf866608d41af40b1816a13a428085090a0a0b6c34486550096026c2b980c1019e0964054866500261774a608003017e011c058835680c713a405f85530ae62f2c0db83e701ca018c977833506662f62072cd37023204dc60b406390821d1441f87cd06ae347c694852d00c502fe58b8b05159a02fc296833302b1033e0ea85530c020774115822d019e0cbc0ba819f10822b6c3c982b7053604cc09d81b71545033e5728d0b1abe353c0bd82c1074e056c27387db0e81030616d80f681630b6c12c86890caa026c02585530e824c84977832105e20ca4199834b0e864bb40548c7d19d61994187801316ca1774298818b013a33d204dc2db0d12012c0718655016a1414284850109d215cc12c809b1646367c69f8dc1037e02c40548665002616742ee94c1040236ac023837d08d20e341ab87430e8e1d143ef87c1079214b425084db09aa37f43fa40b18c0236dc2a883a701621d043e887db07ba27fc27380c51ada04cc09b833f036e3072058c35714ae011c9a48d6c81370b6c344804b01c602d428285090a0213a42e586fd01362c6457f8add0a5e18d49dd8833106e1efc3f080b10c020ebc5888551074e118c72987fc81630b6c34480e3016a14242828aff0a022c64274825901521994009859d0bba53041008b07008e0df41c683c9093e136c87e409b8dfa0b6c344804b01c602d4282850109d2096404d81491b2e34e405880a90cca004c2ee94c11b4a011c29984690a920b040df8b92816302d4282850101c6365c32a84e90b9618046d88463074e15440df86fd0a521fe43d1882f0fa21f6c35f81310a2e138204dc1bf0dfa0b6c34480e30caa02d428284e90b96096429781831a42026c3008d330aa20e9c23187a30fb6122c270409b85b61a2407182590b96060c64a8307016a1414690857303ce4f1c673823501520a0c33280130b3a1774a6082011a56011c0ea837d054a11a4178809b17ca06dc05880db069a0c945368d19012e0c3c41e8b7881370e3423481bf0dfa155409b8109217643b404d8e3c816306dc06280db044629b43bd873901f502a60f2813e8097038c05a85090a02172c12c82db0152012c6de40a98caa02d428285090a0213a42b985cb04b20b6c05480b11b7634ec0608321065e0ccc1788d6906f633f2060ccd3019e030460d40cf85820bfc0df86fb0ab64bbc42088450e8a4f741ab815b046a011c09a8cfd269235a2060c2c10df609640608cfd0c020d146d992f110821d140ad8133036503061608cd305fe06fc11a83650e924e541ab40b18b9602d427485010a12141405486df0caa096406080b10442051c12c80b50a0203040df865509d2172c16d852f030632341838235019e159411c40cf816a141468e81bf0df61954274825905b64bbc9a5884508d24f7469382bb0bba34243328012816306fc37d85cb04b20b6c058852f0306347467186011a5e155c231934a816306fc37d82590292332c69a8d9119ee0b043008dad0aae118c97880e5108a14cc29b93dd1b422ecc11f8a81027e02c411680ce8183172c16d8321065e0ccc17880c10306358c1bd8cf6818334241bd8ce281531bec5898ad915f22c749dd852f105a20dc99080a906a20ccc0b88acb0c022c2a054c6550a9a4bba01bc2590c3e003405a85050a1214042748573014216fc2e582db013e19fc068813f018202a401b804b030e2b6457c8b1d277614bc4168837264206a430081a7159506a637d860f161608b40b881bb28c62a820c3c2590b9618b402585bf09d2061c6698d3b1b360bfc0d4860f1b6607746b48525065e118c2ab82c1037e1bec0b8836326961e3c3a58273051e056a0d4c2c105fe06fc37d84e90c0233f42a68333046a14949ee83650f4e)) (q (ReplayFast.packedGroup 6 0x54c2cb800b0b1a072c38391610d1a0ec428081a32672039c1018145019a24642198e9681cf002c0e58f9a819b072c10181451222221448c84af051a23141de90fe80cf048c08c8125002a054c2cb81cb0cda051c0338203122223a4496888509de197415e90d5019a1d040ad40cd8aaa1f6c2d684e680cf165c08c866d0246049400a81530396019c86a85a321a1019e2cb81190cda048c092801502a6151402381470232048c092801502a6027c06680eb029209ac14688f3112626ac488855509e20b2443e80670eca039a0a4c08d07aa15aa075c015282d033608c81470292048c092801502a6027c00581cb076201c4036825704020b4c06690ef09b2505c87840cd80220a344798893135626744bb826d102a16dc4d485ff0bfa258407589a3019a2f8a0a4c0470b2e19b40918125002a054c04f90c521720a344798893135624442aa84f1059221f43a0875d01ce019c1d893e3282e4302073c8f30396004442c83fb12c20d1c303824b01ce08c20a3c597023219b40918125002a054c04f800b03ce05140388147216e079c005801502a604940a28071008e165c33681ed03d2445c879828d11e6224c4d584f110fa1d24411867d0c5a09b44bb827f02a20f5434b8149220105460a281e7011a165c005856b090a4404a15814989b244420a3c0150232054c091809f011a072c0a3856b282e068a0a3c1cb07aa1a5c0d14145839626f40a48146824b049446e88808233027c00a81cb028a0b3c0a68118829307ac25a4147839626f485a81ef2185051604f8343011a165c00a800b0b1a072c15582ad029a1bb433382f302c6141c781850302ca12b499c843d0ca204c4496890d12462464a6681ff0c6602641e390768263072c01b4123813e0054091815303960d0c0a682cf0dd60ab2091c09f0dd6072c15889a7024627044808145026205fc5e641458246072c15889a713822404098817f027f42ac14690b2827708dc122896f0bfe284a098c9c11202072c0bf9157215e0a4c89941238262240404f833d02461a8450b85290b2e16340e5869106de04ec09f8a15028a269c2b182ab059a1fcc15a82cf124e262c32788a90606462427e8410828b0dbc2cb828305160a4c336920a827f0dbc059873d134e0a2c8a0413b86de04c404f86a1142e165c316813b134e2374145829311521a7c905413b83960ac42b186670fe62854318898a8263240404f833d215a048e0bb82eb061e236208cc6eb0561027e04f85ab06dd0426813826d2105041632c865d136104065128661135503f603f9202813f027c3f540e5824609fa071c3390efa0baa04fc5970ce2037404f833f0b263fcc356409f81c6037497383ef08f2027a071d2e701ba02cc2cb86710b261ab4188860f1f9e4bd206ec5970b261a92069c5d10ba62882068c285205d032e0e5892b13b625540b7898e81630c3c17540738e021bfc50f40698c461b0c068859b0c9a0b5c071831300d2095417881190b821b0c31186f280d31b0c2e0859b0bda042406880e30626188c32682d70b9618b4348813b0d1a4a6c70f857f0ae613a403480fd016203940a3841d27f64cbc0a48073262a034a039d32f03ce01cc06e8131037e014c09f810502a205142a884630202032c5434145975e05146da40cb837e15440808bc119fe14c406581a482a32eec6e18145903e17543ff410595062ed46df8db91b5e11c437e8104827f014c16285bb0c2e3bdc7558ee91dde203c09e874902b904c60f38073027e11c40988a93162a2c5c5898b090e0204162a88104826311c40e0814516422c6c0988b0c828b014423885bb0c2e3bf4407879b0b520f2a06ed32f01ba04fc57b8afd15f22bec57a81c102890526129810b05e2021c1a480ea81bb524406e414781a2188c2cd86c30c9a0b5c071831301ca15fc2bc950f085a0cf473c40dd837e4cbc0a381490692535c15680dc829305246c98a771b2236346ca8cef181a1c0429b8150829314c40a48a7b1b3236746c78cf118221bf40a8c331026e15620a4c7010292299c53a8a4b08ca0cc40668a79037e154409b938682930914162804d17aa11cc2d7414794822e7c5cc8b9d17422e6c0a2c4730263154409840d38292034c5268c5718a6315462785370289034e069814708e21bf40c48105106a17dcaa38c6f0aa2318a069ca5314a2034c52a414996922d1451c8b4b169a2d3c2a88463038204020a3cc6b18e2319463a8531028b15445c7413f946628a45178a2d01a628d2058c6c30c46170435580690c46166c361864d01a20b5c09d868d09d2387c94d85c10bda042407183130b960cf42c28e7905e2094c99d80731fee072c05882ad1e72114c97f81450f6e04fc0ab88dd11250516488884f1256221415d81a0827f1edc4de413b81a2188c2cd86c30c9a0b5c071813b06260bc43778068806f0a6401b88ae8277038c12483ee826313ac08041258336237409d889282031bf429781008213034407183130c46166c361864d05ae17041c383830212049412a82150bda04c41ba868c826315e42bf842c824b0b5c1788119867a01a2084c5c10d5504063d2882f0d7103f61a3812481e7137414989a681cb081413d40e38b82166c36185ef0c46193406882d700d2543c19e830b01e5034e2a884630dfa0412067c26d041e4b3c01193a081831c5c3de83ad280d) (q (ReplayFast.packedGroup 6 0x164c23a847d0c1a4afc062805101f2055c49340f98016072c0a8405186e20de412180f901f6022c0288219128504e6404882f101e1ce4072806706920334026810306e2117c04681cb0b261a4411f813908ea11f430692bf018a03e407d808b0126011c101819711720144465415792420f7448c4139841602342c6859313e217c436e89f50b9e0c1c29486be81a703940338349019a0134081837106f2023409c8a1329de551c2db85cb13ae086c36e847d12a2034c4f6413981ca019c1a48575019a0134081837106f215fc277813902ae05bc10d82190b9615dcaa389f082df25544a394ef08fa16dc4a1415786e2117c046823f02ae53bcaa394a30b6e172c36e89f508fa277a0abc45f0016072c2c989f108ea11f43068a0113b64afc1d380c50e7624ac0a8c2d900da080a09cc0e5020602cc039806706920334026837106f20fdc0e0951b08be02342cb80150016163400885930a92149c24b95110fee1f3c0a8820b012e02f42f888fb0dba04e4069838b0819054604681510b96086c36e89550b9a25620a8c5270afe117c046954712aa0864045840d08160e2c1f484c51402282423b838d13b5039608180b300e6019c1a48575019a01341b883790afe117c348886d10e221cc27780e510a6086c10c85cb0aee218c2a4852702a2203c23588190c220d8442a85b7257e181c41380c502390546059887309de01cc22f87fd140a0d6442382cf05b205dc42740e5816621cc438837108be02342c685930416090407288750dba172c2f8861308ea11f4403860d10ce217c3e892bf018a0f72072c5cf060e528c404882f0d761ffc318862f1096215c0728868819b121c066404d80ce0044026813b88f217fc07494d68273025c2da813a824721b4429886710be03b61d388fa809b18b408180b3056a0dc41bc951b08be165c00a816f0d86125c10d804d10da21c4439885309de090404f85b9109e0b3416c8859029e211c09c8156813f38c433e404d82de1b0c03388ff0c5a040c1b88379043600542cb84970166019c1a4951b0d2205d402682cb05aa0b4c0a786b70f22031404f404d8d220dc41bc821b02ea07040598073056a546c033804d02a213bc07681231352270c4aa898f0cba0bdc191823f226d048e0ba82b501660544277807308be091c0c1865d0cf2208441285f70c2a551c2db817b1272048c4bd417b848e07040bd894105ee0c8c9ee417b82f617444dc847d1369060e2ba801512220b646f3415180e626ac50f89c512ae05ec4c840ed82fe26a44e18955131e097432e81cd233501361b8837904360b3416786b701da24ac4aa898f115607340268eb081db072c1588133059e0b341b88379043602cc15a824702a205fc4c88957039a03b20bfc4ef0b7205fc33e41518d6e02cc1bc845f0396164c496888509de15240a8832b0fc611d4062957482a30704059807308be164c0a840ed859a0b3c35b81c10b2602cc039845f01da24b444284ef0a923ac40a8c445009e18344908919257e11f4062815081db072c07688ad009a335c75740ed89de16e4076817f9c5a53ba0bac1c1016601cc22f8a15142627044a8824705f205d44c5817b134e0b3416789270d6e22a42dc81cd009a3af20bdc2f9048e0704191825d16c61e5c17341758166285415a82cb05a6269c49383230b724baa0b7c103016615d403383490b2e00542c6864f05960b546f3409f802a053c04f892d1222221432e81390a9d027e0e5815d028a027c07989ab02de26a2066c59308f6033406c860c82b316342c985f1144221d44fa815912b1040e033810329ad056604b85d111f604ee7b884d91ed503360e5859308f60334306412386460a52081c57f0d1a072c0338349055a546c22f80c50892040c10082f105ea04642ff80d90246269c50a8927142621b415e813b0b7205bc0e0817a824701cc0e5812302ea26ac50f8873284605620bdd2eb035e0a241f2415982b20dbc0e08245057207b40f7919b12d60a1c3854159839605620bac45f02ee05d44d1817b140105de16381cb10b221c432e85b9048a396c8fe937524e505d622f817508fa05dc4ce89db02f719740b7417784860e9c39d416f839605ba0bac1cb02ee26840ba89f082ef07042a884ef08be04720bac65d02df16e40acd1fd237e07ac0d7412380e6117c488892d1242213c277865d0aa20704091847d02a3247408ec11d0a4e1f4a091c919043a0e9c94e4119889200442c980e9090e1832081c4490022089c08180e881e70a2c8cd81ed24e5027e09980f309be05648d2929303da2442033c0670afe0464059809f0d1901be0058487090601ba08cc11910021faa04fc6eb013d046604f80150396195408c81530d7a053208cc015282e19540e580672a3605bc09140cd849a08c2033c1230b2e00540e5811902a6019c06683b102a21424781866d02ba16ac0af41718b2e005478181cb02df16ac0ae415f8b2e142433681cb002a3c0c1d8871502bb068c0ae91eb09b647e20a8c151013d057626e84df23c50566146829304d50336033809f011a141c06641578396068c22b854e82a3023406641498c5e4fa20a3d113051a43c2066c6f105e5019e0918119024a00540a9809f011a165c005858d0396019c05980cd0dda0bcc33f87a90a0a125499c86d301ce004c1018145124503360598125002a) (ReplayFast.packedGroup 6 0x1aaa049c00b002a13fc09680b306e20de42c681cb07460f6463d8427021e53240498037806e2432049c1cb006e24b4491884f117218cc0498f1080e702648c2406f8b2e1634361864e80db28544d38a07131618cc655405186f2013430f837100ce02342cb859300a21b74a2b86aa80a30dc41b48067002a014416694570176379a028c05106e202340368277032901b6059862d00a20dc41bc821b0b2e002c2c6864f0ca201b41d9806f00e201cc08189cf01660ad404b809d012a19f450989db140222ac410805308c61f043eb409d89de13e44eb4097876628544ee88ad0242014c7794095812a27444c2894b0e9a07340fc4095856a119404f407381660ad44428921120e24b4495821d08ca090427e809e80df013427f83db098618ea036c58d0b2e02cc328805106e20de410d804d00ce0234005855f05e6520c27484bb29ce13fc0cc8071017a022c065806d110a241c4868919109e09043dc406d801601c40e587b701a6072c2008cb5075501461b88379043602cc0268067011a165c005858d039600440368073059601442af82f300de04e436e8651290613fc03880bd0c3e02e407d87b7086a0254732406f80a201cc165806d009a019c348806f0bfa02342af82f3012e13fc1b886dd09d2002c00a812706f2086c05982b5013a24e44c888c1121a264c4c3898f060a16e4058409d86e2023436e83790436002c0e580d1164e00dc03580db29ad025e1b8808d0dba157c17984e9001600540938379043601c430f809d017a025c3db94cc817b036ca1d409d81660ad4496890d117224bc10e8b2723b501be026808d00ce01442af82f300e60b2c036837106f2086c05983690b2e002c2c680110ca213fc0da807101b6187c05c806f012a3d3473387b7019a2472028c00b002a01cc165812700da0dc41bc821b01660ad41b4804d00ce02342cb858d0022164c1d99457013a18b432880bb05e606d4a4184ff00e2187c06583f50c1a10ac06c80bd01ca048c02889f302fe27b205dc5970b261584356409d80ce0dc403982cb00da0de410d804d011a1b7409c94d70c3e0272058c531029102760058015024e072c2c9860d01b201ac04b80d1006e2c9a04bc011001602e449c88c1121a263c4c988570126173c04e407386e20da403385970b2601cc1b48067002a379a036c37100ce0da42cb859300da01ce2b082eb0d5901b6033804d002a01b403982cd029e0da40e581b701fe080a039c3790b26042c06c80db29f901b6005801505a6049c166814f0b2e02cc336837106f2086c1b4804d00ce004405c806d0abe06dc03780950a960404789406f811a33b2036c01100160dc41bc821b01720134046859300da0fd4218406d87660044005837106f2086c05c8597016619b403381cb012a152c0808f3f0b5a3d8a026c067011a005400580110aea013408c847908fe121c24180ed00de01cc1b4837102720b7c36e80bd023e0254036852b1bcd01b6005806d2a36025a039c1190c3a164c23c804d00ce01cc05886c702a102c608c861d090e002c241806f00da4cdc076847f0b26004423c804d2a36019c2cb86a7067602c496580bb012a025e04b80511406399a039c1190c3a121c005848300de01b499b80ed0b2601342cb86a5090e002c241806d08fe16341cf84792a36023400a801105c21b74a1c80bd05ea0c7404b8051024e025403982c5140620f426794cd130d01be08c80ed08fe121c0268067011a04ec0ac80dd05c21b7418e8095001611fc0088487017a120c23c951b0b2e072c07b873500de0144335810502023db473781f31e6d037602680dc82b3164c02685970d4a04ec08c861d009a019c363859308f205467c682f0827703b408c8483090e11fc23c804d2a3602342cb800b039600441bc837101660b3c16c821b0cd6040405e805102721b7408f80951e6e3cfc0f68f6c82730dc41b48e4281db186408c409781da228a04ac097012a251a08fc08d0b2e164c0cb86c7061e1a9a08cc04d0aea019c2c9860b0c121124a31410583960d04a2f4101820a040450a4105820a286c32d89a68207040c50f85bb13b9040e2dc85bd13b503ee2cb866b126224b44278927110a087448c8659009e3bf2026c6eb009903e60e58ef51b923b22076c8a9113603b444440e58396080c2c685930be202547a68037019b24ac2e88906812b025c04a88bc812f025c04980cc812f212c04b88ce81a73b342d68ef2819b0254431409d83963cf479a81eb1cd902560bc809d10a501ce45e881311f501464938907124203b448c404d80ce0d2400880cd0276019c07d81030166013450f80e506e20de40288957043608642e5808b0a21014608180b3009a287c07280670692033402889f3027211f4a7789dd01f24af410e4051812e1744288404d802a505c08180e501a6203c39c805102a2031408f8067023211242fb81c1016601cc1a480cd009a0dc41bc951b0afe117c04a815901164eb45008551023905661fb81c1011a16342c9835b04321b740ac85330fee15444a58a01012e4eb208fc37106f2284c9d6808b012e08644a84095811a13bc27e84f5142622a450393ad0992022c04a8097023e086445e4151a9ae019a028c0d301ca040c0338349019a0dc41bc813900a2251c4f8821b0432172c045851101f70314a6b4051901e1ce440387d108be))))) (q (q (q (ReplayFast.packedGroup 6 0x301c73540cd816e028c066916481ab02dc07d81d52a7e036205bc0d501f6075406c8113016e03dc78e40ff806a039206ac0d5016e03ec60380f70a32300a06ac0b7019b03ec07b80f2816f03ec0ea80d9022203442ce80a30b0e035491280ff019a3b541168c91277e02dc0f3939f1e8903fe3b58785292e500a07dc0fb0b4e03fa07dcea92262036408890c901f6036407f826d0206044c0828c0723d9041608980d1010202e41598eca8207301c28c91ce820310941ce40ffa29655bc91785192a8103ee07d80d10b3e491207dc0d10b3e169c06c8113227647dc07d851923e103ee068859f0b4e028c60391e881ef301c0ea80d901f203dc8a99129088d03de0ea80d901ee03e6068943f172a01242c393531fa60c2c187812b178e200207bc1d501b2301c08980f5a08a037628c956a81ab044c08880d10b3e028c2c49145244243749138fbd04da01f401e80e500463d1406a940f259e500c91482e505064bdc91540d5807a01f40ce80a301a216742c387810e624c7c07a922901ba4f8411080d5086e525428c921e81bb1bac28d922a81b3037406c40f3a3ca452a06ec0a320a203442cf957f29d6415c3dd80d127b63dec03f90570bd23ffc05c82b31d050366051903d07660344821859f208e028c81e8c07207e11647bc807f01ba3a0406c80cc81bb028c81e82b301a3037408980d081db0c447e940dd81ba03cc22680ed020e484c28c914281eb1374147814281e70ecc06e40f18b46486a076c107242103ae03e80e5800a1c4c3b3945c81bb041c051920e817302e49e2876c81b702e406cc0630ed9034e2d1925e81a3041c82740cd84da02e2065c6232675032632786530a0251b2063c3b329c6058405ec55f012102ee1a09472817307cc00f81d0813b13ac04e40b1806a134a04cc099027d026e2bf809a815f00841b6409f805e459a04cc133179901862f48060812f0e1ca8340958222468a049c02701e901c600b866e80df009c1ca406d8b8a3742033c03129a900e601c8e2e80a70e0c9d940518b4a1f72027c015029623bc4bb8987111e04d4009404d91ea216c0638962806f023400a800b0396019c026804f00a60bcc07580510a121414280806d07620d04156867f006d0146026808d00a60bcc0278067100201bc028807100da058c0b5854b013d01b602980670b2e00542c9814f00d901c6026808d00a60bcc0338597002a164ca4f806d8a9602ba028c067009e2004037804d011a014c179801500da0144a4f80b080db019c027880100de0134046805305e6165c00a858d0b2601b4363945704f60264328406d8b2e00542c6864d0c9e140c13d83671bcd0146033804f100201bc075804d011a014c179805100e2164c2a58f8d036501462cb859300a21aac028827f00ce013c400806f009a023402982f30b2e0054005858d0022164c19d9561268a4b2c0da8de702ca114c06d843d01721a941d081310bfa17d4049405180ce014413f83b100ce013c400806f009a023402982f30016163405d850b267201b40b2843d012a04c404b8911122a097448640bb809a023402982f300ce165c00a85930133140c0a7854b0d5900de36980e704fe080c01b800d8396080c13f800b0b1a4ce4a668097021202644e9800d124502660e581ff14be02641e089188163164c2cb80670a96014c057d5610d59027e0808509087a072c0af8a15134e275c49389650b7a03cc8fe406d809a023402982f30a061424256804f00ce01bc04f858d0b2e1944036409f82e2057a04ec5251539024e4868b2701a101c61d98597002a002c2c6814f293e1424281816502c64ce421e84ad0ca204c4493890d1232248449183a702120982037c1cb1bb1014e03385970b26158405d86a500a30cec7f9404f809e0dc41b4804d00ce0234a2b80bb05e6059c0d9404f81660dc41bc8369009a019c046801500160144a2b80bb05e6379c16582cd00de024c038850b009e195c024810f012a1edc42782751109013e059806706d200541b894570176379c1668093001601c41d88051059601bc026808d05e6013c2548095012e04c4486891902120f0404c8422801b072c029834f001a223a04ad4cd1322243404e897c809f02cc026808d00ce0dc4a2b80bb05e6024c2858369002a379c166800b00e20ec402882cb00de06cc09981b5018a13a42cb85930996049c5ed80950d5a1aac04f804f012e3bec4698cd11231025e0e5843307ca2462027c3b1056a0de405880c9012e2214493891902b6013c3a0884f0fa202f40ab40978166002c03883b106f2072c3db80bd015e03c43a680970dfe032c029834f039a2222065c5970b1a164c4eb889b139a15440df84610239032606481ef06dd032648c83c1078e483a058c0b3001601c415a8efb0daa19dc0588885125a249c48c821d037e056c37f85fd0a1e1d2c5c889208163146407c409f8166002c0388991111e24344be8053013b16f476d4095802a019c1b4837128ae02ec6f382cb001602cc028806f009a023417980930a16132c5ed87d90369024e046837100ce0da400a94570176379c165800b009a0bcc27f812d032a03ac059805100de0b3427481b5056a0de49ed80951c06027427f800b0b1a0e8c2f58092813b0f7c023806b01fe08642168b5f0192261c45288d5060209449bf409580ce0dc4a2b85970b26) (ReplayFast.packedGroup 6 0x1848a1413b870a03ea030cdf100c102662e286eb29fd02461fe813a80c345148a380912b1203cc03091228123562404c80f3031e448c8a3809110fd05fe041817e812302440c5418fa24603ccac49147031e4514030c02700c242b49ed82171f2200f49db83fd2299063eac48099224645142be818a81ff09b400f80fe83174504887914e8133062c8a44061870a0aa403080070131062e8a180f31be2019c8a28179229906266f89144830f1db43c3825f2531060e01a8c0e827f0e2409f417f805e00620bdc3830b3e04da0a5c629296d02b60ac862901b20ec41d98175015a0c6c0a541798f8e3972033c1190149002e005806682cb002c3cc415d8016307a029c00b00a5029600580a4829b002c99d40578016015a04bc00b012d051e0059080828b002c9cd413780164e8a092c00b2151043600594a481f7002ca4240f980165402073c00b166d0386005948881bf002c96a40198016006206bc00b0b31032e01392c703b64fda063c11902a102f600583830b3a521205bc00b282102ce0059302814f0ff49f8409d8016032a04cc00b03ca17a41d98153003203842af87228123002c2cd8621070a5212046c00b0b3e00b41c18161166e044426183a3271e04b418a801080d7045472e404f801600aca718161166e4df41a0806b0ef20ab406b812706f2029ca79404d877a01ba006c499001900e61d980c701be538a01bc59d016d00a6179808f27e500560058028802718ac21a84310962129c2e491d5287900462a080ab032d003608a84908017165c00a849700164f6c01b81cb1c060432005c17f02f611447278137002a00e404880370502003404e80150016004407d872e801b072c05e817b007200540488137011a05fc0c482f3013200342b180f90b26004401b83f30502061c4b18013082e16040268f8a8027002c00880150e5e19542cb858d0396013c33589c50bfa1bdc4e182ab04760b2c16680b3122a26d40a2817907c226fc3288012816711bc2db8e34809f005400580b30a0219fc4df86d3002500360468597002a002c2c687a90cda02cc210867f2672039c369827f001a013a04cc037026e005401c8091017a063c14081cb056204940c3899b138202640ae8147051a146c890412591ba04944544137980e05fa05ec03902f6005405e814c81f7270409b8192807300e40bd817f0886023407d836f0a0e0ec42d69144813b1a6c0af40399c9e060c727836f031e00dc046800b0b1a00442c9818907e60fdc01c82e51f96490403e809d05e6140c28383b12672057c20d8733015e061c0b28abe813b11440bd403982f6062404680fb1c9e00e41b7818f006e0a04005858d0a06141c28483b1138226fc99c89b5138a122c90986ff1f8248841c7807d21a60edc7ca878725a602720c4c0110b2654420bfce4f02fd03e60e580f8830f063c01b90ad05ca43aa0bdce4f02f605fe01b817f03072fa401b81c482ff44b48a4417b8b2600441fa41798022164c23b812082ef02440a6413f839604fa0bac66b295a19c20b6c17302da0b3c97241718b864a420b7c5c707da110c07d416b85ca098a0a5c47726b1043e0a5810e82cf171c1f94151806e30020a5c4a7079e05445ee839a821f043c02d83ed0896052a087c5870b1e0724a0d40ad8c52123c1cc83b080bf095c24080ad00be043a0afd2012ae645120adc4b3022612420acc4b10c4a123a0abc02d298d019e0338031183d040601884ab02010546004806d2671052e18d82f28293107c1eb802d279504fe312933a82771f2c3da83eb07520e4a099c1332435007600e8f0a8273169c7c2401d8046007473f4135841e3d22099c5a3242904c60988023003a3ad2098cf2d003e39a2010c02700423aea095c2d10d160ec2091c6c90d8a1682090d3ef09fe0bca08fc36903690476a6983b2823301b42f9410b806e302a060c0c1071a501a014c029183d041e401876e820b01b42c4802702071c5c3da945a81ef0c2c8d940ed8b36194c2fa84991c81038ea6e81e0816f167c7d9857f1055028e71081e480cf01b4004800f082e4b8403393b52752539c1e6844f08961c24179406d80da02dc88a406d80da02dc8bd406d816e028c8bf93db00d903468e085a3238d01b60368113016e408a036c0b700da448c0ce8f9e80db301c06880b70b3a16242c380e300da511c1b5837305d644941d985fd0d59038e09980ec80db038c09980d5180e02dc2c3806d0c1618342ae912507de03dc09982b101a2045ca1f804917da0ec405b80d10b3e0f447d4820317e62fbc5e285b9091646da036cc07016e01b489240f98ac655c2036c133022e0354068943f016e167c2ce85890b0e00241d9806d0c0e012407c813305621a943568311260a0e747d48103051e2fbc5fb865917e5040e8df85a722f103e6068859f01b220aa071c13301aa301c05b912501da03e41f780e326a503e609982b117e203de145828f22f103b606880b7180e44941d981170b3a161c64880f91f0616242c386ad01da1a9205bc0f7016e560207dc45105e503de07b80b7228103de07b80b7209a044c28c920481ef02dcac140d9879e0ec206ac1b10abe0eca066c2d929b502de05b80cd01a2167c8a740cd816e03442cf80a3244e02dc068859f01f6075406c8113247a146405b80d10b3e42c205bc0a3016e488c06680d5016e)) (q (ReplayFast.packedGroup 6 0x3fba006cc07000218a472e811902760032021cc07007f00047f44039980e00040218039217e0004603811500e500e60218c070002018403e803901460b9403280a5022a4ba472e804f23e64aac01f92ba809f045472e80c323e24b3c3c380631d92013c81f40c3807e030c96940a5a19a00fc3898787259e442c9dc900680cb301c030804300fa301c00090df07664ba4032923301fe3b5ca7190528147010c0008c0721be062c91b4039980e0004013801f035a43e401c8eec808700046038043230101ce72e91ae8087301c0308001008601cc7dc8027242101ce0a38c070002169c95240438002301c030807d007a010c1728073022606b4389878704ca0a0c0688629014640fa039cc0700c2010c00080e2808701f460380010086034c036811302a201cc94092af0f8e029495440e39cba0b9403e803d01c61c4c068947881c7301c013927f0b4649ea069c00100863974068803d00fa1c4c3c38c072806046424b81510c4a4ab2068cc07051e48d2021cc07004e007c0d6928100863bb2039c03d0e261e1ca1b82e5212100367ec87c71fd500060638001001a02b472e811307ce0184039851d20f501ce01391e68003003400083a500e6034c068804f822a0e1402740d3800200341d283b300ca538c068c1a7004e408a065c3e70111013ea71937d2772046c02740738002019c0068cb71da6007c8be400180e60acc0008e77000200340138fdd0b463f6a039c001001a032c0ad8072819739cc00f8f7680e732dc7d0801f1ce90006006800100e643142d190c280e7007c03982b31d42007c2d18e9c80e7009c86d4001800206e40684001801a000400f8023037201cc06980cb1e01034e1e880d9075e040404740cb8b463bfa039c2b31ce10006006800100e6497c2d1925c80e7009c8cd85a3232d0006039800107ce018428e93b920f5000690d828f001a00041f380610502035420d819d286e2f9c3c0811d02564c7c6048c050cb2050a039c00d004e0f9c0db918c80cf2e54069404382a201b40d2400d80ce010c00693b90271019e0218159277218940068385029a169c03f803f20ea040c84d404380e6019c021407380e63f8c0064073801a07540398b9501a64ddc88c819304da01fc01f85ab0b4e032c9464073801a3e640d0807f1fc216ac2d391bf04da4ad2021c043001a01cc3148a3721c101ce00681d526ee010c00681a107620ecc5ca83b5086e01cc069c115056603640bb815b02da047c0b940738b56169c959928d07fa06fa021c0d30c520e1408c80d700860a0ca8f4043801a1f9c069800d264e01fc314804327ee169c071942b00e5038e03f862900864854081924281a700340ea80d326ee1fec8aa85a70f0e46fc26692b481a716ac006406f85e2089407140658abe456c0da400d818e01bc006862907ce0ecc1c2811901ae180c33583b10a0a19c414f868f02b2397408980610a3a41ec08c8179014a493a006c00d1efa3f0c006c06f01e200340dd8035030201946e682b301a501966e68fa7076610dc1d883b5146e163c25c8115037e168c1fb83ff07fa3d6493a915b08aa06d473c817729c601920c0c03d03650036078800d037600d42d18ee10566486a006c0f1006a00f403781bb001a4ba48ee400d8b4643a41d883b3076a10dc0df83f707fe0ff40068a370b1e0ecc25c8ee11ea23e9c7f2915b08aa00a473c81b50bea4b9429d8180801b168c00691c30e324ada078c0f11f9a06ea078c1c300de06ec6e981c102b203c20e1c06f0376070c03f86250206168c09f924c83873f346e981c18b460702006c7b5223600348e141c1a4a207dc8c5406580ca32220dfc7af072501be063806f1cba044cac4851d209501be0df91d8801b0ec41da800d00dd06fe2d181ba8297044c0a54025804a544a0bac2d9296102c601280b082e305d4a814039822200e208bc081022d04c620a81708127024c098404b804a012a02bc62900ad06f601e80e4837749240dcc3e7036f147403041038f8e040a034d23d00d248ea0cfc19f23fd06ce2d190f4836301b46ff41af9e9603e476d41a18b4e06820a2c51900c100e601c8144835b009c83841ab80f6067a041c0830031067e1ff9434831309b40c44195841e101c0ca4147828e067c03040f3870603ca0d4d29325060acc77b419f818e067a0d3d04f056641420d2c1450c5617cc94741a386e61b445ed41a18b56445a01bc5c50706042c0bd882b179600da0cfcfb1028e066e28c937883334b149cf41938b4e064a059c627016506560ca8004802718ac00794af0026123a0cbcc0722fd004e2078539082a505c0078012828f16b40a34195a586099c02541938b564ad203cc07900fa3c120c7c02f02b906360b2922683134c240e94175804e008c7a141478b4e301c911411780f63c6a079c02d003102e6066820880c3451c05c80f300c206248a9851701b20e0c8a4862902b20ecc08c81750c06035a05cd123031a01848a08193228e06248568489017201ec10b8f1b1f2600c40a3806d031e045a05cd14b01720acc75340b9817209b405b914e832701840799149015a06220c7c3b1079a027a0c6d58901e606240a9c37d055217a41d981530abe519a04ac161031d00462cf8033040a130c0888053011a0e8c23e83e30af2058c04a85b1031a00420c7c4990da5062e3158a3680c3) (ReplayFast.packedGroup 6 0xcc7df81651f8d00ce60380231dae48cc917803501de08140f98080805f09b40298075006600bc07f8fc303e638f41418062805f01946038ed6803b0064033921f031a00640198fbd00ee008c13681bd21ba00bc00e40678032014c04580ca80c7078c1bf8175041100be136862d0046022c0b0806a8033505c033807b017602c4064802f02ba018400c8519242100661c2802f003201d40ae8061004e443c09e80bd0afa01cc0328ed71f7e3fb4031934d0eda1e1c24c945104ce4d8c0b18e4480e73e2c74a90df00e64392064cf431e0a399c8878f4f0afa3d340398c071e8d01ce1fe8072817700840c78f4880f7505c03392211e8a00bc0ae80c880cf505c03d8385017603447dd8ed300ee03fc03180670eda083c9ef921481a3301c010910f017a15f40328ed71f7e55a491840bd80ca48ca05dc07b0163301c014407b8046483c7de807700f63b5401a870d0e4a02c4911407ba82e488490780c9070e451409e90dd00f6489c0b0802b1f7a01dc011808b1f4e0a8c04e922511f6101c037837304f253cc09381e7030a54e49cf407b82c200ac011808b0c5a09b4035c1a329e6079c71e828326f9015e01a91d701610116092921e807f00f486e401d81fe3b5200dc003003a044c00d904c803b006c0018389003a3d040bf904c803b000c04c806b00364364022805524060074314802300f6067c02a920300f6008c9df81e70c5202f40cc9208803b45ec00dc0990006007400d403b8046065200ec629045a1714375807100ae4f8200dc0030036044c02a806120be1474829401b807653141418055000602640358fd10712006c07c801d02e202eca99401d808e53141418055000601ac1c480f300c201d417282650b4a1e1c87181af0046529a00dc03b0132007401f801b00060e240bf93ce8037000c0358055298a0a0c1c4801b017754bc0228061022e0b94a20403f80aa54ca00ec0991fa24efc0f38055000601ac31480df017a052c00e8fff008a414c785807b0e261db49cf90588077000c1c4803b01f24efc0f394c50506015404c806b1fa248dc8758f53008a008c03d87130eda1e1c9cf803f021a493a01dc00301323f44035803b00aa18a41c4923701a202ec0bf905e81a3052c82f40bb817648740d58f528177009c0118f608133000c000931125bd010e90c804320b5017e90880ad20a5015605d805e80074f6c0014049806601240c88129043e0152001c0d30006005c036809901ba498408580d081bb0264001806d002e034ca6293bf0362042c14181e701ba469433d92971c7a009c00f85a303510376001809900da034c00b810b179d026600180bb0132032690f85192289026603680d3002e042c05d80610a324ffa001c00301a648845e7809901c6034a063c627017a031a001c0d300060324071953524c5032600180d324020264a9a40c78b8a4b42001c0d301ba03a411694c5277e0a0c0f3800322fe489c1368e3d004e008c063920e8007188ca87859b0d86032407b83ef0c9e186400140e981ba017c069806125be45fca8e90dd01d204f490740e9a98a0a0c06f80b711f63d149d3922681bb034c06e931101c708a411694c5277e0fbc29586cb06e90326311950f0b361b0c07b80c881bb034c11685c525a24c42069c0dd01a6038a06ec0d301ba0182069c0d3017708b4a6284530b8e5264a5d80ba80434814010922c81a7034c02f80e3a08a0182069c0d300be035628d806081a7017c9839152817302e48ca40d18b5249ba066c02b019a087c0fe940507c213fc24240c781be3d12061c5a9018500ee01d80451d45017e02f9558818b169494540c38b4a445a043d059041e3c2a02fc08708a608b49f380e900be078205cc0212359024e154940106fe02e40a74083a2fa124c8c1405d8f6a017200dc01b0106024a056c625285502ae2619382814b105459440a38062057204fd4eb016e417a006c00d019a0aa47eb940081030ed402c4073804e01fca274067a432027490b40658042013e1f38144804300041f38061004247440a38fac804300048c183e700c20004010804f1e5e00041f380291db2020407f923d1fee3eb2010c00107ce00a476c802100c2020491d804f00da3cbc000923903e6018c3b69055273e50fc7a48b95013d013e00083e700523b64010806101023cbc00f80c501fe018c91e876d0f0e41542cf94510066014c261826701120e8c055812e80430f9c0ea8029009e0004010806123a23b6400091831e5e0204000838501fe3fb491e8e0b247602747d6402980c20acc032802924050196032802926f101960148065239e484409e90df02a64d82032c029000248b2014c2b30051013e0009212805300a428c851d00024902014c04f1fca0e140858b950052048c1ba404f8a32000491f80012269010e089805280034f6c000403fa4a6500c8c6403980ee3c6a006c0cd260100066038039001a000401f80ad1fdd00fe01f8039801a010c01c8001001a02b491a4039801a00e4021c10f07620ecc22584128073003401c811500c2031c0ac8001008648da01cc00d00c200e43d8806700871a4414086550002480c917923321be0b9433a819d01b203543438c04807300040639236801b0004603800d24b2010c01c926a8087301c1c2862902f2046407d92688073301c8de400d8002301c01c800d0086))) (q (q (ReplayFast.packedGroup 6 0x79c0f181e1044a53cc0b48161055e05ec8a74039a6ba1e1c3b6948f0716011c01e8039011a167c04b80c280734d743c3876d291e00e428d925280734d743c3876d291e16a441592508063002c0038039007e4d743c3876d291e052401683830b52010c0308031021a423a021c3a5251202fc20a8e4702de12f4a3b403f80ea01f454d80608073001c019935d0eda1e1ca288087039e079c0f1828320260994172809e806b04d491d403380f200e2009c04100fe1c3c3e4871708724d6c0608012805f4854a0f9246803f01dca93400b80160046a4e80068017002c003801f191d003ea2c80068017001ca2c80070016018400780110082548c3da807d005e00cca99851d1dc60ef49b8813f249d00ce0209533006606c402e4033827e05440828edc805f004c02f851d243a02b482f4013816e37aa008c00f000e002c03080f500c2004431680412a461ed400985191db20ef40269371093201a2009c061245a16a409e8493246a024c86f401181ea004405b85192425004605b9210801f001c005801300c1002e0058df1000d002e00380412a461ed40078c8f0022013424c800b0c4a171c03890368017323c02095230f6a013424c807d015e0fdc45b83bd21a61e1c3b6948f24a60b94132905b0506078c089818f03ce002c7a74011800e00446f580298c4a0e1c2cf85c701ad004686987870eda523c00883c1248900460218085248a3d3c0f9800a801f001c008916b000e003c008914309263a9c01490ad0b52024c8a8402989260ef402084db2026063c01c80af27fa0fdc59a4011800e003c0088029242600bc7a48035247100be90985c700fa02bc1fb936480530e1c01980290b86166c99a809d0b5244f2014c03f0052044401780450b52024c92695691ea101162d48093243500a68279059092616a4ab4851b20ba5074014403f80fa00fc6f5813d092602bc872818f080e3c5a01fd04f027a3ffa019c07d007e01242e580450a3600bc07f92191e9e16a401a8f8f0065012603e8045005e03fc90c924b2ad23d3a022c07d01fe486409e90e680233b64003800f1da604f42498e950126556a007c00700220114024800f0986167c970938107ee1054201803927561e0c79140498026130c2cf92e127020fdc20a859f0b520e1c2e38137249a559c7a84013802609b4a454045800e004402280490b3e0e1c00385c7026e5532024c011008a003e8a785c701fe003c01c4045807e41542cf80450a36027a022d0d30f0e01f41c380db02d616a402292550b8e04da01fc07d008200fa022c3870b925204923403fa9d60392019d253024a4942008c0331d4e00fc76c862d008201f41c583a501ca09a401e80111d2900f6020807d0e221cfc0ce803d0b6500fe02080eb04da3b7a01ec4db0a1e05f40a040339d4e010403e8033016e2392019ce8b01c900c684685192129004e869946080130e240294007800e00cc8bf4007806648040198fbd001200cc003922b036e487a003c007002600cc8288113031d004e0098007006600c490790512442124c0c740318062105c2cf83a309864142009c033228a00240198007245602141c3957300fa00f40228013002a014c08a810902d61e1c9078027007e1c4a022c085082e059a01ec0330012001c01e8045002a483c2499220808b00240199573002500f6ab98013003b00542e3801c802701f476a8183244d003e00e80a2800f00cc02292212446015c00480131daa01649078049000e003c8a2815f20a2033401e826d2772489a01ed0511e8a01dc011816b020e061c3bf88fb0e2604fc01e922721ba0254a43405980663d140118009005a0124050815f244e033c0c492250416105405f8131279214ec0b74049870e014c82840139e8a01dc91180490026036c912826d014a489a02bc033001248aa029c11327b101267a29223006a483a022c009006648ac28d9144806b01dc0118056806700046038021006600d46038517240500d60048033180e49b400092710a324562019cc0700020084603800901aa00ca005c035001500ce0329236805f04440c7400b80ee002a014cf53031e417a00bc07d00c1004e00f8077041e1e0a006c4bf02dd002e0778058801300249008009180e480c000814524090026005800922fe00040418001001a02e48c0851922450026005806d0012004c9078493002d004e009921f20a2451408985192441005e0a8922080273ef42e4801d00263d149108023002d0076007841707e5005e03683e7008a48a48a2933f23510026004800f000202d400b9213003a0514908401d801e000400480b500da04940994017801a17140368017290201949b0400d80da002400785c900b60ecc22583b1024202a2005c00b22fe3e7c0009183001a45f40cb9181005201fc7588cb7006a1c5c3da9475231215f4a5e9186801b002c8bf80b12046447ca1f85c5070a189c05980d929022e540638fb31b8e023c00682250091002e005801d20a20194829401d8016301c828401980ee54c2005c019003a00bc058803300a6002c0b28f4e80a7019405b92328067014c03a803300163c1407f8e668067014c03a803301fe01947df403380ca3b5a017c019005e00cc05b922680673b547de805300ea03fa017c01d1e8a006400a92230b4600dc914401d8032022c011801d00a601d4058802f00ca) (ReplayFast.packedGroup 5 0x1ca2c8011000a001c006813f001201046e9801880130034002813f0012001c00b8034801b0024002800d0016001c0098039253e005421c800e802b124c9ae946104ce010438b87b50b7e0e949ff8ff1005600d42cd86211ff2033403786cf0ca603b424c8319072a16cc09383bb02c24422009d213028a4b5a007c0410e2e03045fc400980160014003800f027e004c00480750061004ea75946121a637c2007c00b000a001c006800f26ba1db43c3948f070e1694922809d249248e428d914a801f00a4016400580220014003800d001e005c009935d0eda1e1ca4790592772492a009c013002e010438b87cb014e54ca009c01726ba1db43c3948f209e4ee490c400f800a002c003800f00fa171c019801500e218a4aa6400f800e5544003800b001a0014007804126ba1c5c3b687870f6a171ca2880130056044c0c7803b1021004ea75862500e2415c00a94331e15003e007807d2285003e062804126ba1db400795570029003e386931f209e004c0f381e1044a003a009d39f1e85003e01581e329e60a0c0aa816121b6545c8a14005802600340058007240a00149a180fd00821c5c3e5800f005e49a2007c7170122480a002d205000a01dc8ff800f1e8100169a18493002a4824020800509263d04107801f080e099c826802b0095004e003800d004a004c01e807f245900f691680410e2e1f2c2d293f124260ff49584013802600e603f95328027010438b87cb002654cc017c43901824fc2009c5a526ba1e1c3b6948f24f6145c90c801324390096012929f000d00b603e9148804b001c00585c700820034014935d0e2e1c3c3b687870e5a523ca2882670b5216949e7802b005a124ca038015093204bc096818502c200bc09e8f1b004a4532017cf17004a4392016c02f243100a603e80332286003e2498014801b0044007800d0016001c014802d00fe0f9c02080612a461f2c018942f07ee4fc2014c00d0016001c0149532806b4d743b68787291e4a8a014c01d005200cc018d35d00331db43c3948f291500360068007009e4a7a006c00f00160034003801d2a650036003800b0062006401f935d0eda1e1ca47800d22ee1054055923c801b00fc9ae87870eda026c01685a9001a0184a4785bf07160e0c023945104d2022401e80e702ae4434070910a801b105400693c8803300c40058007005a00e400c935d0eda00d40e781d303ce09b40f181e1067e0894a79816902c20abc91e859f012e48b201cc03100160e2c1c18047000e00cc9ae876d0f0e523ca28826900720184044803d01ce437a01cc03326ba1db43c3945104d2523c04d802d0b8e324401c8403039e)) (q (ReplayFast.packedGroup 3 0x6c028401da40e169c8e4801b803212240014019803a16b400d8018803b3e9400c800b0037000408990508033000c00791d0802f301c8e7401580aa0012009c0010021003e0088c07001a051400740118b5a1f52007c5a7180e48ba006c0010041002e00d800480130264002400380060012003c00122fd00160038fd1000e00140058007001e003400480610022169428e9248802350b49e7400d800e4a7c0068007001e169428b9248801f0024a998006801b001c0028009001a003c013814526d5003e01392d6801b001c1d28009006e4c42004c005000e0024005c0271bd50026005801d000e00140118810800b) (q (ReplayFast.packedGroup 2 0x249078159244e09b400a81e7292e38f200ac0170025002600090510002004c00a800f001218a47a2921f07fe005c0f380012772123c913849928fd005e9df8004801f000400980050712003c8284015802a004e028801300024732007c17f00360064007801d00ca005a00cc01f003212240019350803f) (ReplayFast.packedGroup 1 0x2000c0028c0700c20014003819b0019001e00091d11d82301c002c01129c900060098001001648040038013000a00040078f450046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32870 : (runProg 6 (evenMask 217) (s32870,get4 s32870 0) p32870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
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
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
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
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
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
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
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
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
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
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h45 h50 h51 h57 h67 h77 h82 h85 h89 h107 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u109 := (R u45 Z2295 45)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s32870 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R (R Z7177 u10 10) u89 89),(R u1 Z3 1)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4634,(R (R (R Z7634 u21 21) u85 85) u89 89),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1934,(R Z5262 u107 107),Z1934,Z1934⟩,⟨(R u119 Z2823 119),Z6274,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u1 Z212 1),Z4054,(R Z7260 u10 10),(R u1 Z212 1)⟩,⟨(R (R Z1358 u82 82) u89 89),(R Z4883 u107 107),Z7747,(R (R Z1358 u82 82) u89 89)⟩,⟨(R u112 Z2071 112),Z5431,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3082,(R Z6751 u10 10),Z3082,Z3082⟩⟩,⟨⟨Z385,(R Z4230 u107 107),(R Z7364 u116 116),Z385⟩,⟨(R u32 Z1531 32),Z5022,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2280 112),Z5587,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6883,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u45 Z638 45),Z4434,(R (R (R Z7504 u21 21) u82 82) u85 85),(R u45 Z638 45)⟩,⟨(R u96 Z1658 96),Z5131,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2483 112),(R Z5732 u107 107),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3555,(R Z7045 u10 10),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R (R Z7202 u10 10) u82 82),(R u1 Z39 1)⟩,⟨Z1148,Z4714,(R (R Z7653 u21 21) u85 85),Z1148⟩,⟨Z1966,Z5315,Z1966,Z1966⟩,⟨(R u113 Z2921 113),(R Z6425 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z269,Z4088,(R (R Z7282 u10 10) u116 116),Z269⟩,⟨Z1396,(R Z4931 u107 107),Z7798,Z1396⟩,⟨(R Z2158 u10 10),Z5453,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3135,Z6777,Z3135,Z3135⟩⟩,⟨⟨Z501,Z4282,Z7397,Z501⟩,⟨Z1572,Z5052,Z1572,Z1572⟩,⟨(R u45 Z2319 45),Z5616,(R u45 Z2319 45),(R u45 Z2319 45)⟩,⟨Z3337,(R Z6939 u77 77),Z3337,Z3337⟩⟩,⟨⟨Z738,Z4478,(R Z7526 u82 82),Z738⟩,⟨Z1762,Z5155,Z1762,Z1762⟩,⟨(R (R Z2574 u82 82) u116 116),(R Z5796 u107 107),(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩,⟨Z3616,(R Z7085 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3883,(R Z7220 u10 10),(R u1 Z101 1)⟩,⟨(R u32 Z1216 32),Z4758,(R (R Z7672 u21 21) u85 85),(R u32 Z1216 32)⟩,⟨Z2004,(R Z5357 u107 107),Z2004,Z2004⟩,⟨Z2978,(R (R Z6490 u21 21) u85 85),Z2978,Z2978⟩⟩,⟨⟨Z298,Z4138,(R Z7313 u82 82),Z298⟩,⟨(R u32 Z1425 32),Z4964,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2181,(R Z5475 u107 107),Z2181,Z2181⟩,⟨Z3184,(R (R Z6806 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨(R Z534 u9 9),Z4326,(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),(R Z534 u9 9)⟩,⟨(R u96 Z1604 96),Z5075,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2389 112),Z5653,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3432,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z4530 u107 107),(R (R Z7556 u82 82) u116 116),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1828,Z5188,Z1828,Z1828⟩,⟨(R u113 Z2712 113),Z5852,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3656,(R (R Z7111 u21 21) u85 85),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z183,Z4012,(R (R Z7238 u10 10) u89 89),Z183⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4810,(R Z7698 u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2032 48),Z5389,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3018,(R Z6714 u10 10),Z3018,Z3018⟩⟩,⟨⟨Z342,Z4182,(R (R Z7336 u21 21) u85 85),Z342⟩,⟨Z1478,Z4995,Z1478,Z1478⟩,⟨Z2210,Z5514,Z2210,Z2210⟩,⟨(R Z3232 u55 55),(R (R Z6827 u21 21) u85 85),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z593,Z4374,(R Z7453 u77 77),Z593⟩,⟨(R u32 Z1639 32),Z5102,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2437 112),Z5686,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3464,Z7000,Z3464,Z3464⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4584,(R Z7583 u89 89),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1868 u116 116),Z5240,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2774,(R (R Z6175 u10 10) u77 77),Z2774,Z2774⟩,⟨Z3710,Z7140,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R Z7181 u10 10),(R u65 Z21 65)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4658,(R (R (R Z7638 u21 21) u85 85) u89 89),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1945,Z5267,Z1945,Z1945⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R (R Z6304 u21 21) u77 77) u85 85),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z4062,(R (R Z7266 u10 10) u116 116),(R (R Z244 u77 77) u85 85)⟩,⟨Z1373,Z4904,Z7753,Z1373⟩,⟨Z2083,Z5435,Z2083,Z2083⟩,⟨(R Z3100 u116 116),(R (R Z6758 u10 10) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z398,Z4256,(R Z7371 u116 116),Z398⟩,⟨(R u32 Z1535 32),Z5029,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2287 112),(R Z5592 u107 107),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6903 u10 10) u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z695,Z4444,(R (R (R Z7509 u21 21) u82 82) u85 85),Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5139,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),(R Z5742 u107 107),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3561,(R Z7052 u10 10),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R (R Z7207 u10 10) u82 82),(R u65 Z62 65)⟩,⟨Z1191,Z4733,(R (R Z7658 u21 21) u85 85),Z1191⟩,⟨Z1970,Z5326,Z1970,Z1970⟩,⟨(R u113 Z2933 113),(R (R Z6460 u21 21) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z277,(R Z4098 u107 107),(R (R Z7293 u77 77) u82 82),Z277⟩,⟨Z1406,Z4940,Z7811,Z1406⟩,⟨Z2166,(R Z5458 u107 107),Z2166,Z2166⟩,⟨(R Z3155 u109 109),(R (R Z6782 u77 77) u89 89),(R Z3155 u109 109),(R Z3155 u109 109)⟩⟩,⟨⟨Z507,(R Z4292 u107 107),(R (R (R Z7405 u77 77) u82 82) u116 116),Z507⟩,⟨(R u32 Z1576 32),Z5059,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 (R u45 Z2351 45) 48),Z5623,(R u48 (R u45 Z2351 45) 48),(R u48 (R u45 Z2351 45) 48)⟩,⟨Z3355,(R Z6946 u82 82),Z3355,Z3355⟩⟩,⟨⟨Z749,Z4498,(R Z7534 u82 82),Z749⟩,⟨(R u51 Z1771 51),(R Z5159 u107 107),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z5806 u107 107),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3620,(R Z7093 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z146,Z3976,(R Z7225 u10 10),Z146⟩,⟨(R u96 Z1229 96),Z4773,(R (R (R Z7677 u21 21) u85 85) u116 116),(R u96 Z1229 96)⟩,⟨(R u119 Z2013 119),Z5365,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2988,Z6543,Z2988,Z2988⟩⟩,⟨⟨Z309,Z4148,(R (R Z7320 u21 21) u85 85),Z309⟩,⟨(R u32 Z1432 32),Z4972,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2185,Z5487,Z2185,Z2185⟩,⟨Z3192,Z6810,Z3192,Z3192⟩⟩,⟨⟨Z550,Z4336,(R (R (R Z7427 u21 21) u77 77) u85 85),Z550⟩,⟨(R u96 Z1608 96),Z5080,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 (R u45 Z2402 45) 48),Z5663,(R u48 (R u45 Z2402 45) 48),(R u48 (R u45 Z2402 45) 48)⟩,⟨Z3437,(R (R Z6975 u21 21) u85 85),Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4548,(R (R (R Z7567 u21 21) u85 85) u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1840,Z5208,Z1840,Z1840⟩,⟨(R u113 Z2724 113),(R Z5973 u82 82),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3665,(R (R Z7116 u21 21) u85 85),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z187,Z4022,(R (R Z7243 u10 10) u89 89),Z187⟩,⟨Z1309,Z4828,(R Z7707 u89 89),Z1309⟩,⟨(R u48 Z2041 48),(R Z5397 u107 107),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3038,Z6721,Z3038,Z3038⟩⟩,⟨⟨(R Z349 u67 67),Z4190,(R (R Z7341 u21 21) u85 85),(R Z349 u67 67)⟩,⟨(R Z1490 u21 21),Z5003,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2242,Z5535,Z2242,Z2242⟩,⟨(R Z3236 u55 55),(R (R Z6833 u89 89) u116 116),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z605,Z4388,(R Z7465 u77 77),Z605⟩,⟨(R u96 Z1644 96),Z5115,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2464 48),(R Z5696 u107 107),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3489,Z7013,Z3489,Z3489⟩⟩,⟨⟨Z991,Z4594,Z7602,Z991⟩,⟨(R u45 Z1873 45),Z5248,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2778,(R Z6195 u10 10),Z2778,Z2778⟩,⟨Z3719,(R Z7146 u116 116),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3832,(R (R (R Z7188 u10 10) u77 77) u82 82),(R u65 Z29 65)⟩,⟨(R Z1119 u21 21),Z4672,(R (R Z7644 u21 21) u85 85),(R Z1119 u21 21)⟩,⟨Z1954,Z5273,Z1954,Z1954⟩,⟨(R Z2861 u55 55),(R Z6351 u82 82),(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z258,Z4072,(R Z7271 u10 10),Z258⟩,⟨Z1378,Z4912,Z7775,Z1378⟩,⟨(R (R Z2131 u107 107) u109 109),Z5440,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3105,(R Z6765 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z434 65),Z4266,(R Z7377 u116 116),(R u65 Z434 65)⟩,⟨(R u96 Z1549 96),Z5035,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u45 Z2305 45),Z5599,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3323,(R Z6914 u10 10),Z3323,Z3323⟩⟩,⟨⟨Z716,Z4458,(R (R Z7513 u82 82) u89 89),Z716⟩,⟨(R (R Z1733 u33 33) u50 50),Z5144,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2516 113),(R Z5768 u107 107),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3572,(R (R (R Z7070 u21 21) u77 77) u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R (R Z7212 u10 10) u82 82),(R u65 Z68 65)⟩,⟨(R Z1195 u85 85),Z4744,(R (R Z7662 u21 21) u85 85),(R Z1195 u85 85)⟩,⟨Z1974,Z5343,Z1974,Z1974⟩,⟨Z2959,(R (R Z6468 u21 21) u85 85),Z2959,Z2959⟩⟩,⟨⟨Z288,Z4118,(R (R Z7301 u77 77) u116 116),Z288⟩,⟨(R Z1410 u89 89),Z4951,(R Z7818 u116 116),(R Z1410 u89 89)⟩,⟨Z2170,Z5466,Z2170,Z2170⟩,⟨Z3163,(R (R (R Z6794 u21 21) u82 82) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z511,Z4310,(R (R (R Z7411 u21 21) u77 77) u85 85),Z511⟩,⟨(R u32 Z1580 32),Z5065,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),Z5630,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3384,(R Z6951 u82 82),Z3384,Z3384⟩⟩,⟨⟨(R Z772 u77 77),Z4510,(R Z7541 u82 82),(R Z772 u77 77)⟩,⟨(R (R (R Z1815 u67 67) u107 107) u115 115),Z5171,(R (R (R Z1815 u67 67) u107 107) u115 115),(R (R (R Z1815 u67 67) u107 107) u115 115)⟩,⟨(R u51 Z2634 51),Z5822,(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3637,Z7099,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z160,Z3988,(R (R (R Z7229 u10 10) u21 21) u85 85),Z160⟩,⟨(R u96 Z1238 96),Z4791,(R (R Z7685 u21 21) u85 85),(R u96 Z1238 96)⟩,⟨(R u119 Z2017 119),Z5375,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2996,Z6573,Z2996,Z2996⟩⟩,⟨⟨Z322,Z4156,(R Z7326 u116 116),Z322⟩,⟨(R u96 Z1446 96),Z4980,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2192,(R Z5495 u107 107),Z2192,Z2192⟩,⟨Z3203,Z6816,Z3203,Z3203⟩⟩,⟨⟨(R (R Z563 u67 67) u107 107),(R Z4346 u107 107),(R (R (R Z7432 u21 21) u77 77) u85 85),(R (R Z563 u67 67) u107 107)⟩,⟨(R u32 Z1630 32),Z5087,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2406 48),Z5671,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3451,(R (R Z6980 u21 21) u85 85),Z3451,Z3451⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4558,(R (R Z7571 u21 21) u85 85),(R (R Z907 u17 17) u50 50)⟩,⟨Z1848,Z5220,Z1848,Z1848⟩,⟨Z2750,(R Z6005 u116 116),Z2750,Z2750⟩,⟨Z3680,(R Z7121 u89 89),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4034,(R Z7249 u10 10),(R Z191 u67 67)⟩,⟨Z1329,Z4850,(R Z7717 u89 89),Z1329⟩,⟨(R u48 Z2048 48),(R Z5406 u107 107),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3051 u107 107) u115 115),Z6730,(R (R Z3051 u107 107) u115 115),(R (R Z3051 u107 107) u115 115)⟩⟩,⟨⟨Z365,Z4204,(R Z7346 u89 89),Z365⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5011,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2249 48),Z5547,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u119 Z3251 119),Z6849,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z616,Z4414,(R (R (R Z7489 u21 21) u82 82) u85 85),Z616⟩,⟨(R u96 Z1648 96),Z5119,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),(R Z5711 u107 107),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3510,Z7029,Z3510,Z3510⟩⟩,⟨⟨Z1002,Z4606,Z7609,Z1002⟩,⟨Z1920,Z5254,Z1920,Z1920⟩,⟨Z2783,(R (R Z6210 u10 10) u116 116),Z2783,Z2783⟩,⟨Z3735,(R Z7152 u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3854,(R (R Z7194 u10 10) u77 77),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1142 u82 82) u85 85),(R Z4688 u107 107),(R (R Z7649 u21 21) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1958,Z5297,Z1958,Z1958⟩,⟨(R u119 Z2869 119),(R Z6373 u82 82),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z265,Z4080,(R Z7277 u10 10),Z265⟩,⟨Z1383,Z4924,Z7781,Z1383⟩,⟨Z2136,Z5445,Z2136,Z2136⟩,⟨(R u45 Z3121 45),Z6769,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z491,Z4274,(R Z7387 u116 116),Z491⟩,⟨(R u96 Z1559 96),Z5041,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u45 Z2313 45),Z5607,(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨Z3328,(R (R Z6932 u77 77) u82 82),Z3328,Z3328⟩⟩,⟨⟨Z723,Z4468,(R (R Z7519 u82 82) u89 89),Z723⟩,⟨Z1749,Z5149,Z1749,Z1749⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z5775 u107 107),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3596,(R (R Z7076 u77 77) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R (R Z7216 u10 10) u89 89),(R u1 Z91 1)⟩,⟨(R u32 Z1209 32),Z4752,(R (R (R Z7667 u21 21) u85 85) u116 116),(R u32 Z1209 32)⟩,⟨Z1990,Z5352,Z1990,Z1990⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6481 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z294,Z4126,(R (R Z7309 u82 82) u89 89),Z294⟩,⟨(R u32 Z1418 32),Z4957,Z7847,(R u32 Z1418 32)⟩,⟨Z2177,Z5471,Z2177,Z2177⟩,⟨Z3179,(R Z6798 u82 82),Z3179,Z3179⟩⟩,⟨⟨Z522,Z4318,(R Z7416 u77 77),Z522⟩,⟨(R u96 Z1600 96),Z5070,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2385 112),Z5637,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3397,(R (R Z6959 u21 21) u85 85),Z3397,Z3397⟩⟩,⟨⟨Z777,Z4518,(R Z7547 u82 82),Z777⟩,⟨Z1820,Z5177,Z1820,Z1820⟩,⟨Z2646,(R Z5839 u107 107),Z2646,Z2646⟩,⟨Z3645,Z7106,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z164,Z4002,(R (R (R Z7233 u10 10) u21 21) u85 85),Z164⟩,⟨(R u96 Z1245 96),Z4802,(R Z7689 u89 89),(R u96 Z1245 96)⟩,⟨(R u119 Z2022 119),Z5381,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3005,Z6645,Z3005,Z3005⟩⟩,⟨⟨Z334,(R Z4166 u107 107),(R (R (R Z7332 u21 21) u85 85) u89 89),Z334⟩,⟨(R u96 Z1456 96),(R Z4985 u107 107),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2203,Z5508,Z2203,Z2203⟩,⟨Z3207,(R (R Z6822 u21 21) u85 85),Z3207,Z3207⟩⟩,⟨⟨(R Z587 u10 10),Z4362,(R (R Z7443 u77 77) u89 89),(R Z587 u10 10)⟩,⟨(R u32 Z1634 32),Z5095,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2410 48),Z5678,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3456,(R Z6990 u89 89),Z3456,Z3456⟩⟩,⟨⟨Z944,(R Z4568 u107 107),(R (R Z7576 u21 21) u85 85),Z944⟩,⟨Z1859,Z5233,Z1859,Z1859⟩,⟨Z2768,(R (R Z6054 u21 21) u85 85),Z2768,Z2768⟩,⟨Z3703,Z7129,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4046,(R Z7255 u10 10),(R u1 Z199 1)⟩,⟨Z1352,(R Z4862 u107 107),Z7741,Z1352⟩,⟨(R u112 Z2064 112),Z5422,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3075,(R Z6742 u116 116),Z3075,Z3075⟩⟩,⟨⟨Z377,Z4220,Z7354,Z377⟩,⟨(R u32 Z1521 32),(R Z5015 u107 107),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2259 48),Z5570,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3260,Z6866,Z3260,Z3260⟩⟩,⟨⟨(R u45 Z627 45),Z4424,(R Z7499 u82 82),(R u45 Z627 45)⟩,⟨(R u96 Z1652 96),Z5126,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2477 112),Z5718,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3536,(R Z7040 u10 10),Z3536,Z3536⟩⟩,⟨⟨Z1015,Z4620,Z7616,Z1015⟩,⟨Z1925,Z5258,Z1925,Z1925⟩,⟨(R u119 Z2815 119),(R Z6230 u10 10),(R u119 Z2815 119),(R u119 Z2815 119)⟩,⟨Z3760,Z7170,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3816,(R Z7178 u10 10),(R u1 Z8 1)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4638,(R (R (R Z7635 u21 21) u85 85) u89 89),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1936,Z5264,Z1936,Z1936⟩,⟨(R u119 Z2827 119),Z6290,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨(R u65 Z221 65),Z4056,(R Z7262 u10 10),(R u65 Z221 65)⟩,⟨Z1360,Z4885,(R Z7748 u116 116),Z1360⟩,⟨(R u112 Z2073 112),Z5432,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3088,(R (R (R Z6752 u10 10) u21 21) u85 85),Z3088,Z3088⟩⟩,⟨⟨Z389,Z4246,Z7367,Z389⟩,⟨(R u32 Z1532 32),(R Z5023 u107 107),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2281 112),Z5588,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6886 u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z639 u9 9),Z4436,(R (R (R Z7505 u21 21) u82 82) u85 85),(R Z639 u9 9)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5136,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2485 112),Z5736,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3557,(R Z7046 u10 10),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R (R (R (R Z7203 u10 10) u21 21) u82 82) u85 85),(R u1 Z41 1)⟩,⟨(R Z1173 u55 55),Z4722,(R (R (R Z7654 u21 21) u85 85) u116 116),(R Z1173 u55 55)⟩,⟨Z1967,Z5318,Z1967,Z1967⟩,⟨(R u113 Z2924 113),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z270,Z4090,(R Z7284 u10 10),Z270⟩,⟨Z1403,Z4935,(R Z7805 u116 116),Z1403⟩,⟨(R Z2159 u10 10),Z5454,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3138,Z6778,Z3138,Z3138⟩⟩,⟨⟨Z504,Z4286,(R (R (R (R Z7399 u21 21) u77 77) u82 82) u85 85),Z504⟩,⟨(R u32 Z1573 32),Z5056,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2348,Z5617,Z2348,Z2348⟩,⟨Z3339,(R (R Z6940 u77 77) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z739,Z4482,(R Z7531 u82 82),Z739⟩,⟨Z1763,Z5156,Z1763,Z1763⟩,⟨(R u51 (R u49 Z2577 49) 51),Z5800,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3617,(R Z7086 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,(R (R Z7221 u10 10) u116 116),(R u1 Z102 1)⟩,⟨(R u32 Z1218 32),Z4759,(R (R (R Z7673 u21 21) u85 85) u116 116),(R u32 Z1218 32)⟩,⟨(R u119 Z2006 119),Z5362,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2983,(R (R Z6492 u21 21) u85 85),Z2983,Z2983⟩⟩,⟨⟨Z299,Z4140,(R (R Z7314 u82 82) u116 116),Z299⟩,⟨(R u32 Z1426 32),Z4965,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2182,Z5480,Z2182,Z2182⟩,⟨Z3189,(R Z6807 u89 89),Z3189,Z3189⟩⟩,⟨⟨(R Z538 u9 9),Z4330,(R (R (R Z7424 u21 21) u77 77) u85 85),(R Z538 u9 9)⟩,⟨(R u96 Z1605 96),Z5077,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2390 112),Z5654,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3433,(R (R Z6972 u21 21) u85 85),Z3433,Z3433⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4538,(R Z7559 u82 82),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1830,Z5192,Z1830,Z1830⟩,⟨(R u113 Z2713 113),(R Z5858 u107 107),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3658,(R (R (R Z7112 u21 21) u85 85) u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z184,Z4014,(R (R Z7239 u10 10) u89 89),Z184⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4811,(R (R Z7699 u89 89) u116 116),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2035 48),Z5393,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3026,(R Z6717 u82 82),Z3026,Z3026⟩⟩,⟨⟨Z346,Z4184,(R (R (R Z7337 u21 21) u85 85) u116 116),Z346⟩,⟨Z1479,(R Z4996 u107 107),Z1479,Z1479⟩,⟨Z2211,(R Z5515 u107 107),Z2211,Z2211⟩,⟨(R Z3233 u55 55),(R (R Z6828 u21 21) u85 85),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z595,Z4378,(R Z7454 u77 77),Z595⟩,⟨(R u32 Z1640 32),Z5104,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2456 48),(R Z5687 u107 107),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3465,Z7007,Z3465,Z3465⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4586,Z7598,(R (R Z986 u67 67) u115 115)⟩,⟨(R Z1869 u116 116),(R Z5241 u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2775,(R Z6183 u10 10),Z2775,Z2775⟩,⟨Z3713,Z7142,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R (R Z7182 u10 10) u116 116),(R u65 Z22 65)⟩,⟨Z1095,Z4666,(R (R (R Z7641 u21 21) u85 85) u89 89),Z1095⟩,⟨Z1948,Z5269,Z1948,Z1948⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R Z6306 u77 77) u89 89),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z247,Z4064,(R Z7267 u10 10),Z247⟩,⟨Z1374,Z4908,(R Z7754 u116 116),Z1374⟩,⟨(R u45 Z2084 45),Z5436,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3101,(R Z6761 u10 10),Z3101,Z3101⟩⟩,⟨⟨Z403,Z4258,Z7374,Z403⟩,⟨(R u96 Z1546 96),(R Z5030 u107 107),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2292 u107 107),Z5596,(R Z2292 u107 107),(R Z2292 u107 107)⟩,⟨Z3317,(R (R (R Z6905 u10 10) u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨(R Z697 u10 10),(R Z4446 u107 107),(R (R (R Z7510 u21 21) u82 82) u85 85),(R Z697 u10 10)⟩,⟨Z1712,Z5140,Z1712,Z1712⟩,⟨(R u113 Z2509 113),Z5759,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3564,(R (R Z7056 u21 21) u85 85),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3869,(R (R Z7208 u10 10) u82 82),(R u65 Z63 65)⟩,⟨(R u119 Z1192 119),Z4734,(R (R Z7659 u21 21) u85 85),(R u119 Z1192 119)⟩,⟨Z1971,Z5331,Z1971,Z1971⟩,⟨(R u113 Z2936 113),(R (R Z6461 u21 21) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z282,Z4106,(R Z7294 u77 77),Z282⟩,⟨(R Z1407 u89 89),Z4943,Z7815,(R Z1407 u89 89)⟩,⟨Z2167,Z5460,Z2167,Z2167⟩,⟨(R Z3156 u109 109),(R (R Z6787 u77 77) u116 116),(R Z3156 u109 109),(R Z3156 u109 109)⟩⟩,⟨⟨Z508,Z4298,(R (R Z7406 u77 77) u82 82),Z508⟩,⟨(R u32 Z1577 32),Z5060,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 (R u45 Z2352 45) 48),Z5624,(R u48 (R u45 Z2352 45) 48),(R u48 (R u45 Z2352 45) 48)⟩,⟨Z3372,(R (R (R Z6947 u21 21) u82 82) u85 85),Z3372,Z3372⟩⟩,⟨⟨Z768,Z4502,(R Z7537 u82 82),Z768⟩,⟨(R u51 Z1773 51),Z5163,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z5816,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3632,(R (R Z7095 u21 21) u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z152,Z3978,(R Z7226 u10 10),Z152⟩,⟨(R u96 Z1232 96),Z4774,(R (R Z7679 u21 21) u85 85),(R u96 Z1232 96)⟩,⟨Z2014,(R Z5367 u107 107),Z2014,Z2014⟩,⟨Z2989,Z6561,Z2989,Z2989⟩⟩,⟨⟨Z310,Z4150,Z7323,Z310⟩,⟨(R u96 Z1440 96),(R Z4973 u107 107),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2186,(R Z5488 u107 107),Z2186,Z2186⟩,⟨Z3193,Z6811,Z3193,Z3193⟩⟩,⟨⟨(R Z559 u67 67),Z4338,(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116),(R Z559 u67 67)⟩,⟨(R u32 Z1627 32),Z5081,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 (R u45 Z2403 45) 48),Z5665,(R u48 (R u45 Z2403 45) 48),(R u48 (R u45 Z2403 45) 48)⟩,⟨Z3439,(R (R (R Z6976 u21 21) u85 85) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4550,(R (R Z7568 u21 21) u85 85),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1843,Z5209,Z1843,Z1843⟩,⟨Z2734,Z5977,Z2734,Z2734⟩,⟨Z3670,(R (R Z7117 u21 21) u85 85),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4024,(R (R Z7245 u10 10) u89 89),(R Z188 u67 67)⟩,⟨Z1312,Z4829,(R Z7710 u89 89),Z1312⟩,⟨(R u48 Z2044 48),Z5401,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3046 u107 107) u115 115),(R Z6725 u116 116),(R (R Z3046 u107 107) u115 115),(R (R Z3046 u107 107) u115 115)⟩⟩,⟨⟨(R Z352 u67 67),Z4194,(R (R Z7342 u21 21) u85 85),(R Z352 u67 67)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5005,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2243 48),Z5540,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u119 Z3248 119),(R Z6837 u89 89),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z606,Z4390,(R (R Z7468 u77 77) u116 116),Z606⟩,⟨(R u96 Z1645 96),Z5116,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2465 48),(R Z5697 u107 107),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3493,Z7017,Z3493,Z3493⟩⟩,⟨⟨Z992,Z4596,Z7603,Z992⟩,⟨(R (R Z1894 u33 33) u53 53),Z5249,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2780,(R Z6202 u10 10),Z2780,Z2780⟩,⟨Z3722,Z7147,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3842,(R (R (R (R Z7190 u10 10) u21 21) u77 77) u85 85),(R u65 Z30 65)⟩,⟨Z1121,(R Z4678 u107 107),(R (R Z7645 u21 21) u85 85),Z1121⟩,⟨Z1955,Z5278,Z1955,Z1955⟩,⟨(R Z2864 u55 55),(R (R (R Z6353 u21 21) u82 82) u85 85),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z261,Z4074,(R (R Z7272 u10 10) u116 116),Z261⟩,⟨Z1380,Z4914,(R Z7776 u116 116),Z1380⟩,⟨(R Z2133 u107 107),Z5441,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R u45 Z3108 45),Z6766,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u65 Z441 65),Z4268,Z7381,(R u65 Z441 65)⟩,⟨(R u96 Z1556 96),(R Z5036 u107 107),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u45 Z2306 45),Z5600,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3325,(R Z6915 u10 10),Z3325,Z3325⟩⟩,⟨⟨(R Z719 u77 77),Z4462,(R (R Z7514 u82 82) u89 89),(R Z719 u77 77)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5145,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u113 Z2517 113),Z5770,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3575,(R (R Z7071 u77 77) u89 89),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R (R Z7213 u10 10) u82 82),(R u65 Z70 65)⟩,⟨Z1201,(R Z4745 u107 107),(R (R Z7664 u21 21) u85 85),Z1201⟩,⟨Z1975,Z5345,Z1975,Z1975⟩,⟨Z2962,(R (R (R Z6469 u21 21) u85 85) u116 116),Z2962,Z2962⟩⟩,⟨⟨Z289,Z4120,(R Z7305 u77 77),Z289⟩,⟨(R Z1412 u89 89),Z4953,(R Z7835 u116 116),(R Z1412 u89 89)⟩,⟨Z2171,(R Z5467 u107 107),Z2171,Z2171⟩,⟨Z3164,(R (R Z6795 u82 82) u89 89),Z3164,Z3164⟩⟩,⟨⟨Z512,Z4312,(R (R Z7412 u77 77) u89 89),Z512⟩,⟨(R u32 Z1581 32),Z5066,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),Z5631,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3385,(R (R Z6953 u82 82) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z773 u77 77),Z4512,(R Z7544 u82 82),(R Z773 u77 77)⟩,⟨(R (R (R Z1817 u67 67) u107 107) u115 115),(R Z5172 u107 107),(R (R (R Z1817 u67 67) u107 107) u115 115),(R (R (R Z1817 u67 67) u107 107) u115 115)⟩,⟨(R u51 Z2636 51),(R Z5826 u107 107),(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3639,Z7100,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z161,Z3990,(R (R (R Z7230 u10 10) u21 21) u85 85),Z161⟩,⟨(R u96 Z1241 96),(R Z4793 u107 107),(R (R Z7686 u21 21) u85 85),(R u96 Z1241 96)⟩,⟨(R u119 Z2019 119),(R Z5376 u107 107),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2997,Z6589,Z2997,Z2997⟩⟩,⟨⟨Z325,Z4158,Z7327,Z325⟩,⟨(R u96 Z1450 96),Z4981,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2193,(R Z5497 u107 107),Z2193,Z2193⟩,⟨Z3204,(R (R Z6819 u21 21) u85 85),Z3204,Z3204⟩⟩,⟨⟨(R (R Z564 u67 67) u107 107),(R Z4348 u107 107),(R (R (R Z7433 u21 21) u77 77) u85 85),(R (R Z564 u67 67) u107 107)⟩,⟨(R u32 Z1631 32),Z5089,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2407 48),Z5672,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3452,(R (R Z6981 u21 21) u85 85),Z3452,Z3452⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4562,(R (R (R Z7572 u21 21) u85 85) u116 116),(R (R Z908 u17 17) u50 50)⟩,⟨Z1851,Z5224,Z1851,Z1851⟩,⟨Z2754,(R Z6034 u10 10),Z2754,Z2754⟩,⟨Z3684,(R (R Z7122 u89 89) u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4038,(R Z7250 u10 10),(R Z192 u67 67)⟩,⟨(R Z1330 u10 10),Z4851,(R (R Z7721 u89 89) u116 116),(R Z1330 u10 10)⟩,⟨(R u48 Z2050 48),(R Z5407 u107 107),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3052,(R Z6731 u10 10),Z3052,Z3052⟩⟩,⟨⟨Z366,Z4206,(R (R Z7347 u89 89) u116 116),Z366⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5012,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2253 48),Z5552,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u119 Z3252 119),(R Z6850 u116 116),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z617,Z4416,(R (R Z7490 u82 82) u89 89),Z617⟩,⟨(R u96 Z1649 96),Z5120,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),Z5715,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3515,Z7030,Z3515,Z3515⟩⟩,⟨⟨Z1005,Z4610,Z7610,Z1005⟩,⟨(R Z1922 u109 109),Z5255,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2784,(R Z6221 u10 10),Z2784,Z2784⟩,⟨Z3756,(R Z7160 u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3859,(R (R (R Z7196 u10 10) u77 77) u116 116),Z35⟩,⟨(R (R Z1143 u82 82) u85 85),(R Z4690 u107 107),(R (R Z7650 u21 21) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1959,(R Z5301 u107 107),Z1959,Z1959⟩,⟨(R u119 Z2870 119),(R Z6393 u82 82),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z266,Z4082,(R (R Z7278 u10 10) u116 116),Z266⟩,⟨Z1385,Z4926,(R Z7782 u116 116),Z1385⟩,⟨Z2138,Z5447,Z2138,Z2138⟩,⟨(R (R Z3127 u53 53) u57 57),Z6770,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z495,Z4276,Z7390,Z495⟩,⟨(R u96 Z1560 96),(R Z5043 u107 107),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u45 Z2314 45),Z5610,(R u45 Z2314 45),(R u45 Z2314 45)⟩,⟨Z3331,(R (R (R Z6934 u21 21) u77 77) u85 85),Z3331,Z3331⟩⟩,⟨⟨Z724,Z4470,(R (R Z7520 u82 82) u89 89),Z724⟩,⟨Z1759,Z5150,Z1759,Z1759⟩,⟨(R u113 Z2553 113),(R Z5777 u107 107),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3613,(R Z7079 u77 77),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R Z7217 u10 10),(R u1 Z92 1)⟩,⟨(R u32 Z1210 32),Z4753,(R (R Z7668 u21 21) u85 85),(R u32 Z1210 32)⟩,⟨(R Z1998 u55 55),Z5353,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6485 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z295,Z4128,(R Z7310 u82 82),Z295⟩,⟨(R u32 Z1419 32),Z4959,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2178,Z5472,Z2178,Z2178⟩,⟨Z3180,(R Z6799 u82 82),Z3180,Z3180⟩⟩,⟨⟨Z531,Z4320,(R Z7420 u77 77),Z531⟩,⟨(R u96 Z1601 96),Z5071,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2386 112),(R Z5641 u107 107),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3399,Z6963,Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4520,(R Z7550 u82 82),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1821,(R Z5179 u107 107),Z1821,Z1821⟩,⟨Z2647,(R Z5841 u107 107),Z2647,Z2647⟩,⟨Z3647,(R (R Z7108 u21 21) u85 85),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z166,Z4006,(R (R (R Z7235 u10 10) u21 21) u85 85),Z166⟩,⟨(R u96 Z1247 96),Z4803,(R Z7690 u89 89),(R u96 Z1247 96)⟩,⟨(R u119 Z2023 119),Z5382,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3006,(R Z6665 u116 116),Z3006,Z3006⟩⟩,⟨⟨Z335,(R Z4168 u107 107),(R (R Z7333 u21 21) u85 85),Z335⟩,⟨(R u96 Z1457 96),Z4989,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2204,Z5510,Z2204,Z2204⟩,⟨Z3208,(R (R (R Z6823 u21 21) u85 85) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R Z588 u10 10),Z4366,(R Z7445 u77 77),(R Z588 u10 10)⟩,⟨(R u32 Z1636 32),(R Z5096 u107 107),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2411 48),Z5679,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3458,Z6993,Z3458,Z3458⟩⟩,⟨⟨(R u51 Z945 51),Z4574,(R (R Z7577 u21 21) u85 85),(R u51 Z945 51)⟩,⟨(R Z1865 u116 116),Z5235,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2771,Z6063,Z2771,Z2771⟩,⟨Z3704,(R Z7131 u116 116),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4048,(R Z7256 u10 10),(R u1 Z201 1)⟩,⟨(R (R Z1354 u82 82) u89 89),Z4864,(R Z7742 u116 116),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u112 Z2065 112),Z5423,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3077,(R Z6748 u10 10),Z3077,Z3077⟩⟩,⟨⟨Z378,Z4222,(R Z7356 u116 116),Z378⟩,⟨(R u32 Z1522 32),Z5017,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2260 48),Z5571,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6871 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u45 Z628 45),Z4426,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R u45 Z628 45)⟩,⟨(R u96 Z1653 96),Z5127,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2478 112),(R Z5719 u107 107),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3542,(R (R (R Z7041 u10 10) u21 21) u85 85),Z3542,Z3542⟩⟩,⟨⟨Z1021,Z4622,Z7617,Z1021⟩,⟨Z1929,Z5259,Z1929,Z1929⟩,⟨(R u119 Z2816 119),(R (R Z6245 u21 21) u85 85),(R u119 Z2816 119),(R u119 Z2816 119)⟩,⟨Z3761,(R (R Z7174 u10 10) u82 82),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3823,(R Z7179 u10 10),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1039 u82 82) u116 116),Z4646,(R (R (R Z7636 u21 21) u85 85) u89 89),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1937,Z5265,Z1937,Z1937⟩,⟨(R u119 Z2828 119),(R (R (R Z6301 u21 21) u77 77) u85 85),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R u65 Z227 65),Z4058,(R Z7263 u10 10),(R u65 Z227 65)⟩,⟨Z1362,Z4887,Z7751,Z1362⟩,⟨(R u112 Z2074 112),Z5433,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3094,(R (R Z6753 u10 10) u89 89),Z3094,Z3094⟩⟩,⟨⟨Z391,Z4250,Z7369,Z391⟩,⟨(R u32 Z1533 32),Z5027,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2285 112),Z5589,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6889 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z671,Z4438,(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5137,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2487 112),Z5737,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3559,(R (R Z7047 u10 10) u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R (R Z7205 u10 10) u82 82),(R u1 Z42 1)⟩,⟨(R u119 Z1181 119),Z4726,(R (R Z7655 u21 21) u85 85),(R u119 Z1181 119)⟩,⟨Z1968,Z5320,Z1968,Z1968⟩,⟨(R u113 Z2927 113),(R (R Z6453 u21 21) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z272,Z4094,(R Z7291 u10 10),Z272⟩,⟨Z1404,Z4937,(R Z7807 u116 116),Z1404⟩,⟨(R Z2162 u10 10),Z5455,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3152 u109 109),(R (R Z6779 u77 77) u82 82),(R Z3152 u109 109),(R Z3152 u109 109)⟩⟩,⟨⟨Z505,Z4288,(R (R Z7403 u77 77) u82 82),Z505⟩,⟨(R u32 Z1574 32),Z5057,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 (R u45 Z2349 45) 48),Z5618,(R u48 (R u45 Z2349 45) 48),(R u48 (R u45 Z2349 45) 48)⟩,⟨Z3352,(R Z6941 u77 77),Z3352,Z3352⟩⟩,⟨⟨Z747,Z4486,(R Z7532 u82 82),Z747⟩,⟨Z1765,Z5157,Z1765,Z1765⟩,⟨(R u51 (R u49 Z2578 49) 51),Z5801,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3618,(R Z7087 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3886,(R Z7222 u10 10),(R u1 Z103 1)⟩,⟨(R u32 Z1219 32),Z4761,(R (R (R Z7675 u21 21) u85 85) u116 116),(R u32 Z1219 32)⟩,⟨(R u119 Z2009 119),Z5363,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2984,(R Z6525 u89 89),Z2984,Z2984⟩⟩,⟨⟨Z300,Z4142,(R Z7318 u82 82),Z300⟩,⟨(R u32 Z1430 32),Z4969,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2183,Z5481,Z2183,Z2183⟩,⟨Z3190,Z6808,Z3190,Z3190⟩⟩,⟨⟨Z541,Z4332,(R (R (R Z7425 u21 21) u77 77) u85 85),Z541⟩,⟨(R u96 Z1606 96),Z5078,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2399 u109 109),Z5656,(R Z2399 u109 109),(R Z2399 u109 109)⟩,⟨Z3434,(R (R Z6973 u21 21) u85 85),Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4542,(R Z7565 u82 82),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1831,Z5196,Z1831,Z1831⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z5862 u107 107),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3660,(R (R Z7113 u21 21) u85 85),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z185,Z4016,(R (R Z7241 u10 10) u89 89),Z185⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4812,(R Z7703 u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z5395,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3029,Z6718,Z3029,Z3029⟩⟩,⟨⟨(R Z347 u67 67),Z4186,(R (R Z7338 u21 21) u85 85),(R Z347 u67 67)⟩,⟨Z1485,Z5000,Z1485,Z1485⟩,⟨Z2212,Z5519,Z2212,Z2212⟩,⟨Z3234,(R Z6829 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z600,Z4382,(R (R Z7455 u77 77) u116 116),Z600⟩,⟨(R u32 Z1642 32),Z5113,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2458 48),Z5691,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3467,Z7009,Z3467,Z3467⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4588,(R Z7599 u116 116),(R (R Z988 u67 67) u115 115)⟩,⟨(R Z1870 u116 116),Z5246,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2776,(R (R (R Z6185 u10 10) u21 21) u85 85),Z2776,Z2776⟩,⟨Z3715,Z7143,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R Z7185 u10 10),(R u65 Z23 65)⟩,⟨Z1107,Z4668,(R (R (R Z7642 u21 21) u85 85) u89 89),Z1107⟩,⟨Z1950,Z5270,Z1950,Z1950⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z6315 u77 77),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z255,Z4066,(R Z7269 u10 10),Z255⟩,⟨Z1375,Z4910,(R Z7757 u116 116),Z1375⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z5437 u107 107),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3103 u116 116),(R Z6762 u10 10),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z404,Z4262,Z7375,Z404⟩,⟨(R u96 Z1547 96),Z5032,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u45 Z2301 45),Z5597,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3319,(R Z6907 u10 10),Z3319,Z3319⟩⟩,⟨⟨Z714,(R Z4448 u107 107),(R (R (R Z7511 u21 21) u82 82) u85 85),Z714⟩,⟨Z1723,Z5141,Z1723,Z1723⟩,⟨(R u113 Z2510 113),Z5761,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3566,Z7059,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R (R (R Z7209 u10 10) u82 82) u116 116),(R u65 Z65 65)⟩,⟨(R u119 Z1193 119),Z4741,(R (R Z7660 u21 21) u85 85),(R u119 Z1193 119)⟩,⟨Z1972,Z5340,Z1972,Z1972⟩,⟨Z2946,(R (R Z6464 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z286,Z4110,(R (R (R Z7295 u21 21) u77 77) u85 85),Z286⟩,⟨(R Z1408 u89 89),Z4945,Z7816,(R Z1408 u89 89)⟩,⟨Z2168,Z5462,Z2168,Z2168⟩,⟨(R Z3157 u109 109),(R Z6790 u77 77),(R Z3157 u109 109),(R Z3157 u109 109)⟩⟩,⟨⟨Z509,Z4302,(R (R Z7409 u77 77) u82 82),Z509⟩,⟨(R u32 Z1578 32),Z5062,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),Z5625,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3375,(R Z6949 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z770,Z4506,(R Z7539 u82 82),Z770⟩,⟨(R Z1787 u33 33),Z5164,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z5817 u107 107),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3633,(R Z7096 u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z158,Z3984,(R (R (R (R Z7227 u10 10) u21 21) u85 85) u89 89),Z158⟩,⟨(R u96 Z1235 96),Z4789,(R (R Z7680 u21 21) u85 85),(R u96 Z1235 96)⟩,⟨(R u119 Z2015 119),Z5372,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2993,Z6565,Z2993,Z2993⟩⟩,⟨⟨Z320,Z4152,Z7324,Z320⟩,⟨(R u96 Z1444 96),Z4977,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2187,Z5492,Z2187,Z2187⟩,⟨Z3201,(R Z6812 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R (R Z560 u67 67) u107 107),Z4342,(R (R (R Z7429 u21 21) u77 77) u85 85),(R (R Z560 u67 67) u107 107)⟩,⟨(R u32 Z1628 32),(R Z5082 u107 107),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 (R u45 Z2404 45) 48),(R Z5666 u107 107),(R u48 (R u45 Z2404 45) 48),(R u48 (R u45 Z2404 45) 48)⟩,⟨Z3445,(R (R Z6977 u21 21) u85 85),Z3445,Z3445⟩⟩,⟨⟨Z894,Z4554,(R (R Z7569 u21 21) u85 85),Z894⟩,⟨Z1845,Z5211,Z1845,Z1845⟩,⟨Z2748,Z5979,Z2748,Z2748⟩,⟨Z3672,(R Z7119 u89 89),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4026 u107 107),(R (R Z7246 u10 10) u89 89),(R Z189 u67 67)⟩,⟨Z1316,Z4837,(R Z7711 u89 89),Z1316⟩,⟨(R u48 Z2045 48),Z5402,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3049 u107 107) u115 115),Z6726,(R (R Z3049 u107 107) u115 115),(R (R Z3049 u107 107) u115 115)⟩⟩,⟨⟨Z353,Z4198,(R Z7343 u89 89),Z353⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5006 u107 107),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2247 48),Z5543,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3249,Z6840,Z3249,Z3249⟩⟩,⟨⟨Z613,Z4394,(R Z7471 u77 77),Z613⟩,⟨(R u96 Z1646 96),Z5117,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2469 48),Z5707,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3495,(R Z7025 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z993,(R Z4598 u107 107),Z7605,Z993⟩,⟨(R Z1918 u109 109),Z5251,(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨Z2781,(R Z6205 u10 10),Z2781,Z2781⟩,⟨Z3724,Z7149,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3847,(R (R Z7192 u10 10) u77 77),(R u65 Z31 65)⟩,⟨Z1137,(R Z4682 u107 107),(R (R (R Z7646 u21 21) u85 85) u116 116),Z1137⟩,⟨Z1956,(R Z5292 u107 107),Z1956,Z1956⟩,⟨(R Z2865 u55 55),(R (R Z6357 u82 82) u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z262,Z4076,(R Z7275 u10 10),Z262⟩,⟨Z1381,Z4919,Z7779,Z1381⟩,⟨(R Z2134 u109 109),Z5442,(R Z2134 u109 109),(R Z2134 u109 109)⟩,⟨Z3109,(R (R Z6767 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z447 65),Z4270,(R Z7383 u116 116),(R u65 Z447 65)⟩,⟨(R u96 Z1557 96),Z5038,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u45 Z2311 45),(R Z5602 u107 107),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3326,(R Z6916 u10 10),Z3326,Z3326⟩⟩,⟨⟨(R Z720 u77 77),Z4464,(R (R Z7515 u82 82) u89 89),(R Z720 u77 77)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5146,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u113 Z2518 113),Z5772,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3579,(R Z7074 u77 77),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3877,(R (R Z7214 u10 10) u82 82),(R u1 Z89 1)⟩,⟨(R u32 Z1203 32),Z4749,(R (R Z7665 u21 21) u85 85),(R u32 Z1203 32)⟩,⟨Z1976,(R Z5346 u107 107),Z1976,Z1976⟩,⟨Z2965,(R (R (R Z6472 u21 21) u85 85) u116 116),Z2965,Z2965⟩⟩,⟨⟨Z290,Z4122,(R Z7307 u82 82),Z290⟩,⟨Z1413,Z4954,(R Z7840 u116 116),Z1413⟩,⟨Z2172,Z5469,Z2172,Z2172⟩,⟨Z3165,(R Z6796 u82 82),Z3165,Z3165⟩⟩,⟨⟨Z518,Z4314,(R Z7414 u77 77),Z518⟩,⟨(R u32 Z1582 32),(R Z5067 u107 107),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),(R Z5632 u107 107),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3394,(R Z6954 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R Z774 u77 77),Z4514,(R Z7545 u82 82),(R Z774 u77 77)⟩,⟨Z1818,Z5174,Z1818,Z1818⟩,⟨(R u51 Z2637 51),Z5833,(R u51 Z2637 51),(R u51 Z2637 51)⟩,⟨Z3641,(R Z7101 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z162,Z3994,(R (R (R Z7231 u10 10) u21 21) u85 85),Z162⟩,⟨(R u96 Z1242 96),Z4797,(R (R Z7687 u21 21) u85 85),(R u96 Z1242 96)⟩,⟨(R u119 Z2020 119),Z5378,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2999,Z6603,Z2999,Z2999⟩⟩,⟨⟨Z326,Z4162,Z7330,Z326⟩,⟨(R u96 Z1451 96),Z4982,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2200,(R Z5498 u107 107),Z2200,Z2200⟩,⟨Z3205,(R (R Z6820 u21 21) u85 85),Z3205,Z3205⟩⟩,⟨⟨Z565,Z4354,(R (R Z7435 u77 77) u89 89),Z565⟩,⟨(R u32 Z1632 32),Z5091,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2408 48),Z5673,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3454,(R Z6984 u89 89),Z3454,Z3454⟩⟩,⟨⟨Z936,Z4564,(R (R Z7573 u21 21) u85 85),Z936⟩,⟨Z1853,Z5225,Z1853,Z1853⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6035 u10 10),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3697,(R Z7125 u89 89),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z194,Z4042,(R (R Z7251 u10 10) u116 116),Z194⟩,⟨(R Z1333 u10 10),Z4860,(R Z7725 u89 89),(R Z1333 u10 10)⟩,⟨(R u112 Z2058 112),Z5413,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3054,Z6738,Z3054,Z3054⟩⟩,⟨⟨Z372,Z4210,(R Z7351 u89 89),Z372⟩,⟨Z1519,Z5013,Z1519,Z1519⟩,⟨(R u48 Z2254 48),Z5557,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u119 Z3254 119),(R Z6857 u116 116),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z621,Z4418,(R Z7491 u82 82),Z621⟩,⟨(R u96 Z1650 96),(R Z5121 u107 107),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),Z5716,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3533,Z7035,Z3533,Z3533⟩⟩,⟨⟨Z1010,Z4614,Z7611,Z1010⟩,⟨(R Z1923 u109 109),Z5256,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2785,(R Z6225 u10 10),Z2785,Z2785⟩,⟨Z3758,(R Z7161 u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3860,(R (R Z7197 u10 10) u77 77),(R u1 Z36 1)⟩,⟨(R (R Z1144 u82 82) u85 85),(R Z4692 u107 107),(R (R Z7651 u21 21) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1960,Z5312,Z1960,Z1960⟩,⟨(R u119 Z2876 119),(R (R Z6401 u21 21) u85 85),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z267,Z4084,(R (R Z7280 u10 10) u116 116),Z267⟩,⟨Z1394,Z4927,(R Z7785 u116 116),Z1394⟩,⟨Z2144,(R Z5448 u107 107),Z2144,Z2144⟩,⟨Z3132,(R Z6773 u116 116),Z3132,Z3132⟩⟩,⟨⟨Z497,Z4278,Z7395,Z497⟩,⟨(R u96 Z1561 96),(R Z5045 u107 107),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u45 Z2315 45),(R Z5611 u107 107),(R u45 Z2315 45),(R u45 Z2315 45)⟩,⟨Z3333,(R (R Z6935 u77 77) u89 89),Z3333,Z3333⟩⟩,⟨⟨Z735,Z4474,(R Z7524 u82 82),Z735⟩,⟨Z1760,(R Z5151 u107 107),Z1760,Z1760⟩,⟨(R u113 Z2554 113),Z5784,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3614,(R Z7081 u77 77),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3881,(R Z7218 u10 10),(R u1 Z99 1)⟩,⟨(R u32 Z1212 32),Z4755,(R (R Z7670 u21 21) u85 85),(R u32 Z1212 32)⟩,⟨(R Z2001 u55 55),Z5354,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2973,(R (R Z6488 u21 21) u85 85),Z2973,Z2973⟩⟩,⟨⟨Z296,Z4130,(R Z7311 u82 82),Z296⟩,⟨(R u32 Z1420 32),(R Z4960 u107 107),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2179,Z5473,Z2179,Z2179⟩,⟨Z3181,(R (R Z6800 u82 82) u116 116),Z3181,Z3181⟩⟩,⟨⟨Z532,Z4322,(R Z7421 u77 77),Z532⟩,⟨(R u96 Z1602 96),Z5072,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2387 112),(R Z5642 u107 107),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3424,Z6966,Z3424,Z3424⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4522,(R Z7551 u82 82),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1822,(R Z5181 u107 107),Z1822,Z1822⟩,⟨Z2648,(R Z5842 u107 107),Z2648,Z2648⟩,⟨Z3651,(R (R Z7109 u21 21) u85 85),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z167,Z4008,(R (R (R Z7236 u10 10) u21 21) u85 85),Z167⟩,⟨Z1255,(R Z4807 u107 107),(R (R Z7691 u89 89) u116 116),Z1255⟩,⟨Z2025,Z5383,Z2025,Z2025⟩,⟨Z3009,Z6686,Z3009,Z3009⟩⟩,⟨⟨Z336,Z4174,(R (R Z7334 u21 21) u85 85),Z336⟩,⟨(R u96 Z1458 96),Z4990,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2205,Z5511,Z2205,Z2205⟩,⟨Z3210,(R (R Z6824 u21 21) u85 85),Z3210,Z3210⟩⟩,⟨⟨Z590,Z4368,(R Z7446 u77 77),Z590⟩,⟨(R u32 Z1637 32),Z5100,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2435 112),Z5680,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3460,Z6994,Z3460,Z3460⟩⟩,⟨⟨Z967,Z4578,(R Z7579 u89 89),Z967⟩,⟨Z1866,Z5236,Z1866,Z1866⟩,⟨Z2772,(R Z6115 u82 82),Z2772,Z2772⟩,⟨Z3706,Z7135,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4050,(R Z7258 u10 10),(R u1 Z205 1)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4869,Z7743,(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2067 112),Z5429,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3078,(R (R Z6749 u10 10) u77 77),Z3078,Z3078⟩⟩,⟨⟨Z379,Z4226,Z7359,Z379⟩,⟨(R u32 Z1523 32),Z5019,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2261 48),(R Z5575 u107 107),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6872 u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u45 Z633 45),Z4430,(R (R (R Z7502 u21 21) u82 82) u85 85),(R u45 Z633 45)⟩,⟨(R u96 Z1655 96),Z5128,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2480 112),Z5723,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3543,(R (R Z7042 u10 10) u89 89),Z3543,Z3543⟩⟩,⟨⟨Z1023,Z4624,(R Z7621 u116 116),Z1023⟩,⟨Z1930,Z5260,Z1930,Z1930⟩,⟨(R u119 Z2821 119),Z6255,(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3762,(R Z7175 u10 10),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R Z7180 u10 10),(R u65 Z20 65)⟩,⟨(R Z1040 u116 116),(R Z4650 u107 107),(R (R (R (R Z7637 u21 21) u85 85) u89 89) u116 116),(R Z1040 u116 116)⟩,⟨Z1943,Z5266,Z1943,Z1943⟩,⟨(R u119 Z2833 119),(R (R (R Z6302 u21 21) u77 77) u85 85),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u65 Z233 65),Z4060,(R Z7265 u10 10),(R u65 Z233 65)⟩,⟨Z1371,Z4899,Z7752,Z1371⟩,⟨(R u112 Z2076 112),Z5434,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3099 u116 116),(R Z6757 u10 10),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z392,Z4254,Z7370,Z392⟩,⟨(R u32 Z1534 32),Z5028,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2286 112),Z5591,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6902 u10 10) u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z694 u10 10),Z4442,(R (R (R Z7507 u21 21) u82 82) u85 85),(R Z694 u10 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5138,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),(R Z5741 u107 107),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3560,(R Z7050 u10 10),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R (R Z7206 u10 10) u82 82),(R u1 Z45 1)⟩,⟨(R u119 Z1184 119),Z4732,(R (R Z7657 u21 21) u85 85),(R u119 Z1184 119)⟩,⟨Z1969,(R Z5321 u107 107),Z1969,Z1969⟩,⟨(R u113 Z2930 113),(R (R Z6457 u21 21) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z275,Z4096,(R Z7292 u10 10),Z275⟩,⟨Z1405,Z4939,Z7809,Z1405⟩,⟨Z2164,Z5457,Z2164,Z2164⟩,⟨Z3153,(R (R (R Z6781 u21 21) u77 77) u85 85),Z3153,Z3153⟩⟩,⟨⟨Z506,(R Z4290 u107 107),(R (R Z7404 u77 77) u82 82),Z506⟩,⟨(R u32 Z1575 32),Z5058,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 (R u45 Z2350 45) 48),(R Z5619 u107 107),(R u48 (R u45 Z2350 45) 48),(R u48 (R u45 Z2350 45) 48)⟩,⟨Z3353,(R Z6943 u77 77),Z3353,Z3353⟩⟩,⟨⟨Z748,(R Z4490 u107 107),(R (R Z7533 u82 82) u116 116),Z748⟩,⟨Z1770,Z5158,Z1770,Z1770⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z5805 u107 107),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3619,(R (R Z7089 u82 82) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3974,(R Z7224 u10 10),Z141⟩,⟨(R u32 Z1221 32),Z4767,(R (R (R Z7676 u21 21) u85 85) u116 116),(R u32 Z1221 32)⟩,⟨Z2010,Z5364,Z2010,Z2010⟩,⟨Z2985,Z6541,Z2985,Z2985⟩⟩,⟨⟨Z308,Z4146,(R Z7319 u82 82),Z308⟩,⟨(R u32 Z1431 32),Z4970,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2184,(R Z5482 u107 107),Z2184,Z2184⟩,⟨Z3191,Z6809,Z3191,Z3191⟩⟩,⟨⟨Z544,Z4334,(R (R (R Z7426 u21 21) u77 77) u85 85),Z544⟩,⟨(R u96 Z1607 96),Z5079,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2401,(R Z5657 u107 107),Z2401,Z2401⟩,⟨Z3436,(R (R Z6974 u21 21) u85 85),Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4546,(R Z7566 u82 82),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1834,(R Z5202 u107 107),Z1834,Z1834⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z5963 u10 10),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3661,(R (R Z7115 u21 21) u85 85),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z186,Z4018,(R (R (R Z7242 u10 10) u89 89) u116 116),Z186⟩,⟨Z1307,Z4816,(R (R Z7706 u89 89) u116 116),Z1307⟩,⟨(R u48 Z2039 48),Z5396,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3032,(R (R Z6719 u21 21) u85 85),Z3032,Z3032⟩⟩,⟨⟨(R Z348 u67 67),Z4188,(R (R Z7340 u21 21) u85 85),(R Z348 u67 67)⟩,⟨(R Z1488 u21 21),Z5001,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2214,Z5520,Z2214,Z2214⟩,⟨(R Z3235 u55 55),(R Z6830 u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z601,Z4384,(R Z7460 u77 77),Z601⟩,⟨(R u96 Z1643 96),Z5114,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2462 48),Z5692,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3488,Z7011,Z3488,Z3488⟩⟩,⟨⟨Z989,Z4590,Z7600,Z989⟩,⟨Z1871,Z5247,Z1871,Z1871⟩,⟨Z2777,(R Z6193 u10 10),Z2777,Z2777⟩,⟨Z3716,Z7145,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3831,(R Z7186 u10 10),(R u65 Z28 65)⟩,⟨Z1114,Z4670,(R (R Z7643 u21 21) u85 85),Z1114⟩,⟨Z1951,(R Z5271 u107 107),Z1951,Z1951⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z6349 u82 82),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z257,Z4070,(R Z7270 u10 10),Z257⟩,⟨Z1376,Z4911,Z7769,Z1376⟩,⟨(R (R Z2130 u107 107) u109 109),Z5439,(R (R Z2130 u107 107) u109 109),(R (R Z2130 u107 107) u109 109)⟩,⟨(R Z3104 u116 116),(R Z6763 u10 10),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z405,Z4264,Z7376,Z405⟩,⟨(R u96 Z1548 96),Z5034,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u45 Z2302 45),Z5598,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3321,(R Z6909 u10 10),Z3321,Z3321⟩⟩,⟨⟨Z715,Z4454,(R (R Z7512 u82 82) u89 89),Z715⟩,⟨Z1727,(R Z5142 u107 107),Z1727,Z1727⟩,⟨(R u113 Z2515 113),Z5764,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3569,(R Z7069 u77 77),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R (R Z7210 u10 10) u82 82),(R u65 Z66 65)⟩,⟨(R u119 Z1194 119),Z4743,(R (R (R Z7661 u21 21) u85 85) u116 116),(R u119 Z1194 119)⟩,⟨Z1973,Z5342,Z1973,Z1973⟩,⟨Z2958,(R (R Z6465 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z287,Z4114,(R (R Z7296 u77 77) u89 89),Z287⟩,⟨(R Z1409 u89 89),(R Z4946 u107 107),Z7817,(R Z1409 u89 89)⟩,⟨Z2169,Z5463,Z2169,Z2169⟩,⟨Z3158,(R Z6793 u82 82),Z3158,Z3158⟩⟩,⟨⟨Z510,Z4306,(R (R Z7410 u77 77) u82 82),Z510⟩,⟨(R u32 Z1579 32),Z5064,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),(R Z5626 u107 107),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3378,(R Z6950 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R Z771 u77 77),Z4508,(R (R Z7540 u82 82) u116 116),(R Z771 u77 77)⟩,⟨(R (R Z1812 u107 107) u115 115),Z5168,(R (R Z1812 u107 107) u115 115),(R (R Z1812 u107 107) u115 115)⟩,⟨(R u51 Z2633 51),Z5819,(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3635,Z7098,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z159,Z3986,(R (R (R Z7228 u10 10) u21 21) u85 85),Z159⟩,⟨(R u96 Z1236 96),Z4790,(R (R Z7681 u21 21) u85 85),(R u96 Z1236 96)⟩,⟨Z2016,Z5374,Z2016,Z2016⟩,⟨Z2994,Z6566,Z2994,Z2994⟩⟩,⟨⟨Z321,Z4154,Z7325,Z321⟩,⟨(R u96 Z1445 96),Z4979,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2188,Z5493,Z2188,Z2188⟩,⟨Z3202,Z6815,Z3202,Z3202⟩⟩,⟨⟨(R (R Z562 u67 67) u107 107),Z4344,(R (R (R Z7431 u21 21) u77 77) u85 85),(R (R Z562 u67 67) u107 107)⟩,⟨(R u32 Z1629 32),Z5086,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 (R u45 Z2405 45) 48),Z5670,(R u48 (R u45 Z2405 45) 48),(R u48 (R u45 Z2405 45) 48)⟩,⟨Z3447,(R (R Z6979 u21 21) u85 85),Z3447,Z3447⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4556,(R (R Z7570 u21 21) u85 85),(R (R Z906 u17 17) u50 50)⟩,⟨Z1846,Z5214,Z1846,Z1846⟩,⟨Z2749,(R (R Z5981 u21 21) u85 85),Z2749,Z2749⟩,⟨Z3675,(R Z7120 u89 89),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z4028 u107 107),(R Z7248 u10 10),(R Z190 u67 67)⟩,⟨(R Z1328 u10 10),Z4840,(R Z7716 u89 89),(R Z1328 u10 10)⟩,⟨(R u48 Z2047 48),(R Z5404 u107 107),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3050 u107 107) u115 115),Z6729,(R (R Z3050 u107 107) u115 115),(R (R Z3050 u107 107) u115 115)⟩⟩,⟨⟨Z354,Z4202,(R Z7344 u89 89),Z354⟩,⟨(R (R Z1516 u77 77) u85 85),Z5010,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2248 48),Z5544,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3250,(R Z6842 u116 116),Z3250,Z3250⟩⟩,⟨⟨Z614,(R Z4398 u107 107),(R Z7487 u77 77),Z614⟩,⟨(R u96 Z1647 96),Z5118,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2471 48),Z5710,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3496,Z7028,Z3496,Z3496⟩⟩,⟨⟨Z999,(R Z4600 u107 107),Z7607,Z999⟩,⟨(R Z1919 u109 109),(R Z5252 u107 107),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2782,(R Z6207 u10 10),Z2782,Z2782⟩,⟨Z3733,Z7150,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3848,(R (R Z7193 u10 10) u77 77),(R u65 Z32 65)⟩,⟨Z1141,(R Z4686 u107 107),(R (R Z7647 u21 21) u85 85),Z1141⟩,⟨Z1957,Z5296,Z1957,Z1957⟩,⟨Z2866,(R (R Z6359 u82 82) u89 89),Z2866,Z2866⟩⟩,⟨⟨Z263,Z4078,(R Z7276 u10 10),Z263⟩,⟨Z1382,Z4921,Z7780,Z1382⟩,⟨(R (R Z2135 u107 107) u109 109),Z5444,(R (R Z2135 u107 107) u109 109),(R (R Z2135 u107 107) u109 109)⟩,⟨(R u45 Z3115 45),(R Z6768 u89 89),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4272,(R Z7386 u116 116),(R (R Z455 u77 77) u89 89)⟩,⟨(R u96 Z1558 96),Z5040,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u45 Z2312 45),Z5606,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3327,(R (R Z6920 u21 21) u85 85),Z3327,Z3327⟩⟩,⟨⟨(R Z721 u77 77),Z4466,(R (R (R Z7516 u82 82) u89 89) u116 116),(R Z721 u77 77)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5147,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u113 Z2519 113),Z5773,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3591,(R Z7075 u77 77),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3878,(R (R (R Z7215 u10 10) u21 21) u85 85),(R u1 Z90 1)⟩,⟨(R u32 Z1206 32),Z4751,(R (R Z7666 u21 21) u85 85),(R u32 Z1206 32)⟩,⟨Z1977,Z5351,Z1977,Z1977⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6473 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z293,Z4124,(R (R (R Z7308 u21 21) u82 82) u85 85),Z293⟩,⟨(R u32 Z1414 32),Z4956,Z7846,(R u32 Z1414 32)⟩,⟨Z2176,Z5470,Z2176,Z2176⟩,⟨Z3167,(R Z6797 u82 82),Z3167,Z3167⟩⟩,⟨⟨Z519,Z4316,(R Z7415 u77 77),Z519⟩,⟨(R u96 Z1599 96),Z5069,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),Z5636,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3395,(R Z6957 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z775,Z4516,(R (R Z7546 u82 82) u116 116),Z775⟩,⟨Z1819,Z5176,Z1819,Z1819⟩,⟨Z2645,Z5837,Z2645,Z2645⟩,⟨Z3644,Z7105,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z163,Z3998,(R (R (R (R Z7232 u10 10) u21 21) u85 85) u116 116),Z163⟩,⟨(R u96 Z1244 96),Z4800,(R Z7688 u89 89),(R u96 Z1244 96)⟩,⟨Z2021,Z5380,Z2021,Z2021⟩,⟨(R u51 Z3004 51),(R Z6629 u116 116),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z328,Z4164,Z7331,Z328⟩,⟨(R u96 Z1452 96),Z4984,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2201,Z5503,Z2201,Z2201⟩,⟨Z3206,(R (R Z6821 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨(R Z586 u10 10),Z4358,(R (R Z7442 u77 77) u89 89),(R Z586 u10 10)⟩,⟨(R u32 Z1633 32),Z5093,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2409 48),(R Z5674 u107 107),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3455,(R Z6987 u89 89),Z3455,Z3455⟩⟩,⟨⟨Z941,(R Z4566 u107 107),(R (R Z7575 u21 21) u85 85),Z941⟩,⟨Z1857,Z5228,Z1857,Z1857⟩,⟨Z2762,(R (R Z6053 u21 21) u85 85),Z2762,Z2762⟩,⟨Z3699,(R Z7126 u89 89),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4044,(R Z7254 u10 10),(R u1 Z195 1)⟩,⟨Z1349,Z4861,Z7733,Z1349⟩,⟨(R u112 Z2061 112),Z5418,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3073,Z6739,Z3073,Z3073⟩⟩,⟨⟨Z374,Z4212,Z7353,Z374⟩,⟨(R u32 Z1520 32),Z5014,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2255 48),(R Z5566 u107 107),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u119 Z3255 119),(R Z6863 u116 116),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u45 Z622 45),Z4422,(R (R Z7495 u82 82) u116 116),(R u45 Z622 45)⟩,⟨(R u96 Z1651 96),Z5125,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2476 112),Z5717,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3534,(R (R Z7039 u10 10) u82 82),Z3534,Z3534⟩⟩,⟨⟨Z1014,Z4616,Z7615,Z1014⟩,⟨Z1924,Z5257,Z1924,Z1924⟩,⟨Z2786,(R Z6227 u10 10),Z2786,Z2786⟩,⟨Z3759,(R Z7162 u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3861,(R (R Z7200 u10 10) u77 77),(R u1 Z38 1)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4710,(R (R Z7652 u21 21) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1962,Z5314,Z1962,Z1962⟩,⟨(R Z2892 u116 116),(R (R Z6402 u21 21) u85 85),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z268,Z4086,(R (R Z7281 u10 10) u116 116),Z268⟩,⟨Z1395,Z4930,(R Z7797 u116 116),Z1395⟩,⟨Z2157,Z5450,Z2157,Z2157⟩,⟨Z3133,Z6776,Z3133,Z3133⟩⟩,⟨⟨Z498,Z4280,Z7396,Z498⟩,⟨Z1570,(R Z5046 u107 107),Z1570,Z1570⟩,⟨(R u45 Z2318 45),Z5615,(R u45 Z2318 45),(R u45 Z2318 45)⟩,⟨Z3335,(R Z6936 u77 77),Z3335,Z3335⟩⟩,⟨⟨Z736,Z4476,(R (R Z7525 u82 82) u116 116),Z736⟩,⟨Z1761,Z5153,Z1761,Z1761⟩,⟨(R u113 Z2556 113),Z5788,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3615,(R (R (R Z7083 u21 21) u82 82) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3882,(R Z7219 u10 10),(R u1 Z100 1)⟩,⟨(R u32 Z1215 32),Z4757,(R (R Z7671 u21 21) u85 85),(R u32 Z1215 32)⟩,⟨(R Z2002 u55 55),Z5356,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2975,(R (R Z6489 u21 21) u85 85),Z2975,Z2975⟩⟩,⟨⟨Z297,Z4134,(R Z7312 u82 82),Z297⟩,⟨(R u32 Z1424 32),Z4962,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2180,Z5474,Z2180,Z2180⟩,⟨Z3182,(R Z6804 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R Z533 u9 9),Z4324,(R Z7422 u77 77),(R Z533 u9 9)⟩,⟨(R u96 Z1603 96),Z5073,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2388 112),Z5652,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3427,Z6969,Z3427,Z3427⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4526,(R (R Z7555 u82 82) u116 116),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1824,(R Z5182 u107 107),Z1824,Z1824⟩,⟨(R u119 (R u113 Z2708 113) 119),Z5848,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3654,(R (R Z7110 u21 21) u85 85),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z179,Z4010,(R (R (R Z7237 u10 10) u21 21) u85 85),Z179⟩,⟨(R (R Z1275 u9 9) u17 17),Z4809,(R Z7695 u89 89),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2030,(R Z5384 u107 107),Z2030,Z2030⟩,⟨(R u51 Z3016 51),Z6701,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z341,Z4178,(R (R Z7335 u21 21) u85 85),Z341⟩,⟨Z1466,Z4993,Z1466,Z1466⟩,⟨Z2209,Z5512,Z2209,Z2209⟩,⟨Z3211,(R (R Z6826 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨(R Z591 u10 10),Z4370,(R Z7452 u77 77),(R Z591 u10 10)⟩,⟨(R u32 Z1638 32),Z5101,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2436 112),Z5685,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3463,Z6998,Z3463,Z3463⟩⟩,⟨⟨(R Z984 u115 115),Z4582,(R (R Z7582 u89 89) u116 116),(R Z984 u115 115)⟩,⟨(R Z1867 u116 116),Z5238,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2773,(R (R Z6121 u21 21) u85 85),Z2773,Z2773⟩,⟨Z3708,(R Z7139 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4052,(R (R Z7259 u10 10) u116 116),(R u1 Z207 1)⟩,⟨(R (R Z1357 u82 82) u89 89),Z4875,Z7746,(R (R Z1357 u82 82) u89 89)⟩,⟨(R u112 Z2070 112),Z5430,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3081,(R (R Z6750 u10 10) u82 82),Z3081,Z3081⟩⟩,⟨⟨Z380,Z4228,Z7360,Z380⟩,⟨(R u32 Z1530 32),Z5020,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2279 112),Z5582,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6873 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u45 Z634 45),Z4432,(R (R (R Z7503 u21 21) u82 82) u85 85),(R u45 Z634 45)⟩,⟨(R u96 Z1656 96),Z5129,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2481 112),Z5724,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3553,(R Z7044 u10 10),Z3553,Z3553⟩⟩,⟨⟨(R Z1036 u82 82),(R Z4626 u107 107),(R (R (R Z7633 u21 21) u85 85) u89 89),(R Z1036 u82 82)⟩,⟨Z1931,Z5261,Z1931,Z1931⟩,⟨(R u119 Z2822 119),(R Z6270 u116 116),(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3763,(R (R (R Z7176 u10 10) u21 21) u85 85),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32870 ok32870)
