import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s22332 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7896044216647034552344) (lf 2113540) (lf 2113540)) (node (lf 3288719377) (lf 8855401021365870575662) (lf 3288719377) (lf 3288719377)) (node (lf 8120901705) (lf 945846087204503560) (lf 8120901705) (lf 8120901705)) (lf 3211529)) (node (node (lf 44531361898505) (lf 7895990175650529263644) (lf 44531361898505) (lf 44531361898505)) (node (lf 1414164371881811994) (lf 9298276019115222040654) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 17114587351) (lf 8707773011286746021908) (lf 17114587351) (lf 17114587351)) (lf 3547567)) (node (node (lf 120409073868939) (lf 9150404802561591132190) (lf 120409073868939) (lf 120409073868939)) (node (lf 2105505) (lf 1157555955648282638) (lf 2105505) (lf 2105505)) (node (lf 1639378441600868396) (lf 1044926380934758438) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3473789)) (node (node (lf 161631833538599) (lf 7896107275837910876200) (lf 161631833538599) (lf 161631833538599)) (node (lf 131406606491847) (lf 891803996489564198) (lf 131406606491847) (lf 131406606491847)) (lf 69827109511255) (lf 6420178589958019465240))) (node (node (node (lf 40134925950981) (lf 8855364980474223640600) (lf 40134925950981) (lf 40134925950981)) (node (lf 1491124) (lf 9371846809433940754486) (lf 1491124) (lf 1491124)) (node (lf 51133398212635) (lf 127551268519944) (lf 51133398212635) (lf 51133398212635)) (lf 3490073)) (node (node (lf 116558702772373) (lf 7896107269240841109532) (lf 116558702772373) (lf 116558702772373)) (node (lf 12685107381) (lf 9372081028500401651824) (lf 12685107381) (lf 12685107381)) (node (lf 1810649) (lf 7748542320551616135190) (lf 1810649) (lf 1810649)) (lf 3490125)) (node (node (lf 12684861589) (lf 9150485867354883948574) (lf 12684861589) (lf 12684861589)) (node (lf 118210990497927) (lf 1157552657516003348) (lf 118210990497927) (lf 118210990497927)) (node (lf 1648379043718479918) (lf 1062960570653573194) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 6862891436130552741904)) (node (node (lf 31338833174565) (lf 9372062974519473537064) (lf 31338833174565) (lf 31338833174565)) (node (lf 16174948559) (lf 1157552660871446598) (lf 16174948559) (lf 16174948559)) (lf 16980336827) (lf 6641584554839210524696))) (node (node (node (lf 11611119755) (lf 6198817663272125448220) (lf 11611119755) (lf 11611119755)) (node (lf 1499191) (lf 8855419042361449857082) (lf 1499191) (lf 1499191)) (node (lf 8389369947) (lf 7748524301755060109326) (lf 8389369947) (lf 8389369947)) (lf 3211559)) (node (node (lf 100615985488007) (lf 6346436652957855711262) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341871) (lf 108862456250376) (lf 8523341871) (lf 8523341871)) (node (lf 15503777959) (lf 8560235090792355086362) (lf 15503777959) (lf 15503777959)) (lf 3514795)) (node (node (lf 122608365592731) (lf 9372026940224896368670) (lf 122608365592731) (lf 122608365592731)) (node (lf 1663051) (lf 1062938032812687382) (lf 1663051) (lf 1663051)) (lf 9372026984762366017710) (lf 9371720687753653223440)) (node (node (lf 3959808045) (lf 9298086849239174463532) (lf 3959808045) (lf 3959808045)) (node (lf 12544200349672429731860) (lf 1157555960211685458) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 14093889002892771967038) (lf 7895981166252251250712))) (node (node (node (lf 1216014783430656015) (lf 6420223628153316507676) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 3825639449) (lf 8855365009061525962828) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 8559982885914686996500) (lf 1826911) (lf 1826911)) (lf 3359023)) (node (node (lf 1269787) (lf 6715398556030482104350) (lf 1269787) (lf 1269787)) (node (lf 1056829) (lf 725164211931660302) (lf 1056829) (lf 1056829)) (node (lf 1117024664621465800) (lf 8560199067492894195748) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3482023)) (node (node (lf 24741763391493) (lf 8043591156435308150824) (lf 24741763391493) (lf 24741763391493)) (node (lf 15906480331) (lf 1071945232335880218) (lf 15906480331) (lf 15906480331)) (lf 9445818464106941382832) (lf 8855419019271705673744)) (node (node (lf 3154436111) (lf 9371765740242601426990) (lf 3154436111) (lf 3154436111)) (node (lf 65427317907479) (lf 78073244532744) (lf 65427317907479) (lf 65427317907479)) (lf 3195139) (lf 7379508360984463310872)))) (node (node (node (node (lf 2483101701) (lf 7822320290746845429784) (lf 2483101701) (lf 2483101701)) (node (lf 3288670225) (lf 9298239972726016966702) (lf 3288670225) (lf 3288670225)) (node (lf 14564384969) (lf 91267384262664) (lf 14564384969) (lf 14564384969)) (lf 3293455)) (node (node (lf 82209907429036952849072136) (lf 6863008536317934354460) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1532059) (lf 9371909876321398472788) (lf 1532059) (lf 1532059)) (node (lf 17114587295) (lf 7748326147769501958166) (lf 17114587295) (lf 17114587295)) (lf 3342663)) (node (node (lf 981886983818403978) (lf 7600896314765679738910) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 14228750536) (lf 725164212334313492) (lf 14228750536) (lf 14228750536)) (node (lf 1135039063399416012) (lf 8781560015069509140550) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3383707)) (node (node (lf 127005875314855) (lf 9371846801737359360040) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092566125297806) (lf 945847192018108454) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8523800631) (lf 7379409281792660979736))) (node (node (node (lf 40134926082057) (lf 7896161310237346398232) (lf 40134926082057) (lf 40134926082057)) (node (lf 11363464596172608667668) (lf 9371873831031705026614) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 12765570287955625001034) (lf 6051198666989325418510) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3375389)) (node (node (lf 1237015) (lf 8043708243428550230044) (lf 1237015) (lf 1237015)) (node (lf 12685058205) (lf 88521021857818) (lf 12685058205) (lf 12685058205)) (node (lf 2105561) (lf 1044917584841736214) (lf 2105561) (lf 2105561)) (lf 3391829)) (node (node (lf 17044242358287) (lf 8855364983772758523934) (lf 17044242358287) (lf 17044242358287)) (node (lf 1035945575462789254) (lf 141297177247764) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 140203907735783) (lf 1062964968700084306) (lf 140203907735783) (lf 140203907735783)) (lf 8043483056850111528976)) (node (node (lf 57727112224777) (lf 8855220876281263800364) (lf 57727112224777) (lf 57727112224777)) (node (lf 16174948497) (lf 108862456643654) (lf 16174948497) (lf 16174948497)) (lf 139654890078394) (lf 7527028270378879615000))) (node (node (node (lf 13758734481) (lf 6715326497336932417564) (lf 13758734481) (lf 13758734481)) (node (lf 65425170161687) (lf 9372026955618059157562) (lf 65425170161687) (lf 65425170161687)) (node (lf 6241820701) (lf 8707809036785230168078) (lf 6241820701) (lf 6241820701)) (lf 3326247)) (node (node (lf 963870386419859607) (lf 7379454321087469649950) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325087) (lf 115459526115336) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642281) (lf 1044919783864991770) (lf 66528037642281) (lf 66528037642281)) (lf 3309933)) (node (node (lf 8191210140627843104910) (lf 6641611585233067819048) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 181425459019851) (lf 88520753332246) (lf 181425459019851) (lf 181425459019851)) (lf 1974385) (lf 8855220860888101011472)) (node (node (lf 19998916654) (lf 9298122878036193493036) (lf 19998916654) (lf 19998916654)) (node (lf 1745107) (lf 1071984265468428392) (lf 1745107) (lf 1745107)) (lf 1153061708313116862) (lf 6862972505321892069400))) (node (node (node (lf 96217938927759) (lf 7379454319987958022172) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639157) (lf 9372026965513663807564) (lf 12416639157) (lf 12416639157)) (node (lf 6376087583) (lf 6125057704176870785044) (lf 6376087583) (lf 6376087583)) (lf 3359031)) (node (node (lf 50031738740763) (lf 7895990176750040891422) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564849) (lf 747686058359308302) (lf 1564849) (lf 1564849)) (node (lf 16040960235) (lf 8707809048879858073636) (lf 16040960235) (lf 16040960235)) (lf 3408249)) (node (node (lf 1315079681447600132) (lf 7822239234749645635624) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1941709) (lf 747687708901818404) (lf 1941709) (lf 1941709)) (lf 16980582581) (lf 9372080975723843518480)) (node (node (lf 61026049777679) (lf 7822320302841473335342) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609976631447) (lf 909808493555515400) (lf 122609976631447) (lf 122609976631447)) (lf 3260675) (lf 7379517368183718068248)))) (node (node (node (node (lf 13355835527) (lf 9150485864056349065240) (lf 13355835527) (lf 13355835527)) (node (lf 16174686383) (lf 9372080992216517935150) (lf 16174686383) (lf 16174686383)) (node (lf 16711885013) (lf 1062958370958917640) (lf 16711885013) (lf 16711885013)) (lf 3457297)) (node (node (lf 15944596496389) (lf 7379535384781250838556) (lf 15944596496389) (lf 15944596496389)) (node (lf 4094124061) (lf 9372026971011221946454) (lf 4094124061) (lf 4094124061)) (node (lf 1056857) (lf 8781388851895389683734) (lf 1056857) (lf 1056857)) (lf 3195211)) (node (node (lf 51129237069845) (lf 9150422816960100646942) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630279) (lf 1157515274120101908) (lf 1630279) (lf 1630279)) (node (lf 1135039063399170220) (lf 8781596043866528170054) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 5756068777307456864272)) (node (node (lf 127005875298439) (lf 9150512894450206359592) (lf 127005875298439) (lf 127005875298439)) (node (lf 5436465169) (lf 1071947981584711718) (lf 5436465169) (lf 5436465169)) (lf 13872528070710259286072) (lf 7895918115857467949080))) (node (node (node (lf 1269899) (lf 9298122867041077215256) (lf 1269899) (lf 1269899)) (node (lf 12416622741) (lf 9150548930943806783542) (lf 12416622741) (lf 12416622741)) (node (lf 14967070923) (lf 7748326143371455447054) (lf 14967070923) (lf 14967070923)) (lf 3490077)) (node (node (lf 47832447049751) (lf 9298122869240100470812) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341815) (lf 88520618311688) (lf 4228341815) (lf 4228341815)) (node (lf 9445732885817342951584) (lf 7748371185964799000602) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359067)) (node (node (lf 52228882915343) (lf 9298122870339612098590) (lf 52228882915343) (lf 52228882915343)) (node (lf 12101532535098593320968) (lf 1157516373765963798) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 140203773485263) (lf 1071986461606002796) (lf 140203773485263) (lf 140203773485263)) (lf 8855148803294062952464)) (node (node (lf 128104447402149) (lf 9371765739143089799212) (lf 128104447402149) (lf 128104447402149)) (node (lf 1522266157846528083) (lf 1044946175029739594) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 2072701) (lf 8043537104443686584344))) (node (node (node (lf 112161729937546) (lf 7600770212876601507868) (lf 112161729937546) (lf 112161729937546)) (node (lf 12416639143) (lf 8855401035659521736776) (lf 12416639143) (lf 12416639143)) (node (lf 14832853205) (lf 1071934784559497230) (lf 14832853205) (lf 14832853205)) (lf 3244331)) (node (node (lf 48929945346057) (lf 8043537107742221467678) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114325175) (lf 130852689133576) (lf 17114325175) (lf 17114325175)) (node (lf 1621357445551554600) (lf 7453232293481722200100) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3244399)) (node (node (lf 270365) (lf 8855220874082240544808) (lf 270365) (lf 270365)) (node (lf 1053962173263995018) (lf 747686059164614682) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 111225898279995991998988336) (lf 7527109330774125920272)) (node (node (lf 11068532865974057410596) (lf 9150666019036560490540) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1745045) (lf 1157555961956515948) (lf 1745045) (lf 1745045)) (lf 1056889) (lf 7822203197156533583896))) (node (node (node (lf 113810124955783) (lf 9150341751067296202780) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416622761) (lf 7896161339924160348238) (lf 12416622761) (lf 12416622761)) (node (lf 8523604047) (lf 8781388850795878055956) (lf 8523604047) (lf 8523604047)) (lf 3506491)) (node (node (lf 1270064576834289691) (lf 9371729702649489375262) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1548465) (lf 909815644944941070) (lf 1548465) (lf 1548465)) (node (lf 16040943819) (lf 1071946879187402788) (lf 16040943819) (lf 16040943819)) (lf 3506553)) (node (node (lf 12080971941) (lf 9150404808059149271080) (lf 12080971941) (lf 12080971941)) (node (lf 61028197556239) (lf 909817293339967524) (lf 61028197556239) (lf 61028197556239)) (lf 16913465524) (lf 6715317487938654404632)) (node (node (lf 855780697969049742) (lf 9150485876150976970798) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999917878962176150) (lf 81371779465224) (lf 999917878962176150) (lf 999917878962176150)) (lf 3326211) (lf 7896026202248525037592)))) (node (node (node (node (lf 891803995751956615) (lf 9371864807339775852568) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 16174686353) (lf 9372080995515052818484) (lf 16174686353) (lf 16174686353)) (node (lf 16711884953) (lf 1044950569250865160) (lf 16711884953) (lf 16711884953)) (lf 3227927)) (node (node (lf 99516339658901) (lf 8855274910680699322396) (lf 99516339658901) (lf 99516339658901)) (node (lf 8389107765) (lf 9298239996915272777818) (lf 8389107765) (lf 8389107765)) (node (lf 1827033) (lf 747680009434742806) (lf 1827033) (lf 1827033)) (lf 3342667)) (node (node (lf 10478164998020239958036) (lf 7600959365160463040542) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 118211393167559) (lf 909815645347594260) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129856700463) (lf 1071965570885075014) (lf 62129856700463) (lf 62129856700463)) (lf 8043465042451602014224)) (node (node (lf 1035927981128999046) (lf 9298122875837170237480) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5436416017) (lf 909835987185123398) (lf 5436416017) (lf 5436416017)) (lf 1153058409375531192) (lf 9297870665461944008728))) (node (node (node (lf 13624369291) (lf 9372026936926361485336) (lf 13624369291) (lf 13624369291)) (node (lf 12148056213) (lf 9372062982216054931510) (lf 12148056213) (lf 12148056213)) (node (lf 8191345281055680184474) (lf 8560027918612425900046) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3195173)) (node (node (lf 1252047979033116695) (lf 9298140883638609985564) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228309039) (lf 88521021014024) (lf 4228309039) (lf 4228309039)) (node (lf 15638257863) (lf 7748524308352129875994) (lf 15638257863) (lf 15638257863)) (lf 3408225)) (node (node (lf 86441664234464075638292494) (lf 9298140884738121613342) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 128107132035271) (lf 945844442500841494) (lf 128107132035271) (lf 128107132035271)) (lf 140203773452463) (lf 8855193839290336739344)) (node (node (lf 8560118009301034123428) (lf 9150503889449974857772) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14631469267) (lf 111061479899210) (lf 14631469267) (lf 14631469267)) (lf 14020102025498287898684) (lf 9371702677753190219800))) (node (node (node (lf 25840603766799) (lf 8855148809891132719132) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515577) (lf 9298239987019668127816) (lf 1515577) (lf 1515577)) (node (lf 14832804045) (lf 6125012668180596998164) (lf 14832804045) (lf 14832804045)) (lf 3391789)) (node (node (lf 828750302635278484) (lf 7895981169550786134046) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9371806279240076607646) (lf 725160913396727822) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 136905372803273) (lf 7748524313849688014884) (lf 136905372803273) (lf 136905372803273)) (lf 3375473)) (node (node (lf 1319069) (lf 7379508369780556333096) (lf 1319069) (lf 1319069)) (node (lf 59929625469003) (lf 1157540563290570778) (lf 59929625469003) (lf 59929625469003)) (lf 132507192107217) (lf 9371864802941729341456)) (node (node (lf 15906218149) (lf 7379508373079091216430) (lf 15906218149) (lf 15906218149)) (node (lf 52232641470487) (lf 666610811518697480) (lf 52232641470487) (lf 52232641470487)) (lf 2105593) (lf 9150368770466037219352))) (node (node (node (lf 7600842271574581174410) (lf 9371720694350722990108) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16711622825) (lf 9371909873022863589454) (lf 16711622825) (lf 16711622825)) (node (lf 14967070927) (lf 747678909923115028) (lf 14967070927) (lf 14967070927)) (lf 3440961)) (node (node (lf 102814874558603) (lf 7600878300367170224158) (lf 102814874558603) (lf 102814874558603)) (node (lf 1515681) (lf 1044923633766301710) (lf 1515681) (lf 1515681)) (node (lf 68727060930605) (lf 909818392113397798) (lf 68727060930605) (lf 68727060930605)) (lf 3375485)) (node (node (lf 1324087980348211239) (lf 8043618178033072422952) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 131405532717255) (lf 1157554857613033508) (lf 131405532717255) (lf 131405532717255)) (lf 138555109834932) (lf 7895909108658213191704)) (node (node (lf 8781505959783715618958) (lf 9150512897748741242926) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5973401673) (lf 945840589646282760) (lf 5973401673) (lf 5973401673)) (lf 3482023) (lf 9297978751853001097240))))) (node (node (node (node (node (lf 1138823) (lf 8043618169236979400728) (lf 1138823) (lf 1138823)) (node (lf 7583703087) (lf 9150548926545760272430) (lf 7583703087) (lf 7583703087)) (node (lf 5973286937) (lf 1071946878649925640) (lf 5973286937) (lf 5973286937)) (lf 3293449)) (node (node (lf 44533509398537) (lf 8043564128240474112028) (lf 44533509398537) (lf 44533509398537)) (node (lf 1548475) (lf 9372062995410194464846) (lf 1548475) (lf 1548475)) (node (lf 14967038111) (lf 909808496508747796) (lf 14967038111) (lf 14967038111)) (lf 3211591)) (node (node (lf 837756402579759242) (lf 9297978755151535980574) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 9445588753034933305504) (lf 88520216461326) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1639371844329504812) (lf 1062940779444273190) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3506557)) (node (node (lf 100617059377319) (lf 8043681228427855724584) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532684431) (lf 1157533967026012198) (lf 131405532684431) (lf 131405532684431)) (lf 69827109511223) (lf 6641539518842936737816))) (node (node (node (lf 22541666230281) (lf 9150512885654113337368) (lf 22541666230281) (lf 22541666230281)) (node (lf 1523892) (lf 9371864823832450269238) (lf 1523892) (lf 1523892)) (node (lf 52232909905995) (lf 1071986461069115400) (lf 52232909905995) (lf 52232909905995)) (lf 3195163)) (node (node (lf 954862087519273109) (lf 8043681221830785957916) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685107373) (lf 9372081032898448162936) (lf 12685107373) (lf 12685107373)) (node (lf 2105565) (lf 8560235088593331830806) (lf 2105565) (lf 2105565)) (lf 3359055)) (node (node (lf 14832345237) (lf 9298059819944828796958) (lf 14832345237) (lf 14832345237)) (node (lf 127007083520135) (lf 1157554856539291668) (lf 127007083520135) (lf 127007083520135)) (node (lf 13503584177088541343790) (lf 1071967769908330570) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 7526974222785304559632)) (node (node (lf 22542605918217) (lf 9372080988917983051816) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027432137) (lf 1157554859894734918) (lf 14027432137) (lf 14027432137)) (lf 17114554555) (lf 6715371531134182948888))) (node (node (node (lf 13758603403) (lf 6346391615862070296604) (lf 13758603403) (lf 13758603403)) (node (lf 31339772698647) (lf 9150566947541339553850) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241869853) (lf 891790799464349710) (lf 6241869853) (lf 6241869853)) (lf 3227943)) (node (node (lf 118209782210711) (lf 6641584558137745408030) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341855) (lf 141300532297736) (lf 8523341855) (lf 8523341855)) (node (lf 1071984270166769830) (lf 8707809043382299934746) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3539297)) (node (node (lf 7010483411371519295630) (lf 9298275992726942973982) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 50033081294923) (lf 1157554856673509398) (lf 50033081294923) (lf 50033081294923)) (lf 8855513644349823500462) (lf 7600842263873569800208)) (node (node (lf 163831125229612) (lf 9371873825534146887724) (lf 163831125229612) (lf 163831125229612)) (node (lf 1531274456545771540) (lf 115459526410322) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 115457138711701987074490430) (lf 9371720692151699734552))) (node (node (node (lf 1216014783430770703) (lf 6641584557038233780252) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639541) (lf 8855419052257054507084) (lf 8120639541) (lf 8120639541)) (node (lf 6376087639) (lf 8707556838504631844884) (lf 6376087639) (lf 6376087639)) (lf 3506479)) (node (node (lf 32437673631771) (lf 6862972508620426952734) (lf 32437673631771) (lf 32437673631771)) (node (lf 96718788214909369626001440) (lf 1157509776159227918) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1117024664621465768) (lf 8781559996377811468324) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3506545)) (node (node (lf 1315079681447624741) (lf 9150395800859894513704) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1679563) (lf 1157555956453589018) (lf 1679563) (lf 1679563)) (lf 9445818463007429755056) (lf 9371927853336512643088)) (node (node (lf 7449468967) (lf 8043618181331607306286) (lf 7449468967) (lf 7449468967)) (node (lf 65426780905495) (lf 675621309442588680) (lf 65426780905495) (lf 65426780905495)) (lf 3219847) (lf 7600869289869380583448)))) (node (node (node (node (lf 2483200005) (lf 7896107267041817853976) (lf 2483200005) (lf 2483200005)) (node (lf 7583703057) (lf 9372026949020989390894) (lf 7583703057) (lf 7583703057)) (node (lf 16711885015) (lf 909835981346619400) (lf 16711885015) (lf 16711885015)) (lf 3375377)) (node (node (lf 10035389090458612408328) (lf 7896026204447548293148) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 1548349) (lf 9372026969911710318676) (lf 1548349) (lf 1548349)) (node (lf 778321) (lf 7305649325995941199894) (lf 778321) (lf 778321)) (lf 3457353)) (node (node (lf 981886983952621706) (lf 7822257243650597011486) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1671368) (lf 693635715132768276) (lf 1671368) (lf 1671368)) (node (lf 1135039063399415980) (lf 909835984299442246) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3441023)) (node (node (lf 127004935774343) (lf 9371864816135868874792) (lf 127004935774343) (lf 127004935774343)) (node (lf 8781650092566125265038) (lf 1157540564095877158) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7986667575) (lf 7526983234382605828120))) (node (node (node (lf 9740205152083120300036) (lf 8043744270026546003992) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1387141674136010772) (lf 7896161326730020814902) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 12765570287955625000986) (lf 7748299121773691174926) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3391773)) (node (node (lf 30238650343447) (lf 7896161312436369653788) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992669) (lf 141303082745889) (lf 12684992669) (lf 12684992669)) (node (lf 1777825) (lf 1062931983351250966) (lf 1777825) (lf 1777825)) (lf 3424597)) (node (node (lf 34636696870935) (lf 7896161313535881281566) (lf 34636696870935) (lf 34636696870935)) (node (lf 1035945575865442438) (lf 725164212468531222) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132507192058063) (lf 1071972167954841682) (lf 132507192058063) (lf 132507192058063)) (lf 6862900443329807499280)) (node (node (lf 89464347826477860678582280) (lf 9150368781461153497132) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1728595) (lf 141300532691014) (lf 1728595) (lf 1728595)) (lf 139654889947322) (lf 7600815246673852039192))) (node (node (node (lf 13758734493) (lf 6862900449926877265948) (lf 13758734493) (lf 13758734493)) (node (lf 65424633159703) (lf 8855365006862502707272) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369933) (lf 8781596013080202592270) (lf 8389369933) (lf 8389369933)) (lf 3424553)) (node (node (lf 963870386017198214) (lf 7527028273677414498334) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 17114325179) (lf 127554154201096) (lf 17114325179) (lf 17114325179)) (node (lf 62129453998121) (lf 1062934182374506522) (lf 62129453998121) (lf 62129453998121)) (lf 3342701)) (node (node (lf 8191210140627843072142) (lf 7379481348182792060968) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 120410416455883) (lf 141297311465494) (lf 120410416455883) (lf 120410416455883)) (lf 62129856946281) (lf 6862999522521609830416)) (node (node (lf 1417261) (lf 9371909854331165917228) (lf 1417261) (lf 1417261)) (node (lf 14295916693) (lf 1157555961688080488) (lf 14295916693) (lf 14295916693)) (lf 2105473) (lf 7379481339386699038744))) (node (node (node (lf 113811198713999) (lf 7600815248872875294748) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639145) (lf 9298276018015710412876) (lf 12416639145) (lf 12416639145)) (node (lf 6376054863) (lf 7305649324896429572116) (lf 6376054863) (lf 6376054863)) (lf 3359035)) (node (node (lf 1270046982769180699) (lf 8043564129339985739806) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1564833) (lf 1157516373229092878) (lf 1564833) (lf 1564833)) (node (lf 1941739) (lf 8781596025174830497828) (lf 1941739) (lf 1941739)) (lf 3424633)) (node (node (lf 99517413531813) (lf 7896026211044618059816) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695823) (lf 1157516374705487908) (lf 1695823) (lf 1695823)) (lf 16711852213) (lf 5829873772398985314328)) (node (node (lf 91277957943850287122137102) (lf 7896107279136445759534) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118211661586583) (lf 945837291111350280) (lf 118211661586583) (lf 118211661586583)) (lf 3285391) (lf 7527091320773662916632)))) (node (node (node (node (lf 11208417415) (lf 9298059816646293913624) (lf 11208417415) (lf 11208417415)) (node (lf 11879686313) (lf 9371765743541136310324) (lf 11879686313) (lf 11879686313)) (node (lf 14564368537) (lf 945866977925742600) (lf 14564368537) (lf 14564368537)) (lf 3490065)) (node (node (lf 29139004497941) (lf 7527109337371195686940) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107771) (lf 9372062999808240975958) (lf 8389107771) (lf 8389107771)) (node (lf 729121) (lf 738672810179985430) (lf 729121) (lf 729121)) (lf 3244363)) (node (node (lf 10478020867438799962132) (lf 9297996769550045495326) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 179225630408775) (lf 747686058761961492) (lf 179225630408775) (lf 179225630408775)) (node (lf 1957999) (lf 1044943973120802886) (lf 1957999) (lf 1957999)) (lf 6346364587667236257808)) (node (node (lf 819750800968704134) (lf 7896161319033439420456) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7583965261) (lf 1157555957258895398) (lf 7583965261) (lf 7583965261)) (lf 113643749955258445145505848) (lf 8043492068447412797464))) (node (node (node (lf 1663115) (lf 9371909843336049639448) (lf 1663115) (lf 1663115)) (node (lf 1515701) (lf 9371909859828724056118) (lf 1515701) (lf 1515701)) (node (lf 14967070875) (lf 7305649321597894688782) (lf 14967070875) (lf 14967070875)) (lf 3359007)) (node (node (lf 1252030385236410391) (lf 9371909845535072895004) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228341807) (lf 141297176444936) (lf 4228341807) (lf 4228341807)) (node (lf 1925351) (lf 738675009203240986) (lf 1925351) (lf 1925351)) (lf 3490139)) (node (node (lf 52231030431771) (lf 9371909846634584522782) (lf 52231030431771) (lf 52231030431771)) (node (lf 14027399367) (lf 891801246972297238) (lf 14027399367) (lf 14027399367)) (lf 140203773485231) (lf 9371657637358869921808)) (node (node (lf 128104984289447) (lf 8043618180232095678508) (lf 128104984289447) (lf 128104984289447)) (node (lf 120410953392339) (lf 1157552661139882058) (lf 120410953392339) (lf 120410953392339)) (lf 1711438235534458972) (lf 8855193843688383250456))) (node (node (node (lf 112161730035850) (lf 7822131141761518780444) (lf 112161730035850) (lf 112161730035850)) (node (lf 12819292327) (lf 9150548940839411433544) (lf 12819292327) (lf 12819292327)) (node (lf 14832853197) (lf 6051207677487115059220) (lf 14832853197) (lf 14832853197)) (lf 3260715)) (node (node (lf 84628054252200188107210772) (lf 9150341752166807830558) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819226783) (lf 141303216979976) (lf 12819226783) (lf 12819226783)) (node (lf 136905372803303) (lf 7748380198661611896868) (lf 136905372803303) (lf 136905372803303)) (lf 3285391)) (node (node (lf 270361) (lf 9150368779262130241576) (lf 270361) (lf 270361)) (node (lf 1053962173398212746) (lf 891801247240732698) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 111225898279995991730552880) (lf 7600896307069098344464)) (node (node (lf 11879686309) (lf 9372026947921477763116) (lf 11879686309) (lf 11879686309)) (node (lf 1761367) (lf 141303082827884) (lf 1761367) (lf 1761367)) (lf 1056881) (lf 7895990173451506008088))) (node (node (node (lf 113811198697607) (lf 9371702679952213475356) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416622745) (lf 8855401038958056620110) (lf 12416622745) (lf 12416622745)) (node (lf 6375989279) (lf 738671710668357652) (lf 6375989279) (lf 6375989279)) (lf 3350935)) (node (node (lf 87421711769739) (lf 7379508364282998194206) (lf 87421711769739) (lf 87421711769739)) (node (lf 1548449) (lf 1157536164438687758) (lf 1548449) (lf 1548449)) (node (lf 1925323) (lf 7748524314949199642662) (lf 1925323) (lf 1925323)) (lf 3539321)) (node (node (lf 12081004709) (lf 9371765736944066543656) (lf 12081004709) (lf 12081004709)) (node (lf 61029271330887) (lf 1157536165915082788) (lf 61029271330887) (lf 61029271330887)) (lf 138555109834932) (lf 6862891440528599253016)) (node (node (lf 1071961176731410598) (lf 7896134300734210031662) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 999917878962077846) (lf 738672804676943880) (lf 999917878962077846) (lf 999917878962077846)) (lf 3350935) (lf 8043600154838469885976)))) (node (node (node (node (lf 13745036271621) (lf 7822347312344609701912) (lf 13745036271621) (lf 13745036271621)) (node (lf 12550856885) (lf 8043618185729653817398) (lf 12550856885) (lf 12550856885)) (node (lf 1794139) (lf 1071972167417741320) (lf 1794139) (lf 1794139)) (lf 3277079)) (node (node (lf 117108525703317) (lf 9150422815860589019164) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094009373) (lf 9372081016405773746266) (lf 4094009373) (lf 4094009373)) (node (lf 1827025) (lf 7748524306153106620438) (lf 1827025) (lf 1827025)) (lf 3375437)) (node (node (lf 10537361557) (lf 7822320294045380313118) (lf 10537361557) (lf 10537361557)) (node (lf 127007486189767) (lf 1157536164841340948) (lf 127007486189767) (lf 127007486189767)) (node (lf 69826438094895) (lf 8707809069770579001418) (lf 69826438094895) (lf 69826438094895)) (lf 5829873768000938803216)) (node (node (lf 1035927981531652230) (lf 9298239969427482083368) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7583965201) (lf 1157536168196784198) (lf 7583965201) (lf 7583965201)) (lf 17114833131) (lf 9371657641756916432920))) (node (node (node (lf 10537279627) (lf 9298275989428408090648) (lf 10537279627) (lf 10537279627)) (node (lf 1482917) (lf 9372080996614564446262) (lf 1482917) (lf 1482917)) (node (lf 1810525) (lf 738668412133474318) (lf 1810525) (lf 1810525)) (lf 3227941)) (node (node (lf 87421443301511) (lf 9371927859933582409756) (lf 87421443301511) (lf 87421443301511)) (node (lf 4228309023) (lf 90170758299656) (lf 4228309023) (lf 4228309023)) (node (lf 15638257831) (lf 891797396534116378) (lf 15638257831) (lf 15638257831)) (lf 3440993)) (node (node (lf 86441664369572614550798358) (lf 9371927861033094037534) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 128107668906183) (lf 1157540563022135318) (lf 128107668906183) (lf 128107668906183)) (lf 131407143362735) (lf 6862963493724590800912)) (node (node (lf 1044936279962468516) (lf 9371864818334892130348) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14631485651) (lf 141300801126474) (lf 14631485651) (lf 14631485651)) (lf 2072813) (lf 6420241640352802766872))) (node (node (node (lf 43432789811215) (lf 9150296715071022415900) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655861) (lf 9372026963314640552008) (lf 3825655861) (lf 3825655861)) (node (lf 14832803997) (lf 7305604288900155785236) (lf 14832803997) (lf 14832803997)) (lf 3440941)) (node (node (lf 972865490711134356) (lf 8043555122140730982430) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 516157) (lf 1157506477624295438) (lf 516157) (lf 516157)) (node (lf 136905372803241) (lf 8781541981979301953572) (lf 136905372803241) (lf 136905372803241)) (lf 3408241)) (node (node (lf 1319065) (lf 7600869298665473605672) (lf 1319065) (lf 1319065)) (node (lf 1495245659191222346) (lf 1044923634571608090) (lf 1495245659191222346) (lf 1495245659191222346)) (lf 132507192107185) (lf 7896134284241535614992)) (node (node (lf 15906349229) (lf 7822239238048180518958) (lf 15906349229) (lf 15906349229)) (node (lf 65426781003847) (lf 738668406630367240) (lf 65426781003847) (lf 65426781003847)) (lf 2105585) (lf 9297942723055982067736))) (node (node (node (lf 7600842271574581174406) (lf 6715398554930970476572) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16711622809) (lf 9150666037728258162766) (lf 16711622809) (lf 16711622809)) (node (lf 17114587355) (lf 7748524305053594992660) (lf 17114587355) (lf 17114587355)) (lf 3473729)) (node (node (lf 120407060603019) (lf 7896026205547059920926) (lf 120407060603019) (lf 120407060603019)) (node (lf 2105529) (lf 1157552657113350158) (lf 2105529) (lf 2105529)) (node (lf 62129722466349) (lf 8560235097389424853030) (lf 62129722466349) (lf 62129722466349)) (lf 3391869)) (node (node (lf 1324087980348211239) (lf 7527172394363048755240) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 113813078204559) (lf 1071946882073083940) (lf 113813078204559) (lf 113813078204559)) (lf 8523817079) (lf 8043483061248158040088)) (node (node (lf 1071961176664227982) (lf 9298086850338686091310) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120901719) (lf 84670314397704) (lf 8120901719) (lf 8120901719)) (lf 3514795) (lf 9371765728147973521432))))) (node (node (node (node (node (lf 1130630) (lf 7527172385566955733016) (lf 1130630) (lf 1130630)) (node (lf 3288702993) (lf 9371909855430677545006) (lf 3288702993) (lf 3288702993)) (node (lf 8120901657) (lf 90167872618504) (lf 8120901657) (lf 8120901657)) (lf 3211535)) (node (node (lf 10035244966473436872712) (lf 6862999529118679597084) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12819325083) (lf 9372081009808703979598) (lf 12819325083) (lf 12819325083)) (node (lf 17114587343) (lf 8781596016378737475604) (lf 17114587343) (lf 17114587343)) (lf 3227975)) (node (node (lf 981871590655615114) (lf 9371765731446508404766) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14295867593) (lf 141296774594574) (lf 14295867593) (lf 14295867593)) (node (lf 1639378441399271468) (lf 7748542346939895201862) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3539325)) (node (node (lf 96218610196615) (lf 9150485872852442087464) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092566125297862) (lf 909818394999078950) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 66528440148023) (lf 6715326495137909162008))) (node (node (node (lf 40133852274697) (lf 9298086838244058185752) (lf 40133852274697) (lf 40133852274697)) (node (lf 1523894) (lf 7896134305132256542774) (lf 1523894) (lf 1523894)) (node (lf 52232909840411) (lf 129750291808264) (lf 52232909840411) (lf 52232909840411)) (lf 3277083)) (node (node (lf 116560313385109) (lf 8043699236229295472668) (lf 116560313385109) (lf 116560313385109)) (node (lf 12685107357) (lf 88520216551438) (lf 12685107357) (lf 12685107357)) (node (lf 1810593) (lf 8707809041183276679190) (lf 1810593) (lf 1810593)) (lf 3277139)) (node (node (lf 8117414157133615939732) (lf 8043699237328807100446) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118211393151111) (lf 1157555956050935828) (lf 118211393151111) (lf 118211393151111)) (node (lf 1648386740299874350) (lf 8781695129655400267858) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 7822122127965194256400)) (node (node (lf 57727112241189) (lf 6715398563727063498796) (lf 57727112241189) (lf 57727112241189)) (node (lf 16174948557) (lf 1071965573770756166) (lf 16174948557) (lf 16174948557)) (lf 15772377275) (lf 6862945483724127797272))) (node (node (node (lf 13758734475) (lf 6420178592157042720796) (lf 13758734475) (lf 13758734475)) (node (lf 65424767508503) (lf 9298140900131284402234) (lf 65424767508503) (lf 65424767508503)) (node (lf 6241820749) (lf 909805197973864462) (lf 6241820749) (lf 6241820749)) (lf 3260711)) (node (node (lf 819742003801809030) (lf 6715371534432717832222) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12819325111) (lf 111061479538696) (lf 12819325111) (lf 12819325111)) (node (lf 1908841) (lf 8781596019677272358938) (lf 1908841) (lf 1908841)) (lf 3211625)) (node (node (lf 8191075032088930599054) (lf 6420241649148895789096) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 181424653697099) (lf 1071945232067444758) (lf 181424653697099) (lf 181424653697099)) (lf 9372026984762365821102) (lf 7895990169053459496976)) (node (node (lf 19998818348) (lf 7896161321232462676012) (lf 19998818348) (lf 19998818348)) (node (lf 1531274456747122708) (lf 141301337997394) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 17114718431) (lf 6641611576436974796824))) (node (node (node (lf 96216999387271) (lf 6715371533333206204444) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825541145) (lf 9298140910026889052236) (lf 3825541145) (lf 3825541145)) (node (lf 6376087631) (lf 8781343814799604269076) (lf 6376087631) (lf 6376087631)) (lf 3391797)) (node (node (lf 50029859676187) (lf 7379481342685233922078) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564861) (lf 738678859104550926) (lf 1564861) (lf 1564861)) (node (lf 1080992019110232232) (lf 909817292601770020) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3252619)) (node (node (lf 1315075283132653572) (lf 9371756729744811786280) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 15906480331) (lf 88521021767706) (lf 15906480331) (lf 15906480331)) (lf 974931) (lf 9372026932528314974224)) (node (node (lf 4228243471) (lf 7527172397661583638574) (lf 4228243471) (lf 4228243471)) (node (lf 119311441748167) (lf 738671705165299720) (lf 119311441748167) (lf 119311441748167)) (lf 3227907) (lf 7896017195049270280216)))) (node (node (node (node (lf 10134610055) (lf 8043681219631762702360) (lf 10134610055) (lf 10134610055)) (node (lf 11879702701) (lf 9298276001523035996206) (lf 11879702701) (lf 11879702701)) (node (lf 14564384921) (lf 945864778902454280) (lf 14564384921) (lf 14564384921)) (lf 3408145)) (node (node (lf 936845490254913678) (lf 8043600157037493141532) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4094124085) (lf 9372081013107238862932) (lf 4094124085) (lf 4094124085)) (node (lf 761945) (lf 7453223278585886048278) (lf 761945) (lf 761945)) (lf 3539273)) (node (node (lf 1286173) (lf 8043618172535514284062) (lf 1286173) (lf 1286173)) (node (lf 1736904) (lf 1157509776561881108) (lf 1736904) (lf 1736904)) (node (lf 1080994218401956012) (lf 8560235114981610897478) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3506559)) (node (node (lf 100617059360903) (lf 7896134297435675148328) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436465225) (lf 1157552658723962918) (lf 5436465225) (lf 5436465225)) (lf 69826975031351) (lf 7600770210677578252312))) (node (node (node (lf 9740205152083657170948) (lf 8855401009271242670104) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11363464596172608667668) (lf 9371900852629469298742) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14832853203) (lf 666610818095415310) (lf 14832853203) (lf 14832853203)) (lf 3440925)) (node (node (lf 47830836387863) (lf 8043735265026314502172) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091037) (lf 88520215609352) (lf 16980091037) (lf 16980091037)) (node (lf 2105553) (lf 1071939182606008342) (lf 2105553) (lf 2105553)) (lf 3490133)) (node (node (lf 52228882915351) (lf 8043735266125826129950) (lf 52228882915351) (lf 52228882915351)) (node (lf 1646665) (lf 1157509776696098838) (lf 1646665) (lf 1646665)) (node (lf 140203907735759) (lf 1062977063327989864) (lf 140203907735759) (lf 140203907735759)) (lf 7895918111459421437968)) (node (node (lf 97318121824421) (lf 9371729710346070769708) (lf 97318121824421) (lf 97318121824421)) (node (lf 50033618231379) (lf 945866983227408458) (lf 50033618231379) (lf 50033618231379)) (lf 138554170359994) (lf 7822176175558769311768))) (node (node (node (lf 94568470151306) (lf 7379409283991684235292) (lf 94568470151306) (lf 94568470151306)) (node (lf 11437260579666835849238) (lf 9150512912042392404040) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 6241755165) (lf 1044913186795225102) (lf 6241755165) (lf 6241755165)) (lf 3162411)) (node (node (lf 963870386419851398) (lf 7822176178857304195102) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819292335) (lf 141302814277640) (lf 12819292335) (lf 12819292335)) (node (lf 66527500509225) (lf 1071941381629263898) (lf 66527500509225) (lf 66527500509225)) (lf 3162479)) (node (node (lf 1318945) (lf 7600842277067709333544) (lf 1318945) (lf 1318945)) (node (lf 120410416439435) (lf 738678859909857306) (lf 120410416439435) (lf 120410416439435)) (lf 62129856946257) (lf 7896026197850478526480)) (node (node (lf 4094009381) (lf 8855419034664868462636) (lf 4094009381) (lf 4094009381)) (node (lf 1777877) (lf 127554154315880) (lf 1777877) (lf 1777877)) (lf 1056895) (lf 7527055291976643887128))) (node (node (node (lf 113811198697611) (lf 7895963154052764991516) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416639129) (lf 9372062994310682837068) (lf 12416639129) (lf 12416639129)) (node (lf 8523604055) (lf 7453223277486374420500) (lf 8523604055) (lf 8523604055)) (lf 3391803)) (node (node (lf 1270064574955225115) (lf 8855220868584682405918) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 2105535) (lf 891801246435426318) (lf 2105535) (lf 2105535)) (node (lf 15906726091) (lf 945846089620799524) (lf 15906726091) (lf 15906726091)) (lf 3449251)) (node (node (lf 98967590600869) (lf 8043600163634562908200) (lf 98967590600869) (lf 98967590600869)) (node (lf 61028197556295) (lf 1157533966891794468) (lf 61028197556295) (lf 61028197556295)) (lf 16980287669) (lf 6198808653873847435288)) (node (node (lf 131403519221927) (lf 8043681231726390607918) (lf 131403519221927) (lf 131403519221927)) (node (lf 999917878962176198) (lf 1062930883167813640) (lf 999917878962176198) (lf 999917878962176198)) (lf 3293443) (lf 7600878297068635340824)))) (node (node (node (node (lf 13355901063) (lf 9371846792941266337816) (lf 13355901063) (lf 13355901063)) (node (lf 16174686381) (lf 8043618184630142189620) (lf 16174686381) (lf 16174686381)) (node (lf 16711885001) (lf 1071967769371164680) (lf 16711885001) (lf 16711885001)) (lf 3522833)) (node (node (lf 46731190542357) (lf 7822257242551085383708) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074925) (lf 9372081014206750490710) (lf 4094074925) (lf 4094074925)) (node (lf 106390194915959185433296928) (lf 7305658333195195957270) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3260747)) (node (node (lf 10478164982626875818004) (lf 9371783745845017919518) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 179226167279687) (lf 1157516373631746068) (lf 179226167279687) (lf 179226167279687)) (node (lf 69826572574799) (lf 8781713137456840015942) (lf 69826572574799) (lf 69826572574799)) (lf 6862873421732043227152)) (node (node (lf 1035927981531660455) (lf 8855401018067335692328) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 5436448785) (lf 91270270599206) (lf 5436448785) (lf 5436448785)) (lf 13872528070709319761976) (lf 8855148807692109463576))) (node (node (node (lf 10403045515) (lf 9371927857734559154200) (lf 10403045515) (lf 10403045515)) (node (lf 12685058213) (lf 9150666024534118629430) (lf 12685058213) (lf 12685058213)) (node (lf 14698569931) (lf 7453223274187839537166) (lf 14698569931) (lf 14698569931)) (lf 3408159)) (node (node (lf 1252047977422454807) (lf 8855419025868775440412) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228341791) (lf 88520752545800) (lf 4228341791) (lf 4228341791)) (node (lf 1917158) (lf 7748380193164053757978) (lf 1917158) (lf 1917158)) (lf 3318163)) (node (node (lf 34636696838159) (lf 8855419026968287068190) (lf 34636696838159) (lf 34636696838159)) (node (lf 14564270279) (lf 1157533965952270358) (lf 14564270279) (lf 14564270279)) (lf 131407411798191) (lf 6346436645261274316816)) (node (node (lf 128105521160359) (lf 9371846803936382615596) (lf 128105521160359) (lf 128105521160359)) (node (lf 119861130461395) (lf 1071967772794011722) (lf 119861130461395) (lf 119861130461395)) (lf 1711438235534327868) (lf 9150341748868272947224))) (node (node (node (lf 112161730035856) (lf 7895918118056491204636) (lf 112161730035856) (lf 112161730035856)) (node (lf 12282290327) (lf 9298122893429356281928) (lf 12282290327) (lf 12282290327)) (node (lf 16980353243) (lf 7748308132271480815636) (lf 16980353243) (lf 16980353243)) (lf 3309867)) (node (node (lf 84628054252200188107210760) (lf 6862963501421172195358) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325167) (lf 10805493768) (lf 17114325167) (lf 17114325167)) (node (lf 132506789404873) (lf 747687706016137252) (lf 132506789404873) (lf 132506789404873)) (lf 3309935)) (node (node (lf 270353) (lf 9371729708147047514152) (lf 270353) (lf 270353)) (node (lf 1679437) (lf 909815645750247450) (lf 1679437) (lf 1679437)) (lf 111225898279994892218925104) (lf 8043618164838932889616)) (node (node (lf 15906250925) (lf 9298276000423524368428) (lf 15906250925) (lf 15906250925)) (node (lf 48934106587159) (lf 130852689199214) (lf 48934106587159) (lf 48934106587159)) (lf 2105599) (lf 8043564126041450856472))) (node (node (node (lf 6420178585566483398790) (lf 7895981168451274506268) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16711622837) (lf 9150548944137946316878) (lf 16711622837) (lf 16711622837)) (node (lf 8523603999) (lf 7453232284685629177876) (lf 8523603999) (lf 8523603999)) (lf 3375425)) (node (node (lf 102815008792731) (lf 8043591150937750011934) (lf 102815008792731) (lf 102815008792731)) (node (lf 2105533) (lf 945844441963970574) (lf 2105533) (lf 2105533)) (node (lf 1941613) (lf 891803993603883046) (lf 1941613) (lf 1941613)) (lf 3187075)) (node (node (lf 1368103) (lf 7822257249148155150376) (lf 1368103) (lf 1368103)) (node (lf 61028197523471) (lf 1157540563961659428) (lf 61028197523471) (lf 61028197523471)) (lf 16644735156) (lf 7379400274593406222360)) (node (node (lf 1071953480082833550) (lf 8043708253324154880046) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1777753) (lf 891795194289242120) (lf 1777753) (lf 1777753)) (lf 3416479) (lf 8855256894083166552088)))) (node (node (node (node (lf 22541129293829) (lf 7896134288639582126104) (lf 22541129293829) (lf 22541129293829)) (node (lf 12483739828) (lf 8855337975369133785142) (lf 12483739828) (lf 12483739828)) (node (lf 51133398278219) (lf 115456640434184) (lf 51133398278219) (lf 51133398278219)) (lf 3408153)) (node (node (lf 117110136348821) (lf 9297996768450533867548) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107757) (lf 9298276037806919712880) (lf 8389107757) (lf 8389107757)) (node (lf 2105567) (lf 8560181045397803286550) (lf 2105567) (lf 2105567)) (lf 3391821)) (node (node (lf 103914386186389) (lf 7896107270340352737310) (lf 103914386186389) (lf 103914386186389)) (node (lf 113812943986823) (lf 945844442366623764) (lf 113812943986823) (lf 113812943986823)) (node (lf 1648386740367253582) (lf 8781596046065551425610) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 6346382602065745772560)) (node (node (lf 1384489) (lf 9372026945722454507560) (lf 1384489) (lf 1384489)) (node (lf 14027448525) (lf 945864784204152902) (lf 14027448525) (lf 14027448525)) (lf 16980467931) (lf 6346436649659320827928))) (node (node (node (lf 11611021451) (lf 9372062965723380514840) (lf 11611021451) (lf 11611021451)) (node (lf 1482901) (lf 8043699252721969889338) (lf 1482901) (lf 1482901)) (node (lf 6241869909) (lf 7748380186566983991310) (lf 6241869909) (lf 6241869909)) (lf 3309861)) (node (node (lf 100615582834823) (lf 9372026939125384740892) (lf 100615582834823) (lf 100615582834823)) (node (lf 8523341879) (lf 141298250317832) (lf 8523341879) (lf 8523341879)) (node (lf 16040911047) (lf 7748542322750639390746) (lf 16040911047) (lf 16040911047)) (lf 3473761)) (node (node (lf 86441664369572614550798350) (lf 9150666011339979096094) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 15638077641) (lf 1044923634303172630) (lf 15638077641) (lf 15638077641)) (lf 140203773255855) (lf 7895981161854204739600)) (node (node (lf 1044936280432255142) (lf 7896134299634698403884) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1744981) (lf 1157552661676752978) (lf 1744981) (lf 1744981)) (lf 2089087) (lf 7379472332187444281368))) (node (node (node (lf 43433863553039) (lf 9297870667660967264284) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655833) (lf 9372062992111659581512) (lf 3825655833) (lf 3825655833)) (node (lf 14832738461) (lf 7453178241490100633620) (lf 14832738461) (lf 14832738461)) (lf 3457325)) (node (node (lf 972878685320454294) (lf 9371720695450234617886) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 516145) (lf 725162012908371982) (lf 516145) (lf 516145)) (node (lf 132506789159081) (lf 891802894092255268) (lf 132506789159081) (lf 132506789159081)) (lf 3441009)) (node (node (lf 1319057) (lf 7822230227550390878248) (lf 1319057) (lf 1319057)) (node (lf 1495254456089575501) (lf 1062938033081122842) (lf 1495254456089575501) (lf 1495254456089575501)) (lf 132507057856689) (lf 8043708236831480463376)) (node (node (lf 1062952877965025444) (lf 7896026214343152943150) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 47834326425623) (lf 945833992576417800) (lf 47834326425623) (lf 47834326425623)) (lf 3162371) (lf 9371729699350954491928))) (node (node (node (lf 1187857) (lf 6862972507520915324956) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 9298239990318203011150) (lf 1531963) (lf 1531963)) (node (lf 14967070879) (lf 891794097999233044) (lf 14967070879) (lf 14967070879)) (lf 3506497)) (node (node (lf 120409073885339) (lf 8043600158137004769310) (lf 120409073885339) (lf 120409073885339)) (node (lf 1450145) (lf 1157554856136638478) (lf 1450145) (lf 1450145)) (node (lf 68726792233005) (lf 8707809049979369701414) (lf 68726792233005) (lf 68726792233005)) (lf 3416479)) (node (node (lf 161631296618535) (lf 7600959370658021179432) (lf 161631296618535) (lf 161631296618535)) (node (lf 122609439694991) (lf 1157555957124677668) (lf 122609439694991) (lf 122609439694991)) (lf 8121147479) (lf 6198817661073102192664)) (node (node (lf 1450033) (lf 9371873826633658515502) (lf 1450033) (lf 1450033)) (node (lf 8120901717) (lf 891802890870751240) (lf 8120901717) (lf 8120901717)) (lf 3547567) (lf 7379535382582227583000))))) (node (node (node (node (node (lf 1409359877) (lf 7600959361861928157208) (lf 1409359877) (lf 1409359877)) (node (lf 7583703085) (lf 9150666020136072118318) (lf 7583703085) (lf 7583703085)) (node (lf 14564384981) (lf 945847186716147720) (lf 14564384981) (lf 14564384981)) (lf 3244303)) (node (node (lf 10035389090458612408334) (lf 8043591149838238384156) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1564859) (lf 9298122900026426048596) (lf 1564859) (lf 1564859)) (node (lf 14966972575) (lf 8707908119275567382548) (lf 14966972575) (lf 14966972575)) (lf 3293511)) (node (node (lf 981886983952629915) (lf 7379535385880762466334) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 14228750536) (lf 725162013311025172) (lf 14228750536) (lf 14228750536)) (node (lf 132507057873069) (lf 8707773038774536716358) (lf 132507057873069) (lf 132507057873069)) (lf 3359103)) (node (node (lf 100616656707719) (lf 9298059825442386935848) (lf 100616656707719) (lf 100616656707719)) (node (lf 8191291231262545068174) (lf 1157536166049300518) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8523800663) (lf 6862900447727854010392))) (node (node (node (lf 40134926016521) (lf 9371873814539030609944) (lf 40134926016521) (lf 40134926016521)) (node (lf 1482805) (lf 9150512902146787754038) (lf 1482805) (lf 1482805)) (node (lf 50033349713947) (lf 130849803452424) (lf 50033349713947) (lf 50033349713947)) (lf 3293467)) (node (node (lf 116560313417877) (lf 7896134290838605381660) (lf 116560313417877) (lf 116560313417877)) (node (lf 12685058221) (lf 88520619204628) (lf 12685058221) (lf 12685058221)) (node (lf 1777873) (lf 8781596017478249103382) (lf 1777873) (lf 1777873)) (lf 3375445)) (node (node (lf 1302559) (lf 8043708244528061857822) (lf 1302559) (lf 1302559)) (node (lf 1035941177416278150) (lf 88520619114516) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132507192090799) (lf 8781713144053909782610) (lf 132507192090799) (lf 132507192090799)) (lf 7895909104260166680592)) (node (node (lf 57727112241161) (lf 7600842279266732589100) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948553) (lf 1157555959406379078) (lf 16174948553) (lf 16174948553)) (lf 139654890078426) (lf 7379454317788934766616))) (node (node (node (lf 13758603409) (lf 6641539521041959993372) (lf 13758603409) (lf 13758603409)) (node (lf 34638307581975) (lf 9371927876426256826426) (lf 34638307581975) (lf 34638307581975)) (node (lf 8389369941) (lf 8560235084195285319694) (lf 8389369941) (lf 8389369941)) (lf 3309863)) (node (node (lf 963857191877664902) (lf 6862945487022662680606) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12819325103) (lf 141300800765960) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642313) (lf 945840592062660634) (lf 66528037642313) (lf 66528037642313)) (lf 3178861)) (node (node (lf 8191210140627843104918) (lf 8855211866882985787432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 181425459003467) (lf 1157555956185153558) (lf 181425459003467) (lf 181425459003467)) (lf 9372026984762097385646) (lf 8043564121643404345360)) (node (node (lf 19998916652) (lf 9150548925446248644652) (lf 19998916652) (lf 19998916652)) (node (lf 14832804051) (lf 1157554862176436328) (lf 14832804051) (lf 14832804051)) (lf 17114718399) (lf 6715398552731947221016))) (node (node (node (lf 113809185431687) (lf 6862945485923151052828) (lf 113809185431687) (lf 113809185431687)) (node (lf 8120639513) (lf 9150666036628746534988) (lf 8120639513) (lf 8120639513)) (node (lf 8523604059) (lf 693635714394570772) (lf 8523604059) (lf 8523604059)) (lf 3424565)) (node (node (lf 50031738724379) (lf 7600842271570151194654) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564857) (lf 1157515273717448718) (lf 1564857) (lf 1564857)) (node (lf 1117024664621220008) (lf 8560235096289913225252) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3375481)) (node (node (lf 1315079681179164676) (lf 7379517376979811090472) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1810637) (lf 141297579900954) (lf 1810637) (lf 1810637)) (lf 16980582613) (lf 9298275985030361579536)) (node (node (lf 7449468943) (lf 7600959373956556062766) (lf 7449468943) (lf 7449468943)) (node (lf 122609976631495) (lf 891794094777597960) (lf 122609976631495) (lf 122609976631495)) (lf 3252619) (lf 6863008534118911098904)))) (node (node (node (node (lf 11208351879) (lf 8855337958876459368472) (lf 11208351879) (lf 11208351879)) (node (lf 11879702697) (lf 9372062977818008420398) (lf 11879702697) (lf 11879702697)) (node (lf 14564368585) (lf 1044943972181000200) (lf 14564368585) (lf 14564368585)) (lf 3440913)) (node (node (lf 1220629) (lf 9371765730346996776988) (lf 1220629) (lf 1220629)) (node (lf 4094124077) (lf 9150666042126304673878) (lf 4094124077) (lf 4094124077)) (node (lf 1056861) (lf 7748371183765775745046) (lf 1056861) (lf 1056861)) (lf 3162443)) (node (node (lf 33537051025429) (lf 8855274911780210950174) (lf 33537051025429) (lf 33537051025429)) (node (lf 1736908) (lf 738678859507204116) (lf 1736908) (lf 1736908)) (node (lf 1135037413930401964) (lf 8707809067571555745862) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3539327)) (node (node (lf 127005875364007) (lf 8855364989270316662824) (lf 127005875364007) (lf 127005875364007)) (node (lf 7583965263) (lf 1157554857747251238) (lf 7583965263) (lf 7583965263)) (lf 2039929) (lf 7822131139562495524888))) (node (node (node (lf 1171595) (lf 9150548914451132366872) (lf 1171595) (lf 1171595)) (node (lf 12416622757) (lf 8855401025763917086774) (lf 12416622757) (lf 12416622757)) (node (lf 14967070931) (lf 7748308128972945932302) (lf 14967070931) (lf 14967070931)) (lf 3473693)) (node (node (lf 47832447000599) (lf 8043744272225569259548) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564735) (lf 141296773742600) (lf 1564735) (lf 1564735)) (node (lf 1712289) (lf 7305649328194964455450) (lf 1712289) (lf 1712289)) (lf 3539285)) (node (node (lf 34636696870927) (lf 8855401012569777553438) (lf 34636696870927) (lf 34636696870927)) (node (lf 57729259986953) (lf 747686058896179222) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203907735727) (lf 1071984262582747240) (lf 140203907735727) (lf 140203907735727)) (lf 8043492064049366286352)) (node (node (lf 101716168335525) (lf 7896026213243641315372) (lf 101716168335525) (lf 101716168335525)) (node (lf 6107619411) (lf 1157540566511796298) (lf 6107619411) (lf 6107619411)) (lf 139653681987770) (lf 7895963151853741735960))) (node (node (node (lf 112160656195722) (lf 7526983236581629083676) (lf 112160656195722) (lf 112160656195722)) (node (lf 11437512784544570728470) (lf 7896161336625625464904) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 8389369885) (lf 1062927585304739854) (lf 8389369885) (lf 8389369885)) (lf 3195179)) (node (node (lf 13745439023113) (lf 7895963155152276619294) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292319) (lf 141303082745864) (lf 12819292319) (lf 12819292319)) (node (lf 1621361844068098120) (lf 7305658340891777351716) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3211631)) (node (node (lf 270367) (lf 7895990182247599030312) (lf 270367) (lf 270367)) (node (lf 1053955576194228362) (lf 1157515274522755098) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 62129856946225) (lf 9371765723749927010320)) (node (node (lf 7315234853) (lf 9298140892434703007788) (lf 7315234853) (lf 7315234853)) (node (lf 1810645) (lf 141302814392424) (lf 1810645) (lf 1810645)) (lf 1056893) (lf 7600842268271616311320))) (node (node (node (lf 96217938911367) (lf 8043537106642709839900) (lf 96217938911367) (lf 96217938911367)) (node (lf 16711622839) (lf 9372081008709192351820) (lf 16711622839) (lf 16711622839)) (node (lf 6376054815) (lf 7748371182666264117268) (lf 6376054815) (lf 6376054815)) (lf 3473723)) (node (node (lf 1270064576834273307) (lf 9150368773764572102686) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1548473) (lf 1157533965415399438) (lf 1548473) (lf 1548473)) (node (lf 1958123) (lf 1044925281423130660) (lf 1958123) (lf 1958123)) (lf 3473785)) (node (node (lf 11544101029) (lf 8855256902879259574312) (lf 11544101029) (lf 11544101029)) (node (lf 43435743043599) (lf 909817295487451172) (lf 43435743043599) (lf 43435743043599)) (lf 16913465556) (lf 6420169582758764707864)) (node (node (lf 131404458746023) (lf 8855337970971087274030) (lf 131404458746023) (lf 131404458746023)) (node (lf 8191327264458147414166) (lf 1071938082556772360) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3318163) (lf 7822239225953552613400)))) (node (node (node (node (lf 13356032135) (lf 7600977376260437671960) (lf 13356032135) (lf 13356032135)) (node (lf 16174686377) (lf 9372026952319524274228) (lf 16174686377) (lf 16174686377)) (node (lf 14564270233) (lf 111058593857544) (lf 14564270233) (lf 14564270233)) (lf 3211543)) (node (node (lf 46732801155093) (lf 8043618171436002656284) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074909) (lf 9150666044325327929434) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 7748380190965030502422) (lf 1827037) (lf 1827037)) (lf 3293515)) (node (node (lf 10478164998020239958042) (lf 7527172388865490616350) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 179226167328839) (lf 891801246838079508) (lf 179226167328839) (lf 179226167328839)) (node (lf 69826572574767) (lf 1062958371630317638) (lf 69826572574767) (lf 69826572574767)) (lf 7895891089861657165840)) (node (node (lf 1035923583082487942) (lf 9150548923247225389096) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7583965257) (lf 141298385207334) (lf 7583965257) (lf 7583965257)) (lf 16712016089) (lf 9150296712871999160344))) (node (node (node (lf 13624270987) (lf 9150666008041444212760) (lf 13624270987) (lf 13624270987)) (node (lf 1548469) (lf 9372026953419035902006) (lf 1548469) (lf 1548469)) (node (lf 14698569883) (lf 7748371179367729233934) (lf 14698569883) (lf 14698569883)) (lf 3178789)) (node (node (lf 1252047979033067543) (lf 9150566931048665137180) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341883) (lf 141297310679048) (lf 8523341883) (lf 8523341883)) (node (lf 16040927463) (lf 747682208457998362) (lf 16040927463) (lf 16040927463)) (lf 3375457)) (node (node (lf 52228882882575) (lf 9150566932148176764958) (lf 52228882882575) (lf 52228882882575)) (node (lf 15638012103) (lf 909815645481811990) (lf 15638012103) (lf 15638012103)) (lf 140203773452495) (lf 7895963147455695224848)) (node (node (lf 828759099802173604) (lf 8043699245025388494892) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14363033811) (lf 1157555959674814538) (lf 14363033811) (lf 14363033811)) (lf 14020102025498287898684) (lf 9297915701458217795608))) (node (node (node (lf 1171471) (lf 8043492070646436053020) (lf 1171471) (lf 1171471)) (node (lf 855785096552431766) (lf 9371909869724328706120) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832853149) (lf 6051225691885624573972) (lf 14832853149) (lf 14832853149)) (lf 3326251)) (node (node (lf 84628054252200188107194376) (lf 7379472335485979164702) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325151) (lf 17247944712) (lf 17114325151) (lf 17114325151)) (node (lf 128108608430249) (lf 7453376408669798318116) (lf 128108608430249) (lf 128108608430249)) (lf 3342703)) (node (node (lf 1319071) (lf 6715425583125804515368) (lf 1319071) (lf 1319071)) (node (lf 59928820162635) (lf 945844442769276954) (lf 59928820162635) (lf 59928820162635)) (lf 132507192107241) (lf 8043699229632225706000)) (node (node (lf 12684992677) (lf 9372080991117006307372) (lf 12684992677) (lf 12684992677)) (node (lf 48934106488855) (lf 141303217045614) (lf 48934106488855) (lf 48934106488855)) (lf 2105597) (lf 8855220865286147522584))) (node (node (node (lf 7600770206283894702214) (lf 8043555121041219354652) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416524441) (lf 9298122896727891165262) (lf 12416524441) (lf 12416524441)) (node (lf 14967070935) (lf 7748380189865518874644) (lf 14967070935) (lf 14967070935)) (lf 3408193)) (node (node (lf 120407194837147) (lf 7379517371482252951582) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515697) (lf 1157540562485264398) (lf 1515697) (lf 1515697)) (node (lf 68727060930637) (lf 7748542329347709157414) (lf 68727060930637) (lf 68727060930637)) (lf 3219847)) (node (node (lf 30239724216359) (lf 7896044225443127574568) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929432590) (lf 1157552658589745188) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16913170612) (lf 7600761203478323494936)) (node (node (lf 1071961176731410574) (lf 8855364992568851546158) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5973401685) (lf 945838390622994440) (lf 5973401685) (lf 5973401685)) (lf 3449251) (lf 9150404799263056248856)))) (node (node (node (node (lf 40133315338245) (lf 8043708241229526974488) (lf 40133315338245) (lf 40133315338245)) (node (lf 12483739828) (lf 9150485880549023481910) (lf 12483739828) (lf 12483739828)) (node (lf 51133398278171) (lf 1062977062656868360) (lf 51133398278171) (lf 51133398278171)) (lf 3424537)) (node (node (lf 98966516727957) (lf 9371783744745506291740) (lf 98966516727957) (lf 98966516727957)) (node (lf 8389107741) (lf 9372063014101892137072) (lf 8389107741) (lf 8389107741)) (node (lf 1826977) (lf 891795197510860822) (lf 1826977) (lf 1826977)) (lf 3457357)) (node (node (lf 14832345243) (lf 8043681222930297585694) (lf 14832345243) (lf 14832345243)) (node (lf 127008023060679) (lf 1157540562887917588) (lf 127008023060679) (lf 127008023060679)) (node (lf 1648386740367253550) (lf 1044946172144058442) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 6641530507245635469328)) (node (node (lf 26940786663461) (lf 9298275998224501112872) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448521) (lf 1157540566243360838) (lf 14027448521) (lf 14027448521)) (lf 16980467899) (lf 6420223625954293252120))) (node (node (node (lf 13758505099) (lf 9372080980121890029592) (lf 13758505099) (lf 13758505099)) (node (lf 12148056213) (lf 8043735281518988918842) (lf 12148056213) (lf 12148056213)) (node (lf 6241869901) (lf 747675611388231694) (lf 6241869901) (lf 6241869901)) (lf 3162407)) (node (node (lf 118207768879239) (lf 9372080982320913285148) (lf 118207768879239) (lf 118207768879239)) (node (lf 4228243487) (lf 141298384551944) (lf 4228243487) (lf 4228243487)) (node (lf 16040911015) (lf 909811795043631130) (lf 16040911015) (lf 16040911015)) (lf 3490145)) (node (node (lf 86441664369572614550765582) (lf 9298239963929923944478) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1044953874766045382) (lf 1157552657650221078) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 9372026984762366017742) (lf 8043555114444149587984)) (node (node (lf 1044936280432255140) (lf 8855364991469339918380) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 12544200349672429731860) (lf 1157554860700041298) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 14093889002893308837950) (lf 7600833261072361553944))) (node (node (node (lf 43433863667727) (lf 9371657643955939688476) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639543) (lf 9372081006510169096264) (lf 8120639543) (lf 8120639543)) (node (lf 16980353181) (lf 7748326146669990330388) (lf 16980353181) (lf 16980353181)) (lf 3506477)) (node (node (lf 972878685320454292) (lf 6641611579735509680158) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 499761) (lf 1157507577135939598) (lf 499761) (lf 499761)) (node (lf 136904835670185) (lf 7748542328248197529636) (lf 136904835670185) (lf 136904835670185)) (lf 3457393)) (node (node (lf 1351717) (lf 7896017203845363302440) (lf 1351717) (lf 1351717)) (node (lf 14027432139) (lf 1157554856941944858) (lf 14027432139) (lf 14027432139)) (lf 9445818464107209818288) (lf 8855364976076177129488)) (node (node (lf 1433647) (lf 9150404811357684154414) (lf 1433647) (lf 1433647)) (node (lf 65426781003799) (lf 1062927584632881160) (lf 65426781003799) (lf 65426781003799)) (lf 3187075) (lf 6715425574329711493144))) (node (node (node (lf 26939175854089) (lf 7600842270470639566876) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094124059) (lf 9372026966613175435342) (lf 4094124059) (lf 4094124059)) (node (lf 14967038159) (lf 8560199058696801173524) (lf 14967038159) (lf 14967038159)) (lf 3522881)) (node (node (lf 102815008776331) (lf 8855256897381701435422) (lf 102815008776331) (lf 102815008776331)) (node (lf 2105521) (lf 1071945231530573838) (lf 2105521) (lf 2105521)) (node (lf 1639378441600868428) (lf 945847189132427302) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3441021)) (node (node (lf 161631833489447) (lf 7822320299542938452008) (lf 161631833489447) (lf 161631833489447)) (node (lf 131405532717199) (lf 141298250989604) (lf 131405532717199) (lf 131405532717199)) (lf 8121147447) (lf 6346391613663047041048)) (node (node (lf 3288719405) (lf 7896161322331974303790) (lf 3288719405) (lf 3288719405)) (node (lf 5973385241) (lf 909817289648668680) (lf 5973385241) (lf 5973385241)) (lf 3383707) (lf 7600896311467144855576))))))
set_option maxRecDepth 524288 in
private def p22332 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x240f38ddb1bc20ee41e58c711bbe31a26f0ccd31bbe33aa58fc129021a039c1a1805d1ba2006c03e8b1f1bb7090405986170bc6193c3488ddb00aa0d541a24c858472027a58fc05701c204a408682430836039c1a1805d1ba2109c6ee80030152006c00e807d000e088458f823900aa0d540ef81e7068a1a442f18617016a0f4c1dd8c77190a377e25f819a9bbb01f4026804f1acb072c1aa83451aca071a58fc2250442371c58f4dd18686077c07382430252001c0048dd1000600cc6e68b1b19a237260f38ce318eb13bc25f84b4963708bc302c17302de09a411a823918ea2c6c58c82531b9108be1128221054208e41178c7516362c6430281929b9b006c0038009039637341184ddb8396071a6e8c34301ce090c0868129003601f4004804d009e072c6e88dcd1bb3089415181df06c60da466881dd03ce084c6718195897e06526e8c10d00fa01340e5804f01ce04a400d80071b96373612080b30c2e178c32781c687af0d8c00283d71b7b09a411c8c7516362c64129830287af0d8c111817107ae061c135809f014e2e146de4dcb86c6372a1ebc36318ea2c6c58c8171050e06bc181434381ce04a400d8dd107ae109c6e6800301ce106c121810d02520384054801b00fa015c00482250442371c1a1805506aa375c0e48dc50c9e0dac1b8836f0bc6185c05a83d30776334c6758cd9097e0caa6ebc23b044137260d683028c0b06b46e44343803e006c00e81cb008a375c1a180630c0a178c32781c29baf232c3c5891704e203760ad841701b92c7e1178b1f02d60ee41dd877d080e37560ad80dc87af039c09483d71ba7006c6e8c2410166185c2f1864f03912dc60e581c287af373401980030886039c121812901c202a400d808102aa015c0038009044a08841188dcf19a22dc40e4864f0bc6181430b8063016a0dac23283d307ae335c260832a9b9f0a8411c822f16362c6406c828702860c0c0b7820f0f0108c611282210542372c6688b7316de31b414382310606083410981929b9b110c0738243021a04a400d808102aa01f40038009009a072c0e1864f0bc6181430b8063016a02cc12083d308ca0dac20d80051b9e3734213836f077608941108b1f19a6005c66c4b1f8546074c11c822f163a2c7c6e44dcf89e60d4a6e6cdcd1b9708946e582209b9b33445b8801707ae335a6e5c2a303a608e41178b1b1632372614383029b8f055c16481429b8b018c1a28dc38c0a1bdc3484dc19b721a126dfc4bd096935c614f8d709b7b104c06e4dbb80c6190c6dcc6e50c0d36de112822305a210a6134825687b310a41a4827d0d22178c30b80b3048208921eac3d907aa12526dac019000936ce384866a9b6313bc25a4da9848236a26d7c5cd08e2170a6d5c5cd0b8535c62e7844f05c6046433b86f58dfa18aa363c5d30aa60b8c36f86e10cf510a607886250bd61a541a443d787ba0f5c21484950d621c2435b46a38e121a8a32ec6f50d8d090e121801d0c8b07842efcd710c9e0712121c01d003604a40f08645048e090c086807f02aa01f4003800903960a6c6d581190c5618bc2fa85f90cee197417181d10b9e174c02a835509fe1b1c2ef863f02f936b62ef86c709fd36ae094801b003a07843228241088605f432085e30c4603c46d4c27d0449123e33286670bea17dc33b862d05c6123c08c464582f202cc322861b8da6186a6d3c5db0bae1754542851714f9369635a86869aef35dc1a44da39b3a07222f2c5e5000136160f081c89aa718dc31f49a59b0a12744d284ef0bae17542d384a31aa536861e98d9f87920eda6c3c5db0bb2361a2f9c5f30cad36164d284ef1b09367632a85ef800217b62f785ec9b370d246b281c89b33356c1894d978be619226cac649062e364e2f986889b231bdc3024d8f8bb6176427084e3065a0674189817d0d0e1ad43234d8d865e2b5a6c5c5db0bb2132c2668a349b0f132c2668a8e8d271b9434949a58bae17544d28d870b4d194632881650bce18ea6c4c363061d36162ec85d7094636126c3c9a50bae128c24e8d51087217646c2c30105ea15c46b4823d024a176c2eb82ff05ea00cc1b1850903ba014a6c1c1691b0318dc3264d7f83c607126bec1e9030135ee5eb836d175518de37a86369af30d1c6bbc0010d2635d637285e49ae735a40ee4d719a7205f26b7c58d141d35b62c28a829ad700bc6aa4d698bb2175c11d85709acf358c1a44d658caa358e35a86969aab0044002417b8bc619040bd49a58bae175427989a51aaa16aa6b0c5e30c82355e6ab82249abf0db46aec349062e356e6a186909ab3072c0e24d57848206026aac4a3093a354e21c8d518bb2175c6a4c3c90add269627589a49a8f092c0bf4b25801a00124d2c27d0bb2351c2eb8571047608f44d285e70ca235245924d4f834635360b38d4b800218dc37a85dc9a9334cc0e381cf16f92c966998bd0934b0bd417f81dd0bca26945bc8b23001600024d5c02f0009269631d85d70bb215c4113856f134a2dfc6a48b28934b18ec0ba82ed05fe07cc2b289ab039e05a44d2800b03c62c924d5c3c916e926962ec85d5135626b42c189a49a93073c00581689a8f175c2ec8d45843615c26a1c6f70d05350637286509a7f2d8c5db842717812a6627d84fd153134f60c08d3b8c9e34e637b86409a6f0db418b4d3583c62d1a699c1e30391) (ReplayFast.packedGroup 6 0x6143c2879b037a131426e84df0f2a1e5c28a825f0d8d117e004800702aa020403f801d0036007c0708129032221340a1876b01660484021800501da1dfc04e878f0f1202a402b82e1051e1e1c07582cb058e188c3cd83430bc6017430b878d016a0c741e1c46d077e11e43c9843d07590efe1d1812386c60e1a076c09d0af102ce09082e50252006c004800702aa020403f801d003e03840c8884d02861dac0ac87830166049421d845708b6117422f879301da1e3a059c009000e0554040807f003a006c00f80e10252064442681430f1202a409087831bf20d0c02e878d05da0ba43b5877d01661dfc0918de70f29048e26e8173037d03b63c587991bfe173c2da86ff0e0217dc2fc86ab0d3e0f0c213835a816704a400d81430012001c0aa808100fe007400f80e1032221346f9878f0f1202a40908df9068601743c6839f05da1dac0ac812300961e2c2228dff1c0209f4701879b05b2173412080b30c2e178c31180ed08ce0eb43c8840908fe12c21d6c3f7075a12541df8e058d721aa637e86a89c070e7c17682af05a212143c284b11ba610542e887969c030abc3c380eb058a0b2c31187850f36178c12d85cd0c2e0b8c05a867d07ee11b435fc5fb0d7e12526fcc2c71bf21e1a6ffc44502420abc0a18009000e0554040807f003a006c00f80e10252064442682e1051a1e1c07582c50596188c3c2879b0bc6185c05a83f708da16346fec4950d6e17fc38385be9be704841768129003600240038155010201fc00e801f01c2064442681430ed605643c4877d0152015c22d840f008200146f9827d1bf20d0c02e878d073e378c25881871bf7121416c4df9855e0b3416a87850f3637de2e68dd29be700240038155010201fc00e801b003e03840948191109a050c3c4840f02421df405480570f0e03ac16282cb058e188c3c2879b0686178c02e86170f1a02d41cf831d1bc6163419f81b1079633741ee8cec824304a400d8009000e0554040807f003a007c0708191109a050c3b5815902420aa46f9812508b6117422f85790f161e643bf8df5853a1a826f9c23d024137be22284fb0cbd378e18e80188cb7175c2ec85db0f321e5c3ca8447053a0ff427c83c503a21aac376865a8af3012c18741218012001c0aa808100fe007400d801f01c204a40c8884d02861e243be876b0f06378c0908def05160bc415582ad0efe1e64350878b060a05cc2bc81be9bdf0564092830308ba117c109878b0f321dfc14c86a0824304a400d8009000e0554040807f003a007c0708191109a050c3b581211bdd15e626f85789be30fd42048415081e1e443cb878f04c6111c1f046a1889613f432fc1d106ba197c36086a09bdf055403f801b0252064400480070102007400f80e1109a050c3c18de30ed605643c4877d01520c0c1098217041e1dfc3ca834300ba1e346f3cdef02b2048c6f34def8ba60a54230848508fe1e6c3c882c10a2e37bc05986170bc6188c0e080ea9bdf096c2c68ded85c636ac6f5c6751bd31c243834de7873e12c420780a49bcb0d2c21c4de3800e00242e585d50bae17643cd87990f2e0a64131822d0cca17d433b82e3056e0af407580b30c46378637b86169bbb172c2ea85d70bb21e6c3cc87970582194e14c82631b99050e004800702aa020403f801d0036007c070812903222134054805702ae050c0a282cf05a60b5c32982af05ca125c2438777024a373c6e885cd1ba6235c6ee879f00ba1eaa6efc7cb00ba201a6eec2e9047e338c0db4ddb8b0616344174dd99b6a010c1874dd3851a096c6e64dd18fba01744134dcf8f8e01743f64db5800a245c491c1bd002e0cfa48bc1b1066e36d246bc7c500ba1f8a3bbc76f00ba1dda426c0a900ae056c06c8dd507ea12642548413082e106420681451192247448d8921109a174404c88f304c607941f08445088e245c49182ad06060abc02588d7052a373611682e30cca1bf433b43e18ba20f1435485f50d721ba424a83e10b210796109820f11ae0d0c14a822d0cca17d433b81e505c5372e20a85989b93130425a4dbd89d6143a671c28704a608925b8c4eb0a19123e14b848e963f0da40ee4b1b82b637542548302962b08b43168b138dda199a247c2b10453123c11447b7854e084c181469582ae050a329c2eb00ae051416482d30932121c6ea86258ffe01743e446058c620b8c2fd867c8bd72c4c58a830287b31edc06e898687af13bc6df434391ca03743c041d387920ee20c8c19106860434094801b03a601741ec41d3803601f40e982410166185c2f1864f0d22356412141d380fa089413e80f10c4a17ac329869503a6090e02a822f86aa0d1a0e9c27d16e10646121800903a606440198cd11b9200240e981910066001c6368343025208bc6e9827d046308f4111422f844a09f407886250bd6194c0e4419183a60d0c121810d00fa013402781cb0252006c0048363000a334411781c51bb2079c0c88db119c508be32786530bc617ac30b8625016636a407841d38486043409480e100ae0f5c00180330462001c0ef822f1636075c0e98b1f1b9908c6054801b000e08c40b986051b9e0892118c0070012075c0e982311ba62c7e13e8dbd04450f5e054807d000e013402781d703a60f5c6e543439ba2109c1a1805d01ce106c121810d025237740018b1f00ba077c00d807d000e)) (q (ReplayFast.packedGroup 6 0x3de06d81570152007c00d801d00ae03fc16782d3077e03dc3d3879f00ba1eac243839f028a03cc41e80050716065400c40f7877e03fc16b82d3059e0b2417682e9055e036c0ab80a9003e006c03f808102aa015c00380090282121c0a280f301ee0b9440a87cb0fd2117c40685cd08ce047c24b84b107ea126c408858304be16fc38385ff0dce164224dc41108162024075880a892f119c2e683a1073a203c4028517087e170438385ff0d361b641ae855309f613143de848f82d606fa172c39f107a0e1c1c584f1000a0d446f1818b0a8213741b0856282830efc07f82d705a60b3c16482ed05d20b9406d8157016602a400f801b00fe055402b80070012373c6ef8dd10c4a17341e188d7091e125c24c849b09060504092846d1bb6027430bcdd91965123e00d80db01fe0b4c004800702aa01fc1648625059e373c16b8dd10b9a0f0c46b801f1bbe0efc1768157024e02a403e8057028a03cc2478409082a103c6ed886506aa046c0258617066a362463e8c8303820dbc6e2448f9ba2373c03e846d091e21841d1858310cb046c639816b00a1123e08f84b0877f03fc16482af01b602cc00d801d02aa001c1df876d10d61e921dfc0ff05920abc06d8157016602a400f801b00fe055402b8007091e1ff44328487077e0512432c2d705a60b3c16482e9055e21923fec7750ffa21ae14881130cd718a42ff866b05010efe03e8031107a0efa432c1551b9e377c6e886250eee173414881130c5617d433b82e304be218426f823b037d2186411805d0fb1123e07f82d705a60b3c16480db003e006c03f815500ae001c004848f08be121c430445f88be2052430c0a902ae05140188860877f0efc0274863866a0e1a430c39f00fa0424420883d070d21061a5804e907b0c7400247bf870e0e2c27885408d8f0e7c19f831b033606f2247c1551b9e18943bb88d704b6123a07fc0db02ae02a400f801b003a02040aa807d00ae001c34a814b093a11f42418487091203fc07980f504460aa418186c70f4e1ee43d887af0f561734075805d0f5a1e7c385c20d08b91b1e054822504ae061c00240ff8152015c0ab814b0912120c23e846101b602cc00d801d0102055400380ff0d8e1db43dc87b10f5e173422180eb022a1eb431585f50d7212541fd856b0f691b1e05480ff00fa015c34a8157029612743db86228cbf0f741b7881c8c4700c402646178f7601743df40ff81b602cc00d801d0102001c07f46058b9a174441e43d58bfa1b0a07fc0a900ae055c0a58489090611f4230815501fe1e843b687b90f621ebc14b81130b9a110c1d6c6290c5617fc2fa86b10d720f5421540ff80ae055c0a5847d093a1a5403e80ff0759117e2e6845e88db137c2cc445f8fd21f841e187fc875b00c408440ff82ae03fc026821305460c0a06dc1570152007403f808102aa015c0038009036a096417382f704e609dc136827b0d2a052c2308499093611f424184870912036c30283ad01ea026c22f846d078625b44b580eb12d111b64bb897901d625d222fc96112ba03ac4af43ad803a1814059801f00fe055402b800700120eb430b845f12b221a414b846d0225185e00181f103ee12fc0cc46058b9a17444d0445f8166007403f808102aa015c0038009075a117c236811310da218c43288710b870fec090446d800e0024315862d0bea17dc33b866705c608b44b282bd12ad117e16d845f10e621b44328871000a160c1fd81f103ee005c289833f0b861314385859308c717dc375445f852e25844b1895f08860fec21dc115082f125431586fd0d710eb60aa83ad082e0a5c58a8112882f21ac02e8860875b252402e895a836b02a46ea8413082e0c32075c43d01d506463028112828710ec22b845b0f261e3c075c463075902ce0aa808100fe007400d801f02520644059805701520384173869502861df413c87970012001c138878304d61e142e883c301d6188c2f18617016a0fec12c81b502411176182805087870ac46e941b582aa020403f801d0036007c09481910166015c05480e105ce1a540a1877d04f21e5c13887830f121dac12c8007052a0a343bf80eb0096188c3c585e30082185c05a83fb036a1e3c22283e0836b0bdc1738057081e0014124878100ba1e341cf831d1bc606d419f4249830a07c20a1c2f904b202a4003800904e609dc136827b1082232446288c311a6105c06d809b119a0ff40908295051a2304075804b0c46232c2f184450c2e0f8405a41218ba208b433285f50cee1ba417182490b2102ce0c8812901c2007c00d801d00fe02040aa8007001221340a1876b02b2048417280b3024a0b8622d80ed88ba0c3a059c0b302420bb41748129003600240038155010201fc00e801f01c2064442681430ed61e243be809d0f1e03b43bf83c30f160b842228def0f2a0e9c26e856309ea197a170c3c30012006c00f800702aa020403f801d01c204a40c8884d02861dac09080b301da02743c7878b088a1dfc170828f053a1e1c07587990596188c3cd85e30c2e02d423683ad0b421e4a1e1c129003600240038155010201fc00e801f01c2064442681430ed61df409080b301da1dfc04e878f0f1202a402b8043000a117c363878d063a378c0c283430382001c3c380eb0596188c3cd85e30b9a185c1e180b48d8f0ba4157878902aa01741a182cd05aa) (q (ReplayFast.packedGroup 6 0x564054815501b2375406e809901360fd424c84a10832103408a805901ee083c11182a5058e2c6a07bc15501ee27a44f589d913e2098c2e883e101d611144f689e50696046c08ec3b7087104560548dd5081a10640ac80d90136026406e810d123a246c42688f31242047413185d103ca03ac58d891f055e03f4483828d1b9903fe06d80b3003e006c00e807f02aa001c07f8259022a06443d388c910d209cc13d813512b208a44c2419184b209c413b82790fc21e243ba82471021045607f825901b602cc054801b003a01fc0aa8007022a06bc3be876d00b204d402d879f0f5609b40c882970f4209a40da426d873e0bec17b85cd0ba2174c3dc87b50f6614f410ec4d90ac106be139826d0441045607f825901b602cc00d807f000e0024138826b04ee09e408a821d057201f402b80310c46013c17b82ef05ce07c40d78b1e85730554172841300b20ae43b5878304521e5a209c7810ede1f143ec8247826a08a614b85d10321087613b826b04e20bdc173825902aa015c62b81af18b207c40f082e50ede1f1412382970451045607f827704e2027a07fc0db016602a400f801b003a02040aa800701fe04543d388c910d2375409b83f5082610644bf89850892174421d411581fe036c05980a90036007403e805701ba1df402c805b0f3e045410e43bf858e0c0a10ec009000e02a406e877d0f5608741cf8031009e0efc17582ed058e0b3408387a308f2114c05884b108121eba1dfc623041a07dc29d83be843b02a45848c57161a05c40b7820d054e0c0c16681b58f4602c43d78409023f11fc18c83f2822b02a406e821c81ff036c00f801b00ae06d408f80ff0f1201643e5820f0062001408182c7049103fe08f80db01fe00c408a42d388f212c2082c10505a507be109848681ff07bc07f811f00fa001c00484890426188a244c4870c450e061cf847907020cd4258834b081e0c3a243c16b054e0d9a0f7c11f036a07ba22fc47709610efe29a84b4850b083c1428005030a06da0f7c07d014200c4182804e832b11e41cf82ed05d6114c1a584b107120e1c19d81ef0379044e2ed8562820b017402d834281ff06d408f80db0166006c03f8007022603fc018807d00ae041408182cb032a0e7c41e847910820e1a0cac1950b9a3742089c1b5023e036c05980a9003601f402b80070012044c018820f013e040c02682a3050a0d9a089c03102250e062288453061d044e089810486cf2c4458783028227015c03e804f022608ae1d1883d08f20d2c1c3411382aa1ddc46b8297022618b42fb866704550b6616a82c7059a117a169c78d00b21f3a0cac2af02aa1ddc46b8195052e044c20a862b10c217d413181d78cee0b8a08fc1b501b602cc00f801b02aa001c08f82af03ae1e2402c87cb058e1ff20ebc0b3000e0b4c0eb80090476315a16bc2c7059a0892169c1b504390a1648b8005030a06f210ec3d10141075e08f82e905da0bac0da80b30152015c0038009013e315c0b981cb03b2075c1cf821d061e36241b38045066a12646da421d873e02cc0038c630012315c17480a9003e015c2078db5006608740ef81c50c9e178c34186cf05a60cdc14281bd03de0e22169c36b0626316a142c36b066e0e046308c65048b152c290421d80ae001c059840f01520e7c0048c5705d236d40018033043a036c00f8245058a088a122c36b000e0ba416c86c704fa0cdc0e38c5b046b195c6c98312843b0e7c174848505aa0b441c383370d8d075e0598007001206d404f8c57023e0ba40b980a90036015c0eb830f1b120e8c02282d71b69075e003807f003606d408f80b3013e2c2c2078195058e0b3410e41ad81621fb20cac2ed055e05543bb88d7052e044c31585f50cee0b8c131846d10c1047e0da80db0166007c00d807f02aa015c0038009023e1e243ba8059026a04dc02d87cb100e083c0d681d70f7a05ac5a7819483af083c14d81130c5218ac2ff85f50e0e19dc0f881f70306144c29e87e9102a17346d5824505c506b604f8b0918ae2c3418181d702e5047e0da80db0166007c00d801d00fa001c004811f05a60dac1428b0918ae2c343db804d00aa00cc1aa8c5d068a1a442f18641046a0c0c0d68c59075b07840be4335873e218c25842e58f0a01643e342d3823e02a41428b0918ae2c34169823506050b4e10781ad18b2078416942d798ba102419a83b718b6197c62f42d38686016c3e7428580fa02841698b4f02d60a12169c07d032a0a161828054832b05ac5a687b6823f027c5848c57161a05cc10981d706050456142810281ff0b1c018810281ef03dc02e805b11c903de48c805913cd03ce0db81bf0976066a06dc0b30152007c00d801d00fe02040aa8057000e00240ab80db01ee096417386950296118423e8483090e122407f80f501e604543d387b90f621ebc3d285cd056e047c13782690f6a1e842c08145851a16fc0a0cdeb05c5047e3dc85cd0f5e03ac3d682b70f4616341e185bf0f421c1c13a85ff0f6a1adc1fd8305092a10fc3d4411585ee0b9c02b827104d609e4302811f02aa235c6e783c30c4903fe054805702ae0b9c0a58489090611f4230815501fe1db43dc87b10f5e173422183ad022903fe054805702ae0b9c0a58489090e1a5412c827104d603fc01882f705ce047e124800481ff05546e8877711ae373c14b82bd0451) (ReplayFast.packedGroup 6 0x41404e81e5101104162ed880f0bae204c1768b0d03de00c43de805109f20da459140f98552083c0ac830305aa0b3440a87e90162202c23f80f91022160c082880907fa091c4068121073a0c22082c15908b612c41ce830a81f315ac18640b5841e05643f082d9016a0c0c2e585d70bb2204c3298810816b0a9411140198012001c040807f003a006c00f80db01fe03dc0ac80b30152055403e8057016a0aa407c8135026e016c08a83f5093212842548409082a103c00c820f02860c0c16a82cd036a047c3f888331bb6091c41581950209047e16a82cd0c0a083c05480b104521fec3fb81950b0204160c880fb10c9006602c80a902aa015c08287d30fb21f4405885d105ca03ac00c87d4822b016c09b81350152055403e8057022a05142e585d70bb206b40e8811f1046209440d81e587fa07920e8c2ed041e02a413c85d90baa07443f888331bb609da0e8c5d90baa12b405480b10ff61fdc2c0861702362ca20dac7ef016220a20d6c2ed013a06b45864145841e0aa40ac80a906060b54166846d0c0a074408f88270fda208c2c1825f036a206c1fe8247103e115c23b84b107460e9c40b8821088a125435b86b90d7617fc2fa85f70e0e1a743758dab028a0d720e8c2a902b2083c18182d5058e0b34236860502860e7c09081d104521fc44178833105220ac1fe8ddb048d08a605887ef01d61fca0e8c2a902b2116c04e81250062042a08ac13700b202a40aa8057020a047c3e980b105ca07443e883f7022a172c2eb87db03cb111c24a8e05078904561cf81210faa03ac2e785d10fb615a43ec40f982aa01f402b80f9022a12642508409082a103c3c887970f1e174407587930452064608e8033050904560c8878503ca1e3408f8791022a1e5c2c282770f0a1e443cb85850ba20e7c090879301d606d43c741e583221e1410781e50b9617542eb85d90bb61e6c3cc87970f2a11c415e825f0b0614546d587070bfe19d436c82e30aa60a74262848f0efd07960c88785041e0aa40ac8303055e0b543cd8471045611b43cb8583036a1e3c1fe81e5048e1e4c22b845e848f173421e8dfc84570aa40ac820f06060b543cd85cd055e06443c287910b1a11b43cb83fb036a1e3c075879303ca185c114c0fb0509079623885cd07460e9c3c58795088a145424a8dab1bd21ada0dac2a902b2116c04e812500620c1443240f982aa01f402b810501f212642508409082a103c3c887970f1e17440758793036a006600c80fb069a04720dac7970f221e142c281b501f608ac43241b5823a00cc1a5805102d632ca07cc39f023e1e4407c81b50f2e17440e8878f01d61e4c090865b0af21dfa0e8c2a902b2116c04e81250062006641e8005030e00620dac39f0bb215ac09085690f1e1e4c3cc85cf01d503e608f87910f0a04543cb858504ee1e1408f8791022a1e5c2c285d1073e0aa40ac81210f2603ac3c7845b013a03e409281ad83de0506018845c8243056413940f9873e056422d809d096203e46fd40b58012001c040807f003a006c00f80db01fe03dc059815500ae02d409a813700b606d4107814107ea12a42048415081e08a40a1812103ca088a090c20f02b206b43f8882f04b617441e1812110020a2c1df41ad841e056405887f70fde174413181d101d60c0c1f087f3088a06543f54143903a06440d64141841e02a41238143022a047c0a082cd04f3060c12b414182b205043f8882f0ba20f0c40082a5058e0c0c2ea88330b0609da0a0c0b10fee07440a085d50ff6160413bcb2902362d9a0a0c15906060b5416387fb0fce16040a0427388ae0b4a0e8c2630ba20a2c6e64143841e05640c887ed04b609cc0a188230ba20f0c3ff82a50606175c0e8882484e70b5416388271bee1ffa123c0a90fc6047c114c7e501621f7c0c8c2cd032106d602c80a902aa015c08287c5036a0fd42048415081e1f4c3ec87d10ba2098c07583e10faa11143e681bb808608aa0dac39f00b204dc09a80a902aa04543ec85d104c6047c3e980b105ca06ec0da85d70fb6074614c8dcc836b05640da84b08377115c22d87d501d61f420dac3fb04c6174424287dd0b0205043e481e50426085c3dd87d7052a0b8c33a86770cf217fc2fa85f70e0e19643758dab03a205162a585928283098c2e88144822b176423640b58012001c040807f003a006c00f80db01fe03dc0aa80570f0604540ef820f1bf206443c280b502861e5a05ac0ff02b2036c00d807f02aa001c00485d104c60f0c0a0878700c60a9430383030bce175c30c8799016a0a642e14191841e060c0f8414184c617440ac83c30f0e0a9418185d50bae176c3cd87990f2a0af42c182990a2a05046d7414382b2176426f8303037e0aac0b941158f060564054815500ae04141a1811502860fd42508409082a103c6f887910f2e1e3c3cc85d104c603ac15683e10f26049422280fb04561e2a0a1c7831bba0e7c0ac81910f22050c23687970ba206d20a1c1910f221e0c3c281bb0f2e17442c283c30f0e050c07cc2a5073e056409280f9107a0cfc48b8c7283770e7c26f833f063a0c6c363819b042605cc0dd41b5836a050c25841b584c6174423084850f36160416081b503ca05143c341e582b20a941628302836b0b0413185d10426085c3bf8795052a145c6f64191873e056423f82e1096104561e880a481ef)))) (q (q (ReplayFast.packedGroup 6 0x9641318aa084e713344ce409b8992262204cc5d90bae026c04c857284db17642eb85d51546161454a426389f6275a12cc5db0baa096212dc5db0bb2139c2ea8a9f1072267452d84cd00522b3212cc4f709fa274a106c3d1032106566b481950baa176c53485d714de083427c8141137508fe2ca86650dfa1ba2106c2591ad20654251830105ea08fc1068255000a0504018802f00a6049400e80c501320882106c2591356083212cc23f0026003c106423f832a2b3c6b48b790baa0bfc17d823e841b083426285db0baa29a425682ff060202343ac820b0b960e6c2aa86dd0bee1bac2ec8a6d05f60bd41768b1b103210141338594847f06dc5c781a3131508ae2fe8614845317dc3758594841b35a40ca8141041908760118acc841b35a40ca85d50bb229b42eb8a6f0bb629a417f82fb137613e45e384c9037e262a103c00d0119014e256830105fe0154029802f011907be25684a905fe0bec49141ed802e06f20ecc5db0bb212ec0d884e2837718ac37e861c832b175c2ed84eb0a11050e2fc86de82830bfc17a81dc826b165419886ef0dc21a2a034c2ff05f606f2024c1350baa176c51b85d9147201a451084c708020e5c2eb8a3b0b9612a418082fb0ae201244d8820709f20a742aa86db0dba17d42fb86fb0dd616e42ca844f04ce223c3fd809d01bd012602485d90bae176c03484e10ae212ec27382fb010101262ea85db146e175c51d81430bb228e40348a21098e2f1c27b8a2309f226c409a840109520c0417d83d10092012c3a7888f032a06ea09ac30d00d312b42548069067e13142ea85db146e079451183930bae28ec27b844b0b960d7434e869f0bea17e436d87010aaa0b7c2dc4069828617542ed8a370bae28ec0f28a2309ee2aac1c9844b0bb228e42e582ff05f60bb419b81ed178e13244b981bd0982066c0f7835d03b21a742fa860d0d721b6c24a80690e9e082c0a0808680d31754256830105fe02340358069026907be0f685d50bb628dc2eb8a3b03ca288c27b8143095a0c0417f8031005e00745af808d15fa24143a7812900b62d0c5148319019907b62ea85db146e175c51d81e5144613dc0a1849d06020bfc17d82f505da004400a832102962c6c5a18a33120a02b43fd41e5860a06420ecc5d50bb228e41fd8a33064200120ddc5d70baa28ec14f844f0bb628dc1cd820b02aa176451c85cb0602165437486eb0bea17dc315860f0d76045c043849501c204c402b801d120906d60218004832317642eb856e828713ac2ea85d91472176c2eb850902860ff420081911459050e0da808f09ea17542eb8a3b0b96050c4478151089e0a7c2dc87030bf618c408c4143836a176c2eb84eb0a12142c0a184f50baa176451c8a370b9606ec2ca86eb0bee1b74024874f03a3082c1cd85548377099c13187fb0132284a0dac5db0bae13ac284850b0baa06d4025888e836b050c27a85d50bb228e42eb8a3b0b9612a418082fb036a06561338194836b0a7c22785950b7206be37481ad8dfa1bea0cac0df0ff506461828a2082db089c2b841459aa605fa0a1c4eb0baa176451c85db146e175c2638a21024214220a0c55100ae144c0fb41378bb2175c11f8570826b28a4239890482430c142b7411f8a8e12cc2a2411589520c0417d80de820b0a2411240ff97a2078c5c740f981f22efa07dc0010d4a1b4c2f440f98aca2f4a076c289020503ae25e832a81bb175c2ea85a7086e269206dc6491b260c5206cc2ff05da005c00881f0816b0bfc1768013001a07c2059c3eb06550206109816b036d01fe20b8118803f12742ea87be803b0bb424e81488033007c00d801d0102055402b800701b603fc00c825905f606bc03f877d0f4e016402d879f0f5609b405987ad01da0fd420484150f5e1ed407587b107c211140dd87a881670e7c17d815908b6103c258847f0f5e02c43d182f705ce09440f8407f84d609c4110401981fe036c05980a9003e006c00e807f0102055403e8057000e002400c80b50efa1e9c02c8135026e016c3cf87ab01b203742e585d70bb20f643da80f903ca1eb207cc5db0f660274588830502de1ea40ec84f71645037615481590152037407c87ad01da126425084090f5e02c407587a30f620b34181820d020a03ec002818d1bc5041608e834d0696014207cc2a9073e056422d840f013a12c4092847f00621ebc05887a3059a1c2c18140d981521e8406c85cb0bae17641ec86530f6903663d087a702b2037406c87ad01da0fd424c84a1081210543d787b501d6098c3d883e1088a1ea41a5833481db1eb41cf812101da1ec407587ae81b31e9c20780d881bb174406e87b481db0e7c0ac847f01da12c206ec39f0b9a174c3dc87b30a7a084410e40d98f4e0e7c0ac80a908b612c423f87af01621e8c16680d9060608340b6814101b903de018805081bb0f4462b40d98f4e0a2c15582ad0f3a0f6435083050f5102d60ac80a902aa015c06c8dd501ba026404d83f50932129c2548419081a23244ac897f130a260402c805b0ba2098c05880eb129625f41f089671306111c22282cd130e25ec156834b06060e240f68256803303fc0ac80db0166007c00d801d00fe02040aa807d000e002407b80190f12016409a813700b61f2c403820f016a0aa4082830301f20b343f480b11016101c18641058b96175c2ec88131022) (q (ReplayFast.packedGroup 6 0x5b62ec85d702d904365bb81cf178d02fe0198004813b176c2ec84ad093a0e241c384b7063a138204cc3eb018d01fe2eb85d504da01fc54a408f82a6099c20280d3059a1652041c6c10c6101fe0578b4a80e301c445d889f01d2217a038c071122a0394523407181ce038c49d404182ee2e3201dc29f089e16d40d78590803b175c2ea85db1542176454f807f1072054c2028267003a285c01d809909460c0417a820d024a01c40dd403b8bb6175403f8839017e250400e8a1700e2128c18082f5000a00bc018803b05a622f201dc10d0126027c586812915b500762ea85db017e250403885d9153e01fc41c8267080a175c55084a90946127418082f5010600ec6b48005005e00c41248125117a113c14f8229012a2a2c00e80a9015a02ac548804907e20ecc10d85aa803b17542ed82f50076128c1808071003a00140188125117a02fc4a0824d0092095410d8b2d01c6292201dc08300e217542ec85db153e01fc41c8267080a054c2eb8aa1011e08e404e8005005e092406b861d0c3e17d42fb862b0c1e09cc45e80410076010c4e98765032a08141ca808a8493176c2ea84ad06020bfc17d81bf011a267401187648107007425d81d9098a17542ec85db153e01fc41c8267080a175c2e5823d0b2a15bc27086e90bea1a7419b83050bae17542ed8aa1032a112c03884ad09460c0417f82f5000a26ac018808d0106049402a835d09ea0772114c153050902762eb85d50bb62a842278447117a027454541bb8062001207ac6ed0c3d01ae256830105fe01ac04640bf80e202040024099917a113c04982730376034a042c67905c50206180802f04f1007603880050bb6175c2ea830105fe0bb40178031010a07c400e8a0b128201643b2803f007a0654288825901022e3a042c02f0062269457540818bb6175417f82ed00ae07840f88a0a80e317542ed807100e60034007806500ce282c08f80811a6a2cc2040c5d50bb601c403f883900e60044007800d017d01ce256830105fe023200fc5db0baa12b400f811e80e3096c2ea85db0eca01fc41c84ad05fe0bec04c807114b600941cc8073010202140de81850316007c16a40858bb6176425b84e081032abc56185db0baa12b424e838b15a60dd453f4073801a003c05f8ab680e3096c07a85d50bb61d9410685d9153e01fc41c8267080a054c2e584a306020bec17a81ef098a092402b800f00e229fc1c88085141601bc4a0847300e60b7410289d30102285c0498595117a1b9c09285ff01c20a52039c5d50bb601fc41c815300e502162ea85db00fe20e40a9820100e708a404340718492015c12d81ef098a17542ed807f10721d9407a85d9153e099c20281530b9601c4039894114160afc1008229010e021424580cf027e18cc2ff86e70b2908a62ea85d90bb62a7c13384050b9608a430742498baa176c03f88390eca096c04c84ad03de135c17f82ed01060b54124801e85ab096c2ea85db0eca176454f807f107210140a985d71542172c53f82991416047c02e820116022bbc043837306da184457985f906c61af40ca844b09290a6617f82ed0491026600185db0baa176424e830105fe0bec17680150022005c0a581bd128212e404c84e1152220f40568a7f00b62b7a12dc5d50bb61d94001807f1072054c4ce80230412096c14c85f70c1e022c042839100ae29fc41e80828533082401185d50bb2176c54f8267080a054c25684a90c3e192c06a80a905320cfc26281ab02ea02fa14cc0030bb6175424e830105da20f40088a7f155e052c02d894081eb17542ed876501ea0a641ca8399032a079452d40f5841a17542ed807f107208144e980f515650a662ea85db0eca08342ec8a9f00fe20e4133840505fe0bec12f8023133a0a6411fcd69036d03d617d82ff0baa176c011899d053206dc0af802514b607bc26285d9153e099c20285cb01ea020450b823f04590a662ed85d5093a0c04176800f0026061456d814b141601644a040f58bae17542ed8aa109460c0417d82f5053e0a6414988bd142e2924092808101ea003c0c2894115b60164505425f82a6035c04581238c3e1bb430740bf8bb61754254849d05f60bb41f98257152202bc02440bb8bf61ab204cc5db0baa12b418082ff064a0c8453f808d14b61d94012805b155d020e2ea85db095a0bfc180808d0eca12741c8839514fe048c0ca407f8bae17542ed8aa10bb22a7c2e584ad06020bfc16c82d5022a02ec05e80bf001a0264047894100922a4404688bd029e097c15d83fb08de16143b2844f053e35c403f808315ad0b5616c80a90bb617542ec85d706020014017803105aa007445e8941049a012417080e31a8a2922172c1e717250b862eb85d50bb62a8414f844f02a2172c08b86310bf61c0c2da424d857617542ec85db153e097c2eb8aa1053e113c2e589a50b6a093437c82df8e1219a204cc09902290b6617f82fb05ea0bb458d42d589460c0417a803105a7083409242cd8de20af636086208573080c2aa42af9706078c5d342ad97422ecc1b68bca84e70a7c08c409b8bb6175404d84c704e5026e2ed85d50136296a155c2ff05f6123a10ec4c904390aa62fc8610817712a417d80bb1ba90a56319813c85171c24319428581ae06ec08c4279806200720a0c14104b109de01e800484c72e8c5df83db17a509662ed85d70baa) (ReplayFast.packedGroup 6 0xf0e25985db0bae0bfc17a83c303b9121e1b8837517350d6e5d383db17810cc62ec835b1b0e0cc2236c36f176d11362ec809b0b06163422640418bb21754236809b00822622236c5830b1a294a230c35b14a613244c04445888a1a1222fc6e50da10f662ed85d907b1112e00085ed0c8d111637286d10a49105e5eb83e3168d0fbe1f7844b17550fbe22283ee87f72a0c4fc851714f50d362ed85d5069a27ca16ac3fb097612fc260841705a9116e2ec85d5003a2a4c2638a5688af28942c18a74889b361c4cb444b973e0f7c59a444587b60f8c59d435b8bb60d6a21dc5651779109612a80cc88472ecc1568d9a882f003c20642d58baa12cc2eb85a7095a12745828afb16020e2c57782d515e610d42b28af685ab175425985d70b5209f42ed85d906da0b5457e854b003a15ec53d441387ba0e5a1fdc10107f635541fe440d820200121fec4b30baa175c2d485a708360ff4209827d051226945cb8b83082e10345c3441786da366c16a834901fe1a5c35a8655038e073c6b48b6a88270fdc5c943fd8baa12cc2eb85a9051226941fe8b96881b10d42b28b8a87fb12dc2ea84b30bae16a414489a5171a12f42ec830100d2026c2b8821b0b120e4a1fdc5d50966175c2d48aeb07ef0a244d243098bb617642eb830887df2f141ee8b4a86b726546c38a50813717642ea801d01360d6c2658a5c877f176c2ec83be87c3132426589f087b3281c4a884cd13dd0f0e1b28508877f280c4a784c914010ea61f183968747060432386490d6a19cc34386d7062e161c2924397862e0e5600086830dee17821c9c5db0bb20e4c6c58a1d0992287a1c9c5db0bb225bc4b884c712cd0e3e25e84b706010dce25f84b700d10d764c78991098e25f21adc5d90baa026c4d0421d8bb2175410e434d94f2145c539421d843a0d342c1858113b90d362ea85d9043a01242c28a04869709f46d143438dee1b3a19acd9503010cc6263899686132a744cd84cd14b10c0625684a9067d0b5625985db0bae14246b2850a85a72f441b68ba2820300cc08042ab978215945eb4101820226942ea84b30bae16a413e82ff0556015c17682d503ee0b4c2ed85d9059a2edc5c381e7097613040e48bb31736193c1ba86f713ee27e434184c706250bbe28a874900b623b2170c9a90a2a269a16ac2ab00ae00cc13942d380620bfc155805705da0d0413981f705a612cc2ed85d90bae17544d285a90b4e09f420d82d506921a5c35a8655038e07240e581e70a162f4401f84f917ae014c2bd8a8085ab0dc41b78b9309822e9a155c02f05550ae65dd85651aa22eba155c2ab05720b4e1a0802f059b12b424e827307110aae01782ab057300cc57942ab805e12cc2ed85d70556142c1a0827316022bf401889a515d612ec2608afb15de152c1b689bf039e35a457342ab8966176c2eb82ff05ea01142848d728533152c1b68a7a852b146c28c801c850b09e4397805f0e8d09e602d805d11d5040625985d70baa16a408085a68103299453184f9136d00fe04085db0bae27dc4948a7d00b21d7c01f803d14c213f44df42778966176c2eb83690a1109ce25984ad093a096425e838684db04a412dc063000235d430342598bb6175417f82ed023e14fc25f81f0849b054404a826501ad092629083451ac61b5211fc47b0b9108764ef8d6f140508361d482190119081e1d184530961080e2e9855283df0a7c2db41af801a01d20bbc155089a04620b6cbcb03c62e3206dc0db02fd05062ed85d9097204d619b84e0822b0d8c019804e811f10141cd820b02aa131c012808b06621854340868c80ff017458040678d82184a029c5d70baa1764551801d0b96083402984c500fe045441f815304ce10142ca86eb0dda183c36e806700e61da4105839b0aa6022c28980250046297c4d18135150a0a640474135895a127418e838a80cf175c2ea85d91546083403f8115107e099c02984c50b9610142ca86eb0dda1b743078153003a015c043876900ca019c5088a8504060e3c28c8552810f082c1cd8086811f1464508407f8bae17542ec8aa306020bec10684a901be20fc202826700a613142e5859502a604d437586ed0d761ba437e869d1aa201fc1828a6f003a0e4c2eb85d50b960c04251849d05ea06ec09288bf089a12541ad834108722a6c211842516b101fe2eb85d50b96014c262830105f6083425480df107e1764551807f0152023c546830f012a06d445f407f826a014c19b81350bae17542ec8aa306020bec10684a901be20fc1338053098a172c20285950dd61bb436e801d0bb612741768d5107de35a42b7830514de0e4c03f8a3b04ae12ec271818314220ae427a8140826b176417d80530bb60bfc27384e1097608fa029c301041a04d417a84a300a606ec09241358baa175c1068115107e1764551801d060212b425482ff026a297c0f7833f1346004410e808d0ed1014e2ea85d700a6000c18084ad09520bfc09a8a5f067e0794008808d009d04d62ea85d7041a045441f85d91546099c00e85cb060212b417f84c7026a2c8401280cf0ed2081c59f40538baa175c106805314be00742eb85d50bb22a8c2638301095a12a417f82fb01be2b3441f80250ed226ac04640538baa175c0b68a19041a1764551801d060212a417d80df107e079402982ab1346087413b8768826b0e5c26384010269))) (q (ReplayFast.packedGroup 6 0xd1427d85208cb717cc36b442f89720c9a1f5c3eb01660ca41cf842e8cb3077c0e4442f86520eec19d842e8caf0ee41db83e5085d194e6a581648ca316b42d482d1047d17de00481830bed178e1b785e3062508be20d822e8c9703a4031433986720cec21783bb07720f9c1e384b08c930cdc185442f885a10bc25846418c6e1892084c289021113462a584d08c6709dc32a4631802e1862316c24b030118ae2f981c48c4f12e419b83268c4b068c2fe462183ce071230cc4b90c31187e0f081808c3b34f40e24619866e0ca230bcd81038918560e780008c2707840e24611865e0c52306c0cf000e02dc30d83928c13001c29d42838506088a303c1ad0b691816167814a8c07001c2f74601839e17fe0d485fd801205922fdc241020917261e9836b065500062f280011a8218dc0e3816904fa17222fbc19b0332077c0ce85f68bf3077c0e245f78ca207122fac255044917c612a81048bdb06740ef81968bd30a2411145e7806a2c922f1c345065a17861aa830a8bbb14d46a18314821300c408d81088b93089c11145c3802a06ea2e0c36f062d091e15b824685df146c177403b8b9e00ea206c513081916fe0208d8e849b0ffc12641ef8b9e07ba2cac5d10b29164e2e88592822f054408b411982a204622dcc5cd0b7d16de2e685c08b2317442c8408b82aa022a06bc15301ad034e0a980d281ab054c06a45b58b9e16d22d9c5cf0b65166636086b28a7719cc29d457d8d6a189a2bcc6b50c0515ce37686aa8ac71bf433645618e121ac22afc6f70d89155637b8600892b1b0c24a45538d7a12522a8c6bb0929151e35c84948a8b1adc24a42e38cfa0b8a29fc67b05c500062ee80008a7717c400045358bc2000228cc5db0082175429f4139829e04e209dc14f027504f60a7813c81130554044413f829e04fa11fc5d5047d14462ec8dca810f055404341d18ba60742059c0150165007e020801e89e30a546d3408d82ba0232092c1590249052e0ab814a828f055c0a344e78bb6158226bc5db0abd037e0ad80de898717542e4449b8bb216620a4c157029108360ae820c892f1bb432543d585c612541ea867e891f0b8c1408db30ce9121e33a82e283f70b8c340867e83eb07d417481fa80931274256838b17ae2c041ec804888db012414a821c88af1c24330443b9a8618e2212cbbb07b62eba024c0490bb2175422b442380261092206c3d906da2bca1fecd5b06910e4e2f48000864706940b143018482088216ac04109690b3617f82fb036d09de35a860884b30f8c18b418b84ee026a080c8fb00b61d3206ec16b0ae10106020810101ba062c00240dd80820bfc17d83fd097206f2024c5d90baa03746b6804881bb16042c68a2680830104260849d095a0b5402b84bf071612ec25985d70baa0c042d485a7072609f420d83d906ba2f2c0f384228083096402084b307fa12e406e8b8c84b3131417f82ed05aa015c0f8810109660b3412c82730646130a166c2d500ae0e4c16643f7974e152c5d14301898212ec180435d8bb60d741fb84cd0992292a1fbc5db0bb229ec2658a4c84ef09dc1984393808212cc2eb85d5086a169a13bc58d0725010613b8041098212e403443738bb217545c68b97069a10ec1fb427785aa010426084bd04e6015c17682ff03f212e4080827706462f3a1a6c5db0bb225344fc84c913ed09de1b9834d05aa010426084bd04e609dc02b82ed05fe07e42ec85d5081a10ec2be8a0e8877176c2ec85810a2a281a206c5d90baa27f42c089f887ef007450784c912a90dce16a8041098212f4139827707a6015c17682ff03f212e425985d70baa0c6c1728b8d179e087412081810c821bdc3278d8504fa16a21a6c2d50082130425e827300ae0bb417f81f9097204045e5832385ca0c8c00242778082130417f84b905f606f416a8041098212f4139805705da0bfc0fc84b904ee0c7c172843b179d09de16a805709820bb417f84bd03f212e425985d70baa0efc1b98b8c80830b5402b84a9093a0bfc1768041097612fc1f681f7069a0fdc1ad81e704ee0dd45d5821d03120c04172427785aa010425f834d06b6079c25d83f705fe0bb402b81f7093a12b41c585db13ee152c13b8262869b0b5402084bf093a015c25483ed05fe0bb40fb834d031610321a6c49d095a0b5402b84bf07160d3425d846d09520cfc198434d897e12ec2ed85d90baa29cc53c8a75069a2f5c5e58583099228940c4898c88db2e841ba8bca88af115c53c435b86b62f5a172c5d905c90d762ed85d906b911362268b9688c3176c2eb8a7314ee13e44de43f797422f3c1ed8bbc87c32e0c1ba8b9287b3121c2368ba6808312cc2eb85d500822e5c1b9c3f70b510b961ec83e112a6131c4a54041895212741f682d500ae0bfc17681f1008209cc10e824105ca0d6c2268d7d0c821bdc3278d8504fa0dca1e1c5db0bae0e3e4fb84f913f50dce25985d70baa16a2172c5d90baa28142bd8a0284e70784172404185aa015c254849d07da12cc25b827304b20dac1c78041048201a41b9844d03c2060432086f70c9e0f0c0b782d503c235621e1c4b30bb6175c1e1850b04c607140e78b7507b62db2226cb8307b62e2a1b9c33105aa2e845c6848f06690cc62ec833108c101061c784b705fe0bb416a805703e208741b9848f07261134020448f83c22e32244cd430c9d) (q (ReplayFast.packedGroup 6 0xcb4006800f033a175435585410d8d1b3e17f82fb05ea0bb45988abf0c1a17aa363c4ad093a0e1415782e1082f2e4c5a3841701b6092c5eb46ab895a12740e2864f1a721aac1c282e10d7305f45c946ab8baa01042ed854080e706e40b782ff05f601cc00b8683828206f20dcc0410bb617640dc868300e62b9c00b80d908b62dac55e84e303c22ddc0d389448d0701042ed85d905fe0bec007801100d606dc2718b76837301042ed85d9095a12a417f82fb05ea0bb40dc800f002200340358dd5036e138c19f86830cee2b343ce80cf16421a2e1e8830c837301042ed85d9095a127417f82ed00e6005c00a80d908b6052c04684e30d06230439a894500b22bac55780b58c4a00246a54073857201042ed85d905fe0bec17a82ed00d601cc00f81df03e2061405a81c509c619dc3278afb17422f3c6a1836f04b101ce00182b90d162c041ec8073037201422a0c4ef0a811a7e52280e3117102062ed85d701011a2e256849d05fe0bb41c481f705c11a1e1a28d630c7916e631b81668b0f17642eb8a6b09f226e22a8c5170c55118e231855089fb2dcc1b68b6c899b005c0cc445b85fe0bec34f410d8d760432212cbd3039e2dfa1fbc0530bb6175c35589fa87db007427b805286bb00cc1a842ab80660d8c1a74273895a0bfc17681f7093a0e24139829983ce0f0a139c35503db079c31541b986aa01042ed85d9160218ac1a282730d1e18dc0dc8bcb03b2138c5be8ad3033a17f20dcc4ad093a0e2403581e50371026e6cc834480d703e46a8806b039e35a45bf856516e901ae26284ad09520cfc0f685d900d6175c2b8809b05322eaa0f6c06b0bb2175c2b8809b05320ae42ed84ad093a0aac0f6851306da0e1452542ab80d617642eb85710136152c14c81ed808207b425a42998bb212a424e85870af6294c131cd5107d9026e35d85d505fe0bd404d86c5136907e627e81c480d70fdc25681f9093a010413184b509de0e14035829907a60eec2d28437044a26941558ba71726095420b42ab865a0bfc176829503e6060c04d82ab06b90fde0fc8b9b065e2b1a14cc1f9095a127402084b509de0e1403585db0bb212a41fb8a8f14f60fcc6bd8425174e0cbc14c44258bb2176c00e82ff05da0a542dc81f287ef07e402084b509de1aec1fb832f15a6152c567429986da2b4a131c1f900d60cb42ed85d9095a12a424e83ed099a13bc1c28263151e116c53a851505322eda131c4ad093a0e141318424899b175c2ea84a3093a1ae2155c5871af50a6624e81f909520fb4035832d0082176c2ec84ad096a13bc1c2826308b629d454785150555098e35d826305322e7c2b28baa8533176c2ec82990555100600b832883f30c246a882ab01f23544035832d0082176c2ec84ad095212742a581f9003a0e240088329099a10041f88bc50b7309542c48a3488030cb403580f91aa20ae4256849d03f20e2400884cd00820ca42a585650bb6176425484a3093a0fc42f8843908022d9a266c54b0bb6176417f82ed03e6281c0f186bb0bb6176417f82f51ad207745b581cf13a110062138a96861301046d841ed89de2f5a0dcc4c503da0d720c8c273160103e66a886bb01f101ae6b4806a80ff15ec2dc406b80d6131417f82fb03721b1c26684c7065a01042ed85d5095a0644193868b06ba004406c808d023e254403f87388323131c03584c505fe0bec0dc84cd0bb60bd435d81dd128e1b1c19682ed032207cc4a88687039e03fa0c8c0410bb6175417f82ed070613bc0f8854080d71b1c263801d0322119c20084cd065a131435d80410bb6172c17f82fb05ea005c1938d69037e07741848197128e110414e806b0e7205541cc86078c0e151a363c4c7003a15ec3634191898e00742bd81910d8f36345d54191898e00742bd8bbb0082131c25a801d0af61b1c196819109de2f5c345836b06921a642f985d70baa1b3c2d5827d038e073c6b48b7e8d17131402081ed064e036434546cf808212b425484a3093a0e24008832907660fc42f384388d8f1aec5e941ed80820bfc17d81ed064d07e602081f905291b160b581dc8d8706940be44cb84aa0312184c32d0bb2175c18484cb098e267a0fcc1f9064d1b061b4830a8d7b0dac19a46bb89d60b5235cc5a90b4e1ade14484388d6b13a425a462b8c560d12212c425173507e617f82ed0022005c0fc46b3834a05fa358c1e902f90d361b8834c8d5b06b42a343fb9ace195214ac2950bb617642ea83fa8d57145450446a5828217642ea8a0f003a0bfc17d84c9037a2552350c7f5015a23fa079c2ff05f603ca34fc017036d1a76225817e8d370dc41b68aee8d2f079c0f18aea891312240e24695801e26aa170c5db0baa0b82346c4eb09690a5614a85db0bb217545038515141d0b8634682e113591a3614a85db0baa26fc28b89c28d170b9414a835c80d3003c034468796d62ddc5be81e305c91a0e3418acd034a2afa341c1a303522e32137c26f09351a06259833b0652102c270467f802e066a0fac1f503ee005c10781988cfb10dc1dc467b872a0c4a33cc36d0689121624283848cef2cfc59e83028ceb16d4338c1ad03ad197e22f86931a820dc40f3865f03891666140842b0b3219c2339c4b7096919b611d82228cd32d645ab83028ccf15b42d646659b3a07120d8c4bb0362065a330c59f0aed18ae31586988cbf) (ReplayFast.packedGroup 6 0x37f2090c5db0bb2175c41b84f71075047e16185b6821b144c00e84ad093a0bfc176838903ee0a5207fc5150aa103766b48065003e010406e832701e7007c256849d01e503760f280dc81e726ac184838881bb007407c86bb0bb6176417f82f514ce07742c340db88ea0b0c1ea401d803a01ba06cc849015a1dc204ec8a5124a038c51e408f8af62f1200ec3090039023642188db01ce235200ec01d011a15ec5eb408d80ca007c02084ad005e12741c4832b05fe0bb40fb80310bb2175c2ea89a50ade15c4046808f0b5635a410d80f2811f128c24e83b30871023617f82ed03ee12b424e8389003e0ae402085db0bb2138c0cb8b8d15d61a5c1a6405385fe0bb40fb84ad093a0e2407c82b915c62d8c1b881e707860b82023c05b00b218aa01ac0a9093a0bb40a380350295007605482d9003900ee00c853a803b011c01d801c8097045c04382a90c5d007607c8081003a0114037401d81f2007402984f90baa21e414f844f022e020c38185b4808f03e4040801d00a613e42ec85d70baa012c02387c30e82023c09089b4807703e4040801f036a038425180530572175424e809d1aa210e40468427117620d41338405007502762b28d51011b019407c8141003a2ef4184854b178102061f6819480e7176c2eb8073136e273c27b89cc80e7072c2ed85d71532020201ac03500df007c002406580ca12b424e838700d7007c4d5406580de01cc0358ba1003e0ae425684a9067e0c2c1aa89ab15f601941b781df0c5501ce0358d69021901be0378d690bb601042ec82cd09c501be03784ef0a3101be17a82ff0d7607640ee85db00821764271801f057201bc169807309fa0db40e78ac30bee0b82039c06f0d760ae416985db008217640ec84e3033a2b4c5be81cf0012194a037c5db008217640ec82b905ea0bfc35d81dd09c606742eb806f15a62f445be81cf001226fc4e0816509ee1a1a037c2b90bb601042ec84e1065a076435d806f16f22b3c5d180090cf501be0ec85d90bb60104271819d00de1a1431d807315862db40e785fc80e7176c02085d900e501be2eb85d51a821a4c1a2834906ae106c037827d0b5501be0e481c703fe13c40e78df480d30f8c12580da8093233c4c6805b0e6d007e2ed85d505fe0bec1768069003e005406c8011009205e408f809d064a378c0de825700de078457d818b160901be5c6818b172d012600f80d900d2176c2ea82ff05f601240a08b8d037a0644172831d023e0dcc5c940498092072c0e2864f1a72007c06c806905ea0bfc35d81dd05f601bc0de808d032205f40c086a5034e163456b408d8caa2b343018137164101be02481cb038a193c69c80410bb6176406e401f80d20124035801f001a01bc0ef808c81bb138c0ce817c811b072c0e2864f1a720bfc17d82f505da02345c686770302092c5e7408d85ea0bfc35d81dd0082176c2ec85d7011901be00f800d00d201240e580410bb617542a0806e811b0374271407389c20cb4189406f811a0ae4035806f0082176c2ec85d70baa12b424e838500e605b415784e1065a0c4c3428d410d26071c1a4827d083616aa039c5db0bae01cc4fd408d80d60ae402085db0bb217541b5811f055a138c270819d065a02345c182af0bbd02361b6841680df1aec2ed85d5178e2e8c037836b023e0b4a037c5db00821aec5c785d50b7e150407f401f80d201240e582b90d7601042ed85d9095a127417f82ed03e20e1c00f8179038a193c32a8d431a72358c03784e309c2067419686b907ee1a6c0398313174501ce31584f713ed01be03582b91742178c57d406985ea0bfc35d804903ba072c15c84ad0952005c00781d900d62e8419f8afb06de01940ef85e10c5501960358ba105722bec1b786bb178e12b4254833f003e2f2c139830a80931aec256849d00ca01cc034801700d60e1c024816f03b2061457d8bc7003e0f6414c8bca809301a400b806b002601cc03280410bb61764254849d021a138c0c3818507e6007c256849d070e0234236804880d301cc03280410bb617642ea82ff05f60bb40f8806907a601bc16684e3021a01ac00a8257011a08740c58179063a047a046c6bb084901be17f82fb02de1a0c0b7807305fe0bb40f880650d7612b424e82fb070e007c0bc81bd00de2e8c57783d9078501be2ed80410bb2138403982ff05da07c400f817900d20f4c046844d06b610342df406980de05bc0ce806880df01cc03281b900d601ba0dcc2ff05da07c42ed85d5002a116c037819102f2047c1928de3066106461728321077d05e634b819080d30bfc17d816f0d0601cc17f82ed03e2007c256849d070e05bc17d81bd02f206e42ed80410bb2138419682ff05da07c400f82b90d7601a4120817f01b6190c5d18aef0cbe2e9a034c2ff05da07c400f82b90092078c03441b98d762e3c57583e108c1023625682ff00e60234001823882f312a424e826280e70194007801100d635a4037c0410bb6176417f82fb021a06dc27140698bb6175410e8b97175616fc1b5811f1af5019600180410bb617640dc816f02e60674039800f0022003403484e10d56077c0378065038a193c69c817907a60fbc11cc45d076d05e625482fb1baa17642ea849d02f20fcc46c89cb138e1f044d780ab0b062d2a0bcc24102f208e436746ab80e600442ed80410bb206e40b7806909c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2041c15700fe038c0ae872f05220d340ac808311a2008c104826501ae01c407a8935073602cc1f4893681eb05740ab872f029a12bc17e84d70a5a0214493807911d60e4413c82b3154a0caa06bc34d04ca05740ab80e30e5e08240118291029a12bc17e85cd056e07ec171870f00ce022c245839b0b6e24d428984d68107055c03f80e3069a020c1338261126e23d405985690b5502ce255849f05f20bac04ec3210935020e03f80e302ae056404182b305620adc47588fd00e202360c1808d013a14cc2d6409d85fa0bac0f9408d893e0bac2cd83d90985021625782fd0a5e135a041c07f01c605740ab872f02b212bc17e8083040a0804105808d11d624d405984d70a5e16ba041c07f01c6055c04188f5069a053404e829103f61abc382828f0ada24b422482988107053403f80e3013a0a4404280f5069a024c04180d6853302541e2428f80fe0a44071815706b608b62da893882ef12bc17e84dd022504660128399011502760ab85d30ba224d419889368107055c03f80e302ba1cbc1a684af05fa009448f80830ba6023c49a408380fe055c071834d02ba1cbc012891f01260a440a6815905c6020c0bb809d02320c14496418d89e612d208cc449023101fe1a682f902ba055c0a6815905fa056c42b8729056a0f0c45c807f0ad2159c44380a3115a0a34130809707fe2a9c147886f066222d4105808501ea2c4c06b822d004a057c0c688a2851f008c104829901ad01fe0ac83c31172055c42b82b502ba1ca41a684af05fa22dc1338405079e044c45a820b073601fc2cd8319051e0a3443b888707c221bc01183e98992165437782a901150f8617982fd0d890c660ac815d0e52082c20282670ba205340fd84870de60a2c22b85950426131c45183e102b2055c42b84ab095e11cc23788a9115e0c6419f43e1893e0bac261851302b20574394820b02ae215c17c857f111a0f64441813f00b207ac054817504ad0f6629c84b480ff05640ae872905fa12bc1a688b704ce10141e78113116a082c2e8815710ae0ad40a6807108ea09fc0fd870f00fd0f3e0ac88b70ba20bcc0ab8857056a0574394814d095e0bf426280f30b2a135c37988b5041607ec147828d10ee221c1e685af09661b1427143cd893e0bac19043c38b6216ac2d8849f05d6130c16fc4ef0b59093e16f824e86e705341b943bf82ba055c395820b121d0e060ab81591222039444d437b82ae05640ad877301ca1e1a1b9c6bf0de216421adc0e3089e24e21a6c15702b2056c3c980e30ef50ce62e88267080a118c2c94331895e0bf426d811286570224154853e864b079c290432181e6130a18ec3cd079e00f20c5c37103d2062a184c329073e0caa0e3cd83038d0c0e27585bb0b590bfe2af863882e314ac1d084e682970dc46bb4141858a05cc0a5817080e70e7403983bb02820ee217dc01100ed0bd625c833709c90bb60f9807485cb05740ac804e85c308ec0b842d982ba055c17e82eb00f201dc00781f285ab055c0ad8a2f125e02ac41642d382ae056c5198933015620ca167c56516050b361ed83dd16910ae60ae815700220dec03b42af833a05f45a842ad9aa6059204cc15702b60262151c00f00e90a6607a8084852b0a7c2da4273830a2caa138c35503960152131c2411bad01ee2aa853480f301e4001807a84732e141258b3682470dbc1cb40d584ce101406a8123011104fe02c82bf027d0876135820f030606f2109c2670b21030e06182251b8e0b240a483e90425030e16780c30292084e23e83ba840f0d8c18541e58966066c0cc8221044a0b1c1078271046e00d20ecc40f080e0ca20dcc4bb09c9010623b8040836b0e9c273419588b200f20c8c0170655063e260867e831b137c0df4041881201020c3c3710691052e135818681870b3c06184830295062e1a48dc300c5061e10982a3006906160ab815b099504060ac815b190901260d1817d0c8218fa01cc15d0eb6055c396805f0e8a05e4055810101520be41758257030606340c7832b0aca2ea41b78bb917520f740bc815d02ae05640ad804915aa008c067872d164e04a45b2809f0072086c081417982ba055c0ad881d0e2e016c3c8416d8966143c28583a509cd0506203847f0079048621a8350821b34e46a183150b0a05fa07cc40b093503ce277867281bf12342488493056e19d206ec41904f6037a059c5070a4e135a047c11309ae13546d84081896e155c2a1407388a611641dc406f8aae1432035cd911bc2018c2e480b8803b007419c4065803a0faa029c01d0cad010600e8206807f00741c0403d803a12c201ac303003b007427982d4803f18dc0b2401d803e00140178309003a00d42e18064806b0bfc35d82f51ae6128c0328041003a12b424e8389016610e417f82ed03ee03e401a8081057201cc0298d3f084e023c14a4035861201ac03284ad003e010424e838903ca0c9a00ec06f003a0c245a380f900ca0ae417f82ed005e05040798adf03ee2cfc1b8854b007d0076037801d024217642eb803512860bfc07c80dd0bb62a7427d89d506120bb4017803d021a07dc3b38b0100b22832090c0a9003a037407c8309003e12a417d8dd5024205e40b68ad282f3054c2ec801d0bb6037407c84f705720d641ab83ed003e172c0688035127a11d416186bf0e1a16dc0b6c005005e043209bc4750586) (q (ReplayFast.packedGroup 6 0x1cc449f859b012e23b402ec07900b9025e2de8b5d03be025c1ec8b60812f05740ac851f011f1b3432e84ff04e21402038c36b00ce055c0ac81070b6201c45b085ad09e62d541b88ae1011300bc16c407f82ae056425782fd00fe047c42c407f82ae0564083806716ba01fc5b0808910ba13dc27c884f108616ac2d684f316aa0114047836b06e20b64570408f893e05740ab8159095e214431584850712077c00880748113055c0ac810700ce2d7403f8b610a962d6c0ae871b0736082c0ad876b10ae212c554814d079a217c15b84670106211c2b4856d10b6214c202857b048d020e1468261091d01fe0ac815d02ae1c6c0338107011a36c429c8537108a01e4428805d80ba2b82038c5b105bd019e033808d00fe020c07480e700ce05640ab808910b236c40ac815d02ae1c6c1cd820b02b61dac25582f9096e12f425f85390a6e126c422807910a2216c02e8b0315da2be457484c709920434034853500360352033c49f05d6130c03384b30b5d019e047815900fe020c074815d02ae039c38d808910b20e6c10585d302b61dac0a6806710ba110414985b50e061afc1ff840510a6216c2b580b3108e01c413080de80cf023c0ac807f010603a40ae815701ce1c6c04488590736082c2e9815b0ed6053403385690ada216c42984b504ce101421e859b0d7e01c415b827f05c5019e047815900fe020c074815d02ae039c38d808910b2082c2e9815b0ed6053417e82eb108e0a34130812d00e20adc17181fb00ce1c3c2db8517108a07dc02b8086811f01fc0ac8157093e0bac23380710986056403f808301ce03a40ab846510a2119c0518070810705740ab84af05fa020c395809707360e64487808f120d025e0ab808300fe0dec0ac884b012e0e0420280e50886053406b807108ce1afc378857b0425035e24f82eb0986039403f837b012e0e04202815702b2020c4258443029a035c35f86f104ce12bc17e8119022613142ca411982ae020c05189090a26039403f837b012e0e0420281591096110c0a680d7092a08ac2a286a302ba1cac25584af077e03cc08c8907067e0c4425e837700ba238c29984b481af01fc0ab808308ca242409680a38a62027629b84b4812f03940ab808300fe0564051809d012e119c06b40e582ae020c0ac84af05fa174c2e6890f00e20f34089409d82ae020c0ac807f06f612ac17c8403120e02cc038849b013a0efc0ab890f0146057439582fd05d6131426f88c700460994045860f00ce125c37181ab040605d4289851703e6238a04ec4af05fa0272051c15702ba1cac25782fd07360e644878907013b1364089409780fe055c0ac80831096110c0a686bf0a8e1c0c354807f02ae0564041884b08860dec0ab815910960a5448985670532242a041c07f06f605740ab814d02b2056c07284690e42020c03885cd011222641cd809d0b5e13cc09583810ace15a444a8885014610f41ff80970a8e2c643548427078104ae04185af09e612cc0ae815900fe0394390808911320e6c0ab80710b9a11a41bd8267080a04cc09f84c7112204c40ac807f01ca022444c8157010601c42bd812a827f05345d885950842118a099c58f02ba056439088990736053426284e10b2a1bc435f8131887e10f444983051129027604185aa811b13bc2d74089895e0bf408f408382b201fc07284af05fa020c08f88988107020c03f84ab093e0be4175808d025a022404e83808113144c0ae815901ca1c8443e80590736082c2e9846906f6053420281310d7e151424a86630dc60a2c11581eb040604fc04484c9015605fc00d844a826305640ae8157088210f420f889d112a166c25a853700f20f2457a412d893e0bac261408d893e0bac04684c2825701fc1bd840504ce05740ac80e50e420e6c2e9846906e5023629983d8810705740ac807f01ca1c841bd815705ba0b0c097812b057e0aec038887d11120214059889907020e6c06a8023011a219a03fc07f095e0bf40418a41023f135c087c0f30225034e23a811e8107056c03f88030106290c2028267025a056444b815d0eaa055c486814d05e60bf4105839b0262034c14b829b021e28544d9825f00461b144bc413182b6200c0ae875502ae24340ac82c3025e04ac15f82bb00e203544f18a1b079a008c10e897881a704c41cd820b07aa0b8c0888067057a021c09480d28263082c099813105c6019c0434083825a01fc0ad880302b205743aa8157121a05dc041826504c225e450a833101662904038839b08ea056c4018159112e055c486814d0ad615a451f869f08920ffc303412d80fe055c4868159095e0bf42e985cd0b9e2904038869f0b36135c07ac5290969020e03f820102ee020c0ad880302b2225c0ae875502ae24340a682e303ae0af40d6812d12f2008c12680f5147d04b603f820102ee020c0ae8755066204b41cd8a408403055c48681590586035a0bbc15900fe225c0ab890d052e0a7c50a85690d3d04b60ad880302b2225c0ab890d029a0b8c0eb82bd035a03d451f844907fe02541ea812d01a503d62b3869f089e16d2041c15d0eaa082410589790662290203fc15d02ae05341a6807f01c60a443978083092212341ff8403080a24b448f893701ea080410281fb0412082c4688177126908160ab82610ad623d2100c1570e0a159c11640f582ae056415b80d78166) (ReplayFast.packedGroup 6 0x7562dd81d5060507be225861e83db16ec2bb406b825201aa07bc1cb01ed07ae0a28164817304a405c839283b7090406440b98c3602e20ebc56519c907562d381c18596130a0d8c5770ade06b613a80f882eb0dc40ba41ab9b3a34ca0c8c565193d060e6ce8d8482ef073c0e2417583ce09b20a7c2ff09a105360f381c8827f0dc4688413d8aca32da09dc565196504e60e78132826f159463941358aca320a099c1e70cc904c62b28c2c805b0cbc06781a7005904b61b78d7682570694329412587fa03f2090c36f1ab9047e0d282ad0d8503fe00480fe8233073c0e341178bde1954309411386ea0e5a087c565195104360cb819b04d606fa083c4271aed016e290805b0d8503fe6a5860081fb0f7418b40fb83c61992073c07d00a103962b28cdc81bf109c07d83b081b70e541ee831481af05640ae804c811f053c04740d588760c4a059c0fd01650346162803481670a94092409f82b6056404f40a387ca0cec02e409d83b6075401a409984aa088204bc1e30d850226228845906a101ce21a808900e60d4a049c4271af1023e2e680da811b053c09b406589720192040c4e9010102262798120810f113c0f7406d802a0262033c0370571017e260819080bb1304200405b88be190a02cc4b306be0c2c1cf834e80770c0c01d404b82ba055c493875d00b227d2023c4e90ce5011617e82eb03e212fc0fb403b895e05640ae804503960134019802f093e012c0238159008a072c0ae8157020e019c026803316aa01541aa83450d2236440178ae100761d4c0e080608097055c0ac810700ce01140e5815d009a00bc570803316aa0dc41b78b6107ae2d4a022c03b00da055c0ac810700ce2d74554815d029a056c022835505ca00cc5aa835706b2012c39487190eaa0a4415a805b022e1d7431486f508e60a2c2a3813b01a22ae202dc04506aa0b94019802f093e12bc023c38909de02740464045807605640ae80450ea21d5c02d8722808b011c022804b00ba017c24f82eb09e60d4c26184f30139017e025805d00760574023804502ae0564083806700da2d541a386990be607140ef808716c213bc0448ae100be02743ae408982ae057403a81af001e36da043c1df02ba055c04181e315c20a8c5a8405d8076019c0ab8159020e057425782fd011a16bc3b184d716c213cc04387608097011c17982fd03ba00ec0ab8159020e019c025805c810f03fc5aa405d82ba0564390815b0e2a0404584809304761d2a025c06d0076019c0ac815d02b60ad402e804b0e210176033815702b2041c0ae805d022a2d5202ec2f305fa011c0ee803b00ce055c0ac810705f20574175805b010e017421e841d0e4a0f24334408782ba0564146823b0e3d017602d806d056a11a4033859900da0ad403383ab00ba18d42b1828080bb00ec033815900da12ac24f815d027602a405683f10e4d016e03682b500ce012e22182910cd6045a023c03b00ce056403684ab093e05740ad87130e761cfc38e82b508d2110c14881170c520a2c2b0813b085602a405683ab07e21cf201dc03b06aa05740ac82f305fa015433681dc8077055c0ac810700ce2d74036815d008e072c0e78b4d009a000c017803315c22d5402c805b02de0d1434886991a722ae4157803b04e5011e033815702b2041c0368b5d00fe2d540238ae1005e2ae40238ae102ba055c02583470d221a646a18d390be607140ef805d00ea06bc008800f16562d4c5a88313062e009c058817e8097021c0238aa908d2141428184410095021e36486cb1ac617cc1a2805d0389012e0a6815902b60e6c043860b05520a2c2a98139027a034416d82b500961dca038c56516c901b603f807100da055c0ac810700ce2d741798b55025a2d9404482f905fa0bac0478355061e0f242b28668811f0f5c5a9859b096a05740ab84bf0a7214dc5a8807915c20dbc0f0862a8113072c0e78b4d010b08ec0b9408386e207b203fc15d02b20452038c2df025a01b6036806702ae0564083808d0b5e16ac5b084f300e2245428b808511c501c60ab8159020e019c5ae806d011a2d842a58b5b0b5e13cc25985ab00fe057417e82eb052201c422180830e6602240fb8057009502260ab82f305fa23c40f381e303822b845a888dd001e06c40ee408388862d745b0854b0a9e15345548157029a056c15b84670a2e02143c0808311be15a4477857b0671021617e82eb03ee022417e82eb03e62d745b0854b16b612cc2a4849f095e0e1419b82f509c2060c2b4821e80e32d745b0854b16b6153c2a48aa9093e055c0a684af02b61e4c49d82b70a2a249c041838511ea15a409a405d83be05740ab836b00b901b60ab8159020e019c5ae807100da16f404b81df010a24a429e8b61011e16c429185ad0daa1b5c2798d630be62d540fc8344812f01b40388157012e13bc051809d1251028e25782fd021d025e036807100ce055c0ac8107093e057425782fd09ae24a404785b10b5a13cc24283890022025a047cb5d16c205742de8159011e1472036c07100ce055c0ac8107093e057425782fd011a16bc2d584d709e616c44948385071200440368097805e01d2036cb5516ba05740ac806d012e0d540274097868a36b4347407180ce055c0ac8107095e0bf4175836b00e2025c04684d716c2250428d88ed011207da04bc4af05fa047c1b5815d02ae))) (q (ReplayFast.packedGroup 6 0x57408a811e80af1fdc0568a30809708f404f403786e207e2001c16b006e012c01d815702b6046c0bc8003018a090410d809f005e015c5b78b8516322bc400581ee80af05e4017804b02ae00ec0ad8003018a086c04f80c707a6046c0b582f905e60bf4175805716d22e542f58ae90016048c5c0806d00ed015e0b58179009600ec0ab815b0006031410d809f005e015c0768173848209f408040ed95ca002c56c405782f200bc02581570076056c00180c50482046c0b5827d030601b4076805715ca05cc55641838306091a0bcc0370036035a0b9c1a30d3905ae11d8037023f006c0b940ed823e2bb202bc36f03c2361402b864e806f012c17c82fd006e046c05f800309e60d4c07681bd05c202fc001804b09e60d4413080d681db093425a40778aca2e2201bc15d02ae0bf4175800d006e06bc03b837f023607ca025c07f093e055c0ac84a5009610e401880ec80eb2eb42b28bb88097046c0ab815b00da012c5cc8b8500ea055c08d806d00962e645c2801b02b62bc40b583d3076605e406282410c3e191c6d28189862a0cb41864179803605e20b5c15702b60622025c04b024300344d54075801a031412080c707a600bc006815d02ae06bc03a8076809701b40ab801b0236106c0ad804b02d62e0409083d30313031c0bcc00301ad05ae20d815d02b2090c099c6910d3234e4050c5f300ab187c6d48d848097006c20d815d02b2028456c805506aa0d1c0258698823f2e04080c11f1b09033e00d8054814305640ad83cb014102461b0830a809312ec25a40398012353a011c3370619006e00d8695003612ac24f84af0236008c260803907e2017c6d883888073008c01c801b002e130417e82eb032e0f5c0fb40398092074a011c01b0236008c080809100722ad456e8b37160e2ccc59c836f000e0b341cb40398046040400d811b012212ac24f83f3095e0e1c067803915aa15945644039822e04040998b1915b22c741b780388267045c131860c822f0f741f18bc2819f2b045768ba9162e2e7406783df02f10246255801b0236127c1f98091077503ee11f8b368093006c011816b0091024600d802305c208ec024c2230312169425a4039807200641cb40258fee1fc42c087fa8037008c0808117003601240e5800301f6055c0ad8025018e06741e98b8517222e042e081e7091100960ae8157093e12bc1c282fd05d607cc03c80fb0386024401281e103ce2e42012c15d02ae056c0e287cf0e86239c3278d4306260c5c01280ad1569024617e82eb03e605640ad8ba503ce2c5c43f87cf012204ca0e1c1c3173209b45d241c386de0dd45da419d82ae056c062824102f7184c08fcd3b0c3d03ee0ae8157093e12bc1c282fd05d607cc03c8ae901f62bfa00dc01b0046045e17c82fd09de12d425b81bd05c101d60ef86bc80af055c0ad8d431a720c5c0c083d303b5013e05780b10f01012e3048aac8037127c2578049070a0b6417e82eb03e6072c0ae8159009e0d5400d8ba5176a08ac57f401b893e12bc1c2801b010608b4576401b82ba056c5cc8b8515e20dd40f481170f9e1d0c00d8ac4809305740ab82fd05d60124008802f00960bb2024c0490046072c02b819d02d60f5c1108b9115fe090430981e102f6193a02bc2e10045012e0ae815707060bea024c057005e072c02480230202012a02bc1cb0092008c080805705fa0bac28981f302ba055c03a804a81f72b640f181c50caa180c55640578022012e5568ae915b2001c07d40498092127c257851300ae0e2417e82eb03e6072c0ab815b002a01b40628241023e088c13e81dd00960a240f382390302190c6a081c284732e145c4842716a1077624f84a50d6d047e12081e70396071432786551a72358c10d8d7d00762e1420d818680930bac01182f904ae375a011c1cb093e0be40ae815702b20bcc25782fd05d6056c0ee82670d82013c001802f09d612d4022825f036e09cc19b831f097a0c6c06384e70986012408f81e709560be424d8239004627dc4a689f909922b2a11cc2f905d6095c0ae815706e20bbc5dc823913c1047e5bd8ad117922e44004811e84e713ac25a84ab095e0cfc138c4d504e1008e0ae815b0f9e1d0c011894c84bf12ac2578dc904bd09c62dd81a6809705740ab8285009501260248ae484db0db41b88aec84d712e4346426987f6071208fc1e1023d099e17e82f3163d098617982fd06ca077212fc4bb067d093624f84af097212dc1c54247859e2bd211fcb4501062b72024caff155a2ba40f18048845b08ac57f8ae903c60db4315422b86de020c31581e11721087e2cf8570841f11fc1f84189831208820cdc3d10ae905260cc820f0335051e261823f09020eea065c1470292003406541a78966142205ec3c70771001605e800480d3069c197806881a309a4068417d83c605f210ec5bb09d60c0c2d4847b08a210e2109c2250852088a0a1c1430cdd064e00982550325050611d82210282088a020c041076d082e197867a80830c34187804107710656186830b080e0652104c56518a1061625c84b4805b001c016408d8b9a0232032c01500c901ce27980728237004c0c241038236040a085c063083609f4093810a840b16ec2d340eb86f203aa101c5bb1b790496213836d024908062dd850883f3109c1a4416d8b760c0c2d4816d05d208fa0f8c44b1af9) (q (ReplayFast.packedGroup 6 0x572027c4eb096a13ac2dd850b0ade134c02785ad02da16a2027c18503da0a8413e85bb0ade13ac28584d3009e0f4c10185490b1e09d427a81890836114c2d180b3076e086c14482870046156c108821901ba032c064808f00f2021c0388c55194e328c6448c2f029a079c32786550abe0d0c2be84cf064a147c07880ef07f20e342c681110119021e1e980cb0b7615bc0f6827509ea021c038c49b07ea1054038408f88a611e46f24087876e032c03c80c9185e315465381e70f8e276c04a887a80e3021c05880af0f1a1e243b580710f31021e06c808708de02b40b587e90fda1fe42e6838d01a1021e47c88f7120601c6235838d0b9e0342027c4eb0b76142c2b781ed04ea013c063868c809f080c27585bb0a160e942b781ed0b2e013c17882a109ce03d42d4404f83da16ec2b784eb0a1606140c484b50b7615bc20584150832165c1fa820308a613ac28583a503da09d427a816d0b5202cc038802302e2013c04e84e70592144c0438a87151227144ff8a4f105222ac5388a2b12560a7c0ff844f011d021e06980bb010e22c445988a10ef221d444088a71116215414e81ff011f0e3412e808e810f054404a880b106620c440e85cd0b66038c381407183fa085c1088219010e034c0388a55139220c44cc88b104ca00a414d8095045101c62e785b30dfe1c04382857305520f04038877910ea21b44408153053a09940fd82c1116501c604a880b0e2e1ebc1cc8070810f2a1c0aa8a89138a264c4ff88291156173c14e8265058219c4043418984ea13ac096830305960a84011855d0ab6126c24c81d4830b08f40f640d38892111c45840bb87821a9c05d8de90e0616cc49880d3152905b627585bb0a16168c294816c8297109c0a54183846608dc0114147886e19f42f48289020a15b433385ab05a213bc0a340cb88fa032a0bcc3710c96061a032c33700c9006e2dd830b0406006c28441738b76142a0b7c1e70c42196c122416b8ff602c43cd415582aa0544392415d8b8a126c17b84e6808b13cc15582071b120e7c022415b834a03b20acc4110ad609bc110412d89d6081208bc42702590196194832700ca045a0abc329041e0c9a029c3a500a5053e11e8220828b08f41118173044105062b28c04823f310408ec5651885046e6d28d630bc5013e150804e822f11fc029404d80660132022c4f3008a0c142188350822b18841ba8234821b086c32840fb8982133206ac32f01aa17fa076c14502cd03ae12a818e8183030430240e388e20e3435f40d182a2113c3568086815709ec20c8dd4813b0a841638022810b12ec03fc01304aa00fe01f84b480eb06a40a7860080e7325464c83db192d01c6013808a80830f2c020405f8982017c18484790049019e31681291b7501961ce833d0615015e1e480408007000c0a0405380060652020c0030081013e00180d0809b000c039404b80060272022c003063900fe00181e4803b000c00e403d8006019201dc00300a500d6001803e804b000c01e4023800600d200dc2150369000e0ac815d022a000c018801b0099000e03f80030792000c1de8023009601140128ba9173a2d4c5cc83df01bd00960228117093e129421c803b04fa012c2f785350caa350c03a8025009605740ab839706d6170457a865900f1009602580df00e1000e2558003093e008c1f98025076a013c5d485651739013e022804b022e14d46a18188804b12ac001849f00460fcc252811c8047008c02784b5004a0212027c02305f2130417e84b9037a05bc03f801a804b12cc0c6801a8047127c00184ab00460fc417c82fd00ce06dc1eb82f905d6000c12b849f05fa130c0f980ab05ea038c01280ed01d6145c027402589560be424d82eb093e130c022802505a62774518896b0a2e13245e4402589560be424d82eb093e130c0ab802511c2241448085170b022f52012c4ab05f2126c022815b015a015c01287a309922f32071c04502ae056c07186a105a902ae25782fd09ae09ac273404f808a055c0ad804f015503ae02280eb172103b6022815702b60b4c05880af0f3503ae1258bd481c701140ab815b05aa02c40578794809f01140ab815b009d019e24f80030956008c1f884a505fa0bac26080170c620434071803b0872019c07581f681c7127c00184ab00460fc4260801705fa18c417c81bf0332086c25a82f9093e000c25583f10c62126c10f402383a612ac17c80e30b3a0f242b780230935038e25a84ab05f2061424d800305d6130410985a11a9101b61b084ed0a11012e025806d01c62aec0058ab081c701b417c82f305fa0bac004800706cd01b611d806c81af0d5404940ab91d202ac3e940cf8356078c29a827d1ac1031e269849a818b12ec346409f83ce368a022c09f008a0d540ae8159019d027e022835500660b92022c003008a01fc59b40458682006c02284b509de13ac06b802f013e167c2ce803a808b000c1a0801b0956127c17c815d02b212bc02280d70c4600bc5958add018a0d1434886991a8634e42f980c7097e12dc25e8b2f16660e1c5a4849b062e078430f858513f1031e0018add093e055c0ac84af168a0e240f388e710fe038c0e440458036011401780d6818b000c1b78371166612f45a2409f80062d0459b8add093e12bc17e82eb168a03ec1c484d703ee0dc40f3838e80ef09f40e3406d82b2) (ReplayFast.packedGroup 6 0x159460b4043809e022c07984ef015a15946df8042816b358c0fc40439a2e010c68940ad80161a3425e8565015a31f2045c0b5011600242b28c268117109c004803703d20dc40c58691025204bc6c88d39068601843588d7d0a420e6c0d0819f01161594127860a816b01140a2800b026902be1358c0a809f013c07180a1188e033c62584ef0002072c0e781531891025e0d2863d0c8e025c0b3404f809e011407180af0aca028462640af82a214ec34c856503f20db40798c50812b1594691404f81ae038c62080b5188e013c62481cf0255013e06b804501c6310405a8c47034a038402780950b7602bc0ac827d189615c469982270b72193205ac26b1892073c05a8bdc81af038c0ae80d7023a04342b283d7189a03bc62840d781c601140a880d702390576071815d023a0da427583d700350576135811c81af035c32440ad829e08f42dd80ac82a31594622405f8bd2017c082413383c2096a091c56519e102f6005800917d5029e61380a38caa191c0f180bd1a6500e600481a30bde191c0bf82410442089c01c40898aca2fc203bc56517c101662b28c4c808706940a84035896e3462019c033040e0d8c155803506b900ce01982071b120aac02c8088804b15b42d3400d80ae028c00e8025008600342b28cb300ee333425f8cb680ef159403b800b014d02ae1b48202814f3324050c1a50a6a353469c8097844e0c04359400d812e32c40ae8cc71982001462f800b014230c40538bf9001a01a464440a7935630c204bc1690aca333425e8cba8087015c051801d004a025c0218565196604cc03bc565000a319a02dc36d0245010e1b684b31962016c65a8cc7000a317c00580430752322412a80770396073c66181730422085c0c9405b99820db40f180ef0156016c66181cb0a9205ca04bc0a3003a058c2b280971976130465b4097999232cc0538c670016025a053c14f047a02b42dd80a682c7015c00e816300ae32c40518cc102d6015c0518cb1009e16ec0ac8571044e00e45fc416b81de330a0b4ccc5097a32e20b1ccb5098232e20aeccb5097e331209dc3690035029e0778cca81430dbc050868903de162c18b40a380ae007425d80a7004a007425b84b900ae04ec0518ccd1976331c1b68133007a319a099c36d0016048e6bb83af072d028e00e84b700ae048c09980a30049048e00e84b900ae048a04ec3c9013904ce2b28cc481470db40f180a30745048e2b28cb88147162c2c4816281370f8c091403d87a21a2c187832d06aa026a011c3e30c190076346801d096a04cc2b28cb31996319c0058614803b028c012801d004601fc01e8cb1198e32246d884b5198a04cc1b68c5f00160ea201ec07f096a0f2401e8d9e8047007402b8cb8803b028c3468023003a330c0e78bf900120002011ccb1003b007401141538aae05ca09ec1cb0bf104ce1e8823d0cc208c2088c133069103be0e780aa80bf090402f40d18022019205ec27d1aad025e22580968157078c6bf864f1a721b0a051c0a300ae029e09e8cb4814b03bc03b40a382ba028c3468ccb1b6233340e78d7f0c9a18dc3128bfa814705742b2805717f2068c3468cc31b6233140f1817d1a7605da04ec3b9076e106c1e98d5e80770f24088803a810f073c30e404b89d608cc0c1855d009605ca03bc221044a089c03b405f844e0272021cce301a10016047814f047a0f4405280a7061e02ac0218004804b00942b28cbe807b074c23b859d085a0fcc2b784a7010d009602b8cbc8047367c1f383e50792054c0888024803b12e400b803f04a2094c02f83e7014600f400e842f017a00941d081b9004608dc14141639a6e0db4222413b827632c205ec42d01790576659856500ae32c2011c0230366095a043c477010d0556276850e81230e9c0484153836211540e94151839e1912088c3330619017e26083b700be0eea050cd97014104362b28c4e80ab191c32a805482070f44047823d0156029207ac1cf02c503c60e7861702d1017e00b805e81df09040f540d183060342076c24103dd038e0f085ef0c8e0604120834b044901be274806e81bb00c408140d986e2079c6cd40d386ea0962068c2830442094401140cb8aca30ea064c56519a90226044840f06fa0092063c007180502ee3198060816f0b9c0df40b3839e05ba058c37102dd02be25e86b4815b15c42bb841104dd027600481a301d9017e22881d900bd025610e804e808b00cc022405f802e017a047c23d0335019625c80648053350c0148314810f102c01240299a72378405b802902fd01ce1b7867a80e301cc0388cf507ba33fa038c3df07c633ca027c5bb03da15bc13a804f054e01c410a8023050e13ac2dd85a90b8e021c26984b4810f139c253849a80e307b42dd84eb010e011c08680710449023624081c080e3013c2dd856f03da09d4038408783da16ec2b78275009e01c42dd84eb0a12013c0f6856f035a09d4043849b093212842d68365076e10e408282d10095021e2dd856f03da09d4275804f00e216a203cc21509cd01c6143804a809f13ac2dd850b0ade013c269868c809f07b42dd856f04ea126c2dd8499040601c4096845309d616a402783ab05120d9421c4071840613ac2dd850b074a15bc0f6807108a611ec012859702da12d2038c20309d616ec28583a504ea0c0c16582a1004615742ad81d50932)))) (q (q (ReplayFast.packedGroup 6 0x334c61b8c8f19da30040038066806f017c0648085019d00a6034805f008a00a46378cd3186e337c6008371000e013c01e8cb08053144c02f8069008a012c04480c9019e02a4014807d001a01546b180368113334463680a117fd01a62898d6b0095017e022851300961304346808900d230046378c3719be33a4003805e80d3130404a801d0aca30ec67280690295025600b81ba805f005c260833700921864313815708fe00bc34040898a26012c00b89aa810b159403440298b8600a2028c4c104aa03ac16b81f48097003c020c0e519b100fe635800717f900a60448bf28043011400a8cde8033032c61b400f80ae003c6758123001f0064022809d17fe00fc0208029191a31b400385351a8633941f180d30c1a184461a824119c2003c010403f99a2028c020860318d900a603f84bb0082338463680071b42025a010c4bb007d0066014801900420144669403d824204140768c36804330041b68021191e012c01e8c6e8097001c1d48cec804330041b6803d18de001c105808519cd0066014804500320db4025800d01de159408386911a8634e41898cd5180a00840be404b814a0db401e804a806300c404a404b98d231cc1ed85fb009502962b28cd50142301200cc029008a0294053801906da00f200cc36d17ca314c2098019024a01f4006800f0375029e1b68565014e001c60240a78826324a052c255014a053c09b40a582420954042822504fa02940038140814b0db404f8bdb041630e2014c0450051018602281d680330dd40f3801901fa370403040a1800e033a04bc32f0bb902560c3837103ce042c0a64015802a00446734093829203ec05b81f48113001c629407d80fa03845ed407d8012001c6144069980a001c6394067849607c2031c1cf0161017e32f85e480a7005c021c5ef0073073c31e865502ca17b40bb403586c20552008c15f0021006e275801a805f0cdc0298648802b0044676803519d600e461b837103d200bc0228055022209dc6b1841b00c2018c074807d024e0d540218c8f002a06ec00681791a660404327824106860334122812d19d1010e022824b00ce187407b800c807335ac017403587ae00be0088ced19b200d4647801119b204840174035802201a4600402f986e00ae08d80548053075c66f40118056015c05480290022002c004810317d500460088029014200e2015c057011200a4008804300be328c0d2802f17ee00241978035012e072c0e78579194a00ac1b480e6807300e460c4089808635ac008805f193a2fd400480a0810f1a342dd8559034d0206275813a805300a4023c0090016001404440298102004402280a1008e14d430a808707ba036c1968093001a041412080290d82307a049c3dd0126037c1aa83bd060d021e2f78647014200440218d6b181e068c6a38d128103020405080090016017c0028be2810300440218121021d017e0908042808f159468f40118022051c002804300220114023800b001203442f38be917d62f9c5f1810501e60f74120804b17dd011e0088105051203cc02f80470c2a033c6114047808e04aa037c2270bd1012e1b681e3066900460258011008a010c02b800901a230340798c13183601461b680a300a236941aa8313065a0c2a025c0570095014606b86788097004407980cf0072306a01ac1a30149004600880050012002c022800d00862fa46b58be7016a03cc5f74011808a00340288011016a185401a80f30072308a01ac09306aa109c6bb836b0bde19542b280350072029a01ac081027a01ba008c051008a00342138043006a03cc04380110095021e06780598c2a345201ac26b0d1a159406780348097012c31340518bde028c02280f30129012e1b58d76808701640228043001a012c08282890376014400480e080970114021800d0bd20414120822705120164004800b009606940bf86470c7e18dc19181cb01ea021c05581bb00a22fb2055cd6301c5021e02280ab01b90146060810880970114021800d020a0904144805900960144005817b039e08c46434051820a09040bd81cb00620da4028820d16e1012e0228043001a016405781050482002402581e101e6021c02a8d630236308c07483550c923042057c105048200240058129015e078404380dd8512041406e8c8082530a240828c7f01bb04240dd80c181ba10cc06040af83c213ac27a8105048202bc0c086470c8609dc6a0845f025219cc60a411d89d6080c0b983550a920922071c303045e080a02cc0e3008a010c00685e9020a051c1138241023a01640ad8c4680b3038c0228043001a041412085e9044e056c08e8058825b0c0c046812c825f152419240e3809603cc0718045008600340a38131025e312a098c0e3008a010c0068209025f17a4113805f03c603c45ef404b808a010c0068289020a012c2f4412b89d616ec328404b89d6012c2dd82d10b5104a61ba814d0c420c940308525056e07340e88143050104760228043001a03b408240ef86da07e2074c3710689010e02b804281c3002c5ec404f83c204cc6d180e91aed010e027804301c2002c0028c2a81c3010c027800b000a04c205ac36d016a028a06bcd63014502b61b7803c8087013c021808b8012002c0028bea8087013c021808b084e0dbc0f080ac811701140278009011502b6134834902c21a4469c83ac8117) (q (ReplayFast.packedGroup 5 0x4e02b8013002e33640068cd3008a337c00a80f30c9233ac1aa8036802f0034064801301ca0f5c0028055009a17ba009c057001a003c0098cd3008a337c079801480270034064802b00c1003602b8c7500260064009800f00820254009804b002600c4006802f00a2013c1208251003e01742888017000a007200fc3d301f2005e0478025009a005a00ec025007632441ef8cf0802f02e4648401380ae005c0098009008e02f45ee8045015a304a009cc75006a005c009801d018a020200ec01d0c2a312200ec01f003a00e200fc5f5013209f41138119013e349a00ec01d1a3a026c695401d86ea0ea400e4013806a004c00b401d983a007c694401389e6012401484f30092004c6258c49004e2f72009c4f30092007401c8013017d00e66528ca7003e2fda00ec53b0d1217bc01c865507c6007469540398226177460d832f1a4900d663a8017008a159401a8c5100b6311201ac03f018a00e401a8c16807f00e46918d1f00ce305a01cc36f022e104c006805b0be232b201acd23003e348200ec1e706ea05dc1898d2d065e309200bc01d002e002c01a800518f500d60058565000a31f200bc01d0012005c03b8bdc802f31d400e808b002e0074260868d001201940c68565184e305c61080631849007600e811f003a00bc01a8c4709821a3462480ff17b900d6260868d021a13040294031802e02fa00ecc75008a007425d807f0d1a00bc0188d111a0a326c68781e702ea03c4037800c806301fc0c8803900620162017c4bb00fe00ba00ec045003a00d46888d0d1a0a017c01f40358bca00d42b28d0b00be346201ccd090272341a01ac5651a16346432f8d16803b130403f868d007200746538ca31942018c652401d89821a3400b8035003900e6027824109821a3403f80170072005c2608565008632aa01cc68d003a14d405c806b07be079c6988c2701fe34ba01ac5ef006a00e46934035827205d468d401d83760072014c5bb00da024401a40278052311a00fc1cf0c420454034864d004e007a034c37503ce02ec3104033896600ca033c3750415017e275837103ce04740e586210106193c1aa8343025e080201fcd111a1e00fc059404f802e1304049818e809b0094063802518e100fe09f8c40807b009466d4035806a01e4036403b804a33aa014c32f00e90096014803b0a26003c012803d199d0096289800f005200ec0a38caf0d2a30cc061804d19ae0094645803f02e9009628985f500fe0264211827d011a12cc06c841b004a0ee201ec513005200ec007803f019d00c62f781750a76179432a800d0d3236e4018403780aa358c074402980d2017c014803718de) (ReplayFast.packedGroup 3 0x36c0908c988043000c25f80c90021007e3608369061e103c25e84b7010e0cfa00ec5650023004400e801f0016000c00a401f802212fc0028c76803b12fc00884b719f612f46798033003e01c400e85dc803f33cc67d8cf7003e048461e401f80e600761978c068023000c25b8011004100662b28cf4802f159467c40138aca3402007c011000e000c6b58012800f001c00180110025001e008800500ae000c0078121002e03cc2b28003000e301200bc00319da31bc66c8c8f002e3002003c00319ba31cc6498cef000e01ec01640178496008a007c00f00790056669800d8d2a0032009c013002a015c61b40158196))) (q (ReplayFast.packedGroup 2 0x600580008013000c00640078012015c003400989d612d4138801a800f36c400484bd000d002601984bf003e004400480138aca340a004c4bf096e004400984bf0022005c25f84bd0022002400c8565187e12fc010836f039e03546044009897e004425e8019004212fc25b8011003a3404604832f0012) (q (ReplayFast.packedGroup 1 0x240008003001e015c00a800d01910006003800500ae000467e800786d2001c3604005802600060e7800b0aca00140008c788017015c0e7800518ee) (ReplayFast.packedGroup 0 0x1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22332 : (runProg 6 (evenMask 217) (s22332,get4 s22332 0) p22332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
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
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h57 h68 h70 h73 h89 h98 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u6 := (R u70 Z247 70)
  have u85 := (R u21 Z1042 21)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u114 := (R u122 (R u113 (R u98 Z2556 98) 113) 122)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s22332 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z5006,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1209 32),Z5573,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2259 48),(R Z6799 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3352⟩,⟨⟨Z360,Z5109,Z360,Z360⟩,⟨(R (R Z1489 u25 25) u61 61),Z5835,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R u112 Z2433 112),Z7267,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3620⟩,⟨⟨Z664,Z5255,Z664,Z664⟩,⟨(R u96 Z1657 96),Z6156,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7621 u123 123),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3877⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5376,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2020,Z6414,Z2020,Z2020⟩,Z3005,Z4923⟩⟩,⟨⟨⟨Z157,Z5032,Z157,Z157⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5671,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2304,(R (R Z6872 u68 68) u123 123),Z2304,Z2304⟩,Z3437⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5151,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1546 96),Z5871,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2477 112),Z7370,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3677⟩,⟨⟨(R u70 Z714 70),Z5274,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1800,Z6212,Z1800,Z1800⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7810 u123 123),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4757⟩,⟨⟨Z991,Z5416,Z991,Z991⟩,⟨(R u112 Z2064 112),Z6580,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u125 Z3141 125),Z4939⟩⟩,⟨⟨⟨(R u70 Z281 70),Z5057,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1360,Z5743,Z1360,Z1360⟩,⟨(R u48 Z2351 48),Z7138,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3500⟩,⟨⟨Z555,Z5193,Z555,Z555⟩,⟨(R u32 Z1581 32),(R Z5994 u68 68),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2617 113),Z7468,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3763⟩,⟨⟨Z766,Z5309,Z766,Z766⟩,⟨Z1871,Z6274,Z1871,Z1871⟩,Z2835,Z4812⟩,⟨⟨(R u21 Z1044 21),Z5486,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z2159 u58 58),Z6640,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R Z3235 u61 61),Z4960⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5074,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1425 32),Z5792,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2401,Z7196,Z2401,Z2401⟩,Z3536⟩,⟨⟨Z618,Z5223,Z618,Z618⟩,⟨(R u32 Z1635 32),Z6110,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R Z2675 u114 114),Z7540,(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3830⟩,⟨⟨Z895,Z5347,Z895,Z895⟩,⟨(R u98 Z1956 98),Z6334,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2891,Z4894⟩,⟨⟨(R u21 Z1160 21),Z5531,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2208,(R (R Z6746 u68 68) u123 123),Z2208,Z2208⟩,Z3319,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5014,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1218 32),Z5582,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2273 112),(R (R Z6816 u68 68) u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3388⟩,⟨⟨Z378,Z5127,Z378,Z378⟩,⟨(R u125 (R u89 Z1511 89) 125),Z5842,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨(R u112 Z2437 112),Z7300,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3651⟩,⟨⟨(R Z669 u73 73),Z5260,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6174,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R Z2781 u114 114),Z7772,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3881⟩,⟨⟨Z971,Z5381,Z971,Z971⟩,⟨Z2027,Z6422,Z2027,Z2027⟩,(R u57 Z3012 57),Z4927⟩⟩,⟨⟨⟨Z161,Z5036,Z161,Z161⟩,⟨(R Z1328 u25 25),Z5686,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R Z2316 u61 61),Z7039,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3451⟩,⟨⟨Z512,Z5167,Z512,Z512⟩,⟨(R u96 Z1557 96),Z5895,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2482 112),(R Z7386 u123 123),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3708⟩,⟨⟨Z735,Z5288,Z735,Z735⟩,⟨(R Z1815 u97 97),(R Z6228 u123 123),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2818,(R Z7825 u123 123),Z2818,Z2818⟩,Z4763⟩,⟨⟨Z1005,Z5427,Z1005,Z1005⟩,⟨(R u112 Z2076 112),(R Z6594 u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u125 (R Z3153 u121 121) 125),Z4943⟩⟩,⟨⟨⟨(R u70 Z289 70),Z5061,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1379,Z5749,Z1379,Z1379⟩,⟨(R u48 Z2361 48),Z7153,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3506⟩,⟨⟨(R Z561 u73 73),Z5198,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1601 96),(R Z6002 u68 68),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2646,(R Z7477 u123 123),Z2646,Z2646⟩,Z3816⟩,⟨⟨Z774,Z5327,Z774,Z774⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6286 u123 123),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2840,Z4822⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5497,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u122 (R u98 Z2170 98) 122),Z6658,(R u122 (R u98 Z2170 98) 122),(R u122 (R u98 Z2170 98) 122)⟩,(R Z3262 u123 123),Z4968⟩⟩,⟨⟨⟨Z334,Z5078,Z334,Z334⟩,⟨(R u96 Z1440 96),Z5813,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2405 48),Z7202,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3572⟩,⟨⟨Z634,Z5229,Z634,Z634⟩,⟨(R u96 Z1645 96),Z6118,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2708 113),Z7547,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3859⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5356,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u98 (R u70 Z1969 70) 98),Z6350,(R u98 (R u70 Z1969 70) 98),(R u98 (R u70 Z1969 70) 98)⟩,(R u122 Z2985 122),Z4903⟩,⟨⟨Z1167,Z5544,Z1167,Z1167⟩,⟨Z2228,(R Z6756 u68 68),Z2228,Z2228⟩,Z3323,Z4992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5018,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1236 96),Z5586,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2280 112),(R Z6851 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3395⟩,⟨⟨Z470,Z5138,Z470,Z470⟩,⟨(R u32 Z1522 32),Z5859,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2466 48),Z7316,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3663⟩,⟨⟨Z678,Z5265,Z678,Z678⟩,⟨Z1765,Z6180,Z1765,Z1765⟩,⟨(R Z2786 u114 114),Z7778,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z4733⟩,⟨⟨Z982,Z5394,Z982,Z982⟩,⟨(R u48 Z2039 48),Z6434,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3075 u58 58),Z4931⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z5045,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u89 Z1336 89),Z5695,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u125 Z2335 125),Z7075,(R u125 Z2335 125),(R u125 Z2335 125)⟩,Z3456⟩,⟨⟨Z531,Z5181,Z531,Z531⟩,⟨(R u32 Z1573 32),(R Z5962 u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2487 112),Z7404,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3733⟩,⟨⟨Z739,Z5301,Z739,Z739⟩,⟨(R Z1844 u34 34),Z6244,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2827,(R Z7844 u123 123),Z2827,Z2827⟩,Z4780⟩,⟨⟨Z1019,Z5453,Z1019,Z1019⟩,⟨(R (R Z2105 u9 9) u33 33),Z6606,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3158,Z4947⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z5065,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨(R u89 Z1388 89),Z5775,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2375 112),(R Z7168 u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3521⟩,⟨⟨Z574,Z5203,Z574,Z574⟩,⟨(R u96 Z1605 96),(R Z6014 u68 68),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7493,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3821⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5336,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1922 u97 97),Z6298,(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z2864,Z4850⟩,⟨⟨(R Z1121 u6 6),Z5503,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u122 (R u98 Z2182 98) 122),Z6676,(R u122 (R u98 Z2182 98) 122),(R u122 (R u98 Z2182 98) 122)⟩,(R u48 (R u32 Z3283 32) 48),Z4972⟩⟩,⟨⟨⟨Z344,Z5085,Z344,Z344⟩,⟨(R u96 Z1450 96),Z5817,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2409 48),Z7211,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3595⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5234,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1649 96),Z6138,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2719 113),(R Z7562 u123 123),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3863⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5360,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1993,Z6371,Z1993,Z1993⟩,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z4909⟩,⟨⟨(R Z1195 u85 85),Z5548,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2238 u123 123),(R (R Z6762 u68 68) u123 123),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3327,Z4996⟩⟩⟩,⟨⟨⟨⟨(R Z139 u68 68),Z5028,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u96 Z1247 96),Z5652,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2287 112),(R Z6863 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3425⟩,⟨⟨Z497,Z5144,Z497,Z497⟩,⟨(R u32 Z1532 32),Z5864,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2473 112),(R Z7330 u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3670⟩,⟨⟨(R Z697 u6 6),Z5269,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1796,Z6202,Z1796,Z1796⟩,⟨Z2797,(R Z7792 u123 123),Z2797,Z2797⟩,Z4746⟩,⟨⟨(R Z986 u81 81),Z5406,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u48 Z2048 48),Z6570,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3103 u123 123),Z4935⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5053,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 Z1341 89),Z5706,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2343,Z7089,Z2343,Z2343⟩,Z3489⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5185,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),(R Z5970 u68 68),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2604 113),Z7454,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3759⟩,⟨⟨Z746,Z5305,Z746,Z746⟩,⟨Z1850,Z6266,Z1850,Z1850⟩,Z2831,Z4795⟩,⟨⟨Z1037,Z5478,Z1037,Z1037⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z6622 u123 123),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,(R Z3184 u58 58),Z4951⟩⟩,⟨⟨⟨Z308,Z5069,Z308,Z308⟩,⟨Z1413,Z5784,Z1413,Z1413⟩,⟨(R u112 Z2385 112),Z7189,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3528⟩,⟨⟨(R Z612 u68 68),Z5216,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1624,Z6102,Z1624,Z1624⟩,⟨Z2671,Z7532,Z2671,Z2671⟩,Z3826⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5342,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1932,Z6324,Z1932,Z1932⟩,Z2869,Z4875⟩,⟨⟨(R u70 Z1140 70),Z5511,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2202,(R Z6731 u68 68),Z2202,Z2202⟩,(R u112 (R u96 Z3309 96) 112),Z4976⟩⟩,⟨⟨⟨Z350,Z5101,Z350,Z350⟩,⟨(R u96 Z1457 96),Z5827,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2429 112),(R Z7225 u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3616⟩,⟨⟨Z652,Z5250,Z652,Z652⟩,⟨(R u96 Z1653 96),Z6146,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2749,(R Z7610 u123 123),Z2749,Z2749⟩,Z3873⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5368,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z2015,Z6384,Z2015,Z2015⟩,(R u122 (R Z2998 u114 114) 122),Z4915⟩,⟨⟨Z1199,Z5563,Z1199,Z1199⟩,⟨(R u48 Z2247 48),(R Z6786 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3335,Z5000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5007,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z1210 32),Z5574,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2260 48),(R Z6802 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3357⟩,⟨⟨Z372,Z5110,Z372,Z372⟩,⟨(R u125 (R u89 Z1499 89) 125),Z5836,(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨(R u112 Z2434 112),(R Z7270 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3644⟩,⟨⟨(R Z665 u73 73),Z5256,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1658 96),(R Z6162 u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7625 u123 123),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3878⟩,⟨⟨Z967,Z5377,Z967,Z967⟩,⟨Z2022,Z6416,Z2022,Z2022⟩,Z3006,Z4924⟩⟩,⟨⟨⟨Z158,Z5033,Z158,Z158⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5679,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2306,(R Z6874 u68 68),Z2306,Z2306⟩,Z3443⟩,⟨⟨(R Z508 u73 73),Z5152,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1547 96),Z5872,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2479 112),Z7377,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3680⟩,⟨⟨(R u70 Z715 70),Z5275,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1801,Z6216,Z1801,Z1801⟩,⟨(R Z2811 u53 53),(R Z7813 u123 123),(R Z2811 u53 53),(R Z2811 u53 53)⟩,Z4759⟩,⟨⟨Z992,Z5417,Z992,Z992⟩,⟨(R u112 Z2067 112),Z6584,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u125 Z3147 125),Z4940⟩⟩,⟨⟨⟨(R u70 Z282 70),Z5058,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1368,Z5744,Z1368,Z1368⟩,⟨(R u48 Z2352 48),(R Z7143 u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3501⟩,⟨⟨Z557,Z5195,Z557,Z557⟩,⟨(R u32 Z1582 32),(R Z5996 u68 68),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2626 u123 123),Z7469,(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3764⟩,⟨⟨Z771,Z5310,Z771,Z771⟩,⟨Z1873,Z6276,Z1873,Z1873⟩,Z2836,Z4818⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5487,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R (R Z2161 u34 34) u58 58),(R Z6646 u123 123),(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,Z3236,Z4965⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5075,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),Z5807,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2402 48),Z7197,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3542⟩,⟨⟨Z621,Z5224,Z621,Z621⟩,⟨(R u32 Z1642 32),Z6112,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2676 u114 114),Z7542,(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3831⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5349,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u98 (R u70 Z1957 70) 98),Z6336,(R u98 (R u70 Z1957 70) 98),(R u98 (R u70 Z1957 70) 98)⟩,Z2892,Z4897⟩,⟨⟨(R u21 Z1161 21),Z5537,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2209,(R Z6748 u68 68),Z2209,Z2209⟩,Z3320,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5015,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1221 32),Z5583,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2274 112),(R Z6848 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3392⟩,⟨⟨(R Z379 u6 6),Z5132,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1519,Z5849,Z1519,Z1519⟩,⟨(R u48 Z2458 48),Z7311,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3656⟩,⟨⟨(R Z670 u73 73),Z5261,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6175,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R Z2782 u114 114),(R Z7774 u123 123),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3883⟩,⟨⟨Z972,Z5389,Z972,Z972⟩,⟨Z2028,Z6424,Z2028,Z2028⟩,(R u57 Z3015 57),Z4928⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5042,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R Z1332 u25 25) u58 58),Z5687,(R (R Z1332 u25 25) u58 58),(R (R Z1332 u25 25) u58 58)⟩,⟨(R Z2318 u61 61),Z7046,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3452⟩,⟨⟨Z518,Z5172,Z518,Z518⟩,⟨(R u96 Z1559 96),Z5934,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2483 112),(R Z7390 u123 123),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3710⟩,⟨⟨Z736,Z5292,Z736,Z736⟩,⟨(R Z1817 u97 97),Z6234,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2819,(R Z7828 u123 123),Z2819,Z2819⟩,Z4773⟩,⟨⟨Z1014,Z5428,Z1014,Z1014⟩,⟨Z2083,(R Z6596 u123 123),Z2083,Z2083⟩,(R u125 (R Z3154 u121 121) 125),Z4944⟩⟩,⟨⟨⟨(R u70 Z293 70),Z5062,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1380,Z5764,Z1380,Z1380⟩,⟨(R u48 Z2362 48),Z7154,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3510⟩,⟨⟨(R Z562 u73 73),Z5199,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1602 96),(R Z6006 u68 68),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2647,(R Z7481 u123 123),Z2647,Z2647⟩,Z3817⟩,⟨⟨Z775,Z5330,Z775,Z775⟩,⟨Z1899,(R Z6288 u123 123),Z1899,Z1899⟩,Z2841,Z4827⟩,⟨⟨Z1095,Z5498,Z1095,Z1095⟩,⟨(R u98 Z2171 98),Z6660,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3264,Z4969⟩⟩,⟨⟨⟨Z336,Z5080,Z336,Z336⟩,⟨(R u96 Z1444 96),Z5814,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2406 48),Z7206,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3589⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5230,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1646 96),Z6120,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u125 (R u113 Z2712 113) 125),Z7548,(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩,Z3860⟩,⟨⟨Z920,Z5357,Z920,Z920⟩,⟨Z1977,Z6352,Z1977,Z1977⟩,(R u122 Z2988 122),Z4904⟩,⟨⟨Z1173,Z5545,Z1173,Z1173⟩,⟨Z2230,(R Z6757 u68 68),Z2230,Z2230⟩,Z3324,Z4993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z5019,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 Z1238 96),Z5597,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2281 112),(R Z6856 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3397⟩,⟨⟨Z471,Z5139,Z471,Z471⟩,⟨(R u32 Z1523 32),Z5861,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2467 48),(R Z7318 u123 123),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3665⟩,⟨⟨(R Z692 u6 6),Z5266,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6182,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2787,(R Z7785 u123 123),Z2787,Z2787⟩,Z4736⟩,⟨⟨(R Z983 u81 81),Z5397,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u48 Z2044 48),Z6436,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3077,Z4932⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5046,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5697,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R u125 Z2337 125),Z7086,(R u125 Z2337 125),(R u125 Z2337 125)⟩,Z3460⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5182,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1574 32),(R Z5964 u68 68),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2511 113),(R Z7409 u123 123),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3739⟩,⟨⟨Z740,Z5302,Z740,Z740⟩,⟨(R u98 Z1845 98),Z6258,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2828,Z4783⟩,⟨⟨Z1022,Z5459,Z1022,Z1022⟩,⟨Z2110,Z6608,Z2110,Z2110⟩,(R (R Z3179 u58 58) u61 61),Z4948⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z5066,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨(R u89 Z1397 89),Z5776,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2376 112),Z7174,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3522⟩,⟨⟨Z588,Z5205,Z588,Z588⟩,⟨(R u96 Z1606 96),(R Z6016 u68 68),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2659,Z7494,Z2659,Z2659⟩,Z3823⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5337,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1923 u97 97),Z6314,(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2865,Z4851⟩,⟨⟨(R u70 Z1133 70),Z5505,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2189,(R Z6684 u123 123),Z2189,Z2189⟩,(R u48 (R u32 Z3284 32) 48),Z4973⟩⟩,⟨⟨⟨Z345,Z5087,Z345,Z345⟩,⟨(R u96 Z1451 96),Z5824,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2410 48),(R Z7213 u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3613⟩,⟨⟨Z646,Z5237,Z646,Z646⟩,⟨(R u96 Z1650 96),Z6140,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u125 (R u113 Z2724 113) 125),Z7598,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩,Z3864⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5362,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1994,Z6372,Z1994,Z1994⟩,(R u122 (R Z2995 u121 121) 122),Z4910⟩,⟨⟨(R Z1196 u85 85),Z5560,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2240 u123 123),(R Z6765 u68 68),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3328,Z4997⟩⟩⟩,⟨⟨⟨⟨Z152,Z5029,Z152,Z152⟩,⟨(R u89 Z1281 89),Z5658,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2295,(R Z6865 u68 68),Z2295,Z2295⟩,Z3427⟩,⟨⟨Z498,Z5145,Z498,Z498⟩,⟨(R u32 Z1533 32),Z5868,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2474 112),Z7363,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3671⟩,⟨⟨(R u70 Z702 70),Z5270,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1797,Z6204,Z1797,Z1797⟩,⟨Z2807,Z7798,Z2807,Z2807⟩,Z4751⟩,⟨⟨(R Z988 u81 81),Z5413,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u48 Z2050 48),Z6572,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u125 Z3133 125),Z4936⟩⟩,⟨⟨⟨(R u70 Z275 70),Z5054,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5707,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨Z2348,(R Z7093 u123 123),Z2348,Z2348⟩,Z3491⟩,⟨⟨Z543,Z5186,Z543,Z543⟩,⟨(R u32 Z1578 32),(R Z5974 u68 68),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2605 113),(R Z7459 u123 123),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3760⟩,⟨⟨Z747,Z5306,Z747,Z747⟩,⟨Z1852,Z6268,Z1852,Z1852⟩,Z2832,Z4802⟩,⟨⟨(R Z1039 u68 68),Z5480,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z6624 u123 123),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,(R u125 (R u122 Z3189 122) 125),Z4952⟩⟩,⟨⟨⟨Z309,Z5070,Z309,Z309⟩,⟨(R u32 Z1414 32),Z5785,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2387 112),Z7193,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3530⟩,⟨⟨(R Z613 u68 68),Z5217,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R u32 Z1627 32),Z6104,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2672,Z7535,Z2672,Z2672⟩,Z3827⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5344,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1946 u6 6) u34 34),Z6326,(R (R Z1946 u6 6) u34 34),(R (R Z1946 u6 6) u34 34)⟩,Z2870,Z4877⟩,⟨⟨(R u70 Z1141 70),Z5525,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2203,(R Z6734 u68 68),Z2203,Z2203⟩,(R u112 (R u96 Z3310 96) 112),Z4977⟩⟩,⟨⟨⟨Z351,Z5103,Z351,Z351⟩,⟨(R u96 Z1458 96),Z5832,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2430 112),Z7258,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3617⟩,⟨⟨Z653,Z5252,Z653,Z653⟩,⟨(R u96 Z1654 96),Z6148,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2750,Z7612,Z2750,Z2750⟩,Z3874⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5373,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z2016,Z6386,Z2016,Z2016⟩,(R u57 Z3000 57),Z4916⟩,⟨⟨(R Z1200 u85 85),Z5564,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2248 48),(R (R Z6791 u68 68) u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3337,Z5001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z5012,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨(R u32 Z1215 32),Z5576,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2261 48),(R (R Z6804 u68 68) u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3384⟩,⟨⟨(R Z374 u6 6),Z5116,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R u89 Z1504 89),Z5837,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2435 112),Z7274,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3645⟩,⟨⟨(R Z666 u73 73),Z5257,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u98 Z1749 98),(R Z6164 u123 123),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7769,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3879⟩,⟨⟨Z968,Z5379,Z968,Z968⟩,⟨Z2024,Z6418,Z2024,Z2024⟩,Z3009,Z4925⟩⟩,⟨⟨⟨Z159,Z5034,Z159,Z159⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5681,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2310,(R (R Z6876 u68 68) u123 123),Z2310,Z2310⟩,Z3446⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5160,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1548 96),Z5883,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2480 112),Z7378,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3703⟩,⟨⟨Z720,Z5280,Z720,Z720⟩,⟨Z1809,Z6220,Z1809,Z1809⟩,⟨(R (R Z2813 u51 51) u53 53),Z7819,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4761⟩,⟨⟨Z993,Z5419,Z993,Z993⟩,⟨(R u112 Z2070 112),Z6586,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u125 Z3151 125),Z4941⟩⟩,⟨⟨⟨(R u70 Z283 70),Z5059,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1370,Z5745,Z1370,Z1370⟩,⟨(R u48 Z2359 48),(R Z7150 u123 123),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3503⟩,⟨⟨(R Z559 u73 73),Z5196,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1599 96),(R Z5998 u68 68),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2628,Z7470,Z2628,Z2628⟩,Z3794⟩,⟨⟨Z772,Z5313,Z772,Z772⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6278,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2837,Z4820⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5488,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z2162 u34 34) u58 58),(R Z6648 u123 123),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,(R u125 Z3251 125),Z4966⟩⟩,⟨⟨⟨Z332,Z5076,Z332,Z332⟩,⟨(R u32 Z1430 32),Z5809,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2403 48),Z7198,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3564⟩,⟨⟨Z622,Z5225,Z622,Z622⟩,⟨(R u96 Z1643 96),Z6114,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2677 u114 114),(R Z7544 u123 123),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3854⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5351,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u70 Z1960 70),(R Z6342 u123 123),(R u70 Z1960 70),(R u70 Z1960 70)⟩,(R u57 (R u49 Z2907 49) 57),Z4900⟩,⟨⟨(R u21 Z1162 21),Z5542,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2217,(R Z6750 u68 68),Z2217,Z2217⟩,Z3321,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z5016,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u96 Z1229 96),Z5584,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2275 112),(R Z6849 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3393⟩,⟨⟨(R Z404 u68 68),Z5133,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1520 32),Z5852,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2461 48),Z7312,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3660⟩,⟨⟨Z671,Z5263,Z671,Z671⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6176,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R Z2783 u114 114),Z7776,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3885⟩,⟨⟨Z979,Z5391,Z979,Z979⟩,⟨(R u48 Z2035 48),Z6428,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3018,Z4929⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5043,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R Z1333 u58 58),Z5692,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u125 Z2327 125),(R Z7051 u123 123),(R u125 Z2327 125),(R u125 Z2327 125)⟩,Z3454⟩,⟨⟨Z519,Z5173,Z519,Z519⟩,⟨(R u96 Z1561 96),(R Z5958 u68 68),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2484 112),(R Z7393 u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3713⟩,⟨⟨Z737,Z5293,Z737,Z737⟩,⟨Z1818,Z6236,Z1818,Z1818⟩,⟨Z2821,(R Z7835 u123 123),Z2821,Z2821⟩,Z4778⟩,⟨⟨Z1016,Z5430,Z1016,Z1016⟩,⟨Z2084,Z6602,Z2084,Z2084⟩,(R u125 (R Z3156 u121 121) 125),Z4945⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z5063,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R Z1381 u25 25),Z5765,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u48 Z2363 48),(R Z7161 u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3517⟩,⟨⟨(R Z564 u73 73),Z5201,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1603 96),(R Z6008 u68 68),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2648,(R Z7484 u123 123),Z2648,Z2648⟩,Z3818⟩,⟨⟨Z777,Z5332,Z777,Z777⟩,⟨Z1912,Z6294,Z1912,Z1912⟩,Z2843,Z4843⟩,⟨⟨(R u21 Z1100 21),Z5499,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u122 (R u98 Z2176 98) 122),(R Z6666 u123 123),(R u122 (R u98 Z2176 98) 122),(R u122 (R u98 Z2176 98) 122)⟩,(R u48 (R u32 Z3274 32) 48),Z4970⟩⟩,⟨⟨⟨Z342,Z5082,Z342,Z342⟩,⟨(R u96 Z1445 96),Z5815,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2407 48),Z7207,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3591⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5231,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1647 96),Z6134,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2713 113),(R Z7550 u123 123),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3861⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5358,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1989,Z6368,Z1989,Z1989⟩,(R u122 Z2991 122),Z4905⟩,⟨⟨Z1181,Z5546,Z1181,Z1181⟩,⟨(R Z2236 u123 123),(R Z6759 u68 68),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3325,Z4994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z5020,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u96 Z1242 96),Z5603,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2285 112),(R Z6859 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3399⟩,⟨⟨Z472,Z5141,Z472,Z472⟩,⟨(R u32 Z1530 32),Z5862,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2471 48),Z7323,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3666⟩,⟨⟨(R Z693 u6 6),Z5267,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6184,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2795,Z7787,Z2795,Z2795⟩,Z4740⟩,⟨⟨(R Z984 u81 81),Z5404,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u48 Z2045 48),(R Z6442 u123 123),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3078 u58 58),Z4933⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5050,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 Z1338 89),Z5702,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u125 Z2338 125),Z7087,(R u125 Z2338 125),(R u125 Z2338 125)⟩,Z3462⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5183,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1575 32),(R Z5966 u68 68),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z7416,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩,Z3756⟩,⟨⟨Z741,Z5303,Z741,Z741⟩,⟨(R u98 Z1846 98),Z6260,(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2829,Z4784⟩,⟨⟨Z1024,Z5472,Z1024,Z1024⟩,⟨(R (R Z2130 u97 97) u121 121),Z6614,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R (R Z3181 u58 58) u61 61),Z4949⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z5067,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R u89 Z1400 89),Z5777,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2377 112),Z7181,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3524⟩,⟨⟨Z590,Z5211,Z590,Z590⟩,⟨(R u96 Z1607 96),(R (R Z6022 u68 68) u123 123),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2660,(R Z7499 u123 123),Z2660,Z2660⟩,Z3824⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5339,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1924,Z6318,Z1924,Z1924⟩,Z2866,Z4854⟩,⟨⟨(R u70 Z1137 70),Z5506,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2193,(R Z6694 u123 123),Z2193,Z2193⟩,(R u112 (R u96 Z3300 96) 112),Z4974⟩⟩,⟨⟨⟨Z347,Z5096,Z347,Z347⟩,⟨(R u96 Z1452 96),Z5825,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2411 48),Z7219,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3614⟩,⟨⟨Z647,Z5242,Z647,Z647⟩,⟨(R u96 Z1651 96),Z6142,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2734,(R Z7603 u123 123),Z2734,Z2734⟩,Z3866⟩,⟨⟨Z936,Z5366,Z936,Z936⟩,⟨Z1996,Z6376,Z1996,Z1996⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122),Z4911⟩,⟨⟨(R Z1197 u85 85),Z5561,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2242,(R Z6770 u68 68),Z2242,Z2242⟩,Z3331,Z4998⟩⟩⟩,⟨⟨⟨⟨Z153,Z5030,Z153,Z153⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5668,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2300,(R (R Z6867 u68 68) u123 123),Z2300,Z2300⟩,Z3433⟩,⟨⟨Z504,Z5146,Z504,Z504⟩,⟨(R u32 Z1534 32),Z5869,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2475 112),Z7364,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3672⟩,⟨⟨Z703,Z5271,Z703,Z703⟩,⟨Z1798,Z6206,Z1798,Z1798⟩,⟨(R (R Z2808 u51 51) u53 53),Z7799,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z4753⟩,⟨⟨Z989,Z5414,Z989,Z989⟩,⟨(R u112 Z2058 112),Z6574,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u125 Z3139 125),Z4937⟩⟩,⟨⟨⟨(R u70 Z276 70),Z5055,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5720,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨(R u48 Z2349 48),Z7100,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3495⟩,⟨⟨Z546,Z5189,Z546,Z546⟩,⟨(R u32 Z1579 32),(R Z5976 u68 68),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2613 113),Z7461,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3761⟩,⟨⟨Z748,Z5307,Z748,Z748⟩,⟨(R u98 Z1856 98),Z6270,(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z2833,Z4807⟩,⟨⟨(R Z1040 u68 68),Z5482,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z2136,Z6632,Z2136,Z2136⟩,Z3211,Z4956⟩⟩,⟨⟨⟨Z310,Z5071,Z310,Z310⟩,⟨(R u32 Z1419 32),Z5787,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2389 112),Z7194,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3531⟩,⟨⟨(R Z616 u68 68),Z5221,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u32 Z1629 32),Z6106,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2673,(R Z7537 u123 123),Z2673,Z2673⟩,Z3828⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5345,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1950 u6 6) u34 34),Z6330,(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,Z2879,Z4878⟩,⟨⟨(R Z1143 u85 85),Z5526,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2204,(R Z6741 u68 68),Z2204,Z2204⟩,Z3317,Z4978⟩⟩,⟨⟨⟨Z353,Z5104,Z353,Z353⟩,⟨Z1466,Z5833,Z1466,Z1466⟩,⟨(R u112 Z2431 112),(R Z7263 u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3618⟩,⟨⟨Z654,Z5253,Z654,Z654⟩,⟨(R u96 Z1655 96),Z6152,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2754,Z7613,Z2754,Z2754⟩,Z3875⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5374,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2018,Z6388,Z2018,Z2018⟩,(R u57 Z3002 57),Z4921⟩,⟨⟨Z1201,Z5565,Z1201,Z1201⟩,⟨(R u48 Z2254 48),(R Z6797 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3339,Z5002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z5013,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z1216 32),Z5581,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2269 112),(R Z6811 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3385⟩,⟨⟨(R Z377 u6 6),Z5122,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u125 (R u89 Z1505 89) 125),Z5841,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨(R u112 Z2436 112),Z7278,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3649⟩,⟨⟨(R Z667 u73 73),Z5258,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6170,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨Z2764,Z7771,Z2764,Z2764⟩,Z3880⟩,⟨⟨Z970,Z5380,Z970,Z970⟩,⟨Z2025,Z6420,Z2025,Z2025⟩,(R u57 Z3011 57),Z4926⟩⟩,⟨⟨⟨Z160,Z5035,Z160,Z160⟩,⟨Z1307,Z5684,Z1307,Z1307⟩,⟨Z2313,(R (R Z6879 u68 68) u123 123),Z2313,Z2313⟩,Z3447⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5166,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1556 96),Z5887,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2481 112),Z7379,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3707⟩,⟨⟨Z724,Z5287,Z724,Z724⟩,⟨(R Z1814 u97 97),(R Z6226 u123 123),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2817,Z7823,Z2817,Z2817⟩,Z4762⟩,⟨⟨Z999,Z5423,Z999,Z999⟩,⟨(R u112 Z2073 112),Z6588,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u125 (R Z3152 u121 121) 125),Z4942⟩⟩,⟨⟨⟨(R u70 Z288 70),Z5060,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1377,Z5746,Z1377,Z1377⟩,⟨(R u48 Z2360 48),Z7152,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3505⟩,⟨⟨(R Z560 u73 73),Z5197,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1600 96),(R Z6000 u68 68),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2645,(R Z7472 u123 123),Z2645,Z2645⟩,Z3810⟩,⟨⟨Z773,Z5323,Z773,Z773⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6280,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2838,Z4821⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5496,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u122 Z2168 122),Z6656,(R u122 Z2168 122),(R u122 Z2168 122)⟩,(R u125 Z3252 125),Z4967⟩⟩,⟨⟨⟨Z333,Z5077,Z333,Z333⟩,⟨(R u32 Z1432 32),Z5811,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2404 48),(R Z7200 u123 123),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3566⟩,⟨⟨Z628,Z5227,Z628,Z628⟩,⟨(R u96 Z1644 96),Z6116,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2680 u114 114),Z7546,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3858⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5353,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u98 (R u70 Z1968 70) 98),(R Z6344 u123 123),(R u98 (R u70 Z1968 70) 98),(R u98 (R u70 Z1968 70) 98)⟩,(R u122 Z2984 122),Z4901⟩,⟨⟨(R u21 Z1164 21),Z5543,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2226,(R Z6755 u68 68),Z2226,Z2226⟩,Z3322,Z4991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5017,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1232 96),Z5585,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2279 112),(R Z6850 u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3394⟩,⟨⟨Z459,Z5137,Z459,Z459⟩,⟨(R u32 Z1521 32),Z5857,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2463 48),Z7313,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3661⟩,⟨⟨Z677,Z5264,Z677,Z677⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6178,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R Z2785 u114 114),Z7777,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3886⟩,⟨⟨Z980,Z5393,Z980,Z980⟩,⟨(R u48 Z2038 48),Z6432,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3052,Z4930⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5044,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u89 Z1335 89),Z5694,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u125 Z2333 125),Z7061,(R u125 Z2333 125),(R u125 Z2333 125)⟩,Z3455⟩,⟨⟨Z522,Z5178,Z522,Z522⟩,⟨Z1572,(R Z5960 u68 68),Z1572,Z1572⟩,⟨(R u112 Z2485 112),Z7402,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3715⟩,⟨⟨Z738,Z5299,Z738,Z738⟩,⟨Z1828,Z6242,Z1828,Z1828⟩,⟨Z2822,(R Z7838 u123 123),Z2822,Z2822⟩,Z4779⟩,⟨⟨Z1017,Z5448,Z1017,Z1017⟩,⟨(R u57 Z2095 57),Z6604,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u125 (R Z3157 u121 121) 125),Z4946⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z5064,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨(R Z1383 u25 25),Z5768,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u48 Z2364 48),(R Z7165 u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3519⟩,⟨⟨Z567,Z5202,Z567,Z567⟩,⟨(R u96 Z1604 96),(R Z6012 u68 68),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7492,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3820⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5334,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1920 u97 97),Z6296,(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2844,Z4848⟩,⟨⟨(R u21 Z1102 21),Z5501,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u122 (R u98 Z2179 98) 122),(R Z6668 u123 123),(R u122 (R u98 Z2179 98) 122),(R u122 (R u98 Z2179 98) 122)⟩,(R u48 (R u32 Z3280 32) 48),Z4971⟩⟩,⟨⟨⟨Z343,Z5083,Z343,Z343⟩,⟨(R u96 Z1446 96),Z5816,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2408 48),Z7208,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3594⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5232,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1648 96),Z6136,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u125 (R u113 Z2718 113) 125),(R Z7555 u123 123),(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩,Z3862⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5359,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1990,Z6370,Z1990,Z1990⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z4907⟩,⟨⟨Z1192,Z5547,Z1192,Z1192⟩,⟨Z2237,(R Z6760 u68 68),Z2237,Z2237⟩,Z3326,Z4995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z5021,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1245 96),Z5649,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2286 112),(R (R Z6861 u68 68) u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3424⟩,⟨⟨Z475,Z5143,Z475,Z475⟩,⟨(R u32 Z1531 32),Z5863,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2472 112),Z7325,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3668⟩,⟨⟨(R Z695 u6 6),Z5268,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6198,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2796,(R Z7789 u123 123),Z2796,Z2796⟩,Z4745⟩,⟨⟨(R Z985 u81 81),Z5405,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u48 Z2047 48),(R Z6444 u123 123),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u122 Z3092 122),Z4934⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5051,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5704,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R u125 Z2340 125),Z7088,(R u125 Z2340 125),(R u125 Z2340 125)⟩,Z3488⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5184,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),(R Z5968 u68 68),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2602 113),(R Z7421 u123 123),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3758⟩,⟨⟨Z742,Z5304,Z742,Z742⟩,⟨(R u98 Z1847 98),Z6262,(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2830,Z4793⟩,⟨⟨(R Z1036 u68 68),Z5476,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6616,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,(R Z3182 u61 61),Z4950⟩⟩,⟨⟨⟨Z300,Z5068,Z300,Z300⟩,⟨(R Z1411 u123 123),Z5778,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u112 Z2378 112),Z7188,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3525⟩,⟨⟨Z591,Z5212,Z591,Z591⟩,⟨(R u96 Z1608 96),(R (R Z6024 u68 68) u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2664,Z7531,Z2664,Z2664⟩,Z3825⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5340,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1927,Z6322,Z1927,Z1927⟩,Z2867,Z4871⟩,⟨⟨(R u70 Z1138 70),Z5508,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2198,(R Z6696 u123 123),Z2198,Z2198⟩,(R u112 (R u96 Z3306 96) 112),Z4975⟩⟩,⟨⟨⟨Z348,Z5097,Z348,Z348⟩,⟨(R u96 Z1456 96),Z5826,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2428 112),Z7220,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3615⟩,⟨⟨Z648,Z5248,Z648,Z648⟩,⟨(R u96 Z1652 96),Z6144,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2748,Z7605,Z2748,Z2748⟩,Z3868⟩,⟨⟨Z941,Z5367,Z941,Z941⟩,⟨Z2002,Z6380,Z2002,Z2002⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122),Z4913⟩,⟨⟨(R Z1198 u85 85),Z5562,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2243 48),(R Z6772 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3333,Z4999⟩⟩⟩,⟨⟨⟨⟨Z154,Z5031,Z154,Z154⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5669,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2302,(R Z6869 u68 68),Z2302,Z2302⟩,Z3434⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5147,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1535 32),Z5870,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2476 112),(R Z7368 u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3675⟩,⟨⟨(R u70 Z706 70),Z5272,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1799,Z6208,Z1799,Z1799⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7806 u123 123),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z4755⟩,⟨⟨Z990,Z5415,Z990,Z990⟩,⟨(R u112 Z2061 112),Z6576,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u125 Z3140 125),Z4938⟩⟩,⟨⟨⟨(R u70 Z277 70),Z5056,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u122 Z1353 122),Z5733,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u48 Z2350 48),(R Z7105 u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3498⟩,⟨⟨Z547,Z5192,Z547,Z547⟩,⟨(R u32 Z1580 32),(R Z5980 u68 68),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2614 113),(R Z7466 u123 123),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3762⟩,⟨⟨Z749,Z5308,Z749,Z749⟩,⟨(R Z1869 u68 68),Z6272,(R Z1869 u68 68),(R Z1869 u68 68)⟩,Z2834,Z4808⟩,⟨⟨(R Z1041 u68 68),Z5484,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z2158 u34 34),Z6636,(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R Z3234 u61 61),Z4958⟩⟩,⟨⟨⟨Z320,Z5072,Z320,Z320⟩,⟨(R u32 Z1420 32),Z5788,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2390 112),Z7195,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3533⟩,⟨⟨(R Z617 u68 68),Z5222,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u32 Z1633 32),Z6108,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2674,Z7539,Z2674,Z2674⟩,Z3829⟩,⟨⟨Z883,Z5346,Z883,Z883⟩,⟨(R u98 Z1951 98),Z6332,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2890,Z4879⟩,⟨⟨Z1148,Z5529,Z1148,Z1148⟩,⟨Z2205,(R Z6743 u68 68),Z2205,Z2205⟩,Z3318,Z4979⟩⟩,⟨⟨⟨Z359,Z5107,Z359,Z359⟩,⟨(R u21 Z1474 21),Z5834,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2432 112),Z7266,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3619⟩,⟨⟨Z658,Z5254,Z658,Z658⟩,⟨(R u96 Z1656 96),Z6154,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7616 u123 123),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3876⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5375,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2019,(R Z6396 u123 123),Z2019,Z2019⟩,(R u57 Z3003 57),Z4922⟩,⟨⟨(R u32 Z1203 32),Z5566,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2255 48),(R Z6798 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3341,Z5004⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22332 ok22332)
