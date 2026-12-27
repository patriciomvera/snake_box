import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s35578 : Store4 := (node (node (node (node (node (node (lf 17314168838) (lf 3490073) (lf 17314168838) (lf 17314168838)) (node (lf 97318121824421) (lf 8043681221830785957916) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713432342661) (lf 1157533967831318578) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604055) (lf 8707610882799672016918) (lf 8523604055) (lf 8523604055))) (node (node (lf 95117487743109) (lf 3260747) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583703085) (lf 8043618178033072422952) (lf 7583703085) (lf 7583703085)) (node (lf 114912724082885) (lf 1126015366369067090) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091597) (lf 9076743930354720194596) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 810733705035399300) (lf 3539325) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 101717107859607) (lf 9371900864724097204300) (lf 101717107859607) (lf 101717107859607)) (node (lf 185823505580115) (lf 9076473701182937939980) (lf 185823505580115) (lf 185823505580115)) (node (lf 9150688575524852891828) (lf 9224281861844227407922) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14832345229) (lf 9372026932528314974224) (lf 14832345229) (lf 14832345229)) (node (lf 12685058221) (lf 909815644944941070) (lf 12685058221) (lf 12685058221)) (node (lf 8120901717) (lf 7305658328797149446158) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245805) (lf 134154512400466) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1543577607) (lf 3309861) (lf 1543577607) (lf 1543577607)) (node (lf 1425580) (lf 6862963501421172195358) (lf 1425580) (lf 1425580)) (node (lf 5839052807) (lf 13154394180) (lf 5839052807) (lf 5839052807)) (node (lf 778321) (lf 7453376400973216923670) (lf 778321) (lf 778321))) (node (node (lf 43433863667727) (lf 3391829) (lf 43433863667727) (lf 43433863667727)) (node (lf 32439284441139) (lf 9372062976718496792620) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707800064226900869260) (lf 76974940848136) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17047617742) (lf 7305793449980110340134) (lf 17047617742) (lf 17047617742))) (node (node (lf 10256632915856673923078) (lf 981891932425502760) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076653869361651826838) (lf 9372081016405773746266) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308438262711230532) (lf 7453286323483111211020) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140204310192311) (lf 9076689904751377694788) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 855771900802154638) (lf 9371765728147973521432) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819325103) (lf 891801246972297238) (lf 12819325103) (lf 12819325103)) (node (lf 6241869907) (lf 7305793436785970806798) (lf 6241869907) (lf 6241869907)) (lf 17114783967))) (node (node (node (lf 40133852274697) (lf 3227955) (lf 40133852274697) (lf 40133852274697)) (node (lf 15906218125) (lf 9150404802561591132190) (lf 15906218125) (lf 15906218125)) (node (lf 114912455614601) (lf 13288874054) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810593) (lf 9224317875248083648534) (lf 1810593) (lf 1810593))) (node (node (lf 26939175837705) (lf 3309933) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089973376620322962) (lf 9371846809433940754486) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 113813078204559) (lf 9076545756577952743432) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 9002920926362240368678) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870386419851410) (lf 1144034165206794330) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16711622837) (lf 891801246032773128) (lf 16711622837) (lf 16711622837)) (node (lf 47834326425623) (lf 111060070252556) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410180837560) (lf 9002920943954426413126) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1315079681447624741) (lf 7895918118056491204636) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1056825) (lf 882795697723179044) (lf 1056825) (lf 1056825)) (node (lf 138003676356811) (lf 111060204470286) (lf 138003676356811) (lf 138003676356811)) (lf 3260675))) (node (node (node (lf 900812294652502148) (lf 3547567) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879702671) (lf 8043699237328807100446) (lf 11879702671) (lf 11879702671)) (node (lf 113263389532354) (lf 1062960573539254346) (lf 113263389532354) (lf 113263389532354)) (node (lf 15369543845) (lf 9076599815166644076580) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 16443187381) (lf 8043708259921224646714) (lf 16443187381) (lf 16443187381)) (node (lf 5436416017) (lf 137448081276936) (lf 5436416017) (lf 5436416017)) (node (lf 1675407238955171892) (lf 9224480013630762303526) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 3959660555) (lf 6862900443329807499280) (lf 3959660555) (lf 3959660555)) (node (lf 16845889723) (lf 945844441829752844) (lf 16845889723) (lf 16845889723)) (node (lf 135804116164759) (lf 6124994650483552600078) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144052860663513306) (lf 9224471024023693590598) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 3691372583) (lf 6862999529118679597084) (lf 3691372583) (lf 3691372583)) (node (lf 2105521) (lf 891803996489564198) (lf 2105521) (lf 2105521)) (node (lf 8389369885) (lf 9076897040647423164430) (lf 8389369885) (lf 8389369885)) (lf 3326221)))) (node (node (node (node (lf 13020315780) (lf 3277083) (lf 13020315780) (lf 13020315780)) (node (lf 101716168335497) (lf 8043735265026314502172) (lf 101716168335497) (lf 101716168335497)) (node (lf 125907840311429) (lf 11946696754) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967070935) (lf 7305712376390724501526) (lf 14967070935) (lf 14967070935))) (node (node (lf 112711552835717) (lf 3391821) (lf 112711552835717) (lf 112711552835717)) (node (lf 91882494582086001678942224) (lf 9372026945722454507560) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 130305886871749) (lf 17248977012) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 135250937036836) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954862087519223940) (lf 3473791) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 105015642841239) (lf 9372026965513663807564) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410953375891) (lf 90169349013516) (lf 120410953375891) (lf 120410953375891)) (node (lf 8523817079) (lf 9076743938051301589042) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228112407) (lf 6198808653873847435288) (lf 4228112407) (lf 4228112407)) (node (lf 16980091053) (lf 1062938032275816462) (lf 16980091053) (lf 16980091053)) (node (lf 8120901657) (lf 8707610878401625505806) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513900345131196) (lf 9076861049233799479378) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 9371720695450234617886) (lf 59926403915789) (lf 59926403915789)) (node (lf 113263121064130) (lf 1098986072023400516) (lf 113263121064130) (lf 113263121064130)) (node (lf 1056857) (lf 9002902903167637831702) (lf 1056857) (lf 1056857))) (node (node (lf 81605370723245044522893318) (lf 3424599) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 168229171806259) (lf 9371864819434403758126) (lf 168229171806259) (lf 168229171806259)) (node (lf 1695823) (lf 7453124191697502322696) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 8707745999584586399782) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834835) (lf 963877534855512118) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825639465) (lf 88520082333708) (lf 3825639465) (lf 3825639465)) (node (lf 134705007206611) (lf 9224173754562449391628) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050661371592886) (lf 9224281871739832057924) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 8191210140627843072142) (lf 9371864807339775852568) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819292319) (lf 10805755926) (lf 12819292319) (lf 12819292319)) (node (lf 6376087635) (lf 8707745986390446866446) (lf 6376087635) (lf 6376087635)) (lf 1056895))) (node (node (node (lf 9740205143287027277830) (lf 3391797) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 103915460010125) (lf 7527109338470707314718) (lf 103915460010125) (lf 103915460010125)) (node (lf 972891882211819716) (lf 1157554859894734918) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2105553) (lf 137449020801046) (lf 2105553) (lf 2105553))) (node (node (lf 82209907429036952849072136) (lf 3441009) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11363716799950966136882) (lf 8043744286519220420662) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14966972615) (lf 107761266884616) (lf 14966972615) (lf 14966972615)) (node (lf 16846315731) (lf 8707809049979369701414) (lf 16846315731) (lf 16846315731))) (node (node (lf 10330573028833030774792) (lf 5829855753602429288464) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1531963) (lf 10805641224) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215052822) (lf 115458116829196) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727731871803) (lf 8707809067571555745862) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 99517413531813) (lf 9297870667660967264284) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564857) (lf 11007172644) (lf 1564857) (lf 1564857)) (node (lf 1126021967399051474) (lf 9224281842053018107918) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3350935))) (node (node (node (lf 5033271307) (lf 3260741) (lf 5033271307) (lf 5033271307)) (node (lf 12819226767) (lf 8043744273325080887326) (lf 12819226767) (lf 12819226767)) (node (lf 44535388921925) (lf 1157560357721391178) (lf 44535388921925) (lf 44535388921925)) (node (lf 581671) (lf 7748524313849688014884) (lf 581671) (lf 581671))) (node (node (lf 12147957907) (lf 3187075) (lf 12147957907) (lf 12147957907)) (node (lf 1499191) (lf 9150566947541339553850) (lf 1499191) (lf 1499191)) (node (lf 16174948559) (lf 7231763265011608305676) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028069) (lf 7453376416366379712562) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6107160587) (lf 6715371526736136437776) (lf 6107160587) (lf 6107160587)) (node (lf 4094124077) (lf 1157554856002420748) (lf 4094124077) (lf 4094124077)) (node (lf 135804116066455) (lf 7453160223793056235534) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144052310303523002) (lf 9002956974950468698186) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 100617059377319) (lf 9371765730346996776988) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630403) (lf 945847192018108454) (lf 1630403) (lf 1630403)) (node (lf 14832853149) (lf 7305649325995941199894) (lf 14832853149) (lf 14832853149)) (lf 3408145)))) (node (node (node (node (lf 13221568645) (lf 3440925) (lf 13221568645) (lf 13221568645)) (node (lf 828759099802173604) (lf 9298140883638609985564) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8412670170696942895236) (lf 1157559256599134258) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967038159) (lf 8707664925995200561174) (lf 14967038159) (lf 14967038159))) (node (node (lf 918828891648401540) (lf 3359055) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16174686383) (lf 7527172396562072010796) (lf 16174686383) (lf 16174686383)) (node (lf 130305886871693) (lf 17249026170) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399366828) (lf 7305712385186817523750) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 30238650343447) (lf 963877532842246168) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642742935) (lf 9372026966613175435342) (lf 105015642742935) (lf 105015642742935)) (node (lf 8929188018558074372242) (lf 7453232280287582666764) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986667575) (lf 135251876560946) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375858207) (lf 6862900447727854010392) (lf 6375858207) (lf 6375858207)) (node (lf 4228341791) (lf 1125988427059118094) (lf 4228341791) (lf 4228341791)) (node (lf 14564384921) (lf 7305712371992677990414) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 134156257230956) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 4765048839) (lf 4765048839)) (node (lf 11879686309) (lf 6862999530218191224862) (lf 11879686309) (lf 11879686309)) (node (lf 44535120453701) (lf 909835981346619425) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827037) (lf 111060741341206) (lf 1827037) (lf 1827037))) (node (node (lf 95668115996815) (lf 3408225) (lf 95668115996815) (lf 95668115996815)) (node (lf 102816619585683) (lf 9371765743541136310324) (lf 102816619585683) (lf 102816619585683)) (node (lf 100948774286038799349235726) (lf 6567716504954852261896) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577380161132188794928) (lf 7748524314949199642662) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 100615985488019) (lf 981894683016511560) (lf 100615985488019) (lf 100615985488019)) (node (lf 8120639529) (lf 141303619682337) (lf 8120639529) (lf 8120639529)) (node (lf 16443416787) (lf 7453376395475658784780) (lf 16443416787) (lf 16443416787)) (node (lf 13872528070710125068344) (lf 129755526299716) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 270361) (lf 6346391615862070296604) (lf 270361) (lf 270361)) (node (lf 17114325151) (lf 1098966829831716886) (lf 17114325151) (lf 17114325151)) (node (lf 6107586635) (lf 7453376396575170412558) (lf 6107586635) (lf 6107586635)) (lf 2105599))) (node (node (node (lf 110512261111941) (lf 3359035) (lf 110512261111941) (lf 110512261111941)) (node (lf 1433647) (lf 8043618172535514284062) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 1157559257941311558) (lf 1663051) (lf 1663051)) (node (lf 1876163) (lf 7453232293481722200100) (lf 1876163) (lf 1876163))) (node (node (lf 114908697043081) (lf 3539313) (lf 114908697043081) (lf 114908697043081)) (node (lf 103915996995749) (lf 9372026953419035902006) (lf 103915996995749) (lf 103915996995749)) (node (lf 8191291231262545068174) (lf 9002902895471056437256) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 129753513033766) (lf 2007157) (lf 2007157))) (node (node (lf 119307280507017) (lf 5829873768000938803216) (lf 119307280507017) (lf 119307280507017)) (node (lf 8254906427) (lf 1107974028146950152) (lf 8254906427) (lf 8254906427)) (node (lf 135804250415303) (lf 9224317869750525509644) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204713140467) (lf 129755660517446) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 125905692565637) (lf 6862963500321660567580) (lf 125905692565637) (lf 125905692565637)) (node (lf 1548473) (lf 1157559255659610148) (lf 1548473) (lf 1548473)) (node (lf 6241869909) (lf 9076743918260092289038) (lf 6241869909) (lf 6241869909)) (lf 3514795))) (node (node (node (lf 1155085) (lf 3342663) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 9371927861033094037534) (lf 12819226791) (lf 12819226791)) (node (lf 59929625469003) (lf 1062964971585765458) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722466349) (lf 9076689887159191650340) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14295670931) (lf 3309947) (lf 14295670931) (lf 14295670931)) (node (lf 65424633258023) (lf 9372080998813587701818) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027432081) (lf 78074720927756) (lf 14027432081) (lf 14027432081)) (node (lf 136905641205941) (lf 9002902918560800620594) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1270064574955225098) (lf 7379517363785671557136) (lf 1270064574955225098) (lf 1270064574955225098)) (node (lf 8389107765) (lf 1125988426924900364) (lf 8389107765) (lf 8389107765)) (node (lf 9076770979996205891734) (lf 9224047654872394416142) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727732084797) (lf 135253487173706) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12215238823) (lf 7822257242551085383708) (lf 12215238823) (lf 12215238823)) (node (lf 46734412161093) (lf 1157554857747251238) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353229) (lf 9002749780780306956310) (lf 16980353229) (lf 16980353229)) (lf 3522833)))) (node (node (node (node (lf 1351813) (lf 3522847) (lf 1351813) (lf 1351813)) (node (lf 828759099802157192) (lf 6715371534432717832222) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5839069255) (lf 891820489163980868) (lf 5839069255) (lf 5839069255)) (node (lf 14966972575) (lf 7305793441184017317910) (lf 14966972575) (lf 14966972575))) (node (node (lf 25840603766799) (lf 3227987) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879653521) (lf 8855419034664868462636) (lf 11879653521) (lf 11879653521)) (node (lf 130305886822541) (lf 1126035157578367094) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114734799) (lf 8707664934791293583398) (lf 17114734799) (lf 17114734799))) (node (node (lf 30238650327047) (lf 981891931620196380) (lf 30238650327047) (lf 30238650327047)) (node (lf 7010591510958326464662) (lf 9372081014206750490710) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972369477) (lf 9002758782482003574796) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204444672183) (lf 7453376426261984362564) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86441664369572614550765582) (lf 7527028270378879615000) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228243487) (lf 801729254424723478) (lf 4228243487) (lf 4228243487)) (node (lf 16711885001) (lf 8707664921597154050062) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002893308837950) (lf 137455329034356) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 40133315338247) (lf 3457327) (lf 40133315338247) (lf 40133315338247)) (node (lf 11611185293) (lf 7822239229252087496734) (lf 11611185293) (lf 11611185293)) (node (lf 12101460473106039078920) (lf 945864784204152902) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1826977) (lf 115458787917846) (lf 1826977) (lf 1826977))) (node (node (lf 113261375897743) (lf 3514795) (lf 113261375897743) (lf 113261375897743)) (node (lf 837769598330101906) (lf 9372080995515052818484) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 14027448519) (lf 7748371176069194350600) (lf 14027448519) (lf 14027448519)) (node (lf 1153054011597390000) (lf 9076689888258703278118) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 819742003801809042) (lf 981902379597906006) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12416639129) (lf 747686057956655112) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406084) (lf 9002902897670079692812) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641107641) (lf 9076897070334237114436) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1319065) (lf 6862900449926877265948) (lf 1319065) (lf 1319065)) (node (lf 1056831) (lf 1157560354231730198) (lf 1056831) (lf 1056831)) (node (lf 138003542139091) (lf 9002902898769591320590) (lf 138003542139091) (lf 138003542139091)) (lf 3162371))) (node (node (node (lf 110512261243017) (lf 3440961) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702695) (lf 9371783745845017919518) (lf 11879702695) (lf 11879702695)) (node (lf 1486230763086635018) (lf 945866983227408458) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 15906676933) (lf 9002758795676143108132) (lf 15906676933) (lf 15906676933))) (node (node (lf 7674638256168252833928) (lf 3252619) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 134702322573477) (lf 9298059835337991585850) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448841) (lf 9224317867551502254088) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 9076861025044543668262) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7969822190145161576584) (lf 8043483056850111528976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001394393267) (lf 1157522970164740108) (lf 138001394393267) (lf 138001394393267)) (node (lf 135804653068499) (lf 137448349712396) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204578857179) (lf 9003074066341757288518) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1026919682631049348) (lf 9297933718055750565916) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1515697) (lf 801732003941990438) (lf 1515697) (lf 1515697)) (node (lf 8389369941) (lf 135249460641806) (lf 8389369941) (lf 8389369941)) (lf 3211529))) (node (node (node (lf 42334217707533) (lf 3539273) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719377) (lf 7600878305864728363048) (lf 3288719377) (lf 3288719377)) (node (lf 59928551661581) (lf 1098993766457311314) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639378441399271468) (lf 8707773020082839044132) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 14295441541) (lf 3416479) (lf 14295441541) (lf 14295441541)) (node (lf 93696104730989123407757334) (lf 9298140907827865796680) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728595) (lf 6051207673089068548108) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 111062620389426) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 4093878285) (lf 8043699229632225706000) (lf 4093878285) (lf 4093878285)) (node (lf 12685107381) (lf 1157516373229092878) (lf 12685107381) (lf 12685107381)) (node (lf 5973401673) (lf 7748371179367729233934) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658419772) (lf 9076897073632771997770) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 89462576903014139050622984) (lf 9150422815860589019164) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 178126521434181) (lf 1125991177113255974) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376087639) (lf 7305658333195195957270) (lf 6376087639) (lf 6376087639)) (lf 3375385))))) (node (node (node (node (node (lf 1204357) (lf 3522841) (lf 1204357) (lf 1204357)) (node (lf 101716168335525) (lf 8043699236229295472668) (lf 101716168335525) (lf 101716168335525)) (node (lf 125908377215173) (lf 909824992068845618) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376054815) (lf 9002758787979561713686) (lf 6376054815) (lf 6376054815))) (node (node (lf 95118293082253) (lf 3293515) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670225) (lf 9371864816135868874792) (lf 3288670225) (lf 3288670225)) (node (lf 130306155323595) (lf 15839010924) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091565) (lf 9224317882944665042980) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 954848893111255172) (lf 3359103) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 135802102669479) (lf 8855419052257054507084) (lf 135802102669479) (lf 135802102669479)) (node (lf 185823505596499) (lf 6125057699778824273932) (lf 185823505596499) (lf 185823505596499)) (node (lf 9298262528114529304756) (lf 115460666966066) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 990895282853224588) (lf 9298275985030361579536) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12685058205) (lf 945844441963970574) (lf 12685058205) (lf 12685058205)) (node (lf 5973385241) (lf 7453232281387094294542) (lf 5973385241) (lf 5973385241)) (node (lf 139105067245789) (lf 135254024044626) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 2617319431) (lf 3326245) (lf 2617319431) (lf 2617319431)) (node (lf 1523884) (lf 7527046288075924013086) (lf 1523884) (lf 1523884)) (node (lf 12027664488512367419398) (lf 17248583748) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 761945) (lf 7748524306153106620438) (lf 761945) (lf 761945))) (node (node (lf 81604190059559036492267526) (lf 3424597) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1378133375436881971) (lf 9372080991117006307372) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8707854109071898132620) (lf 6124958618387998687240) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17047617710) (lf 7453367402570055188518) (lf 17047617710) (lf 17047617710))) (node (node (lf 10256777031044749778950) (lf 981891932693938220) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 9076653868811560468630) (lf 9372063014101892137072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307530437) (lf 7748434228663000907788) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144050661371822294) (lf 9224263857341322543172) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 999887088878010510) (lf 8043618169236979400728) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12819325087) (lf 909815645481811990) (lf 12819325087) (lf 12819325087)) (node (lf 6241869899) (lf 7453367389375915655182) (lf 6241869899) (lf 6241869899)) (lf 17114783935))) (node (node (node (lf 40134926016521) (lf 3277107) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390243469) (lf 9297978755151535980574) (lf 97318390243469) (lf 97318390243469)) (node (lf 119310502125705) (lf 13288611910) (lf 119310502125705) (lf 119310502125705)) (node (lf 1777873) (lf 129752439291926) (lf 1777873) (lf 1777873))) (node (node (lf 44533509398537) (lf 3342701) (lf 44533509398537) (lf 44533509398537)) (node (lf 1482805) (lf 8043699250522946633782) (lf 1482805) (lf 1482805)) (node (lf 14966972619) (lf 7305712368694143107080) (lf 14966972619) (lf 14966972619)) (node (lf 16846348531) (lf 9076707902657212792870) (lf 16846348531) (lf 16846348531))) (node (node (lf 1253401) (lf 1144046259834699888) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 909815644542287880) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003799) (lf 9002920912068589207564) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056315) (lf 9076707920249398837318) (lf 2056315) (lf 2056315))) (node (node (lf 160531650773029) (lf 8043492070646436053020) (lf 160531650773029) (lf 160531650773029)) (node (lf 1056817) (lf 891802896977936420) (lf 1056817) (lf 1056817)) (node (lf 138003407855819) (lf 8707773007988211138574) (lf 138003407855819) (lf 138003407855819)) (lf 3293443))) (node (node (node (lf 900812294652559497) (lf 3178821) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12819226791) (lf 9371864810638310735902) (lf 12819226791) (lf 12819226791)) (node (lf 119860459299010) (lf 1098989370558283850) (lf 119860459299010) (lf 119860459299010)) (node (lf 1099008066820014244) (lf 7748515306650433257508) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 14161207443) (lf 3473785) (lf 14161207443) (lf 14161207443)) (node (lf 12685058213) (lf 8043735281518988918842) (lf 12685058213) (lf 12685058213)) (node (lf 7583965201) (lf 5534662810227242549260) (lf 7583965201) (lf 7583965201)) (node (lf 139104664576213) (lf 7305793456577180106802) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6107144203) (lf 7526983229984559317008) (lf 6107144203) (lf 6107144203)) (node (lf 16845856947) (lf 1157540562351046668) (lf 16845856947) (lf 16845856947)) (node (lf 135804653068487) (lf 6567716508253387145230) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144052860663513274) (lf 9224480031222948347974) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 3154436103) (lf 8043591149838238384156) (lf 3154436103) (lf 3154436103)) (node (lf 2105505) (lf 891803994342080550) (lf 2105505) (lf 2105505)) (node (lf 14832853205) (lf 9224470993237368012814) (lf 14832853205) (lf 14832853205)) (lf 3211535)))) (node (node (node (node (lf 9463472261) (lf 3293467) (lf 9463472261) (lf 9463472261)) (node (lf 97318121808009) (lf 8043744272225569259548) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670172896167502018) (lf 17248436274) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967070927) (lf 7453286328980669349910) (lf 14967070927) (lf 14967070927))) (node (node (lf 112711552966797) (lf 3457357) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 9372080988917983051816) (lf 11879702701) (lf 11879702701)) (node (lf 112713566560397) (lf 16510099574) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 137449960325156) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954862087519273092) (lf 3506559) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 100617327796375) (lf 9298276018015710412876) (lf 100617327796375) (lf 100617327796375)) (node (lf 133605092909203) (lf 6567788564747913576460) (lf 133605092909203) (lf 133605092909203)) (node (lf 69827109511255) (lf 9224317890641246437426) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 6375596055) (lf 6862891440528599253016) (lf 6375596055) (lf 6375596055)) (node (lf 16980091037) (lf 1098966829294845966) (lf 16980091037) (lf 16980091037)) (node (lf 14564384981) (lf 9002758783581515202574) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513900345000124) (lf 9224435001823744327762) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764852231) (lf 3424553) (lf 4764852231) (lf 4764852231)) (node (lf 11068316686594672459788) (lf 6862972508620426952734) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 117661167575234) (lf 1157559257807093828) (lf 117661167575234) (lf 117661167575234)) (node (lf 1056849) (lf 9076689879462610255894) (lf 1056849) (lf 1056849))) (node (node (lf 96217938927759) (lf 3539287) (lf 96217938927759) (lf 96217938927759)) (node (lf 102816619602099) (lf 8043708253324154880046) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535523139599) (lf 7748272096877392019464) (lf 44535523139599) (lf 44535523139599)) (node (lf 1657395039200706640) (lf 9076680881059448520742) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 118207768879251) (lf 981891933365026870) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639449) (lf 88520216551438) (lf 3825639449) (lf 3825639449)) (node (lf 14832804051) (lf 7305793435686459179020) (lf 14832804051) (lf 14832804051)) (node (lf 1144050111280234678) (lf 115461874925636) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1318945) (lf 8043744270026546003992) (lf 1318945) (lf 1318945)) (node (lf 17114325175) (lf 17248206870) (lf 17114325175) (lf 17114325175)) (node (lf 6376087627) (lf 9002893891570336563214) (lf 6376087627) (lf 6376087627)) (lf 1056893))) (node (node (node (lf 9740205152083120300038) (lf 3424565) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130303739076749) (lf 7600896314765679738910) (lf 130303739076749) (lf 130303739076749)) (node (lf 7969930299079227113608) (lf 1098987168514752545) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1712289) (lf 9076861016248450646038) (lf 1712289) (lf 1712289))) (node (node (lf 82209907429036952849055752) (lf 3457393) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11363716799950966136868) (lf 9371909859828724056118) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 122609439662223) (lf 7453376393276635529224) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846315699) (lf 9002956955159259398182) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893321) (lf 6198790635077291409424) (lf 10268893321) (lf 10268893321)) (node (lf 4094124083) (lf 17248092168) (lf 4094124083) (lf 4094124083)) (node (lf 119311441748167) (lf 8707809035685718540300) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243499579) (lf 9002956972751445442630) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 95119098552453) (lf 9371657643955939688476) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564849) (lf 17248321572) (lf 1564849) (lf 1564849)) (node (lf 1126021967399051466) (lf 115458251046926) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3416479))) (node (node (node (lf 122891) (lf 3293509) (lf 122891) (lf 122891)) (node (lf 1564847) (lf 8855419026968287068190) (lf 1564847) (lf 1564847)) (node (lf 51132458688581) (lf 1126010968322555978) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 108862657576996) (lf 1941613) (lf 1941613))) (node (node (lf 14295441555) (lf 3219847) (lf 14295441555) (lf 14295441555)) (node (lf 31339772796951) (lf 9298140900131284402234) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027448465) (lf 7305550241306580729868) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028053) (lf 7748524321546269409330) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6107389983) (lf 7379472327789397770256) (lf 6107389983) (lf 6107389983)) (node (lf 4094124061) (lf 1098966829160628236) (lf 4094124061) (lf 4094124061)) (node (lf 9076798002144061571270) (lf 7748308128972945932302) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 9076743951245441122378) (lf 2072701) (lf 2072701))) (node (node (lf 100067236446375) (lf 7379535384781250838556) (lf 100067236446375) (lf 100067236446375)) (node (lf 1663171) (lf 1157540564095877158) (lf 1663171) (lf 1663171)) (node (lf 14832804045) (lf 7453223278585886048278) (lf 14832804045) (lf 14832804045)) (lf 3440913)))) (node (node (node (node (lf 1155205) (lf 3473693) (lf 1155205) (lf 1155205)) (node (lf 792726454291169416) (lf 9371927859933582409756) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8412670172895966150788) (lf 1107983375673507890) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587351) (lf 9002812831175090257942) (lf 17114587351) (lf 17114587351))) (node (node (lf 918828892453732493) (lf 3457359) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879686313) (lf 8043699245025388494892) (lf 11879686313) (lf 11879686313)) (node (lf 130306155323589) (lf 1157559260491448428) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994217999302828) (lf 7453286337776762372134) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 47830836387863) (lf 981891931351760920) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505322663) (lf 9372026969911710318676) (lf 135802505322663) (lf 135802505322663)) (node (lf 8929206032956583854226) (lf 7748380185467472363532) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140204444672243) (lf 137450899849266) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 34636696838159) (lf 7526983234382605828120) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341883) (lf 738678859641421846) (lf 8523341883) (lf 8523341883)) (node (lf 14564368585) (lf 7453286324582622838798) (lf 14564368585) (lf 14564368585)) (node (lf 14093889002893577470014) (lf 135255768875116) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 1122313) (lf 3506477) (lf 1122313) (lf 1122313)) (node (lf 11879686285) (lf 8043591150937750011934) (lf 11879686285) (lf 11879686285)) (node (lf 40136939708425) (lf 909835987185123398) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827033) (lf 9002920917566147346454) (lf 1827033) (lf 1827033))) (node (node (lf 113260302041231) (lf 3440993) (lf 113260302041231) (lf 113260302041231)) (node (lf 133603213631667) (lf 8043618184630142189620) (lf 133603213631667) (lf 133603213631667)) (node (lf 12322848423588720590862) (lf 7231799291609604079624) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16175177937) (lf 108862791794726) (lf 16175177937) (lf 16175177937))) (node (node (lf 118208171532435) (lf 981896882039767116) (lf 118208171532435) (lf 118208171532435)) (node (lf 8120639513) (lf 137449759055994) (lf 8120639513) (lf 8120639513)) (node (lf 14564368581) (lf 7748524300655548481548) (lf 14564368581) (lf 14564368581)) (node (lf 136905775554777) (lf 134153572876356) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 270353) (lf 6420178592157042720796) (lf 270353) (lf 270353)) (node (lf 516157) (lf 1157559254720086038) (lf 516157) (lf 516157)) (node (lf 8255135827) (lf 7748524301755060109326) (lf 8255135827) (lf 8255135827)) (lf 2105597))) (node (node (node (lf 92919001391241) (lf 3350935) (lf 92919001391241) (lf 92919001391241)) (node (lf 1360121175547961382) (lf 8855274911780210950174) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 50033081294923) (lf 1107994370789785670) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990851) (lf 7748380198661611896868) (lf 1990851) (lf 1990851))) (node (node (lf 6493974569610265067656) (lf 3178869) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12685058227) (lf 9372062982216054931510) (lf 12685058227) (lf 12685058227)) (node (lf 5436465229) (lf 111059801817096) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867093) (lf 134151559610406) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416393353) (lf 6198808649475800924176) (lf 12416393353) (lf 12416393353)) (node (lf 8254873651) (lf 1125988426656464904) (lf 8254873651) (lf 8254873651)) (node (lf 119311441649815) (lf 129751768203276) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204713140443) (lf 134153707094086) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 810742502202318980) (lf 7379472334386467536924) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1548465) (lf 1107975679092113444) (lf 1548465) (lf 1548465)) (node (lf 6241869901) (lf 9224317870850037137422) (lf 6241869901) (lf 6241869901)) (lf 3547567))) (node (node (node (lf 15944059559947) (lf 3408201) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745419407) (lf 9372026940224896368670) (lf 11745419407) (lf 11745419407)) (node (lf 59928551710733) (lf 1062964969438281810) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 9224263839749136498724) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12147990681) (lf 3342715) (lf 12147990681) (lf 12147990681)) (node (lf 65424633258007) (lf 9150503904843137646664) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174948553) (lf 8707502790911056789516) (lf 16174948553) (lf 16174948553)) (node (lf 136905641074869) (lf 9076689894855773044786) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1270064576834273290) (lf 9371765723749927010320) (lf 1270064576834273290) (lf 1270064576834273290)) (node (lf 4094009373) (lf 1157562552583929868) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061472918) (lf 6125057700878335901710) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732019261) (lf 137452510462026) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1384489) (lf 7896044218846057807900) (lf 1384489) (lf 1384489)) (node (lf 1459212463857270853) (lf 1157559255793827878) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832738461) (lf 9076536757075279380502) (lf 14832738461) (lf 14832738461)) (lf 3211543)))) (node (node (node (node (lf 1613957) (lf 3178789) (lf 1613957) (lf 1613957)) (node (lf 12550791341) (lf 7895963155152276619294) (lf 12550791341) (lf 12550791341)) (node (lf 4899528711) (lf 909834887673495620) (lf 4899528711) (lf 4899528711)) (node (lf 17114587295) (lf 7453367393773962166294) (lf 17114587295) (lf 17114587295))) (node (node (lf 43432789811215) (lf 3277139) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686377) (lf 9298140892434703007788) (lf 16174686377) (lf 16174686377)) (node (lf 130306960629901) (lf 5239505895649074839560) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114734767) (lf 9002812839971183280166) (lf 17114734767) (lf 17114734767))) (node (node (lf 47830836371463) (lf 878304192522305566) (lf 47830836371463) (lf 47830836371463)) (node (lf 9076653869361651925158) (lf 9298239996915272777818) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51132995625029) (lf 9076545758776975998988) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775308983) (lf 108864805060676) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 105014031999119) (lf 7895963151853741735960) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341871) (lf 1157522970835828758) (lf 8523341871) (lf 8523341871)) (node (lf 14564270233) (lf 9002812826777043746830) (lf 14564270233) (lf 14564270233)) (node (lf 17114816759) (lf 137455463252086) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 40133852209159) (lf 3326257) (lf 40133852209159) (lf 40133852209159)) (node (lf 15906218149) (lf 7896026205547059920926) (lf 15906218149) (lf 15906218149)) (node (lf 114912455614661) (lf 945864782056669254) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810649) (lf 8707809041183276679190) (lf 1810649) (lf 1810649))) (node (node (lf 1187857) (lf 3539297) (lf 1187857) (lf 1187857)) (node (lf 1089973376620331187) (lf 8043618185729653817398) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 114912858267791) (lf 6567788562548890320904) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577896691) (lf 9224263840848648126502) (lf 16577896691) (lf 16577896691))) (node (node (lf 963857191877664914) (lf 1144031966183538774) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16711622839) (lf 801729253485199368) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 9076689873965052117004) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284696) (lf 7748542346939895201862) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1319057) (lf 7526983236581629083676) (lf 1319057) (lf 1319057)) (node (lf 499769) (lf 1125988427595989014) (lf 499769) (lf 499769)) (node (lf 138003542139083) (lf 9076689875064563744782) (lf 138003542139083) (lf 138003542139083)) (lf 3187075))) (node (node (node (lf 756688309946753156) (lf 3473729) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879702671) (lf 8043681222930297585694) (lf 11879702671) (lf 11879702671)) (node (lf 1486237360156401674) (lf 1157540566511796298) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 15906676901) (lf 9076545771971115532324) (lf 15906676901) (lf 15906676901))) (node (node (lf 1237139) (lf 3375481) (lf 1237139) (lf 1237139)) (node (lf 16443154611) (lf 9371846811632964010042) (lf 16443154611) (lf 16443154611)) (node (lf 7583965261) (lf 129751499767816) (lf 7583965261) (lf 7583965261)) (node (lf 1675407239156768852) (lf 9224434977634488516646) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 2080612363) (lf 6198817656675055681552) (lf 2080612363) (lf 2080612363)) (node (lf 16845873339) (lf 882794047046451212) (lf 16845873339) (lf 16845873339)) (node (lf 122609976631447) (lf 9003074034455920082956) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204578857147) (lf 9076861042636729712710) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1368103) (lf 9371720694350722990108) (lf 1368103) (lf 1368103)) (node (lf 1515681) (lf 1157522971909570598) (lf 1515681) (lf 1515681)) (node (lf 6241820701) (lf 137448483930126) (lf 6241820701) (lf 6241820701)) (lf 3178765))) (node (node (node (lf 42334217805837) (lf 3162443) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703087) (lf 7896026211044618059816) (lf 7583703087) (lf 7583703087)) (node (lf 59929625468941) (lf 1157559258746617938) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104396091621) (lf 9002920925262728740900) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14295670937) (lf 3441021) (lf 14295670937) (lf 14295670937)) (node (lf 101717107957927) (lf 9371927884122838220872) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033618231379) (lf 7748308127873434304524) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040563618513108) (lf 8707773027779420438578) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6241361933) (lf 9371864802941729341456) (lf 6241361933) (lf 6241361933)) (node (lf 12685107373) (lf 801729253887852558) (lf 12685107373) (lf 12685107373)) (node (lf 8120901719) (lf 90169483231246) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658288700) (lf 9224471026222716846154) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10920724715757726105608) (lf 9297996768450533867548) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 178126521466949) (lf 882803394304573490) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376087631) (lf 7453232285785140805654) (lf 6376087631) (lf 6376087631)) (lf 3408153))))) (node (node (node (node (node (lf 1597573) (lf 3195163) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 9371864809538799108124) (lf 92919941079177) (lf 92919941079177)) (node (lf 125907571875973) (lf 1157536166854606898) (lf 125907571875973) (lf 125907571875973)) (node (lf 6375989279) (lf 9076545764274534137878) (lf 6375989279) (lf 6375989279))) (node (node (lf 112710479126669) (lf 3342667) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703081) (lf 8855419032465845207080) (lf 7583703081) (lf 7583703081)) (node (lf 114912724082829) (lf 17248911468) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057627309) (lf 129753378816036) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 954862087519273106) (lf 3383707) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 135802102669463) (lf 9298140910026889052236) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410953392339) (lf 7305649320498383061004) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040562678857908) (lf 8707809056576439468082) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1302559) (lf 9372080975723843518480) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 10805690382) (lf 16980091061) (lf 16980091061)) (node (lf 8120901705) (lf 7748380186566983991310) (lf 8120901705) (lf 8120901705)) (node (lf 139105067180253) (lf 137453047332946) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4764803079) (lf 3162407) (lf 4764803079) (lf 4764803079)) (node (lf 1523886) (lf 7895981169550786134046) (lf 1523886) (lf 1523886)) (node (lf 118211393167559) (lf 1062957275004371012) (lf 118211393167559) (lf 118211393167559)) (node (lf 761937) (lf 108861718052886) (lf 761937) (lf 761937))) (node (node (lf 81605370651179753903570950) (lf 3539285) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 168228903354419) (lf 8043600166933097791534) (lf 168228903354419) (lf 168228903354419)) (node (lf 8707854107422429315212) (lf 6567680476157833232392) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16107815086) (lf 7748515307749944885286) (lf 16107815086) (lf 16107815086))) (node (node (lf 10256777044239291965446) (lf 981891932828155950) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3825655833) (lf 9372081028500401651824) (lf 3825655833) (lf 3825655833)) (node (lf 14564368595) (lf 97865930522636) (lf 14564368595) (lf 14564368595)) (node (lf 1144050661371822262) (lf 7748542345840383574084) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 999903581619609750) (lf 7527172385566955733016) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 17114325179) (lf 1157536164975558678) (lf 17114325179) (lf 17114325179)) (node (lf 8255152219) (lf 7748515294555805351950) (lf 8255152219) (lf 8255152219)) (lf 9445881521099733975230))) (node (node (node (lf 40134926082057) (lf 3309875) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304007577765) (lf 9371765731446508404766) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455598217) (lf 17248600134) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105561) (lf 134150485868566) (lf 2105561) (lf 2105561))) (node (node (lf 82209907356971112272592904) (lf 3285391) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339638579237) (lf 9371864823832450269238) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609439694991) (lf 7453286321284087955464) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577880275) (lf 9224281855247157641254) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330573028833030774806) (lf 1144052856904466556) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16711622825) (lf 945844441561317384) (lf 16711622825) (lf 16711622825)) (node (lf 65426780905495) (lf 9076707888363561631756) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827377979483) (lf 9224281872839343685702) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 160532187643941) (lf 8855148809891132719132) (lf 160532187643941) (lf 160532187643941)) (node (lf 96718788214909369626001440) (lf 909817295487451172) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224371956933029675210) (lf 9002920913168100835342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3318163))) (node (node (node (lf 1006739467) (lf 3195205) (lf 1006739467) (lf 1006739467)) (node (lf 11745419407) (lf 8043708244528061857822) (lf 11745419407) (lf 11745419407)) (node (lf 119860593516738) (lf 1157559258209747018) (lf 119860593516738) (lf 119860593516738)) (node (lf 974919) (lf 107763145932836) (lf 974919) (lf 974919))) (node (node (lf 14161436819) (lf 3506553) (lf 14161436819) (lf 14161436819)) (node (lf 16443154597) (lf 8043744288718243676218) (lf 16443154597) (lf 16443154597)) (node (lf 14027448525) (lf 6124958620587021942796) (lf 14027448525) (lf 14027448525)) (node (lf 139104664576181) (lf 7748515314347014651954) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6107389981) (lf 7895918111459421437968) (lf 6107389981) (lf 6107389981)) (node (lf 1126004373065261234) (lf 10805673996) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122609976533143) (lf 7231799294908138962958) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144052860663316666) (lf 115462277578826) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 3691307015) (lf 6863008536317934354460) (lf 3691307015) (lf 3691307015)) (node (lf 9445588753034933305504) (lf 909818394999078950) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853197) (lf 9224480000436622770190) (lf 14832853197) (lf 14832853197)) (lf 3244303)))) (node (node (node (node (lf 1122437) (lf 3326235) (lf 1122437) (lf 1122437)) (node (lf 101716168319113) (lf 8855419025868775440412) (lf 101716168319113) (lf 101716168319113)) (node (lf 7822338331541218279556) (lf 1062947379399721010) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587355) (lf 7748434234160559046678) (lf 17114587355) (lf 17114587355))) (node (node (lf 774704907479523460) (lf 3490125) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879702697) (lf 9371765739143089799212) (lf 11879702697) (lf 11879702697)) (node (lf 130306960629963) (lf 17248993398) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127393965) (lf 9076897052742051069988) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1237015) (lf 3539327) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 9372062994310682837068) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929206034056162730178) (lf 7231871351402665394188) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 69827109511223) (lf 129754318340146) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 4228112399) (lf 8043483061248158040088) (lf 4228112399) (lf 4228112399)) (node (lf 4228341815) (lf 1157559254183215118) (lf 4228341815) (lf 4228341815)) (node (lf 14564384969) (lf 9076545759876487626766) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513899808129212) (lf 9224471030620763357266) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2617434119) (lf 3457321) (lf 2617434119) (lf 2617434119)) (node (lf 11068532865974057410572) (lf 7527055295275178770462) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 117661570228418) (lf 1157560357318737988) (lf 117661570228418) (lf 117661570228418)) (node (lf 663585) (lf 9224263832052555104278) (lf 663585) (lf 663585))) (node (node (lf 113811198713999) (lf 3318163) (lf 113811198713999) (lf 113811198713999)) (node (lf 133602945179827) (lf 9372026949020989390894) (lf 133602945179827) (lf 133602945179827)) (node (lf 43435743043599) (lf 78074452492296) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132188794928) (lf 9224254833649393369126) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 100615985504407) (lf 1144021519950659638) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639541) (lf 111061479989322) (lf 8120639541) (lf 8120639541)) (node (lf 134704470319301) (lf 7748515293456293724172) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445950812216) (lf 9076743947946906239044) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270367) (lf 9372026936926361485336) (lf 270367) (lf 270367)) (node (lf 12819226783) (lf 1062938032812687382) (lf 12819226783) (lf 12819226783)) (node (lf 8255168603) (lf 9076680867865308987406) (lf 8255168603) (lf 8255168603)) (lf 1056889))) (node (node (node (lf 9740205152083657170950) (lf 3359031) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 130304812884109) (lf 7822257243650597011486) (lf 130304812884109) (lf 130304812884109)) (node (lf 972891882211819656) (lf 1098987171535028294) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 9445732885817342951584) (lf 9076897045045469675542) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 79724190736521) (lf 3482023) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622771) (lf 9298140897932261146678) (lf 12416622771) (lf 12416622771)) (node (lf 13893165199) (lf 7748524298456525225992) (lf 13893165199) (lf 13893165199)) (node (lf 16309182643) (lf 9076743931454231822374) (lf 16309182643) (lf 16309182643))) (node (node (lf 14563877015) (lf 6862873421732043227152) (lf 14563877015) (lf 14563877015)) (node (lf 8254890043) (lf 1062938031873163272) (lf 8254890043) (lf 8254890043)) (node (lf 135804250415315) (lf 9002956940865608237068) (lf 135804250415315) (lf 135804250415315)) (node (lf 1702428837122097210) (lf 9076743949046417866822) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 125905692598437) (lf 6862945485923151052828) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564833) (lf 1062939682818326564) (lf 1564833) (lf 1564833)) (node (lf 1126020867820241098) (lf 8707809036785230168078) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3449251))) (node (node (node (lf 5033287691) (lf 3342661) (lf 5033287691) (lf 5033287691)) (node (lf 1433743) (lf 9150566932148176764958) (lf 1433743) (lf 1433743)) (node (lf 59928551710789) (lf 14094180434) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 8707755005684329529380) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12147990675) (lf 3244411) (lf 12147990675) (lf 12147990675)) (node (lf 34638307680279) (lf 9371927876426256826426) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027432137) (lf 7453124193896525578252) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028021) (lf 108863597101106) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 6107389963) (lf 8043555114444149587984) (lf 6107389963) (lf 6107389963)) (node (lf 8389107771) (lf 1157559254048997388) (lf 8389107771) (lf 8389107771)) (node (lf 8191327264458147414166) (lf 82472901722126) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727732084845) (lf 129755928952906) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11678318759) (lf 7527109337371195686940) (lf 11678318759) (lf 11678318759)) (node (lf 1728707) (lf 11141390374) (lf 1728707) (lf 1728707)) (node (lf 16980353237) (lf 7748371183765775745046) (lf 16980353237) (lf 16980353237)) (lf 3457297)))) (node (node (node (node (lf 11074117765) (lf 3490077) (lf 11074117765) (lf 11074117765)) (node (lf 828755251310133384) (lf 9372026939125384740892) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1630279) (lf 1157560356110778418) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 9076599807470062682134) (lf 14967038111) (lf 14967038111))) (node (node (lf 918828892453707908) (lf 3162451) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879686289) (lf 9150503889449974857772) (lf 11879686289) (lf 11879686289)) (node (lf 130306960629957) (lf 1157560360003092588) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135039063399170220) (lf 7748434242956652068902) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 47830433718279) (lf 878288799225069596) (lf 47830433718279) (lf 47830433718279)) (node (lf 135802505322647) (lf 9372081013107238862932) (lf 135802505322647) (lf 135802505322647)) (node (lf 8929206034056095482002) (lf 91268860657676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775538359) (lf 9003074055346641010738) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 52228882882575) (lf 8043492068447412797464) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228309023) (lf 1157515274254319638) (lf 4228309023) (lf 4228309023)) (node (lf 16711885013) (lf 7748434229762512535566) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634616894) (lf 137454792163436) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13745036271623) (lf 3522861) (lf 13745036271623) (lf 13745036271623)) (node (lf 15906250925) (lf 6863008537417445982238) (lf 15906250925) (lf 15906250925)) (node (lf 12101460473106039095364) (lf 909835985037639750) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1827025) (lf 9076707893861119770646) (lf 1827025) (lf 1827025))) (node (node (lf 113261375783055) (lf 3473761) (lf 113261375783055) (lf 113261375783055)) (node (lf 133602945163411) (lf 9371864822732938641460) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858300615) (lf 7305586267904576503816) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177905) (lf 8707755006783841157158) (lf 16175177905) (lf 16175177905))) (node (node (lf 118209782145171) (lf 1144026468625399884) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639157) (lf 725157614459142152) (lf 12416639157) (lf 12416639157)) (node (lf 14832804037) (lf 108861046964236) (lf 14832804037) (lf 14832804037)) (node (lf 136905775554745) (lf 135253084520516) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1319071) (lf 6641539521041959993372) (lf 1319071) (lf 1319071)) (node (lf 516153) (lf 1107974029086474262) (lf 516153) (lf 516153)) (node (lf 8255135819) (lf 108861181181966) (lf 8255135819) (lf 8255135819)) (lf 2105593))) (node (node (node (lf 110511187435657) (lf 3375425) (lf 110511187435657) (lf 110511187435657)) (node (lf 11142112670088899641358) (lf 9150422816960100646942) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1486237360290627659) (lf 1126008766681628705) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16242213058) (lf 91270471270436) (lf 16242213058) (lf 16242213058))) (node (node (lf 7674638256168252850316) (lf 3277173) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702859460787) (lf 9372080996614564446262) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436465225) (lf 115457848393736) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867061) (lf 135251071254566) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14563877001) (lf 6862891436130552741904) (lf 14563877001) (lf 14563877001)) (node (lf 11585104751533025091634) (lf 725157614727577612) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 135804250415255) (lf 134149814779916) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067229371) (lf 135253218738246) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1026915284316102788) (lf 7527046286976412385308) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1548449) (lf 1125990077601628196) (lf 1548449) (lf 1548449)) (node (lf 8389369947) (lf 129751902421006) (lf 8389369947) (lf 8389369947)) (lf 3383707))) (node (node (node (lf 24740957921293) (lf 3457353) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226767) (lf 9372080983420424912926) (lf 12819226767) (lf 12819226767)) (node (lf 44535388872717) (lf 1157554860700041298) (lf 44535388872717) (lf 44535388872717)) (node (lf 1639378441600868396) (lf 7748542328248197529636) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 14295474329) (lf 3375485) (lf 14295474329) (lf 14295474329)) (node (lf 65424633159703) (lf 9371864833728054919240) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027399313) (lf 9002650696090946486284) (lf 14027399313) (lf 14027399313)) (node (lf 139104664461525) (lf 9224263847445717893170) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1270064576834289674) (lf 8043618164838932889616) (lf 1270064576834289674) (lf 1270064576834289674)) (node (lf 8389107757) (lf 738678859104550926) (lf 8389107757) (lf 8389107757)) (node (lf 9076798001593970114710) (lf 7305649321597894688782) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 9003074068540780544074) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 26940786663461) (lf 8043618171436002656284) (lf 26940786663461) (lf 26940786663461)) (node (lf 1459212463857270853) (lf 1107976778603741222) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353181) (lf 6567788570245471715350) (lf 16980353181) (lf 16980353181)) (lf 3277079)))) (node (node (node (node (lf 13221798021) (lf 3227941) (lf 13221798021) (lf 13221798021)) (node (lf 12483674284) (lf 8043537107742221467678) (lf 12483674284) (lf 12483674284)) (node (lf 5839118407) (lf 945863684692525124) (lf 5839118407) (lf 5839118407)) (node (lf 778333) (lf 7748515298953851863062) (lf 778333) (lf 778333))) (node (node (lf 43433863553039) (lf 3293523) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686353) (lf 9371927868729675431980) (lf 16174686353) (lf 16174686353)) (node (lf 8707854109071898132676) (lf 6124949611188743929864) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16174932143) (lf 9076599816266155704358) (lf 16174932143) (lf 16174932143))) (node (node (lf 47832447049751) (lf 963877533244899358) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 9372026973210245202010) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135158341) (lf 9224119711366920847372) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310421687) (lf 8707755023276515573828) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 122606218043535) (lf 7527046284777389129752) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341855) (lf 882794047717539862) (lf 8523341855) (lf 8523341855)) (node (lf 16711884953) (lf 9076599803072016171022) (lf 16711884953) (lf 16711884953)) (node (lf 17114816735) (lf 9224471044914414518380) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 40134925950983) (lf 3162419) (lf 40134925950983) (lf 40134925950983)) (node (lf 12684992653) (lf 8043600158137004769310) (lf 12684992653) (lf 12684992653)) (node (lf 119310502125765) (lf 1157540566243360838) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810641) (lf 9002956946363166375958) (lf 1810641) (lf 1810641))) (node (node (lf 9346855575561) (lf 3244397) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089971177462849682) (lf 9297996782744185028662) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 122609439695047) (lf 7305658325498614562824) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846332147) (lf 7748542329347709157414) (lf 16846332147) (lf 16846332147))) (node (node (lf 963870386017198226) (lf 1117012567442522202) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416622761) (lf 882794046778015752) (lf 12416622761) (lf 12416622761)) (node (lf 52232641470487) (lf 9224263826554996965388) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854497302812229816) (lf 111063962566726) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1351717) (lf 7600770212876601507868) (lf 1351717) (lf 1351717)) (node (lf 499761) (lf 747687708901818404) (lf 499761) (lf 499761)) (node (lf 122610245066955) (lf 9224263827654508593166) (lf 122610245066955) (lf 122610245066955)) (lf 3195139))) (node (node (node (lf 900803498022609028) (lf 3506497) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1450159) (lf 7600977379558972555294) (lf 1450159) (lf 1450159)) (node (lf 1486237360290619402) (lf 13557309514) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16443547845) (lf 9224119724561060380708) (lf 16443547845) (lf 16443547845))) (node (node (lf 1466515) (lf 3408249) (lf 1466515) (lf 1466515)) (node (lf 12416622757) (lf 8043699252721969889338) (lf 12416622757) (lf 12416622757)) (node (lf 5436448785) (lf 134149546344456) (lf 5436448785) (lf 5436448785)) (node (lf 1675407239156768820) (lf 9076897053841562697766) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 3959676957) (lf 6346391609265000529936) (lf 3959676957) (lf 3959676957)) (node (lf 12819325107) (lf 891801246301208588) (lf 12819325107) (lf 12819325107)) (node (lf 135804116164807) (lf 9076861010750892507148) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578660539) (lf 9224434995226674561094) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 3691323431) (lf 6862972507520915324956) (lf 3691323431) (lf 3691323431)) (node (lf 2105529) (lf 882796797234806822) (lf 2105529) (lf 2105529)) (node (lf 8389369933) (lf 9003074035555431710734) (lf 8389369933) (lf 8389369933)) (lf 3244301))) (node (node (node (lf 9887797121270329483274) (lf 3195211) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3288703017) (lf 8043600163634562908200) (lf 3288703017) (lf 3288703017)) (node (lf 100344827939109294114947084) (lf 1108000967859552338) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823949) (lf 9224281854147646013476) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14295670941) (lf 3473789) (lf 14295670941) (lf 14295670941)) (node (lf 101717107957911) (lf 9372026963314640552008) (lf 101717107957911) (lf 101717107957911)) (node (lf 1522266157846528083) (lf 82472767504396) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9298276040563618513076) (lf 9002920932959310135346) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10478164998020239958028) (lf 8043708236831480463376) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685107357) (lf 882794047180668942) (lf 12685107357) (lf 12685107357)) (node (lf 5973401625) (lf 6567788565847425204238) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672121417788) (lf 9224480033421971603530) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10920724719606218145800) (lf 9371783744745506291740) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 117111747322053) (lf 1157532868319674418) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604059) (lf 7748380190965030502422) (lf 8523604059) (lf 8523604059)) (lf 3424537))))) (node (node (node (node (node (lf 1597587) (lf 3244315) (lf 1597587) (lf 1597587)) (node (lf 97318121824393) (lf 8043708243428550230044) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377247941) (lf 945853789087875122) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523603999) (lf 9224119716864478986262) (lf 8523603999) (lf 8523603999))) (node (node (lf 112711552868493) (lf 3375437) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703057) (lf 9298140890235679752232) (lf 7583703057) (lf 7583703057)) (node (lf 121509793849541) (lf 16375881844) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127590605) (lf 134151425392676) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954862087250788484) (lf 3408255) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 105015642841255) (lf 9150666036628746534988) (lf 105015642841255) (lf 105015642841255)) (node (lf 133605092925651) (lf 7748371178268217606156) (lf 133605092925651) (lf 133605092925651)) (node (lf 2023543) (lf 9002956961756329164850) (lf 2023543) (lf 2023543))) (node (node (lf 2080563215) (lf 5829873772398985314328) (lf 2080563215) (lf 2080563215)) (node (lf 12684992669) (lf 17248141326) (lf 12684992669) (lf 12684992669)) (node (lf 5973286937) (lf 91268994875406) (lf 5973286937) (lf 5973286937)) (node (lf 139104664527037) (lf 9003074072938827055186) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1543626759) (lf 3211559) (lf 1543626759) (lf 1543626759)) (node (lf 1417261) (lf 8043555122140730982430) (lf 1417261) (lf 1417261)) (node (lf 963883583378350274) (lf 1157554859760517188) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 729169) (lf 8707754997987748134934) (lf 729169) (lf 729169))) (node (node (lf 81605370723237347941498886) (lf 3359063) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 168229171789875) (lf 8043618181331607306286) (lf 168229171789875) (lf 168229171789875)) (node (lf 8707854109071898083468) (lf 7305550239107557474312) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17047339182) (lf 107763280150566) (lf 17047339182) (lf 17047339182))) (node (node (lf 87421443301523) (lf 981891933230809140) (lf 87421443301523) (lf 87421443301523)) (node (lf 8120639543) (lf 9372081032898448162936) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785989) (lf 9076599801972504543244) (lf 121510330785989) (lf 121510330785989)) (node (lf 1117028513516011702) (lf 111063828348996) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 999903581619609742) (lf 8043699234030272217112) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819292335) (lf 945844442500841494) (lf 12819292335) (lf 12819292335)) (node (lf 52232909905995) (lf 107761669537806) (lf 52232909905995) (lf 52232909905995)) (lf 2105473))) (node (node (node (lf 9740061028098951421958) (lf 3326259) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 130304007577741) (lf 7379535385880762466334) (lf 130304007577741) (lf 130304007577741)) (node (lf 119310502109321) (lf 1062958374515998790) (lf 119310502109321) (lf 119310502109321)) (node (lf 1777825) (lf 135249997512726) (lf 1777825) (lf 1777825))) (node (node (lf 82209907429036952849072140) (lf 3408241) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64324987412517) (lf 9371900852629469298742) (lf 64324987412517) (lf 64324987412517)) (node (lf 13893197967) (lf 97865662087176) (lf 13893197967) (lf 13893197967)) (node (lf 16577880243) (lf 115459861659686) (lf 16577880243) (lf 16577880243))) (node (node (lf 84628054252200188107210760) (lf 5756068777307456864272) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622809) (lf 1157540562082611208) (lf 16711622809) (lf 16711622809)) (node (lf 103367511432038939215151126) (lf 9224281840953506480140) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827377979451) (lf 115462009143366) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 160532187676709) (lf 9150296715071022415900) (lf 160532187676709) (lf 160532187676709)) (node (lf 1564861) (lf 945846092506480676) (lf 1564861) (lf 1564861)) (node (lf 999920078253867210) (lf 9076707889463073259534) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326211))) (node (node (node (lf 106507) (lf 3227973) (lf 106507) (lf 106507)) (node (lf 1433767) (lf 8043735266125826129950) (lf 1433767) (lf 1433767)) (node (lf 1679437) (lf 1107996569813041226) (lf 1679437) (lf 1679437)) (node (lf 974887) (lf 7453376408669798318116) (lf 974887) (lf 974887))) (node (node (lf 10537345171) (lf 3539321) (lf 10537345171) (lf 10537345171)) (node (lf 9002857885867424759972) (lf 8855419042361449857082) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448521) (lf 6567680478356856487948) (lf 14027448521) (lf 14027448521)) (node (lf 134706483601589) (lf 107764085456946) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3959676939) (lf 8043492064049366286352) (lf 3959676939) (lf 3959676939)) (node (lf 4094124085) (lf 17248124940) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068439) (lf 7305586271203111387150) (lf 135804653068439) (lf 135804653068439)) (node (lf 1135045111048782010) (lf 8707809069770579001418) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10846928735012546469894) (lf 8043600157037493141532) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1614019) (lf 1157536166049300518) (lf 1614019) (lf 1614019)) (node (lf 16980353243) (lf 6125057705276382412822) (lf 16980353243) (lf 16980353243)) (lf 3375377)))) (node (node (node (node (lf 11074084997) (lf 3391773) (lf 11074084997) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 9150566931048665137180) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412634141899923931268) (lf 1157554858552557618) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967070879) (lf 97866601611286) (lf 14967070879) (lf 14967070879))) (node (node (lf 918820095555379332) (lf 3539277) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879702673) (lf 8043618180232095678508) (lf 11879702673) (lf 11879702673)) (node (lf 121509793849485) (lf 16778535034) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135039063399366860) (lf 7231925408891845099558) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 17044108140551) (lf 878288798419763216) (lf 17044108140551) (lf 17044108140551)) (node (lf 135801968418967) (lf 9372081008709192351820) (lf 135801968418967) (lf 135801968418967)) (node (lf 8043744303020015894674) (lf 7305658327697637818380) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528440148023) (lf 134152364916786) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 6375596047) (lf 6198817661073102192664) (lf 6375596047) (lf 6375596047)) (node (lf 4228341807) (lf 1107974028549603342) (lf 4228341807) (lf 4228341807)) (node (lf 16711885015) (lf 9224119712466432475150) (lf 16711885015) (lf 16711885015)) (node (lf 9445872510601273245884) (lf 9224480037820018114642) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4764917767) (lf 3522857) (lf 4764917767) (lf 4764917767)) (node (lf 11068532865973856010252) (lf 8043564129339985739806) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1646665) (lf 1126007669787672644) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 7748542320551616135190) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 113811198828687) (lf 3375457) (lf 113811198828687) (lf 113811198828687)) (node (lf 133603213615283) (lf 9372080992216517935150) (lf 133603213615283) (lf 133603213615283)) (node (lf 52232104534031) (lf 9224011622776840503304) (lf 52232104534031) (lf 52232104534031)) (node (lf 1657395039200477232) (lf 7453376409769309945894) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 118209782161559) (lf 981891933633462330) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825541145) (lf 2105377) (lf 3825541145) (lf 3825541145)) (node (lf 14295916741) (lf 107761535320076) (lf 14295916741) (lf 14295916741)) (node (lf 13872528070710259286072) (lf 9224317900536851087428) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 270365) (lf 9372080980121890029592) (lf 270365) (lf 270365)) (node (lf 17114325167) (lf 1157554856673509398) (lf 17114325167) (lf 17114325167)) (node (lf 67626072694859) (lf 9224254820455253835790) (lf 67626072694859) (lf 67626072694859)) (lf 1056881))) (node (node (node (lf 110510650499205) (lf 3522871) (lf 110510650499205) (lf 110510650499205)) (node (lf 8707709976289488437388) (lf 7896044219945569435678) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 972891882211803272) (lf 1098987169387544646) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1990885) (lf 7305658340891777351716) (lf 1990885) (lf 1990885))) (node (node (lf 97316510998665) (lf 3506545) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702591025331) (lf 9371927874227233570870) (lf 134702591025331) (lf 134702591025331)) (node (lf 14966972559) (lf 108860778528776) (lf 14966972559) (lf 14966972559)) (node (lf 9224480056519836713138) (lf 9224317884044176670758) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715094462601) (lf 8043465042451602014224) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228341811) (lf 1157559253780561928) (lf 4228341811) (lf 4228341811)) (node (lf 119311441748119) (lf 9076743917160580661260) (lf 119311441748119) (lf 119311441748119)) (node (lf 1702429936633724986) (lf 9224317901636362715206) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 125906229502117) (lf 8043537106642709839900) (lf 125906229502117) (lf 125906229502117)) (node (lf 2105535) (lf 1098968479837356068) (lf 2105535) (lf 2105535)) (node (lf 1126021967331868874) (lf 9002956941965119864846) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3482023))) (node (node (node (lf 614411) (lf 3211591) (lf 614411) (lf 614411)) (node (lf 105015105872015) (lf 9298140884738121613342) (lf 105015105872015) (lf 105015105872015)) (node (lf 42336231399437) (lf 17248698450) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 9002902910864219226148) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14295474323) (lf 3277179) (lf 14295474323) (lf 14295474323)) (node (lf 30239992635415) (lf 9372026955618059157562) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948557) (lf 7748272099076415275020) (lf 16174948557) (lf 16174948557)) (node (lf 136905641205973) (lf 8707755013380910923826) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1270046982769180682) (lf 8043564121643404345360) (lf 1270046982769180682) (lf 1270046982769180682)) (node (lf 4094074909) (lf 1107974028415385612) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061571222) (lf 9076473702282449567758) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727732084829) (lf 134153975529546) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12215189671) (lf 7600896313666168111132) (lf 12215189671) (lf 12215189671)) (node (lf 1613893) (lf 17248337958) (lf 1613893) (lf 1613893)) (node (lf 14832803997) (lf 90170020102166) (lf 14832803997) (lf 14832803997)) (lf 3490065)))) (node (node (node (node (lf 13221601413) (lf 3490079) (lf 13221601413) (lf 13221601413)) (node (lf 828759099802173576) (lf 9372080982320913285148) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5302198343) (lf 1125997774183022642) (lf 5302198343) (lf 5302198343)) (node (lf 17114587343) (lf 9224173760060007530518) (lf 17114587343) (lf 17114587343))) (node (node (lf 1171471) (lf 3195219) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 9371864818334892130348) (lf 16174686381) (lf 16174686381)) (node (lf 121509793800333) (lf 1157562559026380908) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413527748780) (lf 97867675353126) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 47832447000599) (lf 878304192388087836) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 9372026971011221946454) (lf 135801968320663) (lf 135801968320663)) (node (lf 1744981) (lf 8707610877302113878028) (lf 1744981) (lf 1744981)) (node (lf 140204444672215) (lf 9224434984231558283314) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 52231030431767) (lf 6715371531134182948888) (lf 52231030431767) (lf 52231030431767)) (node (lf 8523341879) (lf 1157516373765963798) (lf 8523341879) (lf 8523341879)) (node (lf 14564368537) (lf 97866064740366) (lf 14564368537) (lf 14564368537)) (node (lf 14093889002893577273406) (lf 135256305746036) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 22541129293831) (lf 3359023) (lf 22541129293831) (lf 22541129293831)) (node (lf 12684992677) (lf 7527091324072197799966) (lf 12684992677) (lf 12684992677)) (node (lf 12101424440460528091144) (lf 945864778902454305) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 2105567) (lf 9224281846451064619030) (lf 2105567) (lf 2105567))) (node (node (lf 927837191354318991) (lf 3490145) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 133603213598867) (lf 9372026952319524274228) (lf 133603213598867) (lf 133603213598867)) (node (lf 14027448523) (lf 82472499068936) (lf 14027448523) (lf 14027448523)) (node (lf 16174948529) (lf 9002902911963730853926) (lf 16174948529) (lf 16174948529))) (node (node (lf 118209782210711) (lf 981897981551394894) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639145) (lf 738678858701897736) (lf 12416639145) (lf 12416639145)) (node (lf 16443416773) (lf 8707754992490189996044) (lf 16443416773) (lf 16443416773)) (node (lf 136905775325369) (lf 137452107808836) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1319069) (lf 6715326497336932417564) (lf 1319069) (lf 1319069)) (node (lf 516145) (lf 1107967980363235350) (lf 516145) (lf 516145)) (node (lf 121510733439179) (lf 8707754993589701623822) (lf 121510733439179) (lf 121510733439179)) (lf 2105585))) (node (node (node (lf 110512261177481) (lf 3408193) (lf 110512261177481) (lf 110512261177481)) (node (lf 1360121175480778766) (lf 9297996769550045495326) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 12175256455500821782538) (lf 1126008769299300422) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16443613413) (lf 8707610890496253411364) (lf 16443613413) (lf 16443613413))) (node (node (lf 7674638256168252850312) (lf 3309941) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12148170917) (lf 8043681238323460374586) (lf 12148170917) (lf 12148170917)) (node (lf 5436465169) (lf 8707809033486695284744) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 137450094542886) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14564139161) (lf 7379400270195359711248) (lf 14564139161) (lf 14564139161)) (node (lf 12685107379) (lf 747686058225090572) (lf 12685107379) (lf 12685107379)) (node (lf 122609976631495) (lf 135249326424076) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067032763) (lf 137452242026566) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1026919682362613892) (lf 8043555121041219354652) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 2105533) (lf 1157562554194542628) (lf 2105533) (lf 2105533)) (node (lf 6241869853) (lf 134149948997646) (lf 6241869853) (lf 6241869853)) (lf 3178761))) (node (node (node (lf 42333143965709) (lf 3490121) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719405) (lf 7379517376979811090472) (lf 3288719405) (lf 3288719405)) (node (lf 59929625468997) (lf 1098993768604794962) (lf 59929625468997) (lf 59929625468997)) (node (lf 1639371844329504812) (lf 111061680865316) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 12147957893) (lf 3391869) (lf 12147957893) (lf 12147957893)) (node (lf 93694038668630720082395158) (lf 8043744296414825070664) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16174948497) (lf 9076437672385918910476) (lf 16174948497) (lf 16174948497)) (node (lf 139104664461493) (lf 7748542335944778924082) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1286173) (lf 7527172381168909221904) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 747686058359308302) (lf 8389107741) (lf 8389107741)) (node (lf 5973401685) (lf 7453223274187839537166) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658419804) (lf 9224434997425697816650) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 22542605918217) (lf 8855274910680699322396) (lf 22542605918217) (lf 22542605918217)) (node (lf 178125984563269) (lf 1157560355305472038) (lf 178125984563269) (lf 178125984563269)) (node (lf 1826911) (lf 7231871356900223533078) (lf 1826911) (lf 1826911)) (lf 3293463)))) (node (node (node (node (lf 1006706695) (lf 3260709) (lf 1006706695) (lf 1006706695)) (node (lf 12483674284) (lf 6715389548831227346974) (lf 12483674284) (lf 12483674284)) (node (lf 5302181895) (lf 13154656324) (lf 5302181895) (lf 5302181895)) (node (lf 778329) (lf 107762206408726) (lf 778329) (lf 778329))) (node (node (lf 43432789794823) (lf 3342675) (lf 43432789794823) (lf 43432789794823)) (node (lf 1466419) (lf 9372026947921477763116) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 7453115184498247565320) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114456239) (lf 9224173768856100552742) (lf 17114456239) (lf 17114456239))) (node (node (lf 47832446984199) (lf 981891931754414110) (lf 47832446984199) (lf 47832446984199)) (node (lf 9076626847213796245654) (lf 9298276025712291807322) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262711230546) (lf 7305712370893166362636) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 135805995245751) (lf 9002902928456405270596) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 122608365592719) (lf 7379517368183718068248) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325111) (lf 1157532866440626198) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 9224173755661961019406) (lf 1794139) (lf 1794139)) (lf 17114816703))) (node (node (node (lf 22541666230281) (lf 3195187) (lf 22541666230281) (lf 22541666230281)) (node (lf 15906349229) (lf 8855256897381701435422) (lf 15906349229) (lf 15906349229)) (node (lf 110514274869385) (lf 13288128545) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105565) (lf 9076743922658138800150) (lf 2105565) (lf 2105565))) (node (node (lf 26939175854089) (lf 3260781) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089973376486105234) (lf 9371783759039157452854) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 13893198023) (lf 91268592222216) (lf 13893198023) (lf 13893198023)) (node (lf 16443662547) (lf 111061815083046) (lf 16443662547) (lf 16443662547))) (node (node (lf 963870386419859607) (lf 1135026965952036954) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416622745) (lf 1157532865501102088) (lf 12416622745) (lf 12416622745)) (node (lf 65426781003847) (lf 7748542315054057996300) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315055288) (lf 8707773038774536716358) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 29140078370853) (lf 7822131141761518780444) (lf 29140078370853) (lf 29140078370853)) (node (lf 466993) (lf 1157516374705487908) (lf 466993) (lf 466993)) (node (lf 138003676356819) (lf 7748542316153569624078) (lf 138003676356819) (lf 138003676356819)) (lf 3227907))) (node (node (node (lf 900812294115631236) (lf 3522881) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11879702695) (lf 7896125284738862252062) (lf 11879702695) (lf 11879702695)) (node (lf 120410416455883) (lf 17248632906) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443547813) (lf 97867541135396) (lf 16443547813) (lf 16443547813))) (node (node (lf 1728659) (lf 3424633) (lf 1728659) (lf 1728659)) (node (lf 134702591025317) (lf 9298077849736501100602) (lf 134702591025317) (lf 134702591025317)) (node (lf 7583965257) (lf 135249057988616) (lf 7583965257) (lf 7583965257)) (node (lf 1675405039931916340) (lf 9224471006431507546150) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 6107160605) (lf 6715326490739862650896) (lf 6107160605) (lf 6107160605)) (node (lf 138001528610995) (lf 909815644810723340) (lf 138001528610995) (lf 138001528610995)) (node (lf 118211661586583) (lf 9076897039547911536652) (lf 118211661586583) (lf 118211661586583)) (node (lf 138005018534075) (lf 9076897071433748742214) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 2751782919) (lf 8043564128240474112028) (lf 2751782919) (lf 2751782919)) (node (lf 1450145) (lf 891803990382395425) (lf 1450145) (lf 1450145)) (node (lf 6241755165) (lf 9076861011850404134926) (lf 6241755165) (lf 6241755165)) (lf 3293453))) (node (node (node (lf 9887797121271134789642) (lf 3244363) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3288702993) (lf 9371765736944066543656) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114897932) (lf 1157560358258262098) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823917) (lf 115459727441956) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14295670917) (lf 3506557) (lf 14295670917) (lf 14295670917)) (node (lf 135802102669491) (lf 9372081006510169096264) (lf 135802102669491) (lf 135802102669491)) (node (lf 185823237144659) (lf 9002686724887965515788) (lf 185823237144659) (lf 185823237144659)) (node (lf 9298276040563618382004) (lf 9076707909254282559538) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12684861581) (lf 8043744265628499492880) (lf 12684861581) (lf 12684861581)) (node (lf 16980091067) (lf 891801246435426318) (lf 16980091067) (lf 16980091067)) (node (lf 5973385289) (lf 7231871352502177021966) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792886373586534460) (lf 129756465823826) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10920724719606218129416) (lf 7527172387765978988572) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 125907840344261) (lf 891810593559330866) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087583) (lf 91269531746326) (lf 6376087583) (lf 6376087583)) (lf 3473689))))))
set_option maxRecDepth 524288 in
private def p35578 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa1c27186b0a1631ecc3d88ad50f4e03d40798ac715621764857c3710efd42ae199832d134203cc5584c5186ee1784398877f157f2374316c8f911ed141e3d887b515a62afc53f833109f21edc3d9868f0d222b543d390ab158e314485785070e621b54558862d169642b44b9803f01f62682856c64907c60f84856462d8f621edc56882850f6a2b4c198866b0f4e00cc0ff882b105a1f343e788c90ffe1ac431684df09c60524560897300aa2682283c7a70f661ec456a87b515a613e455f8a7f066242ac563892d0af62b2c2838654a15f1ec43db8ad1050a1ed456983310f661a3c348866b0f4e19241f183e111be238c3e687cf119220b435881ff09c600cc4b990ad810e0362855c6d30b021764398851f20c62372628c7b70f661a3c2338691044e1ec43da8ad315aa2b1c298852f1912308c36a8bd187f621b47f381c68f932f2c61187c9038121ae4108823915a21aa3e4c8230f920fea55fc7b70f661a443d887b515a62b5449683dd17a21954366904915621b543db87b30d22090455f4bd18d7e1952401c7d310052e362f0817c957f2afc5c68c510f6224b432486450012003400d8b4f1856112c2198ac0971b037c06d90aa957f1ec431f83e307ae2f4455f818313d12afe3d8863707c60f3c5c68abf02ba2914854c0db03492e363d8863707c60f3c06e80db214e2ecc0d28bf3148a061c0f8826517192f463d8892d00122db43d8863f07ae0f8c0c189e90c920f84006801b01b242a44b98077158a127c26080b504ca2f42855cbb318f61ec4322863718a215b42a08acaa1532e343d8864907c60f845a780d7017a25ca853c3d7079e30041b24bd180322fcc3d883e107ba2f440068b4f041e07dc53f50a580da11627ddc65f0d823eea851c5031137000444d88c50f8142863db87b10d41427e3248645002e002c22747d791d21f5a84ec55f1ff5426e2d78500a1331edc3d9868ea12f1ec430b864ca12b17a40c150938746069a848c2930392083a4ecd09106da0da44ec509193a20dd44fd508389da420a835d06b02f9423e1e78637034d419631790650a4141f60db85e920f9423642482caa1170a340f48216a11306dc1be839f07c9421e33081d6a10b1af432a508387fa112a83ec60b0c9941d61f384e70c1641f483a864d08be164c20950558f6e4152840c6c3063941fe1fe85eb093d1ae63db86b8a0fb178c2f28412a0f71ed42cc8740a0f3215c1e2507589ce41d4326507787ce1042830d0610789068e0da81a2a0eb10f426850738d8e0afa838c7d3117541be0f48318a0db1f3446f506b8c5e203c47c88b0a0d323e44185067836e17cc0458182a0cb22c4831c8f9114122de3e888b70c5d223645c888ca0c32154481c9051205417e22f85c68fe723ac3f94e7d9d0616c473e505d91f2212282dc39f074207c282cc50120af05d444c880791b2201a82ac4f30d71414e29b82e6a0a30d7c18386cb05812f5e1cf822497ab2f545eb83e4a09f06e4817864507c941360e4821890972384425504b8d861952824c1c907020b9a823c38105260f920d0c1b5034141161fe844ea087183c2e350418be21e3a81fc1b50372263a81ec3e9001140ee16e820303ad40e61339016a00b0f9c8024fe98a063fa43f950378b2e40ba81ac2d7020140ce32c8654a06306e42cd8158a05f06e40ac502d836a0e8c0d0502b88b640a643f8898a04f0d24812c2510449408e1bb900ca0430fac004501f91b21f9280ec3eb08c9406e3658654a0331e6c3534851920a214280bc363044940563308654a0271edc27782970d7140463cd872a884f0fa4213500f8f361a823ccc7a90f3140363d585e1078a05f442b900b91f2203a804c7af0d5e0f1446588cd10b5401e3d587af0ce940162978512a0072264476c8d911d9400611c808c9fff197c32a4ffd8d8e1952453c905114d224648288909ff70fa4216489d8a021f1644e86e10f8a235a7fcc2e503b11fd646287f495531edc3d987b1155e2ab43368aa89fef192431f80090022002c2534ff587c20f5c00e8017049d3fce32483e307c2021c06a4c018f661ec46008ff18d960d8c3b14fd19f7e11723dfc7bf000130f67de88068f931f2443647c380021f143e14c0183b61edc3da87b30f6218fc31b8ff10d861d843b18fd10d421c8c392859f0692171c29d82e9097e30047eb8669187930063348c009fe3199c6464805830e05d405488050fc723ac3f14fef8c9218dc2e180e309a2157c0a04fed802200227f5c019001121be4378fe991d6225a43fc8d910fd3f9e3e488229fcb3ed444a4fdb8f6e1ecc7ed4fab80023eac0e34fe38daa1b4c7f0c2a71faa14027efc8ad11393f76462889a9fb708ec3484fd981b600227ebc50305523f5644e88ad10893f4e00b80089fa31ed43d883dd079e1c8c392856106313f3e1778bb89f9b0bc41544fc581be3f127e5c83d1f9323a440d4fc7858e0a9a3edc8e90fb53f1600d852f02113f0e3da87b30a621bea421c8c510853f0622d8fbf800221fc7dec8d90f7d3eee3da87b305b21bf27dbcfb707ed220e45688829f7311b422d4fb790f63ed647488629f671ed43d8855d0e453ec606680b49f5f07147d6c0011f57206c47487b89f5323ac4374fa78abe14527d2c6710ce62c6a413c8eb104d3e8e3db87b104ce1a8a7d0c4df050a1aba7cfc4250891) (ReplayFast.packedGroup 6 0x138c065858906661fac3e687fd02912a5e49687b10f662c3c3db8b0921822a5a550c0e500112a3632483e307c2015c06c4a7f97e20c6c17880f4934324b43da87b1161a1ecc58787b7161232143378a971342197c0e78c890daa2ad24d0c92d0f621ecc5878c85126a2684644876d1922195436189e9991a199c7d18bee93431ec449a86550da21ec43d98b0f125a32140de87b5161a1af435f8c9105ca1dcc55a87050a6e145c1968c6f0f4e308c1fd82cb10c621243dd87cb112a237427f857b0e6124b63db87b3125a268416187b30f6e1a5411387b10f6a2c345878c890da627a484c865917962f4461149e98f6626843db8695039e42624d0c7b30f621ed45868b0f156a238c36a8c8892e70fdc43581c2925b195c34748e38cae4262465c7b50f622c343d98b0f0daa1b4c55a8b0101fa03ec50289a9035e17841bb817d0b120ccc0a488c9901e23e43fd48c78f9e232a43cc7b70f6a1ecc3d88b2716462a843368087161921d610c81ee8f931ed43d887248e0b1c1432786fe8d631b1c3924439802a002221ac00b00110a061f083dd0422085c0cbc00f001103d63d887b715a22b3c56084df0f6a2b4c3d98ad508722a3433787a705021ac446587cf116a216c46487cd0ffa1f2421a8c930daa2ac407a89a1066606c4496858501fa05140cb89e888731ec43db8ad1086a1ecc56a8acb0f621ed456980f513420ccc0d88acf158216143db8ad109be2b1c21c808b010e27a44b98287118e1fac3f687cd0f9e1ff442d88b5032e051a21ccac70f621ed456987b315aa21d436a8ab101ea268419987b715a22b3c560858509be10d4324863f07c20f5c253824f07de06f40e4843914fe21e414281ff105f1f4c41748758f621ed456980f513420ccc3e487b715a22b3c560858509be10d43d98ad50f4e192431f8c930e6219b44718ac50f9e21d45638439184e0fbc2534ac78f6203d44d08acf158200cc02090ad12e503d649687b10f6a2b4c5678ac10b0a10d43d98ad50f4e0f841eb8c51217203ec07a8ab113d20dc41968731158e237412787cb037a423285cc92d0f621ed456987b315aa1b5407d8ab098a31ec43db8ad1086a1ecc8618ad4984f01c43d887b715a21ed45698acf1582161426f87a706661cc446f87cd158e06c43f589e9010625cc14380ca958f01c43d887b715a21ed45698acf158216143d98ad50f4e314485c866d12e6021c56247c98da224b428b87b10f6e2b443da8ad3159e2b042c284350f662b54324863f190a19bc3368a8d158a2b1c2538071010e022c4b989e921720cc41968a7f156207243e44ac78a6e24b63d887b715a21ed45698acf086a1ecc56a892d158e1b4c61390bb1fea430e54690c18cde321285dc4110cba3222613c7b1158e18fc32484350f621ecc56a87b715a22b3c5608c27158a129c03887b515a624b4642866f151a021c044808b12e627a485d8333065a268455880e90011309e33683f1184d42de32e90b18036104a567c4350f621edc56887b315aa2b2c56780330c92191482287b10f6e2b443da8ad3216e29fc1988acf006610d43d98ad5125a1e9c32486450c7e0f7456386d30b02176439888dd0f962284858866f151a42b44b9803f134240bc06d852107de129c85fc089001142f60788008a1731ecc3d88ad50bc21edc56884e3050e06cc3da8ad30f4e0f8c85c50bb8f661ec456a85e10f6e2b44271828703661ed456987a707c61b4c2c090b98e62237c3e687eb1166031c317818f012e423c52250b7959e00cc1f083dd2157085c62dc26703e1065e08687b30f622b543d3863707c60f3c2f083770c5e0f140cb81a514892b3e21a87b10f6e2b443d98ad50c9218fc858866f0cda2a3456290ab18b62b3c2538071010e022c4b989e903660a1c2f08377118e1fa43e5880f02f942ae3d887b515a624b432283dd06660cb485589a1156242d681780f71fb1316e5a587b10f6a2b4c56385810f662b5436987a70e62238c3e7882d11be1f343f587b715a242c43368ac50cde2a3421a86490c7e0f841eb8c5b118e129c12783ff037a32240ff8705039229fa463c071010e25cc0d988c6a16310d464250ab86620ccc53f80591341316e142828714fe015c4b94acf886a1ec43db8ad10f662b541fe8acb958a19b464248c789c6032a21ac7b10f6a2b4c3d98ad5125a10d432b8c890da61b545638ab10c4f03c4283c0ff001110d633587b10f6a2b4c3db8ad10f662b543d386450c7e18dc348868f0a0e10d431186270af616042c2858915962b1c56089a107fa14e436880f501f627a437e83770d761dfc2b788f702961f2c85688c712e60a1c35844358a0e1edc3d9868f0cd61ec43da8ad315aa1e9c322863f0c6e42ac36886d30daa2b1c558853901f603f41f7848907fa26844f48ac10bc20ddc21a87cb11ee1df42e38acf10e716cc2da8c5a886b1ec43db8ad109be1ed4569833303621e9c32286370ff621cc46e8145086a1cbc08685450e0e15bc56550ab8cd61ec43da8ad30f6e2b443d98ad50f4e19241f183e1215627a40d785e106ee31443bf83bf06620ccc47b88ff14fe26843e587d1118e2054358817d09be138c0388ac112e6016406c50ab8f6e1ecc34786910cd61ec43da8ad315a21e9c855873111ba237c47287cb0f9a1f4447b88c9100242c44d081b1029200cc85689732167)) (q (ReplayFast.packedGroup 6 0x69243acb310f621edc4a18c8d001200540058874919328542f08bd111920512649c859078921d61f083dd10e9323631b83e3079e42a263ac36515dd31461a98aee96631ec43db8c51166231a64a18fd898a32cc43d887b7024e26b44a18bab00121edc3d8863707c60f741e780dd034a0c645398c49822203d260ac3dd07ae03741734b31824e0f841ee80150016083c427d09f15611fae3db87b10d4515ee2ee862e864f06c40a480cb05f31ff447087ea832706c446f88e50f9a1f443f588591002031c1e28193028904ae324863f04a63f0c32b865d093903f63d887b50f6e2c8c09389ad066616240d880710f662c945d981450da61b543fd8b13156e1f2c07e880f17a22852093cb31024e3122094c7b30f621edc59287b516461b4c36a8b1301f62ada093c10d0f6e1ec43d98b250f6a2c8c3d3812701ce04ac09480e101c629cc50a8b1701ea1ca42bd870f064e0e5463f8c1502be05747f18aef0e5a429c47382f90fa6213a624c013185b1edc3d88c2792860022426c905109930460af8b1c96630f841ee83d7079e413c00580710f6e1ec44a1800907c61ecc3d887b7164a1ed459187a70c7e18dc1e780df01d603a407381a516262adc3828a1514e61764369837116622f4440a815f0fa22c7447f85c90e861dea602c3330e5a05245fec8e517e722e4400412f825e40ba5e8c37702f92c2606f851096031b548574ab5956a308a49acc1117e60f741e78bb3063224d2554c7b70f66195c3484a978c5e24ee3fe88e111651fb63e787ec90f3191431b80df01b615b23e4c0df01ba0d942e3876084a72c0432b8c851602195c3e4893b0f661ed438282db05ca26a454b800d0066065431b83e307c20f5c1e78671044e002412780db01da03a4038808f034a21e458481ad04a61edc3d987b1164a2c4c50a89ad0bba16041bb83330fab0524464817c84a706b40ca86710f661ec433689af142e2c542c18333029205743fc8af10faa429c10d8837155209ec1cc825296131edc3d987b114ea19b45394b018f661edc3478c850f661f243da86fb0d7e1af435d893b0e0a0b6c4d48a97001a06541ee83cf161124ee3da87b30ca2194c37d47c9832a1edc3d987b10c8a18dc28b85310f920fa43288943128a2b4c347866d189231d46078b010ad6325429f893a8f933e8c3e44b018f6a1ecc3d886bb0e461c9437e853b05d20b0c560c4ff1faa0a9253fc7b50f622c023e4c9a9152e00343e48a6381ba00223e4ca630a6226a454b800d032a1edc3d98b0d01ea1f2432786bb0d1e29fc7ec86450c6e15bc5608a828f93298c58680f50a62065432286370f922f442b78a831582238c53f4bd193522a5c5d2c0db171b00340044b0d8f6a1ec41ee83cf06320c6c35d8b018ad21c8a531c9a90c9219142248a6295eb052c06d813c94c714c44d48a97001a06543da87b30c8a18dc1ee83cf11c62c04531865f1f762b3c37e82050d760c6c2b58a7f01ea3234560c7b70f6a1ec45604a63832a238c53186711909298e29889a9152e238c0ca8b01161a193c00687b50f661ec4322863707c20f741e7800901ba036c075856d00c21c8c108831d01ea07c410d876315ea298c2368c84961b26a454b800d032a1ed43d983dd079e2b4c37e86bb0d7a3214584c00901b60c7407a8af508da298e5fe8a6318592bd631f863713522a5c00685c908c62bd46024b01801a42f24d4c3e713512a5e0ca8a9718462ad447186450c92112c5808c84956b2ad45a54b018f6e1ecc3d88aff0cda2bf2531c2f3173d19c63db87b30f62298c3388b2495eb18fc31b83dd079e002406d85c9063a118c07a8c6905e62e92569c7b50f661b0416d86fc94ff303c64a83dd079e29fa54bc3e9032a0f841ee83d7079e238c54b904f01b62b4c07bc0f700112b4e3da87b30e0a2b4607c8008959f197c0eb4a978c92191422783e90f6a1ecc31b83e107ba2a5c10c82e50032197c38286fd085614c435d8fd90add2a5e3248645089e1ecc3d88ab1190a19b457f89af152e2a2a565cc2d08da31a2563c7b30f621924322844f15fe01045a54ac1958219b45918ac58e1e2c5a560c7b50f661ec4593870f163119c63388aa294c71edc3d88a62956b10cc6224ab18f6e1ec44d68a8915fa2a5e0228b4a950730547e78bf694c719b43398a9e81db1ed43d980ef01da1c124d4c537216d26861ee83d720a525ee1fd886b90d6071249ac2ef01e924b613281ec8fe31f4c3f84195934224b43d883e107ae2a5c1278195150624d484f800b01022bd45a5804312f524d63d889a9126a0022502c1f717dd26a63da87b1161a1edc584819515062cbc1428331125a0f5c1f089a1152e093c03887b3161e18dc1f183cf0006036c5d581a514c606248118a050106039c4bd805b1352232e01f8b4a89bf037460541958f6a1ec458687b716122a5c4d083e107ba08645588af5165e137c2c2892d07ae093c0058935001201c43d98b0f0f4e18dc1f183cf119603a407880ed01b601745808a051756069406685db06ee41ac5318195170d232e4d0892d07ae0f8454b824f00e20f7410c803311961ed43d88b0d15622bd46448b2f0b0a002c49a80090f662c3c3d38ab50e0a0dc4196873111ba03bc3e58a05101e2e32558c92d07ae0f844d0824f0f6201c401987b5161a1edc584805700b225ec4d481b3050e) (q (ReplayFast.packedGroup 6 0x1ecc3d887b7164a178407787b51646192431f8131094e0fbc1fe8b130da61604290413186ea003c07e87cb0c8a18fc1f88131185a037c129853882631ec43db87b3164a1ed459181310daa2adc1ba80fd0f960fc4201c00f158904c61ba80fb01fa1f2c1f88403001e23dc3d987b10f6e2c941bb85e10f6a2c8c3d3877b0dce04c44d685890d611b9e3a187b10f6e03bc1eb83cf16da3eec1b28c5116b11ac63d887b70f4e03ec2018375001e00cc0d787b5164604c44d68333028e15ee40087d111ca1cc21f8c19511ee1ecc3d887b7164a0ddc2f087b516461e9c58986d30b021dfc450880f0bc206bc5e884790a4103ee1ba800f01fa1f2c47b88a10f661ec43db8b2506ee178407789430f6a2c8c3d386490c7e2bf42c280fb16261b4c3bf866b09a6129c0ca83f10a41134e330841085030d9411140fb86ea003c0de80fd0f9621243d987b10f6e2c941bb89430f6a2c8c2698ab701f60814078828081f703ec03044d38daa0cb4165437581fa1f2c40787b30f621edc59285e1035e03bc3da8b230c920f8c1f080d9130209dc58983750daa2adc5e88075153e072426980fb1561134e07787b10f6e19241f083e301b226043d98b250bc206bc07e87cb101e2f4403b819504ee2c4c322904486eb1edc3d880fd0f9609dc58988f7101e1ecc59283770bc21e9c3bd877f0cd61d0c3d887b70c920f841f180ef01b226043d98b250bc206bc31f863717a201dc0ca84a70a6e14bc2e48c7b0b662c7213bc7b10f6e19241f083e301de03644c088f71142203c3d98b2506ee17840d787b516461e9c31f86d30b021dfc3358bd10a4201dc1f784a7032908ae3d887b70f662c941bb85e103f306bc0be40fd8f621edc0d787b516461fec07e89ad0b120ccc0a240fd8f621edc07e8ab7128603de07480f681fb1fec3d887b70f6a2c8c07e89ad03f2160458980eb0f6e1ec44a18ad083f31ec43db87b516460cb43d98b250daa23743d3873082631ec43db8943032a103c03b80551301049e3248645089e006c1fe810881fb0cb40d78589028903be3d987b10f6e2c943da8b2300e2049c4d681b10b120ccc07788c901de1ecc3d887b7164a1ed459180fd156e1b5442789430012036c0768bb281df1ecc3d887b7164a1ed459180fd156e1b540988a73024e26b4199858900e21e9c1ee83cf021a044407a81f9063a1c1c39688dd0f96203c11580ef142908ae0d885e117a103be3d887b50f6e2c8c09389ad066616243d387b3164a03f455b86d5021a04c4539811101ea0f741e781f9063a1c1c39688dd0f9623dc4248371109e250c1eb82c9001203bc58985d90ef61d0c1a98c7483f31edc3d88127135a04c45398113162e04344278b311286191431b81f9154215ba0fcc7b50f620c3435840fd81fa213c3d887b71286298a07ec7b10f6e08ac427813114e6049c4d683dd07ae1dd40fc82e718d219840ea80fd12f507e659887b70f6208ac32482770c8a0dd422681ed03de1dd4544813114e61ed45918127135a0ccc2c481b10f662c943d383dd079e1b4432e87cf037a07e418e87070d761c8c39686fb084a237c1fe8b110f9a065430284d3116615ea0fccb3103b61ec43da87b71646049c4d683330b1206c44a1810d0dce260401f8283028e07e43ff87d5919a20b2373c8751fa604d47fd43758eea08ac42781270066016c1ba80cd0dce1f3e6348fe28dcf1974115884f0f621edc4a181d51fe642dc37387b10f6e250c32a4775845609dc59886490c8a113c01981ef06ea1b443ba47bb83621f523bac7b10f6a1edc5918127135a16240d887a707ba0f3c6348c050e0e0c721bac7b10f6e08ac544813114e62cc40ed87b51646049c4d683330b1206c41ee83d705ce31a40de814912f61ffc07e87cf153e20b413e81f884ef213c0938061156103f659887b70f6207bc0988a73024e26b44a1824b039e03f40898b170e3e195207ec7b30f621edc5928bb301fa1dd45d7422b8f621edc0988a7316621ed45918127135a0ccc2c481b10f662c943d383dd0f76412454f83750456043406d814502721ff40f487cd155a21641cc8277078908ae3d887b707ba1eec8248a9f07ae0b9c0de813114e6049c4d687b3164a2e7c58985d901fa08ac6244b9f8f621edc4278ac5928642f24bdc3dd079e0c7407a811117551eee0f982c30f621edc0988a730f6a2c8c09389ad0b1206c43d383e107ba0f3c36882e504a6119c6348fe30f76044407a831d0e0e301440dc03304311eee3d887b50f6e2c8c199858903621ecc59287a7028a2e6c5ca8b9f0ff620044bd87cb0fa207142ec88a111ca206c28f872d0f7613e4383883d158a0a927f1c7b10f6e04c45398127135a1ed43d983dd079e19744d088310df61aec18e80f502222b12634c84f0f621edc6344ac58f621ed43db8b230c8a18dc5dc856f158920c63da87b30a5a1afc37d422b8f661ec43db8b2506ea04c45398b310f6a2c8c09389ad066606c403887a703d22ab41cc8277078a215c3e5883104553f3e1e2814710b23f0e47087fc90eb19241f183e1015a035a427c3e107ba005442741318f6e1ec44a1813110ea3236009800890eb18dc1f183cf01c20692427c00b0432002c093884e8263049c3db87b112860f841ee83cf10ea323418e813100120054005909f04322ac2646c875166218dc1f183cf062e) (ReplayFast.packedGroup 6 0x1fba076c28709c6031a055c39904a9022e3d987b1128a094c04580ed0156193c21680130012037c06d8879188a03a66378bab0a822c62055c7b30f621b44045825301d202ac0198ad301da119c3da8b270f4e1924322844915fe16146228b2f184603ec28b853107f631bc43188e9112a13fc29f8541180a2eac0a589ae81f71ed43d983d7079e1bec35e828081d3022c07687b30f621ed4322863f0c6e1dd429b8b150df61af435d85c90ad62c8458c84fb18dd02ae04580ed0f661ec44a286490c8a113457f8ab50a6e006c208408b811619c456987b30f6225143da83e30c8a18dc1e780fb015614c431386bb0ad603a453a85810f661ed43d88945011619c41298ad30156189c07d80f9001a26bc8568193130903a63d987b1128a1c3c07480db15a102ae04580fb0c6e19143da86710f661bec35f86bb0ad60f5c38286bd15a6094c3d88945079e03dc4d780e9032629d44c28ff301560d9411241938c6e191435f86bb0ad61ecc3d8894507c60f3c0a180e914ea064c2c0d0a90011064e00d800d158d03a60c2870f01b604ea045c2530da21ecc3d887b5164e251407783e30c6e0f3c0388013010e022c4c28a17050e138c3e6848b0012037c06e80db034a29d438786bb03262c5437f858101d226bc1998ac700660c9a0c9c0db01ba037c387870701de138c14387b30f621ed459387a701e203ac55c89af065a0dbc2c481930e59189e37e86270df51f363d887b304a6022c50b80130f661ec44a283e30c7e18dc1e7800901be036c2e381a51642057c53a43758cbe3fe2076c3e90da203ec00980710f661ec43d3863f0c6e0f8c1e7800901da037c06e80db034a2aa43e68aa313b60ddc0d785e102fa20543e888ff0ef61d0c2e483748f9b0f3c31b83e3034a03bc3d987b1190a19bc53a870f0d761f32387c7b30f621ed459386450c6e0f741e7856f063a2c6407a870f023a2ee23e6c7b10f6a1c947d18b0c8e3f17845e8871f0efd1f2e2af813a8eeb1974418457b83620ccc2c4857b02891c7e47f86e791722052369c6bb0ca91ac621f806088cb1b0432a40fb87d20f5c1e780fb0d620d9436084648d630fa435e846588ca094a216c6490c7e10b2232c6490c7e1ac4216caa9094e03f632e865481f718fc1eb83e303061ec407e80fb044a094c216812b8256284c4fe816b139510b61f486490c7e18dc1f183cf034a423c0578465085a10a424f813308020022095c12b14b2057c57646b18caa19c61f083d70a0f197c32b824e81fb1ecc3d886bd0ec503ee324863f0c6e172435f822301f6141c32e80fc8a0f18fc31b85c90d7e14161f4865481f70fa47ff80fa88cb0fa4260846489ab0ff4253447587d2038c35f8fa688071ecc3d8876487e31f4c40c43758f6228a40af8a9c845710fc02f412b82ca0574538412986a63f5a07dc3e107ae238c12740ef8f6e1ec431f83e307ae03bc07d8183142903fe21f805c81f71ec43db8375162603fc07d810d01de1edc3d886490c7e18dc1f183cf034a29cc0ae815f15de2c742e585c70ebe08ac4d68129025614bc5b68c2b18ca127c237819486eb03fc07d810d0f661ec43db8b2506ee17843da8b230f4e18fc31b83e3079e1b4c2c081a514e6057c58e85cb0b8e1d0c27c877b04ef23ec3e688a30a3d03fe07d810d0f6e1ec431b83e3079e069453980ff182104c6155836481ff1ec43db8943026203fc004422b8f621edc1e7863701f604341f181a514e61ecc59289430f6a2c8c3d386450c7e1624199811302222c5c07a85050ade1724383871f0e86195411586d10daa14e455b866105562682115c3770bc21dec55f872c82631ec43db83cf0c6e03ec08683e3034a29cc0ae8aef03161ecc59283770bc21ed459187a70c8a0f5c06e83650e86170c0988b1301e203ac55b89ad0daa0cb42c481130ef62c5c47b856f0f961c1c46e872c82631ecc3d887b7164a0ddc2f081af01de1ed459187a70c920f8c1f086d30b021dec47b88fb11fe1f2c3e687d10ff622c445188150c5e14845e88475032a117c58884d709aa260457e80d9151a01540198a89135a0cc40a440ff8f621edc1e7863701f604341f181a514e6062c0c480ff16261ec43da87b71646160407d810d0f662c941bb85e1035e03bc3d3864907c60f841ee83d7079e003406c904f04ee26044d687cb06661fec42b88b102920f14061862e81ff1ec43db83cf0c6e04341f181a514e603bc3da87b30c92191431f80f901fe006c4d68113162e14142e4856f0a721b0c12986fd01fb195c25340fb8f661ec43db8b250bc203f43e580fb0f4e1ed459188f7026219ac5808ab706ee1dfc36886d3162603fc60a8c26826303f43e5880f04560dd43d887b701de0f5c1f080fb049e2a7c324813112860f8c03a822913022e5406a80d91fee088411180e104ca429c5df43758f621edc07783d707c203ec1278a9f0c9204c407e87cb11ee1ecc59283770bc2250c3da8b230f4e0f8c5808b690efe2adc03a86d1182a26047fb80d8826303ec07787b70f620f841eb81950262093c54f867100f62da2098c0fb01fa1f2c47b87b30f621edc59283770bc2250c3da8b230f4e19ac4718b010efe2adc3698c150a0e2c4a07dc7b70f621ecc59287b516460ddc07e87cb11ee17843d380fb0cd61dfc3698b1316022adc201837481f703ec07e87cb1142)))) (q (q (ReplayFast.packedGroup 6 0x235615488471109234e2d88502919b1ab446388ae918b17942e448bd835e41aa37ac4e10de902ae0d880aa8e3f06bc38f48bb835e403245cc3e721751e9e2c187a68d5f0384357457b8f5a15ea358c0110d6108ae008822a82171eac08548ad8f5a2c0243bc33d208d218619b906e8e631eb4398472f8f5a1cba3cac7a90f291e5e3d487968f271ea43c940c583660312396c7ad0e591de63d58778819706cc06540c78366031a355c7af0d5505260d88148828b06c40a241478362051a3bdc7ab0ef51dfe3d5877e8eef1eac3bb477d8f561df2356c7af0d5920d6430883490a722e443b48179172205a144c85305111f1e42987c6908f214c423480d90a620323f0c8530fc1202e456880a8fef22b43fb47df915a1f7a449c8cd1125222e466888a9073233441c48a991c222a2444c8f9111122d646288d49013231440448b391b222f23eec8d90fb91f6647587d8916323a4469462f917618ba457c8b50c5d2176459862e90b722c4317483b915e18ba1e2c85d07891ee642d83c4851320ec14440018f7200023e3c7c700011ef63de800093fb0f9c7e940c9836603220ccc1ad033109ee3d9827a8ce31ecc338470f83761c3a216c0170859134e00e84d282fb0f9c0be437580320dd2076c1b301d9276e3d790b293970f9c85849af87da2c224d6c593210526860db9094930b06d48494981867a42424bdc4ed20fd25be00a9000928b1ecc8204943867a412249dc019207503660dd80d881a706ec06940d78376035a207c3e7081d03560dd80d4830706dc0c1446187d611820d4c1b5035106960da81a4881b0f9c206441387ce104a288c3ed0a21143e1f6850e8a1b0fb428649358f5e3e82205c3e7081510ae1f4842a88530fa4214451387da144a28ac3ed0a29118e1f584628f1f1ecc3c747418f6a1d0239fc7b50e7d1cf63da873c8e771ed439d41a7836a069a3d2c7b10f491e363d9878c8f171ecc3c547898f661e2242cc38720cd20ae0fe83c510b22384415485f878a18bc838885e90ab21541e24905878a218442f48f7899a3fea477c0cd0121237e06680b0906f241441b48db8916093a465c0110899232612082228f831f0400048a384ca07c2450cfa317de19a462247cf80d61f3a43cc7b30f623fc243ac8c511dd200631f86370b9503d640087fd0f6603d440087471599218e3db87b301de2c6c3a38ae690af32142368c22909f086c34848498a0620c6037889a905b01bc2da845c902b20545cb8a8305e62f6a40cc74f2006140a40aca8305e20bd45cd480f97e232541788c0e90031ecc07a8abb0e8a2af23fec74b0e92022a3f7c7b3032a2b7c3a28adc8fcb1f4c4b380a112dd1f4e04d809d145d1f465828b030cde2a4a3e7c187004e02a40008fbd0fc91e9e0d7832f02911bd6020827f00ea0c9a371c6e30dea1952387c29501a91bfe309856a8d5f0c2416083a3027119c61c5878c8c4f13b42f2864c87c71ebc357427b8df217b43c542538f660d04376873c82170ddc3be41058216000c082417d8cb2104a0acc58d0c22139c32640f9836601dc2ef817c81ef06bc1b9807502f903c60008c3d02dd03a635f83ed01be14c428940ab86661624317893b0289022e3d887b301d226bc12980ab01161ed4593894507c618dc1e7800d029603dc0048ab901d6037458a81a50dae24d413281ed00a602c2074c0ab00661ecc3d887b5164e25143d383e30c6e0f3c0d883330b12052440088b911ca003400480db01be03740d28a750e1e1c1c39740ab81561ec43d9808b0f6a2c9c4a280f1135e03dc06d8ab9001203e458a86d7191102ae3d887b30c920f841f180ab01b22614074864507ba056456389ae81e31ec43d9864907c20f8c05580d9130a03a456340ab81d21ecc3d8894507c61924322863707ba0f3c009800901ba036c06f8159034a189c4d78a750e1e1c1c055844f15fd02ae3d987b10f6a2c9c2c483330362094c04b80ef0f4e0f741e780450e5e2a2c46d88e5120a22e441b8801028a044456a906f06322abc0ed827b015503a607887b30f622514622801b01d200222c0c01d001104d600d800881d3036c06f887901d103c63d987b1128a04d400480dd01e104d600e87ce81e31ecc3d880f1128a1bfc00e866100121ecc3d88253128a0f741eb83cf0b02429c1b28bef04ca10ac32a81f1026a42022c0cc0b04a61ecc3d88af106a632446008bef024f099411240f1887e1f3c00e87b30f6225141f186490c7e0f841eb80f1151619c406e82d71fa603645b389850306285c09385808ce30f743d987b1128a0f8c3228637079e002406d81a5175619c40ac89ae8ce31ecc3d88a7504a60f741e781110ce22b54212906f017103c63e78661003a1ecc3d8894507c619241f081f303ae07543e889af1196261406c80871fa603c420947d18f661ec44a2864507ba42d23e7c7b30f62251437f87cd8036298a37fc08b19122f2c3d987b107ba0f5c1738c0b058e2ae2338c7b30f622c640898baa8c4f2cfc0458b4f0f661ec4322863f168e14e428e8b148b0b196c7ed458180ee2c3a0ffc33103fd10463628fb284a7094c3d887b30c920f841f1841101ae26145c38b4b017a2d9a216c48b011d094e3d987b1128a323406d82528823094c3d987b1128a2e92129c7b30f6218dc1e783e3035229d45c381871755064e46780fb9172) (ReplayFast.packedGroup 6 0x25e432f86610c7e18dc85e85cb006e19242518c23192125e6644863f0c6e42f42e583d7030600dc32484a30f6e1ec435183e107ba0f3c12789790fa216d45ea8b73045209b44ea81a702be288a3e8c7b70f661f424bcc03707ae0f841278c890c7e18dc85e85cb0306192425187b70f621a8c5b48c970b6a2a4c501807504da03544bc4c89806e2d9c2398c84984700dc3d98c851912308c3b6846d0b6a2c12585c30b027123be00588ee952b1ed43d98b0b0cde2a5284cc5b10a010ffe85e80370c9218fc1ff849c97cf21fc5d9c06f08b92d2e836885c95f314741fc4ab790860a92554c6511fb104a67e481c681df16cc094408b81de19b4045480580d6009c4024a85949e28d408b899094b31d1452c48e380d62eba431c48b08c1214e6008beb17ce1dd60378ab68d1f08e400a81d48b8b1b2428245858e0e1e5226fc6c30add10de00d840e8383003c0e044038a76140a01bd0bd18be228426f84cd0952105401b90bd0fd6094433587b70f661dd45c385851f4627a4860806d214a2f2c5f78411080621f443d802918de32443f18fc91f6a16bc05380bb09c2218c35588cf10a617141f78659086e1a441138b208b8b1a3c2e248638b0a0f841ee821117961fac3db8863150a086c5028aa9045617123bac467213219648618c228b8b308c85783fa89bf2ecc01b41c1840a075201bcaf909be1dd463790bd18be19641f388a10b0a42645548a831796119c24c822719222d9c2e285af00d210fc471845b16960b0c43d88850fb63f243e3807d006e070226fcc89114242842c28bcb15f2196484c849916ce42f462f80690f6e1ecc348822708ce12a4863887b1f92137c00d903ca18f42f422c8c5e89bf071c16384de95f31a3c57c8c888d1f42f43db87b30c9218fc32b8aa90d1e4316120849e95f32be44f450c3a17a317c3db87b308ce11bc34a824116cd2be63688c23217a317c450841118de42bc57c83f9192221a42d78fdd0a01430645084110c7e18dc2e34afb8cae195257cd0bd0c7e18dc2e3840291c71ed43d988e307fa1c1256dc3d7079e03741b24ad98f6a1ecc58f874715d11ff6322863701ca03842b745c58cae1d0c85e87eb0f661ec431f86371552195410d86bf0b8a2b6c3fe8ad895b71ecc3d88ad715f61d1c57c4ad995b61d1456c490992121ab285ed0a1097e2282427c3eb0ca9100e3f587b70f661ec43b084030c9e213a85dc06b0f8542e67e481c2a16f090411050b581ca14523e4c7b30f6218fc31b83d7079e1f2400450b38cb61952858c62d10b542be637851d19112b460328ad0951b01945464909918e2422856c20503d942a62488460940b28145a550a786761cfa1c1c1830706041a84fc5e30b95425636580dd05ae0afa849c01d081d42461d681a6a11f02e4059908d851e036265ac023005a32d2562c2511589420e217842a97572eac5d483e4a10318b483c507f88da0fec22d85170b3e144a838c2e903dd41be27486b8a0d7009c61550678f8220240b85061834a02e2829c38105160f925b1c7690ec6179c63a4b6196c62d841f2504f8a3a1b82824c2f10549411e27786b89a1b190432581b7037612740474bbf8ad604ea57ec47308da34321f9c3f310ce21fc22c84a9177e3fea168c6cb05a22bf2820c14b020d40ee7048b3f8a862cfa811c4e9085140368308796a00321fc22d4fff85b20af260ac66718290b7e16f8ace9ff3167c2804ff789e21c3a1f9c3f3085e10ac5dfc53b177d3fce27f8ff1885e14ec2154fe381ca0b027edc3370f3e0c727e5c0210f7d3ef623683fa98571efc5d7887f18553eee1548fb390861f027d3c2510f9d3e8636485130a22152c2df4c9589722c8a63dc7690ec20dfc3c74c75870a1e3a634c2f30551319607282be96db10a45b6842a864710fc215431f86460f2418f4c518956216a624c59f0a26311628b8b0f961e0fea295c0df0a56144a61ec65d0a5a104a616c3f718572a8422c4c2797e2144a2dfc5b90b7e193260ac6651d6530463338ea6981f199c7634c0b9f922c82602c52d0a222fc6001841297b71b2428a4bd19f6a0fda5dfc4ff1132225443f8fb508b22a841f94bb3885e10a25d7cb0f07ed2e7e22e8b9ba05214025cac01f11352db6264856e96b316c455a4b4f958e07b25a3c2f316212cfe17a802d02491f863f0886c96633fec21584a9085e2cbe7db8458964f004421f9076964b0ccc42f4b23887610a2590c1f703852c76272840e96371fcc0924b19902e0f1258bc59f0a052c560a58b13801a0182588c2c705492c3e7da8000961b033402f4b098296016a581c01f0f852c063e1884505492bfe3e3888508b12bf61ac82be95e30cdc18e48f98cc223e2171c2e303b12bbe3a8865495db1e743504adf84be08040f64ad59f6a0fca569c49708252b4605e807c959b13a414d86b8958f07cc0e14ac585d207c255fc8d308ba2af629d8ab989523fea55bc5b1085210ac254853b156b117481488d2956312a443f845c955f00843e14aad899a10a2551c3890f1d2a862178a9f895210a254ec6bd0f061d9a546c01f017a1efc3ee807c95170b1c1528a899f96071a541c3e70d7a03f253ac3e911d129ce28e84fe9453052c0814a17916e242a50ac6610825284e330801d082523e600e81d891d713fc7f283fa91d31af47ff48e188e6116246cc0271b0d)) (q (ReplayFast.packedGroup 6 0x3943668137058240b41d181a70ab6444a09bc6cd01ca0ea409b81a72227183c28a51118b661402887c5930b1610aa124c463096a12f43e885e90b91090e121824907c9443627f83859fca0fe213dc38504f5442e260846082b30fa42128159212617ac2695023a0aa408c35c510988523fec2c6844ea20f131c2305105862207c2881c54109fd440627a80d6a1ff08e411150fd889e10aa87dc3b10c36069a87cc223044a08dc11890f784c60f92876c23921d943d6274869d044208c411d86b8a1e708ec32d8692a1e30cec1f250ef8cbe1b4a876c22104462014347496b8be225aa875c51d184543a611c823b094d439e1d783a5044943962cc859509a52f5e1d38bd6a1c71d943b486bd0f1d438600e8661219525ae4b5878d21bf0dfc11150dd8c2e0eac3d250db942a118286cc6a121af1a9c86ac2910d7105660ac861109a6162c31f4a15803a198450a84632126164c30585e309ce18fa869c461219340742148ffb0c4f182431350c18c2a4242347c01504721a3c86090c903b143462d78b9e973716c45cd8bb2a19f42c43bd50cd84a20882865c223044207540ec90c706f2432a864c3792191432e1d090c9851a0f92863c1d9067a0752861c00f041a075a860c239002a1a3c19e81d8a17b18540d350a1801e081485050af8bd618fa850c1d50702075a252c56902791286252863d0941236e24488daa11310cc1fb4ab58b5e2ad27d0c2651f42049a83ec22506f6088283ac259053607b2834c2670441414e3ae8a208c4f16343135035a052140a38ac33b214e1d0438a8afaa00b0d6c1114ff590ce3fbe43f90a49f4b121c21e863e9f4708947d0c1ed04420e7c64bc337191106a61128c89044104de1d481370c2a06a2648c2671922316c1d481a69923186430d86a699130a4c1bd83e4990b10942684c7f837606e40078c7e961706d40dc8b0a98ff081402d4c6f837606d46004c5f803206dc0dc80dd2069308e5f783fa98170d8c2e44c0184ca02c25fbc46707f52fbe7f2850097d719a45ff4825981620925eac26d037606d40584bcb97fe19a45ec4bb98036040a5cbc1b7037203740814b878d9a14425bcc6910d260e142f8878a96e718540d14b698b162d9e308863e960f1e6c3914acd8d461a9c56681ec960b170c2314adb8d960afa56cc3a30c1e0692565c6cb05792af606c828f044102b635080ad0d452a6e19d87409533163c39f4a9581c61584362851095270d143a04a7fa0d208b2510c6131441298e05b8a278c2a04dc1d481a494430eac39087a493a71224230496b87121a343c6495792ae01dc03d896a92af274c03c8956940b0a7406c49e98b1a166c09e49798caa228633f86b890ef15a47fd486b8b3a1d02372c6e50ca9214e13390b6900b08841d082228ffb17942f585128fa30254047829501ad1ede24784608f6b009c3f187f301522af40924037806e414a3d9c0371f4116fe01b85be8c4f00dc3134159806e05623d8c03720e9193601b907c8c9300dc43b4645806e422231fc0370c990f9601b83e48c6f002c0a888008b8b08d411044a3806e08840f681f1046a0cdc1f24037a17a00da208c53b08450f862cf901c87af0f7453741cb82be27ea0cac847054d03d643583f8811707cc0eb403788221ff401b85c5011500de01b86490c7e128c00b849c81171ff400987b30f6218fc31b808b100a19143fe803707ae0f84127800f1fea19240e5844f1142086c0f68852811727a40ca808b11420fa407a865504461d7c3e88a050f6e1ed44bc4a0598be16c445083e901ea1954361870918fd27a60ca8c5f08e62d9a3fec7fd207a22823fec7fd11420fa407a86550d86036c5dc8fa30cce2e5a45cc39d0f2d171645080f50b891ff645083e901ea1ff4208c411192121e628e88ea90e71b2432a485792061e5a3fec6550d921b0c7d188a1021a18dc322856f1ff612a462f8c0117d62fdc03787fc902b280c530815d15b9203e4d88a2702ca2882402c5c70ec92006066805c8ffb150c5ac47ef8d9614120cac0371909022e04581948fa31edc3d987d115262a6c3368a988fa3089c3db87b31f4a1f423f5c01d03a9104645087eb082227a23f5cc5f18de16bc3db87b11f461fac5f7826d0d422e1c254806d00523f42386ca1914f6044c4cb440785de0a921ffc56906350f76575815d142103d685e80f518bd0f3e2af851481eb03d44028c9081eb21e43a180f5002a08e4203822281eb21e400988b907fe1d0c7d190bd0ca2193c01b87b50f620f741e7840710020024386872315520c8407a881501ca21cc42b87ee8e1b1944004874310020ffc20388b91f4642f401b83dd079e28143fe831b01ea203c40a80e310e61fbc565808b0e1a2b62502c64f1f46194400487b111421ed41ee83cf0e4a29fc06e8318917321e47d188a10f62194432787b507ba0f3c00b89e90e4a29fc53183188f9302ec11544078ca22b6c00443ff9f460f841ee8649217a18fc01b849d04220ffc20384090e8621e445087b310021f24043822b117232145e58a050b6a1db454347c98c9e194485e87c90445275606f900492f32a545834801a17a20023f7c7b3032a2c143a387ee90f325e4402c63f0f621ecc3278761217a18dc2e38c010ec60d242cf87b70d46094435084a907ba0f3c7d1826d10f243045bc81a7063620147f78b9692f3) (q (ReplayFast.packedGroup 6 0x22ac8228a66915706dc0dc85170209151e0db83d50c8206e42a38a110f1e22ac507c6ed0dd604124f9c03f050644ac0a448ab8c820f540db854714221e343c786bd036a270c1c88919132a192c1ef8a0f0d722834455836713c623a637b8654915706dc0dd8959050e162419987ad0da206ac454c90511ce1cc23c9c03308991dce47482108ee31c243ca4547836a06dc4e18391132a0db42a38a0f066606dc0dd89590356192c1ef86b9141a0a1c27190088a8f0db43d581b5036e270c1c881bb12b226541dc864707b606ac32583df0a8e04ac35c873f0e82283438386d1050e1e4c483890d0c5a24143bd832b0bb2278c301c6f31411151e3b586470c720f6c1e685470f4a1cf435e87668a8f06d40db89c3132a0ee40dc87190e2e279c09f81110f362eea1dcc639036a06dc1ea8641079a06e43a1878d142e1e941dc87130e321c5c09f85470c060d4c4ca877302ba0f7448c8a0b13ce04743b84773836a06e409f864107aa1d0c3c6891f14de28f453481170ee32eb45cc876d05762ec437886548c0706d40dc864107aa1d0c3c681bb035606dc32583df14a225d457589f513462b9455d87ab0bc20ddc2be8603064a0e5435c8ae7050e138c42f45478e8618e41e687a50e0e19041ea878d036a06ac0dc85a50b6616b4396898b03961eac3b8815f13222a14527857d10ba22a42a347718f5606d40dc813f037606ac0db89b912aa27944f98111064a0e542be8547175a22ac45387731006215441d80c3028d1cb60da81b70e590ee650b864107aa1d0c3c681b5036e46b41dc872d82d605943a489c887731d0c31c83cd0f4a1c1c0dd81b713f20ee4396899102be255427184d713ee1a644f7472d93161624199864107aa1d0c3c681cb0f5616b42d281bb035606dc32583df116e239435c872d0ee2217c8d7815f12aa0a1c4fb51af837606d44b0828714a50ee632083d50e861e340e5898b0c720f343d28707235e0ee24fcc1b5036e29540af89f8839706d40db81caa35f06ec0db899102be0e644aa89dd09c61a6c4fb4991837606d44b084e309ae294c34c8a4a931706d40db81b91316057c4c843b9876e0ed41dc85ad0b4a06d40d581b70c960f7c2c488b711ca233c35c872d0eda1ab4529815f13ed46b63a18639079a285c3d287070c820f543c681bb036a06ac32583df03721ae48d891af14a225d457589a315d22b9c3d583770666162414384e3235a200c4828189028946be0dd81b503560d341a8899502ba29b45378967235e29aa8d8c1bb035606dc0dc89f51422283c4ac898d141a0d341a891af8f560ccc2c4828709c624148d6c8e711a21cb43b686aca357283c0ae8a6ca34f05742f08a6e932b06d40db81b9132a05744c64b4b8f5a0ccc2c48b4b0e5d285e32083d50e861e340dd81b5036e192c1ef812b2342467c4ba8a17050e46a250bc1b713ea19041ea87430f1a2bac2f08377036a2944303839d0f5206ac32583df142e241448687990e0e469c8d4c6b915cd469e0d581b9134606ec4ba864707b6138c42f85890e7e2ba250bc1b514a2181c1ce81b9134606ec4ba87a90c8e0f6c0d5832506660cac55d8ae91566469457384e30e7e462c383871b15c61e645728577142d469632583df0d71468e06487ed0f712c660888325163206628d0c1b5036e1d2c3a383d6a33f06d40db87450397072c52b519d837606dc1ea83df049e005c047519b8916005c431846322161ec42075199866a0c828cbc28b049d2a762f28a9ca32b10a47fd842f0a7644325f3cbe71131464e1ab8222a1fb460c87e51918c1215b28c7c1b1035a1504091518d8c2a06928c5c3410de61d028c4c29501b1461e03587c6a30b09b41124b5980de2d628c1c42b09ce3fea8adc4bf08c2456c35251818d762bea8bfc6c30ed1415e88f85b320ad45f623184e5203945ee35e87810ecd45e6008840ca2ef221422e5175908222641538501058645ce28b8108a2e309a412d83e495a7005c569516f857e0cd4160516d838e0a9c8b5c22722d30d241114a1588be285264bc39f03b2325c5674bdb887a41da5b4c4e50d921ff43648bdb16d2144a269c3e709a5400e28090030e99459e4e9860b08c5459635e8afaa2c708a40e15161837606dc00a808e87ff0f6c0da83cd037204e41ff813aa2bf01ac0338b54a2bb31043348beca2b71a14110515980c6455e02e800f042145561a482a6a2a7099c3525151837606e4005805ca29f150c7eb514d98a6199c5f0514b8cd219945fa51498eda22728a3c317027145162a082ef1fad450e0dd81b5016545063348be8a27f06ec0da826d098e02da89ec1bb036a1304059513b8cd22dda89cc5110dde1c8a89bcbd500d62e1289acc39086607dc4b94a8995120a9a899c6b90d4944c613680b08f9706d40dc80e30f9544be5f48669187144b60098b64a2573f0c649512986ee1dea893c66716a129de11381c6933f12a40594971837606e453b899f007e25c2892c66716dd448e24886950eae118a890c33d066a07ba88fc5b30a05447602d806109ea1c3a7f7c02b095a3fbc3df511b80c2016c2c684f50c7d446614c828d016915d614384e307c50be61998589028e0be406445718aea18cc2b8511787da0fa42c6856aa22b0f9c1f486350c661122889c46908d62172845c337211540b6199872c8ab700a400f8cbc826f) (ReplayFast.packedGroup 6 0x25448d289c509c61ebc48a81ab07aa19043728575119e22dc2ea85d1139222944df46e5836e06d40dc89870afa16244e087d5138d0f8e0db8161072e05940b581b5122a0f5432083e306da0d9c4e489b50f1e135637b86e487c70e5c0b0816b02ca06d40db85fd025617ec4de869f13660e3c0dc89870bf227043ea89c7066606ec4a891a5138a138c14381ab20110e5e0dd81b50c960f7c3b98961117246940b0898b072e27e42c481ab036a06dc3b989b90bae13543d3812b0bfa0f8a3d3c64b07be1ae40da877309aa05844c5839713f216240db89b90bae06ac3d383e3916e233c52991af07c522ee40181488f4f05840da87730bf6292c34f82248cdf12fc62e439789aa06d43b98161036e242c1cb866f0bf217f452787d5025513560da87730c960f7c3d787a6872f06d43b981b7137205844c5864707b6160c2be8587149a293c52387d5025646948d784d50e7e1d048c5871b0dd628c451a81cb06e20cac1cb88ba89ab06d40dd8961036e26e4325864100e201dc26a8a48921706d40dd89610c960f7c45cc4e30f4d19be0b081b5036e1dcc4dc85d7035622dc42d862f11fe402c83188030cdd1e9e35c8a528cdf05840da81b70ee626e40b185d713160ee432383db0cde1b443a0466f836a06ec4b081b713720f54320912914ae1e3c37586ed149a28c4195836f15ca19ba3b9c1bb036e05840af8955234a27dc27181b50f4e04ac3d487730bfe262c1dc864707b606ac1ea86410f2e242c474878d0396175445b858913f222e43a048e987aa190487148b98da2241c316890b035606dc2ea877b116e0dc42c189e10de627c23d3c1b702c2057c32583df0f4e1ae44fb47a7836e05840af898b0772191c1ed81b503721e9c4fc88510faa279409f811117761e6c39f47a7837606dc0af895509c60a1c3d785ff131606ac2c487a7036e245c1ea86410baa17444fd89f1114b1b8c3c747a7916e233c1f14773837606dc0b0815f12aa245c0b4898b077206d41db839d031a06241cc8395025627744f2869b10a227dc4fc84e305f200d401f87c3139a20a43b981e903ce2fe43cd88a4865f0e741cc812b0d362a9a0b0c1610c960f7c19791a88df32b8434e8aa687bb181c45c432f837205844d1832f15d2162419986f9125e06dc4fa81bb12ea06d452881ab07aa190414384e30a8e0f743c6878f0d7a1e9c076836f11d22aca3d3c1b9134606ec4ba81b514a206340c48399072a0be45538abb032300cc01f908b150103b60c884e3050e217c1e2817b01f62fcc07681870289064614381908a8f0a1c2c4833306ee151c0c8c19103160f145f981448a8f0ddc2f084e3050e1624199885f031202aa197c6f902c206e44d181b7037625d40da8a510772191c5088547065e0c941958a8115762acc8d2885115ce04ac2718607152606e44d181b713ea06d452881ab0da21bcc3768ae307ba176c2c190ce8df3058432583df0f5e46a22a3c161175a28442a381b9134606dc4fa81bb12ea06d452883b90c8e0f6c0d583c520f22fcc3168b2b150200fc3d38ae30df21d02595c161175a28442a381bb12ea0ee48d28b2b09c62b9a5d6c1b514a206dc1ce83950256214455d4a11836e05844fa81b514a20f54320836f06ee2acc50883dc965706e44d181b713ea06d4528864703560f1483c8bf30c5a2a4c37c8ae30bb6160c42f818b0289285e5f9858715c91be636886eb07ba17843bd4547837625d414391a515cd05861dc81bb036a06ac0db89950a8e05741b5896702c2187c31486230b0615f42c48a6714d229b40ff87d502560d544f986f9120927ce32381b5065e0cac50e8a330de62a4a1aac64707b606d448689010f2a1c1c39e86d10dd60d523eac64707b61c5c39f41ff836a06dc1c68393147a21440954161836a151c0ae81bb12ce0dac4ca81ab036e058450e803f05060cbc50b812b165629ac3d784e313e60e3451e885114da0c9c1978283007e06d40db83d507be01c403a880f0292093c3ff81bd0faa07fa4f9c32f13e52cae0dd81b512ce06ac34c869b14ca02dc51784d70fa60e3c59591a2942f265419781bb036a05744b3836b03561ea41c989f282c306d42a3815d0376259c4ca83b9035606dc1ea8641142e05841da832506660cac51e8a6d1466469453584e310a204ac45587070e3629a43008795121622dc8d38a118dda1e3a455c64707b61cfa428c64707b61c6439f41618a8e05740da891f077206dc0b0838f071a0e4c5178a3d025607a43b98851114b18e41ed83cd0f4a0c6c365876690a31e6c647477383d20f6c1ea864107be1e343b9878e82c3151c0ae81bb036a259c0b086f9850e28420b0c54702ba285c0da836b0772191c0d58905120222ac519816114da2a4c36886ed234e0d563bd8a6e82c3151c0ae81b5115628cc4ca81bb12ce06ac50b836b19263f0c1e28ae5234a29ac373885510a22414452890102c20f5432083550f1e1b4437c8a670bb619ba455c1ab0a8e057450b836b19263f0c4ca88ab029119be0a480f90a4200d45d743558a8e0dac0ae83b9036a06dc8d38a6f02161dec36a866f0da228cc4078943053e0d52572c0410291285e0da87af1423469453548ab836a151c0ae864b07be22ac3d786b914d522ae2a381b502ba26540dd89670082296c01982c306d6191c0d581b70c960f1437380f9102a))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec4b3899502f205ec07b838f145e0e340c68a3c832303b44ca815d02f205ec07b81ff146216240da81b7072604ac1c78a2f071a28f40dd896706d6058433581ab0d3628342718191101e1a3453080770bbe07e446780fb111a22dc063847d095e1a7c53241f9837606d44ed89668323138c03a822d106603ec065818d806600fc8458a1c82f706ec0da80ed02ba259c0b081b70f5e1eac5068a6f0d021a0c530809300ee2ca20bcc1bb036a03b40ae896704f20a1c5178a0d0d3606ec0da80ed02ba259c1438a0d02c206dc13f880f0d0a298403b868307ae1d941cb88c916e103de0da80ed02ba0dac4ca81ab036e0f5432080f70c3e188c2be85830b1229a45338a310faa27cc095890506aa1d0c8d086eb0f1503de0da80ed02ba26540b0866b036e03dc1928333065628f45188a3310a204ac07c83d7234e468408588f5120605e43008a690e3622aa0bcc7950e0e22aa07cc64707aa190412986ed22fe1e2a07bc1bb036a03b40ae896706d6265432381ab036e192c3dc890520f20f14463890120162fcc50b8a5b01f205e407b885f0bbe176c40a81490df2299a07bc0ed02ba06d40dd896706d60584335861d0d5a283407b83d70efa0e5c34c869b0fa6299207bc1bb036a03b40ae896702c206dc34180f7101d05e60d580ed06d641e407c87b9118e1fb40dd81b502ba259c0b0866b036e031c03a8077101e205434288cd141903e60dd81b501da05744b3836b02c219ac0db84dd09c620545068685101e01d453f40ed82c20f6c0dd81b5035606dc1e681b9125e29444d1897502f20c9c1e08a310f5a162407c865722f62aac095839d0c0e03b4573817b15c21a7455391810caa09e404c86c10f722c6441c89e504aa076c18d417b835606d452881bb12ea06e44d183c114621eb42c4832702f206dc0b080f90cae24bc8bd8aab02560e740768ae70c0e07e433584d7013605ec13f8a8f0d060f5c2f088b711fe1dfa0bdc7b910be1fb40bd80c681f306e44d183c1146216243d6832702f206ec4ba81b514a206ac07c8ae7050e138c076818d03120e641ca82f9154e06444f240f9836a29440db832f078228c43d6832703f205e40dd897502c219ac0d581b70a8e241407c8901151e01d45b580930d020f5c2f0877e8a8f06e44d183c1146216243d681f902f206ec4ba81b514a2058433581ab036e09fc13c8a8f154e2bbc342869b07ae2b7409585e10efe137430390b08783191c1ed874102c2195c4978a56864f07e40bc81bb12ea06e44d181b514a2058433581ab036e0f041928333065627945188ab310a204ac30383270dda1bcc1eb8ae30bc2160c3bf871f11fe01d403b88b7151e2054271868515cd0c9e0dc89a3066628c419289e50c8e2a6a0fcc1b91346191c36881f9064a0ccc4f28a9b146107e60dd897503f22a3c13f81790372268c0d583270c52188c2c480f714621b9c5d683c4864f06ec4ba81f9151e01d413f81b91346191c0da81b70c961bd456b85470c4a177c2ed8327102a2b8c37cc0332089151e0dd89750372268c0fc8a8f00ea09fc3688179036a294432381ab01ee1eec40886e7007e3f0c54081451526062451887ad078907e63688179037625d40dc89a3036a29440b0864707b62bbc1eb87ab0bc203e41df828715ce1d043428a3115ba162426e807703f222f4408818b1f86051207ccaef07ae06ec4ba81b514a205842a38ae70d0a2b7426e807701f21fb4063809901361be207cc1bb12ea058457783d70a8e2b9c3428add02f2204c07c4b258d9a1e9a2a3c7ab037625d40dc89a3036a294432383db0356151c3a08a3095df05e40dd897502c21a0c3468ae715ba01dc2ef8aef102607e2577c1bb12ea138c14381610cd62bae46386ac82f305841dd83bd06e605e41b78377151e2acc575868315ce2bbc0dd897509c606e44d18647064e160c2c48ae3231628c2577ca8f156606ec4ba81b913460f6c1ef8033007e41345404ae98efe13748584abb836e06ec4ac89f502c209fc14389d70d062832555c639079a29c636987a494b31a048cf488989ba01dc42d888908f91dde52c816122f61b4433581b5036e06e448b8a4f0256283c0da81b713720e742ff81cb233e1754538877694b305848bd86d10cd606d40db816502d62454527812b0e9617f41c98a5913920db43bc8a7190ae23d252cc1b9036e283a164c1b5036e05848bd8919149e04ac4e18391132a1b440d5834d23420d4c37689e3065641e482e82c8941b06d40db8a0d02ba29aa52bc6d31155293e31c83cd23021e92518ca3115d10f5e0da81b707ad28d611d821e946306d40db91aa93cb06d40db8abb146a057c4f247c5858e1f1427f4a11836a06e4001813a93f7112402e49c18d0e2bba4dac69f0ec925b60dd81b712da01dc4eb497d8f3645fa485c1bb036a29944be80991555241e362855d0a2923a6263901c919b0a1c35648b9850e138c46648a58b122c923d3c3ed0ca91dce24884628e93192c32083eb07ce1272372c3db07be085a1f1c26703d90ee681a845a872f0e5c3a4874714e10e5e52c8a5082c3191c1ed81bb036a06ac0db83d50c8206e41dc8161072e05ac0b2898712a246944e287af09c60f8c372812b11d20e4c3c687971392241c48185d506da18b441d877b0b121b443a089c68dcb0f8c0db8161072e05ac0dd81b502ca) (ReplayFast.packedGroup 6 0x16243d6816101f206d40dd89610c8e06ac325817914a61a644c8869b149620ec3178a2b1122200c45d809d09662b940198415089a291a0bcc66b035622e207cc1b5017e262c06381610cd618842d585fb14961a6452981b50376258419985890c8e192c33788cd119e234450b88bb0f26291a063c0bf0c8e0f6c0da80c702be059452a8741018e02fc0b2815f036a29540b08657036a246c52b40c7817e191c1ed80c70eee1d02076c5690855031e0da81b713f205ac4e340bf82c2191c1ed81bb036e03b448c89f512b2031c13f828713ae283433f80bf14621d04369873e817f058407680c7036e27d40dd8959050e283405f8abb07ae09fc4eb86851406177426e867f0506273c13c89df077e0f0c0da89c30372263448c866b03560f342c480f9028e0434088818b13ce22dc43088ff115a278c156865481f303b40638abb07ae06dc0dd895904fe275c0b089f5050e28343428a030bba13741de83c3036a270c33581ab0ff63f0c316885d0efa18140bc8a068183061c0c78a97028d02fe0db81bb12b20a0c4e7827913be09fc4eb83db07be00cc06080bf0432085c125827316a9031e0da81b701da270c0dc898d037625644fa83db07be031c0bd81870132026c4ef8a070d3e06341dd836906ce275c4f180f9146216240c88147006600fc82689ce832306dc076817b036a270c0dd89590132277c04d8a070d3e27d409581ff031e0e4442b87f8831b06d40db80ed018e05ec4e181bb12b202644ef809b140e1a7c09587a903fe063c0c389f5072206e44c6864707b606ac0c881f91462063442a8c9312063f0c3ca81470e0e160c39e86eb141107e62c483331f9d06460ff81b701da06d44e181bb12b205ec0c780c713ea0e440dc898d123205841ed81ab07be00cc01f89cf032228c43d6833310aa324c481906d03f21e5c129812a83ff06dc07681b51386031c4fa83910372263448c816103560f5432081fe82f7031c0db80ed13ea06d44e183910372263448c816103560f54320817b03ff1d0c1a6878b0da2195c555812b0f520b245188589066622a20bdc1b701da27d40da89c302ce06e44c681bb12b205ec019803f006a273c3e1882103fe0da41b389d70386278c4c081c9024e2dd20ffc1b9036e03b44c680c7037625640bd803f139e064451883330f5a27d40da89c300660e4448c816107b606ac1ef83c51926205c83681f903fe094e3a890b3043107fe0db80ed13ea06d44e18391037226341ed81ab079a04ac8bf87690c0e1b2c0cc8b19021a0c744f341f9837206dc076898d139e064451883330b120f54320878b0da21cc20c8c1b9036e191c5078a9282f7031c0bd81b701da27d40da89c3072206ec4ac81610c8e0f6c0d580c901f606440fc8a310e7a0634129917b13c62ccc1b383c483f306dc0dd80ed12b205ec06480fb018e27d40da89c3072206e44c681610c8e18e41ed81ab079a1eb419982f9078a0434088811306d20d9c4f38a0b13ae278c18e856f0d120ab43d34191836e06ec076895902f603243f3890301f627d40da89c3072206e44c68707032228c417c81110226062c4f38a0b0f2a1c840954191818e06dc07689f5036a270c1c8891902c206ac0c68191078a0da41b389d713c61a2407c87130ca906460db80ed13ea24640b081b50f5e1ea45998a0d02561d4433d8654831b06e40db80ed131a0c9419589e713c6214407c40c782f606dc07689f5036a270c0b38391037625641eb818d0c3a17742ec881514120644063812b0eca07e419380c90fce07fc4818584864f06e40db898d03762564020803514022ebc12ac3fd185d07fe0c68191036e03b44fa83d706da1eac0da89c3072206e44c681610cd6191c1ed81ab0fd203ec31683c50ef20ccc368873d146107e607681b7036a270c0dd89590136281c04c89df018e04ac0c6819102f627d40b0866b0d3a0f744848a0c818f06dc0da80ed138606ec4ac80c7140e07e404c869f13bd07e607681b7018e281c1eb818d0bb228240da85dd102a18744fa836d0f5605ec4e18391037226340dd895903562c644f3885114620ccc3dc83c50fda205c0648199006601040898a01141610944d640c7836e03b41eb818d0bb228240da85dd102a18744fa836d0f5605ec4e18391037226340dd89590356026c58c89e710a228c419987b90fda224c06480c7006601040388a0112f626b42288415096106461eb81b5036e03b44e181bb12b227d448c81610c720f343a187470ede05e40958a070f4a026c8c080b3171506360db80ed13ea0f5c1b687ab02f606d44e18391037226340dd8959035606343a3812b02f2281c04d8605163222944f38851146105e63a18639079a06d40db83d701da27d43a3812b0f4a1c1c48c81610c8e0f6c0bc91810e8246c20c6c1b701da27d41b687ab02f606d44e18391037226340b0866b0c8e0f6c0d5877d11ea23fc4808903120a0c94199832b13ce28c44f188510256181c3ca88b70e0e160c301873c82f706dc07689f5036a270c1c881b9131a06ec4ac891902c219ac32381ab0c56189426e84e309ae20545068a070d0a1a041eb89d902f21df44808905064a0ccc4f38715146105e60da81b70e8e03de34c812a81db058433581b501da26540ae817902f603dc1da835103fe28c42c4819107ae469c08588fb1f860524076815d036a)) (q (ReplayFast.packedGroup 6 0x88a061c3d50c82030a063c1b5036e05940b5891507aa19043a1872d0187293c3c540ab836a06dc060812b018e02fc01a8165037205ac4c38589037625443d681610cd606ac06183b3071e26cc06580ab13921df447f88b709c61a6c4e240ab82c2031c3d680bf006a05940b581b5037206dc4c3858901860ecc060812b019603e441a83b70376254433581ab015622bc46380fb1376042c07b880e821701e411640fb815619ac0da81b701f5032e0da81b7122a0f5432085d50ba617444e489bb137e2704371878a818706d40db80c7017e00d40b281b902d6261c2c481bb12a21eb40b0866b01862344065880f06d209fc07c86250baa174c4e489bb01f71a0435689c481f3240433581b5035606dc317877d01562722065c1b7037606d44a881ab019618bc26e84e313761a144e240cb836a06dc07c40c3818e02fc01a8165036a06e40db816b130e0ccc0dd89510f5a05840d580cb101e030c07cc5d50ba6272434689ba818706dc0da80bf006a05ac0d580c70f5a05940dd89510372261c19980cb101e16240b0866b0186272407bc68311722712065c36904fe2412061c0c7017e00d40b281b5037206dc0b58987066616240dd89510f5a058433581ab06da1df448288ff050e09fc45b89c5101e137434289ba8183031c05f803502ca06d40dc81b702d6261c1998589037625443d681610cd606ac3a585fd072603044e485d506da1df447f8901116e241426e84e304fe26ec4e28685101d030601a8393017e17f43a580c702ca06d40dc81b702d6261c19981bb12a21eb40b081ab0182174c4dd86810d1a2714407828706d24032060c161017e00d40b2816b01560e4c2fe874b018e06d40dc81b7130e16243d681ab1076240c3b840ab836e06ec0da895109ba138c4dd8681138900d606387ad017e05840dd81b5035606dc4c58589066602ac32b917b0182057c2eb896112362aac09585fd031602fc0da81b702c202ac32b917b0182057c48d8aab025617f40dd89610bae1b44063898b0b121eb40d5803509ba22dc47280ca806b02fc060815f036a06dc0b080ab0cae45ec48d8aab025617f40dd896102c6175c36880c713160ccc2c487ad149200d40618685101e0dcc03a87ba818706d40dd89610356294c271817a806b06d45248a47037625842c486470c9600cc01a8baf01ee113c46e83fd20c6148452640c182c202ac8bd80bf131606ec0da81b712aa26e40b480c1008200d44f580c30ba617442d289ed175e09544f840c3817e06d40db89b9037625544c581610156195c8bd8917155604ac1ce85ff0da2031c19985890f5a06ac06180f711ca239c45b890509ba138c4f689f70d0a1a044ec40f78b12032e384902c818706dc0dd8955017e262c060803f139a06d44dc81610156195c8bd8917155604ac1ce85ff018e16243d6866b03560a1c13f8279018627dc4e889dd107622dc341884d11fe072c45680f6818306d40db81610156195c8bd8917155604ac05f89b90bfe06ec4aa86d1018e262c19985890f5a19ac0d580cb01f627dc06083bd04fe2744342868313da2ba40e540c1836e06ac4c581bb12aa06d44dc85ff01f627dc1ce80c109ba03e452c89ec81f70a1c27180c0819706dc0b080bf0baa174c0e589ed0d1a088a055c1b7017e02ac0af898b0216174c2e889f10292058405f80ab02be06dc0dd8955019627dc2718287018e262c19985890cd603ec0c3814715d61ffa0a4c1b7029227b207dc1bb036e25542718287019203ec46789da829306ec0db89550c8e192c0198041208a27aa085c1bb036e02fc055815f12aa032c4fb85ff018e262c2c487ad02f2058207bc1b7017e057c0dd895502d2031c4c5833307b60f7c0198035042e422c3e181db13ca211408882a705ed032e0dd81b7017e02ac0af89550bfe031c4c583330b121eb40b0866b036a06ac0c880f7139a042c31788af116e1fc4401888b11fe05244e8827f019627b43408189039627643a2885f02560e6434d89dc829306440db898b0666162433583db07be1a0c0e588ad13c2072440d8148819706ec0db89550c8e192c13f8079019611fc019804107de113c4f54189832219ac0db86850d0227643be81ca821702fc055815f036e06ec4aa80c713160ccc3d68161036a137426b89ed13de1a144e8869904fe04ac1ce818d01f103de0b080bf02be06440dd81b712aa17fc063898b066616243d681b50356042c26e84d713da27bc34081cb03121d1407b418982be06dc0dd89550356262c2ff8191021613744f6868103961a144ec803f050619ac07c877d031223ec7e18146832306dc2ea85d303961a044f6410b807e0a0c060c0c10c5e1fc406440f9837606dc4aa866b0356189426e89ed0d0a1a044ec81cb120a24043be40ab836a06ec4b08161036e03e48d7827f04f2203c51586851492137434d80aa81f302fc0da81b71372175c0dd8961018e262c19987ad02c219ac0d580f90256063405584dd09c6135c5248a5314961a14340869d101e072c51583730efa0e6c84040ab817e06d40db812b031a17f44dc85d7018e262c2c487ad02c219ac323863907b606ac1ea8641079a06e445b88ff0216072c3c5917f0ed21b2c36480ab021a0c742b78a84831b0f5432087430f16467a0c5c04109c205ee45d862e81f302fc0da81b71372175c063898b0666) (q (ReplayFast.packedGroup 6 0x183405c80b321aa02b245cc543223d22de32b88af8f36435c80748ad8cae09b41c69132877f122c1df4863898e0ece43183b2915709b411048a9819a3ec405988a5875a069244dd01d08c2167c2338c2290cf00bc44d91029063400443344fd8b6220c427e48a18dd21d8a449c23d23251be6318863b0ad90ed62b691910c224072151c2a30df20ed2448c60b213d1be62709121170a23241bc86f905cd222e4118883185922264118fdf10df3fcc1fc486b902a205a430c6671bb10ed6151868109c2218406f83b48e97157c21543b58c9e0ed46c386671bb2157428885150e9606240e5909e90c31a04430839d873a372a430c8611b961bac6e04861876a138242ec1f71959215e2368c2a90ab371428e8dbe830306043e84853852e0a7404848518c9e0d7416083a70449213680e84610c12231241ccd8b0a3a3612340c681100520ce1a08740903f06dc0dd808c903b05dc0b9481b805e1f0a40bc0dd22420b9a40ac38106f2088a37cc35d0df1204e3b6874c902319e4459881c901f193c34d4803896636d22bec8470af920067ea84fe8fff19a46dd47fb8026126c3fcc18101291fb655c8bb28fd33ecc15347e7802605fc11e808c8fab10cc5d747d388c611842cf84a90a0621bc21147c59b9a14746ee47b99b7214746d947b79b2a14746cd47af8e3e099c1c681f1044a1e5e1cf83e4879f12141e747958bba18fa3c6c64f0f191e4e221842a8f1b152c88785108eff40748be8b668eef1ddc1f247798f361d823bbc3030ee308240f7467b8c9e1a8433d87608ecb1ad412f86a48e97194432786330f421c5639587150e451ace25c86b30d491d1e0dc81b702011d163288c8c8e7b07cc398c2e903d51cb60e28ab7103d1c7e133907c8df30d5c37c47139b6a19946ec4247849a091c1f24709886632b237cc3e504b20d5c110823307c91bd65c7866516fd19be072866e8de73f9c42386708ddb099c13f46eb8b621dd4280842f07091b9e16386708dc72fbc1fc46ad8692232234dc79b0e491a662d8845a8d1f208442286718ce20712346c8691fba440a339c2c709fe1f1444a8fc91f6a071c33983fa8c53208c7ef862885470a8c340c3ef10a6198a338c1f320e20a92337c30d057918be3b6835320050ef63cd83bc8c57227c436862989fe10641fc4625888210a2311c0e5057918861b188c88c3f20840e2461d8bc617ac231445588da1152302c521113e234a151c2a30c01180e2d88bb28c0337643338d868bff0b1c82445fd8c1a1a822fdc59f08c5177e00981068bbb12dc2428460809b041c0a1804c8baf153c28845d589522c5c80e45d186c6042a2a3c22721990dde2e18b0516d24072151c64f06ee12cc2708d7b0a8e0a8c6da85171b9615744d742a38a8e0a8c6c345838bc618fa1c8c86d0b050a8e4648db51bae0d241c6864f1b962e142ae83910b06365c43682c71fce211c0e281dd0545151e46490b704d60e746e085d11b6a17542a385828bab14ec2b484ff113e35b42e9c02d0a4117461c68b771b1636042e885cf1b1e16bc5f785828ba30d2429d84ff1132225444f887f1f6a211c1fc8fc7085e35f42148363095220b46c745cf83f20f5c87881ca8b9b157428845858b6201bc7e04583a1060fe22bec1dd0549101e16384068ab7226c888454790d23f7484c452180de1f1a270c3ef0cc5135e06f8c8c89ab01bc3e1437787de135c1bb83ef09aa198a26ecfb31f8d135e258866289ab124446490a9216e09041d083650d3a0dfc34a43bd8ee60ef2259c6691b0d12c646490a9216e090434e9122877b193c1de846288ff0ba43c8872a87bb12a41f043d7847a40121e7c48f0c7d0f162e4803487870b1c1e0c3530b663f821dfc4910cc50ef62478c7a876f40bc8188591084d0ed625f90a8876742a4331439d8a3a375a1cdc101206e04221cac59f07290e3e25f919486ef361c1bb838e872b119c231438f8cd22e141c7439388ce10bc5d7438f871a193c1c7837306ba0d5c6d983e501ca0e4a1bbc37709f20e541cbc6691b690e5625f901d0f6e0dcc31c85c887270bfc15e438f871a193c1128223057609ac11e838e86ef193c3cd83630ec6088c46483768723039408582bd06ba0d5c1c7c2ff07c90e36119825d04410dde3b485e715450dce25f90d286db226c280436b836622221b4c06d1fdd0d9e148897886ab135463a435183622d2a1a6c65f192d05663308158865f0e84347432788763e9217cc3770e3d0bde017918e859312248b342ada3122af213fcfa303e109e6005880084ab197460240ab8b1202aa129c65d003614dc83b42158d9a42d2109c21507b2084a116c02b0ab5080e07183ce84033e8445141ff81c22c2a0fcc6c32021072e3618b06835713cc450419184ce1a9a0c6c3a710c102fe07080be831316548c5417b8b322a4a0bcc34710d5058e1f390e482c313dc502414981ca2e1a0a3c6cd1fc504ae330909282171b3463240fb8bea19c207cc1ef03e2080c10090f681ef0e242f6878c81970d5c8b840c78b9e18c42e640c384be07c2060c31703e102fe363830f057902ae199872e806b06d40db81610cd602fc01a816502d6030409580c70156187431085fb137a030c4e4836d0efa23f446381b7037606d44a88699119a2712061c1b5036e030409580bf006a05ac0b28161122a030c3a886550d12) (ReplayFast.packedGroup 6 0x18dc46885411036447c03386a8815319a402a8ed313ae39144f0802b00ca26340c385410f7a21c444f80a90847105c21141fd81b606f40fe86371fbe208c02a8669121218a403387c31036108420d85030b3e118c23383f71bee246c6b246298cd201544ee86291a5d2426334863713be019c40d88d19bfe246c6b641fd81b607f2354cd590eba33c2141c79b04ce2b320fec9bd037a19a40fe86631da6321c133871f09462f5c0f841fd80aa06f44de866913c220840fe83b313b212120fec65700aa06f44de866913c2264416288c1104207f414189091ba90a0e4608821045211e40e1867703e61aa41f184b304da131c35241fd8cae019c334802b131a00043de8871113e21b43ed81fd1c8615040c38423082e02a476841fd845211e40e1867707ee422403e8283126a07f441788d093c335544efc657139a34524eecd19123633d24edc0670f8527661148267169d275e64389d71da518a628e862893af08046eb49d180ca1f0a4e7c065175d030613380c0939b099c38f822103da0a4c12749c98fc602924e3c175101621124e2c0bb0119270e80e89c184a212a43e749bf8cd23b1a4d9c9b300d6061c25487bf1f56407440382270b3e088c1a481748ee719a4769469d82860482247d0a90ee6090446490b70c161a7424791230b911f9e3f39170937b0b1c4c849b98a7204124d9c06b1365239e01888e693673eac2a387ce935b0e3432f8003015a099c0dc81bb0c8e27ec47e486583e602ec02f405580aa037c4324991904221148b64903a04e0aa2432c6691d8e31b4056448f8006123c23185e901291ebe3cd83648ebb131c8c2826d203a1d743534637805642ea02ac0db00a9175679984858cae3cc21d9c6691d4d02b63d78267010b07c419b81ec80ab021427c83b300aa196c3308da70bba131c80e8461015a231445786651e690efe481901c80ab0ecc20a886500aa121436883be890b19a4245808509f23ccc75384c70c6e09cc49680b5077b0a6447e43b3810a0ecc36884850cb6198470f808500d6150406e8ee7030e264479b85dd0cca3cd445783bd08be17524d1cb1b107d26461a99056890b0ecc36886690cca0efc2ea8484876702141d9865f10d7198479943b390d6145c0158669132239142a09103112e0ecc76984a900d626560c380a890d72644722802b010a000c2a08f33077e21aa4c8c6650cd2021432e8979983e3a9c4bc8f34931b00ac8c347d381ba1f4a4c5c0cd011925ce10682dd03a502164b9898b082a0214334898d0a3a15043a988eb08ce4584263871312f2200a4c6c65f0cb6375c769827315be131c2ee9132931702144c584670ba9262e33286690a82197c475851d1f2e321c4bc8ed2930f461c44f498181b637ba4bdc0db1c89021604289738cd2199406d84859bfe391c5d48978810b105424280850bab118c2cf8541005601ac85144198a3a2c3a042c415090a00ac2ea842f086619a420b841912e625d403580db1752021465b49798f5e099c181c30303e1021600187c70f86428c44f88210b3e13fc80e851709860f3c0aa805d00c202140f98105058607124bac00300d6061c3e087bf0f7a1fd480f80a90246029465f8143017601724b9c419082e00ac45d80db1bde01ac0c387bd01531f8c3f980a88bab119c20a84850056238a211c5d5084502a60548ac5024925862aa81ca92b3036c707495581b637d248dcc6f0401245e06d8e009213320c1008ed0915b036c70848a99fce211c8b647538a3a226a242c865090a015448484c7115918de0668485091e124400184c7203a450c7d880ad21aa09cc13083cf11521724350863702a21d4c2c9859900b61c1448ac33d042124261df886492074614136890195b202e247ec1ed03e20cdc10c48e7805e37f2432d10700a9218e73286591d091f4e06d8e128ce7147433946e38a3a1b8a3cac05d00b610bc0f98972876b099c11240eb82323f5a02acdb501be372c02a865d1b4e037402a80db01be03ac23384850f2a0ed46568d6d004a10cc844854110ca3ea42118713095222da1dacb8507691a0644b8fd70fe611fe0b38124876b121406d8713116e130c1e78155076903ae06d80eb195a35b401284330a821f4a02ac0df1b961a0402a80dd1af6365c1df886301b6000c23184610c1616ec23f8d6d1b4e14cc2a0802f10d7103421787d290c7218c24584911b5636bc6d483530b663f1c47a881290c7037c001846308c2182c2e4863d03011e566e58d971bb635b42d983530a8245147eb8d870c9b0ba462d40eb81be372c23084630c16036c06f805501ba03ac31d81550b920ed6323863b0cae000c38988030e661e6c0e5880f159a063488d40eb81ba0154231859f08c2036c6cb864d01be182c32e83b5089203ac8a885bb0c7d193600180d110d6039e073808e88ff2e143ca40eb81b6193c3898d6d1bb615041a9881908fe3f5a02ac863077e23f432680e701d610b402a91788c9b118447e88e710d61932473c53311cd21ae00180d109ce0172326c46108c6182c47e8659120218fc3268535020a21ac40148a988be22a2480c003233a207a47fc2a31b4923f63408da691eb211c47948e7888e45e2472c02f11bb1504302468d8866147434683f8919b0d8c11148c78b6201bc1b648bd80de16c47e848bb8cd23952454c0cd1152183c05940ad8c1e)))) (q (q (ReplayFast.packedGroup 6 0x6ae0d58add14b52b9625f8373203a11847fd842907be18e432388c520aa403c2b74add8cd60fbc5708adc95c7130489e90d295c312fc1b984610c82192c0db81bb12de129a4e0d0d3138209fa56ec65f00aa3d4a56cc89f10da21ba56bc02700d624d2562c8231fbe2af61fd83950a01289e47b82731146133451380b89577009c8c349cd8006275c68689cc9573198c55bc4bf06e63fec32586390c8e213445b856e956705a428149ad87de26b20d5c66b0356015479e810d155631746e089d712063afa555c4cd230a23dc13680b907464632481c2ef005a01ac0c387c30f7a211448187b4835706ac02a8aa79cd62f241b9469d804e01ac4e18187136624d43de87bf02ee0b0c28b87f3100e04140a18123024213ec1508174835719ac27c83ef021a000c34e84bf06e640742308ffb08520f7c320864b036e06ec31c8647118a129c046856f0356403a34ec10d077e0fbc02a89ad1d661a746da43bf898e0efa34ec2ef005a01ac4e18187136624d43de81770586145c3f9869d020926b602a89d7139a192c4d68c4c954714ec8514a97838645ac1544a938aa210aa547c22915191e4e2a887929513442c26090c893c306f44f04a8580de16c47dc4a8194fe3c3234cc06f0d3129fe7878ef9015311b4518405581ba0154054895894df01bc256898d22ed281e06d8e0a80ab037402a49e7819a3ec405882250c3223761d181a480ab015405489e680ab00bc46e805493eb037c4fa40558152015477c48798a8221e24f9cf6501ca3be24bccc5913ae3af2484c29720dd23461b082248ee7193c63d47358c9e275c3cd81cb03f21ba439a876306c20c62054c7730152218c46886610cd619a43b98bc913ae3952468c6690ee602a45038e648ee7036c4bc877311a2196472148d1815225e470f47738ee626f4484897911a1239e11383491511234631b88d101c6239a4f2c0db01be37f24efc0df13e524263b982c7115226f444f890900de234c21087c29213036c4bc80551c61234633488d08ee724244ef865d0ee5277e48480a9076524264ef865d03b625e433289091c89277e054866b037a307c4eb45d58baa197432c8f9092f325e416389df00de2792259d1850965277e4bc8055137a19a431b8ebf12363702073c0cd01ce09e24ebc0ad139925e605480df1036150402a8a6f0cd225e44eb84ad16b125e633286690cba25e44ef4a6f9ede19747934a6594ca196c32f8f7494cb39e432b8e7a88b3116432d86571d0d296e32f8f6e94b3390c32b8e4494af3d9c32b8f6894ab3b4432b8ed294a7037c06d8e2e94a3036c7194a4f81b638c20fec0db03f9293606f8e7e93ef037c7b344d581be3dfa22cce850cbe3e42054c45913ee015450480df01b602a45248f7f0cb639fc26a89bc94933dfc32b8f809413037c7b249f788b22924504851d01b629344fb88c6949b147401788c69413036c504806f0b62428c2a081fc9497036c6f54a499492015452380db0a3a38c48818fdf137a39da524c0550cb63db2523cf6d0cae3dba518c06f0b6240ac50ec51d2131116650e806f01b6282422c4a2f8f361d8a50eca1d0cd2015475f4a1d839a2872270c66b09c1287650e8a2e8fbf1f7c4104a2f80aa19ac33489cd1d7d28ae48d8ebc943b01543348ebf18ba02b250bc47911d5283e33583ef0da2198a506c51d083528260158031005e234222cc7c710da22142368459082e0fda503c1cd1d4d28161a4918480ab037c02a49c3830e1f040788809069205c4112859f138526fe69686611a0d239e6e5891b137d02a601788e680ab02a402a81cd137d015602a80a91cfd280e06e8e9494033c3432b8f0e93f7195c6aa49f98f8626f24fbc02b0062234202ac0df00a927d606d80dd1c19239e0158d6b1236239a02ac0a900aa27ce06d8e3893231f0c4c849f18c32069202ac0df00a927be1148faa894708a40338faa80ab128c0de8669015201547958659139a3b1a40dcf810cba3caa251c81b0945278e06e8f02903727bc4f189bd00ce206a4f7c9ef01be015405480dd1a4527be4f1802f00aa0b1c4d98cf1123619a468a49ed88f208a403f49e781be3c0a4f1c9e30152279c4f5c0df1f01279e01780a90006195c06f8f7f08f208a40338baf10361efc217843310421f744328cd493cb206c4c849e38152015406f8d4893c33b9c3308e5e93bf195c32e865f139a0eca3e9c51d0fa518ae3e3862a93bb147488140a98152128a354c6a91b2d276623c8067161d219603e88650385128e02a866901ba302474b81cd04ce1c7c0f889cd17ae128a4bac0670f8d1aa648d8e968837108420d910c8c5311e40338bae88470a5c35c40c184ce42b2054c05501521aa433486290182218c06d842300ce15040178975072a428a431c8630cb619847984935961e1f1c233889f1ff2118a211ce430cb637ba060c0550d5219a431480db00ce276449a891b13ba00ac4c687bd10e2227c21180c1132b19844c0442380561504211899493bb35ec3308da693b3019c334847912ea3914468851d00562c3a4bac6690a8200bc4758baf0a3a10bc20b843312ea275a060c6651e6a030470f4935917619841d9486b90d63a1a484ced301823e5a354c65f0cae273445d46299a1234540e6c267044207340f641fd9c86195c4bd40a981b607f432e81bd00aa19a405489bd1fbe) (ReplayFast.packedGroup 6 0x2b436881bd09c12ade13688fe9457019c03788ff15c628aa47fc8ff19dd295e0138a2780d627e2056c0df0159275e5c586ec938f375432b8dd69387246c133915b17e526ce236888a92f344dc1b947ed844e01d41108251014517e60f781ed05d22baa2edcbb11ea102b6073810d00aa02b47758f070cae3c142ed8a03005a17e42478ef68bf3015455b8eea8bb7039c32b8f0500aa3bac2ed8ef7160a289c6ca45db81ce015458c8eea877b094413f40ad815a0bbc01680e700aa29247a383bd1eca123e0378856877b01540738f47005a2b8c6e5806b030e1f043fa81250a760dae25f8ffa815b039c3f6836b077a02b424744cb899612ec31f448f891e195c7658a271b9d123e7648a271b9902b6507846f01ce06f424786571d9631dc0568d4c891f3b2463889d6877b039c0868b050cd606f45558d851706275a1b5c7ed01ce25e452b83bd01ce123c013806b0f7e407c3e088090fea061c4d98b1713860b0c28b81770bb604140a181b902460484869853b0aee0a84254842b02ea029421785f906d62c6a4d6c91b1b7d25e633581bd01ce25e40de83ef0cd62ae23f6c0e700aa3ac402a80e71e96195c0de89ac891f31cc32b8c78877b0ef47b38ae31b990ef632b8f6915c6373a151cc6d06e506ae217877481cf123c03787ed0a3a271c15180e70356196c02a8b6b005a393c1de8d72938f123c03780dd0fda039c24789c7005a28747ef89bd1d2d271e3f6851d01ce01543e18ae5108a271a41cc02d118d1fb6247806f0546039c0d58657091e01543f68eb71b1620e41de47ed8b62015401687c10f7e3f7443f87ed1ea520e615180e70356195c27c810d00aa3adc555883897370d244648d0296d701545728e6a8547123c01387350545271e77684071d650a8e013848f00da1f1c44f85b10806123c03680270356195c2d880551ea61f1c5cd40e7891e01bc07381ab091e271c5b582a2988f11bc1fd4b6b8a3a196c50e889910fe311c2d88b6b2329311e02a891b1ae92f9e2f385c6938f009c4e38c47175b147457249c7804e039c0d586570cb6123c02a8e6f0b6214741b640e7975a271c24780e7232a12a45f340e7891e271c5d688c70042009c02a8a1d112a227c7e48fb5108e0fec1fc86e708ce11bc21780dd0006364466180e71a3d2eb6247806f0547311c5d681ab0cae196c151848e988f2eb44e3802715c92eb64e381ab0cae123c02a8bad123636e25d6c027118d2e6e7fd888516d50a8e48d8ae708de0a8c67a49c78356196c28b80dd0cae0b9c3764831938e0aa2354c83107f506ae0d58bad232a12a45cd848e8357311c32f86a9035613e428e87c500aa3d640868aaa97cf16c45f38a1c975316c45d44c47975a1aa424781ab021a2f440168aab17e72e244eb8d8897a316c40378bbb8f8e2ea644f88850fdb234c29d87ec96d712a45d946a98d52123c0368027157f1f1c44f88850b622afa572c7c715b121562b1875389923fea354c027091e06ac02a86a90cbe3d6439ac51d118d1aa60d58055188e123c0368027021a1f1c3df889f100e037477785b1143a061c46981751eb214ec2a183531eb61cd47ae448f891e06f40d5875314ca147432d80551e7e465435484cd1b851aa624781bd03561d4c532851d0cb601543548f3e8ea71d4c32d84f9021a2b923a9c0550cbe196c0d58f590ea62eec0d580550cb6197c5d48f588eef09643bb448f891e06ac5b58bf310aa29946bb851d077921562478b6b17e6037442a8bd1077921560d584f91b86364c32b88551b8a2b641638fe7108e0714152840703e60ba40f78d8298cb147456c82c711512fce1c780dd0a2e2fcc0d58ae309f22c643e24c05858605dc27d81050286048a5f9c65706e60b9e0dc83d5036e0f6c173810496d7123c3548b6b17a306ac28e8a4696d7123c1c780dd0a3a2daa55cc10d15712eee2638db68d3b0bbc75a448f80aa1a7479e80dd1776015477684f900aa2eb432b848f17a234146ba8067123624d40168e4e97a3015456289bd1ea52eb60d58bac977714740d58055175a2ec632b8f52975b01547a8469d81ba015479e8ba900aa2eb432b8b0b0d3a39ba5d6c1ab00aa39b434e8eee9753147458b4b87958a26f25b5c1ab08b21a745004b6980ce33b23bbc2630eed2d9e37b8762969f11e40328b0e969700b45874b17804e01ac0c387c1161e2024233846308c2167c254817514ff409c3e746a995762b620d5c6a90356037432f8a7f0d522c5c599c3ef0cd62b824e2c17713892cae2368ae695132f645448d7c965303340474b19821a2ada354c1ab163211b406e8a63141e161401686a8963306ac33584f907de2c5c58c86629637009c4714b19821a037455b8ef8962f06ac5314b0b81ba3bc2574c06b1b21298e02a80dd1dd90ef6266919484e723dc2668273114624b44e683bd14c5273647b84cd04e6228c4968a6300ae10a20d5c1ab08da2ba44e64b0782ea04741544b0588da283a577c80902e92ba632f805515ce2ba2575c2510f692ba65188f52939b06ac2368ae7139a06ac23680551d6600b42c24ae78d321dd443d842f17a1283e036906a939b0fbc33581ab08a227320d5ca0f035614745739195099a2b6455d8dc095cf015479e4add804232b252dc18720b1283e507866b07de2b8452d81ab0a3a04341df8ad71005296e0e68a0f941e)) (q (ReplayFast.packedGroup 6 0x2b4285467381be036c71f450b98f619ca247c0ad000e195407a820500de123c59889b30a1620844228a970ce6279254bc1e503be2a5a339c0db174e1bb207ac0f50cce19ca4c0cab3167d19ce1028ab701ea0bcc2a18b2b01de19cc086870709f20a7c0568d03130135160358027030e385c3e04d03821a37724c0c0070caa340c35e89811d89340e1c88ec0956f03d43338ab69747036c7034b8b81b6380a55bcb2b07262e8c55b4a51853e0e463768d0318b503d627c80ad0de602b40038655040a03d4595839114a21af45998f79005a14742039195108a42ec6a24a5189f21bcc5998f7d005a0bbc1a982a9108a04cc3e1806b1b8d0e4659580f507220e4e056839287bb1f3c1ee8174872713e437943919d86319c37640f5840a02b400386550d861aec595839101ea2944571839317160dca528ca5107833dec01682ef06a60aa442281330f8601ac6e24391965602b400386550d86081473d851d058e19cc8ca8391078214ec762842b0982036c2178d8f1c0e0fe455d886c9cf72cac05680070caa1aec36184f90afa39e605686f3800e036c26f457d9d8229447bd891b0b660d4c7308dc481eb147416386730a7610ac21783f901ea15f4436439380520e4a1c8c205058e19cc379853b072139b62d983531cc301ac0138aef830e2bbc3e04de781b6379a680cbb521da340271ac0dd01b638524aac0dd12a931c606d8e469667036c71a485f81b6381223bcc1318e10fc628d851910bd08161f88b3308ee081270bc7f5024937ce06d8df288ef13e4056800708ee043426f4e13a036412c7304b3396660fc2683c0db1bfd0b8e11b82e2969f036c65b479981b635b21f8c20507e21e645958d07169d2e8e06d8ba30dd92d3e55b8b2b169d382e2a190a29bf716cc1a981749a23150c4008c68969f2d3c683cc5d0dd92d3e0568003155604cc6888d8308f2009c5a791871636147444f842f1d8210ac53a853b223e3b12525c3650069070663f81c0930331ac376490d9daa412c76b4799840a1e645958a4a8f3302b4102879907e213e400380a9150a22047ee88d30a86341c32a80c7121a1bb462d871f079a2f4c01a830d06c9243672d86bb1cb11e661f88bc50dda3942317c35305510fc64c08b330c5d06663cc819907e224326f5c0db01ba385a6eec00709bf12fc1b98ffb0caa213431c864709bd372625488768c5f18bc1028b2b149d36be35d8702940f03745034d95899a37226a2c4cd1b8d2b0e36186c71e01022e161808b03cd18be4c082051b2a282401680ad158614744ec800301ba2aac6908d470b6618ba561c02d15863dec06e81331dfa3714177835300d63eea561c10d03b602b400386550d821aec18f8375047236a433583ef094213e406382ef0cce3df46a285b308f22b0a6cac205130228246ca4da98cce3bfa6cac02d015a001c32a904b0d7a199c6338f7921da14744ec8d449a1b08e40ec447781b611da4c0c205130213e46868d65897e21347fd4d0d815a260400386550d86199c5e98372930326046868d2d81ba397a686c205015a001c1778e7701522a14440866710860aa41a98e8b1a0f412c32a86bd1d19081610289de9a0b16d422d4cb980d604cc6df4c8f80da27360148c2a89ab199c7c1420581be081426a8373072644f40138b82872712fc4bc84290726118226ac003015a323c26a80211399323e01689cd9eca11b4615806d0266372a07bc70101ee1bf226acc6d1d8e070466a4205821a037c26a8e7508da08146158c87191e00844e68cb8840b01b40998d78838342848568205038207bc0eb828b074e44841f24d03879a0f6c18e4c2d88da01bc616411982ea04641544aaba1da08e440f413382662aaa54cc7030df60d0454c4c97957637f2649c01f230d323e6f6802d1ca5321e6f680271af131ee00386550a160daa598c46d00de2cc263bc6c50ca931d60568c73800e412a638d0ed1a4d2fce77f85d31d392ec63b58b6b85861c0a056c0db01592c6606d80df1c452c5e0148b4e95d739ac32f8f5283fb16c4037846d0d5102b60fe80ad00aa3892572c56911ed22b606e88ac956300a442b4a578c9e15a439341fd83fa295c0378ae50b62287428e8899156246520feca5715ca2cac05681fc8ee30c043b84ae5815a277a52bca57015a277c25f901d08523fec230859f085e14ec23385031fca0fda55cc34905512ade06d8dfa94af02b45274133899a09b447b8133017128ae014918689ab2f1c1b9447797260dca056c0ad15710a8e1df8db8839b19dc33a84770ef502b606f80ac81cf0bbc58040ad815a039c52680e70cb613540e682a3141300b424742a381ce0a8c50449c385de3eea4ded0d9115e184c2b748ff81ba36520e6c9bd039a039c47f810d15ca039c0568e530cb63b242368a0f11fd07360e680ad01ce2f1c37649bd91fe02b407383ef137a02b407381cd178e0dcc73a49bd9ca63af432d8ae091ff039c02a8eb101ce015405681cd1cd11b9e2338b1a815b037406f80e7015a3c0a270cfe7108e1b9a056c0ad0da206f407383ef14ae138401682ef13f22a2c03382270442037c55b44e181be02b452b8ab90da206f407383ef1456039c27080ad14ae2ae44de86d1021a270c47f8ae59556361247fc1bd07de246c47f8dbf08de222a4e1c1bd15c6270c6c24ab981be039c02a8f4689c3) (q (ReplayFast.packedGroup 6 0x3af438e8027030e30ac3de87b508de094485b8d128fef150c3fb48eb866e0c6a3afc8eb0cce1d7a3fbc7f71fbe26023afc8eb01f231c40168bd101f223ac3af8c71015a04cc5618dc718ca2b847be8b0580d627ce1a989c28ebf23ac33380f90ebe3a22400c5430a3a20045a348eb960a1f143af80f9015a001c4758b0705e6150c4f98133173642140778d451b1d2e6e6a28d8a960f02b46328edd156e3b841a985b3026639846c648eb81ea02b40038e5b1cae0bcc2a180ef0caa397435e8e590a3a13fc44f884718d22e6c6a2919511d635cc260846f1ca12c163e28d0682d7150c17987c121461fd4421812502d631a2577c0db1c992b8655b8f7893e714744f98b46958704340568ddc956f001c8424ab38a3a138456c49f58f021c0a3afc9f5053e02b41f7875f109d2a5e171893b07c9294e31c86470ade43f2528ca03176a25623afc373097e2b841e683d5203a08ec111875f06c928260c387b49407036c72549f5940603e414f80ad07de001c0018a090cce27d2501c7c51d7e26b43e280f9053e03d405683ef000e000c5018a0992b208ec32a86410c9618e440f8223093e15f43aac7550d2d280e2d88ed905e6150c4698fd711320d2443f90ff0d3227de2378d1693eb03d47c949ad81f21f1463886671a0d222e2e3803485030f341ea82808f8b03e406d8a508eef007c5e8471d80de01ac6df46958c8e1c7207cc695021a02b400384df01f11c76320853905cd15f64ac857d09bb19042e443c18f26434c25e84b50f8908160c3817481f30f0434a80ad040a31cc07c84dd0eee1c740378cb88eef001c1a483531d063b3c11182ef2302089c5458f8c8e3b02b46398695000e270c7298ecf1d7a460476582c71f8e22a4422883d11e63f2453b888a89bb02b463983c10e3a1374037806b13591c760638349006a1bb226ec3c1040a03e434a80072302246c4fa871d1cea36fc7b4802709b91c7648d8007230202b463983c10d2a27dc3bb80270f86211438e47779236001c8c080ad18e6374c5c18dcf04fe3f1c2708777108a23cc11f888a93ef04347418c871af216d457749f587821a544fb87c3108a1934154471d9f8e3e3463c85b501ea1f0c3df8c2b11e2201c38e40f9815a31cc063869501f227d450189c300de31644ac4a03869200d44ac49f597d2256207cc0ad18e6031c34a8003038227dc50189f500de316407c4a03869200d407c49f7804e008448d8caa93eb02b400187c3108a0a9c16189d7847607624c3c46f1855081634a810d078203d4056800713ee01bc8258f8b06a6270c1028ec881f3000c56f82e301f10f0634a810d015a001c26f83c08f8b09fc4c383d10eed0f063e283c10d2915f64ac83cd000625641718a4a878302b400386550d8615f405680070caa1aec36183c1015a001c32a86bb00de2afc01680270266275c6c5457d8a3a465456c8abb070a13340568d9517020f0c4ac8d7687830f042be49f3908e2b623e2c0ad000e195436186bb000e02b434a810d09be03d4099820513ea1f1403789f293eb00b40138d888f8b1a5407a87bf0f8e201c56c851d0f8a3e740c38dfa93e701ac6e149c3805a270a4f2c0211f961f048518673900e210c58340f981f224ec33942498006124412447fb84821fea247c48f23290fce23783f2938b16bc5dd48a78a3a21ba34ac0db114e1a5407a80ad000e38ec6398e41230238f416383531f8e211441e88411f9223b40e382271116137c717488b8b6a01bc445874d08ce1dac34b48a781b602b400386550d761a5445383c31c89229e05680070caa1b0c7244549914e15221e1c51d078526ce454889e8d2b036c34a8e3892b3000c11d90ca8d2b1a54056800718ea195435d84df1c9216cc4bd851d2222465444c889f095221fc51584cd176635a21c2c1ab07091a5606d86948dc716cc37146958d2a37fa1c2c51d070a287234acc7513be03d406d8e431c92001c34a8ae3230225621e2c3cd0c820f541b283c4930f18fc13f848d04b2098c23183e50bce08fc34b4959815a000c6f7897b0f32070428e8cb72222007c4c34695815a036c72480070caa1aec2d9835301ea390c5278def12f614745189003232a119c11d876b21ea1a5247fc5b11d891c763a6846f05f205ca247c5af09522e7a1eec6671ef10e4e436888518590ad617782f31d99081662d8505056a1c7207ac0df01ea02b40038205072627d4501810d1412137c4f943938726037405680070caa0f7407a8205165623fc0168133091e01ac55d81870f7a227c3f98b3f1dfe2b0c35d8903a222147477e48ff81ba3a4a2fcc0dd12b10f7607a8b2b0726281a102c0f5040a246c2fc89f511fe2c141ee89f28bf302b407a80071656240c08684df13650f760358027030e1efc3de80010bf2201c7e481f30386089c110822304a20d241ee43bd9b3e305c1de87ce9367246c0568505040a000c247806b004e061c3df87bd000217e480f8fc903e6070c11382290442088c1288349056e028c07889c51a41240e07a8b2b1cf2281a247c0dd1b2503d606f848f01ea02b40038655021a0a7c33584df02661c744d98dbf12063af24d9ca09160a361238ecc5b04ce1bb41c8871d234a1a8a339c31307c9142e2608ffa891f03d428589e5091e199c339448f81ea123c52980ad000e1954362904b1ac9142e07a848f14a6) (ReplayFast.packedGroup 6 0x3bb217bce4f17c243b468742a389f20bdc0628249015a001c00182a30862138428e847d018a09240568007210a3ada270c0c5049202b4001856304ce138411283491a21158e12480ad0006393c2b18eb91556150c50b8d0e88fb13842a182f31a8a42147378c4d0f722b7c23e812689c3314c738893b15be43e423ec361152d0a8e17b80c5015a001c0de847d210a14740568007018a412c08684f9053e09241f782a30d2a3adc7af816b0402009c3dc447d815a001c062904b05ee0924270908508f913861248801058e22a444f82ed143a3d0a23eceb71ebe150c1798d111a8a0d240938db885ef0bdc28e80c5049202b4270847d00de3cf223ec0ad0492031417b851d09c201ac0868c7308f9138600384e1210a2c2a270c02d000e05ac82590851ebd0bde17b806f018a0924056800709c2412c346c6671e85138617b806b021a0924218847d8cce0efc6dd443198ea031217bc0ad049203140168b4b08ce1f1c44f8007005a199c32a88c70a021b0c2cf84631e850bae6f48ba112b109be189826f03e106c60d681b1024108be2d7822e85133b4423c8d1485032774270889e84af14745c3422f97de3ef2062c0dd0bfa095c11780c505120a041754289818a03741444281818a037405686691cba2fe41408edb05ee43b468e42f78cd200bc06280ad000e019c23c816b10f23b843698ede85db21b444f8abc84af08bc12b80c505d72e8c334822e84af031406e8257051319a474f4257818a19a405680070cca3b843698edf13ba0b1c4d9422f818a0374124822f0bfa3aea117c0c50492095c0628249015a03741178e7305023d740038003005a199c7b18aab0da634f47b0851d13b108be0628249045e095e06d8e2c845f03141248257045e3aea12bc0c501ba092477a8257018a03741248ef5015a001c3338f630da63d8428e8407143a21145628f4484af0bbc44f884715760aa45028dbc818b08bc062869d01ba095c334895484af04342a0802f223e227c290898d0cd23a4c1df8d7c845f03742fe40c581ba17f412b869d018a08bc05680070cca1b4c42f42578cd21a72117c3530b661d7c2a091450a06227c017810d0a42263405680070da607ee76183bf1b1903161a9869d0b66240c06281fb0a3a444444c88ed01ba02b44098669122e0a046f341fb8d3a240c3f380c586a616cc3fb85b30a82140c44c88ed06a61d343b78813113e211c153837110321ea401788970fe60bdc07782ed05d645143718879214614844c6868d0862019c23e8887111e223441b882f0fe220d448288cf04ae07ec062822f0d560a22481c3530d3a16cc1e187e70fef04342a0802f228a428c037806b1d820efc6c547e78cd22e2a3dbc0cd0fce279a34ec0dd04921edc2fe869d1d223bbc06d8249015a001c3fb8ef10da61fee3338ef28fef0924704851d01524444774889f077e2aec6c8469d81b60d4c12480ad000e1a743fd86d30fed1a761a985b3049214748888899113e23b442382a910261a7471347fb9c520a8c4e18eb68fef0d4c2d987fb0ebe1fda3fdce2b1d721fec4e183bf00de3d0a151c06f00d60a8c7a048ad908621d41538bb10e991fee7158e611b7517f662d871f04ce17f411247f78cce37e23e9c8a3125a2f5c57847b7815a037414082491cd6037412487b707863bb23dbc5b301ba09240038eed1ea60d4c06d91811c4a3d543afc2f3229d17f61cf83648afb117c2fe85c88503256411d82808ac73ad45f089591c9d1546363884e891f16cc2d88f44878316cc7a2424989f209221dec02d0fee1f0a1c8c46f191d092606e8248871f01b40328d208493092407c80ad000e0e3c1c8810d0782137c77f8f010a860ef488f43c1872204340568007210a137c1c8838f049203e477f8efd0a86147427f83bd913e2aec0998d9287230e3c07c87c506e6281a1c7c24901f20e3c086813307220ef42a188d3113e2aec290802d1af90ef62288bf317510e3e71a87c50cce1bb44aa4249815a001c3af86550d8e460482580f907de123c124838f151215f434a8373015a001c32a86c72302412c7808efd12061474371889f232a10bc55d87c70856364c03385510ac612ec69087fb0c7d0e3e3e9838f140d092605680070caa1b1c8c0904b01f20fbc48d8ae1115a15f434a83bd113e2aec3e38d9300ce434c1e0824919cd0ef613f8251123603e448190d309520ef43e787b72221240e4818f008afb256431c857c95c3246c06d80ad1bd61f143e98a071ac60f04888806b172a32c2247c0ad000e1d7c32a86c72302412c07c806f15c2123c5d483850a4200b474d4ae181f21d7c0039181015a1954363806f2096246c2478ba9070a2aec6cd448f9bd61f4c2474a89805a009c5448e92915b246c01380211b262dec1e08ca48ebf02b40038ffd01f203d43af80f901ea2b8474c88ad005a2c1c03681331b312c1e07a80ad000e412c78b87c10f7e3f7443f9111223e147429d8f151ff61aec2548b06915b03d44564b07905a213c77d4ae181f203d460686ec9587147424749ad8532035a4c0c4f5089d1f1606d8b988ebf30341b98efa8de7009c15ac06d0f8503e605680f90ebe1f1415a89ad0cce04cc3798dd11ed61c7464789c308de0d244648d4e8f8b0ad407a80f90ebe199c7c442b5935a1f1407a875f1d9203e415a810d015a001c09984df1b0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3adc6dc806f140a270a028c1b100a209bc17b83eb021a031427c83ef138200240068a5285ef2b8c5c286ec84df09bc17b81b0850b0d241da426f80a206c4086829f0fa61c4a028c1b104de0a141948abb15b21474062806b004e1ef41f5800913820f7c1a586d30cbe0144198825111f90d2e00c8bce86530a1457183eb018a3fac6bd4303897e10a2142c0c515c60fac1428c8d22be1bb2165cc8d19e10a1657182cb050901460c387cf0f6a12a4174842921a607bc1ed805104310b2e062802700420cc459a86ec84df06c40e6826f059601ac0338d7519d608e483442cb836209bc16582f795ae099c112834902d90b2e0e683eb018a13e46ba82cb126a43bc3dc42cb804200240078ca684df06c40e683eb053e095c137806b00ce36e4675918104ce1c7c2ee838d044a1ae435190e70f5d09be0d881cd04de0a1600087c11f92210c133822504420d2411382a90e7a070a137c3eb018a009c0108009001a329a0e6c26518de0c0c13741b1836207341428ae3059601ac6c342cb95c60fac0628ed50a860bcc0b58d45004200240068ca2858b323468a42859d6607360d881671eaa059c645837283630bdc142857d05ee0a1457181b1058a13e40e6876e850b06c417b83eb15c6213c82586bb0d56147425f868083630bdc162839d15c613e40d8806b1af615f40e6c65b09c106c6177802d1386039c49a87c10f8e1ef41a48353069e0d2c28e87f51186209c111822508b206c41138251200e079c19482cb20ba212c83c88fb050a07321cec3eb021a13e426f42f785ee0b145758e6b0a3a196c56b880110050bde162839d1c9e0fac17b806707e2412c75d467d84760dd21f8c0c50b660d4c4f2819719790e761f5904b058a3d5c6208e6b21da0d4c2b18d34858b0b141ce857d07e105b6013806b0f82210c3fa8517030e05b22bec4bf0f36118480786a709de19f486a43f19d660e7416283f10eba0bbc32788031ea61e6c0358d45138614ec1a488a103950e76162839d0fcd138625f901d08c21794414857c873b13e427084bf203a1a04230839d0bca15f432b88298b9213bc3d090d88fcf1ea432b87e71d7639b46c0880184da131c11086a5202611823f3c3eb05de03147ab83530ac61f9c154469d82ee1a723fbc59f1cc10b1616287f187d6412a3f3c2ef005a14f469a8435199d0b1616287b787d61b4a162c7a9037a095c57182c5073b095c7cc84f91cda0e723d4c2571ea51dbe6b986e39cda3972355cedf1cda362a1dec79b03210e568518395175d05b673080f1180a0a9a0b3c543005a0ef40b5884518d2059c0b68fe88a8f3eb4590453d83ee20fc41e88271f92079c2a38b2087e31474203884705d9059e0168b3f02ce05aa1e1c02d17a10cc61f48b8c858b2b5c1e18de284fb16c403782c50a3a287416388c7112a3f8407380211f9222c41a7834b17be2f8c0e281c70dbe0cc413e882a858b01bc75b8c4b189e07d601682ef1386039c3028349069e0d2c162853d204a01bc3e18829118e079c0fa858508d20fc208cc1190a410bae817863b0305039e01680e681170bbc016904b000a0bac2b189db069220a44228225054a0944045426f925a099413781a88d3b0b0c084468189f24074230884d0b3e119c2138501085e2b5444a447d830e247a1e1c353222211f444f884705520bbc6b983c31b15158e03389c289c31304426850a88ff01ac0c382ef106111f61a985b300d6296a23bc2a7086323d43a642818f021a5a124cee901c238820b0c161016907ee1618faa818b092400380ad018a412c14081fb0cca38d220dc0291acd092612481fb0502037406d8e0885d72aac698428185d6199405680c503f6106c23b8431037a0bac003856309c202a48258280886303140568007210a10c223bc00708f910c620d81fb018a02b4003843108ee1a0423ed04b166510c6003904b1be5106e175866503f6031405680070836147423e441b815a07ec23f82eb086237cc34e80c50ac6138420d89d889c3001c2704563800e19ac82585628d3b036c68045639be6036c52844e1a096280a23fc2eb0cca031412b81fb015a001c23ed08508ef001c8258aee85d702b412481fb08ee0bac062800708fe11f41338acd044a1d6c32a447f849207ec21886670ac50bae06d82ea88ef09240fd80c5015a001c23f84e108ee1a0616389b31439158e06d8e2a89c3036c710447f818a07ec12480ad000e095c23bd08508ed11f606d8df888ef036c71442a381b638920fdc43103f6147415180c5015a001c140c6650caa1af47cb4169805e1504179816b050205b40b489a318d10a0601785410d02140a0fdc2a303f60a0488188951f6a0fe421984770546440c44f8007015a0314825802f021a461c433897508fa3a2449d8c8b1aae337c3db8dd888ef0a8c881889f050200bc06280ad000e19948258e13203625d423b428183f60a8c0179103113e26343e38281000e02b4062904b0cca44dc80d82011b390a061519103113e263414081fa88fb440c44b87f3005e150423e4281805e440c44f87c7000e02b4062904b0cca44dc32a82810d7a08046f041fb83f60a8c3328431018a02b4003866920363a720fdc2a3005e150427f8867112e1fcc0fd847d9a220bcc23f41fb88620a8c433806b0a8200bc27e810d0cd207ea151c007015a031415182492036) (ReplayFast.packedGroup 6 0x6dc32081b90d820abc36689b891f700d41b1884f0d7a1b2434a48f597062a345b048eb80320b943a348cf803e00a459c48c3837606e402e48b198be003c1f786470376192c0dc82e50e8e017406280df089203e460348a1969210cc620489ba18a127244bc59f069200d23eac0250fa9223e5de866917851e560dd81b90f2914ce29985350c7d223636382bc90670d140bdc293042d058e0b1817b10661dba443c6c11ffd21e612f81ed05361a92433c6a309921e9242fc58d1f3d213614c80d890970ea409e81a290830d6456d43c190820f0479d48418b6216d47a748398cb6075241bc28d00b51c3e33081d481070e1c041870f0c7a060a387c0830e1d20d62d8817089ef07b418c40d589ee035210ec23904390d36118820b03a90b6636082d9069920be1d488ea905700a44e846738a5219ca097c339025d1fe640f863f079e1fe23cbc3350f2d20a63c0917b0ec618342f185c6904f0bfc16682bc84e309c48824825801a052c88e47f58202041c2f781828fcf04cc00447d38d820afa097c591025d08160358204811709ac04547b98f7216c42d98f288f733cbc2da8f248f6b41d435147af9cfa16d42d98e748edf0074843473d8e7a3b3c2da8ebc8e7b16cc47f473b8d9a039428946278c3a189a39cc0e50ac21c7e18781408e27051c8cc810a8e13150c7f481248d5717942304295852a020c1274683816227c405a46238d9a188a2fac6c705810a762fa818281f703ec2fa88c90305035614e80d48d030d741b187a4869b0d3415f46738d7e144a148c3a705220f92337c5990e7518de2648aec8c53072c54d81f88c4f162c3bf44e189c241da302c06908de116a2b1c7390b3a04f409d83a9063514f646990290d31138620986270a25137e83b840f0b1642ba242c7a10e49105e245840e87e316cc73043bd8a3a0bb20f3c2e5159d073633481e703990e56263889a839b199c0e682ef005a076c1ca851d158a24d442282a9069243fc8c28803073b019469a4395839a06f41f58aeb1ea61b4c7aa41e7805a079a0e6c669039a00b40f38e6a839b048c01681e705de07340068cce86cf13cc1b3434f87d621ca1a5c3eb20350be63d582f885c7006417143298cb62562165c3ed10e50b1632e8484850700644b9427d8d8a19ba07fc01101fd095635f82548367002c586418b8366062a12ec1b9036e040a0f3c4bf203a11842cf846712f2428c5d7853b085e109a0e6c1f70a7a0aa41a4822504460944113882503cd05a63338d3a82470314810405184ba0804028816911ca3dc409181cd1b81048e02888e502da08040178541018a01ac0c387bd10ce1fcc28b851d02463dbc0a1801905ca041a0b6c25d040201442a088e51cee09f46e0806b0c6e35144338821108a05b4150867084fb23940b481cd1ee1097602886690402239475f420184ba0fac0628201001201440b4802f0a82043413e828300d635141ca82e9082e3e9c0f8428387d603146ec8d7b04ae375c36989c705960034384862884fb0a7c08d4201840209761f580c51fd50806028802f0cd239540b48ed504ae3b4c1f580c50012460476882c5001a18a42198cbe824f0a0c13e411b914624b409381cd073e2bc2075c6a721ea1a8a045c25d07c90146028808b01d6046c10042f797ce1d8a142c67f0d4509be35e86570a090806075826f040109f61338c5b03da3f6c56642019ee231742a182f31a8a08046e0426f81d60fa413e904b04de2aec56c851d050a01ac01387c3108a00047e487bd030e2994338816d05420d2481287b484df03ac13e891b0d8609bc142c66b050509be1f4826f1b862acc8598d7684fb03ac1f480c504fa009c55d8e6d15b214747bd8c8d2302351c7bb8629085e10ac1338c5b14422b3213ec0eb12362e0437680ea84df370c8c08dc483eb11e45478cd281d707d4075835300de0fa4137827d050a009c55d816b118e2214770851d150a3b748b28ed8850b07d413780eb06924614300427d81d60d4c01681670a42231c442851d150a3e6c7cb91651f2509be0fa83c30e0e03ac1a983e9121a2cac1c28a5483eb09bc0fa806b004e05ac7b8426f83ea39b41f484f900d63afc7b982ef13861b0c32a8d45069214ec3cd81cb03f21da43b1833b0bce1ba43a086330b8d07d60fa8349230a37020fac3e9018a3afc2b18c8d1a81022e045826f02370a14075408b81163d540b38eb28117014427c808b157639b444f8885023609bc2d880eb143a2a141a48187012e09f417b81f51eb10bde36182670f361a8c10f86830ec509f60638f611eba4604648891e84df014479e41f58d86099c1de879b03ea1a8c1a484e920ea398435c859f03631e043b0411b81162aec442889f00a23cf450e8a85023639ac7a8867d1ea5046e045826f0d86009c028806b1e7a231c28b8abb110a2a1444f8a1d04fa3d4475985db0f022dac073408b8116014408d80eb06920d4c0d886c304ce1e6c10f86a30ec61a0c56641f58d86099c3cd87630f022b320d8d1851b79046e61982011b61022e02881b103ea09bc08d8e671d5e197c045411b90062814075c5b100de03ac30287bf0ce61f02075c5b100de03ac0ba880710822264154811f11a503ae08d80ea83eb014479e8c3f18863acc03781f484df014479e8eb31eae01bc4f941b180a206c4028851d1e7a20e475941b19e82)) (q (ReplayFast.packedGroup 6 0x1d1c28b82c3118e07145f28821085a44fc8af87c28813056c18b81ff08022fa415980e1036a06e42198be107d204ec646853b16ae019c4ba90a3113e1022200c2b3062e03840ff87cb0dee2f842198bdc82bb317c18b415b80660acc217831701c206d40dc84010f9603b409d853b008a057c2bd815d0082056c4c7457b837606dc0dc8953008226220afc31703fe1b920aec4010f9601140da81b9062e038409d853b056610bc076803303fe0f6c0dd83df02b6085c4ad415b82b6057c33390a318f9011615983170c7206ec0da81b70c8206e40218045128e25240af815d129e302c4a644018cd21002159c31701c206ec0db82b300261d22159c31703fe0acc62f87c51116025c00f915f0af62d745f08bc3017a233a2bdc31701c207fc4e089f1062e03844e0888b012e457c159801f18be07fc05e857b17ea2f4c467c1f712e6012a2bdc88b056606d40dc831701c204ec29d87cb012e457c00f81ff0cce2fa43e090a31fba10262cf84090af5222e0dd81b522620c5c07081ff16ee2704486440986c600d2200c401062e07fc8a642b38566004c4bb42b38f8a0c5c07081ff05662f844e089dc85670c5c07081b503721f2c09d853b12f20acc8af89e506620c5c0ff8b45119e428c2cf85b311fe00d2159c1b503720c5c070813902761f2c1f481bb0c9619048a180b1084a44b489e888b0566086c4ab86550812127a4f2c31701c20cc459a4979862e038481e4977862e03840dd81b70e93023c40f82410e9200223e2c317080227922bdc31703fe2fa488f8bf888030c5c07089c0862f15ec18b83eb08022ffc3e280e300aa0f14332904b18251f162bd840117fe06d40dc86650cd2304c8a38bd8882312a42084401862e12fc2bd810d0f8a15ec4bb8bfb062e11841f58009080210a24bbc57b0f96301c18b901d226e167c4bc8b3b227a2dec00f81b5037225dc551813a92f30c5c1f58ba492ef15ec07187e5818a301a1ffc1bb036e002c04743178af604343e283170c7219042e381b5037225e218bc57b180606ec0da81b907fe2f64600813b16f614ec18b87cb180e16c4469889910fe099c3f284a90c050c5e0dc81b50af60ffc5ec8139062e25da1ffc57b03b60ffa4f8d12516ad0ffe1ff8bea813b2fb40fb8bc88133026404e8a5c93cb07fc8a549dd8cce314a4bcc13b0af61f2c2b0897792f22ffa2bdc9770af61f2c62049778af6038c0da81b9027615844714957837606dc4ab89ff12ee01d454848f58c72190481085ca91c7199464546f7836e06e42978bb88af715ec14f86f711ea450447183c493a307dc7d7457b91ea1bdc14f857b000e01544d2d04b078915ee2bd829f134a006c4ee49a593e2097249dc3db03760f7c0dc915891c706d40dc88e3062e04e402a904a91eb1bdc20a80db14051c6e3328c7c8af7279414f83c50dee10545028a030c96191c37b841508920a7c1e28a050da204341ed81bb036a0f7c0dc813902760c5c38d88f50ca2197c32b821100c624ec00481bb037206dc1ea864b0c820f7c8968071094e093c4ab8af30af6269247ac29f078a1fc40da81b9053e0f145028139062e18e432085c7006a0d240dc81b5027614ec09c82e90dee274433488f51fad281637b8055156d280e3238639036a06e45df49e78b62306a4f2c29f15060f1237bca0318da0a7c32381b50c9606e406d89e707fe04e409d82e90a761bdc28b853713ca13fc161889f0e8e211c00682a90692222c22783028def0fa4475829f036e192c1ef81b90206041400d800d05860a944228fdf0a06167c1e290850d7a1bdc88488fd0d3e1d824f3c0db140623ac3238639036a06dc0dc8bc313ce040c0828a11001a0b0c09c856b16820ba418b872d03ee2f824f3c0db140631b428b85371832279c3a38a11001a14ec49d910c93cf145c06d89e6940731b414f81b70372036c4ee801b020627c63a3851713cf0b0c4f2c1b5037204e409d82e90a762b024eec6470c8214e40db81b90206006434a43c58c720f124e8c1b5037204e409d83170ad244ba445c6390c82222a4e0c1b5037225524dcc6c3216526ce5c08b43151a2d7a4d1c5410a8a31f24bcc665182525ce3ec87bc92b3199c6454955861e04e249dc8a1183d245e31c8641079a245c01a493585de304a48bc7130b8d24363338b8e92170f6c1ea83df079a2eaa47acbe50b622fa23f2c1bb036a1f9448548e38c8e18e40da81b907d2001c1f6813902760c5c2b548db87b60f541ef83cd11e91e561ea83df11b50abe1138467037606d4325864107de43a415780c50f2a243407180e1168a2f1c60380f9126a30e46008433004a238c5c1490d844e1e5448b80dd121a037c0628b45126b03145f48c0701f244d248bc0dd018a245c06f8ba6922f06ec0da8c01018a245c06f8c06922f031448b80df1705245e06280df01f22d1461c84331635243606280df178d1e560628003037606d40dc805d00b61e542178bc701c62e4c4868c0116362dd2486c3db07be0842481c1bb03722ebc000842f1f922b1c03142af855e240c482c3eb1719151e0118546855f089c48182af08be24145a4846722862d945468b84920b240c1f590be92070fbc44dc64b0c82226a157c3eb217e0aba3bcc6c30ef123fe1b18b52855f0fbc325864121d20f541ef824f0d1600d41f783d5079a23ec1b2884f0c8e) (q (ReplayFast.packedGroup 6 0x97408aca7f1cc102de16187e880f301e43f2407b830e05bc44b87468087024c5ea80b7022a019c0b6807b08de010c1408b0f0a2e23341734281816e0454033809317aa05b403d846f0086276c42281b7037200641408c4502050a0600c82850586317c06f822322aa1b92021c0010fb606dc0dc822700fa2c3c28b810505862ebc7d5842f05022a34020804316ea07244cc428185022cdc173800d172d0a060dc81b7020a06ec00c81c90206018c06f80c5168901ee04980b7022a05b45ea806700e2097432381b70c8206e46318b81030e01e43f2807b08f2318411d8bc51f560b0c16381051806174429c407b970209740dd81b913662c6c587800d085e145c1428b971286018a03cc1bb036a06dc03c89bb00ea258a03cc1bb036a06dc03d807912a105b65ea825d05022e040c3816d03160dd43f28c6104522f120b6cbd500ce01c4113816d04760c9423c8c6082db089c35e825d036e0f541ef81b9049e2f147d582c3020a14c462c882902da0d8c601428197aa019c038846f0502089c283832505962f5412e86390c82171c01a834906c60ed40b685b11cc22dea1dacbc711b6240c5a2432591d622c406f80c511b62d12140c46f0d7a276c410897510da221403381b70372062c1ba8b0f175e145c08282c305022f345428bc701be41fa140c42f00ce09740dd81b503723eac0e2822903e62e240318187169a264c02089628317195c140411585662d9205bcbd504ba009c5c0825d004e00b45bb8021166a31fc5ba802f16fe0fa404983d507be06e41ff8b5508de02dc137824f171208a44ce810f0fc902de63f83d5001a0a1440b8b8c81270ed404980b7022a062c159c0130565062e12e81bb036a2dc45af85b51cc22d546008b57005a1484442899f1059045608a80b704ba118c2cf83b51cc2441c5aa4115812602dc89682b2816f019c37483b5012602dc5ea86390c82172c12e811508de2e040138187064a03c407286cd0a2a01ec29d8d4518be0ba45e281fb0579045631c86410b96062c0dc832517022e4408a85b5134d0c9612e832518b2222c640432584ba39841f885b118d5045612e8b81170614f408a8584831718e432085cb04ba06ec0da81b901ca1b3428a873b0a76145c3e58b2d18d62e040c38e61157635144c989630b5a1694436832507ea161c0c547cb8c7219042e5873b0a2e09740da81b90f9616d453089a7021e3f02445c5b51cc11f2e12e8b91004e2c3a05bd107016d09f631c86410b92118a05bc25d00e2457c1f58093076a1ba431c864108c611842cf85c91cc2039425f8b7f005e1f0c410866518be2e3c5ba866916ee2e3413e87cb058629da049c3b501262d6c445806704ba30bc31c81bb036a190460d85cb0b6a00d40898c0117ba00b43e387bf110a201c22e845b02e612a403d80b7043625b2049cc2f076a18e40dd81b5036e1904049888b1836172c2da80350226086c058488b88c6167c89f81129073061c5be47e5837606d40db8a23136201dc4ae47cb96fe191c325844b166a10cc4ab47c5801a040a094c12910f50ed61a486e918be18e4320803509ba172c08582c3226e11841118227076a12fc3a487c31042071c447474984ba00b40178be08e8f009c0c3906689bb00d431c84dc8e431f1c1de46f7a27e2df2374c3cd07aa0d9431c8641006a172c112825108c212a412e81bb036a1ba43e78b7b180244f45e546e9879a0f541b286390c8200d42e5822504a244dc374826704ba094423084a9227e27cc37b450787aa0f7c28346f784ba1f3c5bb46e984ba118425487cf227e2e42372c7e517f51a2632e884e8afb00ac3e1457b8d7e213a159c1bb036e0aca204c6bd0c96190432a8a830cae1272200c005103d0d9e1f3903286ab037c37b430381ba4082142c647036e19040dc828502090ace04782af103d0a1629c80df0e8d07fe32383db0e8207fc01c83db024e0f3418c83e9101e412a0ffc95917d9057e0dd81b707aa0f7c32c842d049d049e36583e9202e00f4466836706c6191c1ed901b2072049c0af8a2f03961ba43a0415f80720dac48b41278072191c31c83cd084a403c389856e822700e45be8e61173900f601e903907d200f4215809b00720f6c1e68113063a1c840938267050a0882089cc5b0079026e01c86470c72412c0af403d837606e40ff8063169200e41ed83cd007a0acc1ea83df0802026c5d5403d87d200e431c83db0c820f343658363119a00d43f7803d064215f43cd85c70ec617443448354807b0d8c01a86390c8200f418185c6813707fc604803907b60f3418c809d17da06ec0da82ef022628644b4809b14f110065ea8b84862f08ec41c42b3837606e40ff806307d22f5400c80090566198409581d508ce089c5a48b85037606dc4b78a8d16c90ace0ff8c1f015a03d40ea823b1905097601c890a83ff0f6c0dd83df0372455c10b415f859615ba089c03907b606ec0da83cd03720a7c1778319132e28644b48113008229ec212897082bb01a4470415b8d960d8c1604045926a2fd201ec363028d00ee1b1918480730c5c07081b50372255401d8039224e0c5c159842f03fe24ea01dc039056610bc18b81ff12762ce201cc2b3037606e40198045007600f401c815f129501160ad815d080201120aec31703fe056c07081bb036e05745de840117d210245ee801b04ba) (ReplayFast.packedGroup 6 0x24e364850c811318e401f8641014500f601f8113003a005c1e6803900820f6c044831d0c720f54320803d06ca00d42e582250446465c25f89d2807b00fc00e81b9037603fc1f383db07be00f42028219013607bc04e809282270f5404483cd022600d41b281b9007e06ec07f803900820f6c18e83df022e42ac01f866107ce192c1ef81d5062e086c35c86550eb61a8a08bc1b9007e06ec07f83db07be08641ea8089079a00d41b2803900820c7454181ef03fd044e01f86390c82044c051c3550b8d024e04980a28227044c31c80390c8e01042e1856f06d5044e1e680410c721e9425f86a1007e192c1ef89d30d71022601f83e70112198432a8089007e00741f386cb0d9a137415b8008811306e401f81bb01fe010401c86470c720f6c1ef80890ade045c1078113013a024e049825c822f06e401f81bb01fe0f7c13388fc822718e401c86470ade06e401f81bb01fe0f6c1ef83cd0642083c051809d813a2d22051c25d036a06e438640938126047408b903e812709740da81b91336044450d408986aa00fa03ccbd522bd010602080dd007e010e1f38134808300fc32380410cba010c044809300f2142431485fc80f3022402183df0c9600fc02086590d72191c1ed865d0e8206ec0dc80790022016c47a879b101e07a4351409381120f7c325803f0082196435c865d0072191c31c8641078a171c8078629097e15b2044c3d50c8200fc02086590cba1e3c1e680350ef20d9203cc03f008219841ea865d0c8e18e432083cd00f218a41b285cb02be088a03cc043007e01041ed866107be086432586590d72099c35181eb20a60892021c03907b60f3418c803f0082191c32e874107aa203c5258041007e191c1ed865d0e82193c01c83cd06321c9c31c8641101e17242ae915c808300fc1f3863907aa19041e689a50d8a213c82585cb149500fe0208089227a2e1403c803f001a10bc461403f84ba00fc373804280f344dc12e8041011244f45c28027008601e42488b650f7e407c0c386470c96113c5a480bd0125026632b846481272a7c0524079807e0104320864b0086129c32382af0c7201e2044cc41226e09740178043007e119c5d7803f0c96191c224804308ce06dc0dc88a1161e145c3e281bb0372000c02e407980261fe2020c6410c96010c24f82b3007f010401f806b0125010612e81bb036a00b40138bdd18022df201fc03f095201042cf80350692010c31c864b0c821f0c4228079093e306c24e889b13ce16d42008c1d185e1b2420490b30caa30a45e086870cf63f1c3bc868117f501e601f84a907c2010201fc0790c82192c021825d007e2df43e7825121d2088201fc6410c96010c01f849f0082167c47440798c82192c021803f093e01042cf88e916fa2f04320864b008600fc24f87bf203e00047e484a716b601042cf825d00f6061c0528075017a2cf40068079183a16cc61781c705860a1432b88fa80f30f540dc80df03f61fd201fc079183644fc3de87f30f7e407c0008fc9008609740dd81b703722df43e7818704a202941108227011225bc5e081c303e600fc02d8b3c807f07cc12e8b21007e2f74398812080f3010c2338afe8083010c233825d01322d6c0208b7d0146306c44d9143103e12a40058b3d004244dc03c40a38dee010604c8b5b037606dc4b78bc101322d6c0518127103e089c0208c1d00d60974013809702263eac1a482c3006a042c2e18bfb06a630ba093c09916b6010c04b80890401028e12e80270086119c60d806d1f8102660208c1d01323064320864b008601c424f825d227a2df40c3802700ce119c3de807b0fc61fb454680df06622cf204cc041183a0264111834917aa044a04cc25d005e1904325804300e2127c03384a7044e1a2c04c8bfb04762f04051857b1851028e1638faa81331904325804300e2129c3458b248083010c12e864b0c820104038849f013244f460c802f0a82019c851409980861904325804100e2127c04c80a3094e1a2c1f584f90c721724093916520361a52093c0430c961904874407384ba15040dd81b708be049c505807312fd028e0208067014608068b48112814719043258043008201c424f825d227a05b460c40799f7e115a020c04116b6010c009889b103d01065ad804100f2026601a83490225010603c803506920fac27c825d0072191c31c81bb036a192c0dc913d183215b42a0897f135629a40888ac91fae2fec1588435167a112c0208af680f3010c22f807922862df203cc04308be44dc12e8027214614ec2a08ffb1831010e03c85fb008602645be807904ba118425481148133441c03c409397aa2df203cc04300f22f545be822704022d6c12e8639037606d432581870126258c5468b3d014600d4530821b13ce28b460e809901be0cc426840a38086097403c8bd516fa024c1008b5b157622141138a8d167a306c03486390c82167c2e3845701be12b41988c1881270974021809300f22f545be8187004e306c1008b5b00d218e40dd81b50c8211cc61287bd0fc601ec03b890f0146029412884a908a6259c2e386a50d9219fc32a407b84ba009c3e0880900f501e6021820116b601e4021825d17aa20e2100c01302df06ec0db808e82db1504093c02f2145010e049804304ba118c2308bd50b3e170c254816d170608045bd8127202e2dfc133913a82db)))) (q (q (ReplayFast.packedGroup 6 0x5ac20946f78166229405a46f587da31da03fc7db1f6a01fc1fd817722e5133e2398ad0827f069c09f419f899e067c13a80b88de3249c49782a112551bb635a80fe8733130c86c40a187320282372c6e505791ba631a86430ad91b9e240810e8c7f1af432b89f483631af40d8424790ee15a436285eb152a038c16c8203048e18fa372c67b028d1b0625a8b228d570b941ba81e710661c0233dc37920b6030c33d469585a62102345c5150a261a1e2ab8527021d1a062368fb708b5117606e801b0cc20b5c2d282bc82330d4c03785b508ba220444288091086046233dd12101fd192e27384f5016519261fb8aa108ad191e1748d448c83193c39386f1057918fe88790fc8c731b2415b41af829604e20d6c1af035a20d2264c48105610ee626483b88aeb0c8c2ba84288c4f0b6c05f45398bde14e2309c2d720e517f63288fea85a30b4456f80fe815f183c2fe85c9018e02bc355460785e61c222fec60f212117ee032801f017a27243de457b8d9615ea2fac1850a7605022f5c0030bc715742ebc5150b9f14447fd91830c16178c887810e84ef09dc3bd428186f20a022e6c60b09ca043a2dfc23121ce03fa2d6c28d07b20f2c0d442b38c220aca2d2c39f03b2075c19b81b68b0711bc597457b86c615ae15f856b058115d630884fc8ae71b1428985110b6e1534087456f8a4a175a14ec6c10cba1c0c00d80dd0fa604241bf829c8ad70cd4112822317ae00da15cc0e106120d7415c453f80320b8c0eb81d9052603fa0f3c01903cd14f6328822304420764863828d07e914ce2f887788a1f10a47fd843d0aca043a284c343042d141e863808b044113f600d840f20ee139415844e38c7605341c1444f8856082409d814d089d0f8605883e101711386006814b09bf018402d84f508910a16327852b0509137673482c71e95132e29785cc87070e0c08140a38c9e028c28a44bf8c9e0aac5b344b9842a0abc39d4137826e1ce2147c28f220110161d8840485370a6c19b80fe82630de41cf813083331e6c35140a18c0e02840cc44a786be1da41d582c0893f10fc214449186ca0e8411043898f120e2486f44658cba1afc613445f875e1e92229c52708ca117c31e863b084a1244229449d85e22c02248c64f0a551196206840b0006193c289445f8a1a143c3278bf088a7104c465840a83270dfc07f40c98aea064c064444b800e1864308813a806b00d4443442d8d7e14c44d74409868e167481744058c360692200c5eb07ff13b4087408989e20222064c4e301910fd61bc83a101fd0f964218fdd10ea0a9c28086d90e990f86275884c8337066c057822520fa0d921efce090a7e38321edce5f03ee3a5a1eac6110c261a9a1e7cdf91c0a14fc6fe43cd8c2a04e42b843c58cd23d321dcc4b9021d0ed63348e2a86ef212c0d342878cd20f02064c28701910ade06f801b0a5e0ada123c60b0bc6148c123810f023a2c721b9c60f0c2a08521b5c27d2041082606d814b0275081e103820901fd0d5628888910a290cbe1e8833d0fe90ca62c5856a856f0adc288432789ce13cc80743258bba16ec08742e785820af482d837901fd0b6632782030abe028a01ac03505b10ade01a84e0811700d404542b3806a137a158c0350a650a4601a8290855f00d43134285806a1dfa140c0350f2d09fe01a86ec84fb00d4194425d806a43b2123c0350995091601a8376848700d41e7420f806a173a100c03506e507fe01a824683f700d48cd40cb806a032a0f5c035048507a601a911a837700d48b841b9806a28520acc03502b106a601a81a8836f00d464441b5806a0cba0b7c03521c105ae01a832682cb00d4869415f806a09fa09ac03521b500de01a8036824f00d43d94121806a16fa08ec0350f61045e01a9096822700d4324410f806a18fa07fc03507c9028e01a8ffb0c16460c288878d0b0502762d783b881270c3c2fa4089810e462203dc24505361c3a039c0e10e3d011621f874a80831f7c568403f885e41da01ec3e70cba1b4a01cc6610fd500d612e80390c8e18e41ea8641079a06e4020803d0ae6011401f85cb006a0d241b2821500e6314c62b8c33078230e4037854320ae428c08789aa80e70104471403f807e0d54020803f036e06ec216807b16de00f462980451932191c01c86390ae619042e48c7d04fa40742d9807280f700fc0db81bb085a011401e825d0cca315c5ae806700f61f1c44f8355117230e203dc1bb04ba06d4013874918022dfa022c089227e011203cc0112041011601e8089007e06dc0dd842d00f22e14022866504ba009c55d889f00360d5461c854302d613fc5ff8517172d011612e8b85030e00fc0db81bb011210b403c80410c8e00e431c803d0ae606d46298b6f00f60d544d18d4512ca01dc05e807514be2d44512879518be31fc0224089808200f401f8089002e05bc2338bd50dea097401e8041157622140498c6718a6026e25690a481270974013803d00d61f0c422807b1576221431c80410c8e00e42b986651866161422d8c390b3e059410a8c6917fd022601f835500f2022428b803d0082191c01c86390ae609740da86410372171c0498c53187230cc2a184fd0b6226ac0878a688127010412e89a3005e1f047ee84ff0e35022612e80410c8e00e431c803d0ae60224049809b013a319c4728c7c813b199404dc03d1881) (ReplayFast.packedGroup 6 0x1964330800300ea031c3d7828f0dfe2154087853305de28f40c683a706320ce435884b5092e0602299cd730dc6394a147c29f021a0c7c39d8a3c80eb043414f81a30402073c64a81150cba196433080ad0c9e000c39886370d3e0ac4299831f0cde167c2c485c70bce17a42068763087e0a3c1a487d11d12086c179875f136e287c4af8075137d19be14f810d063e1d843b4837f128a103433784251d120bcc51d8a450e162902299c1cf192a197400186ff0c52043c212840d0b1214ca1edc10d034608040e78c95022a197432c866100060f6c3988637056209fc39f86ff0c520bdc212835b081a25142c487788e7f0a7c086831f147e1cee17782f31cb50f6e06387af14d5047e08a80ad10c5045608a811f14c50e2655d888484270a64341411581be073c32c865d022a0e2406e82010006001c3f3827f023e198477c82131e06365c1e1c02900d62afa109c0c71d2a3a7c39e8e991d361dd43b6843f042632ec1ed8a86822b037c06d80dd0402073c00180070fce1cc4254811f1b2e0f0c08a85f88e63325432c8ffb085210f44de471f80de360a376c6ed00521c660138dfe8e2f00b40148d688dff10f454946fb8b2209e20d1cb73034618647fd46ed95ba35b2303c6071e1616d477b46078b6216cc78043c39e0616c477c411f84fe047a151c0270c0d05e626688ae827f193c2b4885514ae2b9439581790f4604fa092c43f0ee9047e1e18125054627e437681250786037c7638d0700aa3acc1638027023e22a46c3889f15c6234c75f46ed824a073c15180df1d8e341c02a8eb307860b1c58888451fbe2abc65f83230a76234c75f8b0115c62362151c0551d6601bc0358ebf15c6361a092c3c30546101c422883f0fe60bbc01682c70dda04940378b00824b00b40e78055000e000c79e87e71b8201ac0c38aaf024a334c29d83228ddb0f0c1518407108a00b408690bb040201541df8db485470f0c0e789df05461bec29d86ed169e10fc21484a916b2293c10082a28ddb1bb4151c05505451bee0e78323169e1bb601189f900de01ac5278ae30f310f0e0e7865d1da601540e7865d1ea60f0c1008f6e8787073c32e897b00aa073c32e8f53078627aa0cacba906a60652374c2011d7d181e0c386068d6b11cc2c246958a762d6217bc64f05ed0aee1d180b0839f1a541a480ad00aa3c6c32780070006088c1128251040209fc3f38f271d4e369c03680290d6a3b9c0708e1f039e1ef415d82e90e1d1ad605686b51e56000c00380551e361f9c6d3827f1d4e00a41008f270d2a0d2432783530b623cdc5548e1f030e181c79a82f790aa1e6c17b897c8d6b02b4001800700aa3c6c3f38da704fe3a9c01482011e4e01b434a8349044a094416c8e1f05de1c3c3de41cf844e0b0c0e78fab1cc91a56056869501be3caa34ac0ad00aa3c6c1008f2701b6387c2d88ba9101a08140998da68d23216408244b587b20f4412784918922088a142c0df0146155c0b28285096a16de2db810e8cf711e44e7464b8ad221dc104814b0c320dda31fc67b0581184e3088c848c1f08941eb81ba8b4b0afc2d2888c8c170fac538460980d61d1a2f5c8290315160e03485828b7f08dc2df420f871a083a13dc27b11f115d621f857489a7004426941ad80de06b22ecc06f1a09129e36584a6853b14dc14e43258b820c922e6c0dd0c25119629684648adf037c2b7407b803a01ea2ddc0dd104d167612c87b48b2f139c42f4417802e105a1a6c00f0699070600781c08a93037434a45458d8a17aa27ac5e50b990b6607182d88803164c200409381c2024a02bc4f500ae26b2278c27d001109ee00e866102fa09ec34b4341800602e405984f10682423227bc72b0e4a1be437486150b1e043a278c64b211d0f7e1148b20879f11cc03483b18b5e3f0210cc21904260cdc0f843ad875a0e9c09c43af8cce337a199c4e90d4d02ae19980aa86c33bcc2a08f08868313c420742f5879e0bd475c85411d990bd62a185451d610a4617882f507bd0a062a4883a846b183c4c241b1874200da0c5c6bd0f0218fc32b86fb0682062c1c0823501fe0d843b18225075e00da0c5c6bd0f02062c8b283eb07da0a040d8861b05221d9c54e85c685230a040c5916507d60fb40d883b10cae1e0434886bd0df618fc1a08596836306c42f2904285031af432b87810df6062c34884ef22ca0fa41f685d9000e18fc1a082810b760a443b183ab0e32182c18e429186f20e7c1558291053613da140c7810d7a050409d859d0c121d8c35a82808c131c6485345d98b1e17640d887170dfd17662f28609021d16ee35e86570f021bec8b285bb07da0fa42b8858f23221c5c0d845bb8bb245941f683eb031616ec2f285c68b77195c3c086910d7a1bec31f83410b75182e35a84888bb3195c3c086bd0df618fc1a086330f3a1cac39f45bb836245ec1d2859786f21bb22c4c5e50c16417a13bc5d904ed051630585bb096a043a055c0ab0b122ff40a244d3888e134c2cb805c8e370fa47fe4489859e0b5407f4437801640f2164c6590912274c16484368567000c159842a8e1f01ac504470d90463f7c45345158d8a145221bc9cb086e139c15841eb81fe07ac105c20b03a506d632d88c9036a42da384c46f21d51c061b080fe811309b4110808901690e6631a839889fb0334341416b897a12d400d82b109fa)) (q (ReplayFast.packedGroup 6 0x36637b80d9211a0f2c8304617890e1b9a0a2c461028a118a306c40b09ce11822eec6bf15f5176e11d88f887b722141ed45d581b60cc22e2c69103b10ede23c83f6842707dc109410382120edc08145b785820de415e45898cce37422b2c60d073114e626a8ec6891b16f42db4483891a120c087445fa1b2117c3d286a50796411a299c6671abd0ede19f83b6897f10a47fd856507fd03260648676896b11b433c44899c521474711445985b61f4a208ca0d0c550eae1f490ee86ab441c47484c70bca02e40ce85c8828f1b2c1af814702160eac25f8b6285b30b642af909d0596213c1aa44038ca2193c38a43bb8f0a1e0c331432d8c3a164c087425b84b609a401b83f504450c2e0358ce48543185c3d2429d853a19a40b4429d9a361994687420b801e08c4105429b825a02c214bc0550c9e0d5c14b42858ed6413a0f8c00d029607c2139c2c3001a0422131c14b0f89028e02a80a284b3171407f418183021a8a0afc4c702bd07c602a81f084a3193458841f1820e0404887853883df0b1c0124115891204520f6c029006233aa0e3c2db053905b6510816c835f03fc43c825f03da0a6c433416da1ba3fea08fcd150cce355a061c30f027d029e0128d530cb234bc0538d490a3a047c69a82010dd63502053c11f1a6a029c0d78d25037a015416c8cfd038e355c3338d15018609cc1748cf102da028a0e3c11f1a6a059602a8164823f06bc69286690cca047c68a41af804a029c0e382c7054e06bc1a481ef230a33c20e3c0a7004a0b1c41e8fc9038e089c422822104a207bc85d41af814e009416382a7069207c441087c3044a06bc6a0806d04a309b467841af9aa6196469780a7004a015412b8d49048a06ba0f8c025014e2c4416381c503ba19c468a41ef814e354c32c8d2f004a0b1c0158027005234d467e8d1505b23524386868e835f0d4c6ac411f823e355a0b6c53b1a8905962ae80a282bf09b4110867f0d49029e328864f1aa642cc684407780ee11a4889885b20da18b4053872f07760cb43be86e0814f1b7c36d83710ef901de3d587ad0db5009602a8651004a32342c44025804a291c2ea846f00ee271c03680a714aa00a40af8c2b0bb5057e0128a470baa11bc0b640a7804a291c2ea846f014e05b42ed40a78baa0094523816508de11642ea80a71042070c113884500ee271c0128a4702be07c410f82e906920aa4500830b141e29620afc459014e20840e28251018628040f782a1004a291c03b89c700da175402a8a0f14b20b6452485b102be22044428809192605d42ee8185035d094612c826308b2029c41081c3044e0ba40f78a0105f6464c07f41ef88b2029c41081c3044e029c4229169055105960128a470baa11bc0b681650bb505b60128a4700ee0da44e34165804a291c2ea846f00ee271c036816514920b648358a5882cb009452385d508de07cc0f6825103de0ba403b89c700da057c43e887b110a1c3c7da87c714b20fdc00f842f162a17720afc5b108ae192425488691ff63f7420140a7804a291c03b89c700da175402a864f1046220c1fd8517014e176c324859f0a2616c452440a7804a291c03b89c700da15f203bc0771236295203bc055014e008c2ee803100ed029e33485db004a291c02a86510012004c2c48069130e175203bc3310bb5009601280550ca22e32012c4b50a66227c2ea80550ca21774012863f14aa246c4e387c100021ef440487d70fc60a1452480a70bb610cc3ea846708c6167c281816d0a7629646468589017a01dc0248185028604ea053c91b138e009425a80550ca205940af84a904a2323405380bd0b110a1601284b50a6621b443885d500aa10442ed878d0509104602a864f08661f541fc84670a2e118420885108c7f177431f858908b207dc01284b500021ef43eb8fc90fc6070c11386690442176c1288ae3138e02f40538aa1009512d603584b48c7f01543a2463780164082299c637138e2b8c2ed85330c6e246c4e3463780aa461c00f89050bbb337432b8cda8b1327ec6a9430b8616030a299c66914a912d64e3891b15c6295433485da804b007c01289c715c6176a24bc0550c9e11de3df87c710fe0f6e436907e874318fc15e41938742064a19dc33d07e9035e029834301ae190c8174319847a088a043c0871fed0c362c6856c85cf195c38186970a2e2fda109c479045201048b142078796084a0b8c20703d901de033846708c611842cf84a902e201dc0524297843e044c15f428fa0ea1ae20fdce6b0cb63d420e7c52f0a62198a0c6c35d0b7603fa0c0c22120fa19fc14b84230bba093a08fc30d0187030c02a864f05ce448415e411590822b2c17d80fe821b07ec02ac055022a26540e74055839e198402a81151a5901d621e854b0855015608a805500ea073c3308e6a80eb04cc06f8074815b0d4c3b685b508ed01d603a8115039e19840c38d7a80eb073c64a865904fe01d486a8423044101d61ed810d034608040e78c95022a197433080ad00ea1a8c3528617056206040cc873b053e043418f8115039e198464a82b10952080408f8a39031a0a3c18c842b0a7629345ac8e76863304540e78661084a28ec27d8a4c831b16242e385e7146e19b45214181853e043406387af0a660a3c53382ef0f4628f418c833b066a29b451986d710d501d6086829f034608040e78c95022a) (q (ReplayFast.packedGroup 6 0x17a42f98933174904160b486290f8e22141fc81051a66181479d43fb86c62b6a082c6290f821f1c4428fdd020a34c450e8a851a7234dc16dc18b050b145c46341058c521f1c44286050c521f047ee87c311ae20846d882db1dd2041414242db80a23884280862d0a2e147479f818b1e8104163e08fdd0f8620842a489a10a02145c28e8f4108b20b6c0c5875702121c140828f3f001a18b420443f982d218a43e388850f8621141fc8d331b663cec23785ab0b462c3c5d7842f0afe15ec77583fb1e96137420389d11f5e388c2e78ccc87f7145c61b8c3b0da2062c28f8f4920c631440ae43f98b3e18a43e08fdd00023ed43e188d7108a20842d885a90b4236c461a8c311a620a1477480511c4218b479f83f91e82147453985ff15f213641fd43f9831645ec28b834907f60fe427f8fcd09b313642bc82808c5b0f7c8b1867b0db6332a142c6cb06c60afc22c876705860a147a0462980de01ac5b445c185de35122cec6691e8d0106114804107bd138e2e08616856701541594089898e022488344bd81b61b0c314859509c5051625e814482d319a40b48aa6828b185c0a244fb8a2e13ec31644b19f260f7c66f41698cd205a2244cfab058601fa0a6c14d0a290bc63338f9682d308040b442e78f020b9a0b4c75d0b3a0bc40b44417858e1bfa1a5c05500f10bc6178805507d63232178c34b07d61fc48428f5309121cc4109c0170916139420b416989620d2c2ce871502d2015410982f100f218de69a8f510e06333a109c34b15063c6c31b8d351ea236d41098cce8c6f0fac7768051174a38920b4c4b1069616741f587f1210a05a2258c59d09621d741f591651ea60d2c38a86370cb23c6c12b872f00523642399c023194d18de3f8861d8cce3d52244c25715d203141de87c7004618da178c3eb05e2122412b82c71e3a3684695802909451226771873f1ddd0bc638a84f91a7236e47788f591e3e08a458b80510a8e12245d28cd082d30fac39987230c3a0b1c0b4822909462a2c01482f11b75187638a8d1f1b2208a401485470f7a330c3f98ba50c391cfe39f82570a3a2c5c6c8434b869601542bd473f9a72095c68f473b971a333a39cc02d1c311cbe3e383bd0e5d1cce3338f5a8e63199c790472f8f8e0bb4396c66d1ea51c8e3338f5e8e2b019c0358cea8c6f00a431b8ca68c3b3bcc30e903a897b12f42e0c5c120391c4e06d83be8e1f01ac0148b0e8b3b08047a38245869e0154122453180d23f42188c53103150c0601b822485430d9410f426587ce3fb20d4c26704e223f483a859d0542454a08dc92d0236228c1328301062206a2386c6c904051c2e2d78fd0832312a40c846f3910a1812358c35b02e116e600f84bf80da2eea24dc49b097d0a5e3588655060e0bec13383e3052e06ba295c5b90a551bbe1dc88788d1f0b1c379868e8dcf12a48a944bf877212fa2eec4730dcd114e179802716010ff61f685dc838f1a2c02a865482431bbc0e5411787ce037464681c680eb09542ae86c500ea10ac8c18ffb0c5604841fe8453022d1c0e11485468dff008c4e8464181b6010a1bbc56915ca19048c18855029a0ddc22745cb81c2172a37bc2c70a3a3f82375c1f70b991b9e114881103851b961c6889310a203fa371c1650de91a460168c2a8c8315a4572864b21f9172e2b4830f0c821c6a09fc56901da04fc0e5830520f5155e009903c88231474208452f83be079439641dd9f5e077458041f98ac207e20a4c1650595040e07286cd020614bc4ea87fd0292155c2e544658cb21264348425588ca095204dc46d01351b861a486df844e087a16cc2cb00aa1b2416c84a7063d1ace003901a894f0d8c16580550d92080c3c6871304d6129c35981208db710bc2e7414785960d8c0a387128b9f07cc58a42038abe080c07185ce8d7300a415a469184821d54464466d8a2e062a31fc139218204f208ad0510229187e1f491808b9b147416388890c3d14b6172837504a6016410a44f58cc21aec29b86aa86e71b1c22e85cc8187030c38d42b985ae0ae429f42158a6e1a4450941f9842a0524187873903f20dca12ac66d04aa01d427a8ffa88cb15742ab854b0cba14b4232863f021d11d635f80e30b9e11d235bc0e50d9a0b62358c6cd0dc91a7e0fb82ef0e591a2e36285e28ce70b74861415f82be2002312c5b90ce5111e08783b90c49111622384448b2b1e6c0e585950c5519fe45687c0876b0bbc1da45638b1e1ccc2b1467788461a8a28ac37702750abe3628513055e1452338c0c501ea03e478240ad858e02b21b9c373213d09ee11d827a8c571c8c54d872a8ae715a40a044258d8a15cc2de8512881b005c04a440b86a60a9a08bc4e7022d040e00d852f0c56103421f801b081614bc06f85570abe1034209843b084a193c345810f0bd2040a315c01b0a5e037c209864f0a21143636680e50bad1396230811d08c510f62308463096e1232205c523087a18ac3c6840a87fb1b1427289070a1a01541fe82b28cdf1b34072856a8c17439c305466d8a5a1afc28644ed89da1122086c10d0be3005c81045e7802a4082232c65d0d7e2a642f885e708c9149e7b98f6d0eda3dba1ffc0170cba14b461e852707fe41da293c52715a5192607f808b0d6e1a9231fc43b08161394591462d903a0422222c445021d18ae001805520ed187670481871b21) (ReplayFast.packedGroup 6 0x1bc01186c908ee199c0b288610aba16542884165862210b42ae8dde82b70484656812106620e5a090c66902b601ac0c4803f0d920fb4090866702ca080c32a86ff058e009433581cf0a2214ec2ae85c11c8d059633386c91eaa0ddc3cd856f0ac210b4315415b8cd200fc1f6815b08123bb4439816504e5056e01f8189198e1b240ed8ccf0fde080c0ad814702ca0b620a3c149028d048633386c907da333c66f855d0caa14440908594881301ac37f82c30ba10cce3cd833303310626334803f0312199c204833106ee3d52204c3ed17490fee7a883111ea50dde014806b0f82210c36483ed1c4a1704203879b209614ec89c8f52864714ec2eb41898cd206220e5c3490fed06261988169007e3bb42e8815b05d21b241918e251a8a14ec288818903961872191c1f90c390b9e3338e4685b71b242954285a0963e0a13bc08b11a203fa139c6671e2108ae3338f3483db199c7b8403f8cd200fa09fc23301fd04162d88a6e807f00fc0828dca807f05a4082871d007e05a4014857b1eca3d1c7bf8f0307d227e43338f811f06412c541881b06ee11b43488e38807f05a4082803f1e8e04fc46483491eca00a415a88451e063f1c1378f80827f188401f4105807e05a4082813f1b820e5c21b857b1baa07b40118cac83db217403785851f5e365c23682c71b4e2a0c6eb413f820a00fc0b486211b8236d421b806f1b2e32b401189f9118e19b46eb4105807e05a4014806b020a08ac1f4857b04e63f4c03580290f8220240d685b10f8e22147ee87c3108a04fc54286031dce308425584af0b0a27e4851847103d904fe1f48f31027e2874012908484e715ec77c89f90cce3dbc7b88a8306ee3c9c0288e30845701ac01487c7110a3cf42bd8eed1ea227e43338a851ea63d5401e8f1a83db231c2bb906482fb231c28b841308ce1612082c03f020a11941b3410582d200fc0828169078601ac01487c11fba00047da8f2704de229c7b7410580523cf40be8017093204120bec06b00521f0c79e87c11fba00047da88450c4209044648f1b06923bb450e82a71ea60b0c35e82e6820b0a140be403f83da372c0f6803f020a05a43148f471efe35240148f6508e6010466a82290f86000441087db22c601f40f987c883db00fc082816903da09cc67881690c5209dc6ea822908e61a6443d87db1f9201f40e180bb03e608ac42e427782d23702139c6291b6233ac6db847304521ad42a3802d0d32329c6b3887b00221f6c7e4807d22c602ec0f98b0883db00fc08281690c5200a43e3888504e607b413b8d411506180c254849f1aaa349420b8ca084ef00a43e1884507ce09dc35a8a83027f3c347c885ff080e3e4c721813f209509de0148a831eda08a47d58f6f058e3be20f6c0290f8e221436581ed1a82180c254849f06c60afc16186ff194107b636580290f823f740f685b10d6a0d8c28182bf0a760b0c19186ff19b507b60148f6d045207b47d54273807e05a469a80291e7a1ad47a8403f807e04141b884d4809707dc66a403f820a00fc0ed8371023d00fe082803f06e2218201fc1050cb205a4314802910562114139837104ee0fec16d803f118e145c59382f10bfe0b1c37f8cde807f00a400087d70cb2231c28b8b270052331c0fb80bd003600fc02543fb8cb21fba13bc3710cb21fbc541827686e31b0c1b34277905621146d483dd0bfe3dc2139c62900521f047ee882b108a19641f382730b6209dc16d83710a0614ec77685ff080e38947aa801b09790dc6825872284ef1b2c1b34273905621148258f4320363ba42ff8fcd1e820d2435e85ea838b00a455f4105820a3cac0828da7020a05a431480291e362afc7934105820a05a431481c504e609dc6778d3f1562352a13bc1690c5209dc6768cf308da10242c2427787d200a43e087c71fba22146a08a1d150a029c8428d5a84e705a4314866b04e633bc01483fb1a4609bc4fc8d4c84e705a4139862904ee0dc4463840980460cc464d43718a2e14740c58cf484ef19ac05383e9005209bc3e08fdd143a412c29942738c5234fc676802900021f047da8fdd114e09bc6a141c5820a05a4314827308de102426e81c51b9a08a42a38cab001a09dc0168d6b0c96162213bc489000107160b484dd09b211bc3148743005220ac3878baf10422114460842f06e209dc0e28229096a1b6425141c59e0a0b1c20389d1038a38ec2e78cd684ef09dc7c34371805220ac46087430da23dfc13bc46f175e15fc11484b51f560dc413b44d98c5213646e682290a8e140226cc5490c52136226ec46f0b0a00a401183311959102623781690812137427f80230a030cc465544ff8c5230aa26ec1690c5211bc4e644d980521b2c1b1815b057e0cd4161808b0dbe3eaa204c5b121d60fa420491651bad1026014858484e705a47b2810502d209cc01480230e2e32a432586671b8d09ce08281690c521f0c00087c110421f6c7da8fdd0812229c6e2826f04e5102600087db0f862084204822907be2c5c4f68fab0a2e05dc1618109001a334a204cf6d0f823f740008fb510de145c28e818b07ba1b0c20442739b8608a41ef89d913da3eac654851702ee09ca204c66b148e14120d5c1ab0d010fee05387ee87f31f1c37941ed85860fea082c169020a00a4011802d03da36c46d98ca71ace11bc2d8800d0296308c28b8a290706))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc02280b500ea1adc17386cd01ca05c417482c10692222c7cd417181ca1b341918d44816b05c405a855d085905c60b881af90c201120b8c3e9016a1afc57d804504aa05b603680290cce3e4c07a8f34816b1b8c05a814784e6011205ac04503b6180405a81158cce3a2205ac2f101470b1c036802903b9026603480e680eb199c022c075008a14342a580e50146026408a86250ddd02661f4809901ca1a2c36683a10a1a152c85382fb060e05b405a83d305aa408c085837f0e0a14a41ff40b58d1606ba051c04500ea1b3407283a105f60c1c1f480b52036028c16886630d9a03941d082fb060e14342a5854905b603fc1dc8764816b011405a8074824f03fc12f8170808b01d4072868b008a1c3403a8045094e051a022c0750d6e049c03a86cd07d2071c02290151d4d071e10180750d9a0fa402290b3038d080e2288408838f01d436680f51da1049e38c8d8682330394366848881470b2c64a805501460a6409340818d8a071a03ac27f07d209bc0408119056e15744dc8d8900ea2cc46bf4119810235f46c782b70aba1b141018d611ff612a408c42b7810218020cbc6c520960fec02a8510810302041378197004e113a0cbc6c9032e3a9c33082b6832f01b436483e901ea42cc76840819d2e09bc0408027003e0fa46ff8cbf01c6065a1fbcff507ed020603687c7110a3b5c416835309524274040426f808a0524300826f008a395474b8ed51d4e116412a8ed288b301b422c426f8c0201b402286c91caa3a5c76a846b0e1a37fc01380f504de3b42235c06d1da611661638453089f1c346ff4437886a047a207c4a910591026036871e87ff0ee4350415ba306056a1fdc6c30b290f76272840e871700642e2418d86ae0632103c28d040d0d0602a8340870f1b1c2d2432f86860cba1c1c0550dc9085610a837486770a5427a43118902183214cc5230d0d03ee1c580fa852f19a430e42958a5a079a061c5cb0185035e14c80d684cb139c3094005800a14f2124c3870529091e02a8850839f037422c41a9851a0cea0c5c6c70b7500fe0de803e82b7036c22741038cbe1aaa022c27f02b6040c6c38ed700da3a5c0d48045197e007c0c541a980da3a5c6ff802703171f044218e5504aa3b4c1a98fc682b7040c0ad855f01c6080c7fd842b08ea1b14254842f03161d4c21583e30352016428a418b9d2e39546c38ea71da601b42c18d15086e27e400f8cbe82b709fc08183ed1d2e39546c38ea71bfe01b401389f91da61afc57d8655092e3b4207ac0f508ed040e22880b502b6040c753415b9b0e01b436680e5040637fc0408027069211dc2358d1511923b4205ac6cd01ca0fb43458296810337fc6c3888b1dad013e1f487e7099a2ab413686a5016a0884279804f01024622099c4bb164500fe01f8169026619a41ee4133831600b401180310266073c1f6815b0012003465b8667199e091c66f41cf805a008c0188f4719aa175471c418b8cd2062c0e780df0d920fb403782490bc609941638417093a2e3466f4265849201bc3e188210cce037c2ab86c90bc6355c7cb8311066212c2124c06f01be1b241f689f90cce2e341fd8f531eaa19ac23b842d0ab218dc78d854d07fd073e0c581331e8e0fa403787c313f220847c086671f06059c8c08c8d04923dfc1ef8d488317073c13286670315073e13280e500aa001c09981ce84cb19a42bd8eed02663c0c1f680090a8a09ca0b0c15109d904ce3348161007e199c0998055000e412c7aa418b80aa001c8258f1082c3010c33481610706062c78d83e90aae0cc46978cc900d2008c20b87c31e6620841ef86671e62460479a41618cd200fc1328557066209b426681610d4909961c1803f04ca09b411090b7044e10247a842658706062c69a846f00d2099466786370046105c3968b0e84cb062c0ed82650957014471243838cd212aa132c00d02960e0c2d682648707052c00684e1162a18ec2c98382895700fc0b483dd9e7a07b413684cd2031099619782108317062c132857b07ba00b4255857b0316349400b903d02c912ae25580690f86208466383df04e60dc4786418b8af63b9c0b2857b07ba05a477c818b0aae34920c5c02d00d211bc5a585170a3a3c3c0c586b51e19127e69a80a70a090f76334803f0af6127c1328eed13fa09b42668c9507b912ae0b48ef8893f15ec24f8e0f007e0fa4004826d11ee13345568553016a013c4c0449f8af63bb2244c06908d511c6034898688d71f1c442846f18921812232c2c70a5d1026542846d10f616140ef90b887bb0ab405a439787ae1c0430743778cd23cf216cc6690ff50a163758c9e849333540c4c3311e8d05963348eec80ef11ac03b403f807e056c334816482cf0154639416582d200fc0b281671b96015400180c51b6a369c0be80230aea32b20b3c169007e059402a80070312059c0e7c6670509059e01480c5056a211402a80072096073c0b384071e6a2a0c7cb41cf8cce31c20c4c03f00aa06247a387ef1e05062601f816902ca01bc01485b10bf2382c01f8055000e412c7aa87ef1e21059633481651b820154003802900d6412c55b89f907b905966e08055000e00a403587bd0fe63be40b281870fde412c79d8b3f1e85059602a87ef0491056e02a82ca82430154359403f824200fc364816903b6056c1cb8dc102ca369c265860082cb) (ReplayFast.packedGroup 6 0x16c4787851d0e1228c444e8d2508ce1dac1258696830b196c0e081ae8183027c042808102da03041d58f0d01523c3a060c0c1035d05b60428ee6813f027c042c081001e02140b68185035a049c12883e913720b0c028804501f2003c3ba8ba9108e102c152819105d20c5c02c84a5145635c20d6c081001e02140b68185035a0fa44dc8ba9108e3cdc20582c3024d06160b68085010209441028051030a0f0c2ea8d6c830b05b4040808504a20814028804501f21e4c2d8806f0eea2ea4220880d108e09940c8835302ea0aa40c282e90ae637fa102cda707861e4c2d887751752110440682651d5a0d4c10285d51bed09963618a750f3622bc132862a84a3021404081ad001e07161f4804501f200220d6c22b1d4d05b60408045053202140d6816d1b96003c1f48127058626e40e28235808a3e1403a840b1c72211443b8883081d07160228ecf0e7a0d4c20588451016220c102882d1b9237f20b6c0451b9605b4014804500de215c7bf416d808a3b24022816c835b01140428538824f196c4eb4085818202060408085013e365c03781c51d2d021604282350102027c022860700de3c4c3ba8ba9085e110c6cb868115763c34561817b1e1e195c707877104e2049c3c382511a49027e0228f02810308d4042806f008a03e413f80810b62014404f81ad06a61dd45d4842f101a211c0ba82a9030a0ba42b98def008a03e403785b1101a05d40c282e90ae601441f486f70d021f1c0f28e012302380a0d6c05100de2ea43e381910052376a0c8c5d51c0d027e042823504fe02040c8860106a601442d8804501f201bc20a8775175210bc4068847230e06b40ba809f05510646042827f016a3b5a040c06f008a09bc3d78e531af23a0c03a80291bda02040c88e8084df01bc13782810b6a0d4c147887701da15a4254842f16622ecc0bd88811012210c43a81731f8e0be43a6428f86a601bc022828f1b0a270c6b5428f808a222c71c4281808a0fa46e98ecf0d7228ac42283931f1646047c684070baa3902137c0450a71063e3338f8e813f0ba40c2806f031e027c55a90d107ee14ec388851b0a3211a40a08bb7050109460ff849b0d2d08d602280850f7209fc77382351b4e2ea44068f3706a608142ea8e1e846b01bc0228f2f1b4a3b9475280290cce3cb403a8e1d032321dc2548fd080eb01bc177807482db2cc41c98569192d02160c8808502da397c02885d51bdd05b67328085846a05b401f81910b6202143c9804507d209446be904b0f360bdc1a48e611bea15a459884031d31094611a819102da00fc2d880850f2601141f480512096215422382f70c7a0d2437b85d507d2412c7019181116e0944700423582da00fc0c880851d1e00fc6bf85b10f2601141f4904b10aa111c02a82f707760d243bc82351cc237dc43b857309520ba446a860284a312a434a8b3082db021402283e902d9064602281911cfd05b6825816d05ed06460428793008a0fa401f904b10aa1e6c17b844706920eec3bc859f02da09bc6c28e611bfa15a459884031d9105b682d82670d6102160b68085032203142d883e904fe1dd4217817b086d06467738e65007e3a9c3b88271024e2ea47f3884703220944799419187d21af432a82c507c60f5c0f991631a5d05b60228e7f008a00fc0b6827f1d9905b6022827f181d021614782a3056e02145d48d971576383a042c051018a16c403783e9010a37c428e8a1d086a225467c8fb5188d021606283e9007e02145598dfe810b00fc7018c5b04ce0f8c21a82e9010a07cc67f831d02da11bc3cf88830322115a15bc28f008a3c0c03780451cfe38e47c0803f058e0b4415b8ecc85a3114c6e542b78d1e3742151c28f008a3cac2d88ba9108e399470f8ee7054600fc5a38b110c9a3aaa151cdab05463ce2147c06f07d21af457d828f05a20adc2d88d9717521dd421786811576384215bc06f008a0adc70642d180de0b442d880510eea10bc3408e4285a301bc0228e39056f01146e58f7f004e215a147c3e915f60a645d487750882387c1478abb1b590a3e6088543051e1b9c5ac4299808a3caa137cea5007e398a12fcafd13ed0116027804484ab0b3c15e42038ba60f6a0e3c0151a19070e06f8042835f3c443338e9682f711bc7db860482e343ec0d083a90e550116100804481030d4c0b84045808a05ec1f4808103d905ee022827f1d7d05c60148fb31f9905b6410884503861b84154414980aa002205ac6671f3501d60c383530b6a20c2022c6e3008a218405a814900e903d60eb817b03b101d603a80b5059619841f486c9216605b402240b5816a03943458075016a011407a866702e2198479a41718d9a14120a3c2390fe903d605a807500da0114014866707d21b3485980f51f2502d637180b5008a01b401487c7110a199c173909d095220b47cd40b587d2051c3628075016a05c44f0865482e301d40a380b500da011401487c7110a0fa436290b30caa015433089070b3e270c1a490ff08b63cc42398d2e828f02d403a804504e6051c330822a828f01b44e18349028e08ec11141478cce3e4c014806d01ce0b0c33389c3069243fc3df87dd03b6088c1128227046e022c08f90c3099e337a05ac6e3028e011403a802900da199c4e1834921fe088c11d8c2b08da11bc6ae407580ea011401f8149022901d605a80e50d16)) (q (ReplayFast.packedGroup 6 0xa3e3b68353051d013608680b50036008c14a85af00de05f446386ff0f7e428c02a82c3100e013427d83531dd901362d781f700461f1c37f80010e16428c44f82c30fae12a429d909b084e145c217804c852b01247898f99009e105c0368dda816b043415883af021a008c06e801b016a16bc03788c702fa1bfc3df90a30c9e0b0c4038295057d0ac606e801b07ce0b9c36383670562338417c804f0e750be666d8ca1195a00a41e742b18b6201bc06e80230dfe231c3df90a30586201c8398295869213ea095c02902550106239804084df0a5c0a48272849719a434642158cd23d420f3c2d701ba079a069cc9504de02f68878bda808f076c023810d00ea02f410a80d30cd60a5c474910705ee231210ac1db00ea02f40f9c2011005079e22e82be80eb0a5403a40bd817a079c334804f1e8d03d619780f483cf372c05ec66105c6006c05e81e703e619a40278eed1ea63cf412e91850a0e1db42d78d350692089c23983e5117e19e20f9c04f0091079e33081db1bb6200c6e08575195a0c9401183cf19e102f60ed8373017a0a5a0cac6671bc9058e33383c4825700c4399411d8cce1ffa086c0d901db19a473540d9809e0b6a069c01b09824084125810d01a60d0430a850a81a70f9c00d8fd901b1011e0238297008e025c16d866103b615d428280750d9e02f6330801b01ba0b5c3b781c7065e15d407a407586ea079c10a82930a11011e04b82db0cd6011c03a86691e7a01f633082e3003604d40b782f709020be430b832d0846166c1c582dd011616fc35140758cc200a402486691e8e09741e78d34809319a47ab4047812e0b6c0ed833b06e61c1c330866b0aea01d417183250f1208047b785270cc200a404b801b1df2334c6a080bd00ca1f043df87bd116a1f7445987d9008e089c118807d0cea034c23384db08f604ac4e5842f02c610ec1588049130617dc1a84075812e0b6c0ed833b0cc219ac171878903e601d47c083250cc201b42ba83730e0e00a400d876d1e06352466a8473151a02f411387c10f7a22d43ec804680eb076c192833b005201d41e78d5480eb00a41a5876d00520f3c330825d00da076c19d809701da01d467e40ed8b5e198400d887701da12a408e816321a22c7c36b8194869719841b9825d079e34920f9cf850cc200a4055c01b02f9011e0ec81d5058607cc07386dd0156011a192c66104b907b60f68201052d0966022825881b31b0406c425f87de097a0cbc3ed032d0c8e0228b6c831b1b1c0c64149837a052208dc1bd023505b635d816c810b002c042421585ca085218ec0450ce1098e06d826281f3011407c41f1808a07c216dcd7b05a30b6c73f82d104fe3952183c659060d0b561b181ce85a30b4473582d5078605a473b42d585a20b54735431388de106216ac2d506263a2a173c2e71ff90c4e2d7806d00522eea0b8cb7302e10c1e24a853513950b5673b820105a90bee3f08ad085f30f74264907685ef1e841cc42f18cb2005c24c88c90482104c20686970bde0df43c540fd87da1afc07e42e989864072173c18b07050b6e02282d59cd60b4613f88ba839712e40e5866e859f407423085650902117a15bc79b0d920adc28942c58a82447a121c32508c640742618242856f1de42f68772856b01944fc415d82ba0aba159cd6900a2368a154c3ed09ad0a9603489ee835b202442181ac854701b44fc42a19e9e0314791429980d61efc40385b304e213ec851428f88623f1a109c2130be10a06114847900f909c6035855a835b3f740bac3530b66447c15481ad02e909be1dc850e82ff05fc07f42678cb20b2a109c0550425049e7a0812719a10996100801084b33c940948ee484ab107445e4251819a002c02d424f8b9218d4262908e81b31304125810d01b1092e1a58574846b008c0be421980462eea102c02f0a4107061198220835f465c127822507960d92039c53b00e506b617485f48323022c12c4185890610f20b6c2ff04a9057624681598a4a109205dc2ff059e188a047c0bb011d05260ac814902520574036804f1bb1057601f815d004627147cd415d88a20a7c0088cde82b3199c0a4c14902b204a402787771b0d0566228829f002232fc0a4c12908a20a7c008826707c6316c10c82e917520a4c4238ab9043d04a6022811b1cfd049e00f82b48237011408d804f0252372c036812703b6105c29c803d1f01049e0228f2b009e372c036811b007e3e14094802303b61f1c20b8539110a3e0430f8f7f08da176208dc0451d8e046c228829f0022099c1f18c5b11fa0c4c1e9907505260664150411b808a046c036827f024d046e02285390252114414f8011008a046c13383e318b623f41748293043e0d2415488451606372a094c451053e00440228cd4824f013c6c2412580da01a4673409f805200b46b5409da3023462040c0690b5e11bc0bd8ff1013900460408011024a15d2040c09f01023be204fc1270baa027c02880811c61049e0408f26824b0fa40a4409f808a3d94040c09f024a020204fc0451e0602042ba86590cba10fc2148c950856056425482b3155a0fbc02283e9086a09fc09481270a72372c04f82348253394c7658ec91a260b1c114812902b9049e01f8e7e81831db42ee409f9cfe0b1c40d40858bca17a45944081809e02040078085013e03040b68127058606141f491810cb6) (q (ReplayFast.packedGroup 6 0xaf2025c07501ba19a402081bd1e8e3c6c03d80f5009602a40af837680f701d406e82d704160a5c0c690728097010403a86690cce3c6c7a381170a3a012c09581451b6901d600c807b00aa40f403a407b80f6013c03ac0bd00320014334812d00ea3d1a03dc07b00823cac03d8f03017203e40aa40b98b3a01ee03d826500f602f4062833100e901ee020810300f63b9c12e804b008202f410087b903b61bb40868bbb1e52368c7368e1a80f70974073810300ea03140ed86ed05c60064060807b05ca080431480b881cf09740818019018a0b8c060807b05ca0b0c03a81db0dda012c091862901ce14140c4808b0d9e1e8c35384a91179039e07387e906a638da081c131020602f20aac3e91fd504c606d8019207a01d2011c029004632ba097c35d031a0c82096c31d2079016616b81470032034c1c382e303ae0ae43fa815500b20c8a093c01905ae034c07a864f057e0af41ab87f5067204bc03d812d02b503d600c82d701a60b8c06082b900f5034e0e382391126193c0e9880504420af419b81eb211501d603a829680f701ec3fa40c180320b7419781d6817304c477c4075809600640de866900ea02e432881fb15d63f640248eed0a3a08bc06040b98cd2031402580190172034c004902104d208941e080c7073e249406ac1e1125502e61718019018a097405c81d7065e14fc0dd818f044902e602582e3092208c412e82dd04b603fc11283a3017101d606285fd00320b8c07a80d30ce601d40ec823b02f101d633980d305c6031416182e500ea097404587a3008e1a8c27484a9009619a400c8005044a0d2409183c109a218c40c180d51dd23bc43848d1e81ab031406a91751fc221fc28e84551e8103d6062801903b6049c0e380f503ad049e171804b00320b0c17282dd04ba022c0c487a3008e12a4334812b000a08941a481970782049c77485311a3d049e1538fe1108a14740938db8832f19a40cb8ef11dde3bd42d9851d2291065e1538845108e1f0c4ed83bd073a33d20a3c01907a2054c0a3828280eb034c00c814b062a04e41d683a3043a01d40e48220831f0e8c1f040b9817202c427582ac8313022c1b280ff0462087a0bcc08b0f46011c48486a2828b09c402441178032037401a81bd15d6045c7af40e98a3a09c2026c029009a00446d8407b85d60e6a025c04b01be01ec2e180e90b861b2402283ed069e42cc15b829680f701ec02586690cbe037c0de8041028a1b24022829703f63c6c0cb856100de080c7124145809601141bb407b8596012e099807b00963c0a03dc07b02670d8c84a407b809619a403d82011dd901ee025804100f6196c32f8a811dcd01ee334804b00f63bb2098cf0f06263492002c23b062e0014278407b87d201ea08bc01901ba0b5c1c3410f84023c92025c04b00320714087411588da11bc053410f821e00640b3903c821f0104115410d80d6019c674410387d200647ec404b8cd23d1c334804b020503560288e268097010402584ab1e35012e0de804b01aa0974054caeb015207ea06ac04b03b634d40868f530d7a19f406a8f510a2e07f2086c5b10e11040e33481030182012a081c0db0032408479e40d581b60b9400c90410205034e171834d0ce603fa060ce25039a3cf205ec669009501f60cc83330845012e78d8041808200fc02586390cc20114076404b808200fc02582db01da0454099837102f101ee82582728097076c020804b0cc2006c03d807d01320514008853903da08d41d74099803602f203ec29700f70f9c0208661209501d641281d480971b2c0f3404781161a9a020c1c303b6010403a801b008206f402383e7009613c40278214809701040de804703b601ec0258f7e80f71984171801b07ce0c5c18385db04fa06d411d827b09260cbc16b8b7900f6035404580ff042e28d42698131074a1d04087807d0d9e42ca03ec3d50e51012e02081bd008e37543348041009606f402380291eda01b47ca89c51ea1012e020845100360dac03e81ec8083010402582c9135225ac129865d0a6e0c441008099089a18cc2cc860b0e0a205417080b5811619dc11040999352121c12982c9088a197426187b7059d012e1f3801b0082012c7ec83be8097010410983e7008202645d28201009602ae018802d0835012e0208201009604343348d351dda36d415a8f5281330104109804b021a0804334812b03b607cc7768f53056a34d2025c04100360c0a020c3e70082012c32e86d303d9012e020804b1ec9013601480231951012e08680411ede012c1bb8ef9058e0044669869f0c8238c2025c04106ee0104025810d009e370401481ed009e370406e801b07ce0b9c36380c31a820d9c7188f6d0b6609c425186090a2e1a72025cf73008319a408683e70082197408b86d304dd01060268041009600447a3404b8082013406e81888083043402680411e8e046c7814041809a3d1c1f381db008219647fe85388083043402583e7008202647bf8f810182352204cc1db05ce14e2020c04f19b23e2c6e980990082354204cc2e7031d0136086804d0156004405a82f10c823d4c7768d351c4a0b1c04c40b5821a01340558011009216bc7a88f53051e3bb2055c3e70f9901360268659060e0bc40558ce1199e006c0ed804f01a61bb46508069138902ae01180aa809b02d4086804d19c216bc66e8cdb198e) (ReplayFast.packedGroup 6 0x52c02e405f80c20f9c1f4800b00ee033c145828d00b6017c0b0809080ef01dc0a682db07da09fc1f580ff047a0c64063837901360534047407780c2001c0a7818280c3002c03b808501960cd419c833700c203440038593020d034600580cb06720cdc02d80d100c20f9c1f484488197032c06ac3e707d20d141a3873709bd032e1f680070ca60fa439384850df215b42c8858b03d20cf408340ab87da194c1f480a1038a1c9c242856d061a1bea050c345068e0942042c66707d219a47aa4077804e0fb403b808504fe0c7c1f4857107d6031c047892b12720a441da83ed07d20d8470a4085829a021404a84fc810b053406683ed0ca60fac13a819f0f3e02c446e8769010a171a03bc0770156053405040ab87da194c1f480cd09fa02c40cb840509ed028601380770156194c0b883e907d60fb4063870701e6089483e8365074a1c94395858f0ada18441438925123e24ac4a0893705de0282055c3eb07da031c303892501e6035203bc027001602540a68076812b002c0dd823d0262088a03bc077047a022a03bc0ab044612441be8379012a0234233807681570fb41f383eb00d601bc38e82b31b2501de1f480ab05b60fac1f680c700ed026e10880e0811f0fb41f483eb050d01de1f6800707ce0fac080810901ae145c0708b0f0f71009e13f8027011e026c0788077019a065c34180070ca6096c06582be80ef19a45eb83e907da05341f583c1018e0684190891f020a0fa41f580771c4104161f483eb030e01dc6d840f3844a41f4110839f027d03c604d8653000e0b042db82bd00160d7407f80cf0466023411080f3106d026e16683d9004e0fac1f680070ca60fa400582bd057e0bfc19c83370372016c16d814d018e026c05280e10cd2123a070c927124206fc49140a587da0fa40b1409b800e09041248100811f001c329808f01c20bf40d482bc811f001c329808f05820afc18483010445023e005835d06ae03fc06782330442052c41b402787d609fc1f383e9001606640898d8700d6009c070808f01363a8c75784111d8219943138ec281370664089827f1b0e002c01380e1011e0f9c1f485b1013629bc750409b811e01ac1a4827f07d20414052846708da3ad4329800b02961abc04d40a58b62116c35488810a2e20240b9817704c5023e1f6827f07ce0fa432883eb00163a940478eb0813707fc0488095019e05fa047cebd095a00ac0358a6f0f8e1cf4442835906be429404d80ff08ce3b2442981ff0d25009e6c3806b06920fb41f483eb1bfe009c0c381b11d623af4256820501e21ef444281770fc642940528467011d06c61f583491bfe3afc2d88e60822706640da83cb02260aac0e383d907960334003800b040e0a340db9119029602c4477861904f210040834113833206d41e5800707ce194c15e81b10226081c88c81c915ea165c13c41b187b20f9c1f48251036607242cd81b11f62139c22441c9801603cc4c541c784a20984066829b09f906d60038653036a0af40dcc1b9038b0ce419b825083730e7c005864501fe0dec4c541b5819a0de40d483f5057603fa0d4c33f067a09420ccc653000e15aa0cbc3a7075202c20cac36f0f7506466e3808119ed032611480c880d301a41fc414d806a00fc16d40e38a9e038c0a6415b8436118434286a481d70cfc1a181d681cb190c31a8617026900e60b782370cc2213c0728a83026a251424090d901d606e401c89b482170d5c169810a81c30f240708190809b056c026419185fa053c09e90bd027101361118225047e022a018c031009902d611b85bf016903963ad87590ea203920c7ce990452342a0c6c16907d606345d28dfe831b32fc0b4c03502d106261ad870083070c1431f415d858e0572090c1210af5008e02780290402008c008802d1ae2030c0ca415da30a239c4554039843600e40d488f882b70d5c1ae819082ab00d4735803f1ead051e13691850eba131c47483551201039611289b52039027604e8d16804f00ac0138df8817f1aec34440a7808a04a475e409380ce0c2a01bc38d03160634111822520e609ac01b407b8d8e154402a856b06ae091c0c58075096e192203bc0ed007e11440208669014e13e42d880c7017e01dc0f281df03c601ec04980c5028e02ac136892480ef0e3403787071e3601dc2c2846d02aa3d640c688c8817f114401f84f9018e16c43348041017e00b40f281df03c6024c09740bf8b6201bc78d83f91a69024e049830f017e2a940d48a7c80f700a403d8da1061e09b455240a781ca029a05dc6f501760e0a072c6691e8e0fb417340a78cd203b4020845100de00fc78d80a7005a16740fc812e814f114405383c107f234ca053c7c710da221407280a682ab06340e740a78d8e1bd408c907f014d032623c80c9050101de3e3886d113e1f0c46b8a7315f214742bc909b06da2c3c7de8c550b4e01da0a3c4350151051628e839482630df44c540ed806a03b2097c6691c4904b61e481788247083416f41038a3a040a08bc25d00aa179a086c5bd05d1040e03483f281eb198437a40e79a66030c67d40c1830e17ea05cc031005236f2057c8e9220e0d542f280af049d02a60188cb480f700c439c407581be057201ac03501be0fb47f5404b808a0fb463b8296806b006402081db00ea0b5c06e80350096049c02c820b028e07c432782bf025e)))) (q (q (ReplayFast.packedGroup 6 0x4d404190f521e6014414440538006005c02980570105014e27c81471b0e005c029805100ba3b4c20880651a2901761f590ee80a3045c00b403d8faa330200bc01709f2021200bc4f90402051c6c38051002e024c02e807913f200f4769405d89f2051c02880170126361c1008ea1005627e40508ed280a30804759800309f2051c6c3802b00d601444c687c113220bb4161851700c2017476b81ad1bfd01766c3802b07d601740c684331a2a19ec7684061800613e40a38d870026177c0198ed70486055c030401780e2020c00b827f1a29005e100827f09f2051c6c380790916005c1ee865d144e3b4a01ec27f007a023203cc00300f208b2050c665010602fc76a40998cd6342c0c78cbb08f20bec1db408d982a3b5203fc00309110166001903c80af0fac2c0405583e63702029c66900ad009e0a680b8801f003c091400b8006002a010c00322dd007e01582a2800f3a9c027800305b6001c00f8331024d007e11c8d87044e08ec10080111d7e000c00c825f00da161434c8a31003e21ec7698c9d05ca01fa003c2db1b0e001c010801f04023afc1ba87351da50086374802100061144022812702660dd402c873d1da60454875402188a2004464e810306ea3b4a003c00305b60fa421c4003800e029413f86e9014a014c13f80031dae015400380c51d4e15d465f85af0b72009a001c003014a09fc0b38ed48007001c05280a10e0e000c13f8e5502921ba2001c0a7014a09fc76b808d014a03740038053018a3a9c04c8011197e00840018ebe8133001c02a8135013205ac27140a78142014c04682f30a8603ba003c007014a09fc75940a58082028404682ef000e014c06280a5007e3cdc78d85b306a603bc23f853b11ee369a052c03500a60314732400784fe19a402980c50766014c04680a100aa001c02b904b1dae0b141a985b31132227c47688470e9a0a9c3b582c3014a3b4c3b68fc71da209f445d40a58a6e36ba050c27f00a6031406e8e9700823b9a029c0df00a5026e13f8095808a3aca029c053012a01bc035809b1e761c4c6d940958122025401f89e3011a0bbc020802d00a61f0c422809b0c5e0a8204dc66901210256048803513c6023416d8085230a39d41a4806f1385014e4f1827f01f2014c76380350082398a029c9e301f209fc06e805302360104087409184fe3b1a047c03501b1023606d808d0136025404780910142386c07c8e208143024404a808f01ba01bc0508e1904b2004413f85b1196608646ff40a18122026c06280f91631026e06e8e0e811b00d4046409584fe01046ff409184fe19a46ff408f811a0804097408d84fe37fa042c14705b5000e02a800302f9020e1d982011d4101de00c80552041017e23683b080bb45947698411012601bc0a28ebe80b703f46c38665095a01b4015826705963b5415b859f1fa1015e3328ed480a706f474a8201014d005600a80dd05ae034a023ced504023052019c35300d602dc14c400b801610d2013c04f1b0d002e328825d00660f441e4805d00be009c1f6827f000e0fac063873d06ca46141128047029e244c31f800b066a249a023cd871bfe068423e400b80be017401980270586001c005814302020b0c1e8849107920d941f583ed04fe1cf406386530ca2020c07d805b127e0d1419b86fd127a1bc436a8e9a80670e341f6827f00be01741f5873d018e002c0388033008e08f483e80910446064c16d837d06f224fc0468919124e03842f0805700a624c4489858706560652023c0ff011608940798085074a247c02386a309d2237c13f800707d20fac6c384d1030e18440a08dfe80bb0174030c3d7071a09da02ec0770016023c03b806100b9023e329830501aa1a6a03bc3d700ee0e340a9827680ef0f5c03b82770016033c2d6805a80ef017c1f6827f1bfe01846c3865307d2002c1e481a1030e01dc29d857101aa1e6c323872480ef0fb41f4820f05ea2472030c05f07da09fc1f48077079207140308dff015615c417a892902a609e44888111222a069448e406180ee053c0304077812a07041cb4061804e001c128827900ee16b41cb830513d2023a02fc02700c2017c04d9185071a06240a780a100ee2584047409b84da03347d8819b016102461e8809520f9023e13c83e707d20c9c2244077819a09fc003825104f2023c88b813d00ee065c18d408f833a112c059405f804e017c1f482d900be0fac1f4824b00be0534030800707d2023c014806d0d7219a433387c70f8202944228f63113e20240ba408f80be0fa408e4085a0fa08941d180fe80ef001c0a783370279017601383ed04fe001c1f4800b029601dc042808f079a445419b805d019e0842047c3ed04fe001c1f4800b222e0ca402e8107019e2452042caf5105e082203bc14b000e0f9c1f484e1162618cc2c6851480bf01dc02f83c9078e05e4402407780be0904402405f80be088403b80610016021404785670aaa069c048814f047a03fa048c27f000e0f9c1f484df02720c14108408f800e194c0a58515027618cc30d862a810b01dc03080070ca6002c047808501fd023e0308077029a009c13f800707ce194c1f4865107a20e04126821101ee158c2704085860a053c06a8485034e04e203bc0610016033c03b8293161101de0308077000e18cc0a885550a2901de00580cf012201841f383e909da) (ReplayFast.packedGroup 6 0x6600882851a41005600082011a8200041008f6f00020fa40018201009e370400581ed0da607d4012401380020804006804f0006002c01f8667002a004c00c80811bb500661c88002802700fc009806f19e200a46aa84150d76356402f849e802b0044001803f02060054163846503ba01b42e681f7193500560928ac31a51004e0a48d26801b00040038003001600fc10080c7009e18a4009800f0346003438d8015175a1f1c0128ba90cd612846e080191ef6350c71985b308f2061c5304019839e0d247b983f11c610056100802d0052008c38b808119c50036333800d005a00a46b74013809e08040058003007e199c0618629001a00a40c88022801b1f1c5d481ec8017023c0014001800603b4001866900023bb4005822711560034001803f003619a400780131e463d846de8027058e095c0ee806d1e89004e00582271156003400d80030cd20004007801500261ea478d4015807e19a42d780150032375c014801d00d234e200cd1690ded0056334800f1e3e028c6d040138cd2003c78c8f41006203a46d8400d8032000c33480011dda002c11388ab000600340148802801b000c00d800b044e22ac006880306ee1b4401f86690f6e012401282291a6a004c019400d801e19a478d88ab007e00546de806f00190056334806d02aa00363e3889f0d761b442d7805f2136009428b91690cfd002e0018669001e3c6c001866900023bb400d80030002002c0e68015001900760098f610066375a006c45107d6000c334812f00aa2e94667806b0a8d002e00d80030cd23cf4037803f009216bc3348547199e003400e800b1a690076237860502f621ec21787db1f92219200dc0070b3a000a000c0030002006c00e801f0076053200fc0070cd2003c1e080070cd2167478d8f3d0e123d4a00ec0070036003c00086690032189c16a83c11e363cf4097802d00d1006e3348019006e34d2000c0190006001c01c86691e8e19a41f5800105ce34d2000c6c7109e19a405e807100ce006c00e872100022baa00ec00702d202a4057812a8003019c4ed80010e42208446087db004a0f7c064401b8d8e213c3348035017a00a4168882b0036208401283df199d006e3348037073a1c8200cc297011900560018169006a22ac8c2826d098e02241bd815b1f6206ba003c0070006076c02288030096057c4558377044e01bc02280350cd239ac1f685470039001e0018669006a01141688029000e01b400a804b00823c6c0ee849703dd005600186690cce01147aa800700da000c04b814d005219a40228015003204bc024804b001e3c6c08c8497111634d43568f508033000c0228164802b000c04b8045026e0592003c09700060114003801502ca07b409b812e802b000c01a82d1000e00a4334804503da04bc2b0806b13f210b47a94007800601141bb8003008a072c0b28003012e05340228b050091000e13f8002800b0e3c0928d928007000c7638007000a3afc2d8801516b2107c424401588420952003c0051d7e3acc00380151d4e0fa400b838500de16c41f481ab15ce11bc04e811e802b3acc00d805880130e242ec40079d8e000e04a8007008a0fb40028ebf00060234362865500123b4c01283fd08da0da46c384b3115609b41bd807d025a0d92004c0071d2e0fb4022808d0d8a195400a8d871156057445d81d1001100560038e9707da011404686c50006001475f802b00da010c76890b31176001475f801f02ba361a001c0030765001e3668003008a001475f808d0f4e0ecc0fc8dff005e01fc68a801501760e0c090866300423b5c12083491156222c6c34003808a001475f80030d9a0d9c04681f90f4e3b446ff8661005e22ec4ea810b006e268468a8fc505860a92001c0070d8a03d474b836701fa3b4c0028ebf11763b440ae8003015a3b5a003c04501190016002827f008a001c03d808c800f001413f80390112361c0868047008a01343328007007a119c230843d095212dc07180751c0a0a740608cc0800f013400280190b3e00e413f80450112361c11681c3048a3b5c0038ea91d1e461c050835311e6204c769403d809a09fc02380390112001400c80930b3e01146c3822d0386091476b80070f8600f447880750dea190c25b8077087a0b6c27786a10f221d3c1a98e99197610cc04c404d8136001201ec665007a3aaa00cc005008a09fc00c808c80730fac01c40478552001600280908007000c02d4033800600ca01bc003006d010e00184768073000c5c6401d80061cea00cc003055d005e0018c8c8013000c0044007800a09fc763800304fe0114046810d030a190c0ac400584fe080400180050af63b5c00c835706ba0d24003801707de13e41f5808d1ffa051c6c3801d0cd6198c17b816d034e0e0c045809303021e4401c857d11e216cc3a740398b66398440c80731bf1007600184f9028e361c00283eb011a3ff42bd8ed7002e007475a818b0099007601580e90049006600280030ad61b1c02340178106003e0018042800f001400383eb011a01dc7fe4005800a3a5a003c003037a001c00e903c800b005c00780190009003e001805100a6005c14f84f900ae007481e816f044e04d4243866104ba039400e8d0f028e02d401c8d87010e213c0758a8d197a003c10686cf00c60bdc222405780a6005c0de80071d65014600b846708c2)) (q (ReplayFast.packedGroup 2 0xfc333803507d210540028201009e00346a78d511a7e33bc0948d2301ce3ff408a8008801b001c00080050a72001c1008f65000e000c01a81291e06013c00180c308e2001c04f40058002002c0018201009e00340088013002a006400d8005082e3be200dc031198a32a4163806503b900160fb85cd0009) (q (ReplayFast.packedGroup 1 0x147958201001e013c00480030052369a004c00f1e4e000c005803f001e00242d78f36801312fc027800f1b4d001600083e9002e001c000800b0006) (ReplayFast.packedGroup 0 0x9fc0038001001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35578 : (runProg 6 (evenMask 217) (s35578,get4 s35578 0) p35578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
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
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h2 h9 h13 h50 h51 h52 h57 h67 h69 h74 h77 h85 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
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
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s35578 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z3437,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z1016,Z5152,Z1016,Z1016⟩,⟨Z1751,Z6500,Z1751,Z1751⟩,⟨(R u48 Z2407 48),Z7327,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z285,Z3666,Z285,Z285⟩,⟨(R u32 Z1216 32),Z5368,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1951,Z6650,Z1951,Z1951⟩,⟨Z2774,Z7550,Z2774,Z2774⟩⟩,⟨⟨(R u74 Z506 74),Z3879,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1394,Z5801,Z1394,Z1394⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6930,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2996,Z7711,Z2996,Z2996⟩⟩,⟨⟨(R u74 Z715 74),Z4900,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1556 96),Z6138,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2254 48),Z7098,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3189,(R (R Z7820 u52 52) u116 116),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3495,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5211,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u51 Z1785 51),(R (R Z6547 u52 52) u116 116),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2458 48),Z7362,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z320,Z3708,Z320,Z320⟩,⟨Z1255,Z5507,Z1255,Z1255⟩,⟨Z1973,(R (R Z6725 u52 52) u116 116),Z1973,Z1973⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7588,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z533 u9 9),Z4296,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1411,Z5868,Z1411,Z1411⟩,⟨(R Z2162 u10 10),Z6984,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3044,Z7739,Z3044,Z3044⟩⟩,⟨⟨(R Z771 u77 77),Z5001,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1600 96),Z6258,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u13 Z2302 13),Z7128,(R u13 Z2302 13),(R u13 Z2302 13)⟩,(R u119 Z3254 119)⟩⟩,⟨⟨⟨Z159,Z3557,Z159,Z159⟩,⟨(R u85 Z1131 85),Z5255,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1851,(R (R Z6578 u52 52) u116 116),Z1851,Z1851⟩,⟨(R u112 Z2480 112),Z7382,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z365,Z3816,Z365,Z365⟩,⟨(R Z1306 u81 81),Z5671,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2016,Z6816,Z2016,Z2016⟩,⟨(R u113 Z2928 113),Z7609,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z564 u67 67),Z4708,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1452 96),Z5994,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2204,(R (R Z7010 u52 52) u116 116),Z2204,Z2204⟩,⟨(R Z3104 u116 116),Z7773,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5067,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1638 32),Z6362,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2335,(R (R Z7146 u52 52) u116 116),Z2335,Z2335⟩,Z3323⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3620,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u119 Z1184 119),Z5280,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6610,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u113 Z2558 113),Z7520,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u74 Z1349 74),Z5727,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2048 48),(R (R Z6873 u52 52) u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7632,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u13 Z626 13),Z4773,(R u13 Z626 13),(R u13 Z626 13)⟩,⟨(R u85 Z1507 85),Z6074,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2231,Z7055,Z2231,Z2231⟩,⟨(R Z3152 u117 117),Z7795,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u51 Z954 51),Z5116,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u96 Z1656 96),Z6414,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2364 48),Z7170,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3446,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z1023,Z5173,Z1023,Z1023⟩,⟨Z1757,(R (R Z6510 u52 52) u116 116),Z1757,Z1757⟩,⟨(R u112 Z2428 112),Z7344,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z292,Z3672,Z292,Z292⟩,⟨Z1224,Z5414,Z1224,Z1224⟩,⟨Z1956,(R (R Z6664 u52 52) u116 116),Z1956,Z1956⟩,⟨Z2778,(R (R Z7555 u52 52) u116 116),Z2778,Z2778⟩⟩,⟨⟨(R u74 Z510 74),Z3884,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1398,Z5813,Z1398,Z1398⟩,⟨Z2122,(R (R Z6953 u52 52) u116 116),Z2122,Z2122⟩,⟨(R u51 Z3004 51),Z7716,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u13 Z736 13),Z4905,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R u96 Z1560 96),Z6150,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2261 48),Z7102,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3206,Z7825,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,Z5221,Z1114,Z1114⟩,⟨(R (R Z1814 u67 67) u115 115),Z6558,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2466 48),Z7367,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z326,Z3719,Z326,Z326⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5558,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1977,Z6740,Z1977,Z1977⟩,⟨Z2840,Z7592,Z2840,Z2840⟩⟩,⟨⟨Z541,Z4492,Z541,Z541⟩,⟨(R u32 Z1424 32),Z5879,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2168,Z6991,Z2168,Z2168⟩,⟨(R Z3050 u115 115),Z7747,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z775,Z5028,Z775,Z775⟩,⟨(R u96 Z1604 96),(R (R Z6270 u52 52) u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u13 Z2308 13),Z7132,(R u13 Z2308 13),(R u13 Z2308 13)⟩,(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3564,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1138,Z5259,Z1138,Z1138⟩,⟨(R Z1865 u116 116),Z6584,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2484 112),(R (R Z7387 u52 52) u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z378,Z3828,Z378,Z378⟩,⟨(R Z1330 u10 10),Z5693,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u119 Z2020 119),(R (R Z6842 u52 52) u116 116),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2936 113),Z7613,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z591 u10 10),Z4734,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1466,(R (R Z6006 u52 52) u116 116),Z1466,Z1466⟩,⟨Z2214,(R (R Z7016 u52 52) u116 116),Z2214,Z2214⟩,⟨Z3115,Z7777,Z3115,Z3115⟩⟩,⟨⟨Z920,Z5071,Z920,Z920⟩,⟨(R u96 Z1644 96),(R (R Z6378 u52 52) u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2344 u77 77),Z7151,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3637,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u85 Z1188 85),Z5298,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1925,Z6624,Z1925,Z1925⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7532,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R u74 Z488 74),Z3866,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1360,Z5744,Z1360,Z1360⟩,⟨(R u112 Z2064 112),Z6891,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2983,Z7697,Z2983,Z2983⟩⟩,⟨⟨(R u13 Z633 13),Z4787,(R u13 Z633 13),(R u13 Z633 13)⟩,⟨(R u32 Z1521 32),Z6084,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2235,Z7060,Z2235,Z2235⟩,⟨(R Z3157 u117 117),Z7800,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z967,Z5137,Z967,Z967⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6422,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2378 112),Z7311,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3454,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1037 u116 116),Z5185,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1762,Z6524,Z1762,Z1762⟩,⟨(R u112 Z2432 112),Z7348,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3680,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1236 96),Z5464,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1960,(R (R Z6672 u52 52) u116 116),Z1960,Z1960⟩,⟨(R Z2782 u117 117),Z7579,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z518,Z4100,Z518,Z518⟩,⟨Z1403,Z5834,Z1403,Z1403⟩,⟨Z2133,Z6963,Z2133,Z2133⟩,⟨(R u51 Z3019 51),(R (R Z7721 u52 52) u116 116),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R u13 Z740 13),Z4926,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u32 Z1575 32),Z6166,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2275 112),Z7119,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3211,(R (R Z7834 u52 52) u116 116),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1122 85),Z5236,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1819,Z6569,Z1819,Z1819⟩,⟨(R u112 Z2472 112),(R (R Z7371 u52 52) u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3759,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1292,Z5597,Z1292,Z1292⟩,⟨Z1999,Z6768,Z1999,Z1999⟩,⟨(R Z2866 u52 52),Z7598,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z550,Z4572,Z550,Z550⟩,⟨(R u32 Z1431 32),Z5942,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2172 74),Z7001,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z3078 u52 52),(R (R Z7754 u52 52) u116 116),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5058,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1608 96),Z6282,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u13 Z2313 13),Z7137,(R u13 Z2313 13),(R u13 Z2313 13)⟩,(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨Z183,Z3589,Z183,Z183⟩,⟨Z1148,Z5263,Z1148,Z1148⟩,⟨Z1871,Z6592,Z1871,Z1871⟩,⟨(R u113 Z2509 113),Z7493,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z392,Z3832,Z392,Z392⟩,⟨Z1338,Z5704,Z1338,Z1338⟩,⟨Z2025,Z6853,Z2025,Z2025⟩,⟨Z2946,(R (R Z7618 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z600,Z4751,Z600,Z600⟩,⟨(R u13 Z1482 13),Z6022,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨Z2223,Z7021,Z2223,Z2223⟩,⟨Z3132,(R (R Z7782 u52 52) u116 116),Z3132,Z3132⟩⟩,⟨⟨Z928,Z5091,Z928,Z928⟩,⟨(R u96 Z1648 96),Z6392,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2349 48),Z7156,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3337⟩⟩,⟨⟨⟨Z247,Z3651,Z247,Z247⟩,⟨(R u119 Z1192 119),Z5306,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1932,Z6634,Z1932,Z1932⟩,⟨Z2750,Z7537,Z2750,Z2750⟩⟩,⟨⟨(R u74 Z495 74),Z3871,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1375,Z5752,Z1375,Z1375⟩,⟨(R u112 Z2071 112),(R (R Z6895 u52 52) u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2987,Z7702,Z2987,Z2987⟩⟩,⟨⟨(R u13 (R Z640 u9 9) 13),Z4839,(R u13 (R Z640 u9 9) 13),(R u13 (R Z640 u9 9) 13)⟩,⟨(R u32 Z1532 32),Z6098,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2239,Z7067,Z2239,Z2239⟩,⟨Z3165,(R (R Z7806 u52 52) u116 116),Z3165,Z3165⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5141,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1723,Z6432,Z1723,Z1723⟩,⟨(R u112 Z2388 112),Z7317,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3467,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1041 u116 116),Z5196,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u51 Z1773 51),Z6534,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2436 112),Z7353,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z308,Z3701,Z308,Z308⟩,⟨(R u96 Z1244 96),Z5499,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1969,Z6710,Z1969,Z1969⟩,⟨(R u119 Z2821 119),Z7583,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z529,Z4172,Z529,Z529⟩,⟨Z1407,Z5862,Z1407,Z1407⟩,⟨Z2138,Z6968,Z2138,Z2138⟩,⟨Z3032,Z7733,Z3032,Z3032⟩⟩,⟨⟨Z749,Z4943,Z749,Z749⟩,⟨(R u32 Z1580 32),Z6250,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2285 112),Z7123,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3236 u55 55),(R (R Z7841 u52 52) u116 116),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z148,Z3540,Z148,Z148⟩,⟨(R u85 Z1127 85),Z5251,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1844 u52 52),Z6574,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2476 112),(R (R Z7377 u52 52) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3763,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1301 u81 81),Z5652,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u119 Z2009 119),Z6799,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2892 u116 116),Z7603,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R Z559 u67 67),Z4676,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1445 96),Z5978,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2183,Z7006,Z2183,Z2183⟩,⟨Z3094,Z7766,Z3094,Z3094⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5062,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1631 32),Z6288,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2327,Z7142,Z2327,Z2327⟩,Z3317⟩⟩,⟨⟨⟨Z187,Z3616,Z187,Z187⟩,⟨(R u85 Z1175 85),Z5267,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6602,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2554 113),Z7498,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z405,Z3854,Z405,Z405⟩,⟨Z1342,Z5715,Z1342,Z1342⟩,⟨(R u48 Z2041 48),Z6868,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2965,Z7625,Z2965,Z2965⟩⟩,⟨⟨Z616,Z4763,Z616,Z616⟩,⟨Z1499,Z6060,Z1499,Z1499⟩,⟨Z2227,(R (R Z7026 u52 52) u116 116),Z2227,Z2227⟩,⟨Z3143,Z7788,Z3143,Z3143⟩⟩,⟨⟨(R Z934 u81 81),Z5100,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1652 96),Z6406,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2360 48),(R (R Z7161 u52 52) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3352⟩⟩,⟨⟨⟨Z263,Z3660,Z263,Z263⟩,⟨(R u32 Z1209 32),Z5355,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1943,Z6643,Z1943,Z1943⟩,⟨(R (R Z2759 u50 50) u53 53),Z7541,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z500 74),Z3875,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1385,Z5781,Z1385,Z1385⟩,⟨Z2083,Z6918,Z2083,Z2083⟩,⟨Z2991,(R (R Z7706 u52 52) u116 116),Z2991,Z2991⟩⟩,⟨⟨(R u13 Z679 13),Z4871,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u96 Z1546 96),Z6120,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2247 48),Z7088,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3180,Z7815,Z3180,Z3180⟩⟩,⟨⟨Z1010,Z5145,Z1010,Z1010⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6446,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2402 48),Z7323,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1017,Z5160,Z1017,Z1017⟩,⟨Z1752,Z6502,Z1752,Z1752⟩,⟨(R u48 Z2408 48),Z7329,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z287,Z3668,Z287,Z287⟩,⟨(R u32 Z1218 32),Z5389,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1953,(R (R Z6654 u52 52) u116 116),Z1953,Z1953⟩,⟨Z2775,Z7551,Z2775,Z2775⟩⟩,⟨⟨(R u74 Z507 74),Z3880,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1395,Z5807,Z1395,Z1395⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6946,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2997,(R (R Z7712 u52 52) u116 116),Z2997,Z2997⟩⟩,⟨⟨(R Z721 u77 77),Z4901,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1557 96),Z6142,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2255 48),Z7099,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3190,(R (R Z7821 u52 52) u116 116),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5213,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1787 u33 33),(R (R Z6548 u52 52) u116 116),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2461 48),Z7363,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z321,Z3710,Z321,Z321⟩,⟨(R (R Z1275 u9 9) u17 17),Z5508,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1974,Z6735,Z1974,Z1974⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z7589,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z534 u9 9),Z4352,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1412,Z5870,Z1412,Z1412⟩,⟨Z2164,Z6985,Z2164,Z2164⟩,⟨(R Z3046 u115 115),Z7740,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z772 u77 77),Z5007,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1601 96),Z6262,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u13 Z2304 13),Z7129,(R u13 Z2304 13),(R u13 Z2304 13)⟩,(R u119 Z3255 119)⟩⟩,⟨⟨⟨Z160,Z3559,Z160,Z160⟩,⟨Z1133,Z5256,Z1133,Z1133⟩,⟨Z1853,(R (R Z6579 u52 52) u116 116),Z1853,Z1853⟩,⟨(R u112 Z2481 112),(R (R Z7383 u52 52) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z372,Z3817,Z372,Z372⟩,⟨Z1307,Z5675,Z1307,Z1307⟩,⟨(R u119 Z2017 119),Z6830,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u113 Z2930 113),Z7610,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z565,Z4720,Z565,Z565⟩,⟨(R u96 Z1456 96),Z5998,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2205,Z7013,Z2205,Z2205⟩,⟨Z3105,Z7774,Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5068,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1640 32),Z6366,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2338,Z7147,Z2338,Z2338⟩,Z3325⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3632,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u85 Z1185 85),Z5284,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6618,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R Z2574 u116 116),Z7524,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3862,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u74 Z1350 74),Z5733,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2050 48),Z6885,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2978,Z7688,Z2978,Z2978⟩⟩,⟨⟨(R u13 Z627 13),Z4775,(R u13 Z627 13),(R u13 Z627 13)⟩,⟨(R u85 Z1510 85),Z6076,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2232,Z7057,Z2232,Z2232⟩,⟨(R Z3153 u117 117),Z7796,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u51 Z955 51),Z5122,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u96 Z1657 96),Z6415,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2375 112),Z7171,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3447,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1027,Z5178,Z1027,Z1027⟩,⟨Z1759,(R (R Z6512 u52 52) u116 116),Z1759,Z1759⟩,⟨(R u112 Z2429 112),Z7345,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z293,Z3675,Z293,Z293⟩,⟨(R u96 Z1229 96),Z5417,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1957,(R (R Z6666 u52 52) u116 116),Z1957,Z1957⟩,⟨Z2779,(R (R Z7556 u52 52) u116 116),Z2779,Z2779⟩⟩,⟨⟨(R u74 Z511 74),Z3885,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1400,Z5814,Z1400,Z1400⟩,⟨Z2125,Z6960,Z2125,Z2125⟩,⟨Z3005,Z7717,Z3005,Z3005⟩⟩,⟨⟨(R u13 Z737 13),Z4910,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u96 Z1561 96),Z6158,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2269 112),Z7104,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3207,Z7826,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3510,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1116 u21 21),Z5224,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6560,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2468 48),Z7368,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z334,Z3724,Z334,Z334⟩,⟨Z1281,Z5561,Z1281,Z1281⟩,⟨Z1981,Z6741,Z1981,Z1981⟩,⟨(R (R Z2861 u52 52) u55 55),Z7595,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨Z542,Z4496,Z542,Z542⟩,⟨(R u32 Z1425 32),Z5883,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2169 74),Z6992,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3051 u115 115),(R (R Z7748 u52 52) u116 116),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z777,Z5042,Z777,Z777⟩,⟨(R u96 Z1605 96),(R (R Z6272 u52 52) u116 116),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u13 Z2310 13),Z7134,(R u13 Z2310 13),(R u13 Z2310 13)⟩,(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3566,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1140,Z5260,Z1140,Z1140⟩,⟨Z1866,Z6589,Z1866,Z1866⟩,⟨(R u112 Z2485 112),Z7390,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z379,Z3829,Z379,Z379⟩,⟨(R Z1333 u10 10),Z5697,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2021,Z6848,Z2021,Z2021⟩,⟨(R u113 Z2937 113),Z7615,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u74 Z593 74),Z4735,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u13 Z1472 13),(R (R Z6008 u52 52) u116 116),(R u13 Z1472 13),(R u13 Z1472 13)⟩,⟨Z2217,Z7017,Z2217,Z2217⟩,⟨Z3121,Z7779,Z3121,Z3121⟩⟩,⟨⟨Z921,Z5072,Z921,Z921⟩,⟨(R u96 Z1645 96),(R (R Z6380 u52 52) u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2345 u77 77),(R (R Z7152 u52 52) u116 116),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3331⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z3639,(R u13 (R u1 Z205 1) 13),(R u13 (R u1 Z205 1) 13)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5303,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1929,Z6626,Z1929,Z1929⟩,⟨Z2734,(R (R Z7533 u52 52) u116 116),Z2734,Z2734⟩⟩,⟨⟨(R u74 Z489 74),Z3868,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1363,Z5745,Z1363,Z1363⟩,⟨(R u112 Z2065 112),Z6892,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2984,Z7698,Z2984,Z2984⟩⟩,⟨⟨(R u13 Z634 13),Z4803,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u32 Z1522 32),Z6090,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2236,Z7061,Z2236,Z2236⟩,⟨Z3158,Z7801,Z3158,Z3158⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5138,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6424,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2385 112),Z7312,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3455,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1038 u116 116),Z5186,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1763,Z6526,Z1763,Z1763⟩,⟨(R u112 Z2433 112),Z7350,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3684,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1238 96),Z5476,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1962,Z6680,Z1962,Z1962⟩,⟨(R Z2783 u117 117),Z7580,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z519,Z4104,Z519,Z519⟩,⟨Z1404,Z5849,Z1404,Z1404⟩,⟨Z2134,Z6964,Z2134,Z2134⟩,⟨Z3026,(R (R Z7722 u52 52) u116 116),Z3026,Z3026⟩⟩,⟨⟨Z741,Z4928,Z741,Z741⟩,⟨(R u32 Z1576 32),Z6238,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2279 112),Z7120,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3233 u55 55),(R (R Z7835 u52 52) u116 116),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨Z141,Z3533,Z141,Z141⟩,⟨(R u85 Z1124 85),Z5242,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1822,Z6570,Z1822,Z1822⟩,⟨(R u112 Z2473 112),Z7374,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3760,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1293,Z5603,Z1293,Z1293⟩,⟨(R Z2002 u55 55),Z6769,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2869 119),(R (R Z7599 u52 52) u116 116),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z551,Z4604,Z551,Z551⟩,⟨(R u32 Z1432 32),Z5951,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2177 74),Z7002,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3081,(R (R Z7756 u52 52) u116 116),Z3081,Z3081⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5059,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1627 32),Z6284,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u13 Z2314 13),Z7138,(R u13 Z2314 13),(R u13 Z2314 13)⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨Z184,Z3613,Z184,Z184⟩,⟨(R (R Z1170 u21 21) u55 55),Z5264,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1873,Z6594,Z1873,Z1873⟩,⟨(R u113 Z2518 113),Z7494,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z400,Z3842,Z400,Z400⟩,⟨(R u74 Z1339 74),Z5706,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2032 48),(R (R Z6857 u52 52) u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2958,(R (R Z7620 u52 52) u116 116),Z2958,Z2958⟩⟩,⟨⟨(R u74 Z605 74),Z4752,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u13 Z1485 13),Z6026,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨Z2224,(R (R Z7022 u52 52) u116 116),Z2224,Z2224⟩,⟨Z3134,(R (R Z7784 u52 52) u116 116),Z3134,Z3134⟩⟩,⟨⟨(R Z930 u81 81),Z5092,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1649 96),Z6394,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2350 48),Z7157,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3339⟩⟩,⟨⟨⟨Z249,Z3653,Z249,Z249⟩,⟨(R u119 Z1193 119),Z5309,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1934,Z6635,Z1934,Z1934⟩,⟨Z2754,Z7538,Z2754,Z2754⟩⟩,⟨⟨(R u74 Z497 74),Z3872,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1376,Z5758,Z1376,Z1376⟩,⟨(R u112 Z2073 112),Z6896,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2988,Z7703,Z2988,Z2988⟩⟩,⟨⟨(R u13 (R Z643 u9 9) 13),Z4848,(R u13 (R Z643 u9 9) 13),(R u13 (R Z643 u9 9) 13)⟩,⟨(R u32 Z1533 32),Z6100,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2240,Z7082,Z2240,Z2240⟩,⟨Z3167,(R (R Z7807 u52 52) u116 116),Z3167,Z3167⟩⟩,⟨⟨Z989,Z5142,Z989,Z989⟩,⟨(R (R Z1733 u33 33) u50 50),Z6440,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2389 112),Z7318,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3488,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1070 85),Z5202,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u51 Z1775 51),Z6538,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2437 112),Z7354,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z309,Z3703,Z309,Z309⟩,⟨(R u96 Z1245 96),Z5501,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1970,Z6713,Z1970,Z1970⟩,⟨(R u119 Z2822 119),Z7585,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z530,Z4212,Z530,Z530⟩,⟨Z1408,Z5864,Z1408,Z1408⟩,⟨Z2141,Z6969,Z2141,Z2141⟩,⟨Z3035,(R (R Z7735 u52 52) u116 116),Z3035,Z3035⟩⟩,⟨⟨Z767,Z4946,Z767,Z767⟩,⟨(R u32 Z1581 32),Z6252,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2286 112),Z7125,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u119 Z3248 119),(R (R Z7842 u52 52) u116 116),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z150,Z3551,Z150,Z150⟩,⟨(R u85 Z1128 85),Z5252,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1845,Z6575,Z1845,Z1845⟩,⟨(R u112 Z2477 112),Z7378,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z353,Z3764,Z353,Z353⟩,⟨(R Z1302 u81 81),Z5658,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2010,Z6807,Z2010,Z2010⟩,⟨(R u113 Z2921 113),Z7604,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z560 u67 67),Z4692,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1446 96),Z5986,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2189,Z7007,Z2189,Z2189⟩,⟨(R Z3099 u116 116),Z7769,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5064,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1632 32),Z6290,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2329,Z7143,Z2329,Z2329⟩,Z3318⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3617,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u85 Z1177 85),Z5272,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6604,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2555 113),Z7499,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3858,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u74 Z1343 74),Z5716,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2044 48),(R (R Z6869 u52 52) u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7626,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u13 Z620 13),Z4768,(R u13 Z620 13),(R u13 Z620 13)⟩,⟨(R u85 Z1501 85),Z6062,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2228,Z7028,Z2228,Z2228⟩,⟨Z3144,Z7789,Z3144,Z3144⟩⟩,⟨⟨Z936,Z5101,Z936,Z936⟩,⟨(R u96 Z1653 96),Z6408,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2361 48),(R (R Z7162 u52 52) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3372⟩⟩,⟨⟨⟨Z267,Z3661,Z267,Z267⟩,⟨(R u32 Z1210 32),Z5357,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1944,Z6644,Z1944,Z1944⟩,⟨Z2771,Z7543,Z2771,Z2771⟩⟩,⟨⟨(R u74 Z501 74),Z3876,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1388,Z5782,Z1388,Z1388⟩,⟨Z2084,Z6925,Z2084,Z2084⟩,⟨Z2993,Z7707,Z2993,Z2993⟩⟩,⟨⟨(R u13 Z680 13),Z4875,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u96 Z1547 96),Z6126,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2248 48),(R (R Z7089 u52 52) u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3181,Z7816,Z3181,Z3181⟩⟩,⟨⟨(R Z1013 u52 52),Z5146,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6494,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2403 48),Z7324,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3443,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,Z5164,Z1018,Z1018⟩,⟨Z1754,Z6504,Z1754,Z1754⟩,⟨(R u48 Z2410 48),Z7330,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z288,Z3670,Z288,Z288⟩,⟨(R u32 Z1219 32),Z5408,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1954,(R (R Z6656 u52 52) u116 116),Z1954,Z1954⟩,⟨Z2776,(R (R Z7552 u52 52) u116 116),Z2776,Z2776⟩⟩,⟨⟨(R u74 Z508 74),Z3881,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1396,Z5809,Z1396,Z1396⟩,⟨Z2110,Z6950,Z2110,Z2110⟩,⟨Z2998,Z7713,Z2998,Z2998⟩⟩,⟨⟨Z724,Z4903,Z724,Z724⟩,⟨(R u96 Z1558 96),(R (R Z6146 u52 52) u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2259 48),Z7100,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3192,(R (R Z7822 u52 52) u116 116),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3498,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5216,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1796,Z6550,Z1796,Z1796⟩,⟨(R u48 Z2462 48),(R (R Z7364 u52 52) u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z322,Z3715,Z322,Z322⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5527,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1975,Z6737,Z1975,Z1975⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7590,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z538 u9 9),Z4404,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1419 32),Z5871,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2166 74),(R (R Z6986 u52 52) u116 116),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3047 u115 115),Z7741,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z773 u77 77),Z5012,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1602 96),Z6264,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u13 Z2305 13),Z7130,(R u13 Z2305 13),(R u13 Z2305 13)⟩,Z3260⟩⟩,⟨⟨⟨Z161,Z3560,Z161,Z161⟩,⟨Z1134,Z5257,Z1134,Z1134⟩,⟨Z1857,(R (R Z6580 u52 52) u116 116),Z1857,Z1857⟩,⟨(R u112 Z2482 112),(R (R Z7385 u52 52) u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z375,Z3823,Z375,Z375⟩,⟨Z1309,Z5679,Z1309,Z1309⟩,⟨Z2018,Z6831,Z2018,Z2018⟩,⟨(R u113 Z2933 113),Z7611,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z588 u10 10),Z4732,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1457 96),Z6002,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2209,Z7014,Z2209,Z2209⟩,⟨Z3108,Z7775,Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5069,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1642 32),Z6370,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2342,Z7149,Z2342,Z2342⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3633,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1186 85),Z5287,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6620,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z7525 u52 52) u116 116),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨(R u65 Z452 65),Z3863,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u74 Z1353 74),Z5738,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2058 112),Z6888,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2979,Z7690,Z2979,Z2979⟩⟩,⟨⟨(R u13 Z628 13),Z4778,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R Z1515 u77 77),(R (R Z6078 u52 52) u116 116),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2233,Z7058,Z2233,Z2233⟩,⟨(R Z3155 u117 117),(R (R Z7797 u52 52) u116 116),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u51 Z956 51),Z5127,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u96 Z1658 96),Z6418,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2376 112),Z7172,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3449,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1029,Z5183,Z1029,Z1029⟩,⟨Z1760,Z6514,Z1760,Z1760⟩,⟨(R u112 Z2430 112),Z7346,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3677,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1232 96),Z5453,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1958,(R (R Z6668 u52 52) u116 116),Z1958,Z1958⟩,⟨Z2780,Z7564,Z2780,Z2780⟩⟩,⟨⟨Z512,Z3886,Z512,Z512⟩,⟨Z1401,Z5815,Z1401,Z1401⟩,⟨Z2130,Z6961,Z2130,Z2130⟩,⟨Z3006,(R (R Z7718 u52 52) u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u13 Z738 13),Z4916,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u32 Z1573 32),Z6160,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2273 112),Z7105,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3208,Z7831,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3512,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1119 u21 21),Z5226,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6564,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2469 48),Z7369,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z336,Z3756,Z336,Z336⟩,⟨Z1284,Z5583,Z1284,Z1284⟩,⟨Z1990,(R (R Z6742 u52 52) u116 116),Z1990,Z1990⟩,⟨(R Z2864 u55 55),Z7596,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z544,Z4512,Z544,Z544⟩,⟨(R u32 Z1426 32),Z5923,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2170,Z6994,Z2170,Z2170⟩,⟨Z3075,Z7752,Z3075,Z3075⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5053,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1606 96),Z6274,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u13 Z2311 13),Z7135,(R u13 Z2311 13),(R u13 Z2311 13)⟩,(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3572,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1141,Z5261,Z1141,Z1141⟩,⟨(R Z1869 u116 116),Z6590,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2487 112),Z7395,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z380,Z3830,Z380,Z380⟩,⟨(R u74 Z1336 74),Z5700,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u119 Z2022 119),Z6849,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2939 113),Z7616,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u74 Z595 74),Z4740,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u13 Z1476 13),Z6010,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨Z2218,Z7019,Z2218,Z2218⟩,⟨(R (R Z3130 u53 53) u57 57),Z7780,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z922,Z5077,Z922,Z922⟩,⟨(R u96 Z1646 96),Z6382,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2346 u77 77),Z7153,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3641,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5304,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1930,(R (R Z6630 u52 52) u116 116),Z1930,Z1930⟩,⟨Z2748,Z7534,Z2748,Z2748⟩⟩,⟨⟨(R u74 Z491 74),Z3869,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1372,Z5746,Z1372,Z1372⟩,⟨(R u112 Z2067 112),Z6893,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2985,(R (R Z7699 u52 52) u116 116),Z2985,Z2985⟩⟩,⟨⟨(R u13 Z638 13),Z4808,(R u13 Z638 13),(R u13 Z638 13)⟩,⟨(R u32 Z1523 32),Z6092,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2237,(R (R Z7062 u52 52) u116 116),Z2237,Z2237⟩,⟨Z3163,(R (R Z7803 u52 52) u116 116),Z3163,Z3163⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5139,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6426 u52 52) u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2386 112),Z7313,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3456,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1039 u116 116),Z5189,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1765,Z6528,Z1765,Z1765⟩,⟨(R u112 Z2434 112),Z7351,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3697,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1241 96),Z5478,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1967,Z6684,Z1967,Z1967⟩,⟨(R Z2784 u117 117),Z7581,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z521,Z4124,Z521,Z521⟩,⟨Z1405,Z5852,Z1405,Z1405⟩,⟨Z2135,(R (R Z6965 u52 52) u116 116),Z2135,Z2135⟩,⟨Z3029,Z7724,Z3029,Z3029⟩⟩,⟨⟨Z742,Z4932,Z742,Z742⟩,⟨(R u32 Z1578 32),Z6240,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2280 112),Z7121,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3234,(R (R Z7836 u52 52) u116 116),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z146,Z3534,Z146,Z146⟩,⟨(R u85 Z1125 85),Z5247,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1839 u52 52),Z6571,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 Z2474 112),Z7375,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3761,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1296,Z5624,Z1296,Z1296⟩,⟨Z2004,Z6770,Z2004,Z2004⟩,⟨(R u119 Z2870 119),Z7600,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z554,Z4620,Z554,Z554⟩,⟨(R u96 Z1440 96),Z5958,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2180 74),(R (R Z7003 u52 52) u116 116),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3082,(R (R Z7757 u52 52) u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5060,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1628 32),Z6286,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u13 Z2315 13),(R (R Z7139 u52 52) u116 116),(R u13 Z2315 13),(R u13 Z2315 13)⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨Z185,Z3614,Z185,Z185⟩,⟨(R Z1173 u55 55),Z5265,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6597,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R Z7495 u52 52) u116 116),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩⟩,⟨⟨Z403,Z3847,Z403,Z403⟩,⟨Z1340,Z5707,Z1340,Z1340⟩,⟨(R u48 Z2035 48),(R (R Z6863 u52 52) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2959,(R (R Z7621 u52 52) u116 116),Z2959,Z2959⟩⟩,⟨⟨(R u74 Z606 74),Z4757,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R Z1488 u21 21),Z6030,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2225,(R (R Z7024 u52 52) u116 116),Z2225,Z2225⟩,⟨Z3138,(R (R Z7785 u52 52) u116 116),Z3138,Z3138⟩⟩,⟨⟨(R Z932 u81 81),Z5093,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1650 96),Z6398,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2351 48),(R (R Z7158 u52 52) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3341⟩⟩,⟨⟨⟨Z261,Z3656,Z261,Z261⟩,⟨(R u119 Z1194 119),Z5312,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1937,Z6636,Z1937,Z1937⟩,⟨(R (R Z2756 u50 50) u53 53),Z7539,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z498 74),Z3873,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1380,Z5760,Z1380,Z1380⟩,⟨(R u112 Z2074 112),Z6898,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2989,Z7704,Z2989,Z2989⟩⟩,⟨⟨(R u13 (R Z644 u9 9) 13),Z4854,(R u13 (R Z644 u9 9) 13),(R u13 (R Z644 u9 9) 13)⟩,⟨(R u32 Z1534 32),Z6114,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2241,Z7086,Z2241,Z2241⟩,⟨Z3175,Z7809,Z3175,Z3175⟩⟩,⟨⟨Z990,Z5143,Z990,Z990⟩,⟨(R (R Z1734 u2 2) u33 33),Z6442,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2390 112),Z7321,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3491,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5203,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u51 Z1782 51),Z6542,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2456 48),Z7355,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z310,Z3704,Z310,Z310⟩,⟨(R u96 Z1247 96),Z5502,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1971,Z6718,Z1971,Z1971⟩,⟨(R u119 Z2823 119),Z7586,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z531,Z4232,Z531,Z531⟩,⟨Z1409,Z5865,Z1409,Z1409⟩,⟨Z2144,Z6970,Z2144,Z2144⟩,⟨Z3038,Z7736,Z3038,Z3038⟩⟩,⟨⟨Z768,Z4957,Z768,Z768⟩,⟨(R u32 Z1582 32),Z6254,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2287 112),Z7126,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u119 Z3251 119),Z7847,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨Z151,Z3553,Z151,Z151⟩,⟨(R u85 Z1129 85),Z5253,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1846,Z6576,Z1846,Z1846⟩,⟨(R u112 Z2478 112),Z7380,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z354,Z3813,Z354,Z354⟩,⟨(R Z1304 u81 81),Z5661,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2014,Z6809,Z2014,Z2014⟩,⟨(R u113 Z2924 113),Z7605,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z562 u67 67),Z4700,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1450 96),Z5990,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2202,Z7008,Z2202,Z2202⟩,⟨Z3101,(R (R Z7770 u52 52) u116 116),Z3101,Z3101⟩⟩,⟨⟨Z883,Z5065,Z883,Z883⟩,⟨(R u32 Z1633 32),Z6350,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2332,Z7144,Z2332,Z2332⟩,Z3319⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3618,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5277,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z6606 u52 52) u116 116),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2556 113),Z7500,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3859,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u74 Z1347 74),Z5720,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2045 48),(R (R Z6871 u52 52) u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7630,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u13 Z621 13),Z4769,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u85 Z1503 85),Z6066,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2229,Z7029,Z2229,Z2229⟩,⟨Z3147,Z7790,Z3147,Z3147⟩⟩,⟨⟨(R u51 Z945 51),Z5104,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u96 Z1654 96),Z6410,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2362 48),Z7164,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3375⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3663,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1212 32),Z5358,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1948,Z6646,Z1948,Z1948⟩,⟨Z2772,Z7545,Z2772,Z2772⟩⟩,⟨⟨(R u74 Z504 74),Z3877,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1389,Z5785,Z1389,Z1389⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6926 u52 52) u116 116),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2994,Z7709,Z2994,Z2994⟩⟩,⟨⟨(R Z697 u10 10),Z4878,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1548 96),Z6130,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2249 48),Z7096,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3182,Z7817,Z3182,Z3182⟩⟩,⟨⟨(R Z1014 u52 52),Z5147,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1749,Z6496,Z1749,Z1749⟩,⟨(R u48 Z2404 48),Z7325,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3445,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1021,Z5167,Z1021,Z1021⟩,⟨Z1755,Z6506,Z1755,Z1755⟩,⟨(R u48 Z2411 48),Z7331,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z289,Z3671,Z289,Z289⟩,⟨(R u32 Z1221 32),Z5410,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1955,(R (R Z6662 u52 52) u116 116),Z1955,Z1955⟩,⟨Z2777,(R (R Z7554 u52 52) u116 116),Z2777,Z2777⟩⟩,⟨⟨(R u74 Z509 74),Z3882,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1397,Z5811,Z1397,Z1397⟩,⟨Z2112,Z6952,Z2112,Z2112⟩,⟨Z2999,Z7715,Z2999,Z2999⟩⟩,⟨⟨(R u13 Z735 13),Z4904,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u96 Z1559 96),(R (R Z6148 u52 52) u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2260 48),(R (R Z7101 u52 52) u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3202,Z7824,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3500,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1095,Z5217,Z1095,Z1095⟩,⟨(R Z1812 u115 115),Z6552,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2465 48),Z7365,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z323,Z3716,Z323,Z323⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5537,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1976,Z6739,Z1976,Z1976⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R Z7591 u52 52) u116 116),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z539,Z4452,Z539,Z539⟩,⟨(R u32 Z1420 32),Z5872,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2167,Z6990,Z2167,Z2167⟩,⟨(R Z3049 u115 115),(R (R Z7742 u52 52) u116 116),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z774 u77 77),Z5024,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1603 96),Z6266,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2306,(R (R Z7131 u52 52) u116 116),Z2306,Z2306⟩,Z3264⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3561,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z1137,Z5258,Z1137,Z1137⟩,⟨Z1859,Z6582,Z1859,Z1859⟩,⟨(R u112 Z2483 112),(R (R Z7386 u52 52) u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z377,Z3827,Z377,Z377⟩,⟨Z1316,Z5692,Z1316,Z1316⟩,⟨(R u119 Z2019 119),(R (R Z6833 u52 52) u116 116),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2934 113),(R (R Z7612 u52 52) u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z590,Z4733,Z590,Z590⟩,⟨(R u96 Z1458 96),Z6004,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2212,Z7015,Z2212,Z2212⟩,⟨Z3109,(R (R Z7776 u52 52) u116 116),Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5070,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z6374,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2343 u77 77),Z7150,(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3327⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z3635,(R u13 (R u1 Z199 1) 13),(R u13 (R u1 Z199 1) 13)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5293,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1924,Z6622,Z1924,Z1924⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7531,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R u74 Z486 74),Z3864,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1355,Z5743,Z1355,Z1355⟩,⟨(R u112 Z2061 112),Z6890,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2982,(R (R Z7691 u52 52) u116 116),Z2982,Z2982⟩⟩,⟨⟨(R u13 Z632 13),Z4779,(R u13 Z632 13),(R u13 Z632 13)⟩,⟨(R u32 Z1520 32),(R (R Z6080 u52 52) u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2234,Z7059,Z2234,Z2234⟩,⟨(R Z3156 u117 117),Z7798,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z957 u17 17),Z5133,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6420,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2377 112),Z7307,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3452,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1036,Z5184,Z1036,Z1036⟩,⟨Z1761,Z6516,Z1761,Z1761⟩,⟨(R u112 Z2431 112),(R (R Z7347 u52 52) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3679,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1235 96),Z5459,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1959,(R (R Z6670 u52 52) u116 116),Z1959,Z1959⟩,⟨(R Z2781 u117 117),Z7578,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z517,Z3984,Z517,Z517⟩,⟨Z1402,Z5816,Z1402,Z1402⟩,⟨Z2131,Z6962,Z2131,Z2131⟩,⟨Z3009,(R (R Z7720 u52 52) u116 116),Z3009,Z3009⟩⟩,⟨⟨(R u13 Z739 13),Z4921,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u32 Z1574 32),Z6162,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2274 112),Z7106,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3210,Z7832,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3515,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1120 u21 21),Z5230,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z1818,Z6566,Z1818,Z1818⟩,⟨(R u48 Z2471 48),Z7370,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z346,Z3758,Z346,Z346⟩,⟨Z1287,Z5586,Z1287,Z1287⟩,⟨Z1992,Z6747,Z1992,Z1992⟩,⟨(R (R Z2865 u52 52) u55 55),Z7597,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z548,Z4536,Z548,Z548⟩,⟨(R u32 Z1430 32),(R (R Z5930 u52 52) u116 116),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2171 74),(R (R Z6995 u52 52) u116 116),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z3077 u52 52),Z7753,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5056,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1607 96),Z6276,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2312,Z7136,Z2312,Z2312⟩,(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨⟨Z180,Z3579,Z180,Z180⟩,⟨Z1147,Z5262,Z1147,Z1147⟩,⟨(R Z1870 u116 116),Z6591,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2508 113),Z7492,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z391,Z3831,Z391,Z391⟩,⟨Z1337,Z5701,Z1337,Z1337⟩,⟨(R u119 Z2023 119),(R (R Z6850 u52 52) u116 116),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2942,Z7617,Z2942,Z2942⟩⟩,⟨⟨Z599,Z4746,Z599,Z599⟩,⟨(R u13 Z1478 13),Z6020,(R u13 Z1478 13),(R u13 Z1478 13)⟩,⟨Z2219,Z7020,Z2219,Z2219⟩,⟨(R (R Z3131 u53 53) u57 57),Z7781,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z927,Z5083,Z927,Z927⟩,⟨(R u96 Z1647 96),Z6390,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2347 u77 77),Z7155,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3335⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),Z3644,(R u13 (R u1 Z212 1) 13),(R u13 (R u1 Z212 1) 13)⟩,⟨Z1191,Z5305,Z1191,Z1191⟩,⟨Z1931,(R (R Z6632 u52 52) u116 116),Z1931,Z1931⟩,⟨Z2749,Z7536,Z2749,Z2749⟩⟩,⟨⟨(R u74 Z492 74),Z3870,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1374,Z5749,Z1374,Z1374⟩,⟨(R u112 Z2070 112),Z6894,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2986,Z7700,Z2986,Z2986⟩⟩,⟨⟨(R u13 (R Z639 u9 9) 13),Z4821,(R u13 (R Z639 u9 9) 13),(R u13 (R Z639 u9 9) 13)⟩,⟨(R u32 Z1531 32),Z6094,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2238,Z7066,Z2238,Z2238⟩,⟨Z3164,(R (R Z7805 u52 52) u116 116),Z3164,Z3164⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5140,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1712,(R (R Z6428 u52 52) u116 116),Z1712,Z1712⟩,⟨(R u112 Z2387 112),(R (R Z7314 u52 52) u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3465,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1040 u116 116),Z5192,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u51 Z1771 51),Z6530,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2435 112),Z7352,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z300,Z3699,Z300,Z300⟩,⟨(R u96 Z1242 96),Z5480,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1968,Z6688,Z1968,Z1968⟩,⟨(R Z2785 u117 117),(R (R Z7582 u52 52) u116 116),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z522,Z4148,Z522,Z522⟩,⟨Z1406,Z5859,Z1406,Z1406⟩,⟨Z2136,Z6966,Z2136,Z2136⟩,⟨Z3031,Z7726,Z3031,Z3031⟩⟩,⟨⟨Z743,Z4940,Z743,Z743⟩,⟨(R u32 Z1579 32),Z6244,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2281 112),(R (R Z7122 u52 52) u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3235 u55 55),(R (R Z7840 u52 52) u116 116),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z147,Z3536,Z147,Z147⟩,⟨(R u85 Z1126 85),Z5249,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1841 u52 52),Z6573,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u112 Z2475 112),Z7376,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3762,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1299,Z5649,Z1299,Z1299⟩,⟨(R u119 Z2006 119),(R (R Z6773 u52 52) u116 116),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2876 119),Z7602,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z557,Z4632,Z557,Z557⟩,⟨(R u96 Z1444 96),Z5974,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2182 74),Z7004,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3088,(R (R Z7758 u52 52) u116 116),Z3088,Z3088⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5061,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1629 32),Z6287,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2326,Z7140,Z2326,Z2326⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨Z186,Z3615,Z186,Z186⟩,⟨(R (R Z1174 u21 21) u55 55),Z5266,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R Z1893 u33 33),Z6598,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2553 113),Z7496,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z404,Z3848,Z404,Z404⟩,⟨(R u74 Z1341 74),Z5712,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2039 48),Z6864,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2962,(R (R Z7622 u52 52) u116 116),Z2962,Z2962⟩⟩,⟨⟨(R u74 Z607 74),Z4758,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u85 Z1497 85),Z6050,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2226,(R (R Z7025 u52 52) u116 116),Z2226,Z2226⟩,⟨Z3141,(R (R Z7786 u52 52) u116 116),Z3141,Z3141⟩⟩,⟨⟨(R Z933 u81 81),Z5097,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1651 96),Z6400,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2352 48),(R (R Z7160 u52 52) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3351⟩⟩,⟨⟨⟨Z262,Z3658,Z262,Z262⟩,⟨(R u32 Z1203 32),Z5353,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1941,Z6642,Z1941,Z1941⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7540 u52 52) u116 116),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z499 74),Z3874,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1381,Z5774,Z1381,Z1381⟩,⟨(R u112 Z2076 112),Z6899,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2990,Z7705,Z2990,Z2990⟩⟩,⟨⟨Z671,Z4859,Z671,Z671⟩,⟨(R u32 Z1535 32),Z6118,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2243 48),Z7087,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3179,Z7811,Z3179,Z3179⟩⟩,⟨⟨Z992,Z5144,Z992,Z992⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6444,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2401,Z7322,Z2401,Z2401⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3493,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5210,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u51 Z1784 51),(R (R Z6546 u52 52) u116 116),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u48 Z2457 48),(R (R Z7356 u52 52) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z318,Z3706,Z318,Z318⟩,⟨Z1254,Z5505,Z1254,Z1254⟩,⟨Z1972,Z6723,Z1972,Z1972⟩,⟨(R u119 Z2833 119),Z7587,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z532,Z4236,Z532,Z532⟩,⟨Z1410,Z5866,Z1410,Z1410⟩,⟨(R Z2159 u10 10),Z6983,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3041,Z7738,Z3041,Z3041⟩⟩,⟨⟨Z770,Z4992,Z770,Z770⟩,⟨(R u96 Z1599 96),Z6256,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2295,Z7127,Z2295,Z2295⟩,(R u119 Z3252 119)⟩⟩,⟨⟨⟨Z158,Z3555,Z158,Z158⟩,⟨(R u85 Z1130 85),Z5254,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1848,(R (R Z6577 u52 52) u116 116),Z1848,Z1848⟩,⟨(R u112 Z2479 112),Z7381,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z359,Z3814,Z359,Z359⟩,⟨(R Z1305 u81 81),Z5662,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u119 Z2015 119),(R (R Z6812 u52 52) u116 116),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u113 Z2927 113),(R (R Z7606 u52 52) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z563 u67 67),Z4704,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1451 96),Z5992,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2203,Z7009,Z2203,Z2203⟩,⟨(R Z3103 u116 116),Z7771,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z894,Z5066,Z894,Z894⟩,⟨(R u32 Z1636 32),Z6352,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2333,Z7145,Z2333,Z2333⟩,Z3321⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3619,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u119 Z1181 119),Z5279,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1899,(R (R Z6608 u52 52) u116 116),Z1899,Z1899⟩,⟨(R u113 Z2557 113),(R (R Z7516 u52 52) u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3860,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1348,Z5723,Z1348,Z1348⟩,⟨(R u48 Z2047 48),(R (R Z6872 u52 52) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7631,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u13 Z622 13),Z4772,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨Z1505,Z6070,Z1505,Z1505⟩,⟨Z2230,Z7034,Z2230,Z2230⟩,⟨Z3150,Z7794,Z3150,Z3150⟩⟩,⟨⟨(R u51 Z946 51),Z5110,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u96 Z1655 96),Z6413,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2363 48),Z7165,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3378⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3665,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1215 32),Z5362,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1950,Z6648,Z1950,Z1950⟩,⟨Z2773,(R (R Z7546 u52 52) u116 116),Z2773,Z2773⟩⟩,⟨⟨(R u74 Z505 74),Z3878,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1390,Z5788,Z1390,Z1390⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6929,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2995,Z7710,Z2995,Z2995⟩⟩,⟨⟨(R u74 Z714 74),Z4889,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1549 96),Z6134,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2253 48),Z7097,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3184,(R (R Z7818 u52 52) u116 116),Z3184,Z3184⟩⟩,⟨⟨(R Z1015 u52 52),Z5148,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1750,Z6498,Z1750,Z1750⟩,⟨(R u48 Z2405 48),(R (R Z7326 u52 52) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3436⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35578 ok35578)
