import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s16951 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9372062982216054931510) (lf 57349) (lf 57349)) (node (lf 1107989974287311014) (lf 134153707094086) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 14966972575) (lf 3359103)) (node (node (lf 43432789794827) (lf 91270269943830) (lf 43432789794827) (lf 43432789794827)) (lf 9371806279240076607646) (lf 66528305913909) (lf 9297915701458217795608)) (node (node (lf 1279072875734892573) (lf 76974940848136) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 114912858267791) (lf 115457138711701987074490430) (lf 7379454319987958022172)) (node (node (lf 11879686309) (lf 11006148630) (lf 11879686309) (lf 11879686309)) (lf 1777753) (lf 3309875) (lf 7600896320263237877800))) (node (node (node (lf 1155205) (lf 9372026969911710318676) (lf 1155205) (lf 1155205)) (node (lf 12416622745) (lf 137455463252086) (lf 12416622745) (lf 12416622745)) (lf 1712289) (lf 1117012567442522202)) (node (node (lf 26939175854089) (lf 141298384650278) (lf 26939175854089) (lf 26939175854089)) (lf 2105521) (lf 1684415537923153974) (lf 9297942723055982067736)) (node (node (lf 270367) (lf 111059801817096) (lf 270367) (lf 270367)) (lf 5436448841) (lf 2105599) (lf 6346436652957855711262)) (node (node (lf 131403519221927) (lf 91270471270436) (lf 131403519221927) (lf 131403519221927)) (lf 1794139) (lf 3342663) (lf 9372062974519473537064))) (node (node (node (lf 40133315338245) (lf 747686058225090572) (lf 40133315338245) (lf 40133315338245)) (lf 4094124085) (lf 16107798700) (lf 6420169582758764707864)) (node (node (lf 12147990661) (lf 115459526115378) (lf 12147990661) (lf 12147990661)) (lf 14027399367) (lf 16712130777) (lf 7379535382582227583000)) (node (node (lf 94569275629700) (lf 9395650572) (lf 94569275629700) (lf 94569275629700)) (lf 1522266157712302098) (lf 3514795) (lf 7379535385880762466334)) (node (node (lf 11879686289) (lf 137449960325156) (lf 11879686289) (lf 11879686289)) (lf 1810525) (lf 3318163) (lf 9371873826633658515502))) (node (node (node (lf 42332338626565) (lf 1157516373229092878) (lf 42332338626565) (lf 42332338626565)) (lf 16980091037) (lf 1657395039200477232) (lf 8855148807692109463576)) (node (node (lf 84023517546408279781031942) (lf 1157540566243360838) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 119860593516738) (lf 1144052860663513274) (lf 9298086838244058185752)) (node (node (lf 97318121824393) (lf 90169483231246) (lf 97318121824393) (lf 97318121824393)) (lf 52232641470487) (lf 3440925) (lf 6715425583125804515368)) (node (node (lf 12685058213) (lf 137450094542886) (lf 12685058213) (lf 12685058213)) (lf 14832738461) (lf 3252619) (lf 8043681236124437119030)))) (node (node (node (node (lf 155655) (lf 8043681238323460374586) (lf 155655) (lf 155655)) (node (lf 135252682399910) (lf 130855440597066) (lf 135252682399910) (lf 135252682399910)) (lf 1827033) (lf 878294296514854936)) (node (node (lf 81605370723245044522893318) (lf 108862456250390) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 1564861) (lf 136905641074869) (lf 7600833261072361553944)) (node (node (lf 1810589) (lf 6124958618387998687240) (lf 1810589) (lf 1810589)) (lf 131406606491851) (lf 140204578693311) (lf 9297915703657241051164)) (node (node (lf 1417381) (lf 891803990382395414) (lf 1417381) (lf 1417381)) (lf 8120901717) (lf 3359035) (lf 7527172394363048755240))) (node (node (node (lf 1543577607) (lf 9372026973210245202010) (lf 1543577607) (lf 1543577607)) (lf 16711622809) (lf 958501) (lf 7895891089861657165840)) (node (node (lf 97316510998665) (lf 909818394999078950) (lf 97316510998665) (lf 97316510998665)) (lf 1663171) (lf 140204444672183) (lf 7600869289869380583448)) (node (node (lf 1319071) (lf 135249057988616) (lf 1319071) (lf 1319071)) (lf 14027448521) (lf 3195139) (lf 6862945487022662680606)) (node (node (lf 12819226767) (lf 9076545771971115532324) (lf 12819226767) (lf 12819226767)) (lf 14832853203) (lf 3293515) (lf 7896107278036934131756))) (node (node (node (lf 79791760605869319544422404) (lf 17248124940) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 4094074925) (lf 69826438094895) (lf 7895909108658213191704)) (node (node (lf 98966516727940) (lf 13288874054) (lf 98966516727940) (lf 98966516727940)) (lf 14564270217) (lf 9445854497302812229816) (lf 7822320290746845429784)) (node (node (lf 1324083581899038726) (lf 108861046964236) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 1089988771796639938) (lf 3211535) (lf 8043681222930297585694)) (node (node (lf 32439284441139) (lf 9002956954059747770404) (lf 32439284441139) (lf 32439284441139)) (lf 6241820749) (lf 3490145) (lf 7379517383576880857140))) (node (node (node (lf 774704907479523460) (lf 17248141326) (lf 774704907479523460) (lf 774704907479523460)) (lf 8523341883) (lf 16577896691) (lf 6346436649659320827928)) (node (node (lf 12416393353) (lf 1157562556476244038) (lf 12416393353) (lf 12416393353)) (lf 14832738507) (lf 2072701) (lf 9150548914451132366872)) (node (node (lf 11342766217) (lf 909805195020877838) (lf 11342766217) (lf 11342766217)) (lf 65427317907479) (lf 3490079) (lf 7896017203845363302440)) (node (node (lf 1499191) (lf 14093533234) (lf 1499191) (lf 1499191)) (lf 8523604059) (lf 3375481) (lf 8043708257722201391158)))) (node (node (node (node (lf 1589380) (lf 9372026963314640552008) (lf 1589380) (lf 1589380)) (node (lf 8120639541) (lf 130855977467986) (lf 8120639541) (lf 8120639541)) (lf 1810649) (lf 900827138058944536)) (node (node (lf 95668115996815) (lf 141301337702422) (lf 95668115996815) (lf 95668115996815)) (lf 2105535) (lf 1117027414004367540) (lf 6862972505321892069400)) (node (node (lf 1302559) (lf 9126985736) (lf 1302559) (lf 1302559)) (lf 122609439662223) (lf 9445881521099733975230) (lf 7527091322972686172188)) (node (node (lf 11879686285) (lf 13556596758) (lf 11879686285) (lf 11879686285)) (lf 16711885015) (lf 3408193) (lf 8043681228427855724584))) (node (node (node (lf 2617368583) (lf 88519813021704) (lf 2617368583) (lf 2617368583)) (lf 1548475) (lf 16644964552) (lf 7895918111459421437968)) (node (node (lf 7674638256168252850312) (lf 1157555957258895398) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1468220762355195910) (lf 1117028513516011702) (lf 7527091320773662916632)) (node (node (lf 1351717) (lf 9395421196) (lf 1351717) (lf 1351717)) (lf 16174948557) (lf 3260675) (lf 7895963155152276619294)) (node (node (lf 131404458746023) (lf 1107975676205875236) (lf 131404458746023) (lf 131404458746023)) (lf 14967070931) (lf 3227987) (lf 7527172397661583638574))) (node (node (node (lf 900812294652502148) (lf 1157540562351046668) (lf 900812294652502148) (lf 900812294652502148)) (lf 8389107741) (lf 132507191861423) (lf 6641539518842936737816)) (node (node (lf 116560313417860) (lf 14093918290) (lf 116560313417860) (lf 116560313417860)) (lf 1486237360290627659) (lf 68727731871803) (lf 9150485864056349065240)) (node (node (lf 11678318759) (lf 134149814779916) (lf 11678318759) (lf 11678318759)) (lf 1531274456747122770) (lf 3227927) (lf 9372080983420424912926)) (node (node (lf 1378133375302656018) (lf 11140481062) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 14832853205) (lf 3260783) (lf 8043681235024925491252))) (node (node (node (lf 918828892453707908) (lf 1071945231530573838) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819325103) (lf 16577880275) (lf 6862945483724127797272)) (node (node (lf 14698143901) (lf 1157555960211685458) (lf 14698143901) (lf 14698143901)) (lf 1695823) (lf 16980549821) (lf 9372080980121890029592)) (node (node (lf 6789194545579406164104) (lf 111060204470286) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 122609976631495) (lf 3309863) (lf 7379517376979811090472)) (node (node (lf 30239992635415) (lf 16778215474) (lf 30239992635415) (lf 30239992635415)) (lf 14967070935) (lf 3506553) (lf 9371900852629469298742)))) (node (node (node (node (lf 2483134469) (lf 9371909873022863589454) (lf 2483134469) (lf 2483134469)) (node (lf 12416639145) (lf 134156391448686) (lf 12416639145) (lf 12416639145)) (lf 1777873) (lf 927848736091652124)) (node (node (lf 113261375897743) (lf 11007172644) (lf 113261375897743) (lf 113261375897743)) (lf 2105533) (lf 69827109511255) (lf 7822203197156533583896)) (node (node (lf 10551960982613844549646) (lf 7453223270889304653832) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 8781587041621250719886) (lf 1056895) (lf 7896107269240841109532)) (node (node (lf 11142328850567662002190) (lf 16509747222) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 14564368537) (lf 3211591) (lf 9150512894450206359592))) (node (node (node (lf 4765048839) (lf 1157533965012746248) (lf 4765048839) (lf 4765048839)) (lf 16845889723) (lf 16174915757) (lf 9371765723749927010320)) (node (node (lf 5570453523) (lf 1318962) (lf 5570453523) (lf 5570453523)) (lf 117661167575234) (lf 113643749955258445950812216) (lf 8043600154838469885976)) (node (node (lf 3557072901) (lf 9002749775282748817420) (lf 3557072901) (lf 3557072901)) (lf 50033618231379) (lf 3350935) (lf 7379481342685233922078)) (node (node (lf 11879702701) (lf 115459727441956) (lf 11879702701) (lf 11879702701)) (lf 14698569931) (lf 3391829) (lf 8043681231726390607918))) (node (node (node (lf 1155085) (lf 1157560353560641548) (lf 1155085) (lf 1155085)) (lf 16980091067) (lf 131957436039342) (lf 7600770210677578252312)) (node (node (lf 47832447049751) (lf 16510099574) (lf 47832447049751) (lf 47832447049751)) (lf 1486237360290619402) (lf 140204713140443) (lf 7822347312344609701912)) (node (node (lf 22542605918217) (lf 738668406630432782) (lf 22542605918217) (lf 22542605918217)) (lf 16443482325) (lf 3424537) (lf 6715398561528040243240)) (node (node (lf 64324987412517) (lf 115459861659686) (lf 64324987412517) (lf 64324987412517)) (lf 14832804045) (lf 3375473) (lf 8043618185729653817398))) (node (node (node (lf 25840603766799) (lf 1157560353694859278) (lf 25840603766799) (lf 25840603766799)) (lf 12819292319) (lf 8389599349) (lf 7895963151853741735960)) (node (node (lf 14631256220) (lf 1157560360137310318) (lf 14631256220) (lf 14631256220)) (lf 61028197556239) (lf 69827243728959) (lf 6346436651858344083484)) (node (node (lf 1523884) (lf 135249460641806) (lf 1523884) (lf 1523884)) (lf 1108007568621101266) (lf 3457325) (lf 8043600163634562908200)) (node (node (lf 65424633159703) (lf 1108019656671526962) (lf 65424633159703) (lf 65424633159703)) (lf 14967038159) (lf 3309947) (lf 9298140897932261146678))))) (node (node (node (node (node (lf 90117) (lf 9372080996614564446262) (lf 90117) (lf 90117)) (node (lf 135252682408119) (lf 135253218738246) (lf 135252682408119) (lf 135252682408119)) (lf 17114587295) (lf 3383707)) (node (node (lf 43433863536651) (lf 141298384551958) (lf 43433863536651) (lf 43433863536651)) (lf 499769) (lf 7852433461) (lf 9371702677753190219800)) (node (node (lf 10478164998020239958028) (lf 7305541231908302716936) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 122609439695047) (lf 140204578889967) (lf 7600815248872875294748)) (node (node (lf 11879686285) (lf 1107975676205760534) (lf 11879686285) (lf 11879686285)) (lf 5973401685) (lf 3326259) (lf 7822257249148155150376))) (node (node (node (lf 11074117765) (lf 9372081013107238862932) (lf 11074117765) (lf 11074117765)) (node (lf 16711622837) (lf 9003083075740035301450) (lf 16711622837) (lf 16711622837)) (lf 9445732885817342951584) (lf 1135026965952036954)) (node (node (lf 44531361898505) (lf 11141390374) (lf 44531361898505) (lf 44531361898505)) (lf 2105505) (lf 1684412239320891446) (lf 9371729699350954491928)) (node (node (lf 270365) (lf 115457848393736) (lf 270365) (lf 270365)) (lf 7583965257) (lf 2105597) (lf 6420223629252828135454)) (node (node (lf 12819226791) (lf 7305658340891777351716) (lf 12819226791) (lf 12819226791)) (lf 67626072694859) (lf 3424585) (lf 9372080988917983051816))) (node (node (node (lf 22541666230281) (lf 1157516373094875148) (lf 22541666230281) (lf 22541666230281)) (lf 4094124077) (lf 16913105068) (lf 6715317487938654404632)) (node (node (lf 14295474309) (lf 141303216980018) (lf 14295474309) (lf 14295474309)) (lf 14564270279) (lf 16712130745) (lf 7600896311467144855576)) (node (node (lf 98967322140804) (lf 909804095509250060) (lf 98967322140804) (lf 98967322140804)) (lf 1522266157846519826) (lf 3383707) (lf 7600959365160463040542)) (node (node (lf 16174686381) (lf 7748542328248197529636) (lf 16174686381) (lf 16174686381)) (lf 6241869909) (lf 3375457) (lf 8855419035764380090414))) (node (node (node (lf 42333143932933) (lf 88520215904270) (lf 42333143932933) (lf 42333143932933)) (lf 1564735) (lf 1974511) (lf 9150296712871999160344)) (node (node (lf 1253401) (lf 1157555959406379078) (lf 1253401) (lf 1253401)) (lf 1679437) (lf 1144052860663316666) (lf 9371873814539030609944)) (node (node (lf 11879653543) (lf 91268994875406) (lf 11879653543) (lf 11879653543)) (lf 65426781003847) (lf 3473693) (lf 7379508369780556333096)) (node (node (lf 16443220149) (lf 8781596026274342125606) (lf 16443220149) (lf 16443220149)) (lf 1826911) (lf 3277175) (lf 9150485880549023481910)))) (node (node (node (node (lf 155659) (lf 9150485882748046737466) (lf 155659) (lf 155659)) (node (lf 1515577) (lf 134153975529546) (lf 1515577) (lf 1515577)) (lf 1827025) (lf 878297595049787416)) (node (node (lf 96217938927759) (lf 141300532297750) (lf 96217938927759) (lf 96217938927759)) (lf 1564857) (lf 139104664330421) (lf 7895981166252251250712)) (node (node (lf 12684861581) (lf 78074452492296) (lf 12684861581) (lf 12684861581)) (lf 122609439694991) (lf 140204310388959) (lf 7379472334386467536924)) (node (node (lf 12684992653) (lf 409622) (lf 12684992653) (lf 12684992653)) (lf 8120901657) (lf 3506491) (lf 7600959370658021179432))) (node (node (node (lf 2617319431) (lf 9372063014101892137072) (lf 2617319431) (lf 2617319431)) (lf 1531963) (lf 16712081609) (lf 6715317483540607893520)) (node (node (lf 114908697043081) (lf 1157536166049300518) (lf 114908697043081) (lf 114908697043081)) (lf 1728707) (lf 136905775308983) (lf 7896017195049270280216)) (node (node (lf 1319069) (lf 137448081276936) (lf 1319069) (lf 1319069)) (lf 16174948559) (lf 3219847) (lf 7379454321087469649950)) (node (node (lf 16040583343) (lf 11006263332) (lf 16040583343) (lf 16040583343)) (lf 138003542139083) (lf 3342667) (lf 9150485875051465343020))) (node (node (node (lf 110512261111941) (lf 891801246301208588) (lf 110512261111941) (lf 110512261111941)) (lf 4094074909) (lf 1648386740367253550) (lf 6198817661073102192664)) (node (node (lf 116558702772356) (lf 13557309514) (lf 116558702772356) (lf 116558702772356)) (lf 972891882211819656) (lf 2056315) (lf 7896107267041817853976)) (node (node (lf 1324087979945549830) (lf 111060070252556) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 1089990970819895490) (lf 3244303) (lf 9150485867354883948574)) (node (node (lf 11289668611578937106450) (lf 9076743930354720194596) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 8389369941) (lf 3514795) (lf 9371765743541136310324))) (node (node (node (lf 918820095555379332) (lf 891801246435426318) (lf 918820095555379332) (lf 918820095555379332)) (lf 8523341879) (lf 16846332147) (lf 6420223625954293252120)) (node (node (lf 14564139161) (lf 1157555959674814538) (lf 14564139161) (lf 14564139161)) (lf 13758980237) (lf 114852675792889672658288700) (lf 9371909843336049639448)) (node (node (lf 11879653541) (lf 1071934784022134798) (lf 11879653541) (lf 11879653541)) (lf 65426780905495) (lf 3211559) (lf 8043591156435308150824)) (node (node (lf 31339772796951) (lf 15972810802) (lf 31339772796951) (lf 31339772796951)) (lf 6376087583) (lf 3408249) (lf 8855364996966898057270)))) (node (node (node (node (lf 1089541) (lf 9372062992111659581512) (lf 1089541) (lf 1089541)) (node (lf 8120639529) (lf 134154512400466) (lf 8120639529) (lf 8120639529)) (lf 1810641) (lf 927848735823216664)) (node (node (lf 113260302041231) (lf 141303216979990) (lf 113260302041231) (lf 113260302041231)) (lf 1548473) (lf 1135041812513849524) (lf 7379481339386699038744)) (node (node (lf 34636696838159) (lf 891787497707847688) (lf 34636696838159) (lf 34636696838159)) (lf 131405532684431) (lf 9445881521099197104318) (lf 7896026204447548293148)) (node (node (lf 12684992653) (lf 14093533206) (lf 12684992653) (lf 12684992653)) (lf 14564384921) (lf 3440961) (lf 9150485872852442087464))) (node (node (node (lf 4764852231) (lf 141296371154952) (lf 4764852231) (lf 4764852231)) (lf 16845873339) (lf 16644964520) (lf 9371729694952907980816)) (node (node (lf 7674638256168252833928) (lf 1157559255793827878) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1468220762757849094) (lf 1144050661371592886) (lf 7600878297068635340824)) (node (node (lf 3557105701) (lf 738667308058443788) (lf 3557105701) (lf 3557105701)) (lf 14027432081) (lf 3293443) (lf 8043537107742221467678)) (node (node (lf 8781505959783715618958) (lf 1125990074983792676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 138003676356811) (lf 3277139) (lf 7600959373956556062766))) (node (node (node (lf 1006739467) (lf 1071945231396356108) (lf 1006739467) (lf 1006739467)) (lf 12685107381) (lf 140203773255855) (lf 6715326495137909162008)) (node (node (lf 30238650343447) (lf 15973228654) (lf 30238650343447) (lf 30238650343447)) (lf 12175256455500821782538) (lf 69827243499579) (lf 9298059816646293913624)) (node (node (lf 12215189671) (lf 135249326424076) (lf 12215189671) (lf 12215189671)) (lf 1531287651155116117) (lf 3277079) (lf 7379472340983537303592)) (node (node (lf 1378133375436873746) (lf 1071947978161668134) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 14832853197) (lf 3285391) (lf 9372026952319524274228))) (node (node (node (lf 1171471) (lf 1157555955648282638) (lf 1171471) (lf 1171471)) (lf 12819325087) (lf 16846315731) (lf 7379454317788934766616)) (node (node (lf 14698373277) (lf 1108000967859552338) (lf 14698373277) (lf 14698373277)) (lf 44535523139655) (lf 9445872513900345000124) (lf 6198817663272125448220)) (node (node (lf 12550791341) (lf 115458251046926) (lf 12550791341) (lf 12550791341)) (lf 135804116164807) (lf 3326247) (lf 7600878305864728363048)) (node (node (lf 65424633258023) (lf 909835981346619442) (lf 65424633258023) (lf 65424633258023)) (lf 14967070927) (lf 3187075) (lf 8855401025763917086774)))) (node (node (node (node (lf 9463472261) (lf 9372026966613175435342) (lf 9463472261) (lf 9463472261)) (node (lf 12416639129) (lf 137454926381166) (lf 12416639129) (lf 12416639129)) (lf 2105561) (lf 981891931620196380)) (node (node (lf 1187857) (lf 17248321572) (lf 1187857) (lf 1187857)) (lf 1515681) (lf 69827109511223) (lf 7895990173451506008088)) (node (node (lf 12819095695) (lf 91268592222216) (lf 12819095695) (lf 12819095695)) (lf 8781650092566125297806) (lf 1056893) (lf 9150485866255372320796)) (node (node (lf 11879702695) (lf 16778215446) (lf 11879702695) (lf 11879702695)) (lf 16711885001) (lf 3227975) (lf 7896161319033439420456))) (node (node (node (lf 1122313) (lf 1157559253780561928) (lf 1122313) (lf 1122313)) (lf 16845889723) (lf 16980222125) (lf 9372026932528314974224)) (node (node (lf 12147990681) (lf 108862456250418) (lf 12147990681) (lf 12147990681)) (lf 117661570228418) (lf 13872528070710259286072) (lf 9150404799263056248856)) (node (node (lf 99517413531813) (lf 9076536751577721241612) (lf 99517413531813) (lf 99517413531813)) (lf 50033618214931) (lf 3416479) (lf 7379508364282998194206)) (node (node (lf 11879702697) (lf 130852890460196) (lf 11879702697) (lf 11879702697)) (lf 16846119123) (lf 3424597) (lf 9150485876150976970798))) (node (node (node (lf 15944059559947) (lf 88520215674894) (lf 15944059559947) (lf 15944059559947)) (lf 12685058221) (lf 139654017433774) (lf 7822131139562495524888)) (node (node (lf 84022336846697872777953286) (lf 16778535034) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 120410416455883) (lf 139105067229371) (lf 7896134288639582126104)) (node (node (lf 97318121824421) (lf 747675606019391502) (lf 97318121824421) (lf 97318121824421)) (lf 1098999269854716114) (lf 3490073) (lf 7379481348182792060968)) (node (node (lf 11363464596172608782372) (lf 130853024677926) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16980353237) (lf 3408241) (lf 9297996782744185028662))) (node (node (node (lf 43432789811215) (lf 1125988427059118094) (lf 43432789811215) (lf 43432789811215)) (lf 12819226783) (lf 68727597867093) (lf 8043537104443686584344)) (node (node (lf 14631256222) (lf 1157562559160598638) (lf 14631256222) (lf 14631256222)) (lf 61028197523471) (lf 69826975227999) (lf 6420223628153316507676)) (node (node (lf 1523886) (lf 137448483930126) (lf 1523886) (lf 1523886)) (lf 1108004270019068102) (lf 3359023) (lf 9150404808059149271080)) (node (node (lf 135802102669479) (lf 111063962566726) (lf 135802102669479) (lf 135802102669479)) (lf 17114587351) (lf 3391869) (lf 9150666024534118629430))))) (node (node (node (node (node (lf 155653) (lf 7822320309438543102010) (lf 155653) (lf 155653)) (node (lf 135252279746726) (lf 137452242026566) (lf 135252279746726) (lf 135252279746726)) (lf 106390194915959185433296928) (lf 1116999919636250640)) (node (node (lf 43433863667727) (lf 17247387670) (lf 43433863667727) (lf 43433863667727)) (lf 466993) (lf 139104933028053) (lf 6420241640352802766872)) (node (node (lf 1286285) (lf 639585915353808904) (lf 1286285) (lf 1286285)) (lf 131405532717255) (lf 140204578824415) (lf 7895963154052764991516)) (node (node (lf 1450157) (lf 91262820859926) (lf 1450157) (lf 1450157)) (lf 5973401673) (lf 3391797) (lf 7896044225443127574568))) (node (node (node (lf 1351813) (lf 9150666042126304673878) (lf 1351813) (lf 1351813)) (node (lf 12416524441) (lf 9076897073632771997770) (lf 12416524441) (lf 12416524441)) (lf 1990851) (lf 1144046259834699888)) (node (node (lf 79724190736521) (lf 891803996489564198) (lf 79724190736521) (lf 79724190736521)) (lf 9445588753034933305504) (lf 1684415537855774774) (lf 6715425574329711493144)) (node (node (lf 270361) (lf 130851011411976) (lf 270361) (lf 270361)) (lf 7583965201) (lf 2105593) (lf 6641584558137745408030)) (node (node (lf 11745419407) (lf 8781397866791225835556) (lf 11745419407) (lf 11745419407)) (lf 12765570287955625001034) (lf 3195211) (lf 7379535393577343860780))) (node (node (node (lf 40133852274697) (lf 88520081686540) (lf 40133852274697) (lf 40133852274697)) (lf 4094124061) (lf 69826572574799) (lf 7379400274593406222360)) (node (node (lf 14295670941) (lf 141303753916466) (lf 14295670941) (lf 14295670941)) (lf 13490512009) (lf 16712114393) (lf 7896044216647034552344)) (node (node (lf 98967590576260) (lf 1071933684510507020) (lf 98967590576260) (lf 98967590576260)) (lf 133605361377491) (lf 3178761) (lf 7822320294045380313118)) (node (node (lf 11879653521) (lf 8781559996377811468324) (lf 11879653521) (lf 11879653521)) (lf 6241869901) (lf 3408225) (lf 9371927869829187059758))) (node (node (node (lf 112711552868493) (lf 141296774037518) (lf 112711552868493) (lf 112711552868493)) (lf 4228341815) (lf 1974481) (lf 9297870665461944008728)) (node (node (lf 10330573028833030774806) (lf 1157559257941311558) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 1495245659191222284) (lf 1135045111048782010) (lf 7896161310237346398232)) (node (node (lf 101716168335497) (lf 9529868302) (lf 101716168335497) (lf 101716168335497)) (lf 47834326425623) (lf 3490077) (lf 7600869298665473605672)) (node (node (lf 16443154597) (lf 13288128562) (lf 16443154597) (lf 16443154597)) (lf 6376087639) (lf 3309943) (lf 9371846809433940754486)))) (node (node (node (node (lf 1161938600137375748) (lf 9150539933640156676168) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3825655861) (lf 135253487173706) (lf 3825655861) (lf 3825655861)) (lf 2105567) (lf 878300893584719896)) (node (node (lf 113811198713999) (lf 111061479538710) (lf 113811198713999) (lf 113811198713999)) (lf 1564849) (lf 1135043461982863572) (lf 6641611576436974796824)) (node (node (lf 14832345229) (lf 738665108095549448) (lf 14832345229) (lf 14832345229)) (lf 131405532717199) (lf 140204310388927) (lf 9371729701549977747484)) (node (node (lf 1548461) (lf 130849266090006) (lf 1548461) (lf 1548461)) (lf 14564384981) (lf 3350935) (lf 7822320299542938452008))) (node (node (node (lf 4764803079) (lf 9372081028500401651824) (lf 4764803079) (lf 4764803079)) (lf 11585104751533025091634) (lf 16174882985) (lf 7526983229984559317008)) (node (node (lf 6493974569610265067656) (lf 945847192018108454) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1630279) (lf 1144050661371822294) (lf 6863008534118911098904)) (node (node (lf 1319065) (lf 6051171644292049518604) (lf 1319065) (lf 1319065)) (lf 14027448465) (lf 3227907) (lf 7600815249972386922526)) (node (node (lf 16040452239) (lf 909817289648783396) (lf 16040452239) (lf 16040452239)) (lf 14832853195) (lf 3391821) (lf 7379508373079091216430))) (node (node (node (lf 110512261243017) (lf 1157533965281181708) (lf 110512261243017) (lf 110512261243017)) (lf 8389107765) (lf 1648379043718479918) (lf 6346391613663047041048)) (node (node (lf 116560313417880) (lf 14093533217) (lf 116560313417880) (lf 116560313417880)) (lf 1663051) (lf 69827377979483) (lf 8043681219631762702360)) (node (node (lf 1324087980348203014) (lf 115458116829196) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 1089990970954113218) (lf 3293455) (lf 7896134291938117009438)) (node (node (lf 1378133375436881971) (lf 9224317882944665042980) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 6241820701) (lf 3211631) (lf 7822320306140008218676))) (node (node (node (lf 918828891648401540) (lf 1157533965415399438) (lf 918828891648401540) (lf 918828891648401540)) (lf 8523341871) (lf 16443662547) (lf 6641584554839210524696)) (node (node (lf 972878685320454280) (lf 1157560357721391178) (lf 972878685320454280) (lf 972878685320454280)) (lf 14027432077) (lf 14020102025498824769596) (lf 9372026936926361485336)) (node (node (lf 11342749833) (lf 1098956382189010958) (lf 11342749833) (lf 11342749833)) (lf 119311441748167) (lf 3227943) (lf 9150395800859894513704)) (node (node (lf 34638307680295) (lf 16375513138) (lf 34638307680295) (lf 34638307680295)) (lf 6376054815) (lf 3424633) (lf 9150512902146787754038)))) (node (node (node (node (lf 872488965) (lf 9372081006510169096264) (lf 872488965) (lf 872488965)) (node (lf 8120639513) (lf 135254024044626) (lf 8120639513) (lf 8120639513)) (lf 2105565) (lf 963877532842246168)) (node (node (lf 113261375783055) (lf 141303753916438) (lf 113261375783055) (lf 113261375783055)) (lf 1548465) (lf 1135043461982617780) (lf 7527055291976643887128)) (node (node (lf 52228882882575) (lf 738665109035188232) (lf 52228882882575) (lf 52228882882575)) (lf 8781650092566125297862) (lf 9445881518900173848766) (lf 9371765730346996776988)) (node (node (lf 1433647) (lf 15972810774) (lf 1433647) (lf 1433647)) (lf 14564368585) (lf 3506497) (lf 9298059825442386935848))) (node (node (node (lf 2617434119) (lf 88519813251080) (lf 2617434119) (lf 2617434119)) (lf 16845873339) (lf 16107765928) (lf 7527091316375616405520)) (node (node (lf 3422740499) (lf 1157560355305472038) (lf 3422740499) (lf 3422740499)) (lf 118211393167559) (lf 1144050111280234678) (lf 7822239225953552613400)) (node (node (lf 2751766533) (lf 90169349013516) (lf 2751766533) (lf 2751766533)) (lf 14027399313) (lf 3318163) (lf 9150341752166807830558)) (node (node (lf 7583703087) (lf 108862657576996) (lf 7583703087) (lf 7583703087)) (lf 16846151899) (lf 3293523) (lf 7822320302841473335342))) (node (node (node (lf 5033271307) (lf 1157559254048997388) (lf 5033271307) (lf 5033271307)) (lf 12685107373) (lf 139654084813006) (lf 6862900447727854010392)) (node (node (lf 47830836387863) (lf 16375881844) (lf 47830836387863) (lf 47830836387863)) (lf 1486230763086635018) (lf 1702429936701104218) (lf 9371846792941266337816)) (node (node (lf 12215238823) (lf 137448349712396) (lf 12215238823) (lf 12215238823)) (lf 16443416787) (lf 3326231) (lf 7600833269868454576168)) (node (node (lf 1482805) (lf 108862791794726) (lf 1482805) (lf 1482805)) (lf 16980353243) (lf 3309935) (lf 9372080995515052818484))) (node (node (node (lf 25839664226315) (lf 1157559254183215118) (lf 25839664226315) (lf 25839664226315)) (lf 17114325179) (lf 1126035163149394130) (lf 7600815246673852039192)) (node (node (lf 12483543196) (lf 1157560358258262098) (lf 12483543196) (lf 12483543196)) (lf 61028197556295) (lf 2089087) (lf 6715326497336932417564)) (node (node (lf 12483674284) (lf 130851414065166) (lf 12483674284) (lf 12483674284)) (lf 9076798002144061571270) (lf 3391789) (lf 7822239234749645635624)) (node (node (lf 65424633258007) (lf 1071965570347876402) (lf 65424633258007) (lf 65424633258007)) (lf 17114587355) (lf 3219847) (lf 9298122883533751631926)))) (node (node (node (node (lf 1122437) (lf 9372062995410194464846) (lf 1122437) (lf 1122437)) (node (lf 16711622839) (lf 135256305746036) (lf 16711622839) (lf 16711622839)) (lf 1777825) (lf 963877534855512118)) (node (node (lf 9346855575561) (lf 1157533966891794468) (lf 9346855575561) (lf 9346855575561)) (lf 2105529) (lf 66528440148023) (lf 8043564126041450856472)) (node (node (lf 14966579343) (lf 9127215112) (lf 14966579343) (lf 14966579343)) (lf 8781650092566125265038) (lf 1056889) (lf 9371846795140289593372)) (node (node (lf 11879702671) (lf 945864778902454294) (lf 11879702671) (lf 11879702671)) (lf 14564270233) (lf 3260743) (lf 8043744278822639026216))) (node (node (node (lf 13745036271621) (lf 725157614727577612) (lf 13745036271621) (lf 13745036271621)) (lf 2056379) (lf 16913400012) (lf 9372080975723843518480)) (node (node (lf 14295474329) (lf 141300532297778) (lf 14295474329) (lf 14295474329)) (lf 1646665) (lf 13872528070710125068344) (lf 9297978751853001097240)) (node (node (lf 99517145063557) (lf 91268860657676) (lf 99517145063557) (lf 99517145063557)) (lf 1522266157846528083) (lf 3449251) (lf 7896026205547059920926)) (node (node (lf 11879702673) (lf 134151425392676) (lf 11879702673) (lf 11879702673)) (lf 16846119115) (lf 3490133) (lf 9150512897748741242926))) (node (node (node (lf 42333143932939) (lf 1157515273717448718) (lf 42333143932939) (lf 42333143932939)) (lf 12685058205) (lf 1974385) (lf 7895918115857467949080)) (node (node (lf 84023517438318590189256710) (lf 1157536168196784198) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 113263389532354) (lf 139105067032763) (lf 8043708241229526974488)) (node (node (lf 92919941079177) (lf 9529638926) (lf 92919941079177) (lf 92919941079177)) (lf 1761367) (lf 3375389) (lf 7600842277067709333544)) (node (node (lf 11363716799950966136868) (lf 134151559610406) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 14832803997) (lf 3441009) (lf 7822320307239519846454))) (node (node (node (lf 43433863553039) (lf 1157562552718147598) (lf 43433863553039) (lf 43433863553039)) (lf 17114325167) (lf 68727597867061) (lf 8855193843688383250456)) (node (node (lf 1279055281669775372) (lf 1157562559697469558) (lf 1279055281669775372) (lf 1279055281669775372)) (lf 114912858300615) (lf 115457138711704186634616894) (lf 6641584557038233780252)) (node (node (lf 11068316686594672459788) (lf 747687700647411734) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 1108007568621101254) (lf 3195187) (lf 9371765736944066543656)) (node (node (lf 135802505322663) (lf 115462009143366) (lf 135802505322663) (lf 135802505322663)) (lf 14967038111) (lf 3416479) (lf 9372026953419035902006))))) (node (node (node (node (node (lf 90119) (lf 7896107285733515526202) (lf 90119) (lf 90119)) (node (lf 1107989974287311014) (lf 115462277578826) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 1827037) (lf 878288798956634136)) (node (node (lf 81605370723237347941498886) (lf 1318934) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 96718788214909369626001440) (lf 139104933028021) (lf 7379472332187444281368)) (node (node (lf 1548445) (lf 6051171642093026263048) (lf 1548445) (lf 1548445)) (lf 113813078204559) (lf 140204578824383) (lf 9150341751067296202780)) (node (node (lf 11611185293) (lf 11140382742) (lf 11611185293) (lf 11611185293)) (lf 8120901719) (lf 3424565) (lf 8043618178033072422952))) (node (node (node (lf 1006706695) (lf 9372081014206750490710) (lf 1006706695) (lf 1006706695)) (lf 16711622825) (lf 1982658) (lf 1144052856904466556)) (node (node (lf 97316511015053) (lf 1157533967026012198) (lf 97316511015053) (lf 97316511015053)) (lf 1630403) (lf 136905775538359) (lf 7379508360984463310872)) (node (node (lf 270353) (lf 134149546344456) (lf 270353) (lf 270353)) (lf 14027448525) (lf 2105585) (lf 6715371534432717832222)) (node (node (lf 16040452263) (lf 9002758795676143108132) (lf 16040452263) (lf 16040452263)) (lf 12765696389844770185298) (lf 3244363) (lf 7822320301741961707564))) (node (node (node (lf 79791760605864921497911300) (lf 10805673996) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8389107771) (lf 69826572574767) (lf 7600761203478323494936)) (node (node (lf 14295670917) (lf 141304022384690) (lf 14295670917) (lf 14295670917)) (lf 14027399305) (lf 16712114361) (lf 7600959361861928157208)) (node (node (lf 1368103) (lf 1107962482066341900) (lf 1368103) (lf 1368103)) (lf 981902380739748034) (lf 3293449) (lf 7896107270340352737310)) (node (node (lf 16174686377) (lf 9076707901557701165092) (lf 16174686377) (lf 16174686377)) (lf 6241869853) (lf 3440993) (lf 9372080992216517935150))) (node (node (node (lf 112711552966797) (lf 10805690382) (lf 112711552966797) (lf 112711552966797)) (lf 4228341791) (lf 1974449) (lf 9371657641756916432920)) (node (node (lf 10330573028833030774792) (lf 1157560357452955718) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 14027432139) (lf 1144052310303523002) (lf 8043744270026546003992)) (node (node (lf 12416524455) (lf 891790796242960398) (lf 12416524455) (lf 12416524455)) (lf 65426781003799) (lf 3440927) (lf 7822230227550390878248)) (node (node (lf 1098981675520925860) (lf 13556596786) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 6376087631) (lf 3342711) (lf 7896134305132256542774)))) (node (node (node (node (lf 1597573) (lf 9150548940839411433544) (lf 1597573) (lf 1597573)) (node (lf 8120639543) (lf 137452510462026) (lf 8120639543) (lf 8120639543)) (lf 1826977) (lf 878301993096364056)) (node (node (lf 113811198828687) (lf 115459526115350) (lf 113811198828687) (lf 113811198828687)) (lf 1564833) (lf 1135043461982863540) (lf 6715398552731947221016)) (node (node (lf 14832607389) (lf 747672307484508168) (lf 14832607389) (lf 14832607389)) (lf 131406606491847) (lf 140204310257855) (lf 7379517370382741323804)) (node (node (lf 1417357) (lf 13288128534) (lf 1417357) (lf 1417357)) (lf 14564384969) (lf 3375425) (lf 7896107275837910876200))) (node (node (node (lf 1543626759) (lf 9372081032898448162936) (lf 1543626759) (lf 1543626759)) (lf 1414197357364871227) (lf 16711753897) (lf 7600770206279531741200)) (node (node (lf 7674638256168252850316) (lf 1157540564095877158) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1468216364308684806) (lf 1144050661371822262) (lf 7379517368183718068248)) (node (node (lf 1319057) (lf 78074720927756) (lf 1319057) (lf 1319057)) (lf 14027432137) (lf 3252619) (lf 7822176178857304195102)) (node (node (lf 105015105872015) (lf 945846087204618276) (lf 105015105872015) (lf 105015105872015)) (lf 16846135515) (lf 3195219) (lf 7600878309163263246382))) (node (node (node (lf 756688309946753156) (lf 945844441829752844) (lf 756688309946753156) (lf 756688309946753156)) (lf 4094009373) (lf 1648386740299874350) (lf 6420178589958019465240)) (node (node (lf 116560313385092) (lf 14094180434) (lf 116560313385092) (lf 116560313385092)) (lf 50033081278475) (lf 69827377979451) (lf 8855337958876459368472)) (node (node (lf 100617059377319) (lf 130851279847436) (lf 100617059377319) (lf 100617059377319)) (lf 1744981) (lf 3211543) (lf 9372026940224896368670)) (node (node (lf 1378131176279400466) (lf 9224480012531250675748) (lf 1378131176279400466) (lf 1378131176279400466)) (lf 8389369885) (lf 3244399) (lf 7896107282434980642868))) (node (node (node (lf 918828892453732493) (lf 945844441963970574) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819325111) (lf 16846348531) (lf 6715371531134182948888)) (node (node (lf 12550660253) (lf 1157562556744679498) (lf 12550660253) (lf 12550660253)) (lf 990906280989769868) (lf 16980599029) (lf 9372062965723380514840)) (node (node (lf 12416524425) (lf 108861181181966) (lf 12416524425) (lf 12416524425)) (lf 135804250415303) (lf 3260711) (lf 9371756729744811786280)) (node (node (lf 34638307680279) (lf 16509747250) (lf 34638307680279) (lf 34638307680279)) (lf 8523604047) (lf 3449251) (lf 9298086854736732602422)))) (node (node (node (node (lf 2483101701) (lf 9150548944137946316878) (lf 2483101701) (lf 2483101701)) (node (lf 12416639157) (lf 137453047332946) (lf 12416639157) (lf 12416639157)) (lf 1810593) (lf 981891931351760920)) (node (node (lf 927837191354318991) (lf 90170758414372) (lf 927837191354318991) (lf 927837191354318991)) (lf 1548449) (lf 2023543) (lf 7600842268271616311320)) (node (node (lf 10551960982613844549654) (lf 90169080578056) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 8191291231262545068174) (lf 2105473) (lf 7379535384781250838556)) (node (node (lf 61026049777679) (lf 16375513110) (lf 61026049777679) (lf 61026049777679)) (lf 16711885013) (lf 3162439) (lf 7822347321140702724136))) (node (node (node (lf 4764917767) (lf 10805641224) (lf 4764917767) (lf 4764917767)) (lf 1564859) (lf 16644636840) (lf 7896026197850478526480)) (node (node (lf 5570224147) (lf 1157562554328760358) (lf 5570224147) (lf 5570224147)) (lf 113263121064130) (lf 13872528070710259515480) (lf 7896026202248525037592)) (node (node (lf 3020201989) (lf 7453223273088327909388) (lf 3020201989) (lf 3020201989)) (lf 1728595) (lf 3326211) (lf 7379472335485979164702)) (node (node (lf 7583703057) (lf 111061680865316) (lf 7583703057) (lf 7583703057)) (lf 138003407855819) (lf 3342675) (lf 7896107279136445759534))) (node (node (node (lf 5033287691) (lf 1107974028415385612) (lf 5033287691) (lf 5033287691)) (lf 12685107357) (lf 139654084812974) (lf 7379409281792660979736)) (node (node (lf 47832447000599) (lf 17248977012) (lf 47832447000599) (lf 47832447000599)) (lf 1486237360156401674) (lf 1702429936633724986) (lf 7600977376260437671960)) (node (node (lf 1384489) (lf 9076897039547911536652) (lf 1384489) (lf 1384489)) (lf 16443449557) (lf 3408153) (lf 6641611585233067819048)) (node (node (lf 31339638579237) (lf 111061815083046) (lf 31339638579237) (lf 31339638579237)) (lf 14832853149) (lf 3342703) (lf 7379535399074901999670))) (node (node (node (lf 43431850270731) (lf 1107974028549603342) (lf 43431850270731) (lf 43431850270731)) (lf 12819292335) (lf 2007157) (lf 7822176175558769311768)) (node (node (lf 14631026844) (lf 1157562557281550418) (lf 14631026844) (lf 14631026844)) (lf 43435743043599) (lf 69827243729007) (lf 7895918118056491204636)) (node (node (lf 1425580) (lf 134149948997646) (lf 1425580) (lf 1425580)) (lf 999917878962176198) (lf 3440941) (lf 7896026211044618059816)) (node (node (lf 65425170161687) (lf 1071967769371164722) (lf 65425170161687) (lf 65425170161687)) (lf 14967070879) (lf 3244411) (lf 9371909859828724056118)))) (node (node (node (node (lf 11074084997) (lf 9372081009808703979598) (lf 11074084997) (lf 11074084997)) (node (lf 12416622761) (lf 137455329034356) (lf 12416622761) (lf 12416622761)) (lf 2105553) (lf 1135020368882270286)) (node (node (lf 44531361898509) (lf 91270270042150) (lf 44531361898509) (lf 44531361898509)) (lf 1450145) (lf 69826975031351) (lf 9150368770466037219352)) (node (node (lf 999903581619609742) (lf 108860778528776) (lf 999903581619609742) (lf 999903581619609742)) (lf 8781650092016033906830) (lf 1056881) (lf 9372026939125384740892)) (node (node (lf 16040468655) (lf 747687701452734500) (lf 16040468655) (lf 16040468655)) (lf 16711884953) (lf 3293511) (lf 9150548923247225389096))) (node (node (node (lf 22541129293829) (lf 88520081457164) (lf 22541129293829) (lf 22541129293829)) (lf 1548349) (lf 16913399980) (lf 6198808653873847435288)) (node (node (lf 14295670937) (lf 111061479538738) (lf 14295670937) (lf 14295670937)) (lf 1477229061658451976) (lf 16712130805) (lf 9371765728147973521432)) (node (node (lf 98967590600869) (lf 9076545758776975998988) (lf 98967590600869) (lf 98967590600869)) (lf 1522263958689046546) (lf 3482023) (lf 9371765731446508404766)) (node (node (lf 11879686313) (lf 135250937036836) (lf 11879686313) (lf 11879686313)) (lf 9224371956933029675210) (lf 3359067) (lf 9298086850338686091310))) (node (node (node (lf 15944059559941) (lf 747686058359308302) (lf 15944059559941) (lf 15944059559941)) (lf 16980091061) (lf 13577380161132323012656) (lf 8043492068447412797464)) (node (node (lf 84023517546404981246148614) (lf 945864784204152902) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 119860459299010) (lf 1144052860663513306) (lf 9150512885654113337368)) (node (node (lf 11342766245) (lf 738668407570071566) (lf 11342766245) (lf 11342766245)) (lf 48934106587159) (lf 3391773) (lf 7895990182247599030312)) (node (node (lf 16443187381) (lf 135251071254566) (lf 16443187381) (lf 16443187381)) (lf 16980353229) (lf 3211639) (lf 7896107283534492270646))) (node (node (node (lf 25840603750411) (lf 90170758299670) (lf 25840603750411) (lf 25840603750411)) (lf 17114325151) (lf 8121131061) (lf 9150341748868272947224)) (node (node (lf 1279072873855819788) (lf 630578717978099720) (lf 1279072873855819788) (lf 1279072873855819788)) (lf 114912858300559) (lf 115457138711704186097745982) (lf 6715371533333206204444)) (node (node (lf 11068316686594672459788) (lf 90163309215766) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 1108007568553951430) (lf 3277107) (lf 7379535391378320605224)) (node (node (lf 104465954168998) (lf 130855172161606) (lf 104465954168998) (lf 104465954168998)) (lf 17114587343) (lf 3506557) (lf 9298276005921082507318))))))
set_option maxRecDepth 524288 in
private def p16951 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x133c211867b07aa1a02144c17d04fe09e413982910512098c06d8129008200f40508127002a153c24386410802191a320c27f04f609e413982630c81121e32286d50d821abc28c824501fa15742af85430a7616242c88287041e07ac368822d0996134c26786cd0da6121c1ea84f28c8f191c1ca80130195191e1948423002603e41e880ca8c83049c54b86c715322a1c3208519048a03f42af853b0b220a1c107842f0c131b7c03e869e8a7f14fc36a45bb854e0042244c013019105f606d8129008200f401f80a10146049c0398015002e004c08f840d07ee0ff42008403091203bc0be85bb0d0619ec33c85190506031433b45bb84ba0a940dd86c70b7610bc37745bb83762a6454b842f0e6e04142598947127607c40ad893e82fb05f42bcc609002105f62dd81270af21b1c146817c8af3049c21785790376191c5438265152e1bbe10184ad0d1310940084579820e0a92244c0730252047c20183fd07ee103420383e301b600f401f80a3024e00542a785790c7e1a0c33d86790a320f1c14180ff0cee15742af85430a7616fc2e2840506be0e1c1d3867f0996134c26684890ce21a0412984f28b7714642ba842f0da915e60098017002a028401e80db0a9e026c0398129023e103454480690802049c2dd81bb0c8215e41278a7101f916ee00a8017054a16560f089348af31a1403e86888aeb146428e86ee8a9f004c06d80c8890b1214279453f8a3205f2146c14f03fd05f635786a704ca1b0206dc1290222010401f80a10146049c0398015002e00ec009817d04160a2c149829d0442089410d8229023e0f8c20383f707fa1004201828d01b603bc05e853f0a9e09943bc877705061dd22a7c7850f0e0a0c3c1453f8ed61d9c141876881b700fc14680db01f10a3628c851d0f41036e115803d007e02840518127002a005c146853f01b603f438286fd0dfe1c1c1c381f708fa11dc384823d09e5036e00b80050002157c2b0853b0a7a16442c382870aea076c0f780db03a6292c2a745758ede09ac3b0453f8a7e1bf412481730df1158e25d853d0bd914fe125876b0eda1da41e38387067303fc202855f0bfa1712146c127051a0ce412580fd0abe158429d853d0b22161c14381db03de1df4136875886731c0c03e86fa851b1d5c03e876482fb04a4540838108120e641ce839f0726047c131827304f209ec13f817d01e202ec14683510672146428e8812867314fc1e183390f9e07243ef453f8fa207243f04351901a1f343ee851d03910a36405851d100a201c404828387860ce20bec26302fa1dfc3c987710e02091428e820f02ff165407e417d81a2098c0bf870f0e3a1c6438d8717093a1464107828302761c2c121828702fa16442fe8574850712cc4df417f851a0a0c07e855f0ac2158c29d853d0a7e17142dd85790f4a04ec3d383cd06a205fc3d487ab0a3a0d7a3d3c17d0f4d1e960aa817085070a241418245049e2014403880b0f4a0f341b4813b08ee079a555c3c107ae0f7432f865b06730f9419c426584ca07220fbc51d03ba161429d85910bd60a1c0fb84b8885b10b422b433987060ce42028351155317142dcc5fd0b7117262a085c908092a9e138865504c609dc13e86530cce2a9628c81c89547102418b4a75850e29d4550c58f153f180c3004a9d8a2e148429185250cce1994331826d049a084454dc47d15291b1e349807d0d8d1cde24d849f0dd10726120820d03920a1c39b81da95331a8c03e86e2952f1a3c03e86b28c8f1a3403e86a88c83190403e8646952b077414387378b0a17f42c843698a3a0d4c2dc853b0b8a17ac2028369097115de0df8737049207742c3853d0aee05f244dc89b11320a92549c42f0cc52a460968a8108360a92547c46f084d2a3609d825b03cd2a2e10f80c89513096c0df82a4950f1b0c03e86908e531ca411286548b2b159414385410b29141e2838456950b1ce43278a83825a0e740764a81825a03b253fc2f713f915262a485f50b4916c62d385b094fb02242cd8a7b8bc2152a1b0c2a905c10d7e1b0835f080929e625f84b094ef140c25a45018a9614bc2b6814887df14641f7850094eb146428045f78b6217842fb4a73830e01a2538c5630a7e15e40bf4a6f8ade154e2e98552949311c4524459f8b82167a29ac00d0a6714d429947c58f8a0aba29cc5390ae529b62b982b314d714e42d04a698bea1522295c52b0299299e01c85270a4a10c421982bd02ae0abc0a4859f0b8215c2532c0250021298e1a18a61856616642fa85ae8b4f17842d34a5f8852226a52ac1f303a51fae293852314a9112622484470fd529760f9836314a1296e0e88a4f068129662e085b494af174c2d94a55831210fa3fdc5270a4a148440087fb088a1fb2529c039029529461a181d3149f16d42e08580949b00c40cb814c949717d42be4a498a4a148414e829103fe12ba295c56b0a5615f40e941cb83e2072c2be85f5006a15ac0a54a47806200e44364a4583e22252521c2e3087929062938523087a149c291841f082a10fc51fc18f05dd28f6292852306aa12322bfc5d30afd28ee00685a70bc214b251cc0a5012928de24e881c946b0b642d4c5c10b5128ce17a8a3185b20acc3e2ca2f0b491f0e29385210f861f1422282d8945f17d42cc4a2d8bea15aa515c2f5056528a62938521034e115a513c0390299) (q (ReplayFast.packedGroup 6 0x147410881dd09020a0c15283690d720f241cb86b083971b6c0e481ca81fb06ec12781ef065210bc12281c901f909161fc82b5048a0aac1bb40fd825603f435b86e90a3a0994362825704e20a9429084b30dd6126c13140fd81b21aec0ee80fd0a421afc25982698932098e082885881fb04ac152827d04e21afc356849901fa1ae40f0c3d703c10776108851d047e098414386bd0b2211f429d858503b907be0dd812b03921acc1068263085e1b7c28e82650d86095c152852303de1b82131c27d04e21b8c55286c2849f1834354824504971aac06c81c90d4909161fc82b506ee0df40edc471084d05fe03c812700e604ec346817f07020e3c1cd83950d361a7c34c851d0422120414183690d3a0f24121869482ff0ca403c81150226049c217869f0a3a0844083869b01b205f40ed817f0a461a840f7c24d153505fe095817f0845076e1eb83dd0d3a0a0c34c417f870e084428e83f307fe1a74351849901fa1a440e381bf0d0a092414385630b2503f6108851d03b50376009803b002e005405180a1007a010406d809b01de049c32880fd032a06ec553828d0ca62a4c04d812b01b600f40508127002e001400180010a3a0844132817f0caa022412b854b054a14bc29185510cca0374126847d070e07da0bfc2110a3a04ac132865504ae0a9429085230a4e199c332866104d6126c126844505120fba07ec12702762a1407e8395019d03f60958651153a10bc331851d0652041c32e80fd02fe2aac211417f842214741f183f307fe197c333849904da05fc0e3865503b70904269835e838f04ac12b826f054905fe13682110a3a06fc0e3864d0cc209242238a74820f0ca413440fd8ca204ac54e842f0cc6147410883290cba0e1c07e865b09020da414183c103c2197a07ec6630ca6197424e832902560f7421183ff090d03be0938a81150602ec05e8381082210641cf839301fa01e408980ef0376076c0e4810702fe083410887e2839309dc146417f820e05fc0e4851d101e03643f141db84ae09c454841c983920d4412087e309022a520bfc7d701b2201a083c7c901b21f3a077c12701de1ed43db87ad0f761204108851d06d20a0c1e487b90f620b6c08282ee81fb2a041c9839f017a02ec54187470e8a1cec3a58481020e084428e857705062a443a4826301e61d041208a948137036c020803d007e028409380150136082c07e817f0ce61cac38082210452044c3b183a70f2505fe105821f044a089c35386570c8a0f3436840fd8136082c06d803d007e02840938015002e00ec009833901fa192c31f8079022619ac0ed817f048a093c33881730cd1076e28e851f0cfe10ac33e40fd8416049c1ce8221043608a407e811300f603fc3b28799074e1c0a07ec6f30e4a1cd4393824b0a3a03f42af85610a7614f42c88587050e07bc0ed43cd82260e9e125851d02fd0e6603e807b0c9d0ce604d8225043e122204dc0db008200f401f80a3024e005401d809b074e19cc3958701150204541c08399073e1e343c983cd0a3a0ce21d3c09b01b600f401f803b00262a0c325807b074e19d21f4c27105490f1e2358426874f2a0c1f480ca84d30ad416540ff86520f1a04dc041007a004c07f809b02d71844008409b813603fc06d8041007a00ec009816a83c30fcc211416b819603d413883e9027709a40f5409b874e005400b8013013604ec49a816b03c2211c42482a4885b0f6417743e986520e541e3c5bb059504ee03481bf0276096c44d43a781fe12221cbc3f306520a4414783d305b6108c161831684d301f403d8a8484870cbc2dd83f305b60c5a0f5c65900f21a5a0e5c0d90d6505f632980790d1d03fe06d804100e600ec0098a81081210641ce80ff02fa072c008417d81de09c407a40ff80762a041cc841b025a036c01f809b002a005c00980d1151201a407f80f5045605f20e5c2a705520c5a0bec015002e24d40ea8015000a056c4a081cb127903fe540839901a2165454840ef81de01f403d873881df1d0c03c87b281b7010401e803f0142028c0938073002a005c01d80130252036c0be820b0516047c1f183f707fa100c07f80ef03d61a0c33d86790ce2146413484d30486087410b867f0cda1264120835f89fa0a26550828684871a0c28c8679050619dc3378265018a19b20f5c127043e086429f80110816102415382ca81ff01cc094828b023e100c1fe83f7080e0f8c14e8293024e2a2c31f86830cf619e428c83c7050603fc33b855d0abe150c29d85bf0b8a10141af8387074e19fc26584cd090a1a020bec0db007a00fc009857903d605f413f827b04f209cc148826301b604a4020803d0142028c0938073002e004c144840101e210b436a86c10d261abc29f86cd0a32134c1f4810909fe108c1c083970da2126c10784fd0c02150c2c785e9050e12e41218477151a1a1a1cbc39707221b2414186ca89ff0fa428c832b0d9e111c27f86010a86176422f442d865216ec216831c851300f406d817d04f609e413f80410d8e07ac00a80130511121e259822c85132a6454b842f0c120a2424d822c85131a24257422d820a254a0f5c17d04fe09ec13c82730522098c06d8129008200f401f80a1024e005414486730c7e1a0c338866f0cd61464122807d01fa19d42ae855f08020ca42a1853b0b121644143820f03d619fc116839b09a6) (ReplayFast.packedGroup 6 0x5f600e8010818f149c290817d1042031c292882b05420a4414c829d15221bb410a838b036e20a41dc83bd0a4620b412883cf0246145c080855f0a7617ac25e84bb08ee125c23a417d8a421494293882b05420a4414c829d15221bb410a838b0a4620b428b847b02fa0842063c5210a4e189400885210a4e06dc41483b90a4a148c20d841506b6031c24741b78a4e14840db840d07ce206c14882a307d61d3c08f83070c4a044a0dbc2cd0a461484293882d04a20f3c09181010aba15942a185410b7e17fc1d283370a461484293882d04a20f3c292882b0a2e106c20a84ed08ee11ec1ad88208227004400e81b6817f02fc089421382460402108c5210a4e17ec291882d04a20f3c292882b0a2e11ec2764103824a040a0bec53b02f9031641080c50fa5083e2a085bc841b008429385210c4a004205fc5230a42149c4168525105611ec23e8821017e1f4a0fbc5270a4610fa081c0e70176040a0f7c4a50afa17d42ef41eb867e293c0e741e18ade15fc0e741dd804200420e5c5250a461484417849d104d07264628a45116906de2938525083e106c165843082ff149c2928169086505f62f584bc822b07cc02640bb8abe17f42ab40658a4e1494218404d8a4214944008523083610542068115009a0e1c1c4838b0fee1fc435f835b017e123c2348378809b045429185210a4a2004401841b082a013423b847b06b61fc2026c5210a4a200429387fd0a46200c28b841f05460a84032871502460f3c128816b09da0a1410982150bf617fc3be86bf0a7615042ed856508c2040c191832500b21f9431c804d016501962938523087a10fc290852510021ff428b817d097a17ac2f685f10a7614f42a085fb0bba156c05d86bf024a039c01d80650c7202f60db832508c102ee29185211006145c05e80bb0fe21f2c1e5824d09d905f610a82110d7e02ec3e5416b84a20f3c25e84ed0bd617f42fd4065883e0a8c15080650165045608a813b8a4a149c2194115822a11b451e41158a42149c291843f053a045454687ca822b148429288010a46200c23e88d68097012c0084113820215942a085ff09d9041e02b82d481fb23a417a88fa81e702e452840ef8686037600685b30ba614c206dc5f30a89036606180f6814715cc53582b0814307c4295409b87460d0203ec5270a4610f2020c2a7057500fe19782ca807b010401e803f0142028c00a80170076004c06d809b01ba01f42bc807d024e01cc077817f00f605ac1138219043e082c07980d901fa041c0ee86b70d561ba41c4848103ee0924345824102e61b12083c38f048903661ae80d903ba1acc35286bb071212041b4851d0792078412186b081e70e5407980fd048a185400840fd8c260042079c21901b2183c00840ef843201f41cc817d03d603bc03c80d90d261a6c1c7810681df01f41cc81eb043205f4113821f053a049c32b86510cc61474132872901de196c07e838f0cba0a0c079865e81fb0ca408380fd0cba0a0c32f40ef873207ac194821902fa089c14e812b07ba0e54211810707fe197433384b3093e08b203ec29d0416049c1108225043608a403e80ef022a01ec08987630ee21e4c28e82650efe02f43c68389090207dc12481730ea5044e114821b044a088414e820b073a02f4089832901fa04ec08387690f3e1e6c3ce851d071212041e181ee827703643bc87610eea1dec1e1838909020da2089c20b0f321d943b987970a3a0e24240826503ee1e0412481730ea903be114821b044a088410587250e4e1cd428e8265017a1ca43978389090207dc12481730e4101f603e872b00f21d6a03ec07d024e0e7405e80ef00f21d6406c81070ebd03be19480fd0e6a1cbc39981070a3a0a0c398407d80fa01e403d875c80fb1c8c03e872c81bb026c06d8041007a00fc051803b002603742bc812b024e01cc5408a83017602f41c084090832106c1cf83930e561d8c3c687930f1e01e403d84810a3a084406c82830eb61e2c1b487710f220f2c1e482770f2a1e2413082db054a0c6c0d081fe81bb026c06d8041007a02840518015002e00ec00980ef02d6004c01d8017002a028c050803d0082036c04d80ef0256037412e817f0226106c1c7839b027606ec152827d04ee12cc0e486b70dd61cdc11641c984fa09dc25980d90d7e1aec24c822c827701e43058010822701ec08a8113024e04ec0e585170a46149406281c9048a1b7c37086d9071208320e4c1c90a4a1484259820f0d6e1bac39b8262841f149429080d90d7e09a435d41dd8d6a036437241cb8376097409582a504fa09c413b842f0aea072c12286e30d861acc36f849b041e031436c838903ba1b741eb83f108460cbc36b83c9080a158c2e341cb84ba04ac0dd82a504fa09c413b842f0aea072c19480fd018a078435b86e90dd61b1437286e707121cdc0ee41e181b21ad414186b88277045403c81270276041c34d80c50d320e0c0f085170a461494350869f041b11ec1e581ef880a2aa41a941e1865203f434e82830a3a10bc34f41dd8a320f0c269840509fa2a7c2e1417f8c0e004207ec12b03c10376009803b002e005405180a1007a010406d809b01de049c03980dd0226045403d817f01fa0e0420d838f07360e5412581cb039206ec09581dd0d6e1ba4372820d0a3a120413281f70d8a08fc1f441dd837604ac06c86bb0d6a))) (q (q (ReplayFast.packedGroup 6 0x28a03cc17f083610341ba80670086107c14e8291040201e447188bd11ce229c0f9804d05c20c5411687fb088a126410a407980f20b84033407980ce132c2938525064600e42188433057a055c103810100f1019e0bf806702fe010c08a817f00ce035c0bfc5270a4a107c20d843102fe0b2a06bc41b081a0dd40218527053a0a44125820101ae22dc46388fd04d207cc02682630fe5035e021841b081a0dd41258291053a080420d840d06ea148c0808207009a1fd427b84cf099a035a07ec8b7118e23f40f980fc864b069404c4323883e010c206831508360a7414888b1116a22ac45b82f5040208b41ba831b85560a662398426845b0a64292852104590a160198a3084d7063c0bc41f7868a109a0ecc531001907360d2815481fb013447d85270a4a107c206831511de112407e82848147148c29080a282d7230c0f988f8808728a40218a4900cd04ee04e8086817b28bc2be40678a4a148420d840d053a0a440ff83770965010e20f85210a4e11542068457035a0c5c15482f11452149405e8861114e00cc02183b905be10c415e82af0b3617842a581f7032a05cc07d80f90222019c42180530111010e51480bd114e14842938457035a2184019841f08aa103418b82a905e2148c457826b056616642fa857d0b5e228405c8343067e0e841a78043047a138a021c8af114202e42928523116e010c0e881d5092a11d421340bd883e14842938455081a115c0d68317032a0bc4514829d0522291c10082e114ce21b447388e9117a07cc0a685710ad617042fa854d0b6a15f418d83b9017a08ac29581cd001602240438111008a04ec07b88e5020a07640b5816d11390c6e0f9804d0a4a148c47080b914aa010c267834309321ffa170c5230a4208f41de84e285ab17042a642bb86d60aca15ac73d00f618da151c8b5032e23e214cc5250a420a6451b804c8533126424f87ec851b14b40064285850a030a144c3b905c10a1e3d785250a421f0424d87bc850b12643f642838566128c2ce826d8ba6178a116c22d103109a6474826911f909ae13688b484cb09ac13288e284db229c1b188ae84d70be417d88dc84d30d8c47b426585ee23aa0a7c14f10f902f605e80430a46013405e84cf0ff1098e223844501850846108859a84c317842e7425d94760b62127c14d049b00342998570818700e4061424b85220a74100852311f622c447c88c311e207cc1b1804d0fea133c26680f284930a4414e82010202013429188fb1162230c449820d007202d43fa84cf0a55090e148829d04020404026852311fa23e445a88c5112a23b401c80b505ea090c26787ee822b0a4414e820111c623a447388a7022a22f2122c4f7042317842e7844e841b23e41b58892840f081c10888e6840f083410342438a4e14ac224804c847f0654295422d8fce126c40b42158a4e1494412849b0fe508464708367111508361b1836b112107261b28037024504060808883039207d4450420791ea0d9444a41cb89ae17dc1a141b78b8216d41a1414f85220a74100887310c221e4432811589ee0452093c03706d6048e1598113801a16642fa8528820307240f981f9110903b60f9852a81cf13dc22740c58bea1732061ca6d029902f6291804d0fb213343ed404389a6134402140bb8a4a14840218479103902be19783d30845025619a80ae80fb122c1ed84f2808b11b415583550695010e0db85210a46107c15082a3018a02cc31e81270a4a20bc20d829d01da1bc410a838b017617bc2ac8043102a011407340438a4a149c21985210a46107c062841b0596010c3138a65083e0a8415180b3082a0a740b881a5012a0c1c177807c81771484291841f05420a8c06280b30c7a02ec28b85dd0179028e23784e080f3028c0a54065834a05ea021c1cb00862174089842910e9010e08082a308360a7403282c501da072c089841b082a0a7414c804306b6079c10640438a46148437885210a46107c15082a30202019416280b10c7a103414e8291023e1d4403c807b0f8e207c15a88270246035406188331006010c103814f0f45083629085230faa040403282c5083e0a8415180b10c7a044c292882f1046120441d809d10aa008406741cb8a4614843138a64824711c409141b78a461484313817c82d720e404e884c8247149429084ac8227031406081018a4614843138112818b1484291862703b9030e29185210396030c41340c1854e107c20a807d0022030406282ee81e3172c2b240d7918a03cc47a40c5854e106c20680c506c20ee40208379018f11a421340c5881a0a8c148830705b6047c07b40c381ae225205fc2a7084d02ee2908527036e02fc10680bb018a215205dc5210a4e02ec38f86250022030629285230182030c24a40c580fa1484293841f05420a8c10680b30c7602fc20a80bb0e3e189420d883b013a21d406286ed008a204417782cb060e0b840788092818b106c14e8a80817f148429380bb0e3e148c4168525105611ec23e80c4817701f429085250a4e20ac20f820d018e148c41680bb08f610b441040bb8a421494293882b05420a4414c829d01762a4437682150716148c416851702d502ee2908527007602fc3768523105a0f3c128852510560e2c05d40bf8a461484293882d04a20f3c0918517017d02ee091821501ce02ec08040c78a42149c06381b78c4a) (ReplayFast.packedGroup 6 0xc1c049437591e61074207812f02560ab41ba888f06d614c631b805b0e25133e1dc886e856b0ad43f3440d8a5e01ba1d3c29b052e0a7c14783b9074d01be465806f00ae0c5620e840f0842105c20642d1804201aa037c2d1025e04a4095800b000e024426981950a6601540378841107e03d4115853080df04bc094812b099e01ba168c12f0252024c1788091032a0b8c1d084d30a6614dc097812909a6024c17882e307420b442d28a2d114604bc0948091032a001c0a68149025e04ac11681290126103c2108091035a0c541538011003614f40f8853a8a7b20c40ac887e8a7720d40ac88968a6f01540038841107e0b442d28845145a07c40a64533832a04a4095800b000e22a444680f50456028445f448f897e123a298c0a1108914be097852d85d613f214ec25105390e261c481d28a53086c0a94527843e085c0a941b5858a06d21c7c63101a618a21bfc03305ee048a19ac051009e0e3c19a842286f70dfc204837a888f0a9c1548329062d100e201811e84bf0e541c681f680fb097c03e40db860e0852023c0db008d05761b2833e803f057400f83990286111c292c15304ee085c02145238a46149417c82fb13e514964fb82f713e904f609e81508a4725ac4b382f512d114860af821d02a5147e0c481408a3b09f413a817a8a370ffc13a80d68a2f08541b081b5008202be1f880ae8047008c0c384490a2e146c0a2436987460da228dc25303760a9228cc145043e050228bc1870046112410f81448a2b0e8c1a1451387fe040220ac3ff0829028e1d180a28a2305ec12a81768a0f05a40a840af871e02ba282c2f905b113fe11e80fa84670634119817889fb063c010806c843305ec0a8817704de086427644f982f613b40bb44f385b21524044427384e6047a276c1bf04aa0a92275c12f025a007c0ae804e89a704bc09484d1834a0242267c17301e91336094812b01e913261b28a6280f704bc094812d0db618a403d865c87bf0f7c05d44bd834e05ea25dc0e1056609a42d044b9871a0fe421144b7876e05aa259c1f1016a128e126814a893f0084064449d834e10aa24dc17704e205e222cc46308b112661e983d903310706038806b038202c224bc46308810f2e0b381fb02a5010e02183ca863f010c18f40af808602ba150c0430541071e02181c68847010c21142a580860a920c2c18502ed122e115852a891300cc157448787420bc41b044858dee034c324447d8dea0354321447b877603da109c23d02f103c62ff80f1042511e600d83cc88eb0414038446180420414068445f877205aa229c2f700661f140834449830e008c0a04447803e05740a0404380862902222c0b914b5030611e826a80871fac52f88d70086148c293843d05d60302217c3bd06c110b60cb8031029110ae0c78176883f08f40bd441b85d6085220ac453029d103643388690845101615e843487df026404981bd01650fae015803512250fa605e81ce87cf0ffc18a43a581720e921f1c3bb00890f761dd838687b707d405a81d2879b0aac00843cb84b606e415243c3804a05021d3c851109e0a920d8c1b10a0d0e960f981ce873b09b42b7432b865606d21ccc15f02a10e5e17a82a2871315fc0ec428b843a0452104c2c103690816104828b04090e1e239817e814f029c034438182ce05421bec2a703b90da616c85b10681058e0d0816302a10d7e013895c86a307e401a814c869b00b448742bb802e0aea1a5c0b713090d2608280f485bf0bc416f42918522162a158c03905610d1e11580f4868b005c48d4339804e14d2199c5350b02073a18fc235063d0c8e19980b0863f08ec15243198a0a1152179c279023d0b8605c89aa85bf13d422d42dd86ba0bc402042bb805214d215bc033056d0ae608280f8856f0bdc15942a3806e0aea150c21f1511049628e84b681cb0494072429d8a3613aa14cc51b09d90a462e58568801b163400642878b1a160a134c58d0aa909962e0854684c717bc2d1424b8bfa16b2124c5c50809003629b800c824314a400641178242045a08cc121023101f6291807c812b04bc04a4243865e10b2116c02314e502ce09780b2815b04bc05640b1825e02c210ac2a905b9047e094811e841b0aac1a4420785560d1a0fbc2a7057106d615382b683330aac1a5417f85560d320b5c2a905bd053e2908514822b149426441018a42144a06bc5210a2102ee29184f280f30d8c1d18079000e0024051c2d90b620d0a03cc363074601e40058a6280f30d8c1d18a3080e702e452e4067863e102c18c404380ce010c026c47100970aac213404380ce0aac14c817f0086045402680670772013403382ab05be149c292841b086210cc025803e809b107c021840d062a019c15582a1052201cc0d9814f04ca01e402681f70086107c206831505220a740398201029e099406b404d80660a4414e82010a46148402680a301ae0d7415985990bea169405d88ed0546015c3e087c3099a1efa05dc2ab050e13dc0cb80bb116603f6236842681af08b445a82a314cd028e0b588b0809b148c02687ef099a1fa203cc291053a080407e4073883e010c206831508360df403c88eb11f223ec148829d040222c40b5804d09f201cc28b822d049208341798215036a117c0cc85d90c0615ea03cc291053a08041218101045a013417a84f711dd019e0338079047a)) (q (ReplayFast.packedGroup 6 0x63c2c645a388d212fc24644c989920c52050c1f5014105b60b68448885b15c4216459989ee13522c7c3670b1d165602b80531285164e0c6823102f116461ce83248b1f07e41a145698ad205e2202c1570809163617584428b170d9c1a14589831e0bac220458788ba11322c2c24d14990a5e277829701d9124e27784928b0707cc5264565832a11621a1c3a3064a15941a1457b87aa10f22bcc03503e20e221d6c2fd0606108c17483ad02d515de1d180db80ae036a25bc5710295043e0ec855301c103361368324815702ac08784b7019914964d48469134d12b60d38218892311a425f8490873312fc25641438732057c0a18525028115d60fc814a8a4f149c021429789be09d40a7424f806a07c41274097825a105c14b812b053610741ad8096862307c4199423f885608fc135430186220c042114573877a05aa275c19b034613aa2b5c029120d15a60bb823f845608fa2b2ca590bc90c1e18385330a2d158e0f88a4c8a9f15c42c0854f02991586259814c8abf07d4192436f85860dbc0fb428585ee0a122aec22b0401156e28184e6812b013c04a80508ab3014c29a4557806629f4157455586d607d423e455183e2289a0a4c1950291153e25981d28a9b151c0708085144d152e0528068867f298419f454983f605520f7c1f503dd151601b85448a8f0d9401b82b28a8b0d94530815c81bb00dc06e815c8a87101c20883768a83041406541c188260f640e0432380d20c8c03844c985d6132420d422184420e4c540453f825604bc034453d816e0bb61b2803714c50b4601b82d08157096c129817880db0bb4055806c8a7709f4257453783460552298c26f0a61137626e8259017514c6138815489d70a940fd816502a5047e13d811e89b704b409580c8816306f4058419386da0b0c0fb41918326064415244c987e6127427e832d0639057605b815c89770c1428b44b787a20f640b5448781d201421dbc2b3090e0d0a03bc3b7096e01dc1b044b9858a07da259c22b032a05ea24cc183033e05da01ec02700790dfe02b837e890b00d4259447d806e12ea011c2710045086610c8154853b0f3c14e4475804211d2239c46f14ed115e0d3845a880700e40a4428985560a2213fc27f0805007e275801e882b0aa4213440d88c610ca1c7c25909b602ea1c3c3530b72155a1bac4e509c611bc20a4347805e09721a0c0d7064f118c22b432589ee129218ac2eb02d50b4605a8534856b12fc2184291897e10ca133c25f084508be1f88376845b06940a84201835a05ea0f3c039001900f602b82f905b2036c2d2803d14d2021a0cec1f7065201020ccc46f09cd04660b5832706c103b623584ef09c9036e01382f904b903560d4819d054901de1938473093211cc1c384b9033101d600d801080df099c11782910231001e20b812b0252103c0378337000e01761df823d01e9016e0af8434800f01d402d82f100de002c00383a10992221a02dc2a914ca01bc02d805d09a610341548337083a04a40958417025a002c1d080f504560354066834f06b60d042db8287018e01dc42b83db107d0356095812901ea08ac206829b052e002c0ea81e703a2160452c8343018e01dc42b8367107d017603a82db0459016e03a82db025e04ac10080db00b6217c02982d11081016e03a82db01b60a7c1478305036601bc14d812f025204ac09683a1045a05ec206822b03fe03b441e885b03e203cc15a847d01aa017402d862c856b04ac09686b100ba190a076c05301da214a100c07505b60804116c12f02560b42100c8a500ea0b6c037829b025e04a4095828f025a0e8442588bb01ea08ac0ff888903e203cc23e805d00b618d2076c00b000e014c0cb852b03e220fa069c1d50456074203bc05301d901d603b841b00e902861b380f280eb04bc094809300de0cdc20e840f053604bc094828f00ea014c42b884506f2080c41f836703ea0ad203ac07500de103c094812b051e0e8441e8877077a035c43d886301ea08ac06980a081db218c43b8337083a103c14d812f02560a3c1bc885b04060d9c0fa853081a7002c00380d3034e03b442f40d390e213dc0e5835d06c6010443540a1825e04ac22d887109ee1c3402d863280eb01bc207828f00160e840ca807510ee0ef40bd80d710f608ac22d887109ee072c1b3885a80ef0aa406383a100de01dc19b841d082e04bc095835b052e0a6c096822d012f079c066407b91aa10a444c407780ee14cc4238053062901de19b841d081e04a4095800b012e0c9420680a106ee01dc029885b06ca0d0c2db8287040204bc094812b025a0dd203bc0a1107a20fc19b841d081e04bc094812d00160d941bb834300f616dc1438347071e034c03b874c868f04a4095800b04030d1c0e940a19096014c4354097825e04a4095800b000e080442588a51176014c4358097032a03d4444822b0141080619b841d081e04bc094812b025a0804420889f01ea0ddc440822b06ca0dd40794201825204ac1008347081a121403a885b099f0d940f880f280eb04bc094807f010601d43174485881a002c003852b03e220fc029885a881b21140298862874f0af40ab843686eb121402d838e840304bc094809280df080403782a903b6233a100c40d00de04bc09483a700a6133c29984d10772237c46088f305360a3c456820103e60dd2299c12f0252) (ReplayFast.packedGroup 6 0x24c27284e10a120ebc232839e852f16c4277843f066211ac24682db0b46118c262829707a6040216dc4ef087e11ac24684930446119c1da84d101da142416d420d876a04020fec3f307560bf408041fb83fa07ec04940cb81960832275c01d0799018605b806083b70aa40ed402384d6008c21541eb847a07aa016c02d002a14d226dc1f302950b2e197839b0595134e1b18a628673005c19c4419881610641bb44d188d6134a266c2fb0a89129e05b858c893f041424f408f8802023c08f427387fa09ca196c46914f10236196808c8903129c20643e981720d8c14182b3067e12041f4426f84de09e407a4373854e299212fc4191545067602b850482ff0dcc0bf820d008206741f983d104be040225dc39b0229122605b8120854b02d42a9857f0b85094e152842682070f3c08140bd85ee1222058c2a3017a0f6a046c08d016105160c4851f02f205dc0a285190376094a256c0f704e603e2110c23d0401032e11080ca891729fc4b94069820a01a222ac2a306d61674136855e839302dc0e44445844a05c2211c419072207dc18e434785f2015c1a3442184fa035a20ec2590125105e15582a907ea0efa207c435086206ec1f7c22701250eb6236835504190e7e2628100845308a41cf8a8087130f64197810084a7094c1388092800f09dc003437988c611521bac42f083e0ef411e837481670cb405941ef83de0f6a19bc39b0652040219ac36513310c7e1d184ce860b056400b84028603095407c41d181720742176c035029a29bc070416589da111c22c415b85f2056c16c416182c2059404941eb88de156a064c0b90192032c0ea834f03d5028e05c805705ee028a007c00f084d0b6e1298092800f001c2934267800e099a0c0c00703010a9600384f88287001c0a142a1800e12b214fc00707590a6e00384ea851f001c1804077800e01da10cc007097506460038190825f001c19a40d5800e0352057c007015d008e0038022825b001c28b412b800e0862021c007008504a6003831e8227001c1504101800e108a049c007054901ee08e83ee80bf015c17b80330226122202ec5350b020f6a01ec2f7020d001e02f8007108e00f41758007108e008401e85db000e14fc4234007800e233c01e8421082e01642f682ee800f001c094812b01ea08ac0804007882e108401e805d00b20bbc44380b7025204ac00980f7000e0b6c03d8867005e03bc1ae83650082232203dc013082e108401e805d00b20bbc44380b7025e04a4299809311920bc40e4405d80f60cdc02e4101825604b426d80cb03aa0d3c22288b880f714bc423403d807a15cc01e8129025611ec02e406386ca03ba030c36701dd017e094812b0bc500f6443829b025e04ac14788b9016a00f40ff88a303e201ec266822b0af2004c035884700c218d402f871080c304bc095806300c218aa03dc1290256178201ec07b1196177c45c8887016a0404097812909a2219c0d388d3032a221c2ac83a1007a05f441b410180f6232c097812909a2219c2ef88b9110e02d414d828f02020554101805d110e00bc02b83730ab2004402083a100260bc412e4101910e04bc09484d110ce00bc03d88cb00ae177c45c80b511920bdc2ac83a105b216ac00680978026004203dc8b9110e02d40b5821507720e8400382f1119e17dc433802f00f606540bd822b012e228c0bd822b02aa16cc0f480130711025e44384cf032e232418288d280f7221c45c80b502d60e8410a82f10772233c2fb8867005e0a7c14782ed060a01ec45181b303e2122c0bd407b842a221c45c80b511b605ac1dc83a1119e0bb418288d3051e103c08082a9083a0a6c03d8a65012e031c101837911b20d9c27b87f68bb31764146407b910e22e415481e903ea054c46c80c702be01ea176c887119e0bc417645f7910e14cc176c2ed119117d601985348be711b420a45ed825204ac2f645ef85e20a222f6c3b901ed17ae1538a8e8bd30d942e744038072093420145018a02021a2f1c3a101ed177e20781290256105c15585de8bc3001c07b45df877e03da02ec40f025204ac20b805d01ed1776154817c8bb7108420b8a3e8ab304a409580f6862302d418841c587360a2a059c1c501651526231843482eb061c0ba44b7806212dc18cc0310ab1099e0d585488303099c18e413d833604f20adc5a5018a039a09ec15b030204f2187c30f063113561d184d486570b04195843087ef03d41fb80f88b0b014c2c245cd837217322ecca7b0275174e08283228b9f16842db83b6850b015c14240dd81720372036c01b00d9173607d827b03650c3618685cb835a11622e3c11101f517161d080fa8b87037c2e181ce8a93067c15244df88d602fa269c4ef09bd06be0d284d30a9206ba162c2c5086d112615380c68283057c224413f806a09340f885610af104f609f813d0281170e0ea80e3019d06d60da84b9058a05a41fc843707220de22e0c1a509a608622dfc2a9078d16f60b481528b73065417884588b6b0a9c0be4311806a0c4227cc00f028506be11681a5035e13e22d9c2a90021161e2c382388b6313bc22144ed88c610c2202c4ef087d08e601c8a2f145a0abc202840280cb134c0d28065045a05dc11c816709d9124e23584928b5b062410941af83fa06bc0aa458d87460bd4176448f88d2123a1c7c58d04d60c541ea838e8b1b)))) (q (q (ReplayFast.packedGroup 6 0x80427782330226077c24741b78852249c18280c100aa25420ccc48502660c420a4c0b51325047e05b898a82230e8426840e386ea098a06fc363066903262bf8418815f015c029894a80eb02bc04f811f0292005c485807512de04444b9810500260014000895d03e20d9406480e301be154c2b7813514a5052608f809f02530064497411f813e047c00c80c10636253208fc0af023e027c00c83750182252c20f82f7032a10ea08fc09f0032047c0608948823f03142ac411794a60c2c2b882cf036d027e08b80c1013e02bc20f8195125e0154127895c822f027c2ad4111820a044204fc0c1013d04461dd83dd08f609cc15c40f98222171204fc0af06ea027c20f8195063600c44a5894d01720754214857101f205244a485511261027e057809f017202d418d8992813f00c40578375063215c408f841f042603e40dc803100a610a40ca83190ae21604271812114d2051c0a4812905ee0dfc02f8a27049e021c044838503da027c1f6811682930a9c2da83c7124d04a65018a01001e04a40d9411f80a6107c0ca824f132103e60ac8149083d02be1ba80f9015d031611e841f057203141a440f9802e0064001800112ca279c48e894100ea279417b823d083e0ae41a481950742044427940c5876a047a05fc47106a102be2b28375017e03e423180c50a0602bc07f40c5855a118c11e841f042603042c98195035606fc15e821103320de4062846300ae0bdc2ab82390222169407d83a109b2290c16940af89de0e6426882b5015e10f207cc565017e118c11e841f0426164c0d581bf13ca0c3c16082c302020ebc08480f88423010c2778243087906661948317076a100427f40bf817e2592062c42912d902fe05f80c5063627a20a7c23d083e173410940c5829e27ac17b80570062065c06285a50242067411e83a1067608440cc414f81fe044e277846b047a107c08984e10252053a05fc0ff08d602fc4f2412988d604a22b2c37513cd15860fc80b706ca01fa2adc37512e1153621489968a7f14e414384e28667048451681f30666136a07fc42913d9003e2378427001e03fa11cc2f7145e08e412fc2bd017908e6156854909da118c11381150472097c2b24075854e01d2271c1f30ac2295225bc159096d0afe153853e84c710a450541bf8a9206fc2764117822e0afc131856684d30d940f885cf0a9e09a429c859f0a99011e0238596887724c4061c1f106ca030a1bac3bd0ae608f420f821308760dd413e84e28ab316d4272453f88520f1c4bb42338466024c06a8184898b131429bca590b3e0d8c1db446588ca0c72299c429142514be19781768a1b00ac018890a82d71434173816a8a5310a449345278852254228fc42912ed146e01085b28a3300644a44517806a0182286c30307660d82285c535098910b62148a00875b056419c842c852f00644a64045808a0a5c1d644bd834e1164193851b097905860d18160852f0d7414b40e181c21426231843e8a0b0d9c28a450187460972248c02700ae0b7616e825c881f00bc03043a784660f3c1e5809303f614da162c1690589059623680be80c700dc03140ff846611bc05f850308c60de419381ad0356067c12f840f02ca03fa108c4f504210316062858680f30bd403c42b18562136a199c13306650c4e18985ca848b09142b642b182ae15220eac03105d905760ea82b102b90336066859c838b15240e2840c85630d3c248414b807228bc51682b1074e052a108ca2b05ea084216ec2dd01dd13e624d89d689e307c4185c03914da294a17fc2ff061507f60f485bc82d708540fe816a87eb27c427b89ea84ff09fc19842e987ea0de2173c2e905ce04021cec1f907fa0e7425244e589ca006400a891689cb24d400b890082cb059413384dd89860fbe0b7840c82cb0c9c285850d088e059404982270a9106fe0df83ee898b07cc2a742b786c60ada24dc9e10746276220ec18501250bb602b8534849b0bdc03c41e781720d8c2e741d9803616ca0a8c0210ba50386138841c810b062c0bc408382c2054203fc02f00fe0bb4070847d0aa6020c0ec407f80fe1684159808501020934513407f8a72079c03f8a2689270464249816a86170c2c080449385d20402246c017003223fa014c48d006a00a2246c48d12b600ac482448d806200bc2464225844a14a2246c027121d00a60178029121112260ca812a88e328b4244439f802e2442068c1f1073d032e06580d088b700c4280424f816a093a211c0310b09102e1cd842282b7015c0ad407b881601ea078c25101e110d615480c6883302e40e743fd806a15d2034c02100d10e66234839882ff11c40bf4389872a0e221eac3d509b90fee25883fb095d0fe6278848e879f066c0c243ab82ce131c219439f83ea277a198c4b5095e150c20c83fd07220402197c1bd093606ca097c3f907f6116a094c4ef0251033e097821f019d0a761ab804281e30a741e780f085df07cc4c542db869e010a14bc3a11465096e2148a24838710a450c412984fa09c4270404388d6010c213411389ca0fd4270403f854e00fa021c493052e096c23584ef091a088c094843d0226070c20f827d0085070e15484ef08d61384268823b07a60644177411389de11ac246849304460a5c12d8129022608f42704113887a0cbc0e181130869070e13e841e825313bc23581c30252) (q (ReplayFast.packedGroup 6 0x12cc513419d882210241df41658172173c19f828709060742058c05302c901be4c081d504f201bc4df89b705ea0a3a037c4cb016a00dc4e589c303ea0dac17a8397050611f4058859b0b3a08ac2d3857f04da073c252847f048213d427d89c908d6139c1d0819d00dd0a3e058822b016a14f407c855484f302d4147836504f207d44e08343136d0a3e4e689cb13860bd422a4279939e129c4e341d586ea260405a8037137207544df89c104cb157c29b85e484b700e412d426185ea140212dc0b9098908b64c089ab138211544df4215808a084a104c2d10b0202d401b83db03ea0dac11585c7021d07f614482f108aa08ca0fbc375136d07b61fb82f283030bd44c089ab006e0d940e485470a8a16741a781fd0301048e01982fb0245075e17089b883ab26e41b189be8303004c1524165802a17620adc2ff06c1042617d8053039103961b1832480930124135407b84ce1072024c2eb062a063c1ea844280830bfc17382148007242c0178108800301ec0278149017216d41538001000624a4510802b07460b7402a8208800716d40a480b900f6000402782a700060564015842909b615c42b7826514b2075429a857f00aa0e940eb813b02b6026c28a838306ba0d9c0fb8041057a0b0c147804907820e1c072415b83ba255209dc1dd125d000e03d804f029216d44958003062624940f68910800702e4286890b00ae05d2000c0010006005c0ba892880f701944ef85b512360b240a480b9010204ec4f0849b0922258c189816502b6060421489dd00f624f402a82bb130d01ee2c985d50bf2135c2cc822b09d205ec0ca80d5089e112c0ef84c705e2117424a843100f60e2421e415b8292020409d849b04d608ac05089868277137c06440658542052405c815b002e10a4032813b0b82164c1e7897b12ea25e409581a30126059c0a9895d03d2162a09dc057004e069416e85d50746286c50f82f90b260f3c095819503461134049845d0755019603284df12ee015c013828d14f60a84060841f143225440ca82f9027508260ee895282b716d4494815b039b0a84492415b829216d41538429124e0f1c49583a30b82242c244815a829302040a489b8834b009c176417583c20cca0a4c149016a02044c94149829205d40e68081054e10a40d241cd810200ac00b8a1503e60ccc0dac055047e25320d2c0c71425064e0cc899282eb16d40408922829316d4040892313b226e40ba80810542284417c80570912052404082a708520ce450985d5018e0f1c50a80e7142d05d62e08972813305d404c417f87460b720bac4b90b7a12ac16241658626276a04cc1b5010305fc1b98081135602040b280fe81030dcc0b28233032608240b2808104b6271a040c2a701020594104803503e202d411f8097027e01540d24081832602040ba809913bd064e1538a6506560a9c0c98a65006a07d405a8209054e03f411f8097027e069402a833b136d069629380b283270a9c5328175810217040c940b3926a01544db4099834a08b40e6801f0702080c298827902ea02640598090849f1164210837884130c1c040418193b613dc4f040e387be10fa06cc225150102061b98080813f0bf410440818102086407189b701c6020410c835e81030cd4040809f01c627141dc845f025a04641818180813f020421481651431020618785bb01020cac04f807701b20ca44e040d9813e05fc4df80b5005e07d44d08077138213dc009812b025a10540ca82f108da113c1c785d50bae174429a828704da014c0e784a108fe24e204fc0e3136d020619580d9032e00c42dd8013013e051c0bf80b50ac607c412782050ada108c130839f0a5608ac2b4817b037206cc13d827d0102081e11f8952810313dc07380810e7d036606c82a7085203f44ee4181895a0f840c0810106da081a06cc37101b210521cfc42902ca287a1b8c0e306bf0a9c19dc0fd04c50cd60b28212865705941194329832e158c2b6826103b626fc2f780e6861f0594108405d805e0172185c9a1003224f2182c39f13010b4e4e0801712550b3e4d5801712390b261a289a0825304a44b042c79216005c4b042c1923a00544a041e1800a00040f981350272078426d40e381c60a2e00983cc84e700644a940e3828a038a122c0210799090e02a892c81c70a9c07e80e284730be40cb82450b05038e119821301c6084402b813e846715344c0421381fe26aa108c51f12c1068621489f88107024c0d08082822b04544e040e386e6038a106c025028505160128144817f00d405f41ed816e163a031c0b700c506fe204840a836f0aac07e404f8262013a09fc0b5027d038e071819382ca03244d041158852287a071c2ab084e03660bf819308da045419582ab0022038c1b883b10082100406c8206835300bc2b540898b8e0222071c0e30201045608a828b02ce054a084c35f1221038e1d481090959032621489dc80ff07cc05a836b00fd01d61b281f1006a0bd451584f10b3a04cc064404f837e0c6c29981a901c606fc03a804f03da107c0ca80b9036d06a60df831b0a66038c0df8075009e07b405c84291402249c153837d0ab200ac5478951143a015419940e3837e038a027c41f035208f4027823283db06fc07f404f803a05bc07481ed009e0b24163808b01ea03ec084820c83db00740b78486837f01d420f81a9047a) (ReplayFast.packedGroup 6 0xc12083c00300ba005c0ad84e5000a2494055830481a7146c27240ab85f6133429e8547069e0e842ce8461057215fc069405d80ba259402e82b30155039e10a89ea8157000c02e80ab05ee015c4f480df8392262a055c0ab00ba0aca055c05d0156037c4f385bf086a12f206fc05d01fd02ae02e8003055a279c4f589e909922504084898a80bf0d8c091405d8006017402f80ab01be06dc4b940df80ca032e4bd80b1054225d2058c4a712b902b602a892e8157017c02e80ab0be625c2055c05f00ba02ac05c89728157000c4b8897306ea10d44bd897912ba12f4061897480bf01740db805f013702d405c899280bf000c019805d08ee026c055805705ee017c1bf828d04ba0e141f285a7020e0c841e288cd124623441e785c9049217c4125899305ca0dac02c809d142a049405684bf0c0a031a055c09b00ba000c1568065140e10d42648a15129a12f4029899314220dac091409b800600cc02e809b00ae0bdc0e4825d07420e8c4cd809f847a03b204dc2a100060174032809b14120bec4c881c901ce02ba04dc2ad0552031c264803301be173c006805312aa253c4a980c31261019620f81a7074e044a02ec51f00ba000c04f842905ee015c0268a1d046602d4093405d8a3e0194001805d0135027e02e82628137098c0198057024228bc17b85330a8e08ca04cc2fb05ee288a02ec00300ba084421483b9055a076c2648a1d12a2014c104899680bb0844214800300ca012402e4065817214ca02ec53300662544029800d0bd2265a013c441092e1192001c003136a000c0408027135e0b840018081004e26bc02e89b300ca26b41d1895f0b6a2454167849080cb0264001802712be245428d8933010226bc1708166804f0df42da80810006075c013800300ca05240e883a309ca05fc0d4809b0922256204dc1d109ca05fc0d4890c80cb000c05589b6804f000c02e89c08007000c4f2800312de009c155800301fa10b2030c46d06aa032a013c00300c2027c001802713f6019404d80b1074627f204dc137026a146424e818f00ce27fc0b482f90ea902260d38506804f027c001805d140a10a44fd802701121274095402780ae0a94095891f004e06942fc89fd001a16ac2db83a30a2a026c12e82d707060bc41e4845706a613d410784d509ae17fc12382988257247c4fe857713fd039e1e7818f02a102c615089ff068e263a04fc51b0006027c05885f300c102c6001842c813f0aa40be80031292000c04f842d036e27f204fc2a900a60194001805d085a247c06384bd0672280c4ff85e5010f03644c740658006017450240038006259404380db054e077403280870b6a000c24689e7123a0e8c08f8490810f000c04089e9010e0264095812d011a14b2043c0650132000c10c812b025a0654178891d010e251405880b71319021e48e8027025a0bc409581951282014c04e808705aa175404f80e713dd059e01381f480cb000c02e89f08007000c05582a70422031c0008970800702ac2da808100ba071c05c8003039a005c032824105422822001c0ab0102071c05c85b500ba000c00b80650aee02040e38167141a0a9c063826282cf0a9c0b381dd015d059e05c83390bca04064c880d986ce157a032c2a700ca10a40638a1e800702e4490892b0002015c17c83a306de0da400180d9069e0b74009854109c902ae096812b0336068c10c829f0b260b0c0df809302ce10da04fc12d060604ac0cd81a3013e0dbc1e580d9020202ac04941f58256090c09641c582d207142de41b188c606c41d581910809020e11a808281b702040e3405d80ba279402e82828113005c48f405d80ba26d4143808106ea09e42da82a1054e0dd40ee84e50172107c11e8195122e26dc4dd802700ae0a3453d80db05f20e840444015802a2462030c0b50172267202ec05d00c20a9c0ee8375054e07d44a54061818a252202ec31b00ba02e44fe814906ea281a02ec05d00c216d414d82bf025a0bc40958195085202c42df8926853710a426f8a0a80c30a6c4fd405d80c201720faca8f000101862f5800080bb0c6c02a8019074e263c4b789fd140600bc0fa805d04560182176c01912610b4600c8940859302044f242c585ea039a15dc08113690ace15580fd01fd0a9600c801712050a6e2df842c82b7005c491404180860d5c1ac80410766056a147c3f513dd0196507806513e109e613c89ae823b04741df406b87a601aa0e3ca07029227a20a6c4351425043e07d81c701ed03e62c8814c80c30d9c08780f900c10a1e26f82108507137c10942798292270a058c02701610996029850a8487065417880b084830e8c248422d87ae0efa037c06f1375075615580fd0421073e1b5855e80df01bc18d81cf009a01ba0e7c1cf05ea08b20e8c0570485073e4db806f03b626dc03785ef045906be283859305350606089821082cb063c175842b065e13f2066c0cd145504660c1817680df26ec03789aa81870d9401b826480df01bc4c08037016a030c4dc896106ca0bec15985a10a72158c4d08119136e129c02b837f0302270406284e48233258401b82fb06ca02d453183a1055a0d8408c831d08020aa41d082fb018e03ec4de822b02c9005600a89368187260403789b9039e26dc17a84a71382107c0d78195018626820e7c365016a00dc2e781af0a720a1c4d081f103a6))) (q (q (ReplayFast.packedGroup 6 0x1dc4ec40cb8196013c0a280e700dd032e06584cb01c1039e1108004819705140a480b9059a013c2da85bb00260df448b80b30056142c2f580ca81c714241ef849680cb01941a040e1828a26d40278a04805f00cc0178988818700a4098800280f3063c02fc52f00d100a6014804108920322020c04113ae0aa401480c7019101064ed802900be275417a8987085201044ee82db0a89017e4ed802913c227544c384a7008301344ec4029805204c400189d0805300a40208131000600044eb40418262000c4ef813100062754098800313b600a4098800313ae00a4098800305ea10a44ee804113b20f8c4f08455130d01064eb807902262782014c1310006274401481310006276421485f313b900a60988003005201040b5829d01910106046805f00820322014c131000600a44ed89d513c2277c061898680bf276c098830b00be035e06b893c80bf27544ef805f12c500a618381310006023449e81310006276c09880030052035e0298962805304c4001808d061616d401489e113be00344c385e701b1023621582eb083613f40b280a50119032e0a289be818b00e400685a108c60ad414882bd02ae0abc2dc8402817f095c2a540bd833e038205dc2770a7502de10c8189060e05dc0bc8271036606ec1e140b180720faa057c28101f603d4287822c815b12d407d84c1045d02ae01285b2813f152425d840c8133279c10c89ea812b02fc4c5408f859a02bc0564083815e25c2030c0b9007207c4030406588b20ffc1934047813a011c05e40618a9e0d9404a402d80aa00b201ec53d05be072a000c131000100561558a64801f00842a040038b82000a003c00b022d00164b08005007a26e2002c061001e26d400284df00c9001603280051376065c15380311382031c4d58981137e07c41b380f8800b019426f8065000a086415389ad0b6a02e400380c7138d001e01881f3047e07cc01880150a9d00161538065006216d40418005059e27044c08007018e26fa003c53f0b6e001a041c2e100ae00c415380c70105019600789b500ca0dd44db8065013216d42728057054e00c40478a8f010502660628064810726ac28589be80cb003c4da808300ae0264119806504250266001842b04d6063c055827103660a5423380e30881023e05b82328107084c4db800f136a012449a8053046601962ac813e801f00f44dc80031342003c04780650106026411e89b106c60adc2ce804301da295c1a783a10679026605c82f7006602c41d0809e8107003c047806500de003c28181110a060a141ae839880cb0194041806500ae0bdc03789b307460b642d284bf145e097c2764065813226fc05c803300ca0ada04cc469097e270405c805705ee00cc05183a306ba0b6425885a90175023e04c808e8163134c4df408f816226aa044c08f011102c64db825b0162260a04cc099136d02ee0f4854e813310d400740858462021204aca590b3e0eda007c03d1372018400780cb012a02ea007c09906ea02544d8800f00dd025601980cb05ee035c4de8095137d035e05c80cb05ee0264019806f01a6298c1ae847303d2015c17b8033146a153a069c3a103d5032e0fb80988177026415b85a10a72107c0ca835112fd026601e89b9000626844d58099130202c605c803304d102664d5803d136e02644dc40ab88c609ac0c78497087e09641ef40999382028c1b28232802b24dc00a8318812b07cc1f4408f8612118c206854907360cdc173857b092502261b082e9049d020e4d9824d136100f615d831b009a00f202ec459064e0c2428e80d6807b26fc4d58061006600f44db828905e2019c4c0403d937e01844d5804b08da01bc04082cd08c600f41718497087a063402e403d806600f422985a5057a28b41584067816a0a8c032c53f0b41018600189a080bb02ec2038413062e093a003c0b70a09000e0018007054201ba003c00700c20174001812908f202244b88973019604a403380650105019e265808912e204a400c82ad00ce25d417a813b020a1864214851f01e213bc30f408983b204a2003c10700c2017400182a101120bdc1568067000d022615082ad00ce282417d8007827204dc09a81690b7a1d5428380070ec9020e0d881c480cb04142de83cb010607b41a4406180ca01840ea40838476020a032c2a100060174030897312ea041c4b88065016225ea032c1af03010186032805d00c206dc044406180c2000c02e803300ca17744f380d301cd0196150806500c2047c4f4406580c2000c15681070a4600cc4f389e900ae09741d1821300ca27c2030c05d09d60182044c5bd02d2103410e854902c6141c0e2812309520de4047844707e6043a030c09b011201840db810900b901860448107000601740308095009a17d42ea8507063606dc2148195143e28641628a1c812b06dc131408980ba0224001805d020e026405585f50b0202541e7812503c60fe204ac01d02d216f428381e90336068c0e9822b04d602541128202824b07ec0924099815610a429980990392265a055c057015e281c50480ab132104960a9816102a9048e21381690b7a12040e24109809a0712083c5dd00b9034e23c859480c311e4057405d80ba0b1c02e82cf00ba005c00980d309ca0414030852881a7017400b84e502b6034c4908107021210a40d889268213000c16980a306ca) (ReplayFast.packedGroup 6 0x7c40088055001600d4040823f12910056001828b002a0c4400c4015802a02d400cc2b3001900561458003006a00340908133145a12141fe89ee801b0514002800d002a01ba008c1450022006c00c8005061a01ba00cc01b003205142f982128033006c2f9801b028a012400c84e5003e000c00881450852147c0268a1d00fe08ca00cc01b0092007c0018375028a10a428f823312a201740f880b50032108c0e1401f803617cc00d830d06ea00440a28429022a070c02681fd1439006e0db8263002205140378005002b08040d68014802302044fd800d010217cc216400d828a0aea004c0030062280c13289488007000c01281430011000e0018009801a275c011800900aa0042004c1450042002400689d700360bc417b82f512c6172c033401b803600a4013401b828a00ec00d8027001a007c4eb4023803605140138021001a275c01189d10172246c4b182f700ae001400b801f8a02007a011c145004e008c23b8021055a002400689d7005e267c03580b9044208040d689e104560e8c4be83650142072c07989a90a4a13d40f484b5095e04bc1c88376805f009c010800d13ae00a40618221040206b44f0822b130e0e8c1b2803c805302e41a5401b8042006c010803312c6051401389a10086088410081ad01110046008893c803f007c4f0402780122762011c0c9028a2682010c00d00522752004c0810012275200ac31b009a01941934009855603f400489dd08520c6c01b89a08013276c01089dd010200344eb8015008200240058044804302040a28050801b0034010802313b100862f9802313ba02ac010400d8046274405580b900b2030c10c830d12c600bc00680590172030c186802701ad003602c803b017210a44ee800d0186086415489d503ce031c4ef4059800a0c3402c806a808301040354067800603c200dc2ad0035017e0a2805e80b700e40334059805202dc10c808113b22684021c0ed13a100a62da891b010227644e889d7054e00a453289a0807f10ac2c4841b08a2023201dc00f061500a600082cd0b6a0d1405c8081055a00a4084849101a613e201bc1890a12038c149825901f1007e02c80230076277400f8043085e0bc41548a8f00d200fc4ef8987006e03441f4403b80b2007c01185bf0085007e01f82ad00d2016c00181410076007c04f82c113d6279c4a082f500aa037a01fc059007e008c4e84069863627a4034820d00d900ee0af801f0ae600ec21c83c280db0164036406980b2000c034806d80ee010a034c00300b7274402cc145009e26ac0a28375009e032c4db4043801e16b449e89d71342032418583e300860d3c02a803f13b203744c3403f807e0a9c547803f00b2016c1de83070432053a02dc03f00b2275c000803f00b20dcc4d0405986e6000a01fc02313a900ee0af805b059610ca011c20d0005008621489a0803702c401b834c801f0304011800f00360f640c784748037146c011800f003600fc11b8231093e09140828021031e01a405380930856077c045835b033a03da00dc18f048a008c24f8021020a004400781c10a3600ec1ad81e50006077c00d8078804700440c78022807f091415c834907a20472011c229004601640348475085609ac2c98271037a024c22280eb03ba00fc21b4059820a008400185c1027a061c008832280a310a4035403b882210241df84ac803702f40bb4011803600440b6806d01d200ec036801b00b20144155849f001e077c1ca83d106b5016602c806c8077017c15580e701820aa427c803a80b3087c24f403b80da082c0608059007603a430b849f001e0414111807d0c361884311838b04a2040a036c08500da024c054818300d101b611b817b04f60d22035c06f1345017e02f801b00d601b410d8217093d01b626182ab084a0a9c25883fb0a860ddc1c9838d019d01ae15580e7054e0dec102806d00d601b415580e7040a264c15582a706f601c2036c9990556039c10282a706f602441558a1480bf0aac07382a700be0dec102806d13322854153809194060d9430e81f113dd01b6155805f01ce0814153837b00d601b4038c98f06c60bbc30e406d8556264a035c2ab054e07e430e836b06ce27f202fc2ab01ce109415382a900be01c400280a51472024408d81ff066201ac28183e7032201b2035c0e703fe029400d806b015901c602f82ab01ce1094153801b009e01c40528a390122046c0ff806b066202b608885130932024a038c0e700e207fc082826e80e3013c02f82ab084a0a9c00d827f015a01c408c809280d702bc086806a815f0aac21282a9015d01c615584250552042c07a80f704aa01c41e980af877e105c1f884b4815b0aac21282a704fe013c02f82a9046e02ba02fc0e701760214133805f0556109415381b902e6024c13b827b04fa02b205dc01b01aa062c05f8178815b02b405d411182160c042a5410f92ba014c498410993aa0c4c4b14107844e05c2078c0f113a501ee133807a81f305e40bd818d04cd01ee07c817a80bb017426e807b02f6022628880f880bb017403d816f011101ee0d5807b031a02f605e8178804f086420d82eb031e0c2401340fb929e014c4ba40f9864e09d403d816f01f1019613a806481f31034261806481e326944f180ed8172030a04fc25308de027a073c01f0005027e129815f08d61034290809e80ef)) (q (ReplayFast.packedGroup 5 0x26e44df8007136e26ac06589c1074602cc00b85171301001e0058003028a26ac4dc800504b60c1c00440018016000c00c800113d2003c168800712ca00340048561131500360058003001e0034166894100a60b444f48099032e0252006c00b1282014c1688003009e27c44f489e70746103c4c540078016000c00782d11282013c4f889e9000e279c02a83a30a2e262a003c00b0006013c4f4800d061a0564147830700120d8c1ce898a80030064008800b000607cc0a380010012001c0be820506f618741b1836b1325001e0058003001e0004004801d0072001c0ac89231202248405c805502e9001e00780010012007400580030072136c2b7857f0ae2013c04d817514aa08ac1008007124a2824016894e800f000c01c84db0ade09b40f9801b06c603940038a0e8037002c00d8a16803b002c0018039009e096c18685dd142e248c508815909b615bc136801b839e264a000c001060e0c4c2da8003009e051406d8a0f12422824015815909b615bc13681008023000c00c81e103e60514008801b001216d4007801d01b625c44a58921017212da00ec00b0006143404d8003009e05d429f85e7043203ec00e801f00a625ec06c895c803f086407d801d12aa0364087401b802200640018039001e006c0ba801d04b6020a00ec00b12e6014c4a6401b8016026a008c00b000600640f0804f000200240078039011e05d405c8a1712e6122c4a682391422006c00885328037002c0018039028a051c4918159013a011c22d82bd032a15242768185020d006600189ef001e09cc4a9801912f2014c09f89988033002c4f78a15000600645068307001201844cc401984e6254c4f7800300aa06644cc4017854e025a00ac05504c10026004891f003a16cc00a89fa8023164c0084015800605144da89e5001e14644a48055027e263a004c003005600244ff8017002a27ea00bc00b13fa279405c8003028a26d421680e1086a280c29f85e7010d00260058003028a26d400b89fd13ca02e42168147002a27ec21a803f061a00244b740158016000c0a289b502b2005c01589fd13ca02e421680e10746003c4a4805502ea03bc2518a0306ba07a4196401180f6131c1f7400d855205f448e400b801a002c15580fd132d0036214800c80170134006801100060054005805700aa006c025846d0032007c1b5842912ee06b4100822b01fe016c16f81ee803f0684001803503e210a411f89568037004400680030032006c4f78035009e07e41b589f1019a27aa00dc0190022005400d800303e201540058035047e016c17a894e8037000c0f88011002a01540058035040d006600a82c90006) (ReplayFast.packedGroup 4 0x16000c0a28007001a036c0048039140e27a4002800102b6026c4c981f1036a0662000c00b0002001c002853308d2109c001800d140e27a402f8297129a01540c9400d800e0014000842900160532003c003000a001c05c800d001e002400880130b6a08640248429124e25dc50c895100a60eb2009c0050852000c0a2800f0012005c2da8011001a001c0028a0b124e25dc0ac8057090a08ca008c00f0012003400380b90006001402783070b7616d40098011143e282c49383a300560b7402a837d12a100462148004801f003c006854d0009003e006800700060014027806106ca10a45058a1f00ea028c1d18a1912ee1574267400d800e000c000800d001212fc00781f106ca052c2be85af02ba1062007c00108d210540078003001a002401c800701720014027899b05da2644498801500aa03144ca400d88920002003c001000e11a40018005009e27c400782d1128210544f383a300aa112400480631315001e07f80058016000c0a289b9135602e4002800f000e00242da8017122e0c1c01589b70166032c16e83a31381001e0058003028a26ac4dc800500de0884100830d138208ac4db831f130100060058003028a000400289b9137e26ac0078007136e032c4e083a3001a0024037855d00e500360058003028a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16951 : (runProg 6 (evenMask 217) (s16951,get4 s16951 0) p16951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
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
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  intro h34 h50 h67 h69 h74 h75 h77 h85 h89 h98 h115 h116 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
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
  have u117 := (R u118 (R u113 (R u85 Z2714 85) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s16951 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5706,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1408 u89 89),(R (R Z7738 u34 34) u98 98),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u112 Z2436 112),Z3880⟩,⟨⟨Z315,(R Z6242 u75 75),Z315,Z315⟩,Z1624,Z2962,Z4950⟩,⟨⟨(R (R Z694 u10 10) u13 13),(R (R Z6721 u34 34) u98 98),(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,Z2010,Z3236,Z5078⟩,⟨⟨(R u85 Z1122 85),(R (R (R Z7310 u34 34) u75 75) u98 98),(R u85 Z1122 85),(R u85 Z1122 85)⟩,Z2242,Z3560,Z5365⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5849,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u96 Z1451 96),(R (R Z7768 u34 34) u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2485 112),Z4700⟩,⟨⟨Z359,(R Z6408 u89 89),Z359,Z359⟩,(R u96 Z1656 96),(R (R Z3021 u51 51) u57 57),Z4977⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6840 u34 34) u98 98),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2041 48),(R u112 (R u96 Z3300 96) 112),Z5193⟩,⟨⟨Z1181,(R (R Z7491 u34 34) u98 98),Z1181,Z1181⟩,Z2295,Z3651,Z5416⟩⟩,⟨⟨⟨Z154,Z6050,Z154,Z154⟩,(R u32 Z1520 32),(R u118 (R (R Z2783 u114 114) u117 117) 118),Z4907⟩,⟨⟨(R u74 Z502 74),(R Z6506 u89 89),(R u74 Z502 74),(R u74 Z502 74)⟩,(R u116 Z1850 116),(R u116 Z3086 116),Z5002⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R (R (R Z6982 u34 34) u89 89) u98 98),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R (R Z2108 u33 33) u57 57),Z3337,Z5258⟩,⟨⟨(R u96 Z1241 96),(R (R Z7530 u34 34) u98 98),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2348,Z3756,Z5565⟩⟩,⟨⟨⟨Z260,Z6120,Z260,Z260⟩,(R u96 Z1561 96),(R (R Z2866 u52 52) u54 54),Z4933⟩,⟨⟨Z538,Z6576,Z538,Z538⟩,(R (R Z1923 u69 69) u117 117),(R Z3153 u117 117),Z5034⟩,⟨⟨Z1021,(R (R Z7085 u34 34) u98 98),Z1021,Z1021⟩,Z2202,Z3454,Z5340⟩,⟨⟨(R u74 Z1350 74),(R (R Z7596 u34 34) u98 98),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2389 112),Z3854,Z5667⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5712,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1412 u75 75) u89 89),(R (R Z7744 u34 34) u98 98),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,(R u112 Z2473 112),Z4060⟩,⟨⟨Z326,(R Z6258 u75 75),Z326,Z326⟩,(R u96 Z1643 96),Z2988,Z4958⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z6735,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,Z2017,Z3253,Z5086⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),(R Z7323 u75 75),(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,(R u48 Z2254 48),Z3589,Z5373⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5865,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u96 Z1458 96),(R u50 (R u49 Z2531 49) 50),Z4745⟩,⟨⟨Z391,Z6418,Z391,Z391⟩,(R u113 (R u65 Z1704 65) 113),Z3032,Z4983⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6846 u34 34) u98 98),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2061 112),Z3319,Z5197⟩,⟨⟨(R u85 Z1188 85),Z7499,(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u77 Z2328 77),Z3668,Z5467⟩⟩,⟨⟨⟨Z165,(R (R Z6064 u34 34) u98 98),Z165,Z165⟩,(R u32 Z1530 32),Z2807,Z4915⟩,⟨⟨(R u74 (R Z506 u73 73) 74),(R (R Z6534 u34 34) u98 98),(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,(R u116 Z1864 116),Z3101,Z5014⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R (R Z6992 u34 34) u98 98),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,(R Z2133 u73 73),Z3384,Z5272⟩,⟨⟨Z1255,Z7549,Z1255,Z1255⟩,(R u48 Z2359 48),Z3762,Z5588⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z6132 u34 34) u98 98),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u32 Z1576 32),(R u113 Z2921 113),Z4937⟩,⟨⟨(R u74 Z605 74),Z6600,(R u74 Z605 74),(R u74 Z605 74)⟩,(R u118 Z1958 118),Z3158,Z5044⟩,⟨⟨(R u116 Z1025 116),(R Z7120 u89 89),(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z2208,Z3465,Z5346⟩,⟨⟨Z1360,(R (R (R Z7690 u34 34) u89 89) u98 98),Z1360,Z1360⟩,(R u48 Z2404 48),Z3858,Z5682⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z5785,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,⟨(R u32 Z1426 32),(R (R Z7750 u34 34) u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2477 112),Z4084⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z6268 u75 75),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u96 Z1647 96),(R Z2996 u114 114),Z4968⟩,⟨⟨Z724,(R (R (R Z6769 u34 34) u75 75) u98 98),Z724,Z724⟩,Z2021,Z3260,Z5129⟩,⟨⟨(R u118 Z1137 118),(R (R (R Z7354 u34 34) u75 75) u98 98),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u112 Z2274 112),Z3615,Z5377⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5966 u75 75),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 (R u77 Z1500 77) 85),(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4778⟩,⟨⟨Z404,Z6436,Z404,Z404⟩,(R (R Z1789 u33 33) u51 51),(R Z3049 u115 115),Z4993⟩,⟨⟨Z883,(R (R (R Z6922 u34 34) u75 75) u98 98),Z883,Z883⟩,(R u112 Z2070 112),Z3323,Z5202⟩,⟨⟨Z1192,(R Z7520 u89 89),Z1192,Z1192⟩,(R u77 Z2334 77),Z3701,Z5542⟩⟩,⟨⟨⟨(R Z191 u67 67),Z6076,(R Z191 u67 67),(R Z191 u67 67)⟩,(R u32 Z1535 32),Z2823,Z4924⟩,⟨⟨(R u74 (R Z510 u73 73) 74),(R (R Z6543 u34 34) u98 98),(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,(R (R Z1892 u33 33) u53 53),Z3115,Z5018⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z6998 u34 34) u98 98),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R (R Z2158 u10 10) u34 34),Z3425,Z5312⟩,⟨⟨(R (R Z1279 u17 17) u57 57),(R (R (R Z7578 u34 34) u89 89) u98 98),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,(R u112 Z2375 112),Z3822,Z5612⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6154,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1600 96),(R u113 Z2933 113),Z4941⟩,⟨⟨(R u77 Z648 77),Z6640,(R u77 Z648 77),(R u77 Z648 77)⟩,Z1977,(R u118 Z3202 118),Z5056⟩,⟨⟨Z1036,(R (R Z7129 u34 34) u98 98),Z1036,Z1036⟩,Z2226,Z3505,Z5353⟩,⟨⟨Z1374,(R (R (R Z7696 u34 34) u89 89) u98 98),Z1374,Z1374⟩,(R u112 Z2428 112),Z3863,Z5692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5827,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1444 96),(R (R Z7763 u34 34) u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2481 112),Z4160⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z6362 u34 34) u98 98),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u96 Z1651 96),Z3005,Z4972⟩,⟨⟨(R Z748 u13 13),Z6798,(R Z748 u13 13),(R Z748 u13 13)⟩,Z2026,(R u48 (R u32 Z3274 32) 48),Z5151⟩,⟨⟨(R Z1172 u21 21),(R (R (R Z7360 u34 34) u75 75) u98 98),(R Z1172 u21 21),(R Z1172 u21 21)⟩,(R u112 Z2281 112),Z3644,Z5394⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5996,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1507 85),(R u118 Z2776 118),Z4848⟩,⟨⟨(R u1 Z426 1),(R (R (R Z6494 u34 34) u89 89) u98 98),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1815 u67 67) u115 115),Z3075,Z4997⟩,⟨⟨(R u50 Z903 50),Z6956,(R u50 Z903 50),(R u50 Z903 50)⟩,Z2084,Z3328,Z5225⟩,⟨⟨(R u96 Z1229 96),(R (R Z7524 u34 34) u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u77 Z2339 77),Z3708,Z5546⟩⟩,⟨⟨⟨Z247,Z6096,Z247,Z247⟩,(R u96 Z1549 96),(R (R Z2836 u115 115) u117 117),Z4929⟩,⟨⟨Z531,(R (R Z6562 u34 34) u98 98),Z531,Z531⟩,(R (R Z1897 u33 33) u53 53),Z3134,Z5029⟩,⟨⟨Z992,(R Z7054 u75 75),Z992,Z992⟩,(R u74 Z2181 74),Z3434,Z5328⟩,⟨⟨Z1316,(R (R Z7590 u34 34) u98 98),Z1316,Z1316⟩,(R u112 Z2385 112),Z3826,Z5658⟩⟩,⟨⟨⟨Z308,Z6164,Z308,Z308⟩,(R u96 Z1604 96),(R u50 Z2957 50),Z4946⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z6696,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,Z1993,Z3224,Z5073⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R Z7135 u34 34) u98 98),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,(R Z2238 u75 75),Z3531,Z5358⟩,⟨⟨Z1380,(R Z7730 u89 89),Z1380,Z1380⟩,(R u112 Z2432 112),Z3871,Z5700⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5707,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1409 u75 75) u89 89),(R (R Z7739 u34 34) u98 98),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u112 Z2437 112),Z3881⟩,⟨⟨Z316,(R Z6244 u75 75),Z316,Z316⟩,(R u32 Z1632 32),(R u50 Z2966 50),Z4951⟩,⟨⟨(R Z697 u10 10),Z6722,(R Z697 u10 10),(R Z697 u10 10)⟩,Z2014,Z3248,Z5080⟩,⟨⟨(R u85 Z1124 85),(R Z7318 u75 75),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u48 Z2243 48),Z3561,Z5366⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5852,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1452 96),Z7812,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2487 112),Z4704⟩,⟨⟨Z360,(R (R Z6410 u34 34) u98 98),Z360,Z360⟩,(R u96 Z1657 96),(R (R Z3023 u51 51) u57 57),Z4978⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6841 u34 34) u98 98),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2047 48),(R u112 (R u96 Z3306 96) 112),Z5194⟩,⟨⟨(R u85 Z1185 85),Z7492,(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2312,Z3654,Z5417⟩⟩,⟨⟨⟨Z158,Z6052,Z158,Z158⟩,(R u32 Z1521 32),(R u118 (R (R Z2785 u114 114) u117 117) 118),Z4909⟩,⟨⟨(R u74 Z503 74),(R Z6520 u89 89),(R u74 Z503 74),(R u74 Z503 74)⟩,(R u116 Z1852 116),(R u116 Z3087 116),Z5004⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z6984 u89 89),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,(R (R Z2109 u33 33) u57 57),Z3341,Z5269⟩,⟨⟨(R u96 Z1242 96),Z7539,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2349 48),Z3758,Z5577⟩⟩,⟨⟨⟨Z265,(R Z6126 u89 89),Z265,Z265⟩,Z1572,(R u118 (R u116 Z2867 116) 118),Z4934⟩,⟨⟨Z565,Z6588,Z565,Z565⟩,Z1924,(R Z3155 u117 117),Z5035⟩,⟨⟨(R u116 Z1022 116),(R (R Z7097 u34 34) u98 98),(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z2203,Z3455,Z5342⟩,⟨⟨(R u74 Z1352 74),Z7614,(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2401,Z3855,Z5669⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5714,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1413,(R (R Z7745 u34 34) u98 98),Z1413,Z1413⟩,(R u112 Z2474 112),Z4068⟩,⟨⟨Z334,(R Z6260 u75 75),Z334,Z334⟩,(R u96 Z1644 96),Z2991,Z4960⟩,⟨⟨(R u77 Z705 77),(R (R Z6738 u34 34) u98 98),(R u77 Z705 77),(R u77 Z705 77)⟩,Z2018,Z3254,Z5092⟩,⟨⟨(R u85 Z1129 85),(R (R (R (R Z7343 u34 34) u75 75) u89 89) u98 98),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u48 Z2261 48),Z3595,Z5374⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5870,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1466,(R u116 Z2671 116),Z4756⟩,⟨⟨Z392,Z6420,Z392,Z392⟩,(R u113 (R u65 Z1705 65) 113),Z3035,Z4985⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6847 u34 34) u98 98),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2064 112),Z3320,Z5198⟩,⟨⟨(R u85 Z1189 85),(R (R (R Z7512 u34 34) u89 89) u98 98),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2329,Z3670,Z5470⟩⟩,⟨⟨⟨Z183,Z6066,Z183,Z183⟩,(R u32 Z1531 32),(R (R Z2809 u51 51) u53 53),Z4921⟩,⟨⟨(R u74 (R Z507 u73 73) 74),(R (R Z6538 u34 34) u98 98),(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,(R Z1866 u98 98),Z3105,Z5015⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R (R Z6993 u34 34) u98 98),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,(R Z2134 u73 73),Z3385,Z5274⟩,⟨⟨(R Z1275 u17 17),Z7550,(R Z1275 u17 17),(R Z1275 u17 17)⟩,(R u48 Z2360 48),Z3763,Z5597⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6134,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u32 Z1579 32),(R u113 Z2924 113),Z4938⟩,⟨⟨(R u74 Z607 74),Z6616,(R u74 Z607 74),(R u74 Z607 74)⟩,(R u118 Z1960 118),Z3181,Z5046⟩,⟨⟨(R u116 Z1028 116),(R Z7124 u89 89),(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z2209,Z3500,Z5347⟩,⟨⟨Z1363,(R (R (R Z7693 u34 34) u89 89) u98 98),Z1363,Z1363⟩,(R u48 Z2405 48),Z3859,Z5683⟩⟩⟩,⟨⟨⟨⟨Z35,Z5787,Z35,Z35⟩,⟨(R u32 Z1431 32),(R (R Z7751 u34 34) u98 98),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2478 112),Z4092⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z6280 u75 75),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u96 Z1648 96),(R Z2997 u114 114),Z4969⟩,⟨⟨Z741,(R Z6770 u75 75),Z741,Z741⟩,Z2022,Z3261,Z5132⟩,⟨⟨(R u118 Z1141 118),(R (R (R Z7355 u34 34) u75 75) u98 98),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R u112 Z2275 112),Z3616,Z5379⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5968 u75 75),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1501 85),(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4825⟩,⟨⟨Z405,Z6440,Z405,Z405⟩,(R (R Z1791 u33 33) u51 51),(R Z3050 u115 115),Z4994⟩,⟨⟨(R u50 Z898 50),(R Z6948 u89 89),(R u50 Z898 50),(R u50 Z898 50)⟩,(R u112 Z2071 112),Z3325,Z5203⟩,⟨⟨Z1199,(R Z7521 u89 89),Z1199,Z1199⟩,Z2335,Z3703,Z5543⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6086,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u96 Z1546 96),Z2833,Z4925⟩,⟨⟨Z518,(R (R Z6554 u34 34) u98 98),Z518,Z518⟩,(R Z1893 u33 33),Z3121,Z5019⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z6999 u34 34) u98 98),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R (R Z2162 u10 10) u34 34),Z3427,Z5317⟩,⟨⟨(R (R Z1280 u17 17) u57 57),(R Z7584 u89 89),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,(R u112 Z2376 112),Z3823,Z5649⟩⟩,⟨⟨⟨Z300,Z6156,Z300,Z300⟩,(R u96 Z1601 96),(R u113 Z2936 113),Z4942⟩,⟨⟨(R u77 Z654 77),Z6646,(R u77 Z654 77),(R u77 Z654 77)⟩,Z1978,Z3207,Z5057⟩,⟨⟨(R u85 Z1070 85),(R (R Z7130 u34 34) u98 98),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2229,Z3506,Z5355⟩,⟨⟨Z1375,(R Z7697 u89 89),Z1375,Z1375⟩,(R u112 Z2429 112),Z3866,Z5694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5834,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1445 96),(R (R Z7765 u34 34) u98 98),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2482 112),Z4172⟩,⟨⟨Z353,(R (R Z6364 u34 34) u98 98),Z353,Z353⟩,(R u96 Z1653 96),Z3006,Z4973⟩,⟨⟨(R u77 Z764 77),(R (R Z6808 u34 34) u98 98),(R u77 Z764 77),(R u77 Z764 77)⟩,Z2027,(R u48 (R u32 Z3280 32) 48),Z5154⟩,⟨⟨(R u85 Z1175 85),(R (R (R Z7361 u34 34) u75 75) u98 98),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u112 Z2285 112),Z3645,Z5397⟩⟩,⟨⟨⟨Z141,Z6020,Z141,Z141⟩,(R u77 Z1508 77),(R u118 Z2780 118),Z4900⟩,⟨⟨(R u74 Z497 74),(R Z6498 u89 89),(R u74 Z497 74),(R u74 Z497 74)⟩,(R (R Z1817 u67 67) u115 115),(R Z3077 u52 52),Z4999⟩,⟨⟨Z920,Z6957,Z920,Z920⟩,Z2096,Z3331,Z5237⟩,⟨⟨(R u96 Z1232 96),(R (R Z7527 u34 34) u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u77 Z2340 77),Z3710,Z5548⟩⟩,⟨⟨⟨Z249,(R Z6106 u75 75),Z249,Z249⟩,(R u96 Z1556 96),(R (R Z2839 u115 115) u117 117),Z4930⟩,⟨⟨Z533,(R (R Z6566 u34 34) u98 98),Z533,Z533⟩,Z1899,Z3138,Z5030⟩,⟨⟨Z1016,(R Z7055 u75 75),Z1016,Z1016⟩,(R Z2183 u98 98),Z3437,Z5330⟩,⟨⟨(R Z1328 u10 10),(R (R Z7593 u34 34) u98 98),(R Z1328 u10 10),(R Z1328 u10 10)⟩,(R u112 Z2386 112),Z3827,Z5661⟩⟩,⟨⟨⟨Z309,Z6166,Z309,Z309⟩,(R u96 Z1606 96),Z2958,Z4947⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z6700,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,Z1996,Z3228,Z5074⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R Z7136 u34 34) u98 98),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,(R Z2239 u75 75),Z3536,Z5360⟩,⟨⟨Z1395,(R (R Z7733 u34 34) u98 98),Z1395,Z1395⟩,(R u112 Z2433 112),Z3874,Z5702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1410 u75 75) u89 89),(R (R Z7740 u34 34) u98 98),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,(R u48 Z2471 48),Z4040⟩,⟨⟨Z320,(R (R Z6252 u75 75) u89 89),Z320,Z320⟩,(R u32 Z1636 32),Z2984,Z4952⟩,⟨⟨(R u77 (R u74 Z702 74) 77),(R Z6732 u75 75),(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,Z2015,Z3251,Z5082⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),(R (R Z7321 u75 75) u89 89),(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,(R u48 Z2247 48),Z3564,Z5367⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5857,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u96 Z1456 96),Z7815,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u113 Z2518 113),Z4720⟩,⟨⟨Z380,Z6414,Z380,Z380⟩,(R u96 Z1658 96),(R (R Z3025 u51 51) u57 57),Z4979⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6844 u34 34) u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2050 48),(R u112 (R u96 Z3309 96) 112),Z5195⟩,⟨⟨(R u85 Z1186 85),Z7497,(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R Z2317 u13 13),Z3663,Z5454⟩⟩,⟨⟨⟨Z159,(R Z6058 u89 89),Z159,Z159⟩,(R u32 Z1522 32),Z2795,Z4911⟩,⟨⟨(R u74 Z504 74),(R Z6528 u89 89),(R u74 Z504 74),(R u74 Z504 74)⟩,(R u116 Z1854 116),(R u116 Z3092 116),Z5006⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z6988 u89 89),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,Z2121,Z3351,Z5270⟩,⟨⟨(R u96 Z1244 96),Z7542,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2350 48),Z3759,Z5580⟩⟩,⟨⟨⟨Z289,(R Z6128 u89 89),Z289,Z289⟩,(R u32 Z1573 32),(R u118 (R u116 Z2878 116) 118),Z4935⟩,⟨⟨(R Z588 u10 10),Z6592,(R Z588 u10 10),(R Z588 u10 10)⟩,(R (R Z1950 u34 34) u54 54),(R Z3156 u117 117),Z5036⟩,⟨⟨Z1023,(R (R (R Z7118 u34 34) u89 89) u98 98),Z1023,Z1023⟩,Z2204,Z3456,Z5344⟩,⟨⟨(R u74 Z1353 74),(R (R (R Z7688 u34 34) u89 89) u98 98),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u48 Z2402 48),Z3856,Z5671⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5771,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u32 Z1414 32),(R (R Z7746 u34 34) u98 98),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2475 112),Z4072⟩,⟨⟨Z336,(R Z6262 u75 75),Z336,Z336⟩,(R u96 Z1645 96),(R Z2993 u114 114),Z4966⟩,⟨⟨(R u77 Z706 77),(R Z6765 u75 75),(R u77 Z706 77),(R u77 Z706 77)⟩,Z2019,Z3255,Z5114⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),(R (R Z7349 u75 75) u89 89),(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,(R u112 Z2269 112),Z3613,Z5375⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5871,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1489 u13 13),(R u116 Z2673 116),Z4775⟩,⟨⟨Z400,Z6422,Z400,Z400⟩,Z1765,(R Z3046 u115 115),Z4991⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6887,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2065 112),Z3321,Z5200⟩,⟨⟨(R u85 Z1190 85),(R Z7514 u89 89),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u77 Z2330 77),Z3672,Z5511⟩⟩,⟨⟨⟨Z187,Z6068,Z187,Z187⟩,(R u32 Z1532 32),(R (R Z2810 u51 51) u53 53),Z4922⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R (R Z6541 u34 34) u98 98),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,Z1871,Z3108,Z5016⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R (R Z6994 u34 34) u98 98),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,(R Z2135 u73 73),Z3388,Z5286⟩,⟨⟨(R (R Z1276 u17 17) u57 57),Z7551,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,(R u48 Z2361 48),Z3820,Z5610⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6136,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1581 32),(R u113 Z2927 113),Z4939⟩,⟨⟨(R Z616 u75 75),Z6624,(R Z616 u75 75),(R Z616 u75 75)⟩,(R u118 Z1966 118),(R Z3184 u54 54),Z5053⟩,⟨⟨(R u116 Z1031 116),(R Z7125 u89 89),(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z2217,Z3501,Z5349⟩,⟨⟨Z1371,(R (R (R Z7694 u34 34) u89 89) u98 98),Z1371,Z1371⟩,(R u48 Z2408 48),Z3860,Z5684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5788,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1432 32),(R (R Z7752 u34 34) u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2479 112),Z4100⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z6288 u75 75),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u96 Z1649 96),(R Z2998 u114 114),Z4970⟩,⟨⟨Z742,(R Z6795 u89 89),Z742,Z742⟩,Z2024,Z3262,Z5137⟩,⟨⟨Z1148,(R (R (R Z7358 u34 34) u75 75) u98 98),Z1148,Z1148⟩,(R u112 Z2279 112),Z3618,Z5380⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5986 u89 89),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u77 Z1502 77),(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4840⟩,⟨⟨(R u1 Z420 1),Z6444,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1796,(R Z3051 u115 115),Z4995⟩,⟨⟨(R u50 Z899 50),(R (R Z6949 u34 34) u98 98),(R u50 Z899 50),(R u50 Z899 50)⟩,(R u112 Z2074 112),Z3326,Z5205⟩,⟨⟨(R u32 Z1210 32),(R (R Z7522 u34 34) u98 98),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u77 Z2337 77),Z3704,Z5544⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6092,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u96 Z1547 96),(R (R Z2834 u115 115) u117 117),Z4926⟩,⟨⟨Z519,(R (R Z6558 u34 34) u98 98),Z519,Z519⟩,(R (R Z1894 u33 33) u53 53),(R (R Z3126 u53 53) u57 57),Z5020⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z7000 u34 34) u98 98),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R u74 Z2172 74),Z3430,Z5319⟩,⟨⟨Z1307,(R (R Z7588 u34 34) u98 98),Z1307,Z1307⟩,(R u112 Z2377 112),Z3824,Z5652⟩⟩,⟨⟨⟨Z303,Z6160,Z303,Z303⟩,(R u96 Z1602 96),(R Z2942 u89 89),Z4944⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z6648,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,Z1989,Z3211,Z5061⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z7133 u34 34) u98 98),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,Z2236,Z3528,Z5356⟩,⟨⟨Z1376,(R Z7701 u89 89),Z1376,Z1376⟩,(R u112 Z2430 112),Z3868,Z5696⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5836,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u96 Z1446 96),(R (R Z7766 u34 34) u98 98),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2483 112),Z4492⟩,⟨⟨Z354,Z6368,Z354,Z354⟩,(R u96 Z1654 96),Z3009,Z4974⟩,⟨⟨(R u77 Z765 77),(R (R (R Z6829 u34 34) u89 89) u98 98),(R u77 Z765 77),(R u77 Z765 77)⟩,Z2028,(R u48 (R u32 Z3283 32) 48),Z5156⟩,⟨⟨(R u85 Z1177 85),(R Z7363 u75 75),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u112 Z2286 112),Z3647,Z5403⟩⟩,⟨⟨⟨Z152,Z6030,Z152,Z152⟩,(R u85 (R u77 Z1512 77) 85),(R u118 (R (R Z2781 u114 114) u117 117) 118),Z4903⟩,⟨⟨(R u74 Z498 74),(R Z6500 u89 89),(R u74 Z498 74),(R u74 Z498 74)⟩,Z1818,(R Z3078 u52 52),Z5000⟩,⟨⟨Z923,(R (R Z6961 u34 34) u98 98),Z923,Z923⟩,(R (R Z2104 u33 33) u57 57),Z3333,Z5252⟩,⟨⟨(R u96 Z1235 96),(R (R Z7528 u34 34) u98 98),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u77 Z2341 77),Z3713,Z5563⟩⟩,⟨⟨⟨Z256,Z6116,Z256,Z256⟩,(R u96 Z1557 96),Z2840,Z4931⟩,⟨⟨Z534,Z6572,Z534,Z534⟩,(R (R Z1920 u69 69) u117 117),Z3141,Z5031⟩,⟨⟨Z1018,(R (R (R Z7058 u34 34) u75 75) u98 98),Z1018,Z1018⟩,Z2189,Z3451,Z5332⟩,⟨⟨(R Z1333 u10 10),(R (R Z7594 u34 34) u98 98),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u112 Z2387 112),Z3828,Z5665⟩⟩,⟨⟨⟨Z310,Z6168,Z310,Z310⟩,(R u96 Z1607 96),Z2959,Z4948⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z6712,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,Z2004,Z3234,Z5075⟩,⟨⟨(R Z1116 u21 21),(R Z7307 u75 75),(R Z1116 u21 21),(R Z1116 u21 21)⟩,(R Z2240 u75 75),Z3555,Z5362⟩,⟨⟨Z1404,(R (R Z7734 u34 34) u98 98),Z1404,Z1404⟩,(R u112 Z2434 112),Z3875,Z5704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5711,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1411 u75 75),(R (R Z7741 u34 34) u98 98),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u112 Z2472 112),Z4056⟩,⟨⟨Z323,(R (R (R Z6254 u34 34) u75 75) u98 98),Z323,Z323⟩,(R u32 Z1642 32),Z2985,Z4956⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z6734,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,Z2016,Z3252,Z5085⟩,⟨⟨(R u85 Z1127 85),(R (R (R Z7322 u34 34) u75 75) u98 98),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u48 Z2248 48),Z3566,Z5368⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5862,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u96 Z1457 96),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z4732⟩,⟨⟨Z382,Z6416,Z382,Z382⟩,(R u113 (R u65 Z1701 65) 113),Z3029,Z4981⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6845 u34 34) u98 98),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2058 112),(R u112 (R u96 Z3310 96) 112),Z5196⟩,⟨⟨(R u85 Z1187 85),Z7498,(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R Z2318 u13 13),Z3665,Z5466⟩⟩,⟨⟨⟨Z164,(R (R Z6062 u34 34) u98 98),Z164,Z164⟩,(R u32 Z1523 32),Z2796,Z4913⟩,⟨⟨(R u74 Z505 74),(R Z6532 u89 89),(R u74 Z505 74),(R u74 Z505 74)⟩,(R u116 Z1863 116),(R u116 Z3093 116),Z5013⟩,⟨⟨Z936,(R Z6990 u89 89),Z936,Z936⟩,(R Z2131 u73 73),Z3357,Z5271⟩,⟨⟨(R u96 Z1245 96),Z7544,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2352 48),Z3760,Z5586⟩⟩,⟨⟨⟨Z293,(R (R Z6130 u34 34) u98 98),Z293,Z293⟩,(R u32 Z1575 32),(R u118 (R u116 Z2879 116) 118),Z4936⟩,⟨⟨(R Z591 u10 10),Z6596,(R Z591 u10 10),(R Z591 u10 10)⟩,(R u118 Z1953 118),(R Z3157 u117 117),Z5042⟩,⟨⟨(R u116 Z1024 116),(R Z7119 u89 89),(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z2205,Z3463,Z5345⟩,⟨⟨(R Z1355 u89 89),(R (R (R Z7689 u34 34) u89 89) u98 98),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u48 Z2403 48),Z3857,Z5681⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5776,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1420 32),(R (R Z7747 u34 34) u98 98),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2476 112),Z4076⟩,⟨⟨Z346,(R Z6266 u75 75),Z346,Z346⟩,(R u96 Z1646 96),(R Z2994 u114 114),Z4967⟩,⟨⟨(R u74 Z716 74),(R Z6766 u75 75),(R u74 Z716 74),(R u74 Z716 74)⟩,Z2020,Z3256,Z5128⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),(R (R (R Z7353 u34 34) u75 75) u98 98),(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,(R u112 Z2273 112),Z3614,Z5376⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5872,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1490 u13 13) u21 21),(R u116 Z2674 116),Z4776⟩,⟨⟨Z403,Z6424,Z403,Z403⟩,(R (R Z1788 u33 33) u51 51),(R Z3047 u115 115),Z4992⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6891 u34 34) u98 98),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2067 112),Z3322,Z5201⟩,⟨⟨Z1191,(R Z7515 u89 89),Z1191,Z1191⟩,(R u77 Z2331 77),Z3699,Z5524⟩⟩,⟨⟨⟨(R Z188 u67 67),Z6074,(R Z188 u67 67),(R Z188 u67 67)⟩,(R u32 Z1533 32),(R (R Z2813 u51 51) u53 53),Z4923⟩,⟨⟨(R u74 (R Z509 u73 73) 74),(R (R Z6542 u34 34) u98 98),(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,Z1886,Z3109,Z5017⟩,⟨⟨Z967,(R (R Z6997 u34 34) u98 98),Z967,Z967⟩,Z2136,Z3424,Z5309⟩,⟨⟨(R (R Z1278 u17 17) u57 57),Z7566,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,(R u48 Z2364 48),Z3821,Z5611⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6142,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u96 Z1599 96),(R u113 Z2930 113),Z4940⟩,⟨⟨(R u77 Z647 77),Z6628,(R u77 Z647 77),(R u77 Z647 77)⟩,(R Z1972 u98 98),(R u118 Z3189 118),Z5055⟩,⟨⟨(R u116 Z1035 116),(R (R Z7128 u34 34) u98 98),(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z2223,Z3503,Z5351⟩,⟨⟨Z1372,(R (R (R Z7695 u34 34) u89 89) u98 98),Z1372,Z1372⟩,(R u48 Z2409 48),Z3861,Z5685⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1440 96),(R (R Z7753 u34 34) u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2480 112),Z4104⟩,⟨⟨(R Z350 u69 69),(R Z6358 u89 89),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u96 Z1650 96),Z2999,Z4971⟩,⟨⟨(R Z747 u13 13),(R (R Z6796 u34 34) u98 98),(R Z747 u13 13),(R Z747 u13 13)⟩,Z2025,Z3264,Z5138⟩,⟨⟨Z1167,(R (R (R Z7359 u34 34) u75 75) u98 98),Z1167,Z1167⟩,(R u112 Z2280 112),Z3642,Z5390⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5990 u34 34) u98 98),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R u77 Z1506 77) 85),(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4843⟩,⟨⟨(R u1 Z421 1),Z6448,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1814 u67 67) u115 115),(R Z3073 u52 52),Z4996⟩,⟨⟨(R u50 Z902 50),Z6951,(R u50 Z902 50),(R u50 Z902 50)⟩,Z2083,Z3327,Z5212⟩,⟨⟨(R u32 Z1221 32),(R (R Z7523 u34 34) u98 98),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2338,Z3706,Z5545⟩⟩,⟨⟨⟨(R u1 Z207 1),Z6094,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u96 Z1548 96),(R (R Z2835 u115 115) u117 117),Z4927⟩,⟨⟨Z522,(R (R Z6560 u34 34) u98 98),Z522,Z522⟩,(R (R Z1896 u33 33) u53 53),(R (R Z3131 u53 53) u57 57),Z5021⟩,⟨⟨Z989,Z7034,Z989,Z989⟩,(R u74 Z2178 74),Z3433,Z5327⟩,⟨⟨Z1309,(R (R Z7589 u34 34) u98 98),Z1309,Z1309⟩,(R u112 Z2378 112),Z3825,Z5653⟩⟩,⟨⟨⟨Z304,Z6162,Z304,Z304⟩,(R u96 Z1603 96),Z2946,Z4945⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z6652,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,Z1990,Z3222,Z5067⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R Z7134 u34 34) u98 98),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R Z2237 u75 75),Z3530,Z5357⟩,⟨⟨Z1379,(R Z7708 u89 89),Z1379,Z1379⟩,(R u112 Z2431 112),Z3869,Z5697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5837,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1450 96),(R (R Z7767 u34 34) u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2484 112),Z4644⟩,⟨⟨Z357,(R Z6406 u89 89),Z357,Z357⟩,(R u96 Z1655 96),Z3018,Z4976⟩,⟨⟨(R Z775 u75 75),(R (R Z6839 u34 34) u98 98),(R Z775 u75 75),(R Z775 u75 75)⟩,Z2029,(R u48 (R u32 Z3284 32) 48),Z5189⟩,⟨⟨(R u85 Z1178 85),(R Z7490 u89 89),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u112 Z2287 112),Z3649,Z5405⟩⟩,⟨⟨⟨Z153,(R Z6038 u75 75),Z153,Z153⟩,Z1519,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z4905⟩,⟨⟨(R u74 Z501 74),(R Z6502 u89 89),(R u74 Z501 74),(R u74 Z501 74)⟩,(R (R Z1844 u34 34) u52 52),(R u116 Z3080 116),Z5001⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6969,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R (R Z2107 u33 33) u57 57),Z3335,Z5257⟩,⟨⟨(R u96 Z1238 96),(R (R Z7529 u34 34) u98 98),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2342,Z3733,Z5564⟩⟩,⟨⟨⟨Z258,Z6118,Z258,Z258⟩,(R u96 Z1558 96),(R Z2865 u52 52),Z4932⟩,⟨⟨Z536,Z6574,Z536,Z536⟩,(R (R Z1922 u69 69) u117 117),(R Z3152 u117 117),Z5033⟩,⟨⟨(R u116 Z1019 116),(R Z7084 u89 89),(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z2193,Z3452,Z5334⟩,⟨⟨(R u74 Z1349 74),(R (R Z7595 u34 34) u98 98),(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u112 Z2388 112),Z3852,Z5666⟩⟩,⟨⟨⟨Z314,(R Z6238 u75 75),Z314,Z314⟩,(R u96 Z1608 96),(R u50 Z2961 50),Z4949⟩,⟨⟨(R (R Z693 u10 10) u13 13),(R Z6720 u89 89),(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,Z2007,Z3235,Z5076⟩,⟨⟨(R Z1121 u54 54),(R (R Z7309 u75 75) u89 89),(R Z1121 u54 54),(R Z1121 u54 54)⟩,(R Z2241 u75 75),Z3559,Z5363⟩,⟨⟨(R (R Z1407 u75 75) u89 89),(R (R Z7737 u34 34) u98 98),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,(R u112 Z2435 112),Z3878,Z5705⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16951 ok16951)
