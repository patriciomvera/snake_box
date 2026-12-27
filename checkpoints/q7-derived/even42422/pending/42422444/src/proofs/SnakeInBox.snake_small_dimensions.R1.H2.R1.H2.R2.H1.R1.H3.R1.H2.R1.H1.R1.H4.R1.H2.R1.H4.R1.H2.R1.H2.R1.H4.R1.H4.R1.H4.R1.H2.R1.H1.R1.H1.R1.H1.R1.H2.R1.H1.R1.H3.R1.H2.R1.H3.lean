import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s34953 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3547567) (lf 127554489745446) (lf 286731)) (node (lf 319523) (lf 6862945479326081286160) (lf 319523) (lf 319523)) (node (lf 1026932878649892996) (lf 8043708259921224646714) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 761945) (lf 78074452492296) (lf 761945) (lf 761945))) (node (node (lf 42333143932939) (lf 3359035) (lf 42333143932939) (lf 42333143932939)) (node (lf 1523886) (lf 7379409283991684235292) (lf 1523886) (lf 1523886)) (node (lf 1810637) (lf 738678858701897736) (lf 1810637) (lf 1810637)) (node (lf 136905372803241) (lf 8559982881516640485388) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7674638256168252833928) (lf 3375473) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 65425170161687) (lf 6862999530218191224862) (lf 65425170161687) (lf 65425170161687)) (node (lf 64327135043605) (lf 141297310679060) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576213) (lf 135249460641806) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87421711769747) (lf 702645109250031640) (lf 87421711769747) (lf 87421711769747)) (node (lf 12684992669) (lf 9150566937645734903848) (lf 12684992669) (lf 12684992669)) (node (lf 9150562459341049888920) (lf 1125990077601628196) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 68727732002875) (lf 90170020102166) (lf 68727732002875) (lf 68727732002875)))) (node (node (node (lf 11208302727) (lf 3490065) (lf 9076843010646034153510) (lf 11208302727)) (node (lf 1026919682362613892) (lf 9150485859658302554128) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1035945575462789254) (lf 8855401035659521736776) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2105561) (lf 7748326140072920563720) (lf 2105561) (lf 2105561))) (node (node (lf 112711552966797) (lf 3211591) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611185293) (lf 6862972507520915324956) (lf 11611185293) (lf 11611185293)) (node (lf 14966972559) (lf 88520081440780) (lf 14966972559) (lf 14966972559)) (node (lf 16980418765) (lf 137448349712396) (lf 16980418765) (lf 16980418765))) (node (node (lf 47832447049751) (lf 3342711) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 8855274911780210950174) (lf 1515577) (lf 1515577)) (node (lf 48934106587159) (lf 141303619682324) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827109511255) (lf 10066509844) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 33537051025429) (lf 981870486714081308) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819292335) (lf 9150485876150976970798) (lf 12819292335) (lf 12819292335)) (node (lf 16846119123) (lf 13288874054) (lf 16846119123) (lf 16846119123)) (node (lf 140204578660539) (lf 8560235088593331830806) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 1188989886728896521) (lf 3162395) (lf 137453047332946) (lf 1188989886728896521)) (node (lf 1035927981531652230) (lf 7822131139562495524888) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 110514274869385) (lf 9372062995410194464846) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 8560172030501967134728) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863536651) (lf 3457359) (lf 43433863536651) (lf 43433863536651)) (node (lf 3288719377) (lf 7600896313666168111132) (lf 3288719377) (lf 3288719377)) (node (lf 14027432137) (lf 945844441829752844) (lf 14027432137) (lf 14027432137)) (node (lf 17114652847) (lf 9529622542) (lf 17114652847) (lf 17114652847))) (node (node (lf 6715326495144419672198) (lf 3441021) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416524441) (lf 9372026940224896368670) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068499) (lf 1044923634303172630) (lf 135804653068499) (lf 135804653068499)) (node (lf 135805995245751) (lf 882796790993436692) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 990895282853224588) (lf 918829986596020270) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564857) (lf 9298086853637220974644) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 1157559257807093828) (lf 14832853197) (lf 14832853197)) (node (lf 16980549821) (lf 135250265948186) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 110512261177481) (lf 3162407) (lf 9076743949046417866822) (lf 110512261177481)) (node (lf 128104447402121) (lf 9371765728147973521432) (lf 128104447402121) (lf 128104447402121)) (node (lf 14698537165) (lf 88519813898248) (lf 14698537165) (lf 14698537165)) (node (lf 15503777959) (lf 693631310173995020) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 3490145) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 9371927859933582409756) (lf 1482805) (lf 1482805)) (node (lf 133605361377491) (lf 747686058359308302) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 7748326143371455447054) (lf 16577896691) (lf 16577896691))) (node (node (lf 7969822190145161576584) (lf 783705504496336912) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094124077) (lf 9371765736944066543656) (lf 4094124077) (lf 4094124077)) (node (lf 5973385289) (lf 1157552657918656538) (lf 5973385289) (lf 5973385289)) (node (lf 136905775554793) (lf 945864778902454292) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 105014031999119) (lf 5756068777307456864272) (lf 105014031999119) (lf 105014031999119)) (node (lf 581699) (lf 8855364996966898057270) (lf 581699) (lf 581699)) (node (lf 8523604047) (lf 1157559260223012968) (lf 8523604047) (lf 8523604047)) (node (lf 2105593) (lf 107763145932836) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 7305793449980110340134) (lf 1204357)) (node (lf 10773132750418941878306) (lf 9297915697060171284496) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 12027664488512367419458) (lf 9371909862027747311674) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1056849) (lf 747672307484491784) (lf 1056849) (lf 1056849))) (node (node (lf 42334217707533) (lf 3440961) (lf 42334217707533) (lf 42334217707533)) (node (lf 1351112876781576204) (lf 7895918118056491204636) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 13758931085) (lf 882794046778015752) (lf 13758931085) (lf 13758931085)) (node (lf 9150666052579048063144) (lf 7231871351402665394188) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 115459056910483) (lf 3482023) (lf 115459056910483) (lf 115459056910483)) (node (lf 101717107859607) (lf 8043591150937750011934) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771155) (lf 141298250317844) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104933028021) (lf 9002893891570336563214) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120409073885339) (lf 711654505380560924) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341807) (lf 9298275998224501112872) (lf 4228341807) (lf 4228341807)) (node (lf 67626206978075) (lf 11141128230) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243499579) (lf 7231871356900223533078) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 13355835527) (lf 3293461) (lf 127556503011396) (lf 13355835527)) (node (lf 1324083581899038754) (lf 9372080975723843518480) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 48933166964805) (lf 9372026963314640552008) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445732885817342951584) (lf 91268592222216) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 918828892453732493) (lf 3342663) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879702695) (lf 7822230220953321111580) (lf 11879702695) (lf 11879702695)) (node (lf 7583965263) (lf 725164211797442572) (lf 7583965263) (lf 7583965263)) (node (lf 138554573095116) (lf 9076680866765797359628) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 87421443301523) (lf 3449251) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 7600959365160463040542) (lf 3825639449) (lf 3825639449)) (node (lf 47834326425623) (lf 725164212468531222) (lf 47834326425623) (lf 47834326425623)) (node (lf 1684415537923154006) (lf 1098960780235292692) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 33537050976269) (lf 783713199668355102) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325167) (lf 9150666020136072118318) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675162) (lf 15570575464) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1144052860663316666) (lf 7231862351899992031258) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 110510650499207) (lf 3391773) (lf 135256305746036) (lf 110510650499207)) (node (lf 57727112241189) (lf 7379454317788934766616) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 9298140915524447191126) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 8560235080896750436360) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961593105864873598986) (lf 3293523) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 7583703085) (lf 9150422815860589019164) (lf 7583703085) (lf 7583703085)) (node (lf 16174948497) (lf 1098966829160628236) (lf 16174948497) (lf 16174948497)) (node (lf 139654084739246) (lf 1098956382188765198) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 7896026205551489900678) (lf 3359103) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1531963) (lf 7379481348182792060968) (lf 1531963) (lf 1531963)) (node (lf 135804653068487) (lf 1157560354231730198) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372063017957968363702) (lf 1098969576328445972) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 52228882915351) (lf 1144014369366499382) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548473) (lf 9150548929844295155764) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 945864782056669254) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186634616894) (lf 9002893898167406329882) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 7379454313395251101828) (lf 3326247) (lf 9076843034835289964626) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 7600959361861928157208) (lf 128104447385737) (lf 128104447385737)) (node (lf 1786062) (lf 134151224172660) (lf 1786062) (lf 1786062)) (node (lf 62129453998121) (lf 891789696731086860) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 26939175837705) (lf 3195235) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325524299813) (lf 6420223629252828135454) (lf 64325524299813) (lf 64325524299813)) (node (lf 1089988771796639890) (lf 882794047180668942) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16577880275) (lf 91268994875406) (lf 16577880275) (lf 16577880275))) (node (node (lf 32437673631771) (lf 918813493921603600) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074909) (lf 9150422822457658785832) (lf 4094074909) (lf 4094074909)) (node (lf 5973286937) (lf 1157562553523453978) (lf 5973286937) (lf 5973286937)) (node (lf 136905641107641) (lf 1044950569250865172) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8191210140627843104910) (lf 7895891089861657165840) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11953868503918762827842) (lf 8855401025763917086774) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 14967070927) (lf 630578715964833800) (lf 14967070927) (lf 14967070927)) (node (lf 3195139) (lf 134151425392676) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 11074084997) (lf 3293453) (lf 7748524314949199642662) (lf 11074084997)) (node (lf 99517413531813) (lf 9150395787665754980368) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393167559) (lf 9371927876426256826426) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827025) (lf 945830694041583624) (lf 1827025) (lf 1827025))) (node (node (lf 9887797121270329483274) (lf 3547567) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11879686285) (lf 9297870667660967264284) (lf 11879686285) (lf 11879686285)) (node (lf 12322848423588720590862) (lf 1157540562082611208) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 9150666052578913616040) (lf 9076545758776975998988) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 46732801187861) (lf 3277173) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 8043600158137004769310) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406084) (lf 2105364) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134705544077493) (lf 9076689875064563744782) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 120409073868947) (lf 783712101566103580) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341879) (lf 7822320301741961707564) (lf 8523341879) (lf 8523341879)) (node (lf 14832853203) (lf 1157533967026012198) (lf 14832853203) (lf 14832853203)) (node (lf 13946306040904549089338) (lf 115458787917846) (lf 13946306040904549089338) (lf 13946306040904549089338)))) (node (node (node (lf 7305658333200028598407) (lf 3293463) (lf 115462009143366) (lf 7305658333200028598407)) (node (lf 96218610196615) (lf 7379400274593406222360) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259986953) (lf 9372026965513663807564) (lf 57729259986953) (lf 57729259986953)) (node (lf 194620672196642) (lf 107761266884616) (lf 194620672196642) (lf 194620672196642))) (node (node (lf 17043571204107) (lf 3490121) (lf 17043571204107) (lf 17043571204107)) (node (lf 11745419407) (lf 6863008536317934354460) (lf 11745419407) (lf 11745419407)) (node (lf 5436448785) (lf 1157516373094875148) (lf 5436448785) (lf 5436448785)) (node (lf 138553767592108) (lf 9076689873965052117004) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 100615985504407) (lf 3187075) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639513) (lf 8043708244528061857822) (lf 8120639513) (lf 8120639513)) (node (lf 103367511432038939215151126) (lf 1157516373765963798) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775538391) (lf 945840589646282772) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 85837127537679366701088780) (lf 963857187447529502) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516145) (lf 7896026217641687826484) (lf 516145) (lf 516145)) (node (lf 6241869853) (lf 16510099574) (lf 6241869853) (lf 6241869853)) (node (lf 68727732084829) (lf 7305658335394219212826) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 84122371432581) (lf 3359007) (lf 8560181070686570725444) (lf 84122371432581)) (node (lf 89464347826477860678582280) (lf 7379481339386699038744) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595131529) (lf 9372081014206750490710) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 6051171644292049518604) (lf 16577798375) (lf 16577798375))) (node (node (lf 113811198697607) (lf 3539285) (lf 113811198697607) (lf 113811198697607)) (node (lf 11879702701) (lf 8043681221830785957916) (lf 11879702701) (lf 11879702701)) (node (lf 1522263958689046594) (lf 88520215658510) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1974385) (lf 7231799294908138962958) (lf 1974385) (lf 1974385))) (node (node (lf 84626873552489231146975240) (lf 3506559) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12685107355) (lf 9297942731852075089960) (lf 12685107355) (lf 12685107355)) (node (lf 9076798002144061571270) (lf 747686059164614682) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372058511608756486326) (lf 14093533204) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 34636696838159) (lf 1144026463994478659) (lf 34636696838159) (lf 34636696838159)) (node (lf 1515697) (lf 8043618185729653817398) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 1098987171535028294) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099733975230) (lf 9002956948562189631514) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1006739467) (lf 3391789) (lf 1006739467) (lf 1006739467)) (node (lf 8560081976655523119240) (lf 9372026936926361485336) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1495245659191222284) (lf 1157502079175065608) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1621357445551554600) (lf 7305586270103599759372) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 82209907429036952849072140) (lf 3178857) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 134702859460773) (lf 7895963155152276619294) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327672045651) (lf 945844441963970574) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 8560036925811680657422) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 32437673615371) (lf 1080943082922860560) (lf 32437673615371) (lf 32437673615371)) (node (lf 8389107741) (lf 8043681228427855724584) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 882795697723179044) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812229816) (lf 1108019656671526932) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270365) (lf 6862891436130552741904) (lf 270365) (lf 270365)) (node (lf 117111747322053) (lf 9150666024534118629430) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587351) (lf 7231754255613330292744) (lf 17114587351) (lf 17114587351)) (node (lf 3293443) (lf 8560172045895129923620) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 13221798021) (lf 3375377) (lf 9224263840848648126502) (lf 13221798021)) (node (lf 125906229502117) (lf 8043618164838932889616) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007486173319) (lf 9372080998813587701818) (lf 127007486173319) (lf 127007486173319)) (node (lf 1810641) (lf 7748308125674411048968) (lf 1810641) (lf 1810641))) (node (node (lf 112711552868493) (lf 3260741) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417381) (lf 8043537106642709839900) (lf 1417381) (lf 1417381)) (node (lf 14966972615) (lf 1157559253780561928) (lf 14966972615) (lf 14966972615)) (node (lf 16175112365) (lf 115458116829196) (lf 16175112365) (lf 16175112365))) (node (node (lf 1237015) (lf 3211639) (lf 1237015) (lf 1237015)) (node (lf 1107989974287310998) (lf 7600896314765679738910) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1098999269653364932) (lf 141300532297748) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9150688575524852891828) (lf 9076743918260092289038) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 981886983818403986) (lf 837755297094647836) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819325111) (lf 7896026214343152943150) (lf 12819325111) (lf 12819325111)) (node (lf 14967070931) (lf 1107976778603741222) (lf 14967070931) (lf 14967070931)) (node (lf 139105067229371) (lf 137449020801046) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 40134926016521) (lf 3424537) (lf 137452242026566) (lf 40134926016521)) (node (lf 819750800968704134) (lf 6641539518842936737816) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 99135754527527676485861384) (lf 9298113889528636407886) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16242229476) (lf 134149546344456) (lf 16242229476) (lf 16242229476))) (node (node (lf 43432789811215) (lf 3457357) (lf 43432789811215) (lf 43432789811215)) (node (lf 1433743) (lf 9150404801462079504412) (lf 1433743) (lf 1433743)) (node (lf 14027448525) (lf 882794047046451212) (lf 14027448525) (lf 14027448525)) (node (lf 17114734799) (lf 9224470992137856385036) (lf 17114734799) (lf 17114734799))) (node (node (lf 118209782161559) (lf 3309947) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622839) (lf 8855419026968287068190) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415303) (lf 891801246972297238) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672183) (lf 1044925280483049492) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 846764701413228684) (lf 1134993975838007326) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1056825) (lf 7822320306140008218676) (lf 1056825) (lf 1056825)) (node (lf 8389369933) (lf 1157533969039278148) (lf 8389369933) (lf 8389369933)) (node (lf 14020102025499227422780) (lf 108861986488346) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 110511187370117) (lf 3195173) (lf 9224471022924181962820) (lf 110511187370117)) (node (lf 128104447402149) (lf 7896017195049270280216) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560226109437932765320) (lf 9298276037806919712880) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892551) (lf 7305550241306580729868) (lf 1892551) (lf 1892551))) (node (node (lf 927837190414786694) (lf 3375457) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879686313) (lf 8043744272225569259548) (lf 11879686313) (lf 11879686313)) (node (lf 118211795902611) (lf 725164211931660302) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577380161131920359472) (lf 6125012664882062114830) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 119307280507017) (lf 702640711203520528) (lf 119307280507017) (lf 119307280507017)) (node (lf 16845856923) (lf 7379517376979811090472) (lf 16845856923) (lf 16845856923)) (node (lf 1777753) (lf 891801247240732698) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943288) (lf 16778215444) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86441664369572614550798358) (lf 1144031961552699427) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105521) (lf 8855337975369133785142) (lf 2105521) (lf 2105521)) (node (lf 6376087583) (lf 1157552661676752978) (lf 6376087583) (lf 6376087583)) (node (lf 1056889) (lf 7748380198661611896868) (lf 1056889) (lf 1056889)))) (node (node (node (lf 15944059559947) (lf 3457327) (lf 15944059559947) (lf 15944059559947)) (node (lf 12550791341) (lf 6420178592157042720796) (lf 12550791341) (lf 12550791341)) (node (lf 14027432077) (lf 141296371138568) (lf 14027432077) (lf 14027432077)) (node (lf 128108608430249) (lf 84671790792716) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 6493974569610265067656) (lf 3342697) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 134152768102564) (lf 6862972508620426952734) (lf 134152768102564) (lf 134152768102564)) (node (lf 64327403610181) (lf 1157559254183215118) (lf 64327403610181) (lf 64327403610181)) (node (lf 1675407239156768820) (lf 108861181181966) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10404224882845128286218) (lf 1134986279256612880) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16980091067) (lf 9150512894450206359592) (lf 16980091067) (lf 16980091067)) (node (lf 14564368537) (lf 1157552658589745188) (lf 14564368537) (lf 14564368537)) (node (lf 69827377979499) (lf 7305604289999667413014) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1319069) (lf 6862900443329807499280) (lf 1319069) (lf 1319069)) (node (lf 117111747289221) (lf 9372080996614564446262) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587295) (lf 639585915219591176) (lf 17114587295) (lf 17114587295)) (node (lf 3416479) (lf 9076689887159191650340) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548875) (lf 3383707) (lf 134151559610406) (lf 548875)) (node (lf 1351717) (lf 7379454313390888255504) (lf 1351717) (lf 1351717)) (node (lf 1026937276696404100) (lf 8043735281518988918842) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 761937) (lf 7231763262812585050120) (lf 761937) (lf 761937))) (node (node (lf 42334217674763) (lf 3350935) (lf 42334217674763) (lf 42334217674763)) (node (lf 1417261) (lf 7526983236581629083676) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 747686057956655112) (lf 14832738445) (lf 14832738445)) (node (lf 132506789159081) (lf 90169349013516) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10403111059) (lf 3408241) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 7379508364282998194206) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 88521021014036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576181) (lf 137448483930126) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 102815008792731) (lf 711652306357305368) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091053) (lf 9150666016837537234984) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 1157562554194542628) (lf 1794139) (lf 1794139)) (node (lf 68727731871803) (lf 7231862349700968775702) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 13355786375) (lf 3522833) (lf 9076897053841562697766) (lf 13355786375)) (node (lf 1026919682631049348) (lf 9298059812248247402512) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1035945575865442438) (lf 9150548940839411433544) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1777825) (lf 90169080578056) (lf 1777825) (lf 1777825))) (node (node (lf 774704907479523460) (lf 3227975) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1433647) (lf 7379481341585722294300) (lf 1433647) (lf 1433647)) (node (lf 1695887) (lf 141296639574028) (lf 1695887) (lf 1695887)) (node (lf 16980418733) (lf 7305793435686459179020) (lf 16980418733) (lf 16980418733))) (node (node (lf 1252047977422454807) (lf 3375481) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 3825655861) (lf 9150422816960100646942) (lf 3825655861) (lf 3825655861)) (node (lf 65427317907539) (lf 135250735710228) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827109511223) (lf 882787994900283412) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 51129237069845) (lf 1116978477548199964) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819292319) (lf 8855401021365870575662) (lf 12819292319) (lf 12819292319)) (node (lf 14698569883) (lf 17248600134) (lf 14698569883) (lf 14698569883)) (node (lf 138005018534075) (lf 9002956946363166375958) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 1188989886728962057) (lf 3244315) (lf 134155988795496) (lf 1188989886728962057)) (node (lf 1384489) (lf 7895918115857467949080) (lf 1384489) (lf 1384489)) (node (lf 128107668906183) (lf 9372081009808703979598) (lf 128107668906183) (lf 128107668906183)) (node (lf 2007269) (lf 7748524298456525225992) (lf 2007269) (lf 2007269))) (node (node (lf 43433863667727) (lf 3162451) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703087) (lf 7822257242551085383708) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 1157540562351046668) (lf 16174948557) (lf 16174948557)) (node (lf 15503843503) (lf 882783596853755918) (lf 15503843503) (lf 15503843503))) (node (node (lf 7895918115861830975622) (lf 3473789) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622825) (lf 9372062969021915398174) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164807) (lf 1157552657650221078) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310192311) (lf 891803990382395412) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302559) (lf 963865983540641827) (lf 1302559) (lf 1302559)) (node (lf 1564849) (lf 7896161325630509187124) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 1157560357318737988) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345000124) (lf 137449289236506) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 110512261243017) (lf 3211559) (lf 9003056051943247773766) (lf 110512261243017)) (node (lf 97318121808009) (lf 7379535382582227583000) (lf 97318121808009) (lf 97318121808009)) (node (lf 14631420108) (lf 88520082333708) (lf 14631420108) (lf 14631420108)) (node (lf 1908841) (lf 747674506507747340) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854093) (lf 3514795) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339638464533) (lf 9372026939125384740892) (lf 31339638464533) (lf 31339638464533)) (node (lf 120410953375891) (lf 1157516373229092878) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 8559982882616152113166) (lf 16846332147) (lf 16846332147))) (node (node (lf 972878685320454280) (lf 810727101253836816) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124061) (lf 7379535391378320605224) (lf 4094124061) (lf 4094124061)) (node (lf 8120901717) (lf 1098966830100152346) (lf 8120901717) (lf 8120901717)) (node (lf 136905775456473) (lf 1044943972181000212) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 122606218043535) (lf 5829855753602429288464) (lf 122606218043535) (lf 122606218043535)) (node (lf 680003) (lf 9150512902146787754038) (lf 680003) (lf 680003)) (node (lf 6375989279) (lf 1157560359734657128) (lf 6375989279) (lf 6375989279)) (node (lf 2105585) (lf 108862657576996) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 7748515307749944885286) (lf 1204359)) (node (lf 1315075283132653602) (lf 9371702673355143708688) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1468216364308684866) (lf 8855419042361449857082) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 106390194915959185433296928) (lf 9126969352) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 42334217805837) (lf 3473729) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351112876580175884) (lf 8043492070646436053020) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 14832738445) (lf 1157532865501102088) (lf 14832738445) (lf 14832738445)) (node (lf 8855486620552901755048) (lf 7305658327697637818380) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 29139004497941) (lf 3506545) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 6863008537417445982238) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319301) (lf 91270269943828) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641074869) (lf 9224254820455253835790) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 102815008776339) (lf 711654507528044572) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341791) (lf 9372062974519473537064) (lf 4228341791) (lf 4228341791)) (node (lf 67626341195803) (lf 17248337958) (lf 67626341195803) (lf 67626341195803)) (node (lf 67627146502203) (lf 7748380190965030502422) (lf 67627146502203) (lf 67627146502203)))) (node (node (node (lf 11208417415) (lf 3326229) (lf 134153572876356) (lf 11208417415)) (node (lf 1324087979945549858) (lf 5829873772398985314328) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 57729259987013) (lf 9372062992111659581512) (lf 57729259987013) (lf 57729259987013)) (node (lf 876611) (lf 7231871349203642138632) (lf 876611) (lf 876611))) (node (node (lf 918828892453707908) (lf 3375433) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879702671) (lf 8043591149838238384156) (lf 11879702671) (lf 11879702671)) (node (lf 5436465169) (lf 738678858970333196) (lf 5436465169) (lf 5436465169)) (node (lf 138554573095084) (lf 7748524300655548481548) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 100615582834835) (lf 3473785) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120639541) (lf 8043681222930297585694) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003799) (lf 738678859641421846) (lf 65426781003799) (lf 65426781003799)) (node (lf 1684412239320891446) (lf 10334978068) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 51129237020685) (lf 837756396606275614) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114325151) (lf 9372026949020989390894) (lf 17114325151) (lf 17114325151)) (node (lf 6241869909) (lf 17248878696) (lf 6241869909) (lf 6241869909)) (node (lf 1135045111048782010) (lf 7305649328194964455450) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 92919001325703) (lf 3440925) (lf 137455329034356) (lf 92919001325703)) (node (lf 57727112241161) (lf 7822176175558769311768) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 9371927891819419615318) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 9002956938666584981512) (lf 16443547813) (lf 16443547813))) (node (node (lf 96216999387271) (lf 3342675) (lf 96216999387271) (lf 96216999387271)) (node (lf 3288670225) (lf 9297996768450533867548) (lf 3288670225) (lf 3288670225)) (node (lf 1728595) (lf 1157559254048997388) (lf 1728595) (lf 1728595)) (node (lf 131956832059566) (lf 5682272792713718054926) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 7896026205551422750854) (lf 3383707) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 67624059232283) (lf 8043564134837543878696) (lf 67624059232283) (lf 67624059232283)) (node (lf 122609976533143) (lf 1125988427595989014) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372063017957968232630) (lf 1107976775717404692) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 34636696870927) (lf 918836583665786938) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548465) (lf 9372026952319524274228) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 1157540566243360838) (lf 14832803997) (lf 14832803997)) (node (lf 14093889002893577273406) (lf 7748524308352129875994) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 7379454317793297612932) (lf 3424553) (lf 9076897090125446414440) (lf 7379454317793297612932)) (node (lf 128105521160329) (lf 7822320290746845429784) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679437) (lf 141303753916449) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 5682272791614206427148) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44531361882121) (lf 3260771) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987297813) (lf 6715371534432717832222) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089990970819895442) (lf 1157532865903755278) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16846315731) (lf 7231871352502177021966) (lf 16846315731) (lf 16846315731))) (node (node (lf 50029859676187) (lf 954842291477176336) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107765) (lf 7600959370658021179432) (lf 8389107765) (lf 8389107765)) (node (lf 8120901657) (lf 747687708901818404) (lf 8120901657) (lf 8120901657)) (node (lf 136904835801273) (lf 1098993765584617492) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8191210140627843072142) (lf 5829873768000938803216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1459208065542299714) (lf 9150548930943806783542) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 17114587355) (lf 5682227753418909384712) (lf 17114587355) (lf 17114587355)) (node (lf 3219847) (lf 135250937036836) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 13221568645) (lf 3162383) (lf 8560181054193896308774) (lf 13221568645)) (node (lf 95119098552453) (lf 7896026197850478526480) (lf 95119098552453) (lf 95119098552453)) (node (lf 113812943986823) (lf 9150666026733141884986) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105567) (lf 1098953083653881864) (lf 2105567) (lf 2105567))) (node (node (lf 9887797121271134789642) (lf 3178821) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1450157) (lf 9371657643955939688476) (lf 1450157) (lf 1450157)) (node (lf 14027448519) (lf 1044923633363648520) (lf 14027448519) (lf 14027448519)) (node (lf 24294408299) (lf 9224119711366920847372) (lf 24294408299) (lf 24294408299))) (node (node (lf 1243022086335823893) (lf 3309941) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 135801968320663) (lf 9150404802561591132190) (lf 135801968320663) (lf 135801968320663)) (node (lf 990910679573217476) (lf 107762944606228) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9298276040563618513108) (lf 9224263827654508593166) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 837756402579759250) (lf 810733698323603484) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228243487) (lf 9372026947921477763116) (lf 4228243487) (lf 4228243487)) (node (lf 138003542139091) (lf 1157540564095877158) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204713140467) (lf 127553416003606) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 1122313) (lf 3326231) (lf 127556637229126) (lf 1122313)) (node (lf 127005875314855) (lf 7895909108658213191704) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933166948361) (lf 9372062994310682837068) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892581) (lf 108860778528776) (lf 1892581) (lf 1892581))) (node (node (lf 25839664226315) (lf 3539273) (lf 25839664226315) (lf 25839664226315)) (node (lf 1433767) (lf 7379517370382741323804) (lf 1433767) (lf 1433767)) (node (lf 7583965257) (lf 9395511308) (lf 7583965257) (lf 7583965257)) (node (lf 17114734823) (lf 8560235083095773691916) (lf 17114734823) (lf 17114734823))) (node (node (lf 118208171548823) (lf 3219847) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639157) (lf 8043735266125826129950) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748167) (lf 10805755926) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775538359) (lf 747687700647411732) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 85837127663781805736280084) (lf 981871586225446942) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499769) (lf 9371765743541136310324) (lf 499769) (lf 499769)) (node (lf 6241820749) (lf 17248993398) (lf 6241820749) (lf 6241820749)) (node (lf 14020102025499227619420) (lf 7748380193164053757978) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 92918464454789) (lf 3408159) (lf 9002902928456405270596) (lf 92918464454789)) (node (lf 89464347826477860678565896) (lf 6715425574329711493144) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107668906121) (lf 9150666044325327929434) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257863) (lf 6124958620587021942796) (lf 15638257863) (lf 15638257863))) (node (node (lf 113811198828687) (lf 3424599) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702697) (lf 8043699236229295472668) (lf 11879702697) (lf 11879702697)) (node (lf 1522266157712302146) (lf 141296773791758) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1657395039200673872) (lf 7305586271203111387150) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 84628054252200188107210772) (lf 3539327) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16845873339) (lf 9371729708147047514152) (lf 16845873339) (lf 16845873339)) (node (lf 8191327264458147414166) (lf 10805788698) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 15570108436) (lf 2039929) (lf 2039929))) (node (node (lf 52228882882575) (lf 963883575726948387) (lf 52228882882575) (lf 52228882882575)) (node (lf 1515681) (lf 9150422830154240180278) (lf 1515681) (lf 1515681)) (node (lf 6376087639) (lf 1157559257941311558) (lf 6376087639) (lf 6376087639)) (node (lf 2105473) (lf 91270471270436) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1812045835) (lf 3457325) (lf 1812045835) (lf 1812045835)) (node (lf 8560118005452542083208) (lf 9372080980121890029592) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12249052440094493409292) (lf 725157614459142152) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1621361843598065704) (lf 7748308127873434304524) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 82209907429036952849072136) (lf 3211625) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 103366442524836) (lf 8043537107742221467678) (lf 103366442524836) (lf 103366442524836)) (node (lf 64327135158341) (lf 1044923633766301710) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867061) (lf 9076545759876487626766) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50029859659787) (lf 1116971880478433296) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685107381) (lf 9298059825442386935848) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 891802896977936420) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302006923448) (lf 6125012669280108625942) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270361) (lf 7379400270195359711248) (lf 270361) (lf 270361)) (node (lf 112713432342661) (lf 9372026953419035902006) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967038111) (lf 7305541231908302716936) (lf 14967038111) (lf 14967038111)) (node (lf 3318163) (lf 9076680879959936892964) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 882795696314450053) (lf 3408145) (lf 8560235097389424853030) (lf 882795696314450053)) (node (lf 810742502202318980) (lf 7822320286348798918672) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1035945575865450695) (lf 9371864833728054919240) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 2105565) (lf 6125012661583527231496) (lf 2105565) (lf 2105565))) (node (node (lf 95118293049477) (lf 3293509) (lf 95118293049477) (lf 95118293049477)) (node (lf 12684992653) (lf 6862963500321660567580) (lf 12684992653) (lf 12684992653)) (node (lf 1695943) (lf 1157560353292206088) (lf 1695943) (lf 1695943)) (node (lf 16980517069) (lf 127552744914956) (lf 16980517069) (lf 16980517069))) (node (node (lf 30238650343447) (lf 3252619) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107986675685179542) (lf 7822257243650597011486) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1098999269854716100) (lf 141301337702420) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9298262528114529304756) (lf 9076842997451894620174) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 981886983952621714) (lf 918820090991370268) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325103) (lf 9150404811357684154414) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356819) (lf 1157560355305472038) (lf 138003676356819) (lf 138003676356819)) (node (lf 139105067032763) (lf 7748515298953851863062) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 40134926082057) (lf 3473689) (lf 127557442535506) (lf 40134926082057)) (node (lf 1035927981531660455) (lf 6715326495137909162008) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912455614661) (lf 9150666037728258162766) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908965) (lf 135249057988616) (lf 1908965) (lf 1908965))) (node (node (lf 43433863553039) (lf 3490125) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819226791) (lf 9371765730346996776988) (lf 12819226791) (lf 12819226791)) (node (lf 14027448521) (lf 1157532865769537548) (lf 14027448521) (lf 14027448521)) (node (lf 17114734767) (lf 675618010907705358) (lf 17114734767) (lf 17114734767))) (node (node (lf 100615985488019) (lf 3375485) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416622761) (lf 9150566932148176764958) (lf 12416622761) (lf 12416622761)) (node (lf 119311441649815) (lf 1157533965952270358) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775440055) (lf 1098968476816801812) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 990879889489084556) (lf 918828887084392492) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1056817) (lf 9371864822732938641460) (lf 1056817) (lf 1056817)) (node (lf 6241755165) (lf 945863684692525124) (lf 6241755165) (lf 6241755165)) (node (lf 14020102025498824769596) (lf 115459056353306) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 110512261111941) (lf 3260709) (lf 9224480030123436720196) (lf 110512261111941)) (node (lf 97318121824393) (lf 7379517368183718068248) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262138234951729288) (lf 9372063014101892137072) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892519) (lf 7748272099076415275020) (lf 1892519) (lf 1892519))) (node (node (lf 927837191354318991) (lf 3408225) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879686289) (lf 8855419025868775440412) (lf 11879686289) (lf 11879686289)) (node (lf 133605361361107) (lf 1157509776159227918) (lf 133605361361107) (lf 133605361361107)) (node (lf 1974505) (lf 84671925010446) (lf 1974505) (lf 1974505))) (node (node (lf 119309428007063) (lf 711647908310794256) (lf 119309428007063) (lf 119309428007063)) (node (lf 1126004373065261210) (lf 7896026211044618059816) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401685) (lf 945844442769276954) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445950812216) (lf 891820483057057812) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86441664369572614550798350) (lf 1144046255204073507) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105505) (lf 9150485880549023481910) (lf 2105505) (lf 2105505)) (node (lf 6376054863) (lf 1157559258746617938) (lf 6376054863) (lf 6376054863)) (node (lf 1056881) (lf 8560036937906308562980) (lf 1056881) (lf 1056881)))) (node (node (node (lf 24740152582155) (lf 3506479) (lf 24740152582155) (lf 24740152582155)) (node (lf 12483674284) (lf 6641539521041959993372) (lf 12483674284) (lf 12483674284)) (node (lf 14832738501) (lf 725162012505718792) (lf 14832738501) (lf 14832738501)) (node (lf 136904835899561) (lf 7231817308207136849932) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7674566190327676371080) (lf 3359083) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134153036538020) (lf 7379481342685233922078) (lf 134153036538020) (lf 134153036538020)) (node (lf 64327672045637) (lf 1107974028549603342) (lf 64327672045637) (lf 64327672045637)) (node (lf 1675405039931916340) (lf 115458251046926) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10404368998033204142090) (lf 1143993478645309456) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12685058221) (lf 8855401018067335692328) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 1098968479837356068) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979483) (lf 7748326147769501958166) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319065) (lf 7379409277394614468624) (lf 1319065) (lf 1319065)) (node (lf 125908377182341) (lf 8043681238323460374586) (lf 125908377182341) (lf 125908377182341)) (node (lf 778333) (lf 5534662808028219293704) (lf 778333) (lf 778333)) (node (lf 3449251) (lf 107763280150566) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 141841429446666) (lf 3178761) (lf 135251071254566) (lf 141841429446666)) (node (lf 29140078370853) (lf 7822176171160722800656) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276964839556) (lf 8043744288718243676218) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 729169) (lf 7305550239107557474312) (lf 729169) (lf 729169))) (node (node (lf 24740957921293) (lf 3375425) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 7600770212876601507868) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679501) (lf 1157516372826439688) (lf 1679501) (lf 1679501)) (node (lf 136904835670185) (lf 7748371178268217606156) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14161207443) (lf 3441009) (lf 14161207443) (lf 14161207443)) (node (lf 11437260579666835849238) (lf 7822230222052832739358) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 102762974726248130400518164) (lf 141297579147284) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 134706483601589) (lf 7748515294555805351950) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 102814874558611) (lf 900803493190197272) (lf 102814874558611) (lf 102814874558611)) (node (lf 16980091037) (lf 9298239969427482083368) (lf 16980091037) (lf 16980091037)) (node (lf 67626206978131) (lf 11140382753) (lf 67626206978131) (lf 67626206978131)) (node (lf 69827243630683) (lf 7305649325995941199894) (lf 69827243630683) (lf 69827243630683)))) (node (node (node (lf 10134610055) (lf 3178773) (lf 108864805060676) (lf 10134610055)) (node (lf 1368103) (lf 9150548910053085855760) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 8855419050058031251528) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 7231862342004387381256) (lf 2105553) (lf 2105553))) (node (node (lf 918820095555379332) (lf 3260743) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1360121175547961358) (lf 8043564128240474112028) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 13893165199) (lf 725162012774154252) (lf 13893165199) (lf 13893165199)) (node (lf 15369609389) (lf 7748515293456293724172) (lf 15369609389) (lf 15369609389))) (node (node (lf 1252047979033067543) (lf 3408249) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825655833) (lf 9297996769550045495326) (lf 3825655833) (lf 3825655833)) (node (lf 52232641470487) (lf 141303753916436) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528440148023) (lf 945838390622994452) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 33537051025421) (lf 1134992876326117404) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325175) (lf 9150548926545760272430) (lf 17114325175) (lf 17114325175)) (node (lf 138003407855771) (lf 14094180434) (lf 138003407855771) (lf 138003407855771)) (node (lf 1144052860663513306) (lf 6125057707475405668378) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 84122371432583) (lf 3277083) (lf 135255500439656) (lf 84122371432583)) (node (lf 31338833174565) (lf 8043492068447412797464) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502125705) (lf 9372026969911710318676) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876165) (lf 8560181037701221892104) (lf 1876165) (lf 1876165))) (node (node (lf 9961448981879765196810) (lf 3195219) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 3288703017) (lf 8043618171436002656284) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 1044923633632083980) (lf 14027432081) (lf 14027432081)) (node (lf 17114456239) (lf 891790796242714638) (lf 17114456239) (lf 17114456239))) (node (node (lf 7896026205551489900690) (lf 3506557) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16711622809) (lf 9372080983420424912926) (lf 16711622809) (lf 16711622809)) (node (lf 118211661586583) (lf 1157559254720086038) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805189939383) (lf 945847186716147732) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 17044242358287) (lf 1144013269854871604) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564833) (lf 8855392017465150701620) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 1126007669787672644) (lf 14832853149) (lf 14832853149)) (node (lf 2089087) (lf 7748515301152875118618) (lf 2089087) (lf 2089087)))) (node (node (node (lf 6198790635083801870468) (lf 3260711) (lf 9076843028238220197958) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 8043618169236979400728) (lf 101716168319113) (lf 101716168319113)) (node (lf 1687756) (lf 88521021857818) (lf 1687756) (lf 1687756)) (node (lf 66528037642313) (lf 9395404812) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 44531361898509) (lf 3539297) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864357) (lf 9372062967922403770396) (lf 64325255864357) (lf 64325255864357)) (node (lf 1089990970954121427) (lf 10805690382) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16443662547) (lf 90169483231246) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269787) (lf 819734300642795536) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 8043618178033072422952) (lf 8389107771) (lf 8389107771)) (node (lf 5973385241) (lf 1157559254988521498) (lf 5973385241) (lf 5973385241)) (node (lf 136905775456441) (lf 1098987168514752532) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8191075032088930599054) (lf 7379382255796850196496) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1613893) (lf 9371900852629469298742) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 1157562558757945448) (lf 8523603999) (lf 8523603999)) (node (lf 3162371) (lf 115459727441956) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 9798992004) (lf 3178765) (lf 8560172046994641551398) (lf 9798992004)) (node (lf 1315079681179164706) (lf 7379508356586416799760) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1468220762355195970) (lf 9150566947541339553850) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1827037) (lf 882780298318872584) (lf 1827037) (lf 1827037))) (node (node (lf 9887652997286160605194) (lf 3506497) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11068316686594672459788) (lf 8855148809891132719132) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1695823) (lf 891801246032773128) (lf 1695823) (lf 1695823)) (node (lf 9150634525732254580904) (lf 7748380185467472363532) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46731190542357) (lf 3539313) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669463) (lf 7600878300367170224158) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704738771141) (lf 141298384551956) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664461525) (lf 7748524301755060109326) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 120407194820755) (lf 774704900767768604) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341883) (lf 9372080988917983051816) (lf 8523341883) (lf 8523341883)) (node (lf 67626072694811) (lf 882796797234806822) (lf 67626072694811) (lf 67626072694811)) (node (lf 13946306041455445884986) (lf 107762206408726) (lf 13946306041455445884986) (lf 13946306041455445884986)))) (node (node (node (lf 13355901063) (lf 3211543) (lf 135253084520516) (lf 13355901063)) (node (lf 1324087980348203042) (lf 6715317487938654404632) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 40136939708425) (lf 9372081006510169096264) (lf 40136939708425) (lf 40136939708425)) (node (lf 876579) (lf 7305658325498614562824) (lf 876579) (lf 876579))) (node (node (lf 7527046286980976582788) (lf 3424585) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1450159) (lf 9150395794262824747036) (lf 1450159) (lf 1450159)) (node (lf 5436448841) (lf 1157515273583230988) (lf 5436448841) (lf 5436448841)) (node (lf 131956697825452) (lf 8560181039900245147660) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 118207768879251) (lf 3506553) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825541145) (lf 9150485867354883948574) (lf 3825541145) (lf 3825541145)) (node (lf 65427317907479) (lf 1157515274254319638) (lf 65427317907479) (lf 65427317907479)) (node (lf 1684415537855774774) (lf 882790193923571732) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 51131384569877) (lf 900806791724818462) (lf 51131384569877) (lf 51131384569877)) (node (lf 516157) (lf 9372062977818008420398) (lf 516157) (lf 516157)) (node (lf 6241869901) (lf 16375881844) (lf 6241869901) (lf 6241869901)) (node (lf 1144052310303523002) (lf 7748371185964799000602) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 110511187370119) (lf 3473693) (lf 137455463252086) (lf 110511187370119)) (node (lf 57727112224777) (lf 7895963151853741735960) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 9150666042126304673878) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 639588114242846732) (lf 15369543845) (lf 15369543845))) (node (node (lf 113809185431687) (lf 3391829) (lf 113809185431687) (lf 113809185431687)) (node (lf 7583703081) (lf 9371783744745506291740) (lf 7583703081) (lf 7583703081)) (node (lf 50033618231379) (lf 1107974028415385612) (lf 50033618231379) (lf 50033618231379)) (node (lf 139654084542638) (lf 6124994650483552600078) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 1253401) (lf 3441023) (lf 1253401) (lf 1253401)) (node (lf 67624193450011) (lf 8855220874082240544808) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804653068439) (lf 738678859909857306) (lf 135804653068439) (lf 135804653068439)) (node (lf 9150697582724241866934) (lf 13153894420) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 52228882915343) (lf 981886979388497978) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548449) (lf 9298276004821570879540) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 1044943976006484038) (lf 16980353229) (lf 16980353229)) (node (lf 14093889002893308837950) (lf 8560181047596826542106) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 7379454317793767399558) (lf 3457321) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 6789194545579406164104) (lf 7896107267041817853976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1495245659191222340) (lf 137449759055994) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 1621361844068098120) (lf 82472767504396) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 44533509398537) (lf 3309923) (lf 44533509398537) (lf 44533509398537)) (node (lf 93091568025198314593222676) (lf 6862945487022662680606) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1089990970954113170) (lf 891801246435426318) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1126035163149394130) (lf 7305658328797149446158) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 50029725442059) (lf 954842291477438480) (lf 50029725442059) (lf 50029725442059)) (node (lf 4094009373) (lf 7822320299542938452008) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 11007172644) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302812360920) (lf 1099005860212703252) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1318945) (lf 6641530507245635469328) (lf 1318945) (lf 1318945)) (node (lf 1459212463588810818) (lf 9371909859828724056118) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 14967070879) (lf 6124949611188743929864) (lf 14967070879) (lf 14967070879)) (node (lf 3227907) (lf 137449960325156) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 11074117765) (lf 3211535) (lf 9002902911963730853926) (lf 11074117765)) (node (lf 125905692598437) (lf 9150404794865009737744) (lf 125905692598437) (lf 125905692598437)) (node (lf 118210990497927) (lf 9372026955618059157562) (lf 118210990497927) (lf 118210990497927)) (node (lf 1826977) (lf 5682272789415183171592) (lf 1826977) (lf 1826977))) (node (node (lf 86321394720901) (lf 3195205) (lf 86321394720901) (lf 86321394720901)) (node (lf 12684992677) (lf 6862945485923151052828) (lf 12684992677) (lf 12684992677)) (node (lf 1712335) (lf 1157552656710696968) (lf 1712335) (lf 1712335)) (node (lf 16980517093) (lf 107761535320076) (lf 16980517093) (lf 16980517093))) (node (node (lf 1243039680132481045) (lf 3342709) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 855785096552431766) (lf 7379535385880762466334) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1098999269854716114) (lf 141300398063636) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9298276040563618513076) (lf 8560235084195285319694) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 981871590655615122) (lf 819740897712562204) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341871) (lf 9372080991117006307372) (lf 8523341871) (lf 8523341871)) (node (lf 16846135515) (lf 1044926383820439590) (lf 16846135515) (lf 16846135515)) (node (lf 140204713140443) (lf 134150485868566) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 22541666230281) (lf 3375385) (lf 134153707094086) (lf 22541666230281)) (node (lf 127004935774343) (lf 8043483061248158040088) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259970569) (lf 9372081008709192351820) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990885) (lf 115457848393736) (lf 1990885) (lf 1990885))) (node (node (lf 43431850270731) (lf 3375437) (lf 43431850270731) (lf 43431850270731)) (node (lf 12819226767) (lf 7896026204447548293148) (lf 12819226767) (lf 12819226767)) (node (lf 5436416017) (lf 10805673996) (lf 5436416017) (lf 5436416017)) (node (lf 16175128783) (lf 9002956940865608237068) (lf 16175128783) (lf 16175128783))) (node (node (lf 100615582834823) (lf 3244411) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639145) (lf 8043744273325080887326) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415315) (lf 17248206870) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204444672231) (lf 11006148628) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 85837127663781805736280076) (lf 981871586225709086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499761) (lf 7822257255745224917044) (lf 499761) (lf 499761)) (node (lf 8389369941) (lf 16778535034) (lf 8389369941) (lf 8389369941)) (node (lf 14020102025499227619388) (lf 8560036932408750424090) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 110510650499205) (lf 3490079) (lf 9002956971651933814852) (lf 110510650499205)) (node (lf 101716168335525) (lf 7379508360984463310872) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769540) (lf 9372026973210245202010) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 78074720927756) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206245908614) (lf 3473755) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11879702673) (lf 8043708243428550230044) (lf 11879702673) (lf 11879702673)) (node (lf 1522266157846519874) (lf 725162012908371982) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1657395039200477232) (lf 7748308128972945932302) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 84628054252200188107210760) (lf 684626310546522128) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325083) (lf 7379508369780556333096) (lf 12819325083) (lf 12819325083)) (node (lf 9076798002144061571222) (lf 17248239642) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440393833) (lf 16375513108) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86440483642843358226989070) (lf 1144030862041055299) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 2105529) (lf 9371783759039157452854) (lf 2105529) (lf 2105529)) (node (lf 6376087631) (lf 1107994370789785670) (lf 6376087631) (lf 6376087631)) (node (lf 1056895) (lf 7231871364596804927524) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1812062219) (lf 3506477) (lf 1812062219) (lf 1812062219)) (node (lf 8560118009301034123400) (lf 6198817663272125448220) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027432133) (lf 1157503178686709768) (lf 14027432133) (lf 14027432133)) (node (lf 136905372803303) (lf 8559964867118130970636) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 82209907429036952849055752) (lf 3260777) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1098981675520925860) (lf 6862963501421172195358) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 46734814781461) (lf 1157552657113350158) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528305913909) (lf 9224119712466432475150) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50031738740763) (lf 1116971880478695440) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 9371846801737359360040) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 1157540563961659428) (lf 14564368585) (lf 14564368585)) (node (lf 9445854496202495295672) (lf 84672461881366) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270353) (lf 8043483056850111528976) (lf 270353) (lf 270353)) (node (lf 125908377215173) (lf 9298276005921082507318) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587343) (lf 7748263089678137262088) (lf 17114587343) (lf 17114587343)) (node (lf 3326211) (lf 7748524313849688014884) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 9597689991) (lf 3440913) (lf 9002956955159259398182) (lf 9597689991)) (node (lf 1026919682631073957) (lf 7896107262643771342864) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 963883583378350214) (lf 8855365006862502707272) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1810593) (lf 84671522357256) (lf 1810593) (lf 1810593))) (node (node (lf 112710479093893) (lf 3342661) (lf 112710479093893) (lf 112710479093893)) (node (lf 1548461) (lf 8043555121041219354652) (lf 1548461) (lf 1548461)) (node (lf 13893165199) (lf 725157614727577612) (lf 13893165199) (lf 13893165199)) (node (lf 16980517037) (lf 134149814779916) (lf 16980517037) (lf 16980517037))) (node (node (lf 47830836387863) (lf 3277175) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 7896044219945569435678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 127554154201108) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 9224470993237368012814) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1286173) (lf 927827290380066844) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 8043618181331607306286) (lf 12819325087) (lf 12819325087)) (node (lf 16846151899) (lf 13154656324) (lf 16846151899) (lf 16846151899)) (node (lf 140204578857179) (lf 9002893895968383074326) (lf 140204578857179) (lf 140204578857179)))) (node (node (node (lf 1188972293469110281) (lf 3490073) (lf 134154512400466) (lf 1188972293469110281)) (node (lf 1035923583082487942) (lf 6862900447727854010392) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 119310502125765) (lf 9372026966613175435342) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443580645) (lf 137448081276936) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603750411) (lf 3539277) (lf 25840603750411) (lf 25840603750411)) (node (lf 11745419407) (lf 7379535384781250838556) (lf 11745419407) (lf 11745419407)) (node (lf 16174948559) (lf 891801246301208588) (lf 16174948559) (lf 16174948559)) (node (lf 16174932143) (lf 693632409685622798) (lf 16174932143) (lf 16174932143))) (node (node (lf 118208171532435) (lf 3391869) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622745) (lf 9298140884738121613342) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415255) (lf 945844442500841494) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775308983) (lf 1107975676205760532) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 990895282853224602) (lf 1135001672419213347) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 96718788214909369626001440) (lf 7822347327737772490804) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 1157540566109143108) (lf 8389369885) (lf 8389369885)) (node (lf 16980599029) (lf 127553684439066) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 92919001391241) (lf 3309861) (lf 8560235114981610897478) (lf 92919001391241)) (node (lf 101716168335497) (lf 7600878297068635340824) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443769480) (lf 9372081028500401651824) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781959) (lf 8559928838321111941132) (lf 16577781959) (lf 16577781959))) (node (node (lf 927837191354310790) (lf 3440993) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16174686381) (lf 9150566931048665137180) (lf 16174686381) (lf 16174686381)) (node (lf 120410819158163) (lf 738678859104550926) (lf 120410819158163) (lf 120410819158163)) (node (lf 1974449) (lf 7231817309306648477710) (lf 1974449) (lf 1974449))) (node (node (lf 972865490711134344) (lf 774698305241579536) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1548349) (lf 8855256902879259574312) (lf 1548349) (lf 1548349)) (node (lf 8120901719) (lf 1157540563290570778) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445145505848) (lf 945863679390810132) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86441664369572614550765582) (lf 1144046255204073539) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9445588753034933305504) (lf 9371846809433940754486) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604055) (lf 1108000967859552338) (lf 8523604055) (lf 8523604055)) (node (lf 2105599) (lf 9002758795676143108132) (lf 2105599) (lf 2105599)))) (node (node (node (lf 42332338626571) (lf 3391797) (lf 42332338626571) (lf 42332338626571)) (node (lf 1425580) (lf 6715326497336932417564) (lf 1425580) (lf 1425580)) (node (lf 1679557) (lf 1157507576733286408) (lf 1679557) (lf 1679557)) (node (lf 128108474212521) (lf 7305604284502109274124) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7674638256168252850316) (lf 3457387) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1098981675520925860) (lf 8043564129339985739806) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 51132995510293) (lf 1157560353694859278) (lf 51132995510293) (lf 51132995510293)) (node (lf 1675407238955171892) (lf 127552879132686) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10404369013426366930954) (lf 1143993478645571600) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12685058205) (lf 9150548923247225389096) (lf 12685058205) (lf 12685058205)) (node (lf 14564270233) (lf 1157559255659610148) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979451) (lf 8559982887014198624278) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319057) (lf 7895918111459421437968) (lf 1319057) (lf 1319057)) (node (lf 1026937276964864197) (lf 8855337977568157040698) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 778329) (lf 5682236760618164142088) (lf 778329) (lf 778329)) (node (lf 3482023) (lf 108862791794726) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 1106053) (lf 3211529) (lf 137450094542886) (lf 1106053)) (node (lf 10773132750418941878306) (lf 8043537100045640073232) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1630279) (lf 9298122885732774887482) (lf 1630279) (lf 1630279)) (node (lf 1056857) (lf 7748272096877392019464) (lf 1056857) (lf 1056857))) (node (node (lf 42333143965709) (lf 3408193) (lf 42333143965709) (lf 42333143965709)) (node (lf 11068316686594672459788) (lf 7822131141761518780444) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14832738501) (lf 10805641224) (lf 14832738501) (lf 14832738501)) (node (lf 9150666052579048063176) (lf 91268860657676) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14161240211) (lf 3457393) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 7896017198347805163550) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307530437) (lf 90170758299668) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104933028053) (lf 8560172033800502018062) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120407060603027) (lf 1143997876692082712) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341815) (lf 9372026945722454507560) (lf 4228341815) (lf 4228341815)) (node (lf 51133398278171) (lf 11141390374) (lf 51133398278171) (lf 51133398278171)) (node (lf 69827243630651) (lf 91269531746326) (lf 69827243630651) (lf 69827243630651)))) (node (node (node (lf 11208351879) (lf 3277077) (lf 115461874925636) (lf 11208351879)) (node (lf 30239724216359) (lf 9372026932528314974224) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453701) (lf 9298239987019668127816) (lf 44535120453701) (lf 44535120453701)) (node (lf 1712289) (lf 7305649318299359805448) (lf 1712289) (lf 1712289))) (node (node (lf 918828891648401540) (lf 3293511) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11142112670088899641358) (lf 6862999529118679597084) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436465225) (lf 1157507577001721868) (lf 5436465225) (lf 5436465225)) (node (lf 16980222125) (lf 8560172032700990390284) (lf 16980222125) (lf 16980222125))) (node (node (lf 1252047979033116695) (lf 3424633) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8120639543) (lf 9371783745845017919518) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003847) (lf 137449758998548) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975031351) (lf 1044917583901540372) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 51129237069837) (lf 1144000075715338268) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819226783) (lf 9371909855430677545006) (lf 12819226783) (lf 12819226783)) (node (lf 16846119067) (lf 17248698450) (lf 16846119067) (lf 16846119067)) (node (lf 1144052860663513274) (lf 90170288537626) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 92918464454791) (lf 3293467) (lf 137454523727976) (lf 92918464454791)) (node (lf 22542605918217) (lf 6715371531134182948888) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 9372081013107238862932) (lf 128106595147913) (lf 128106595147913)) (node (lf 1876133) (lf 9002902895471056437256) (lf 1876133) (lf 1876133))) (node (node (lf 9961593105863934074890) (lf 3277139) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3288702993) (lf 8855274910680699322396) (lf 3288702993) (lf 3288702993)) (node (lf 16174948553) (lf 1157552656979132428) (lf 16174948553) (lf 16174948553)) (node (lf 139654084739278) (lf 945833992576466958) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 7896026202252887867526) (lf 3539325) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9150418326558640242840) (lf 7379472340983537303592) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804116164759) (lf 1107974029086474262) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372063017957968363734) (lf 1044926379994693652) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 34636696870935) (lf 1144014369366392867) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105535) (lf 9150539922645040398388) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 945864778902454305) (lf 14832804045) (lf 14832804045)) (node (lf 69827243728991) (lf 8560172040397571784730) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 7379382255801213173892) (lf 3309863) (lf 9003056058540317540434) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 7527172385566955733016) (lf 128105521160357) (lf 128105521160357)) (node (lf 1786060) (lf 141302814277665) (lf 1786060) (lf 1786060)) (node (lf 66528037642281) (lf 882782497342128140) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 26939175854089) (lf 3162467) (lf 26939175854089) (lf 26939175854089)) (node (lf 33538661720085) (lf 9372080982320913285148) (lf 33538661720085) (lf 33538661720085)) (node (lf 981902380739747986) (lf 17248141326) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16846348531) (lf 7231862345302922264590) (lf 16846348531) (lf 16846348531))) (node (node (lf 17044376608779) (lf 837748700024881168) (lf 17044376608779) (lf 17044376608779)) (node (lf 4094074925) (lf 8855274917277769089064) (lf 4094074925) (lf 4094074925)) (node (lf 8120901705) (lf 1107974029354909722) (lf 8120901705) (lf 8120901705)) (node (lf 136905641238713) (lf 1107994367903711252) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8191210140627843104918) (lf 7822104113566684741648) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953868503918762827842) (lf 8043744286519220420662) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 14967070935) (lf 1157562559697469558) (lf 14967070935) (lf 14967070935)) (node (lf 3187075) (lf 127554355527716) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 9463472261) (lf 3244301) (lf 9002893904764476096550) (lf 9463472261)) (node (lf 1315079681447600162) (lf 7822230214356251344912) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1468220762757849154) (lf 9298140900131284402234) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1827033) (lf 891787497707831304) (lf 1827033) (lf 1827033))) (node (node (lf 9887797112474236461066) (lf 3522881) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11879686309) (lf 9150296715071022415900) (lf 11879686309) (lf 11879686309)) (node (lf 12322848423588720590862) (lf 1157533965012746248) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 9150666052579047833768) (lf 8560036924712169029644) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 46732801155093) (lf 3178869) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 7896026205547059920926) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705007206597) (lf 1318932) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 8560181040999756775438) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120409073901723) (lf 774704902311346204) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228309023) (lf 8043618180232095678508) (lf 4228309023) (lf 4228309023)) (node (lf 12765696389844770185242) (lf 891803996489564198) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 13946297033705294348346) (lf 108861718052886) (lf 13946297033705294348346) (lf 13946297033705294348346)))) (node (node (node (lf 13356032135) (lf 3277079) (lf 137452107808836) (lf 13356032135)) (node (lf 100617059377319) (lf 6862891440528599253016) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874311) (lf 9371900864724097204300) (lf 57729796874311) (lf 57729796874311)) (node (lf 548899) (lf 7748380183268449107976) (lf 548899) (lf 548899))) (node (node (lf 1171471) (lf 3457353) (lf 1171471) (lf 1171471)) (node (lf 12819226791) (lf 9371756723147742019612) (lf 12819226791) (lf 12819226791)) (node (lf 7583965261) (lf 747686058225090572) (lf 7583965261) (lf 7583965261)) (node (lf 138554572898476) (lf 9002902897670079692812) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 87421443301511) (lf 3539321) (lf 87421443301511) (lf 87421443301511)) (node (lf 8120639529) (lf 8043699237328807100446) (lf 8120639529) (lf 8120639529)) (node (lf 65426780905495) (lf 747686058896179222) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672243) (lf 891797393312530452) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 85835946946058649289785356) (lf 954849988058832926) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516153) (lf 9372080992216517935150) (lf 516153) (lf 516153)) (node (lf 8389369947) (lf 17248977012) (lf 8389369947) (lf 8389369947)) (node (lf 2072701) (lf 91269800181786) (lf 2072701) (lf 2072701)))) (node (node (node (lf 110512261111943) (lf 3490077) (lf 7748524331441874059332) (lf 110512261111943)) (node (lf 57727649128457) (lf 7379472332187444281368) (lf 57727649128457) (lf 57727649128457)) (node (lf 119310502109321) (lf 9372026971011221946454) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908967) (lf 5534662810227242549260) (lf 1908967) (lf 1908967))) (node (node (lf 113811198713999) (lf 3424597) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703057) (lf 7822320292945868685340) (lf 7583703057) (lf 7583703057)) (node (lf 12470404365078758056002) (lf 1125988426924900364) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 139653413453998) (lf 82472901722126) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 13745439023113) (lf 3473791) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414197357364871227) (lf 9150368779262130241576) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 135804116066455) (lf 1157515274522755098) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372063017957162926262) (lf 13288128532) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 52231030431771) (lf 1144026463994478627) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105533) (lf 9372080995515052818484) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 1157552660871446598) (lf 14832738461) (lf 14832738461)) (node (lf 17114816759) (lf 9002902905366661087258) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 7379454317793767399556) (lf 3522857) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8560118009301034123428) (lf 7822347312344609701912) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12249052440094493409292) (lf 725156514947497992) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1621361844068098088) (lf 7231799293808627335180) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 82208726765350394861289480) (lf 3342691) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 134702591025317) (lf 7379454321087469649950) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 1157533965415399438) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 7748380186566983991310) (lf 2007157) (lf 2007157))) (node (node (lf 50031738724379) (lf 963849490866135056) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107757) (lf 7896107275837910876200) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 17248321572) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812360888) (lf 1108013059601661972) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270367) (lf 6715317483540607893520) (lf 270367) (lf 270367)) (node (lf 1459212463857246274) (lf 9371927874227233570870) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 14967038159) (lf 76974940848136) (lf 14967038159) (lf 14967038159)) (node (lf 3260675) (lf 7305793448880598712356) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 13221601413) (lf 3244303) (lf 9076689888258703278118) (lf 13221601413)) (node (lf 99517145063557) (lf 9371765723749927010320) (lf 99517145063557) (lf 99517145063557)) (node (lf 118211393151111) (lf 9372062984415078187066) (lf 118211393151111) (lf 118211393151111)) (node (lf 1810649) (lf 82472499068936) (lf 1810649) (lf 1810649))) (node (node (lf 112710479126669) (lf 3227973) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611185293) (lf 7379454319987958022172) (lf 11611185293) (lf 11611185293)) (node (lf 14027448463) (lf 1098966828892192776) (lf 14027448463) (lf 14027448463)) (node (lf 16175112397) (lf 108861046964236) (lf 16175112397) (lf 16175112397))) (node (node (lf 1243039680132513813) (lf 3162487) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1107989974287311014) (lf 7527109338470707314718) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1098997070630109380) (lf 108862456250388) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9298276040563618382004) (lf 9002956941965119864846) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 981886983952629915) (lf 819740898585133084) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341855) (lf 7379508373079091216430) (lf 8523341855) (lf 8523341855)) (node (lf 14832853147) (lf 1157559255793827878) (lf 14832853147) (lf 14832853147)) (node (lf 140204713140411) (lf 135249997512726) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 40133852274697) (lf 3408153) (lf 135253218738246) (lf 40133852274697)) (node (lf 127005875364007) (lf 6198817661073102192664) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527527676485877768) (lf 9150539936938691559502) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990887) (lf 127552476479496) (lf 1990887) (lf 1990887))) (node (node (lf 25840603766799) (lf 3391821) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564847) (lf 8043600157037493141532) (lf 1564847) (lf 1564847)) (node (lf 7583965201) (lf 9396297740) (lf 7583965201) (lf 7583965201)) (node (lf 16175128751) (lf 9076842996352382992396) (lf 16175128751) (lf 16175128751))) (node (node (lf 118207768879239) (lf 3277179) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416639129) (lf 9150548917749667250206) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748119) (lf 882794047717539862) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204444672215) (lf 891802890870751252) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 85837127663781805736230924) (lf 1116979577060089886) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 466993) (lf 8043618184630142189620) (lf 466993) (lf 466993)) (node (lf 6241820701) (lf 17249026170) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672658288700) (lf 107762474844186) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 92919001325701) (lf 3178789) (lf 9076843027138708570180) (lf 92919001325701)) (node (lf 92919941079177) (lf 7822230218754297856024) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 9372081016405773746266) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2023655) (lf 7231763265011608305676) (lf 2023655) (lf 2023655))) (node (node (lf 927828394321764486) (lf 3318163) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16174686383) (lf 8043735265026314502172) (lf 16174686383) (lf 16174686383)) (node (lf 120410953392339) (lf 1157507577135939598) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161131920359472) (lf 8559964868217642598414) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 84628054252200188107194376) (lf 702640709056036880) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16845889723) (lf 7822230227550390878248) (lf 16845889723) (lf 16845889723)) (node (lf 9076798002144061472918) (lf 882794047985975322) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950943320) (lf 16509747220) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 86441664234464075638292494) (lf 1080981565829988387) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1450145) (lf 7600959378354602573878) (lf 1450145) (lf 1450145)) (node (lf 8523604059) (lf 1157560357452955718) (lf 8523604059) (lf 8523604059)) (node (lf 1056893) (lf 7305658340891777351716) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1155085) (lf 3522861) (lf 1155085) (lf 1155085)) (node (lf 8560118009301034107016) (lf 6346391615862070296604) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1712333) (lf 88519813005320) (lf 1712333) (lf 1712333)) (node (lf 136904835915945) (lf 6125012663782550487052) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 79724190736521) (lf 3309929) (lf 79724190736521) (lf 79724190736521)) (node (lf 134153036562613) (lf 8043555122140730982430) (lf 134153036562613) (lf 134153036562613)) (node (lf 64327135158293) (lf 1098966829294845966) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329169461) (lf 107761669537806) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738707979) (lf 1134986279256350736) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107357) (lf 8855364989270316662824) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 1044925284308811812) (lf 16711885013) (lf 16711885013)) (node (lf 2056315) (lf 7231817313704694988822) (lf 2056315) (lf 2056315))) (node (node (lf 1319071) (lf 6715326490739862650896) (lf 1319071) (lf 1319071)) (node (lf 117111478853765) (lf 9372062982216054931510) (lf 117111478853765) (lf 117111478853765)) (node (lf 14966972575) (lf 9002641686692668473352) (lf 14966972575) (lf 14966972575)) (node (lf 3350935) (lf 8560181053094384680996) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 10134560903) (lf 3457297) (lf 9003056034351061729318) (lf 10134560903)) (node (lf 1026915284316102788) (lf 8043681215233716191248) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1035941177416278150) (lf 9150512912042392404040) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1777873) (lf 7231817306008113594376) (lf 1777873) (lf 1777873))) (node (node (lf 112711552835717) (lf 3162439) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417357) (lf 9297933718055750565916) (lf 1417357) (lf 1417357)) (node (lf 1827023) (lf 1157503178955145228) (lf 1827023) (lf 1827023)) (node (lf 16174915757) (lf 135249326424076) (lf 16174915757) (lf 16174915757))) (node (node (lf 47832447000599) (lf 3309943) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974220062870) (lf 8043618172535514284062) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 48934106587207) (lf 141302814277652) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 693636807732150292) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 963856087936163868) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325179) (lf 8855337970971087274030) (lf 17114325179) (lf 17114325179)) (node (lf 14967070875) (lf 17248583748) (lf 14967070875) (lf 14967070875)) (node (lf 140204578857147) (lf 7748524306153106620438) (lf 140204578857147) (lf 140204578857147)))) (node (node (node (lf 1188989885655154697) (lf 3522841) (lf 135254024044626) (lf 1188989885655154697)) (node (lf 1035927981128999046) (lf 7379409281792660979736) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128106595147973) (lf 9298276019115222040654) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 7748515291257270468616) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789794827) (lf 3359055) (lf 43432789794827) (lf 43432789794827)) (node (lf 3288719405) (lf 7527109337371195686940) (lf 3288719405) (lf 3288719405)) (node (lf 14027448465) (lf 1157533965281181708) (lf 14027448465) (lf 14027448465)) (node (lf 17114652879) (lf 747675606019375118) (lf 17114652879) (lf 17114652879))) (node (node (lf 118209782145171) (lf 3416479) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622837) (lf 9371927861033094037534) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 1157540563022135318) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204310421687) (lf 11140382740) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8117414157133615939724) (lf 810743594935025710) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564861) (lf 9150512901047276126260) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 1157552660737228868) (lf 14832853205) (lf 14832853205)) (node (lf 16980549853) (lf 134150754304026) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 110511187435657) (lf 3326245) (lf 9002956972751445442630) (lf 110511187435657)) (node (lf 128105521160359) (lf 7896026202248525037592) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443753096) (lf 9372081032898448162936) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 9002650696090946486284) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 3473761) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 9298140883638609985564) (lf 16174686353) (lf 16174686353)) (node (lf 133604958691475) (lf 1157515273717448718) (lf 133604958691475) (lf 133604958691475)) (node (lf 16175145137) (lf 7305604285601620901902) (lf 16175145137) (lf 16175145137))) (node (node (lf 972878685320454294) (lf 783705503086960656) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124085) (lf 9150404808059149271080) (lf 4094124085) (lf 4094124085)) (node (lf 5973401625) (lf 1044923634571608090) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955257345633878072) (lf 1044942872669356052) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 87421577519247) (lf 1144050653250650179) (lf 87421577519247) (lf 87421577519247)) (node (lf 565315) (lf 7896134305132256542774) (lf 565315) (lf 565315)) (node (lf 6376054815) (lf 1157560358258262098) (lf 6376054815) (lf 6376054815)) (node (lf 2105597) (lf 9076545771971115532324) (lf 2105597) (lf 2105597)))) (node (node (node (lf 24740957888523) (lf 3359031) (lf 24740957888523) (lf 24740957888523)) (node (lf 1523884) (lf 6862900449926877265948) (lf 1523884) (lf 1523884)) (node (lf 13758931085) (lf 725164211529007112) (lf 13758931085) (lf 13758931085)) (node (lf 136905372803273) (lf 7748326142271943819276) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7674638256168252850312) (lf 3285391) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1499191) (lf 6715425577628246376478) (lf 1499191) (lf 1499191)) (node (lf 64327672045589) (lf 88520752545812) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028083) (lf 134149948997646) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10404369013426501148682) (lf 702645107102547992) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16980091061) (lf 8855419032465845207080) (lf 16980091061) (lf 16980091061)) (node (lf 16711884953) (lf 1157560355171254308) (lf 16711884953) (lf 16711884953)) (node (lf 68727732002907) (lf 9076491721079005593622) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 303139) (lf 8043492064049366286352) (lf 303139) (lf 303139)) (node (lf 954875284611965060) (lf 8043699252721969889338) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 778321) (lf 6124958618387998687240) (lf 778321) (lf 778321)) (node (lf 3514795) (lf 115459861659686) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p34953 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0c17a87dd138e27243f082431bb61b9438987150c7213bc28582e10422193c6bc8dbf10be081a864c85d1137235c44d4ddb8fba376c3f187df0d560f541e790c922f62eca42fc85f21ae0fba864c7dd0fc22fdc3f187df05ea2fe437990c91bc1376e3f187df0d521aac3ee87e117ee2fe41ea917f0fc21f7c31286210dca1c4c31c83f10cf245f422a42f58fba1f845fb87e317e61f7c31286210cc6199c3328b6117ba376c17a86430dca1aac354871322fa0fc422a42f58fba1f845fb87df17f21f8c5f9866716c20f5417a86ab22ff442c8bf42f58fba1f845fb87df17f20f541e7864705ea45fe5d991798de636ba6edc7dd0fc62fcc3f08bf70cca2f743ef91791bb61aac354917f07e21f7c3ee8bf90fc22fdc5f286f11b5d45fe3ee87e317e61f845fb866716c20f541e7917f22f7084417e4ddba2f21f743f08bf70fbe2fe4310861b0c8a14445f286f11bb645ec6e0483f900220fa8bfc7dd0fc22fdc3ef8bf917661bcc6ed86210c3614446e08be522f713d469051798fc61f7c32186ab22f645e28bec7e10fbe0f641ea86390e2a1984108826ea2f3188430d85130fba1f845fb87e317e6199c5b087df07aa0f3c8bc517b8fc61f7c32186a90d561f745f987e117ee19945ee866716c20f541e783f122f31c748bbc21105e5349669287551a3d45d68798924a2e70fac8b8c631112645be49888e6a2db18841ed83d502be007c0b1516b8c360f6c1e781c0a2d3070455d5167879e0f1c862835aa2cb195c36351638fc61f7c3ee86c70c6e1e9a8b0c6590845457e3128621002e003c22f515d8082456e430880592622012434c86921a3434420651598a8a108a8abc10700194556175820ea2a345448a9c7e30fbe1aa28a8c7e30fba18cc363514f8d021dd28a6c2d9042209b254fd14d06ca0d8454f514d95360dbc565514b8fb215742e9860aa27f130489f5125a24a06da5f7c7dd0d912f56392872115762f540b78beea2930f1c30981e8a28f0614006514583f206f28a1c60b0f92445c46c51418dc618e289fc3f108ad44f62ba8514a27712ec2f491330c52118489cc575080944de118826c997732e465d83dca26b1b9c18c51338b7e17042024d099a12341c1ee5131910e0ef288cd119077944be1088276a25b1b843a4474f882600323a5c74b0c6e1d3a895c80111c944a61178314a24f1fec49351258c16212449f88daa2470ef41438887224324fc43848cd927e2332470c7ff11c2182a88fc36f223b16e4146847310ea22ee47188baa23721cc4848942a233221488bc94b129120b6499882ca22b09d4017845c9087246c42151138c7e100a888c4cb0211360e3428774995b0b641bd8211195732b465583dc9b0336046c183dca21f07ec880862107b944363738638a21708441bd82f4a21318ec31c510787e2117a882c1f703f628da881c65b0c7144060fd8160a1f7032487d88a2a1ff196431c50fd8cae18e287dc91b102d43e63ea85dd0f9943de29285210c1543d63e786570ea122064a58880a1e724fc42450f18dae0ef44838909111524d648d8934a1df0a5c05150ed8c9618e2875c94b117d43a684f8228a1cf23a4318486590ca20be47f882e831b186c30983db078e06342d4810503cd438e31283db07b2026407e4b678fbe1f7487187810f0e1e2c62b4b638fc61f845b48b630cca2d9a872c6e92131438e3ef87dd21c630443bf8c18a1c71e143bc8c0ea1c3432c20550df91ae229a3fbc86909aa1fdc46550dd803a035a86dd09110c143663f68842989b1f8c3f08c4ca1af1fdc44e50d58fee21a2869c869081e43463fb88a8a18b089485cc7e30fc21f7c3ee90b90dce195c3d290990d8e1d1c2c1848d0a3a126c6d38da3217b0f8c85e50b98fc61f7c3ee90b90c6618d436387a5218a36ca40ac9331029433e1f082010fc61f843438689084a090c20590cd8452432e45388d710cd432632786869937109421584311b86326c00984008fdf1fbc00250c7802600325f8c7e30fc219a43358bf0a18b12342c185a10936369c6d190bf87c642fa626c6690cd6313285cc7df0fba42e46d386eb218716843d250c1820a003285ccdb3218642e42c190c0a1871f8c3ef87dd0d8e1b3431b90b70f4d43061f1848d0936368c85fc527217b103c26a90bb914224cc46250b98fc61f7c3ee87a90f4a18dc36490b784f21aaa85ac3ef2167224c3f387e58fca0012858c51517c942be3fb885ea15b1f8c3ef909ca157005c23f8404a1530f8c26950a7a10a230a852c3d5079e0bda850c7e30fbe428283ec00520fa083a412c931104905f6039819f02f9428e00f800c9193235c46448eb8c62134c47588c791fe231a850c2990d55427e3188863126623a284ec47d0d51426e00b800ca1331f843ee83d5078e1d1c3a485470629425e0878d20a12b067c08b509391d618c2848c93110ad423e3f087df07aa0f3c846c2f30e292036498880c8fdb246c3f6508b809203fa844c0f7003a03625d6c727175931063928c40a10f1fb400250859262224a841c7e10fba150c3a347f38c6223b43f8c7f30fe20012840c025001941fe002907d90ae24c43f2507b833e024a83cc01d001941de20787eb91421fac3f4c7e9000941d6474907392662282838c93310c541be3f187dd05661b22116c2010459133e1f184cea0db12cc16686690dad) (ReplayFast.packedGroup 6 0x465e08d8be5862a081a3ffc7dd0fc6473453887e10c4a188430d83d5079e12c410c847f08aa193c344863d0c82060e17e851b1796043c62240d18fba1f8c513800b000e1f8462d91cd14e20cc42b581f30fa61894310818317ca12c425584b5043230f4614874f01a22e1c01a815718f220f400f80210ffe3404496847f23b2465c22a40d1800e1f8c3ee800b0e9e013c60d91d50cf2034436441838fba1f843f18c5b239a29c4198856b03e61f4c1ec83d505820b2c1638bab170e2e4c118818302ae31e441e801f00461ffc680892d052e476413791978e3e198c3ae4be58fba1f8c51380070fc2316c8e68a71066215ac03b87df18ba188430d83d907aa477c0198037006a30a45c38c1b0cc6478413681831726029c8cb86ef0de22f9462251978fbe1f743f18c5d06de080c3f08c5b239a29c4198856b00ee1f4c3af89250ff221c4143418380660f541ec87dd0fc600d45c391e104da080c01b8c291836198c3f08c5b066215ac3ef8c5d0fa6060c8a68bcb0de6465c17651e18fc61f7430983db078e009c015823119a607ac5d580b71681060e3ef87dd0fc6317430d83db07aa0f3c1b8836b06ca2b8c5e58c15037a45340c1802704622d0466980b71755477e0f9815701ea477641c89291039476e312862107b20f5413a845d233d47663f187dd0c42184c1ea83c70aae0c748ebcc4f023e081a20ac7e30fba18941ed83d9082e008c20a8c3d01fe30a45138037017231d28eac7dd0fc618941ec83db01fe289c31084b5096230a410c847f08ad47368b691cb239a474e3f187dd0fc2316c096812b23a3313c103874b0e4a36ca8e6d1cd0019473e4a5887ea39b18841ed83d5001e058a8e5c3db07aa18840af51c98a52313a8e3c3310eb6055c8e2c92d1b87238c41e4dbd8856370c2938dbca38732642168dc0a35719a48d551af871e0ef28d0c371036d2aee3798abaa3030cac3af4db9a34246046dc84311b7d2dd63f187dd16ea19948d74b758fc61f745ba8c28a25f0f641ea912ea0eb199c83a51c18fc61f7c31d86aaa37f18941ed83d9019a03f28dec60b237720e449488dc8ffb1ff440f412f8c42184c1ed83d5078e04bc880801d03d546e60ab918b036d24664998918a36f1f843ee865d0e9146d63258714a3671f843ee83d5078e0c5418b86e10cba153c3a351a1a30210d48d051b18202289a8d7c66b170d46b6325822096eb199c5ba51ab807232528d4c7df0fba1f8462f87e318ba1894310845f185a199401b8c94a34f1c9462751a58fc21f7c3ee8c5f0e4a3142214c7df0fba184c1e383db03d62d143f08c5f0fa61894310845519ea36fc6e78d43185a074c214860b0ebe449c46e51a38196033436651a1885a373a8cfc7e30fc21a3c3ee8c5b14e22e1c614866b007632528cec7e30fc2189431083d907aa09b422b86550d0d466e31b908ca3331c946a450978de6425a8cbc75f10fa24fc492519587aa0f3c179519388a210028c8c3ef219208328c7c7e30fc219541308688900320044115115803e0c5283ac035192930ce83a863098631f843ef86210c361c5438b86e50a2530be01280fe9837189431083d907aa013c88a4bbb8c4a0f6c1ec8061020127463278688939f24ac3af48e78c821f8c3f0865504b21a2242fc8e70c610f9e2ae875e843346345dd82e10fbe1f8c35782830fba273c4e887e1186630d461886250c42186c10c86f1185e463c8a986330c6a18ec322851110be1d543328c1b08aa420c6e183e71afd217e6bc885f1b7d463e3ef87e305321aba10ccbbb0fbe1f8c35787dd139e27443f08c331862463c10c86a897771f7c3f186af0fba273c4e887e1186630d46188bbb231a1bcc14c918f8fbe1f8c35782831afa454c31d86451bc23704332866707d64324105518d8fc61f7c32186a8a317212449f8836a3131ff4483518787aa0f3c8c2c6ef05f9460e3f187e10d12018c34346918fc61f846f08d7d04d21a3e34886330d1d46066478c8b085632528bfc75f087224ac48488ae8e3b19946d547178e3a18d438b4aaf821e0434557517d915a24a4482516987b20f541378275002241e286bc43907ca146a858c80110dd376e134821e97ef1f843ef83d5079e192438e840500320bca5f9c10300192fb6372863897cb0fc428d4bdd85660902530d085113d0bd616784b701e9081e3ee87e117ee1f7c5fc86210c360bd410386450c76190c6f086f10a362f92103c7dd0fc22fdc3f187df0c42186c354820714c2158c2b38be517ba0fc42894bb3859e2d8625b86d895770dac3dd4a61840e1f8c3ef86a90d561f7430d83db079e2ecc5308abb01420702530c2f50fba1f845fb87e317e61f7c5fc87d30c420f6c1ea85bd06e21eec50b893d076e0cbc19887f916c2298448181630db2018c2598bdc97671f743f08bf70fbe2fe4310861b0dde1bc48584a1786e216f43af87bb139324944e3c93f1279081e3f187df0d521aac17a87dd0fc22fdc5f98bf90fa6186c1ed83cf040e2d8419782cd138e27243af8925124e1fe43fd893d120a1b6430184b70f76285c1b8809922d127263ee87e117ee18841ed83d50aba158c2b3856b17da2f945ee8a6109b2058c8b680590019271e3ef87dd0fc22fdc5fc83d5079e1bbc3798bb321420bf242fc85f07dd0f9e1f3885f913a42bc10742078fc61f7c354846b0d56)) (q (ReplayFast.packedGroup 6 0xa2e31283db07b2033c07f413d8fba1f8c8e68a7107b20f541e78015001e005c145813d04ee18f41798c3085171f7c3ee87e318ba1f8462d86210c360f541e7828a827b005c00791cd0fc61f843128621233e457c22b86530c7a1a2209dc0d1239a1f8c3ee87df18ba1f8462d83d907aa0f3c1e3813d07ea0c6409d800d002a003c00b82f317961bcc6d78c310c7a457c13b919e87eb060c06887dd0fc6473453887df18ba1f8462d86250c420f541e7865f07ea003484d8015001e0bcc5e586f30ffe1ba484184571852467c6dc919d0c7a21c68e18dd28fff1f843ef86210c360a1c289871687eb1f743f183c70c260f6c09e81830626079c0b2871f0fc2316c8e68a71066215ac0f980770fbe31743e98181020e2b8c14385bd06e21bbc0da91750eb504f60c187dd0fc6473453887e1027a197c3a486e10dd20a1e3ef87dd0fc631743f08c5b0c42186c1ea83cf05ee1454143413d827a081a183cae30b7a042c8d0918b02a504f609e8d10846b22241de413d8fc61f74068813d001a0f3c1ea801505e62f2c8e68a710fbe042c571809b013a1aba09ec7dd0fc21f8c62d86210c260f6c1e382350e4a313c09e8555020e079a11ac7dd0fc6473453886210c2608d408181071a9215545f242358c260f6c1e3823503cd060630d83db079e06040de42358232060c11287dd0fc21f8c62d91cd14e20cc42b587df18ba1f4c30d83db079e0f1c11a81bd0dde2b8c3ad85bd06e2248c49288030ff221fc49e83070f6e0e1c3bb824f86b630520c1c0d10fc61f743f08c5b0ffe060c006824f168204ec09e91d0849f1f7c3ee87e318ba0f3c0c187ff01a20034081861b07b606f45718371239a29c411a86ef02321f8462d83310ad607cc3e983d907aa0f1c1fa87f9106e221c49281550ebe1d6c01986630e3e09d418b8b87040e093c8d743f58fbe1f743f18c5d079e060c3ff80d1001a040c30d83db037a2b8c1b885bd239a29c411a86ef020a07cc03b87d30c26212449e81b50f6e05ac3bb85a918a908d63ef87dd0fc631743f08c5b0c42186c1ed83d5079e041408182f70a2a06f45e58c45155e1bcc69041838ffe03443ee87e3239a29c41ea83cf0306003411a83f505ee1f8c3f087df0fba188430983d5078e192c63e83150e26081c08f8c4f09b2154c8db855487eb1f8c3f087df0fba2f2c1fa864b18fa1c521fac7df0fba1f8c62e87e122f2316a11ac7dd0fc61f7c62e87e118b646545e586f31b5e47340c187dd0fc629c411a80d10ffe00348ca83f50fc2316c3ef86210c360f6c1ec83d5079e0f1c38b8c7d0e2a18cc31e864904de144c03284dd020e136484c80f70f4a06f41ad8c4f062a336c5ea8cfc87eb1f7c3ee87e318ba1f8462d8bcb0de629c4312862107b20f541368b87233e21c438b8c7d0e2a18f41fa845e98fb1f8c3ee86210c260f541e386e10dca0c742aa91d697cb047c62748719b2e35f41238c988fff1f743f191cd14e21f7c62e87e118b61894310861b07b20f541e78015001e005c136919f22be115c32986890c7a0a2e28d82fd050f311484b8bca846b060c3ee87e3239a29c430983db07aa0f1c05781eb232e2d020c1c7dd0fc6473453887e118b608d40c1828b002a0a5c1438871127e1ffa11ac3c7046a1f8c3ee861307b607ac5a087e118b6473453883310ad607cc3e9803302aa20dc41c87f90ff621c4444828717ca34c41de829f18f9468e31f86869a631f7c3ee87e318ba0f541e7836b05e62f2a5f2c3d5078e0e3c5f24c7d8fba1f8c5c983d907aa0b145c391c104dd1ffe49287fe851731f469887e30fba0f641ea8d4304ea0a2a3ffc3310ad61f4c1ea83cf0cc619043af82230dde0bda145c24b170d0a1e3ee87e300ee1f7c62e8203052e2e4c1b7828a846b0ae43ee87e3175608d405787dd0fc21f8c62d91cd14e20cc42b581f300ee00cc07b8155144e20e416087fb103a03ba11ac183052e09f20c1cc7d1a621f8c3ee83d907aa09b46968247170d03463ee87e3239a29c406891a30fba1f843f18c5b0c4a184c1ed83d907aa0f1c07f801f0042012402381eb16ea1a3c5a091971a8503463ee87e3239a29c43f086210c360f541e780d10ffe08d4027828704d2193c343863d0c7e060a143c7dd0fc6289c3ff8235009e30a425a802100660f641ea826f04061f743f191cd14e207cc03b87df18ba0a5c5c9836f058e0a1c07a8871127e206a66bc7e317dd08d63ff87e307b20f5466b913704ea08c411a8beea26f1f8c3f087dd07b20f5432786870c8244dc3644cd78fba1f8c8e68a71144e1ffc20a86210c4a115c60d8679000e0f641ea8bef08fe08c4053829704d921ae3f187dd0d8d105600580070fc61f743f0861307b60f641ea83c7005a00a401781eb04ea09b45a086530c8210543438c4f0e9e047461e80b919ad1ffe3ee87e3144e002c00391cd14e207cc03b8b87006a0b2c3ff919f04a21fec40e80f501de12ac0578c3d0e9e4752128c2cb006a1f743f087e318b60cc42b581f30fa61894310883910d6249c0aa811923c2117433182510eba089438f91d8a3c3002c00387e30fba184c1ed83c70e9e00a461e8c7503d602e45a047ff8fba1f8c5138b8705964734538803501a2001c3f08c5b066215ac0f980770c260f6c1ea83c7003a007c011802100de07ac5a087ff01ea20743fd883902aa) (ReplayFast.packedGroup 6 0x276c3f08c5b0fa618941ed83d901fa289c25580050c16123c3fa855d0ace4342072c7df0fba1f8c09940e38fbe1f743f18c5d06e216f43f08c5b0fa60f541e780e30ff224f40728abb0f7646145e5413398ba0dc42de87e118b61f4c55d87bb230e2f2a094d0c10a25039607280110fba1f8c09481331796042c538916d001a0f6c1ea862123a6057a094c20301c61fe443e87df0fba1f8c62e83710fc2316c0948bcb0267075c37790a482531bcc19582ec81cb038c3fc87dd0fc6075c3778129027e03443ee87e30c4a0f641ed8101144e1f7c62e85bd03e2038c3fc884903ae1bbc09491a1010e086409b8c450c42039488341298fc61f7409b8c450c4a0f641ed80d10202289c45b87df18ba16f4310861b026604a428d41d78fc61f7407187f9127a1f7c62e83710b7a1f4c3dd41d5806a2e1a099c7dd0fc60f6c1ea862102c629c40858bcb0c4a0f640688101144e30a48cf8133042202145c9413f985204f63ee87e30c4a0f641ed80d10202289c31083d502c631e401b8a70826f1f743f1893d0fbe31741b885bd0fc2316c3e986f10f7504b63f187dd0c420f6c1ea810d025904ce3ee87e30c4a0f641ed80d10202289c31083d518e200dc096c16314e103963ee87e30c4a0f641ed80d10202289c07187f9116e1f7c62e85bd01ca04a61f283f10432021c258846e81cb190447387dd0fc618941ec83db01a2040451380e30ff224f43ef8c5d0b7a1f8462d87d30c42115c329868901ca02145c9821115762f2a072c6210c360f6c1ea8ca7005a058c289851b020a15148d9814681c71f7c3ee87e318ba0dc40f880d10fc2316c3e986250c42186c1ed83d9106e24940718bcb01ca29c42b5833102aa054c019810d020231145138035006e2e1c614812d040608445c980850266117c094851a82670b1c1f283f1043212c488e412d8fa60f641ea83cf05fa09dc094c6ef0cc61d7a072c62107b60f540af892501a21f743f087e318b61f4c31283db07b204b4627855d0252289c08081d700ba017c5c3868f065e331c68f875d033e0392094c7dd0fc21f8c62d812d189e04cc1978129170d04ce3ee87e301c62f2c0968c4f0fba1f8c3e989250fc2316c2ae862107b60f541e781630266004409f82fd0dde1d7a099d16d07aa1f743f087e318b615743e983cf001a0afc17b86ef0eb504a61ed83d50c42058c8b687dd0fc21f8c62d855d11b61f7c62e85bd03e21f4c0318057185212d430585df168204a4006412d8fba1f8c44387df18ba0dc40f887e118b61f4c099812d027204dc5a08207064e0e3c1de87dd0fc6214c0f880d10fc2316c312862107b60f641ea8163027a0dac513805d01fa075c34780af1a3e331c0cf81d486d71f8c3ee82cb170e0c1e02b800c827b1f8c3ee805f00c6289c1658b8681c7221c42988370fbe1f743f18c5d06e207c406887e118b61f4c31283db07b20cac09d8a71027a17f42ae8567189e30a48e5813302722d04103838f077a077405780fd144e0c1c3f187dd0c420f541d882cb01c62e1c0ee8063168204cc88043078fba1f8c3f08c5b027a159c614855d189e17f441b813b14e20cac44388530fbe31741b881f101a21f4c653813302722d04103838f077a077416580e7170e018c63841d780ba017c5ba40e591b6214c3ef87dd0fc631742de81f101a21f8462d87d30c4a0f6c1ec8725040e04c45a085df0c16075c05780e501fa289a15fc7dd0fc21f8c15f8c5a827b1f743f087e318b60cac3ef8c5d0de61f4c492875b0ebe20dc09d8a710c420f6c1ea816302be04fc09e82bf825a04ac6278725040d04fe02c805716e904f68b6800c82770cac0f8856b0216054a068c7df0fba1f8c62e87e118b601dc8e68a7103e615ac198813f17960afc18382bf027a1f743f1813b168203448e68a7103e6186c1ed83cf037a05948a3836b001a305449d81870716200c62a88510bb207621b5c7df0fba1f8c62e87e118b604fc5e586f306d604f406887d3228e003460a818718aa16bc3c187b6857f1f7c3ee87e318ba1f8462d813f17961bcc09e813b168203448e68a71066215ac03b87d307aa0f1c08c811d0236313c10383190e3e1d043ad89250ff221244448ae3057e003408382870ffe192438a488983e616f408591a0857f186c1ed83cf03790a2e6928d20827f04fc09e83d5079e4294179864b052e087a0c1c1f3237104fe09e87dd0fc604ec5a0818301a2473453886250c360f6c1ec83d5079e0bcc17b820311ce192c12b82110dde2e4c09f828b040e046c15f824110fe2abc4448141020606f405182b101fd2abe3f087dd225922263ee87e10fc6316c31086131a9215548d3487f8fc21f7c28586e50e250afe3ee87e302762d048e68a71040e046c0c180d10fc2316c3ef86210c2618dc330865f0e26142c2a88c4f02924662145c7df0fba1f8c62e836f02762d040c187e118b64734538833103e601dc3e9822f17560e4c15f9122827f1f7c3ee87e318ba2e4c1b7813d02762d040c180d10fc2316c8e68a71066215ac0f987d30c4a18841ea83c708be30a46dc8661083e1084145822f17560e4c15f83bd11121fec493875b0e3e0c6409f800c85171f7c3ee87e318ba0dbc09d8b41030603443f08c5b239a29c4198856b03e61f4c103824102360e3c1458a27058e00dc41cc3bd02aa22241fac9291071))) (q (q (ReplayFast.packedGroup 6 0x2514176c8e3109d04be3f187e105d904b60968299025d0bb63298688857f047c6a4412f879e190c3f087df0c42184c1ea918d025e198431c86e50dc20bcc38b82bf186104be3f087df0c42184c1ea83cf23660bcc09787170e2a30c431b86e5057f0fc41fc8421001a040c2aa412d879e0f1c096835b03af1b8c0eb42878fc61f7c35742518c9218e2127c6430c7104b630d83cf07b606fc3ee812d049e3554099c13315c22b340ba8a92849f0f6c09e91488433126c234413382662c9c0b58c1083af190c87f412d831a118409641b3998e35840cf8d1e831b126c232413d893a11a209bc7e30fbe190c355413382de05a459f412f8dc246da096c7e30fba038e32c86c681a31f8c3ee861b07b60f3c06880e303822b8a072d12f0cfa454a071c0e302321f7c3ee87e318ba0dc42de87e118b618841ed83d501ca05940978033025a3114128856303e20cc40868157231606ca096c12f01ca1f8c3ee812d18aa168c07186210c3604cc28981190fc61f74310861307b60f541e38013001a007401181eb0aa62d04627811d04a104ce2d185a702321f8c3ee86210c360f6c1ea83c7031a057c2898515168204cc538412f81ca1f8c3ee812d18aa168c2d3816501c60464310861b07b20f541e783c7221e29c409b8c45025e06341438513168204ce324811b023a081c627831903aa04ca097c7e30fba03940b28137188a0f641e383cf07aa038c08c910f025a31542d187e10c42186c09786350c6e04f48cf81d70d0e003413b80190a2504f63f187dd01ca059409b8c450c4a0f641ed80d10202289c0968c550b462774212813d18e2324410c808709a6003446183f70fce322c44983e8827b1f8c3ee80e502ca04dc622812f0fc2316c1ec83c7079e0f540718119221e29c4198856b0c4a0f6c0688101144e04b462a85a30b4e1f7c62e83710b7a07c43e9814f006a06cc5c388490ff2249409e86630ebe1d74377871f0dd904f6312862108be306c1fb800c826f1f743f087e318b60f641e383cf07aa038c08c910f14e20cc42b5862507b603440808a270fbe31741b885bd03e21f4c31086f1021a04dc0d987f9109620dc49287fb02ae1d7c46780370cc6141461483e508bd04be3ee87e307b20f1c1e783d501c604648878a710c4a0f6c0688101144e03940968c550b461884309813d001a075c10c8035170e306c20a86790aa604bc627811d168108663ee87e30c4a0f641ed80d10202289c07181190c4231c48f08087227e08620ebc7dd0fc60f641e383cf07aa04648878a710c4a0f6c0688101144e18843098c29233e00dc20a8c910aa64724647413d89de1f743f183d9078e0f3c1ea80e30232443c538862507b603440808a2701ca04b462a85a313ba075c614803718e2324404384d30432230c09e87e71916224c1f741d78c42186c1fb8512825b1f8c3ee812d0ba6313c07181190c42184c2ea8c3d078e0f6c2ec8b4103d612742a980e501a6155c3748583020e13ac30d827d08ce1a9414c847d211e146a097c61302320f1c1ed81eb0fc61f843ee8621025e00a40138a710aa61d1c8ec412d81ca05940eb80e3023203443f187dd0c420f6c1ea815f194604b453841d781c604643f187dd0c420f6c1ea83cf02be29c40858bcb05e60bdc32590a083ab0f541e383150cbe0c62072c0e302321f8c3ef87dd0c260f6c1ea83c703ce2d040728c5502d60afc538811b040e07546b491350f4907563ef87dd0fc631741e783c70eee1e0c127412d8fba1f843f18c5b066215ac3ef8c5d06e216f40f880d10fa618941ed83d9036621243fc883711b6055c305803301d646c2072c0e302321f743f1862107b60f5412887dd0fc603940eb8c45021a3412072c1d5025a039215fc0e30232472a128c15f14e10396072800c83af1f743f183c70c26038c08c83db03ce2d043ef8c5d0fc2316c3e986210c3615ac198811d0236313c10384d70aaa16a438f87450e821ddc31c81d70dde1bcc2888bcb0c9a46520ebc3710b7a1edc4e4875a83ab1f743f183c70c26038c08c83db03ce2d040b48c15079e0d6c2d08108825b1f743f183c70c26038c08c83db03ce2d040e381f10fbe31743f08c5b0fa618841ea81d503ae3114378856302be04b45388033023604348e382070e3e0c620ebc7dd0fc60f1c309811907b6079c5a087e10fbe188430d83d5079e057c538811d189e135c2d485130aaa145437383fb2119075607181190fc61f74310861b07b60f54008801902be29c408e8c4f025a311409fc4d70a2504b63ee87e10fc6316c1ed83d501c60464310815f14e20cc431283d901a2040451387df18ba0dc40f887d3026e04b43fc8ca318f2221c07483bc827b1f8c3ee801307e60fe46148c45025a04f2072c7dd0fc60f1c30980e302320f6c0f38b41038a03441ec83d5079e04fc072821908ca46fc5138087193e0074013910f18e209b40ea8a7081cb1f8c3ee846101ca30f209fc0e3038a034409f8c9f033e334a09fc1190fc61f741ec83d5079e0f1c00e8029004e443c53891db023a046c8ec8641189e081c32881338e8218e2072c7dd0fc60f1c30980e302320f6c0f38b4102ce07240e280d10c4a0f641ea83cf01ca24ec49e894110061fe43fd88bf11b604cc00e80270202443c1368a2714e22e1c128919e82671f7c3ee87e318ba16f40f880d113ba) (ReplayFast.packedGroup 6 0x75631086130aa61f843ee81d5035704e4370874682731f7c3ee83d5078e214a098c7df0fc20f5404a86430fc61a3c34386370caa1c548a691c0812b1f7c3ee87e118be03441ed86210c360f541e78131037a070409c81ab02c629cc15f8c2d0cca347c64a8037029e28a46a1809517e50afe3ef87dd0fc2317c1ed83d50c4206ac0b18a730ad60cc409c83cf0c3604c40e08077037a190c37780d10fa6189422f915f07ca04dc0068181030e040c5a28c570bbe1c7c370875b0e2624941f8893f186a22dc25785ad08dd06ae09c83cf0c360f6c09881c1037a059432186ef0fbe1f743f08c5f01a21f4c310861307aa00cc007800d228e041c0c08187020630645a28c5702be177c1c581ef0bb229cc38f86e1066215ac3ad87131246144c4a583e510a221fc0ec8c2d023a1104449413987b61f7c3ee87e118be034430983d5078e45b453981390042007c00e81eb168a06ac61686651a86046c18a8bf8835704e400f80230fbe1f743f08c5f01a21894310861308aa013c09b8b8d0aa6199c15f41398fba1f7c8b68a730fc2317c06883db0c4a18841ec8307185a306c22e8b8d005241d407f8a2882631f7c3ee87e118be03441ed862507b204c48b68a7302720c1c0d58c2d0202306c5148327a0ea2e3209cc7df0fba1f8462f813122da29cc198800b15ce1bbc06887d307b6184c1e380330046007c00e81eb168a0c9c616866510fe347c6a18cf507ca043408e81c50272311c6288d6109ae0652193c6250c4214b422a41ab8fba1f7c098916d14e6001c1ed86250c420f640d58307185a117423f802901fe0292183c7dd0fbe45b453981ab07ca1f8462f83310dde03443e983db0c4a0f64332887f1a3e00dc0a78a29185e350a0d5c7df0fba0f6c312862107b2117c8d48c2d145236e401480fe82631f743ef887d179e1f8462f80d107b6189431083d907aa04c40d5816308be29cc61686651a3e04e464a803b029e2e346a18277020a085c00641ab82621f743ef887d179e1f8462f80d10c4a18840d586650cce30b45c6845500b6018409683d5079e45dc05141ab8fbe1f743f08c5f060e15ac198803302622b9c0f886ef0fa60f6c30983c71a3e04e43af810d125a311c471883d02aa04640d5800f001a041c26e81e71ac2315c0b58b4483570c9c3ef87dd0fc2317c183856b066200cc57381f10dde1f4c3af892d11c620f40aa8119026204e46df8d1f10fa2f3c312862107aa0f3c09681b3198e11546e78107035630b4213842922d2095c17943278fbe1f743f08c5f0dde0c1c198856b0fa61d7c495890910da00cc43e8bcf01a20f541e78b8d059a094c10182f2860f00cc09887df0fba2b9c0f886ef0fc2317c06887d307b6189431083d514e6057c183845500be018c0968a29171a01dc16784b70cce0cbc07a8139104215144718c51125a0f9a183c3db07aa18843ee87df14e6057c09886ef0fc2317c06887d3185a12cc3328567027204141838b8d059a0cbc3af89271252241436c43078fba1f7c1838a7282731f7c3ee86210c36144c4248c4682631f743ef887d179e2b9c0f886ef0fc2317c06887d307b618841ea83e5026e221c61684b30cca159c68f8dd9117e00cc43f8439075e0edc193832f066222ac45888ad17f22e34539894b11c624a402e815f10a224b440e8a29023204e4098875701ea31445a2819f0a46076245fc0d10fbe1f743f08c5f0cca0f6c312862107b20f540b18c9514e600ec01b8b8d145209dc8978101042e11fc055488787ca1f743ef887d179e2b9c37787e118be03443e983db0c4a18841ea852d02c61174539812d066215ac03b801708fe30d405584af0b7644bc5c686670ebe249449f88b708dd14b63ef87dd0fc2317c2968759865e0cc45c6806314e514b62208033026e1bbc3ef87dd0fc2317c06887d30c42184c3ac8a730ad622fc3338b8d00c228a416784b7119e1d6c38f855118a214b461a83f1188e043468d88871a3114b60f885bb010e03d4411881f11222424472883b0c1614b40aa48cf81a212dc16787df0fba1f8462f856b03e2249c496892911c6207441e80f502ae021c0868c3507e2311a45fc7df0fba1f8462f875914e615ac2208033026e07c437780d10fa618843098d1f1bb21d7c0868927125a311c49488e307e2237441e8c3502aa12bc2dd811921ee224e2a98c508eb31104019813703e2190c37787df0fba1f8462f80d10fa6017c0318a29171a0b3c25b86671bb2373c4438de30eb21b84493871312520fc440e8c35010e03d2443c7df0fba1884309871f0a4e1544628487d8fbe1f7457386430dde1f8462f80d10fa60f6c31083d505c20cac618871707ca21f45398163006621fc61683f1231921fe25986650ace45fa43ec10b1a21214e18c8802909f0a0c05548499a3e36fc27a8dd8857f373c6ec8d430a5231420eac7e10fbe1f7431086130aa607545fc874b057d200e15f8bf88fff1b8431e87fb8ca218e23fcc6790c711f9e06887df0fba189431083d907aa09dc22e8b8d0e8b46ac61645df8fbe1f743f08c5f0c42184c1ea83c70aaa0c6462882070e4a04846a4436b8b7a46841b587ba8abb15140a144d38fc21f7c1ea83cf001a0fe400c82f30e2d10560098441080104de324887e825b04b409b42bf8fbe1f748d282bf18a10fee0f983310ad6054c8e2875e86d7)) (q (ReplayFast.packedGroup 6 0x22c4471890b0dae41b41678b8d00ba28a2094c0530fbe1f74310861b07ca140409840598fba1f7c0248a730fc2317c616856701a212cc02987e30fa60f541e7868f04d2017417e8a29179e0b3c195864f0dae1a1c483863f1212273c026c0530fbe1f743f08c5f0c42186c1ea83cf05fa146c5e786f5188d01263ef87dd0fc2317c3e98331185a159c0198049023207cc0aa883d11c60344259890b0da501263ef87dd185a00cc02983db0c260f1c0f58b45239629cc0268de119ea01246a1404d8fba1f7c8e58a73185a00cc3f187e10d1e09a402c87df0fba1f8462f833100a603443e986210c360f541e782fd179e013443f8d2107ca043c09840598fba1f7c8e58a730c260f1c1ed81eb168a30b401980530d2234b40248cde809b1f7c3ee8613078e0f6c0f58b4505d63404669804983a606aa022c0530fbe1f743f08c5f01a21f4c1ed86210c260f1c0268c2d096619942b380590066008c00f81eb168a01246f08cf51b9e350c0e981ab14e601140258a29171a0b3c19786d7120e242449581290eb906ae0f787df0fba1f8462f856701a2199425980530fa6188430d86130662047462885570e3e1d74493892b125a24a448488e311ba22bc41e860b0872055c27f83e50263146c62340498fbe1f7430983c707b6016400f81eb168a07bc011803301a21f8462f804d185a199425987e30fa601243478a2900960b3c53986d70fbe1f743f08c5f0662159c068866509661f4c3108613120e242c48488e3125620ec458875d02aa10dc094c71f0a5e015a02cc0d10fbe1f743f08c5f009a30b433283db0c4a18841ec83d501fe28a4094802d02c229cc01b8059192904a6094804d00b104a63ee87df0c4a0f641ed80ff145203443f08c5f009a30b4332800719ea32543f38db901c21934200847f198d01663f187e1226e1a3a026c7e30fbe1f74312862100aa28a4094848d0826013422e864f02622fba026c129082603443ee87df00aa28a425b82cf03ea1f8462f87d307b6188430983c70066007c027804d03d62e345398b450cce0cbc2b586d7120e2424495883b0eba055438f805882630a8c02a87e30fc2189431083d907aa117422b863f0d1208c41368131035607548678c8501c232c20eacc8f01c232fa0d5c007052e11fc053413199de433c67141298fba1f7c3f186250c42310c0948131005a117409bc64f0d8d04c63ef87dd188604a402a8a2907b6188430983d5078e05840f58a73168a02e463a8035171a306c33c886a8253034425487dd0fbe015451482cf03ea1f8462f87d307b6184c1e38033003e013c0f58b8d168a199c05c86d701e6032e485809591c6208202ac3db0c4a0f6484540538fbe1f743f08c5f01a21f4c37780950cc6014c8b68a73066215ac3af89271252241402a812900931f8c3f083db0c4a0f6407f8049008e1a3a02ac05500ee1f7c3ee87e118be1bbc029916d14e60cc404a86630fa615ac3af89271252241440e81f301a202bc0728a29019603345d78c43058612a436b40e5859e12dc078405581a21f743ef805300aa28a416787d30fc2317c37780e4825b07ac0e98b4481cb45b45398331012a198c2b5875f124e24a44828b6080ab0f6c31283d90202007407e4053812a198c32186ef0fbe1f743f08c5f0fc61f4c1ed86210c36184c1ea83cf078e0394019918f00aa111c09681c115ce07c40298a73066215ac3af8927125a24a44718905107a055408c813117761a243288557063a200a098c66301a21f7c3ee87d302532ecc51440538fbe186c1ed809501ca015422880530c861f8431083d5025104b604a80e500aa114402986430fbe1f743f083db0c42186c1ea812d14e604a60af91830c6e04a4389412d80ee039401980950cc61bbc3ef87dd0fc2317c06887d303e60cc42b5875f124e24a440e812d05ea28a2096c7df0fba1f8462f856b0662039401981f30dde025433187d30ebe24b4471883d02aa046402a84470c861f8c1ed86210c260f1c07b806103d61a245a2865100b3047402bc55718a101561e783d5012a03943f187e10d1e09a432187df23361a1a029c0e5012a198c37787df0fba1f8462f80d10fc61f4c02a8c2d0d1e159c02b805314e628a4198812c80ab1f7c3ee80950cc61bbc3f08c5f01a21f4c02c805514e628a4198856b025b1d7c4938929120a2eca072c0950cc6190c37787df0fba1f8462f87d307b6189431083d5079e058c5398131026e04641fd80e51862115c096813b002a0bca09dc7dd0fbe29cc1ed86210c360f3c5f981bd15ce04340948c4681cb1f7c3ee87e118be0f6c1ea862102c629cc2b583310dde025433187d30ebe24b4471883d03e604dc08c81550262249449f88b70c4a186c1ec83cf07ca06ac0ea83f1186a0c1c0e0810115ce28a409d8035179e2e340728286860f034425787df0fba0f6c30d83cf00ee2fcc0de8ae70b7611ba0eac7df0fba04c40d587d30dde025433183db07aa18840b18a730fc2317c09b811907f6190c30d83cf188e10140868ae7037a040c26941ab87e60fdc5fb4137826202543218137087e04bc32981ab0c8630c404a86210c260f541e783c705e6096418a8aaf17da15520d5c095026e194c3ee87df07b60f54310816314e61f840d5413782621f7c3ee83db07aa18840b18a730c4a115c09b81d4857f1f843ee86510e8d) (q (ReplayFast.packedGroup 6 0x1f7c3ee87e118be0344310861b07b20f541e782fd00ba2f3c3338b8d04ee11040318d110a3629cc056c10f188d027602287df0fba1f8462f80d1185a199404e80ad00bb014c6f08d790fbe1f741ea83cf00b902b606887df0fba30b425987e118be159c02484070cca10dc45888e3125a011402987e30fa60f541e786530d0e18fc17e804d23022f3a04ec7df0fba30b41ed862507b200cc07f8a2901c20272034c64721410116101804900a61f7c3ee87e118be03441ed862507b20f541e78045145203fc07e801100d230b43328691050e1934200809901370bdc111406980a61f7c3ee87e118be0344220844700c20a1c5c686671bc1011602480530fbe1f743f08c5f01a20f6c310861b079e026c00880ad03822b9c0228441088e146c1438c471bc2348466581110cce02145e78b8d04222e52022c7df0fba0f3c30d83db0136004405681c115ce034406f80450fc2317c31083d5185a019c034866502be09a45f981b2815b00cc06884b7059e07d402484070fbe1f743f08c5f00ee03d4411881f1122242447288b3107602b461686650ace10da056c0330092011402987df0fba1f8462f80d10fa60f6c310861b0c260f1c22084470a36311c2b180ad050e33e46f08dc10cce13f45c6860b00c629cc09d8331025a0552143c7df0fba1f8462f80530c42186c28d8c4702530f541e781ac815b348468a828b09e619740948d1a8137012402987df0fba1f8462f86210c360f541e7809b00ee005404e8c2d015a3484097843f0a3608c662381ad8dea0752097c0531a421f7c3ee87e118be188430d83d5079e0a2c32e82f7179e1bd4623851502531ba484140ad8fbe1f7403b809d185a0f6c1ea862102c629cc06f8049008a014c3f08c5f01a2186c0d58ae7021a311c28d843f015a0c9a04ec7dd0fbe0f6c1ea862102c629cc02987e118be034401b81ad193204a463c409b8fba1f7c1ed83d50c42058c53982030092014c068861b079e070404e8ae7021a042c6238bcf0a36193404d8085010e2e5461a821107e22e34097874481370f943ef87dd0fc2317c06883d5078e31c40d68035185a2e341f88cad050d012602987df0fba0f6c31286210c360f641ea83cf009203fc514809b02c607045398ae7013a042c0eac2f7179d02766518c7901c2334a04dc049008a1f7c3ee83db0c260f1c04d8b4503d607a404e8bf2826311fc052409b8fbe1f7404d8ae700ee18941ec83db009203fc51487e118be034431083d502c629cc04e813107ca06b4616845d0c7e075401a8b8d0cf202b46698d19016e02e4867906f1a19075602487dd0fbe18941ec83db01fe28a404d8ae70262188406887e118be01dc1ea816314e60f940d68c2d08ba18fc04e87e318ea31e405b80b9015a2ebc62186c30d1106b62b584b7059e07d4332803701ea10e44118891116504c63ee87df07b60f54310816314e6014c312861b08ae146c6168c47006e043463c409d80a61f7c3ee86250c42005c00a8457009a21c4616409b808a1f7c3ee81ad001a027404d8131172906b63ef87dd035a30b431283d907b6012407f8a29008a002402987df0fba0f6c310861b0c260f541e78163037a29cc5f98107030e00dc28a855318ae324462384cd18a106b602280490c42189422b8017035611743ee87df07b20f6c07f8a290c36184c1ea83cf078e058c63c81bd14e600d45f98b8d03d6340433c8cd7168a046c8948bf88357014c3ef87dd07b6188430d83d5079e058c0de8a73001a041c89e82f700bf311c0878bce809301143ef87dd0fc2317c06883db0c4a188430d8613079e0f1c01980490cc619943338c2d171a016422a806300c2016c5398a2903e60cc42b584b700be03d48ef88211046207c471889112122234472883b02aa04640f58b45023a31442a981ab015a455c0de40ad80a61f7c3ee83d5079e2b9c086810b188e2f3c1f882fd042202b20d5c7df0fba184c1e383db023207ac5a287d30c360f3c64f81c103a2074c57383bd035a182a02fc7dd0fbe03443f08c5f009219946168667171a0184514806314e6016401983db0c360f3c03b805f03560704573808502162e541088bce8357034425b87df0fba1f8462f8a730ad60cc40f987d302ae20f4471890b0da9017e03b80d10fba1f7c3f08c5f009219946168667171a018c5398d1100a61f7c3ee83db0c360f541e781c105fa015e573810b179d01263ef87dd0fc2317c02487590092016402b845100be1f743ef81d5120e242449587e118be1f4c0d58b8d00c609a4539856b009a1d7a0eac0d10fa61b5a0d5c2430fc61f84327863b0d1104c63ef87e305061aba04bc10d0b6e060a02fc03300a61f7c3ee87e118be03441ed86250c42186c1ec86050c0612dc2578a29186a03f4030805f0132025c03b8b8d14e62e54573832f06da060c086813080af012402c80d10fbe1f743e983db0c4a18841ec845500ae1b5c25b84af145230d423f80fc80af01240298de100b200cc3ef87dd0fc2317c1ea83cf120e2434484889110de015c5398063171a0cbc129820300bb347c17e82eb179d015e41d892b18ce373c3ef87dd0fc2317c3e986210c260cc42b5875d02aa1c7c297811900ad016606887df0fba0b341678b8d00c228a2024c03300a61f7c3ee87e118be03443e98c2d0966159c0248a7300b2378468f81290872) (ReplayFast.packedGroup 6 0x10be2ee839502ca18cc3e984a9044e1c9c6358dd71bbe1f346f3894912a2252c47188d910aa0764217819108c2063c64d8aee83231f840c8442f8fc21f7c3bd858516e62e24217914a8e3b18dc3ef87dd0f4a0d642c191671b221c746cd47ed879e0f1c1ad81030e1a1f9c109c3d907aa09bc13a821321451f9e31086130aa20fec6d5470d8c66189431090ad08a91b661528051015e184c1ed83c703d61334151827d07aa0c5c31085510fc61f8431283d90e1a2fa45f580fd052e09bc36c8daa8eb3062c2968b4f0cca2d223abc20107c21f8c3f08ba3174a103c33390cc832306443a2cb810cca2dc2348cd910a4e364a1fdc7e107f61a4238ed0bf1b251c3650980b7161d1b663338b5a88531df45c443fb8fc210a462683fa80a3196c02846d787c2102a348c4291846199c5b7468f841e18c48b788568c0b07fc8c840518cb201422efc2e10e29014685c80508a471f84291852d0315158e1f090d304590b0e1f090e1045901163ef87dd05860114604877b180d13fe0cf8ab487ef41c444a432b8f0a18c2161c7df0fba0fdc60240518cae01420edc48d08d106463f187e1184a314c3358b7e83171f8c3f084fe80a30f1c1ea831719ce1f8c3108613079e193c15c828106b6059402881030322062c0838557099a081c0ed82a5854a18146eb42a58bbe158a0edcb9917d22c3c5f38395058607bc2ec81db054a2154471887a80a30f1c1ea831722d20cac02884cd095236aa302cdcb0a5634ea2efc5270a5e34fa214c7e3085113362668d8a8acf03446d5432f81a21f8c3f0832f0efa2d8c609866b17f90cbe3f187e10fbe0cba2b1cddf0a523522214cb7b189a3082068c7e10fba03445ba84290cd230aa296c6670cd22e82291c7df0fba2d4c5a8877b169513fe5d48b4d0cd62e7a26fc63709b3168c276405183be0094028806089a70f8483b44a98fc61f842548bf117b2199c5ed44cd9b660c0c69a44a98fc61f845ae8b5f0cca2d62237d09f0455014600683db0c420f540a0805102c5116e5f48b5b0cce2faa22ccb7716f219945b544298fc21f745ba8b8a82c31f843ee816108521c8c3908b9888531f743f08161040e1c945d34427804a077c06e43fb8cca2df21fbcc490efa312a1f3c8ef0c610cbe62c8b850cd6309a195c6250c42115422e8327803a431a022c7890f060112183c63305eb005c20042bf840243a2064c0b901762bf2037c1c5019200143f6881680db01bc003806c850f07c4086832d02ad08c601b82c7010a477a0eac7010e1a18e20b0cb9b175a2e92025c04b02c1070626482df01fd06b622c861f08b506ae26085c10c51061e3ed86d683031f7c19f87090ee104ee0fc81c082730dc43dc412f8dce1fea096c0130c7e464a094c645080102b63228404813b15bc2f784bb0c51018601280d480bf07c41b68085036d01661758f4e80a7001486c817880930cc42b5860b2376054a022c7dd0fbe017c0308045015e1f7c3ee80d107b6186c1e780490066007407b800d145201640fa82cf096e03cc5738819037a451c0c081871296059460c8b4518ae21441c585d903b5012602983d5079e1f743ef86210092186c28d8c470fc2317c0d687dd0fbe0f6c1ea862102c629cc02980490c36146c6238061008a0f3c64c8d21021a053c5738d45037a00945f940618092003c00a80ac80bf45ac57380598092014c3ef87dd0c42186c1ea83cf0a36311c02c811103a901663ef87dd00a61884024861b0a36311c3f08c5f07aa0f3c0d68d208093012402987df0fba1f8462f83db0c4a188430d83d907aa0f3c00980170032070408082fd02c62b9c5148bcf14e6042c6908c790dea00dc62383f71859012602c804900190176434822a80931f743ef83db07aa01140128621003a05845398027009204b430983c7062a2fe469a811f18a2154c2ab865121c9016602f804900a61f7c3ee87e118be0f6c31083d5079e0164690845102c629cc02e823080bf002c02487df0fba0f6c31083d500b211440b18a7300ba311c08681ab15cd017602986210c36145426f84d9020a0afc09c4059809218fc02987df0fba1f8c3f083db0c42186c1ea84030d0e145432884d9020a04e40af8a728093011405780530fbe1f743f08c5f01a2189431083d5079e012402e8c470ac6017c3328667185a2e3422e806100c600cc02c8a2914e607d425b80f30662207c484883b02ae043c0ea405f8fba1f7c02e8c470fc2317c02981291bc101766d58049008a02bc02987df0fba1f8462f80d10c4a188430d86650cce30b45c6845d07e20fdc02780610066016461a800d145212bc0fa80f310462244472851509b213746288c570b5a452a02bc6450805012602480d10fbe1f743f08c5f0e3a30b2026c2b10501012602280290882012400c800d00a61f7c3ee83db0c42186c1ea83cf009a040c083815f025e0bdc28a805f14e5013602987df0fba0f6c310861b07aa0f3c0b1812f037a0bdc02b8a7280931f7c3ee87e118be03441ec83d504ee2e34333805c808b1f7c3ee87e118be03441ec83d50092011404e804d025a33d43328667185a2e342208276825b1f8c3f08653087e468a026c053013a33e4022804c813b0114024809d025a111c21f80ad80a61f7c3ee83db0c42186c1ea83cf05fa058c026851b179e29cc0568d20825b0274022804900a6))))) (q (q (q (ReplayFast.packedGroup 6 0x8b2023c04520de362c3ee80450fc61b1c36482a3091a011c6d180450c76433a023cda3008e057c31a80af0a3a01a408384d880d336cc03480ae82bf0f3c30d818b0fba01143f186c9008e057c2d18467020e09e43ac819883171f8c3ef86aa82bf01143ee87e30d8e12341f080af0ff601a40af840b215a36f2034c5271b4d011e022906f008e362a027c7eb0815011e02380450fba1f8c36482a30d8e12346d190cf0c6a01148848047808a41bc6c58da3008a1f743f186c9009e1b1c151848d0fc2034431a80470a3a1d2c17f82c31b5610ac8568d9e808f1f7402287e30d8e123436482a3009e41bc87290c50402012c20788a1114e24cc46b88c510ce08a40348dd91bca011c6b04069a18a0f641ea83cf078e09240348d811aea011c6a740d1808a1f843ee87490e8e0bfc28e8562809f01148378d8b1b4636cc068804520de1f743f186c9218a36ac31282b922ce09fc1e383d5062e0f6c8a486210c360f641e780af0a3a06440df8297031609bc0274191a2ce43143f087df0322081c3908bd316262fd455c877d02d235a20c8d1670fc21f7439387251aaa2b9460b81691685062e31a861b0c2611fc855846709b616a2068c0d11b65057e10080450fba1f8c36482a3114e235c4338229049201a46bf40d1808a189431c906f1b56459c13f83c707aa0c5c31080af0a3a03443268215009d0346312862107b20f541378645009f115402740af87c2080402287dd0fc61b2415186c7091a103c6d588a711ae219c114824900d235ba02ac1ff0d1d0146297840e809f0644068404b87c20f8c6e540478b1a1352022c6590cb6011410987e70c9e195c109804f00960f6402a83d504de09d400883c7062e014431b86330fc21f7c3108613015e1fb400684cd0aae011c348827f052e084438a815e815f193c32b8213009e012c1e383d5062e0f6402a826f008a014405786370c661f843ef86210c260f3c08284cd0aae1194234874509ba0d6c389827f052e438c0afcdb30fc210bc10383cf07b6186c0de81d90e4206cc55a404f80aa014405783db0c260f1c0f582a50fd9012e1ec805507aa09bc13a8011078e0c5c3f187e107b61884309815f0fda003426685570096013c5f18be1161a29745ef8bd7023a19946a1415f878e0f5418b804507b618843098105099a155c0af8b0d14ba2f7c08e818b1a91084e32b864f00aa01143108613079e0f1c361874505020d6c08384df0fda155a0ecc3cf07b6186c0de87e103b210bc3aa87210516359427f8cca83b31c8c3938b3701722892037c07500dd062e3f087dd03163104103418b8e421c9c5f140558cb601520b0c021218d01566c586571b66193c6d58051015e0f1c0b0865707aa0c5c02290c50c9e1b0c3f087df07b60f3c02a856703b212a43918db708ca1f9c1ad914904fe0cbc87182130cd210a45b4405580a202bc1e381610cae0f5418b86590c9e1b0c3f083db0c4a1884309845508ba004c1fd871d001a155c26681eb00aa062c103872117c610be58980b914290fee3108051015e0f1c0b086590c9e189422a845d00260f54361804507b60f3c0058105020e057c1ad806504fe438c8a8432b8eaa1caa109cb2d017228820ecc7e303b2084c33586671839084e3f187e1187619a460f4191885e0fea0b0c65902c20cac0c88161050201148b38107042514b628e82ff0e95084e31086130c9e195c6f182130d221c742ab419182c20644195c6571b3506460b08281008a459c083864f218a08043f187dd0c42184c1ea83c70cae1b346f18dd71bce0c5c24683e10d22168c28e8557081e1c744508567095224cc11388e9065606420b0c6591b1614b438f8281008a188430983d5078e0c5c8b38161020e155c32787d28fcf168c23447d38e3a084c6d5452d8c9e196429647cd820a052a296c2810a5a362a3acc0a102751d1602286370fbe1f748614691808a18dc1e783c709da137c2d0835a8a5b1c7c1e383d5062e01143108613218a459c08385a309be155c38e85671b561f8c3f087df0952089c3918b8917061d143bd8db68a470f84207872b114a116e47f891c841f07fc107445991fe24da217c72709510a961ed8613078e07a408181ea808b196432d86570089084e3f0875883b31f8c3f0845883171f8c3f0845a808b193c1e383d5062e0a9402287fb03160a04361821302061c743f6856703b212a2109c7dd0c6e1f7c3d3861b0c2616a423441d98e4e36ca0c5c04503b243140c541d98d22366a0c5c64f008a1fec152811904260f1c1ea83170c661f8c3ef87d3079e0d6c0b281030e3a1fb42b384a90e4e17741c88c6b1bce1f344a888e310aa076485b87e10316148c296818f15d1011631086130aa20f1c1ea8317042610bc361864f054a200c8b187e70c36184c2d480451b6d200e85c83cf078e0d6c3f3c1030e3a1f9c3f6c3d907aa09bc13a87578022428a38ec6250c42115422e870d8026428a217c64f0fc61f740b086cd1bae366c6f1848d0ead0a9610983c707aa0c5c31086130aa2014405783db099a07ac1528051015e0f6c31283d917322c3c3618bdf0172284c07e842f0db30a7c13f442f97321f7c3f18633216d084e32783c707aa0c5c3f187dd079e0a8c366827d0502123436c81190e3a0d6c3f681030e1a084c2b387fb095210bc3938d9a8ff7373c6f185271bb1) (ReplayFast.packedGroup 6 0x2e061ac827e96ff1ff44264b7d83fe45c2237c20108dd2dee125822880bb0804297830300b92de65758b5b023a291a5bbc54f062d2dd6607816915bd2dce40a80c6837b003c0de4b7189e60fb218fc31f07d92dbe151827c96d700748ab4b69804200325b3c5a308cd2c7658e8b0b023e28f2593c77b164d2d8e23f846496c314742044b5f805e10825aec297002a087a5acc3970f952d4e38f87c896a31bac31c4b4f849208a25a6c2eb0419011e124820b21b608a2022c045008d253e4a786d4969721ec207488f911e11a2394c7550e511f8e09d81948fbb0fac864820e808b01143f187dd09361b1a5a4c2430506082a5a2c46b07d52d0e03a87f09683008c2104b37853e09f2596c6470c712c4e4e384fe90e701c4439485180e22142587c20b10b241c41154b0d8fbe22a24a7d189129d2ba6242846495cf008411e4ae588562b82571ca610dad2b8636b8acd91a6227a55dc42b22e52ae619c83d4955f0a0423280d314e12a4e00c840094e700bc1204a71874e07a2031c0630682058a52ec5750ada106a514cce919d618a2513c4250d15289606e80d7142f0b540804a158a4e103a4eecd431a820f724edc57302c5273e4e3913093930c0c11549518a3a252e27784e89293193c31c493f8a3a13bc272493d8bee07a249bc1e701b924ce1bd82d107b924c632c841e9257330c66083dc925335746ad83dc924f1d543394923848608a248ec4f31e91241e32a890692373bdc2168e00922310c436b490f85fe08aa459c52b11652426293840c920f096411e48ffa2321f2a47ec8531e8523ee17791ac91e7160c85448f189a2109428e842091df147420748ed805e00a477748ab88a222aa474d0af0415239e2d583ee91cb0ce41e748e387d60c7e864820a86370c7c1e0831a91bf10ac1f5459b849608aa2c9c5930b3618a246ed0911159236e28588d989d2002420248d78dd613b2469d08507d5233e85983ea918310941fe48bf9f9213dc79648b989ee134245bc6e30c7a18e2459c303024d22c60098441080522be198828a915b091c10548ab8026444a453c029005a3b42450c3030459224e3fd83bc912330cc206488f8b061352446c63f0c71222e18b83370285221e21284ef08052216215840c908b21143e548838862103243fc7550df520c6418860a90fb103443dd0bb09a121e60a78125105e1fba43bc335063117463c98638870b17441c2813a87d342141f4487381c20242438c42d081921be27a83ee90db0934105486b8486082a434c8c910b9218e15e823c90af0a8c42ac6d10d95214e27a882a90a30384843868f012109463718250909324643954847a3121b52422c8e112a120f63268019080920ce1f1800490632324268482b89a2429c1f748298dc643b2413c4410046019a411c7c50e51208636a881fa312158a3fbc3e30fed07c60f89124846312d4118404983e601221b5c1f106d5205e3eb8a1690231f648e340978aca025a143c565050d04e63eb8138901f1f6455d47e18fc2453a405c335225120263f08d8287df0f7c1f7475f8fb21d7a3aec7d90eb906d60f881b4835f07c40d741b183e206c20dbc1f1036d1f263ea87c88f971f543e540ef83ea03ba1f4c3df07d10fb61ef83ec87d70f7c1f5475b8fb21d6a3dac7d70f69082e0ff820a88130f84204440d87c21032106c1ff041908260ff820881eb07d407a40f183ea03c2369c7db0da5055e0f9815682a707cc0a9415183e605420aac1f302a91ede3eb87b68f771f5c3dd47b38fae1eca3dcc7d70f711b563ed86d4900f224443b480391c622c23fdc8e310a9001644180048feb220c41947ed910620aa3efc88310151f4e46b88468fa3235c41847c391ae20a23bac8d710211dce46b88088c2724243094771921223023b7c90911711db648488788eb3242443947459252234a3a0c92911591c9649f88b68c37252c30d471d91fe2442349c8ff10891a4647f88268d1f246c4074669926623ca318c933100d1896498890e8c4324c4478461b91f61a4a309c8fd0d25182e47686308acf2394305456391be182a296c8dd0c1513fe46d860a89bf236430543bd911a0ef226ec88b077900163fa800489a30f8c26844d587c61352079c1f501e508ae100822a84530804114440f87c2103a0eec1ef03b904c600b813081cb07d407244cd8fb62eca254c1ff22a910be0169158885315d489f440b867645321fdc01521dd0f6e19d910a820307f408040fb83fa03ea07cc1fd01f103fe0fe80fe81fb07f407e41bb83f206ea0dcc1f9037107ae0fb81ea83cf07dc0f3416383f6058a0aec1fb02b90f663f0877487ab1f843b943cf8fc21dc21e3c7e10edd0cbe3f0876c83cb07dc0f241e983ee07a2161c7dd0fa10a963ef87c2838307f40e0428b877a182c895888e842722141de4207877a224444741d983be035a0dfc659094a00a421141bd81ee029a0d9d07310b106461a4828304fd062e158802701b9057e234818f01b90346009845c815f0ac4013824080d30d64140404b82821d040a14047808a41bc023804b008a4392025c04b008a41bc6c5404b9b4643146db87dd008a1f8c363848d0d920a8c023804b00d224cc47480d10c6a080405787e30fbe1aa4318846116cd02be02280470fba1f8c363848d0d920a8c06886350fbe42da034c7e10fba2284431840f0a5a)) (q (ReplayFast.packedGroup 6 0x256c74180e11c450b7615482dd04f9257e61a81ff1fc626c42948fe504023f4c4af8fa713120dd44e1c2b304f9262661a81ff04fe0a6c1c08e831312067c79a495f986a041c1a8896f03250e960ff8c451fc63b940e28fa709b2257c1d2496f870209fa4afc1ff06a230d413f8381032e160c2d188dd1fc913660ff8ee504023f4c24680b901860acc32d86cb08ca257c2618c6a874b07fc77281c51f4e17c46228fe305fe0e944b785290a5e3f947f581070dd213624b7c40f17fa04921d2c1ff1dca17c46228fe305fe08047e9897f023a274c20788a508b6270c15180b712de12fc63589d718be276439683a51fd60c2c17d82db04f931ae16f8b3701f9317e3e282a303fe08047e986d10cb61b224e1c1ff0be208047e982b3138517c60ff82011fa60acc0ff8c451fc614742f8840f114a116c62f882f05fe08047e9897f0cb61b24140827d07320dd416e82fb066a0c245738f811c4604940a78f3498cf196c3674c5f8a3a0bfc0ff87c50e861cb47f545f183fe08047e9848d0566196c23482810d9e1e842f84c5d8cb6316e620823c98b315bc0d54c578dca093a62ac3590f5209fc0cb83830db204ea4d9c1c513652ae619c8ab907b21ccc1274c53853a31461a9827e989f13d479a4c4d853e1b64054837703124512625c47b087a0f72621c661005e310a624c23d188f09f41cc8335187931160ff82011fa600bc330897f0566310e11e833505020e64620cc41050130d60ff897f04023f4c61a8c3b8566196c61d8c07073a07ac13e802b048208f41848c3c987717dc2fc86ce986b07fc4bf82011fa630d461d4c4184fa30f616c837505f530ee0ff82011fa60ac4013865b047930d6158865b009a09f40578375073a0b6419a82fa986714041f64c318caa1a32617c7ed119530b611c8c2b87320a0260bc28f04f925fe10081f903ee07f46c38c1707f6095c65a8c8712fe03846728c29804e308a4bfc97f0402361c60b8257190e343c31181fd03ee07e430e81fb12ae2554086814f12d634cc0158103001a050c0ca8019027d25fe1008d87182e095c64381f903fa0fec65a8d0f1aa625fc0cf8c2712ae0384672425783fa07ec0108256930735440cf8d0a84af004412b497f83fa07e4013802b004225fc66a8cff1a52329463d819f01c2255a4bfc1fd03f625fc6818c7f19b232a40a780e112a925fe0fc81fb130632746398cd1033e053c4bf498383ee07e40e28989130631bc612c19f18ed260e0fb81fb038a260c612814f1941095e12b8064984f07f40fb8c22984b07f40fb81c501c2256a566cacd07dd308e15880d4983713d46874c1988d60fba030c06119ca01c460d4acda14e42a203ec42500d901860fe81f703f201f406a80db00c230640058029091a34cc1fd8da1196a01cc6a981950b06168c46e8da480fb07f40fb81f904f201f406b8465001611ac0c98acd1aa60fec610c073196901f613c81fd03ee07e4246807d159a0fec65a80731aa6064c0cb85a3093a040c2c18da51b4234cc46ec529217901f61588d8704f20a8c311861507a607f40fb81f9078a07ec235849d1b42237465a8073010201f46a989e113d62d9c0c98da5020634cc18a85530a52046c55a48dd850607f40fc8297014a35b400788dc983f00240c94c19850607f40fb80db091a3062566c2831ada07f40fb8acd091a062c06d80d71b0e0a8c00e88dd990e2186123822911ba2182566c2831ada07f40fd8c1905460ac46c38acd10b241cc8388229169e090c1238da9190e01b421284470dae3682566c28303fa07dc5668da1183b00a424e80d698370a7c65a4acd9b0e07f40fd820b048609241238da9190e01b421284510dae2b346ce4c199ada0f4c0fe81f707ae03540308029003a009c6998da1190e09b46c38247183221644564c1983ee07ec8399071081e08ac08f8121146d305e0ff8d6c982b0f8402e437f8d561ab41bf8c138b9a0a92608c42b0ce21b5c86f88f69813198420f4c0785660a02315c62d0c561fa2602c127081e2ff63fa88a897f315b45fbc5ef07b92fd632b87cf0e8d2fc6004800720e618c4838840d008608ac28e814d05fe051a5f7c39d0bda063c0f341bd81ee003c0de80a517d70e048a24be982020b5413e4be7867223941ec87330e7644225f2c56d09ae15525f1c64f116d2f8608285470dd213a2404c34310112f7e89082888be317c41d2874305852f6e23e84648ff315bc2be81468cfb19f43fc41498afe0f620a2c145001605225ecc5a108cd2f5e37390fc97ab0acc59b42f589120bd25e9c64f0db61b2a5e7c5c10b8e13aa5e5c0ab014a0b6c07f448b8c76122c5ddc6db0d5924ce12f830b047d011602289328b2701142c941ab808a06aa04ec045013918a6022913a87bb011431442fb808a0f7217cc2fb07920be25d9c00f004a05645c14baf852609f25d6c04504fa08f41208293066a0f725d5d0b307d9076e2c181da975311ac5d3c48d08c92e961a4828096eb2dd459e4acb82d62b2a5d1c0710fe12e8644d8912973f1bf48548b9b9192244a5ccc86921512e561f68b93a19208325c6c48d0dad2e2e1ef87f297130a0c13e4b878bca0e5c8a14b8589e620aa5becb7d07dd28ce544811b146529f653e811d14592bde88b87ca95eb2b4c597816917fd169608385a5032929de53b8af702de2bd25c1c0f700cd) (ReplayFast.packedGroup 6 0x3fec0c5897f09363ff45708425085610b48008e290c82193c008826900021a2c3468935134a1b7c316c33905f50b564ce862d0e461f3c16a47238c5a062c14c86bb04f918b64ce818b0c5a12e439182990d3621bc13f45cb8b9609f2391c4610e460b560c582990c8e12044bb86aa819f0b5406780fc92ef09fc0c58379054a255e32389398dc243f2391c18b0dce1e943d6837906ae0a64391462d831627644ce818b16ba0a64549862d10df080413e839b031625fc32384850d56255c74382d705f60dcc1bb8351043a088c7d780111e7e040413a819f12ee1ffc340899320061bcc4d1462d8402401c13e839b069211a42c1864d1ff618b43d783790f1e0d6c49c87e71e7e226c4378ffe9527062c14c827d07362a4a5cdc4f315992d762619164933b26745ae839b08652d764ce82b7050126760c58299133a255c18b800095270d4c391c27d031625fc323895705f61c8c16b821d0d561ef417b4a738bd61e8416149d9853209fa4cac3a9073e0a02326c18b12fe25ec147864d00320a544ca8001134b0e846154995831625fc17d899504420ccc0004995866a00024bdc0190c9a173a4b9c5f5073e0b0a191c46500321934191496b9f0e040c7d7496588ca11a420f842312c7179c62c49578316000419983350439255614c86470d6117862f98a708b970adc13f8015052e2d742f085cb044521061ac86c50f511e4636d86aa8e97001c2e7c27f04fa087c111899506e6173a3a4c6ab0d7a09f22e5c3730b951c8e13f827d0b9f0e6c2e5c2d305f5085e2e7813a800300040c5897f040210cc15682b705720bec77485e11d0e1e4442082651c5203e4070896512f6265400c8f3f1ff6085c10e833f067a0bbc4b9895520061c8c0a78501200a3e1c4b586570e921d2c29e86e90a2d085e10b834112c62554085810f12ae25ac2e5813a932b088c19d821e84cb0044132821e931b42a45cd887e8f2f2034409479188660ab44bf8001056e0bec35d87910f2e210614c818a8f2f09fc1a487c50316080431686ab0d5a1ebc3cb85cd200e0a943c682ef1272088c10e889b002200641338e291ff640043e9c43507d51e460c5846b05321ab22f0c297002a2d7419d82228867062c1aec29904f90c8e549862908cd08ce005802511ae13ac2b68556800308043178d851b12062c14a899d046612341ae80010c5a09fc232846906920ddc1a8837306f20d4c23585831f5e088c8038015002200647438f3f1c523fec0cf817d132a26344c989a510821f4c191880d210a24e404783eb07de1e4425582c7086616d42f049d7805e30224dec0e1008126ce013865b057a09022f0c5e107220a2a4d6c25f008126a6819842d205125de4de89a5010a25da4cec6470315256e2e383dc926b087c1bd82209147153c0a347cd805e108a119c18b052a09fc0c58647052a0dcc1bc822304661aaa317c2b30be108ce0c58295040200542f8827f05661af41bb83511d0e08cc79f44d986e609fa119c99d033e3eba0e0c633047d062e0ff82011fa608cc0e0865f03162f7212fc7df1139062e0ff82011fa600bc7f1825f03161364207889f210a0084711862f0b06119c235867b08fa3f8233dc42d07d518be11981ff04023f4c0e0865f04be08ec13e82d905020d240178fe30316136420788a3126a00ac7c08021015e3b9461a862d217a3f9437486390c5e1d243e287911fda01a42d089b31f4d18be1a1867b04ed136612f823303fe08047e981c10cbe08ec0178fe300563e044bf851d0a523f9437487510e9a0d0c140839f1881097e0ff820105663f4a0e0c1ff04023f4c15981ff1fd608047e9823313a63f8c26c8c3512fe097c0c5840f114a20bc3178027005600847728f811c46196c603827d047630f416c839f06aa09dc3648fa703821a0c0e2895b135a00dc091462f83fe08047e982330c5d062e0ff82011fa608cc0c580210c5f196c120425f83fe3fac1008fd30466274c7f184d90c5e062c12f44d9846630d40ff82011fa6147429785271f023f9401587cc831707fc1008fd3186a12340c58ee509b226a405d865b0d9607044ad425f83fe08047e9823313a63f8c207865b04bd18be010825d0471097e44f880503fe08047e9823313a63f8c120823b00560084121825f1f0218bc71149d38cc229ca317cfe71e6a10c41d2c14f008508ce61a81ff04023f4c4bf82ff074a009c15880dd184612343178fe513a618cc31b86550cc2197c1198fe71fc63fac19983390a4e103c29188a50eaa231c7f484d109de1c624e9c9d303fe0e941008fd3004e0ac44bf823d066a31024e9c1ff04023f4c4e983a48c5f07fc4bf82011fa60e941588c430c5d018e2be80628c5f25fc0ff82011fa60e9415880270c5e0c4432f830b18b518be0ff8fe312fe08047e983a5186a0ac40138c231fd618bc119823d1882274e1cc804c846708cc13e85f1185a0b6c17d462f986a07fc1008fd3074a0ac401380dd091a0bfc317833506660c2419c823d1f0218cc31b865500a214bc7f3889f0a461d548428fe90e32142c2778fe1136310ac1f649898562009c32d8c4900990e960ff82011fa625fc1d28f8100560c3c18482b318b9257e32a88b68be30a041ba827c874b17c40ff8c451fc63b9461a82011fa625fc1d289b10a5e3fac188865f0616257c17d82a904fa310416d829115ce))) (q (q (ReplayFast.packedGroup 6 0x188c30a855103fa07e465e8dd51a72363c2958303143d1fde26586230c2a15445368dd51a72363c29587f7045129b61e283d3063a07f453484d5118a41cc4169071045232bc6978c83147e10345098037024929a629385291a8d298e3ff858313e6119423581fd03f2298c0988dad1736367251fc1fd03ee07e40fd8a3e94cf07dc0fd802b02060c4c0a04a639446296e65a8a5180e23392527c42504861a3251fca3300f22d7250ec1fd03ee43724f9ca5b147e27cc0388a231439292686586d6947f296c6104a318c4607f431381fb00ca01b40098454944707f40fb82b90946036a510c1fd03ee307250fca1300f22ad250eccf10b463362506c63d129102ce011862303fa189c0fd8455016601b24fdc35b04fd27ce1e983cd07ae0f1449585a3195127966ac842d18fd277615c806104f91c46216809e8abb07dc0fd81050ab91c3e15c8280863f195c3748638835f188c30a86270c3a28a427a8cf0827f0f4c1e683d7078a24ac27a8cb881670f4c1eb8277004209ba04fc62303fa07dc0fc861d03f6001c0048c49196a0054007809f13e627944fd80b3021a042c50d8a0d0a361c2c38787110dde288451183310ad60dc42de81af027e065450f816b036a355c63f8d4d10963164893824d0ebd06be0fe81f713f607ec4f281f913e60f4c1e683d7078a050c50e811d1a5631ec69b8c590486093412389dd186234ba059c09f001202cc0d741b187ea08d20d7c1fd03ee27ec0fc89f3032a287c0b58d028167296c65a409f996a003c00a8c490012001c1e983cd07ae0f1404f8c771a2634245188035149206c430185b10b6e2e5418f8369058e02cc51f80b102ce03c45bf81ae816731dc01a83cd07a60f5c1e28d091a2607dc57780b3165506c60038009196a0054007809f1462292463b8035079a0f4c1eb83c51a12312468981f703f2293c0d881951656340c0b68a3e949f001c0048cb5002a003c04f8a31149231dc01a8c491a260f341e983d7078a34240fb81f90362065451f81671a05292663b803507a607dc0fc83d703f62a0454b826d149208bc0a08ab3023633fa524c1f903ee2a040fe80d514ce2a8a0d8ccb5001e027c63b8a31006a0f341e9801507ae0f146848c491a26002400381f703622bbc059c26d147e07f40fb80b31492308c6684a4983fa07dc0fc8075016a340c5948a4f032502ce0fe81f701aa2bec0598cd08363344c1e683d307ae0f1468481fd03ee07e451f80b102ce334468181b101aa064c42687591492238c1b682c7051129260fe81f908d609e40544a3f87be25fc0fe81f90fca233c848846b18d6082a518ccb5013e312468981fb03f228c40fb8a3f1492059c0b48a63000e29441ef897f03fa09e4054846b119d29460fd81f7147e07f406a8a5114cf02dc6684a5b83fa18742428c4c94ab07dc0fc85a30329292600481f903ee32d404f8d03032606540fd8a3f03fa292405b80b914a229a4527c27908c202a2524c1f7013e001c0fe8cd1130b128c06b409f996a003c62480070c4618540fe81f70c4e18740fd8b03147e2614058809f1492308c514409f83f607dc5818a3f03f228c46248cb5130a059c05880150012001c1e983cd013e353466e819518be2e5c69581f703f206540fd8a3f07a60f1409f8a6d0242296c6138314813f32d40078c8703f607dc5818a3f03f228c46248cb5130a059c058801507a60f345aa83ed112a227431887ed008604541658369040a293c04f8a670b7612c40da8b7f01e1261600a8d9d03f607e4518898512fe29540888baa94ab0f4c1e681fb14a931ae14180a898bf07ec0fc8a3107a607dc1e68143027e2e5e5358b55822229561798a5496072c0c6248d9c9607001c0048cb5002a003c5818035190d2c0e1ef8b0312fe0f4c0fb81f907ae07ec62c8c5d15022a5c13682770caa2d5411781411566046c3f280b1015e33525aac1f903ee2a040fe80d5154602dc6724b0387a607f40fb81f907ae07ec640814f006a34ac0a08b0315022a5c136822f01aa31ac5514b0383f607dc640814f1a56050401a83d303fa0f5c0858c5f16aa2c0c136822f01aa2e5c635c0b719b9317e1e983cd05e53176842909107da043c1064c5b83fa07ec121803500da31ba62cc10d02162e5209fc6230c3a04fa624c017196929261e981f9079a0f5c1e281fb1892006400b8cab04da32846378caf048e2a5c524810b05e62d52624c009000e188c1e981f703f20f3430e83d7078a07ec65d8d8d191200546b8826d1a26091c54b8aef1492059c0a7810d1aae34dc5b68195027e050a622c4850d5e1e6c23340cf897e033a620c4350eaa0fb44378672986b0054150822280bb0f7c216805c9857163426a4c098326171409d4b5d93fa046c4f44ae18c762522549c3310ad605548ee80f293b30cd4169822f04e917e62fc81ea93471634854430788fe0c1a4cec5750ada10824c9c5c50b5125de2688935a14e0fb2437c89b11ed1c8e24e84648dbf197c886464d894611922e5c80500810c3e015830f048110ce29484d0874308fc1d0833300890a561d585f903d1000600082b30865086e2168ae08383095419e83370436087400381c084d309fc1408295051e0abc17d418b852e172a000c18b000211ac23282d5000211ac134818a85ab1af41ae42698532191c356400184020b54232848d0c9a) (ReplayFast.packedGroup 6 0x2b7425b8b0b07b2326c33184cd121624348c48095040e330c1928b651562202439c8bfb026615a42f28562834b06840fe8a1903f6299434e86a718162ffc04385bb034a21340db820902162eda104c3d3079a32c20d2c1fd143212dc16788468343065c0fb8b1f02ce07f450c81fb14ca0ecc1da836d034a0da40d08371171e2edc607869d18161c0c01a820916ca1bbc1ed470383fa286425b81fb14ca188c07a91df012a15942b5890b18062c2c0c38663183908265c78bb703fa28640fd8a65139a25fc1e983d7006600d401b8b6517f61fc4108885d04ee082433e87031af5334e3dd84b11625332e16784b721e12f460fc81fd13ea2b140cb82c7059e2a7434e8ada8e0307ec0fc8a350e021c0c56b8aab021e343a468c615078a207e49c82c28f671a6c5924725896e207c26644ff8962021c27f872508e103ae0fb81f9032e1eac53d850302d62f4409985d70faa07f44fc85b1145e1bbc0f687070e122c6c5808565021a0ca40754503832e29ec51787ab0dde07f40fb81ed03f227c453f8bd10bb204cc3ea87b30e0e1c245618aa70b561594194810f01d7349c2c6850313ca23444668ca1107e13fc07581568f6707dc0fc8a7f072e17645658b250b5e332c3d94a7b8f561bbc0cb81f703f205bc0ba8bd102661e242eb838d14f62a441b287b519972bdc49d4a7b83ee07ec0fc8a2b0e0e1c245438a7b1673043c6934adb83ee07e456d81691671331e49c8c0c998700d419680f5034a081a606c62307a61b6c1ea4bd18c2a0f141618735049d2c2e0cb8b0b18192dd60cb81f703f22dd25dac38d0f910bde31183d3079a1874086810b05ee14545da4b3ba12a20943f24b0b83ee07e459d4ab1832e07dc0fc8bd1161605ac55846a183ee07ec00380090285174635085d09983197c31c4cbf8c761b6c5708caf0f261aa265cc64f111932c614c82fc995f1b6c32786c8995b195c1274ca7894611a2652c2cf0da9208616784b7104122be2b588ae93cb1214233409f9aae188c31389e508ae027a59fc52716952c9e1e983cd05ed1e0e59387830efa2cfa593cb27163d065e0fb81f9032e354a651c1f903ee07ec515855f0ad62a2439b8a8e992320fc4008c90993f0e5c1c981330d762e725accc010d7a2e720e7c5e516b103960e784b7059e0a2c1de81a3034e02546e180e5038a054a0e7c2cf039d2b76167856b06620dc464f81cf839e07340e483bd012a370c56e4c9f86e216f425b82cf0ad60cc414585670396071c40080e5033e012264dc1f7163e07e41cb838f02661ce45e84c999b8602542b48c949843188c0fb832d06522bcc584870b1011254e31183d303ee254c4a387c90e3e0f3c377870719311cde311861507a60f1439b83d518420f3a647c1f703f20e1c1c68b1111cb1ce409941b1865a0b2c01a83bd0362025464747b783ee05a40fe89ff06c6188c1e9818107aa239463c8b3d0cc61bbc3db89432312133239cc6230c2a0f4c1e2873907aa30844724c998f6e2cf264ac037096a32460ab8c8f833e03d20d8c035059606c40ab4c8b80661172644c70b15ad32160fb81f902ea05bc3c18a9098fb07f40fb89f9059e2c8263dc1f703f22c8c0b58ac8959707dc0fc8aca95bf07f40fb89f9096e12ac59086b9163128be0fb81f903f628bc0b58a3c95bb03940cf8152869707f40f681f903f62b1456f8add13ea28d456d834b069a1f5c19882cf096e081c48686d496772b740b48b3a98f305a42de8b3c948b07dc0fc81fb148a05a451a489382360c9444981dc98ef07dc0fc87890efa2dd2592c1f703f21dec565cacb164931d623f801716c6119c314840098e3149c45c4c6b972e22a436b4c5f82220fba0edc895113241cc46386d703b642a2626c00b083e108c2128c498a3a25da5f5c5c517d530c62f385529847210c0bd489187c210ac4484c2197c60b0a2f9c5f303cd307619f870b07b12fe616d8100975701d4002450f8a1a143c1ee4ba588fa119a498d16112c624c25cbc20100092dfe21084bb0845093e370824e96fb1b9c3d64b7788ce12e423447ab8dc61ef43d54b5580260ffa5a0c66910b111062208b40856b0ad415582fa830b00240c280aa8e97191c3a548d789721bac5e786eb11ae2fe42754b298a0e444a581c4f521511e5e03880e1018e1e5c0464afb8d22216a577c3df16f92ace5ed85e908cd2a8e328888c91d70f8c47541af954606bc23081fd03f2296c03080a89547128c0d74a6d83fa07dc6144a63893633b2525c49b1b4128165028037149528fe1e981f7078a07ec016814116ee050a514ca2900e201d46544a29993a01cc66c41af944606ba3fbc7cf22c906be3fb81af19e601c45748cc493e70a8c5d241af835e07f40fc813114b506be232846b0fee27cc265858315d206bc0388cb914520fac44c88c7215204fc6504a2987a607f41eb81fb084a10ac21a8cbd18de275c0118a1f80da019c008826e835f119423584cb0c461854313861d1452287c0d783ee943f132c44c88c7215206be0d78cd093d3196c15986ca8fef298c57489f303fa07dc2c18a5b1852288450e80db01ae0a8c0128a1f14d20f141e9831d0996188c30a85510fee1354462907320e227a46cc8ccd1a8e28fc11649e983fa07ec2068a6d18f600e401d89e894db07f44508caf190628fc01c8a12943f0f141e9831d0996)) (q (ReplayFast.packedGroup 6 0x25144a39117040e0c941988329156e2c2c5558739026617943e488e10e3e159464483ce82a707e402f8ac503ee2a2c1c581fb146a07f44fa81970c4607b43048603096212dc2558af515b62b5434f869b16ea2a7c07787b9128e081c196832506622a6455b8b0b0d021ad455c40ef832e07dc0fc877d01cb1ae4099405f832e25fc0fe81f701ca29140b489ff136a054c0d0805f075e0d341c48c8f161615ac0d18b7518f204e44a08943128e0fd43fe81a702ae32440aa819f095601bc07741a7832e03940b481f703fa27fc52281530342017c1d7834d034631e45ba8139128a3264595894323120e2457e8387162200cc01a8af313b2198c34184cd15b5068e0cb80e5148a05a40a981a100be07dc0fc838d02660e2457e8387162207f44ff83630d762b6c25b81a314ee1a9c59780870b76069c48588bb08e1069e0fe81f713fe069625b8ca4834712dc042828910ea448404a890301ea061c01980350cc6276457941a183fa07dc0cb80e502d227fc0fc87db0fae2b6c59e869b0d3a2cbc054808718c5054e0fe81f7032e03940b489ff05820b3c57e8adb0d7607f40fb819701ca05a44ff82cf15b607e41638a770d3e2cbc043869d16ea1ea43c186d9199d017e0fb819701ca05a41b18a4503da07e41e6861d00be17f4300855f0aca15ac2b48b3516662c2c5958737184204cc10389530eee31dc38382a480bf07dc0cb80e502d229140fc805f064a0cc41948b1116162c2439c813301922dd463c8c770272251449d911702a6177459a873d181a1edc56d415383fa07dc0cb80e502d227fc0f688e1096e1f2456d871f1819032631183cd0c3a06043848b7d0549017e0fe81f7032e03940b489ff06c6291431181ed03f2189c26e820722620ef43ac876f2312251c8798dc319322cac0a981b10342017c1458c790b76068c2db8af502ae2ccc34d803307e22b6c22f86631995017e0cb80e502d207dc0fe89ff06c617ec36a8adb00be2dd43dc87830d721aec0648b3080bf07f40fb819701ca05a44ff8363148a07e434e869b14ee2cbc042828d00be316423941a183da03941b1913102a613748c487fd03fa07dc0cb816913fe07e40788085010e29dc57a869f194a2b6a0a9c1fd03ee065c072816913fe0d8c0fc84b1096e2bd456d869f14ee02145ef40e5832e0f4c0fe81f703da07e41e281fb163e299450c81a1036e08c458587d90ad6069432187ab11a204cc1cb85e501ca302c0a98c010d7a1ad45ce824f058202dc26e88930eda2ac41538225062d054e0f6819703ee2c7c0fe8a1903f629941188b0b0fb215ac0db81a103f2069432187ab11a204cc1cb80e5181617940a984ab0172069c1638b8f0d3a2dd42de88e1128a1eea0d3c4dd05161ff40d380f0834b07ec5328231161615ac3ec81b7034207f450c81f7163e065c0f681f9079a18740d28c0b15ba0b3c25b80e5181e0e5c0e581c707260e3c152813315262e745588793006600d401b8b6517f619f44ec41a583ee2c7c0cb81f9193e08c458587d9036e054c0d081fd143207b40fc81a5040e08244a38b8f010a3324054869b16ea16f43dd41a583f629941188b0b0ad61f640a981a103fa28640fb8b1f032e07b40fc82c705822e3c5ce81a50d3e1aec5ba8bff026616f43dd84b10bca2c4a118c1b702a606840fe8a1903f629940cb862307a607b464d823118d20f643318ccb18161f8433f8b6500da00d464b4231832e326c0db8153034207f450c81fb14ca07dc58f81ed03f2190c3d588d102661f541188c0b059e039410386010aca251c60187bb0e0e303a118c643198d06de0a981a103fa28640fd8a6503ee2c7c0cb81ed03f20ee4192833106522ac45858bb70e7204cc2f281b70e121c2c5ba8c030b7a159408687bb06d62514042808711c22e3c57a84b70d3e302a0dbc1fb14ca0cc458583251562188c5f3415383f6299431186ef02a60c941988ab117ce2c2a0a9c6ef03f629940a9810b164e2eda0a9c1fd14320da45c782c7034207ec532819703da054c30386010ad6017c58582ed19360ef20a9c3cd0c3a1bbc0db8c0f054a07f450c8369171e021416381fb14ca065c31181f703f2189c1188bfb02a6180c2dd85b723be2bd46018033006a0fc45b2845f0a221bac33e415383fa28640fd8a6506d22e3c1188bfb010a0b1c37781a103ee2c7c0cb862303da017c0c1884b05da00d41fa8b6502a620240e38b0b0fb20ef20dbc1b716161bc460186f3176e07ec532833107b607f450c8369171e021416386ef0342065c31183d3079a187417e851b04060fc41468bfb193221d20dbc6ef03fa28641b48b8f058e06dc60587d7034207ec53281970c460f4c0f683d919361f8433f8b6517f60cb464c83bc87b71bbc0fe8a1906d22e3c16381b7181602140fd8a650c460f4c0fc8bff01520f6c58583d90fc219fc62d8b6487b707f450c84b106d22e3c04282c70dde188c1e983cd0c3a1bcc3788bb718060bf428d820307ca447a1b4c6ef03fa286431183d3079a06945ba820905960b3c5b28c0b0fc22c2c379917b176d08260d28b7503fa28640fb8b1f036e302c34f8bff0962021c10487fd01e202dc05c8b58841307f450c81a516ea06dc605869f17fe021c0fd8a6507a60f34426888919622eda0dbc5bd0fae06840fe8a1903f629940fb8b1f032e188c1e981ed03f2) (q (ReplayFast.packedGroup 6 0xf4c31183d90cc607b430e81fb103a025440087411216061c563867f00da2af463085690872159c1f285ab0a362b0a073c3d30c46017c28183d90cc6039c38f819703ee07e40ba815314ea05a436d8a8c82d307dc0fd81f9032e017c0ba8a2b03fa27ac01a82cb065a262c0bb897f03da1f6c25b84cd1202242c4869117012a42c407a82530fde421c348868f02d2328c0998789176905a66e1832d11c2055c2d685ab212a081404940c9832e017c07783d30c46140c1ec8663019220240b4897f03fa07dc0f681f9145e27c44cc8a7f158e2af40b985d90fb612dc2668569006e242c40188e1087216b42d590b482d30f4c311805f0a060f64331819712fe07f40fb81ed03f207ec0bb817513d6262c5158a8d15021f6c25b84cd0ad200dc4859189100610e4002889d02a6158c2d688e682a7017c0cb81f703f2175c2e981330e6e2a22077c1f703f231ec0ba8a8e81cf017c31183d30a060f3a064c05f0c460f4c0fc80c91592140c3f040c980be065c31183d303ee07e40ba8a8f14f61f8202fc1970c460f4c0fe81f900be2b144fa80c9058e0b2c1678a9d15322b6c34c80e716161f84340893907a9039e02f80c9032e07e456281fd13ea0b3c56d80e705962a641608aa5076e07dc54581fb146a0f142b580ef02aa046408d880b156d03be02f80c917a22dd40fc81fd13ea0b1c54e8197158a0b3c56d869f15a616e425883b5077607dc54581ed106e0fd44e3852d0f72178c0778ad481d307140e691bd02a9039e0fc81fd13ea0b2c54c82c1154a0b1c54e81fb146a0f4c1eb8033006e03a40738ad10d0609dc13a82a1057a3272064c1f703f2017c54581fb146a07f44fa8ac5032e0f4c1e683d702d2054c0e280b701722a9456a86c503020ecc1b0835f153a2aac0648b0b0ad605c40aa8033006a00dc54c8ad1042209dc17e87010cf905c60fc805f02a607dc54581fd13ea02dc55280b915aa1b145628197026605c40e6838b15ee20d20c0c1f703f2065c02f816902a62a2c0fe89f5016e2a9405c8ad50d8a04cc3ea8171039a0714562838b03f628d431183d303da06040d18b0b0342084c11a911707ea1f240aa871f0aca0f3c3838ad6834715ac1988838830305c40fc805f03ee2a2c0fe89f502a602dc5528197039a05a4562838b03f628d41e981ed07ae00cc01a803715322b440c08b0b0fb20cc4109911703461f2c09987930d8219f4596827682e307e402f81f71516065c0b48ac502e226844bf83cd0c3a069a0a9c16903f2017c562819703ee2a2c0b889a112fe0f3430e8153034f1ddc152864311a204cc3c387f282a707e402f8ac5032e07dc545817103f628d40fe89f5134225fc0a98033006a2a643f8885d034e0d841af8a9d04162aac2058211009a33720d3c1fb03f2017c51a816903fa27d40a98035153200dc568818116160cc43ec8ac503ee2a2c019838b0c460f4c0f6862707ae0ef410987fb222e068c0d387930cfa117413a82770cc22cb20d3c1f900be2b140fb8a8b071607ec51a819707a607b41e2813316fa17940ee88930232069a0d1c1f900be2b140fb8a8b0716065c1e6861d054a190c46881330bca1f2a0c0c1fb03f2017c51a862310121eac384870715562ce456b415382d2054c0fc805f158a07dc545838b03fa27d431183d303da03cc04a81a303622c2c1e781a103021eac5558c6d06be0ef20d8c1f903fa017c4fa815303ee2a2c0fd8a3507a60f1454981190236069e18c8ab6834707e40fe805f13ea054c0798819222e025456281f715160e2c0fd8a35032e1c7c0d18b0b1526046c08e81c9156e2b643e487430265068e0b481f900be2b140fb8a8b071607b40d081a7077a0d841af8a9d15561a8c064872f0345069e0fc805f158a065c0fb87db0faa31b456d81330f261a540d1c7350c7106860fd81f900be28d41928329156e2aac39c80c882d3054c0fc805f158a065c0fb8a8b02e20e2c0fe89f516ea05a42fd85b90b6a2bd456b81a1034604cc3d481a7039e03cc40c81b1222e2d4a0e7c1fb03f228d40fe89f5134225fc01b8ad1119e06de1f88dc4836305a40d081f900be2b145ba83650fae07dc545838b03f628d431183d303da206c04a89c7077a1ed419886ef079e2c2a0d3c05f03f207dc54581fd13ea02e456a80b7154a065c0d1813302d206840a98ac50d7a073c4a78ada834707e40fb805f151607f44fa81a315aa069c05b86c51549069e02f81f903462b545ba81690b6a2b5c0fb81970b722bd42fd8ac506ca1f5c0a98a8b071607ec51a81fd13ea07b44498ab70e722c2c19884dd077a1ff43fd80f303ba00cc01b811d15a22b642088428834707e402f8b7502d216d456b81f7032e16e457a85fb158a0d943eb815315160e2c0fd8a3503fa27d40f680b911262adc39c8b0b066213743fe877101e600cc01b8ad10852101c24741a196ea07dc0fc805f151607f44fa8ac5032e18541e287770efa1ec4077813315aa0b0c05c8657049e33dc15c80da82d307e402f8ac516ea0d943eb815303ee2a2c1c581fb146a07f44fa819703da05a43be813301de2b5405c85e3112622bc55b8739161503be3bb8615078a07dc0fc819716ea017c562877d02660b0c32b862307a603bc127834b07b21cbc570416983f2017c56283650fae054c0fb8a8b071607ec51a81970c460f4c0f687b91276) (ReplayFast.packedGroup 6 0x23dc198856b0fb207b43af88210ce1039e0fc81fd13e2065c02f8a2f01ca00dc55e8035152a07dc53f80490c861eac4688133072e1764064856b0fb207b416782c101da2b1c55084df0d06473c07a40e583ee07e40cb80490c861eac468813300be29fc2ec81fd13e21bbc0648a2f066215ac3ec81ed01ca03ac56380e7076a0b1c54d869f0d3a2afc6698aca81cf07e40f68a2f03fa27c40fb8a7f0bb203ac563839701d212c407387b3157d03ae16784b701d103960fc819700be16bc2d68acb157e0256353827e809307f40fc805f032e01240b589f102e628bc1e6861d01d616bc2d685ab0b0e2b2c56182a5012a00d40798a94812b065c02f80eb009205ac0fc85ad157e16ac56181fd13e2039456384b7059e032451783310ad602540e28155108e20ea079c1f9157e26640fe89f112fe00dc0b48abd119e19f41f886eb1b7502560fe81f913e212dc16786230c3a03cc04a890b099a199428d83f1157905a60fe81f913e2188c3138033006e441c55e40eb83fa07e402f8197009205ac4f880e5158e17640648a2f0ad61f6407540f580be065c0648a2f06620f4c1eb803304ea27641128ab102360c12072c1fd03f2017c0cb804902d627c42ec80c9145e0cc42b587d903ee07b40bb80e5152a05a42b3856311c220043b7894503022a6c16380f5157e1a6c0b88acb153e1dec145813307261aec550418182ee07e41e983cd0d3a2b2c407917b154d03d60fe81f913e2188c31382c7011203d42398033006e0f9455e868308bd05c60bb81f90d3e1a6c54f87b9159505a602f8197009205ac0fc81fd13e2032451783310fb207dc25884ab157e2b0434f8a9b0d720b1c099839702d2039a072c19700be05ac0bb81fd03f227c42ec80c9145e0cc42b587d903ee07b40b884b109562afc560869b159606043bd80e4830305ac0fc81fd13e207b451785d902ee05c42588abf0d362b2c34f8a9f006a0b2c07387b9038e25041fa815482ef07e42d785ad15961a6c55f4171806a0b2c074c0e90ace200407940e783fa07e44f881ed0c0612c455f869f0d362a7c5658207128e1ee2024c0c9032e017c51783310c4607f40fb81f90c3a27e453f80e715da00d40b88133009205a425884b7162e2c8434f869b14ee1ea41b68085199e025c244851b163505c60fb80e715da032402f819715be28bc0fb81fd13f200d416581f914fe16c4198856b0fb207b4648890d0ace175458c81710d722c820b8c6670999039e0fb81fd13f2065c0fc80e718fa0b1c1608a7715f21a7c58b84b10d760122073c05f03ee07e453f85b103fa27e40648197145e0cc43ec81ed01ce04cc0b48049096212dc2558b1716422c6434f869b0d7a29dc5658af906da1ee41ca89ce8093065c02f81f703f204cc0b485d714fe16c40648a2f0ad61f64311861507a607b41e6861d078a07ec470894502722b2c1528b7d0f5a1bac17b804902320c642aa8b1c82d30f3430e8777054a2c920a8c1f703fa27e40f686630d0605420a9c037096a03be648856681cf017c0fb81f914fe16c40fe89f90192065c51783310ad61f640f680e701de198c36d81518e4a2c82077c1f703f229fc0fe89f90c4607b431380eb16421ae456f86bb1632137c2b38af921d6200441f8c910176124464a8033080e117458a40eb83da2082073c1f7032e017c51780c90bfe175458c80e70d722c840fb81f914fe07f44fc83310ad6188c313849b194a242c4868c991922322c58a40e783ee17fc33180e7030e1b6c59040e783ee175458c858b03f229fc2d881fd13f228bc19883cd0c3a242c4818c99138e2c5409c867915960a942e886c5197d032602f81970c460f4c0fe81f703da07e40fd80c902d616c40b789f9147a2c8c07780eb10120f643f08b150cc6039c5908c7d0ad21f6c266890b1932238419285d711ca2ac2075c05f032e03240b581f702de2c8c2d881f90dde190c3d588d101d604cc56585d7164a0dc43dd893b222e05441d887ca82a31bbc064819700be05bc0b581f7164603ac56583710b621eec4a191891276445c0fc86430f5623440998b250bae03bc0fe89f90c460f4c0a883af0f921c7c1ea86630d02039c0c38b2082a31bbc064819700be05bc0b581f7164603ac56583710b621eec4a3894503f2190c3d588d102661f5407781ed040e05441c88ab082a307dc0fd8a3d03fa27e431183d319322c5434283d50e762ae2077c05f032e03240b581f702de2c8c0fd8a3d03fa27e42d881f915da00d407786ef0c861eac46880eb02662b2c59283710f7625041fa828716361c2c580810b1a4d03be0cb805f019205bc0fd81f702d628f40fe89f9006a0b2c591862307a607e41e783d90ca2039c07780f5010a021c53b8b170d4e4424565872f0e661cc43738783163a05146a540ef83ee07f44fc83d30c460f64073866303f628f401a82cb0c3a207404a83f50e82242c143818716362c8433f8b150ad2435a073c4b7096a2c8433f8b148193017c0cb862307a607f40fc80ef0a060f6406480e7145e27c40a88153096e12d4563867f1579054e0fe81f913e22a5401a82cb02a603ca0a8c1fd03f227c454a803505960cb40fb8a7f07a6188c1ec866303da0f340e281cb0db62b1c3ed84cd1996242c4868dc321620544129820305ce0bf4553415383fa07e44f88a95006a0b2c0fb8a7f0bb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf9c85783bc87ab091c02143bd848e22b41c382be877710b41f643b98b2a119a1dbc02d088614ec21043b590ba08321d9c7530df50b3e2df85c708cd0a1e16782871e2d0b3e27982ce8763160c23343af892a11e423243ad8b0642f21d5c40f072f1234447439588560fb4530890887272b8c1f6438f84fa0a8c114438b801e428a1c4c247115a08a41c3c28316dd0dd62d08bd911ae11a21b8c5bf07b90dae0b9829b0c5a05c21b4c023088e10821b2c54309d10d862a7835f805a10821a6c5190c2e145a1a5c20d0dea19ca196c1cf07cd0ca6124842b17290c162c1889b1832119a04ac09501531b645748b37053e1af4622409584e2121436c8b3713ca0a7c0548095073606241ad42f7885a076e0ed83ec85370a6c62842f189060f72176c5a900910b9e4b18468859f140476340a987960dd41bb809588ce119404a80a8859716844f242c18ae6106a15ec49b15d10a9e232846908d6160c56642a19196268a148c58308d6119a146c11709520674427428789e613d476442738a5208d6279823484e30a44156827c84a714a411ac4d1118a230c839908507de2ea4207423387c620c2118c3df119d07d60fa8820842700a411941ef83de2e1a104c43b189507ce0ff87f083bb0f7c30241d583e62042076c64f01d903a625c80e881970b3c06541cf87c22e5a0e6c47d1565072e038862a83930abc61641c797f22fa20dbcc4313a506c61548c16834f003c5c141a38c92236a028c3e100a1009e0138862834309cc1e88270832f1134594418785321d2a0c1c989136506062f38be482ef1944499417583ee30ea0b9c6e721e905c63738bf482df0acc63341398b7a04e20b5c02d0ab905a633087cc82ab191c61a4153875617e20a8c66116bd05261a2814882670e7c53940f588d61192079c4f301e32424293887a81df10d41f640ed8db61a22075c64b05e20872074c6190c3e12ec20083ff0c921452065c4b701e2032c65240e789ee23aa072c52f081903262e182a4812f0de43cc82a4812b12fc07f80fd001e1184055405f89761192024c1f703f2065c02f804902de05d40728133019202542fd85ff0baa2a1404b8a9106ca1ee44a1918903f207f40fb89eb0d723294546409783ee07e40cb80e50266017c024817502de032404a85d5150a1afc04b87930c721a8c13f4097879a187404b40c9879a18743bb8c85012f0a9432188d0812b07dc0fc819701ca04cc064805f009205bc0fd8175145615ac0fe89eb0fb207b407383ad071229e4074809515221ee44a288e1096e1aec546409581921f640cb805f009205bc0ba81f703f607e4515856b01ce0eb40728133071229e40748097100e0ec40fe89eb03da025454180ed01d629da076c089051103a60fb81f9079a18742d785ad0b562a445418a870d8217440ea82a481cf07dc0fc81970192017c024816f03f605d4515856b03fa27ac3ec80e7121a03a453b8361058e025c30185af0b5a2a44541869b0daa2a3204bc94703ee07b40fc85670f72025c54840e983f207f40fb89eb03da03a42b384b1096e2a0c34f8a8c81d307dc0fc80ec81cf03240cb805f009205bc0fb81fb03f205d4515833103fa27ac3ec81ed01d229dc07380ed8b5e16b454886a71505039e0cb81f903ee017c024817503da03243ec816f03fa27ac0fd8a2b066203a453b856b01ce2a44075c69d10422a32074c361058e081a073c0c9032e017c024816f03ee07ec0fc817514560cc42b581fd13d61f640f683650f72081c4a282cf058e23845468a7709621a7c54140e58192065c02f804902de07dc0fd81f902ea28ac198856b03fa27ac3ec81ed0f12175c1c680e5152216bc1b287b9128a251c4708207096212dc1638a83151a1a7c53b40e580920e3402f85d70f1203240cb816f03ee07ec0fc817514560cc40fe89eb0fb207b407285ad15061a6c3538a8d14ee0b3c1b088fe81cb065c02f804902de05d404b838d0bae1e2406481f703f607e4515856b0fb207b4422409783f207f40fb89eb096212dc541869b1519012606487d900be065c0fe81f703da07e4517856b0662012437786430f5603940b585b113f2234409985d7012e00dc25a815301d623841da82c7128a1eec53b869d1595025e02f81f703f2065c02486430f5603940b588d10266175c0fe89f90b620324517856b0fb207b427f805f032e03940b581f7162a07e402486430f56234409985d703fa27e40b685b10dde032451783310ad61f643118627162e039c07483e501d61a7c34d8a7715960db404288170306198c08584551602196404b86390e0a2c6a075c1f703fa27e40f68b2118fa12dc07740e983ee07e40cb80490c861eac02f80e502d6234409981fd13f216c437780c9145e0cc42b583d3079a0f5c1e280e916360fc46e28b250d4e279453b8085197503a608681570a0a233441b40e783ee2c5c58a89ab03fa27e42b587d912fe188c3138033006a2bb43f888cf02a203a422f892507e2233458d810d0a09039602487ab032e017c517897f03fa07dc0fc89f1133229fc0b980e5006e2af407385ad0b56162455f88cf036e2b0a073c05f032e07dc0fc8a7f12fe07f44f88a2f01ca05cc4cc87f1006e00d402486430f56234409983970bb21bbc06483310ad61f640f680e701d224b449788e1040e12c425b8abf158e1a7c34d8a9e81d3) (ReplayFast.packedGroup 6 0x1fac2d645fd87c22aea1eac42d029e0f522ebd0df0e65162639b85d70b12041c2fe87fb00e620063238e828ff7191c7d345fd8c8e175c2fe86470002175c3fd863b1fcd079e0f380d88edf07143f780530d260d240bd82810b061dba2c4c6470b111ff600090b48b13175c2c48fe48ebf07143af47fb87c200143a047cb80ea39fa3d5c1cf0e811e2628084388baf1eac3e581050bae041c7ba807303fe0f843f887fb0f1219147c647cd9f22040c7dd47ad9d32041473646798cf21cca2ebc6450ff61f2c08383e10bae1eac3d681ff1f6e3d3403982eb0fe2120c39987cc8ff7175c322864320551f2e32285890bae409a3d6c6450c7640a23d5c5d70f9517fe24688ee8baf07fc1f085d70bfe1eb408387890f86226c3f8807301023caa3c4c3e10f1201cc3fe83e103fe001431d87411ea51e263d6810703fe0f8431d8fbd0e821e243d547ad83fe16241f0880110ba1fec3a087ed000a3d4428087ac900307fc3e1889b0fe23d44040c2eb01011ff628087b28ff718ec81d40818a02045c04083ee8bff162439b85ff0e6e1f8631d8e9a8fb339e40838e988baf07fc1f085d70e9619e43a0800500e601c43ec87ab8e661eaa3ecc5890016041c0af8efa8e97190c31d90428baf1cdc3a585d70c7a3a723a5c5890e6e17fe33c8e990e96041c73c45d78e6e3a6a2c4c6450bae16243238fe08b1316242eb87370c8a0f8474a8f8d02063d347db86430bfe40aa3e6cef7004e3fea2ffc4f70f6516262eb85890c8e17f63228fe08b13132c384885d0c8614a408c85d7080e002c00482030c8a40ac17c8f4d069a17fc27b8b4d05d617f45e18e31048605342c4856f00d51f2e39b87c98c8a3a523ddc0730d5d175e26585d68dab13d436a47b7894639523d8c4f308651d2e39b80010e661d2c3d845d78c76175a3daceff004e400a3d9c07303fe0bac59d47018e023e523d5cfaf004e3b6a2ebc7b30f6a1edc27a87370bae0f94321834d0c86191c7c982f920863f9c08182eb1f7a06e43d547b79ea600043db47b980e600123dbc3e11e421d04081800500e63caa3dac5ab08123d4a3d9c7371cca13d474d85d78856175a3d8ce87004e39523d6c2eb095201fc08b47ab833e2aa20dcc1b906ee25ba0afc70f0572128c0af40f581ea31aa381c4f50e05175e2eb85bc8f5342d4002879388d6232c47984668f1301c4002478389e626c23bec0730fe11dee87d86d68ee3168423446798856437c44d86788edf11a43b6c2a3091a01ba241c48300ea0714246908720fa11a442182830b0609fc1a4817e8ebf14bc093418590ce08b2055c48515d2279414f86d9166e06142f486bd015631142d445d18b4e11a2241c0750ebd069e24181050c6a002c2e8846909420bc428484e50ae6069a3afd07d070e01ba3acc0750fe519ae235866a8e9710ac03a8707046222a43a1c46b174e1b5a3a0c42b1152227433cc6d71752237a2e2cbd90b4211ac33c40ab8012120c23385c50155009e00580268e7b0f845a1473b89461c3c15c84690f421b3a39cc24904191cde57484a301291cd6000860a8e67092442e88670e63082c1c38b4e836b0db40da4725932a0d6a1d6c48d07591c2e120833504791c2629490df11920e5c2f146838016128c34184688e0f0f845d543b1a16a232c23583b11605076e21584f303b51c1608c81088e0713cc7b6470182063efa36ac4f31ea91b0679081031e551aee21586b989ea076a192c1192221055e0918127064a055a357c0050d2b22a446583aa8d0b1a147d340af829a0452013cc270c660ac40578027188e013233dcae30cf51a160818f808d071c3c15c868197de037213bc23d04820cd413b467f9fce092c7e9434b849a0d2a33ec06700ca109412188e28cf311a4335c48d15c9199631e8efc8cc30bac27b86088ba311842e8462d889e2d522fcc485037b03dc00484670bf206f21dac1f3076918ae4348b4c8c13045457d8b4c8c0f2094848908518320a32302c42d1865180e8578b4c8b5f13cc2d74601885a1b5a2ffc14f0bfb13dc1758433185e04522e8c00b0ba117ee21683928bf3171405245d181ee17442f680d6834f02740d345e5849a053c21a80ef04be010a2e8c00b0ba1178e294840e851b0024175828c875b14a41d645d9857209f20b6c16d022d175e24683928bab42cc07745d181ee42240f3c0d7074e079a204c529085616b4204889f08d6234a2dec4f5054d16e625182a681eb123407a82308b6b13d421585af87da29842d6c529081916ae27a82528b17183430b85528b13154c61885ef08d1161e17883dd092611922b3cba10df5159623484650bce17042d4456389320bc2051c1f903fa028a2afc77310b9157623285e90b5113661bd84d88a5b10cc21689348a3306cc36b447991521032204c46708ca160c24684d521761022178c47905e1145e31a86330a2d14163cd85048a2f14cc4ce84e88a0b0de41524503849a310227fc46916ee2fda26ec2fb0616137226fc6190c3e146a26ec25d047d13365d88aff023a294a25bc5ed03c912ae2558b0702362962255c121023e28e21c0c0a50702029a0aec15d14ad12461d381ea891f090c11d44898a6a0f72239c2b3036d10ee35e86ae887342448428625041a0fb433586fa8853226c464840b87de0a4485443f58506270a1edc49b08d224c423243bd83fe)) (q (ReplayFast.packedGroup 6 0x4da2c3c2010b0d0e8632c83a091a7170c2d447318e624112457d07121221cc243aceff1dca22bc72a43a1874221d2459c0730f530f7c3d44893853a0d4413f487b8db61a2a38ac7bd0e2921a6277909490bf090c513479b8a0221fa3bec4850d611dbe14f86d913ca12143cd86b08e370f7c3be47158e361c54167876e909b0a7c24286ac8f0b1e1439648478f7a1c6a41fc35105f5206608188189043053c09248198b9e0a6404d8829101f0f141e689fa8137002404d47fb8532270a245c29f0915057608c8033029e057204dc5cf05320f341e9809a8f6b01cc03a8e5a8ad7170c35441d58ad607522a4c65d00161ed420f842308d211942a481aa894b13cc25245cf80120a642e747d989e623aa3dac49309321e4c1ee42ed878a18741e6835b05d91e4e240859708cd1dbe2bb85128edb435485787308eb313d420545f980ea07142fc87ee8e0b01d40e288470fdd199e7e081031f2d199645988a1017a001230cc5a70a56119c23588528bf320bc09343a189360e822f9c6190c2213042d4846289c70d6c02443a589961fea1d0c4f518990b9e7cc81031f850ad6510849d05ce1c8a14bc0731ca909ee5cd8e5e84bf053c07089e6844310d412580ef04be0e920ffc2fb056a0d5413d41b7920e096411083a1043d062e0c5829701450456100875880c710945a240278b12018c0138f4e816302c408181051f9502c67bc81071f3d009e0318589004e18ec81940278b12018c0138f8f020a40c427a86350c660f944498b2d0c863f8c1a682f905d610e44618b030b06119c214846b0d2e244c33381dc80c7009c03186c1004e018c40c86430daa045403a81fe80c702c401380630c76205a031c02701621f3427a84e300161e4c2fc8103109a0bac0db85f30492244c7d7887f00c517e6013800b1a660f6a0dfc2831701018e0318fc0816323942fc80b1020a369400583da80c718d4319854f00c60c4c0df460989ea03bc419889c836f138c5a690af036d17e627a81ff90d2138a058c16509c607fc01381090996190c41085010f2602c476744e389c6191c79a44e3804e138c323868489c7191c01384e309ea00043c9887b1dc9138e323883889bb42141b0c00110bd0a5631a86330a9e1d320dfc2950ea1018e189854f06c208fc0318144836f13d441f40b180ea0f7c3f290850161069e1ef82012169009e32381a7004e234a0d3c0270c8e002c6b683da82ff3bec0838eda822310d411840b18c66002c1ef90b507da11ac212846709c61082055c2a305fe274a04aca0f01622c12013c3df02fe02ac0138111012a044401380ab02ca04640df8ec0822b1e4c76040958a021e4c3d98094822302ac0bf81ff07be2eac03a889d0fe2044408a863b0e663d4a08ac1ff07be1f9441287f110ba002c00482eb0a021ecc5a690b507da0454121824708d610940a6828d00d637ba088c1ff07be02ac01381110c66002c687876d1e7d009e055816502fe0f7c2c480591e9e14043d981a71d2e01d477c80270bf23ff47198247029e18220d3c50103fe0f7c2c487b3216a1fc43f28e9708d62174412828c815705fc055880f036e162447281a6836f140417581ff07be1fc43f2907d216a2174412846b022e0a3404587d8834f3ee4083903082ff236c1ef811902fe06dc0d384dd03fe1ccc47287f089bb05940df86651dfd069e0db817f044a1c1446d816503fe080c1ef8589206a13747a78da111ce3be43b987f1049201cc74b81a71c66120e21a83a4834f069c0de41b782fe236c0ff83df00ea1fc446b417f82fe190c3da417f82fe236c0ff83df02223cfc68781b682ff1624449411180ea07fc1ef848302fe04443b748e7a06a18f481948e580160f6c471c49b035e11a2382c70511b506de0db816891c3169c4f248db909a041c05586432079235e399874a90d307fc1ef886891a716247f148d1a15e21aa467c1ff1715233600080048157191c05548bb8b4e119a157c2a9055d1cc61248730915f0bac84a484d8c863efa055c0ab109a22ba333c6fb0cce2f12457c49b054d213632186d4815702ac42685891df23f8c31d802720663ff42148732909b162427988928157213400084cb07be162427a86430c7602ac81a8fe320663a5c175807108721f92449c643206913762c48ffd206a3f8c31e873320650abe15784dc911f219c1154889801232d403080a282ff0f7c03a81c50fde42d4349846b08ce11942c1848d02fe27cc037458789ea161a43dc3df175620fa3c9c633001621122c3c07507be2eac3c990b48ac7158c2ce85950b0d21d60058d0f07b521a6002883e812b025472a486380ea08c2427c0751df121362c48f4e90970f7c85a48478d2605fa41fc633001620fa2b1c4690ac6119a222c539088a1082422c49d144225923b6c965036f1db40db483f9196227425245f389ea18cc005889b1192129647883ec82d311a40b48464837f002c252870f037e0ae406e839d0be505a623089d712c605a241dc4430a72108241ccfe5020a3e0241bcf8d020a409a418c4f7215120867ca8105207920767c9810520751c160b2870487b30ce41ec481b9f1a040c7db47cd8f9a041c0828f7490333d440828f20902f3e4c0818fbc902314a45c2480f9ea2202e0838f2a901309e4364480386ae0a023fdc16502110c960b283248b5b10ac2d647eb87c2) (ReplayFast.packedGroup 6 0x166c125915b090512ae25584cc8b570adc2d547db8cb60b7436447d78056050227fc2cf09fd1f5632b86ca8f7700b41ed47b98f72402c80784f71e811ee63dc891d1e891ee628084f520391ede2e0846485bf0b7c07e47b18dca13aa3cec0a5097e03345e540f58c7603d23cdc63b0db61e3635686a90706172415247858c6e119c27584ed0b8e13fe2b684fe809f10c402745bf8b7e15b42f383dc8efb258c23d809d08d11d0e20184010ada256a396cb9307d51c5623f84008e030b84290c6430a411b4e32e824e8c133b140388e688be712ec2f9420184021822363c3e10fe107d63ed81f48d830f8463542138dd6084a0f7c7d503dd1abe10088328b9f191c2e744458cba1112345c65b17b91a16329883a81db18ec07646678026209a0d1c6e503450ede32983b686d3194c1b4418394da060a160c57d0581199622181aa8c33127c23445e585aa1b222d5c2ad05f512ce34c86c88853190c8a043e9886a09344de43b38cb205720c5c49b22c1005600a818a87432ea41f541b78c8206da11cc3e91185072614c827f0d5a1aac240809682bb00a442240f78f7a1ac2002c00501ee072433383a102ba149c36084f504710bc62938239886e16f207ac6db0d0d026e86f8742809b0bac3cd4005804e013400281650996042414c809b0b562062026c5e509660bc427a8027000a03d436f84290cca21740268feb072a3f9a026c027000a1dbc00087070996059408484f50dbe002c02686191e02149c1d9404d98a6309c158804d04fa0d5c141829304160bec1218309047112ce17884f501ea00140b280270996195408486652282314c3b784b30c311996465889d0eb1186600087ed0e0e21d2259c00b184e12ca178c027000a03d436f83df00023d5c3b785270f76399207ac1c901ea00142de848d09ea009c3b78b3f0002401474f807305e103d6002802707be3cfc000876f1cca01cc07a86af0856149c7a9860b825e3d5a2f2c3a11e9e13d4002802709960f947f187a90ede1fb474b909505c20bac29090348b571adc13e409b8136161e14c87bd0d551486371871489670ac44784437891a2d2a205d07320e21b5c42f8228881311a43ce86c681eb01cc1ef80f4876700143de8027228220ac23584650d6a1aa2129c7af04a50c96465889d09e6102a129c2830d6108ce000823281ef03dc2d580f7064a0014013870904a6102443384f31ea604bc7ab83b31e7e195445b8f5487672284151806917c63efa07bc00501ee0e841928f4f000a3ee430c903685cf43543d442af80021aba146c6e3220506f600081bc8393001407bc02717ad001607b800505ce00147ac84f50742094c81c41778ea61a32002c3a101ee00140ae860b09ea000401385bd091a128c0e4896b05e20e4c212842b102e1b6c4268a5b0b9e1a143d490af02ed072600589010c5e0acc32d8103050234cc2c34177804e193c31c86db0d161a1c1218b4d04161c0414186ff0d5505767dc81031f1d02065748e82800b182c27a8253000a0e847f183a11b42009c2e740058c1613d412980050232182c1d08ffd0cca0e846d084cb0232042427a80270016197c47f9035010240cc2f28e330f5242bc44984a9055e2e22040c3a1004e23fc81a82eb0cbe36842658119021213d40058177085221744898b4d09521bec12182830ea60724344827f05ba20fa002c60b09ea094c27a83a10852219c48f87332066001481b852b060608b439682a30f8a32ba002c20309ea0e8401384cb07ca40cc3ff9035069a0be4002852105d640cc32886db178a0a3421280810d0e1d8c0ae428d87da2e5444c82430e3a0ecc0764081896610dc8be86d2800b13d400083a107be214c268846b1186232c4129091210a001414680811d2d1b563ea87d70f19199632d800b12022f741598281047a0d5443b460b804e182c79a8d0f0b9d182e00586d51eae182c79f865b12020acc31782811a1e161a305c0f7000223cc360852902320f7c181860b0d063b0433288cb12421e1426a46658fea4354332460b8d820c0c000802707be182c873889121be41c47a9840d0456193c36d885e8dab03dc36088f3004e32b432b8f5509e61ec440888c5118611ac8399091210a16b41f68f53084a1b6c3458b490d59161e1aa8bac8763149c26842f189ea0f7c0e783b081ef0bc43be86d502ca00041928db5200e3e647ac84f50b0e16f44598f03091a3a841c98425085a38f45d980f68f532274465840a8efb1b541d090388dab0bc40b280270daa1ee427a858d1606230c84283ef08d6239400088cb0e0e05943be46d591ca16340b280010daa13d458188c31196421438383ef08d61df60de8027099616f423387b70bd2234c3be46d591ca16340b28001004e3cfc3d486d512723d5c29390bf1856123446588c915d21c1c0de87331d3623bc72a47a982ca000421487a90e6601d47a988ef1d811ee64078f3485e3059448041bd87be1ee207bc00b01ee06f417884a103c6035a3bec29f0ef91f6600087d8836f19540db4901801618bc159865b0502239c12048ff8dc23302472c8e511e70e847a748f180160c3c5d648ef85721c3c2f88725195d239e1cc835a901f173c14c880e91cb163458188c3210a059426584f500020e8401383ef0b7a11ac23385e90b52170c358829f11663a5a46dc4f50f51235e2f581378db6))) (q (q (ReplayFast.packedGroup 6 0x8441fd8b91010a32d2030c0c700c236740b58da503f607dc0168065028614741f188cd1196306c26840c780ca288467281af00ea23c46a9406182d636940fd81f7005a01940a1851d00c2123402d8c87144233941f181fd03f204c465a8a5b01c21fa448188150b06031c23382a3125a09f2032c061091a016c6438a2119ca05ac6d283e303fa07e40818d0f1262354c6ce80750fd21f940988815101a32d4070819f018e0e1c046406180b6321c5108ce502d636941f181fd03f211a423281af08d601846ce8131196a038403281031a1e1f946a9880d033e023a032c0611b3a1194016800d147e0fcc4eb406182d6369423481af0b0600b40fb81fb1262050c28e890280b7016c03089c280b707f40fd805b00da10940fb801f00ca367449881430a3a0df417f806104fa0a8c6c38a3f1b4208b4865840c80b707ec0fb801f00ca3674498837d001a018413e83d3078a016c1178721062e1944025910880cb018413e82a3003e188c30a81fd03ee07e40fd81310cce004c65a8da1001a019408181050486354c1768073042a361c36f822f120108561f0890d0451018600f81fd03f601846b6801104ae00340328103020a24c410a82ed1b3a199c5eb88a280c3007c31183d303fa18741eb81fb040624b40308d9d002604b40568645001a0194081810504de0bb4146851480c324b423284671a1e0184141801f03fa07dc0fd8931028608dc208816b00da369412184f511d21ea211bc1fb03ee007c49881430a3a0df42c18d0f1b4208dc6d2883b09ea236c2678d87039e232a11bc1fb03ee007c0a1837d07a60f341e285a30b42151c270835b046e0c5a498c105083124be0fe81f9001e0292496c09508fa3672492cd59123f345c0cf8cbc923b01d417e4811923a20446ca491d848e092c6bb490d8fe2219a481c3e3120506163f88184921741cc41f49078c8a1ac2388c6230c4e101c388490390561352480c551028923ce0be884310951c4622b8710846f0a041178237221228c2477c1f703f20f341e286eb09c223bc02448f183ee07e40ca48ef832a0d6a475c3e108f120ce419814491cb07dc0fc83cd078a06bc024819509d61bac1ad412988fa04a202bc4d700ad22360d787f08cab195444648db94ce1b7c17647d7a21a0bb2390c3d303fa0f5c0fd801f143d1b7e0fb81fb06261f5c2c486de83df1c840f748c597ae0bb2459c6491271228e311861507a607dc1e281fb0aa20c5c0a248a18caa450241dc6230c2a0f4c0fb83c503f61544419c3170056050a415c8cd119520a6070819f13d9205e41482ed8c2a0bb223cc8cd08f1203e1e983cd07ae0f146378cbd085a32ea3fec5290a5e3772352c52f09a517261818db081ab1b5c46688a881671fc442e409588d60a6404a82830166035220cc0051b4903566b681fd07be0a0c0fc81fb00c2321c0f9885d119a08c442f87fd1a1e082c44e8c5f021e00e44f040b3801600242e48d6c812b0a64141846b0c2a07dc0fc83c503f61064415883b0092065413c8095003e0df4352869f10661b2431c879f101d02561a483df03fa07dc04a8007001e0354514889114520f4c1e683d7078a33746a68d2b1a0e32ac0e2819f00a502561f2800d20f202cc40b809519ba35346bd80751a0e0bf61ef85010ff902561f2862307a607f40fb83cd0c3a224428d82fd114201d46818d6305d6140404a48a199a233dc2548501114120ee20c828308d606bc448883a914343241f7489187be07f40fd82310fca1094848886b00d900060008ba2809f000402748798002236a38dc0010e350cb6000832c90ef00045c54111800204422fcc0010bf1218e000886290eb00045d545fd800217f242fc00120f91cf6000873c8e0f000438347eb80021faa363c0010d8d175600085d481cf000407347f380021fca429c00111d5214600088788fd300043f447e580021f92425c001210d1fbe00087ee87cf00041f348458002424a41fc00121cd01be000806e89a7000426940538002014a419c3d307ae1964327883290770a646b6483384de28c2415c2991ada10645b4800f0d3e1a9401081fd03ee30a4141846b03f227a42308049032a09e451491030c6e08f4121820b10ba1dd465a8d0f20f6354a20cc00105320f7c141846b03fa07dc20c829f190e20ac6148cb510a23392415cd6d07be0a0c00081af20fe22b46c3470580021c1240cc42d0461106614f8418902f0f341e28be306b51066234804904f20a6414186a50d3e128c20c4811849a092c6b54419902211a424683df08d6205c20c864f103220ac4138cf315ca33b2415cc9315ca3232413c00110a120666628ae51979205e02481f703f2065440b863910321e7c36448198c2a0f1416186c8902f0f341e28657221a0d6a408c3e500360032407c73f058500ee01d89e6900f11ac118c00104611fc600087f08feb0004425467d8b060d2402445c983fa07ec33e44cd805a228a264c5c70a2911c63208dda874715b42e483dc83cb0e8c0a381e486fb007c0a0436f8c8e087a187c02122290b7e31986a88593132416f4263851e098c10f42c586fa04ea09ac13500190a26124842b15ca304436b8393113e16cc848820d06ce1b0404184af059211c445e8807051104e627b8b4d0952425408b86fd058a0dbc144911b02710aee15d830e847f0c4c015823e8907) (ReplayFast.packedGroup 6 0x444242807d14420f7c0368c6f18e630940bc406d812a10946ce821100ce01f41ef81fd03f601b408589d702a2123428e809f00de02ac2fc409f80fa28846724095846e003c4038d9c80cf367411b84851952084403e8a2119b2319400783df08d607f40fb81ed03f207ec46687f1113a217404a8c7f004609840368067048600446a68d0307d60fbc10688910ac213f41b382e3021e317c1428a2b13c2074c0e884b505150256681807d1b3a08dc235800f0222357c32982fd1ac6442445b86e505d901f61088d53001e08dc6ce809507be121404f807d0c8e028c10f821d00220b846468d17123e053c3f786910225028e03e8237090a027c65e8d53001e36742358243027e32340888dcd01ae09640518dd4827f367411b809507be188c0fe862703f611c4008845500ce0074676891f02f101f604f8d53001e0f4c1eb8d7300fa0df406b813f04dd0df6130800f1aa6027c03e8d9d046e11ac0fe81fb00da323408880d71b9909860078d9d046e11ac1be407d9b3a08dc242846b03fa07ec6ea8261048604fc6c78231048e01f464642619b3a32f4051813f846e367404a89c2814708446c7871b0606223a04fcd53001e36741ef81fd03f6027c466889d014604fc06b8479084a01b413081fd03f608440078d9d07be2334454889d08f2109403682430fd241c41c78051091a28744e48ce1130605e21c7c2371b3a02541c78d9888f336745a2823688e30044238413f9b3a003c23c842d190d035e31d865122121ba43eb40a39b3a08dc242846b0146203c11840a39b3a0f7c11b8485013e1fc442e88cd113a11ac02586230c2a028c0048ca105fa0fbc66484ef027e1ffc372855709d1028e11b8d9d012a0f7c23583d303fa0f341eb83c503f611c465583eb084a01b40338243003a08346508c9d18be05e204fc2371b3a0f7c23588cd113a237c6d44077812e1aaa007c1af001e329c514400f81ae06bc11b8d9d012a01dc00780a30432027a06bc1af046e367404a807300ea133c00780a301ae31cc234871114c5035e6ce84cf046e025406b44cf944628a223ccd9d100e08da06bc4a301ad05e610887ef0d2605e211bcd9d046e22ec233846500f2160c0d785a1091a339410883df08f2233446583c5079a0f4c1eb89291606340a259c52909a511e638289f300dd05e60e281790cfa0fe207bc64301ed10661ef88cc87f714ac48143f9838a308c4254237846e0c746ce8467035e160c6d2846507f20fea208c8cd06490fee10889030a52126c68b43f987be20ac58143f3820e0fca11bcd9d078a0f341ad804905020a8c232848d035e08440fe81f703f60f7c6a9806f19ca30a45108d871b421b0410a8425085a090c11b43f3883236721c3d0a90dae13bc460436f8d7a1ab2007c00f06de24ba1bec4250461035e0fe81f701ae001c051436f812a028a18ec10714a90bce1e780f484af0a641b7423780da321a085c3d303fa0f5c0fd827504de008c008806680f307f40fb8079003a261203cca21021601e2109c6e70ca24422085c2b90f9e09f45eb8657096501e66438da103fa07dc614804b0c4618542ab807910ce084408585c91b0d059e24684d2821708440fe81f718520f4c1e2804b063a36c40fe81fb0a5e284c52f8d87006a08aa03cc1fd03ee30a464390df0216084c207840d091a035c005821107c20f4c0fe81f703f20f5c0fd8b5d146600dc01c8a43149a09b43f883fb035e01e40b388f11951084e108852f1b6108460258d328217437c0fe81f718520f4c1e2804b063a042c0fe81fb1426297c01b840c8217437c0fe81f718520f4c1e2804b063a0f8430a81f9042216940b5810b0dae123406b888d042508460258a690ffa34f20b5c04b1a5214bc6b3410b87c207dc0fc81fb021628b451d81670fe1042e1f081fd03ee07e401b87f113de059c4fb40c78a521a52032d0911699018603987f080b720143f2405780ea2e5a025c62307a607f40fc862707ae016c64380611b420f84687804b0206041449885891aa60bb46d28d9d026232d4039819f0fd241cc02b89091b62236c0978d871b52117413a824b152d015e02589311b3a041408182ed00c236842c4800900b6321c311861d084a10c42018da90a2a228409788a2809701846d0805b190e188c30e80651b3a015c2128431009636a4350810b0ffe2a8c88986e90a29015e02d8c8700c236841f080570fd241c40328d9d03ee07ec063851d028a042c17f83131b0e1b04116859b091a0a8c6d486570d9e1cfc55140c780c236841f0847900af07e40fe80651b3a04c465a81af02d5012e31180610c2a015c2a880651b3a368402d8c8703ee18740fd8425086236a43ff863f1546145402580070805015e28e80651b3a016c64380611b420f4c0fb83c503f6151c47780c711d6134c2128431091a36a4234865500ae0c5c0038140818f07e40fe80651b3a04c40d788e514b6119c1fc908080cb016c64380611b420f84311861d07ca10b403280c709de146c37283ed112a227483988cd035e11a4276848d16c105ae47880731aa5042e1e981f7078a07ec41940c780ca01846d0805b190e10b468783e111ca233444e88eb0c0a14746d686e509d10196030862700b6188c1f284571b42321c2168d0f07a607f40fc83cd0c3a07ec6d2851309ea2b3c50d8a6b021600d45dc8b6d05e6)) (q (ReplayFast.packedGroup 6 0x152659b884d0d7a2ba229ac6e909d613a42c885350225085e0cd819506ee085a056c9e515d217a424280170252191407480ad0aea44cc08940bb817608a228cc4310a3221b22a2c47d1f35146e3a2894c8a1f2c340214135832a04d40cc44ff8d960e6407144fd886a09341068b410ce5138e2b383ee899f14744a583ec896b00b42a78313028e05243a64489886a093439643a1a1be226c1d086d688e318d42d1847109d90cae4a8832a88ab151422a44798df618941b040ab815613b2239c49508c911c631a85a304b213aa05dc0bb0081115631a84ed005a02aa224c3e300e61fba21bc00b000e11841ff84050c6a13a42c8809c8147119c00586e9179e028a217c01f17e5108e1b988e688270d0413643f986b60e6c13e439987520b0a19bc7bf066d034620280d107f905e61cc817886f30de406b43438686035a1e7c35701ad04d61ce81ea825704ac09a406f898a01ba08ec57f068a0f3a08dc3f9023629340908a468237046c08e8b5a87f32bc451b811f15d50fce1b9839b01ad055e15982810cb61a2c1cc815687bb2f6c3228ba5026204a21edc50702250f5e2e880690b4e21021e9c413097611721e6c13108cd0f161f0890b12110496181852f02490e8e327863b10f50e3e32c842e86fb15ec25d811286eb077c0a043718cfe091c126900086d738c42158e3286cf26a419cc431086a409210ac24704290c5e19c831683cb07940f4436385d639921a7cf5305d6410a19bc6db0d510c8e0cf83f8806f050c0a58579006d0c762c48638862b08b4432812685f707ec006425da1562d8c277843684b7096c12e80d685e7388c176ce3905d6382a171c4b908921002157d0cb081d0a161d78595022509be1258c40801f003c2d54269801e1d0a130c00f0745096600784fe84af003c3c24237801e16fa10fc00f0f750846007877c8413003c33241b7801e06da0ffc00f08e507f6007854883f7003c2e741f9801e07fa0b4c00f02d107de007856283db003c1ba41d3801e0daa0e8c00f07b506be007850e8357003c63a4187801e09a20bdc00f030d05e60078c3c82d7003c4bd4167801e08220b1c00f0645055e0078bac808b003c0224151801e164a09fc00f03550276007809c8263003c3144113801e0f7206bc00f05f502ae0078633084617a45bf84e90a2e0dc2051c00f0dd211a45bb84ed093e122204fc00f0132119423483f10b7e106a04cc47508c902560078029083a16fc234407988fa1914003800b17b61d3c200406f81322fe2025c3df09ba0fba01bc33702c5003e01b831d1b4a012c007406d87c20aba007c00f0b06292c234404b87c608440258529055d019e32488fe8097277401b81f703f206bc0ca8a511111003e0338da10a3a062c01b800f03f207f40fd86670a3a012c1e981f707ae0f14003800b005e065418a806d04ea027c12b80aa80db18fc329843f083611842004067806e0c746d088e300cd01265198ab4806f01b400781f903fa04c401b8ccd1ace01cc06b8dd507c2044c0fb8c29009100de00781f903fa04c4037803700da188c025861501ae155c10881f703f207ec4928981131604744cf403780f2035c00781f903fa04c40378cbd00e61fc404a803700da188c025861501ae155c007861d08fa2e940d185a8812b217406b803700de003c1e6861d054a3744322847d0d620a0c4aa8d730952345a037c2110a5e01bc01b83cd078a06bc2714079801e07e40fe8131099e01b406b8d5902d601be00784d3091a2f6a01bc06d01ae003c0fe81f90262025401b8d5902d601bc0b3877080df01b401b80d71ab205ac1f0800f03f207f40988095055e356a01bc079001e07e40fe8131012a01b4311804b0c2a035c2ab821103ee04fc0e28151006e01bc48f898a80df01b4311804b0c2a035c2ab800f03f207f40988095027e05440518037842207143bb81f703f60f84383852f02f21fa446584d311d617e4521882d091a0c043b884690b061c1401b819f021a1344037403786c607dc0fe89fd03f6290c01b85690422055c41a8881069d054600781f903fa04c404a806d01ae37541f08112827f084400781f903fa04c404a806d01ae33b467d83e10a5e2334269848d0ee21a546784113999a33ec691819f02f1044637584e48147035c6ac892502f233b204fc09f0145042e24d8bda81af126c5ed800e813f027c10840ab9022324c64082491905028e10881f703f62de204fc09f0242047c882409f842207dc0fd8a4d02362bc204ac079145101f648585e280df003c1e981fd03f20f341eb83c5026224aa036c00f0c8a01b2024c00f03f207f409883cd078a01e41ad804904fe160c0d78283196a354c02583d3078a0c54037819f1a1d01be1f0884b10861a3c10881f703f207ec0bd809308d6119424684d3024229f2036c31f1189003e036800f03ee07e40ca823708c2003c18e8d9d1b4a16f4687406d87e6003a033c9031b49003e11b83cd078a01f4007865304c2442403386eb06b6012423084e10835019e03e800f0ca6019c45b82ec80cf019c1018261001e18ec03e80d70ca6012c311861507a60f5c1e785550d1a0da40a8826c80cf0984007807d0ca6188c1e9806701ae0bca033c07d001e194c40b8d6c801f019c11b848500fa28840078d9d07be01b46628cf302f2067c68e406d80ce367411b846b001e) (q (ReplayFast.packedGroup 6 0x51a0f1c1e3177a2efc3788bc083c708fc0f18c36847f1bd437b8c3e83c71bcc61c41b388061324200418185b20d0a06ec64d194e128c2e0842701ba078c2d4414980ea394a079c6330d921b2c055c5f50585013640086431d3a02ac3f0804d0c8a3a5407981491bde008c14a8e990046191474a86330366134428e8421084a06020d9c6451d2a230c1b18438830325dc28e818a8293191474a80f3049a03bc0c08e990c8a3a54077889520e2190c33180270c6a06cc73684b50292243c74341b38c8a3a5421a80ef112a226446390710c621344021811f0b3607fc7434181913a0a54017876d1d0d03ce013863509de13cc1b28e988157191432187e1009a009c31a8cb719663a7474a8e9f0eaa08fc74c84551cda02ac6f78435049a06cc27e850301e619cc48b82e905ca13bc27d84f9060223dc47c84eb09d21dcc44d90af0b42147402087d310da3a8439484b1058e1f1c14540ab8c86191474e8e950156140473240ab9d3e1f843218e9d009a191411f8e9908aa009c01180ab0a3a14fc3318517065e1d5474a83df040618d417c8e6505d61e245e3891706c2060426f82610e522f343e287790f4a3a8211fce951d3a18cc27985031bde008c2528e9d1d2a13cc489836310fd06ce3109091086a09341a58c4081e71d541958672809b1f8402687c8816b06cc441404d8c863a7474b80b5009a0a2474c842b0c6a18cc27987830b5e22543348e9f1cda08fc18982430ce61d4c624874c816b3a5c3e4804d0c8610ac74e80f31d3101363218e9d016a3a7c3e487e11d2e10ac1388913009a3992138c0270c6a437c44d84cf081902d63e48289016a032e0108156816b0fb41f287e11d2e37bc19c824d01de0e4c44a86310cd201043388271016a032a1f6c4ef0c6a009c27485410a3a1f8474b85e308d611cc29a432b804e18d447b88f51136116c19583ec85131f8474382490f923a5c33e8859112a082c46f8ba9051119f68388229054619a4839863308561b5c338848d10a9180625186008cbf035c0078bae899b03941818bfd0ebd0a56013865e8293009c26681490529199e893875a8753149c27b83a88ccb149c34a465f8a8602aa300c633057209f434c86ca87132174433838887370fac5d48600816702cc456437987360de206ec02501b9131619d83f2862b1f54099422f866a08ba12dc4c501f5036e31d8bba80df329c32684a30e1e0ae45f7827d00de036a0c2c25b15cd030e3258bec818310d44de40bf8d3209f205ec3e1017a0c540938c05105e03043f740bd87c202f4454840f018602fc0c240bda1aa073c05e822c8cbb009c0d5465596ee119c24081128aeb009c85582f516c60b3c2ba84a1022518ae2128b8c8c53193c7f34627893e044a02dc05b00850c6603a81f2804f1914013424184821c2c13b83c30631189603887ee8bfb091c5ab45dd8c5620c22c4c1050d05009e0138589204a175600581d08a7b0fe413f42d38b22044a136c071046108be169822f04d912d632f84b481ab0f8406a437b8dde0dea1c8c6510a790dae2ee839086730ce41b54095893a0252204c637081109c61ef85d483a709c40e945ed89ee17f219bc63b066d055e3178156850b167414245718c9e15c22d2c01f0b49152e016854a85f705ec17d45c38c8a4272154c2a90fb503d632780f484c700441314471820e11c222ac10508a914162e185048577196c15d4445804611120bac18302e90cb61f0832c8b7f0aa45d745938c721bfc354450f8862092c28788828aa70f7c0a785928a9f457411443a987c6153a134c00b0012194c134423d8aa608da0bcc65b00161a2c15989c3047a1c2c0bc8280873b00147fd437b8a6213dc280902680b340d402c8fe286e717b41ce818f03d10cfe00e80dc808b16fc1b986e30c861ef4389833f06f60a4c06b83570f4e0a041d480448a3717042f3811280930124090ca7d0242047c51543738c861b8c31c87bd0dc60dcc31287a686e716fc37186430f7a1c4c3558373067e1b741e743918e4e146c1c846258c861ef435986aa8c4717bc72082491c550c4632e854308350c2e188830b01ad187623e8645227204a2252c89b119212922d5c6e909d9094e2d582530bfb2e64254409b87be10ac2fe809b0e69185632380148c0b0ae413e806f01b1180e30290c91699013e1f0804e887f329c3d1870e84d310fc134434f849a0d3a1c8c727072117be7128ff104963f5201dc0e521be124a01ccfd51fb610ac7eb4035806a00ec50d4035807200d453545319ea23d542798f4c87230e4487c451b8a3614c22b8c56f0ae203d22a9c6110c3e154a2f1c8df14c222122e7c2eb10fe092430189148b93425437e87ed122912ee23a811287e32d8c38a90ab09760fc22dfc6e30c86211a2dbc3e306c101f61f1807c89270f8439a40998926026224bc1cd035e125c5ed40ab8c6a02aa2d5c4f705d62e7a053c07311e502960528beb014d153631986370e3114f637087610e9a14f42a6811285c7125c23242698c7e108420f82e30c7e09a22d2c1050a6e05640a3459380b600fa2bfc589001915a62e381128acf10ac48445638dd62522191c071064515862f685610b52034c3db45618bda29c21b6c07307c223ca0f8c5b7010a0db40f8455187c61fa2134c5ef04d1153e41584d08a97152c24c841c87e306bc1f8859d08cd) (ReplayFast.packedGroup 6 0x10c1f284770516175400680230412038c089858308d632b429c841b084a012427a8530809308e48544043808600bc265805709361594024404389361194234859f013e1564104811b057a074423e816902f63fec24d816903a2008c03c8fe1005e126c234858303a2008c1f186590766047c814876d0e66232c47c877309aa42a428e852b0a4a106c21280410ce60a54021833103ea069427886671209047e7018df11c820004399407980f2188a08dc49b08ca11f47c6410b90ce2dea03cc5ef058e0934806404989362f6c01784cb00ae126c32c818b0836008c2f9846908ca17042d4820901c500be24d8469005e01e41f2849b0cb211942e0804914ba144a024c49b08ca11ac0e88023043e05a4017807907ca19641d98ae9041211dc071809f009214e420d842502163e2c76a8e191ce63e8412580e1135a1f4a085c6590936119401783e503a2008c104847701c6027c024853908361094574846b00f20ecc085811b1c0e09b46fa411b805e126c232846b03a205a403c86590fa6225483886691d32046c4768b7b10ae0a5208dc7d3112a18c403880e10182154c1258f44821739247598f1500e203842a98f6881c7183c2f3845f0835012624d846507662ba42e0821f005e01e402b85d50cb216a402486cf02a60b0c09983bf1811012624d8465013e074405c869721fe1a6c104846b0046087c0b4802f00f20a8c02480e31f1638647d08b7b07ee1f4a071c1d1093611941048ae908d6008c0b4802f00f20ecc0718e35086a1f4c44a907116f623b4746807101c2154c7a240e38a3a0f7c724901b20d23acc78a830300e221447b440498766196424d82c101721b741048ae9005e01e402b85d50516106c212857b09221bb418d87171f220b841628193009213141f988fb01c63f943ee807f0461038e6fa8eb309123a1205cc0570936196436580e305120e6203cc5d5093619641d987e7071e02e408582190b3212dc0e8816900f2187c29982c1023e14d427484430dca0e3c18d802302f6068417c811b09560dc4179410b8172126c1c787e700ae17541d9846908ca160c2cc846b00f2187c08f8535084a042c0718ae90d3e0fac44e827f06923dd479083df014e106403a8e4e82170e64099828080f3126c234859908ca015c32c818d027e130c18884fe805f126c01780790216026408f843d08d206362cc82d2823f126c32c841b0a6611a428d84648217126c1c78f8c805f00bc03cc18d08fa409a017c05709361964017841f031615bc2a1853f013e118c2c880790225027e240809e805f02e4085849b0fce082408c85d50cb20ecc017802308d211942cc8591096e11dc29a81130a660b04274831b0dca05ec0d082f90956046c16c85ee8173126c32c8a5d08d211941678599013f11dc0894079898e13fa02bc5d509360ecc2e881d1005a008c0f6846908ca160c2ca805700f21514574847d04b606ec7528f5d1c7e3f1478280e1033e2564191407980ae126c0e8846508d617540f6802d0ba20ecc03c8f251ef63b540eb807505fa3e8a03cc3df00ae126c0e884690b0617540f680230ba20ecc03c8e071c4238441918ae91be901e60e880230baa015c32c849b08d216542ce802d03da11941808113058211ac2c185d1076612dc04f8ae90412075c12d80b900f2443434b87f681733da47988ec7086a218a03cc14f065601e41978f1880f30f7c05c85011d6a0c8c7e8405780f2047c27a81d10046175402b849b0ba207b4016865908d216542ce84650602044c160846b0b060ecc25b809f005e2ba410481d704b6080405c814f034e01d41a141a79bd6386c03881a68173290453780b913cd080627a82011dc637f41108ed884030d0c039827a823f01e402b849b0ba217540e881ed005a196423485950b3a119418081130582160c04f802307662ba40eb847d04b6047c76e8f091cae11244638830823f047c70f88bf04be39ea08fc3e300ea0c8c1fd804d17ae3aa203cc1d100f2080402b849b0ba217540e881ed005a0f8c32c84690b2a1674232830102260b042c183b3096e008c0178f411c1a3b0c7968ae9041201d40e2825b1cce3d7c2a888cd01c2092c83888cb13c608ac08f84d48403126c2e885d503da119423583b304023af457481d71c9a0a1c03987f48403126c2e883e315d20c4c46681d10046126c232846b0412075c11887f5064a1c0c21a8e1280af126c2e881d1005a0f8c23283b300ae3aec78f81d708fa01d479484111e45015e24d85d103a200b4234858308ca008c01783b3069637ec7668ecb15d2082423e8e4f1dae015c03982008697126c2e881d1005a11a42c18465004600bc1a58f731c2a2ba4104847d1cd63df402b807104010d2e24d85d103a211a4232846b0b0601d41a1807900ad0d0e27a87f480af0f8c016805703ae232c4188f9c865f3c54181848280af00b40178f77114e015c7c4432b805e4074476891d1f650c4e03880751cc10c0632c861f098613043fb855508350ba61ef84dd07d50b96280804a85b30d3c17642c7848e17ba14ac24b0ce1027e32c849b14ba07b404f82cf03ae1442145c00703a1082624d863b17a604dc36d828904120e6420490fe8413126c09b82890c7611a423290ff04121cbc07a4289893617ac23442718eca09ac076426188fa18745d284052266125c28a423f8af2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac4f4438385662f4c6578973180d0de61bc8790816b02d4436436b8056055a0c2c35303090d960138bd683271234212819286c721241644361852a21721a7d07120e61f3c115822905fe0a8c0b985ff0d9d0d2e374910881670b2445782d08007000c059405b8006016a18cc00306310d1e00186248663000c1da40a78006029a191c0030645018600180608003000c000432f80061c12195c0030bf1045600181148643000c43a431b8006217a189c0030f6507ce00181f28623000c3f4430180061f9217ec00310950bce00187ee85b7000c1f342d380062112168c00306c10b3600187348593000c41f42c18006233215fc003104d0156001805480a7000c0294177848605da15ac52712050abe00183bc80c70a0c1d1806301b50a5600187f0829b09240a6426d8db618ec3cf8799216e32ba12dc1410bc2051a120c8c70761046e293811a8473149c43841ef8a5207ba103c52b0606208443289c883eb2dc4437892683cb2464395864f0ea607920a6c00308dd04960a6812483df053c28741e5a0e641c42068a4f0455074600184788387053c09241a98c7a2fb2077c0ef07ee2dea0d3c64b0029064e07a81370ea6208a0b4c44f03e9011e32b87cf02e215dc0234163897215a209fc26d04fd04863b184530d0d02f618180bc821f000c15f40d3855e08aa067c1e5028503160f28036810f1ba427582590b5502162188a4916f5017e00187f2808f1d1c1ec87508007096c1ef83e307c204fc0d3904f008e000c09085c28007069c09f83e307c2000c7e5825b07be413c0e88085070a1ebc14180471d56043c02f87770f7a417c232846702c609e40e680cf0f2a3fd45578f61033e12a417589a7133625644c5899f10b61724258871d0b66156c0f786f880bf04fc1ef83e107c6069c827800304b6119c0e688d28007096c09f83df07c20f8c0d3904f03a202141c18385008e0b441418eab1b92371c02f800317b61a740b18f61091a033c3628ff504f205a40438f0d07ba002400981931c86070c1d380e10f2e031406b896912e225f42dd81a910260c84257838d08da424445e820b059a081a043cbdb0c8a034c60f8260810b04fc0d383e107c607447558087010a0e1409f81a707c20f8c1ef904f04b6241a090c6bd08c9021612d8084810f011c0e8825b019e1192023c27d027e0f7c1f083e3034e413c12d8047025a017c0e8808712c2096c09f83df07c20f8c0d3904f03a2011c755812d1c8603843268f0c810f04845fc404784b6017c4e0813f034e0f841f181d11d560f7c8278645008e170c3568465070a2644043896105b612fc5fc80fd00260982023c13f07be0f841f181a7209e096c0b18b89034e04fc1f183e11fea417412d805f03a23aac02390110c9a3c34164896101c2032c72141d1827e0f7c1f083e3034e0b1c827413f834e04fa0ddc0170149068e24a862682a712f45ed413f856a017c12d83e108ca054c09f8163016e0be402c86bd137d054e12d83df07c211942338591204a0276324850b034602741fe40b78c8a170c5d280b70d59048625f8464821b15d484d40fb8d5a1aa405bc38301910216042896912b2022c4ae405f82a6096c0d382c1016e19241fe805f08ce07440d1856f031902de12d81a7052a0b0441e864d05460f8c1f081d116ce0a2c16980070012005c2328467020206ec2f484950ab214d407d810f0c8a23641fe86370af615f422681e50286090418d8fb9050214140998239021a02dc0cf899f02420dac4cb40b787c2396405b8eae85a70a2c1ff84050c6618d401384eb09d216642b7809d0226131c36542c7802e0f72162c46508ce17a424a81ae8583096c0e8850702010af6004802708010ad612d8bd8852b069c0e8825b05130a24080428b8b22119a144c5070c5904062328467092a0632071c4150c66110205bc101016e038a143c57701e905462e383da8033006417d411182a204420ecc02503b109ee0098b6a84db0dcc234425f97de11a212dc47d02a70f7c0d38152847b141c0c6423987c239a47b28e0f1d8a0384080410d87c204344ef8f671eca1d547b1410d821a261a119c023218d08c64ca881e844311fc08382168433197400b800d082e2d8a104c58b08fe005c5b18467013a08f41ff4201804e003205cc107017105764ca82c281c7038c4d7410192da25d4378897881c726dc37889b8812b0264014813d093a057439182b5012a179c2d38b630c66038c458810083eb112c08941e78012009c20141d79f1e3be40e28fb883a30f8c1f09030834f0f8c01741a58c92005c1f8410183ce040450b83c3126d062e23d84ba821f015c08740858316021404389ba8317266c044898e821f0f841f19031021e04fa0b4c9cb12ce021c4cc410f82d211f4087818d08cd043e23e864500be135c12c405f80be0ff2086c9d5021e04344e282c5134d05a62b7856d02d2191423e83fc82d304fc29d804882a70f84812413f87c20f7c812411f8e46170409e40e3805a12742a5847501c6107208dc233110e0f12071c53b022502e62d1825680af087c024c057093611a423285c1005e132c32c804307ca11dc14585d5001a008c10480e30b52224c08982c103fe05ec0d0846b009202e418d86970d3e18e413e86ed001e1da41a382e10b7a3d4c70584891e69012624d846908ca170401784cb0cb2) (ReplayFast.packedGroup 6 0x5a40348fb9093a16f47db406982d2015c797404985ba3872016c17102d239e40b8802d02d201a476d807105820aa47de863f025e0122034c02d02d23edc76d867900e23ef416083251f7e1ffc024c6651f81010e081870c805b05c4024802d00d20f94021406982d23ee2016c04902d23ee40b48edb1cf201c4016846908ce12640c583b705523ef2016c02d013216542ce81130a7610f420e835f08c218cc1fe80e3057a15e4062404982e601240348043204901a600285d10b4e024c24c835900d212440cd40939df23a5c0388005117611ac2e885a705fa1a3c0e28135033a06fc04941c58c1a17d42fb8c54809305cc0b480491f7105ce0b48171043e3ee20b8c8bb17021a9c1eb416d894618143264169899600a207fc02704c1037e5d480d481b311fc0b4838a819f11fc00b82190132033c07183cb01fe0e02067c1f70cba08cc06740c184960302023c07300ea3942014c0a900063f9401480471d0605b47f080d91c460074009857f04c10366001816d1fc201cc11286c7039e0c044338665100a3fac3738aa31fce0dc4218804f16f601043f5848d0546037c7c0802501b105b6039816d0f563f9a093c4930247232486f85270755043621683a08053011c0018fe51fc612740148fe10b7a3cd2023c0031dca0804178817300063f940868fe1002e11fc5b1830708ce12341288583217e42f47f5851d0dce011c14281710af60ffa086c0031fce01d4002842b021a388c1c58f810a5207142da85ad0b5e133444f88a51fd6188441781270246075433686730da2089c3bd848d0fed08060018ee502e604c40018fe105e2000c7f280750006073c33283251fd61ffc7f44173800605cc7f241bd81c2153a0b9c0031dca06f41c682f100ea000c7f08225039e0c443328feb17ae195c1a7869506e214742948e2302e63e0400989a5061a0c3c10041bd80063f941c682f100063f9c7728e83085601d40de88eb113a149c3c18feb195a3fa21c6c2f100063f947728e8300ea0e340b6c1bd0cca3fac3ff816d1fd10e367f0863f025e0db47f543878c520c721b6c1cf0cc90bc6001821380ae3f8a0b6c1bd06490436216881917521b02069c3030a5e034a07bc4190e81000e054800281d305b441840cd802e11fc5b180e908ce033408640458e0e1ea2001c0f7008a000c10987ad02321a0a109c1ed1d31000e02280f70006084c10a8e9b0e66437c23e81cd17b60ee41ef848d122237ba10ac64f0e75084e74a8e650cf20b7c74d8e9f0fc204ba0e9c2f11d35011600180450766074c7a88073055240ec23e8ba5025a160c71a836d13e60852022c00300e6074c154804504250d962d08ca6842740ec0dd9028808b000c0e9836500e60bcc3488f51071a148402282e110d1074e07b800303a601cc16086650552084c1e642e38c8a11f45d28bdb0b0612341c3421380e60b0433288cb0c7e04bc7ab863f025e11f40e68ba507720b8c0898583089a20c41fe84972091074e03982f30d220b041548213099640a419281d2842718ec09783d900e60bcc34882c10cca132c10984f5064a4254380904887b301cc16086650c76182a1c2cba517b6160c24690be85e33a7c3ff8e9c85bf13d417840f7800603dc1ec82df1d360e1472a43d980e60b7c15483d9076640ea1ecc2df00e6073c33282a9079b41141e2c64517ad0b7e16f8e5505be0f141d98e98878b0b7c31f812f1d3e0ed6383866485bf0b7c1d98073052a3d445f1903d06260e2427788ab1c690ece23e8bd885bf01cc0e786650c7e04bc7ab8be3209213dc18940f781ee3bdc07b82df1d2a0004399902885bf01d407b800305be0caa1b2c6eb03da193c18e432ba04e16840f6846906ca20dc24686a520590b7e03a81cf0cca084e109902c85bb10b41d0838881ef000c07b867902ce06ec81d867902ce06ec1798691039e0c9433c81d387ca3a6c8218f5309ea1c0484a41bb8b421bac5ec846908d612343fa893f09a5059e03980751cb9056642e88670e61047e297832a81ef03dc0f680270ac503de331800301ee1ffc097811f07ca0e3208fc159039e0c943a540f7823e1ed408f8efb07ca03dc1c6411f823e056603980751ca9047e0e783250cca3c0482480f7916e18dc31980450f7a13bc1d9846b01ee0b7c14186750bbe0c6a001c0570005033e30f8617002e11fc8a28bca812b05640674029827a167408f849d0e4600a404a8167083904ce0e989a502e5000e099873b00060ed2066c0cd0375000e09982dd00061cec1e28131204a213c13643c5916e40d2098c01708fe2d8c233863f02621002136c2c10649000e09982dd221210fc1e683d904da09fc1418003204a0f6c7194133878a193c1f086570e1e0ae432684a3194e04cc13e83e38d3e1b321f0c3cd055240ca1efc32702d305a415e43db80260f721ecc2c1064a1ea4277804520690f3603980751cb10c1e3198307002e11fc1e68b62878b18cc3b74315862a1b321dad033070a3be216ec2dd0cb20ed21dec47d00350ed681883a705b90ece03a87f48423079c10884e4874f2f642d084690c6e1b0c35f87a50d4e09f20b1c10503d904460b1855702210e3e2808312871b3a6481e837b06263d4216ec2dd00ae40c2195c30306550e1603a82a885bb2d4401381ec857719647d542a9852a1cca13bc02b05660aec13b82dd0552)) (q (ReplayFast.packedGroup 6 0xbac5ea85bf1d2a06e407c8828832340ac40c874108d6410c5ec81510705062601e8175027206248158f4d06f60c4c5ea8e9483130624383889c831303fc1dd417587ba001c0ab416d8e0e0c9209cc07507ea0bb418d40e98cb60acc317863905020d6c05f89950d91029e77080731cb50296375831d03d902863e188c901d100f60ff803d1fc5023e2d1816c80a71c94140403d807a014c02cc1070142168c5b38175042d014e0ff808f03fe3d3c1b58fb9033e3be403a8f8f03ae0c8c02983010b060d24406846704fe11ac0e4403d819607fc71980a71e9e01648188ef9007a04e42c181bf1d2e0294187413983fe016481880a7007a3d3c77c846708d604e474b80a5204a13d4577413980e20d0c5d29024807b3be47a7879317aa196c0ba817902ae270c74b819b00560a0c03880e10396160c7c785ed03aa0c6c318803d206a04e481940a783fe3d3c02c90311f72029c0658e32814f40e42c68ef900ea084418084f5101a40940528e9701c2067c0538191011905b637282590f61058623f8b66814b005c23f8b630cba426c0b0846716ce10dc11e84bf0149058623f8b630cba058484d819508ce05b40c48c06832b11fc5b1865d02c2426c233816d0bd2264a050cb670b4605d44e180a1032906965b3817502e506163ff838282731b6c121820501da0afc23581ba809301c4024405b8ea603b2024c0e1009101660bc81ff00b2016c0f69030811f2f5474b405b9fc6409477c81711f7201d4047895f206606148128e330672093402d830118ba3d3a047c07504da40d202cc1ff00b240c4322833080b307fc7f18ef902e205847dc8e3300ea07cc42e830105fa20344218059034a257c74b90331e9e21b40c8808e80b307fc77c81711f7201d47f18301104a07cc489885d0eee40d47f1805902723d3a1a8c07100ea39f21a7c0710f95061632d82b3030a0a021a5c3670dad0cc632d8b50825f160c09742d9891a12ca107c20b05b2083a049c09310d90cae03980df885a037c40c4327890e00ba187c85309ea4092186c6490a1a0ff2150c5a90c221284512421186420a820bec4f501dd023e03a819f01c205f4148808e833708440cd4305820a4202043c1070b46021a17ac2cd09e60c143ec42f18582199216ec07106d90b2e293807100d907665d283ad17b5071e0e381d8853701c414d42bd884a00ba15dc0710d8d096612c84ec856b174445d848d08d6086a14dc0e116e60c42110c00907b904f646382e2813b11f409e809c81033f8c7e98fe701023f9414d8fe108561ae479a40819fce0a6c7f080810c86315c2a480b904423a0a040c29b1fc23f9c7f480811e6908ce11986d8810310ac2808393091a1f9c040822184423e9a14dcfe70c8a11f42a4864d1d063b941ed80511c4503c621584f501e10a2e2c6807305690a261ca8f3c850b027c080426188fa119435a80b684a711f414440d1859e0342128c291009508ce5748485166e279414f82278a0a10ea03ec2cd119214a41cb807c817710c412580bb0dad027604e8bda844301cc3d5421f813e119210cc00717b618741e98128842b10b41d082cc84230d443f1420980e20aa2100c3431e6906161ab82b3030907de13a821c83ab0a5442e886c839f10940bb41c9850641ea0bbc2db21aa0c0c4e4817706c507165e98399026d06fe038805e8377190c2c940ff87ca03fa028c07100a102de23e80b6833b18d40e441818c8a0982090c651024105ce2d1822082db001c3ce41698c86161a0a8c651069504f623d828a8267080c001412f89ee094a057c4ef015d00f60a7803c824b2fc418840ff8a620dec27a903c81c71234151840a808f0b0444e831b008e0cc206cc295071100de01b84e880c7003c40180d6808f090c031402f8c8a0ff2016c425008100a61d1818101e9000e016800300521684023802f03da119c083847f01fe038c06c40ff86ca00a2071c0290b42011c233847f03da0414013800301c603fc7738f83023e2f5c7f940d99f5603fc7d440478052168465380470052000c06c8027020e0ecc5a88fa9057603fe37580fe808f00a40168003008e038c1d9832b02231bac0f680ff8b8a0e1a071c02d000600bc7f140d983da00a2067c63f089a0bd2066c24b0a9d026600e806e80a30384218824b0093172c1804029805a000c0b880291f59000e0b88049000600b404c85a10dd607b45ec846916ee04f4004800b004e04143e684a100a23edc0a8821080a33ee4246846b04362b9470e8fbd025e3f04088805101a6114c452824300d620bc0924099800600b47dd404980920b2c0168003009223847dd404982e2000c024802d1f761684233847d1f6d01260b88049000600b473c8fbb037601c476d404980060312016c02d11c205a47d3802d099601240668169005a012404c80cf16c611fc2338583091a42fc2658407041211fc233858316c6123409988dd1efd033e016804908fe119c2ce83b901b2005c1d78bcb0536451204cc4cb019a11fc233830704a2160c09880cf1f9a3f3c12485dd1e5d01260b4802d018a3edc002804901320e2c5f18f7504e63efa062c0571f7100b60b88169005a3e9a034c247161d00b6034802d0996031400480fe818b0c9c037c06f004a05b2034c17100d1024e857874080d301a40b480931f6e026633c8fbc812708540164069805a) (q (ReplayFast.packedGroup 6 0x57c815407b833a03bc26584f700320a6417d834d04fa0044151807b019b035c812407b853209f415182fb002200640d684f7034a38c4814836703de092c0668b911f1a01ec09241a589ee16f40ed848d0bf638da028ce3100a240a20cec0ef0996006474a81a51d2d028627b80a081df0574077410b86820872077c0ef044a006414c82fb04fa0044151819520be419c82a810b1c9506560fd81ed0532191c0de8285037e185c3f38893054a0b54355415fa08638e4085c10d021503be077815d8c82252436d819c813302640af40ef81de40ec0ae903305f600440fd81ed044a38dc0ca81be82bb006481440ef83720574280829905f609f400882a301de38d20aec1c30a02191c17d815d002209bc71941c38a0208942e2842b072612343f381bf8c8e0a6417d827d0a7a004415683c909b207da0dec5990c3106e60dc8019204906e60dc81bb80220bea088c305022106e603780191d2a38c4028c0511ded069674e8e9b03b63a620cfc0570c9a3be20c9c31f1ead064629382348313054c653864d01ba17042b082a08163001405840378dd2151c01b4153894605ca094c47d0c3a0294094840508ba054c3c641839ea240fc0e18f90819b40a41b380cc82e705cc232416182c211a20bac4a3038905ce23b81c682c3167c0e2415d80ae0c7c81b40d79c6603bc81940ab801e035c13e40938156024c72b415783be00940a0413d849610c40de40a7869e029a09cc073065904de5e985f5195d0446037868320f1035e140828f06aa035a05fc161017d00860c18020816f0adc14e865e80ef3b9410980771fca02dc0108111080e020431e8139026e3a0a09cc2cb1fd5039607980e4826f1b6c4264111816e101c01087ff010102de03b8fe5026e008408880b71faa3f740b8816d1f49032e24680ca816f044405b80770042000c7ec40b7804204dc0888fdd02e23e9403a83c5016e3f7a09bc00302210476128885281ab01c4363886701aa123409b8bd30e5e0a8c49180ec81ab0c4436d865701aa109420580f505461cbc6574111880e01dc01081111fca08cc040863b0db63f847f48e8300e205b47d388930f260a94354846b0401044620380a5010103ce24f86db0c7603b41d1857b06fa027c2b5865481cb11a446b81c48197102c18840b787523cca03bc07700ae0084040863f1972158c37280a58db602da03bc0571fc6008403b800302223f5203bc02100ee1ba405240779fc201dc7f540a38fce19ac5b3407781961b94051802100ae132c04080771d06039441c8f8101e63e9c09a82a300c2219c116822905fe090c07683a3023a15ec12d8285003e184422b413597a632bc24f815c81e7168c3f38b67091a127c2358285043614dc71180e989ce114c14340e58a5e0c0c08f8fa70fce1234069852300b7090c02d40cb8042029602b8ae1010100ee29781cf007501de36d86350db20a7c2458076814700847e9409380e63b72027c8a91242064a01ec31120e604f41794021807a013c77280cb01d20294159815701260a0401580211f4e0d247c08e23065e0c842168583115203940518fea81d3013c0ba8fe08197013c7f2803d02ae00ac0108f811c4605d47f08c4f0a59024e32d8092814b196c05240bf820e168c3f38b67093e05cc23d813503d60efc09d40b59f2e159c7c940ab80ea01c473d406d85822274013874b0856133c475405980ea0642027c0cb007a0164700804f00da1f9c24681a5123603a477b406d80b2013c01e8e011df605d448d8ef700da196c1d0885d02ae03cc055802b08ca119c1d68ece80db062477b4059809e01640364093810e02ac5b3406d82ea00f402781b900da02d432d804f007a0ad4127809302721f7c5ea83831d320fa481d4093807a013c15a865b049e196c4e18383015609dc141846508ce024c246858311ba3e4a05ac1b90cb6409c0cf824f205a149c4e18383050602d4814406d807a013c0ba81b900da00f402780bf027242bc079c65b0b7e224c4e182b306160a0c435823a817f0ad4376910305660a0405f835501e506262e88189117501b68138bd502ae3a5401580711f1a14a403641b99c6238d40dc8cad033e196c5ea8157015637bc015846500e20b6470b41b99c6a38e40ab802b04e6385a074cae301d102ae4e182b30d3e0a0436489e906aa02aa0cfc6430519066e226830c8327149c50a8193121103a621680e907d5065621687e716ce0626246846b0cf503a62358b6680cf0fa42af886c809f00f4027818900ce03a47dd4067809e3b6c033807117aa39e2033c04f007a3b6c0c480671f6e037c70e40678c92019c7e085270cca0974160819180e239e20c4c04f007a3b6c70e81751f6e037c03882331cf1013e0278189007a03a47008efb032a3bdc06f80730321065632480671e02149c332825d052e0b020c8cbd51ca9062601e8e0102ea3bdc119832b1ca906168178be3205104e621688a9113a0e6a027c03d0272013c074c6e50cb60294074404f809e00f40c2873d10ba062432d82b3138618bc140828306b6082c4d2848e83131c1c454840712be1b8c1a5848d0566440c05f89e8830b062471887ff0e0e1d0471b404f807a019c04e8189007a0274033807517b61234027819112be06120c8d045070a40ea0c4ce3b076a38d209cc189007a01d409c81750e0e064417c80df1e9a) (ReplayFast.packedGroup 6 0x4405f902f207219e40749046812b14bc05e401f820a007c29b8094830f00447ac40dd802221e48174049995e0e7c32f826b01da1d940244099802201bc04c870f0572128c2f880dd06b6078412f412f974a11f40974011802200843fd801082eb06c40ba401182fa0042022cfff1ff605f47748faf00ae05f479f84f5008a3ff2008c0111c52061c0f68027074e2d420c3c0a907b605c400e8077000610a43dc8f3f1d0e3ebc189900282e7094c0b9401185f600447144175830e0d4c1e7406398a6197c1e1806281d3041c2d182850ae203a209bc24301e502fe009842f04f602fa091c63b063e329c2cc817481af015c7a1407b8f22304c06d4049826e0b0c65740038cb6193c0c480510cb20204024807b060e035c0c480030cae007439981231d3e000478040498c9e01ec1838e9b0c9e195c82280d700060bc4038864f003a3bf2001c6591e9e01ec1ed8002804b01447f140038312014406b807b0cb2195c3278003060e012403b8ff91fee389c012824b040e3e12024c65903120144001807b060e193c00e81911e1e3914756824708fa098402482c5057906463998e97000211f40cf41898cb619647fe80d700f6195c32d847d0c9a0e141838e911de6060e038803c8303127c2cf846881af196c06b8ffe82e7004c0c040d782b201ec1838e99034e1ccc00e80011df501ee39b807b01ae05cc028801d00ee3bdc1048e9482e701ec327902880f7193c03d903b0cb2035c03d8173030619e4399801d00023c320c1c6790e6e3aaa0bec051000501ee06b805101d6035c0be807b0cae193c33c8183215e43543984183919622743ac8f6e82fb01ec06b80510cb2195c3278ff920ca00743998f110e6e0004758407b8c9e196406b807b003a40cc02880770eda232c44e80f18eb23d3a03dc0d700f6149c078842b0ace21f444f84ef212218840b9873904920b8433987530a9905ce06b815980a203aa078c64f003a3bf439b82cb1d3503ae00e807681bb128c19f40d78cb2196c0788ffc803b0ae4387817300de128c65380dd003a1a02045c773071101ee39b86590cae193c32d807b00a21ee404580d71e923d147a18f471e961e0c120889881af196c32786570cb201ec04580510f72035c80f9023203a0e5480a40d78cb601ec0288fff0cb6196403d808b00a21ee47fe80510cae193c32d80d705be408206bc0510cae196c3c18899118e0ec4802408b80a23fea03dc6590cae193c0be807b03123fbc82790511eb6060c829407b82fa06440ca819d037601ec1758501011609242ee829103b9022e17585010cb2193c31b80eb01ae3c3c1a380710d221fd418d808b022d01ee0dd82eb0a02195c32786370652035c16f807b1e3600040ac41bb81ae01da0cec1950cb2193c32d80810cb2195c0ce81a78c9e40ea0cec2eb0a02173c1949060832b40f432c86570c9e065483582df20c5065632c86bb2069064632c86570c9e06447b68f651ee23dac79d85d70acd06467a886590cae193c27981911e6e0a2479c4191832a193c32c8f630cae06447b741958cae3d5c124865903ea10ac7a741899e9a40ac0be90270cb2193c32d808109ee195c327818320ae3a9c1d4831300e23f1c04c8f0683070bac09984f70492173c5a685dd20b6216c848871d0b6e1dfc37e417d8cb6193c32b865902fa03c632b864f0cb603c20bec7b920223f5c8049013202e40547a182eb0eaa263414884e281e33fec7ff8f3f200a03c480041738c9a128c65382b90bb21e841f1416b8aba119a0b4c07103e5057e74682bb1ddd052674580711dd904f609e8ed900e239da09ec0730291049673e80011dbd01b6039838f00d903ae5708eac81af13cc2dc40cda1be2324171407b95c23ada012c0250311014603d81a700a102d67808ef901a63b3a028c05700f6089406180b5053209f4151864b01ae05ac0288f4f1ea23d347058f59019a3d5c11c8527114a22a446390d518562dec7958f531126057c00740cd80f6089406180b500a2192c38f817c816b0a640b5827f04fa05a429082d705de0fca028c07b053209f413f864b00a2057c042c2ad06f10146028822500f6030c0dd829904fa0a8c32580d702d602d404280cd09ea0b9c114824301d60874177800e819b3a6471a903b027a3bea042c22500f60a6413e82a30c96035c0bd81fb024a0aac44981f905de08741218341066a08a41ba886721be1f444648084816b40c427a80cc810b021427a843301690216112807b0186192c14c80d7030638d2028c1bb044a01ec061829902d609f4812819500a20674155815f112607e2028c22500f6030c14c827d0546192c06b816b1c6240a481290271d2a07bc04280511f1a12340b981248187192c14c80d704fe07ec3728c5703da030c1fc83cb079213643e080eb236a19dc13a40c38172030a0ddc95700f506e60008ee2834b059c7404195832a3a520ced0271d2a40b47db866500e61aba0cad027205a0b7477b412584fa14f4155812482fb24e47ab415f8c960bbc133821c82bb32b48164125879209d4075407b80ae01ec7a7807b1eaa04940dd8019099601ec1bd8e0b05ee3d32092c22500f63d44077c15d0329035e131801104fa09fc13283f3044501ee119805702ba03bc03d801905320bec13e80110546035c831905302fa391a06bc29904fa0a8c17d80110032)))) (q (q (ReplayFast.packedGroup 6 0x3bb40708e8a813f3bac0708e8880b7027c02d4079801e0a7c03d8011017e028c0108283049a091c12180110066015c0c080cb1de2404c74780cd16ce406c06a818300f1035603880aa819b0044019846b08fa21cc03c868f085a225c1f540cb8c761b6c1d189d101e615ec10f40c7801e0a0c00880bf04162164838885d00ae01ec05180211e263bd4086822b1e160bfc061c10317b611f45d283dd092a165c00381a30ff200bc11b823e80d301a400840bf814601dc03dc00f053e00440198152801f028c4498021170209f400783d1057201dc044863b0db6193c03d879101b61d9c34486870b9a090c19a842509820e4406d846b002209f41518b8100ae058424680bf018e030a05fc01107d6086c44d83891ff9022613e82b900ee0084008803303420dc405f83e501961cdc02b81ad06ce2d1c04483891dd2038474340898022226c08683eb01123a5a065c3e5002200cc39b805701f206b41b38a02817f09f406180bf00ae02dc81240bf84fa0a8c00880bf018f153c13e82b900221cdc05b8ef701c23a52061c0b71ff502fe203801106ce02de322847d06de2f6a007c27d1126003a055c0df0021028e05188930155028e051833b02aa095419a834100ae006405b8051020600440bd82990f2605040a3827d04fe04fc28e82a306e612340d184670a6e11ac05f8e8905363baa05fc011043623f480840b78206055a01ac0110066015c00180f3085206b41a687b9006a28145b640a38c8e040c0bd829906ba2e0410e82ef06660cf41bf837502820a6435e813e80a7015c7fe401f856618bc029801e81330044019808780de01da023c27f016e0a0200fc0210566196c2f2816e80231cdc0368047003e00440438e8d1c5e0f6c805809900ae01247779011203601c407b408780da007c0438e09010e01b400f80110092028c05f806d003e026406180711d7d030e036801f1cc502fe160832501ae0bc43a09021195a407a051c06d003e0f6c7a04087810e01b4023801f1bda015c00e8e2d1bfe060c03888791c55021e00880490132007c036805707b6021c804814910f1021e1ed8087014602e60388ee881473a2435d8e8e810f0f6c43c8ffa808f011c036c7fb0041011e00f80471c51013606180ee808f026400f83db1ff6007c008804900ae011c09e81490fce2d9c026848d08d62b94747404d80e2028c7784047858240043a08ffc803f011c028809900ee00441ed804d0092007c81482091ded007e028809900ee02fc33c8011008e012402687371dfa01c47a98879207606f4142861700da3e4c40e85a5003e269444980870fce11c42d180b916ce023c16182a502761d240cc869f101101b633c807110f240ec04a9045063e1ba4043806d1f7902fe0088047009a0264024805700a201dc81982091df10286113827e80930284138804f050217c402440a1826a013c13580e4809f0adc31d865f053a021413f404d8e6e015c74b809900ae011c1ed8737009e02840de80c7009a004472a8e9b0c9e1b6c09a80bf038a0a8c02c80ca818f014403b8e970cf23a52050c0510132015c39b80770142031c75580cd1d5a1ccc44d88c90eb239a2066c0990e6e015c023804f018e396475580a1002202fc1a888791cd1031e39b80c71d3102fe05f8134818f0284028809900ee1cdc33c8047009e004474f8e551d360ed409a8e79017f0adc44981610cbe09ac07940a18e6e011c1ed8e94809f1cdc1ed8e950e6e015c74b8737009a0c7c02880770cf2013c74c405b83461192027ccad0e6e395474e8e9b02da13cc36d8e79054e04840c08793092a044a023c04700a2026403b805b0e66013c7038737000237d2027c051037a026403b805b0e66437c39b8285014219e40278bdb0c5602f623e8507005d0286028805b0e6e026403b805701421cca02dc0571c661cdc0238099002238d47008e371bde06f40a8863b0c9e1b6c03881c5026a038c1884047808e38dc02880990e6e015c03b873300b602866f980011c09016e028809900ee1cdc3998679019a013e14a8e0300e237c2023c0471c62015c02d8e0f0db618ec42680a1030637a2023c0571c661b6c31d884d008e004405e8135054637bc71d828b009e387486a80be817b014404c80770db618ec4268ae1014200443ff80bd09e605b470e818111261e4c03d82a505061aa4235809f07de1d8c44e88d101d902f631d80d51bed028602d80991bf1016e04c8e0100ae016c43c8e31007a38ca02dc0710db618ec4268dee808f004471e805b00a2026403b8011008e0aa482340478142016c0238051013201dc02b801120723c0c817904700ea004c3b68fc3018e10bc7cc40a180b6061c0238051013201dc00884f50f521db4823405b808e061c02b8011014221e402d80bd0ffe40e416f904c817b004482540a1808e026400880dd00b6028405e80711e39028633181851e0604c40388ea080b7061c028809900ee13dc175805b0f8623240508117117220c42d885d30b1e184c46a405b80a2026403b818705d613dc42e8913169a016c37d40dd808e061c1ed80dc817b41640988eb8808f00448208187017a014404c807700ae00440de90391e061cf403a8733208e193c0d4904b05d603a4023902e81d3004c0cb818b025902f60088fc3002202f482040bf845204dc0b040bd80a2060404c807700ae) (ReplayFast.packedGroup 6 0xce09e805e80634244017c00705a100b600382cc8053001c157401b800e026a00bc007027100460038054801f017c003c00700da003c0088033002e026430a806f0055005e008800f1fa6006400d4007801e001c10180211f0e080c010800f002200cc00b806f0e6e00ac0078011006601bc39b8057029e080c01083111d0e00a47fe8ee90c6203845d28bdb030600fc24a8fff084a02f40c6402b81723a1a014c20300420044007801b9ff6037c02940178406008479f800f8022006c0038033071200a4086800f002e01bc39b802d00f1005e00b80070022006c1c480290266003c86f8bdb039a11f424684950dae1094218802f1e4e06bc3cd400f8052004400d8247002e003c3228bdb03b212347a880d30325003e008801b048e003c1c48029021a1dcc02b803300de1cdc77b8e95063203847db80410f26224c1aa8181084a0d9c32f805b0ed603d2014c011006601bc00d807900ae005c39b860880033be40008e96801f006c140827f05460a0c007401b80a2026200bc01100a200cc0438007044a0044019805700de00c439b83891192226c86f8029002e04cc02880790056059400d803505c63b540388e72806b3b4c0388e7080370044003803300360034016810d016100b676880711cdd00ae008803300de1cdc023802b0eb2024a015c011006601bc39b80a68053005c008803300f200a403787371df601c474c402980220e24464889b029e091c3ac82070cc200a40ae902a8053076402b802a802f015c01580290c8a0c7c00882470266001c019809d08fa04a45b3864d002e2f6c080848d017a02d421280590d8100ae008803300de01e439b8ef900e23a5a014c0290022091c003802b0c063e5404583d480570044019823300de01e474a80711ded00a602b8011048e001c62b8cad0c9e0d9c0148f8d182a40b2014c011048e00a402e8679208900a600386791f25007e00a8020801f218400840078056003c0088033003e01bc0318035134a00a40de828503d214dc0168007006e222a016c02b005a00d4014804f002200cc0338151045e04d2027c03502560044019806f07ba00a40de8285134a0bfc39b802d00ee015c015800f003e06b4027850900d20a0c13e82ad011101a6008803300d2083c09e8360809f14dc5f083170b0100a6031802d002200cc39b802b001e011c00d80290019011e02b80110066191423e8bdb008e05ac24a86db0c2e0b3c22e832680530044019806f0e6e00b403b8057001e01ec0144035802200cc0378063006a001c1ee8737005a01dc02b800f009e01ee1c480790126043409283510e363962027c063006a00a6008803300de1cdc016800f0056007c09e83012122001c1ee807700ae013c141820b10da090c03380292019019e07980cb11ae11a2027c02d001e00ac13e82ad04fe013c1fc4063802200cc0378737005a01dc015800f003e0414110806700f2018a027c3c9009e022203cc0d90021019e05380050125018e1ce8ffe808f119c2b5816a806b00b4008803300de1cdc02b800f001a00d4140804704b6056c1a0834501da006c322847d17b6125406881a2806b00d4149800d002200cc0378737005a015c015800f003e011424a806308ce0dcc0a0814b082615cc11b80f308ba00bc00d4063802200cc1de404584f21194234869f062900d6006802d002200cc39b827d016e006a016c011006601bc015800f03f6191c0bd829904fa09fc15b8035005a24f409f402d8282052c01689da806b0a6432380110066108c10e8335010a2762015c163001e00ac01a8ba502fa0044019806f008900d603c8011005600cc037817d00ae003c054813d0582232c45481631ffe018c1e0806703d20f4407c85830b2a135402d851d02b6051419a803505c63ff203cc011005600cc037817d001e02a409e82c11196058c00184291ffe11a45ed85830f7242a2033c59d0c3100b619e810a8057003c010802b02ea07ec14c8309038209f4158825a805304f400880ab1d16404c0338eec801f05c405f800f00f601e40148091011a0044141820b10b241c411482a305020d54318829f1126015c77c8e97018203840169032811b02440078283017e00a403482ff00f2082c42e829f011a015c06180011d450246008800f050602fc03c820b10ba0434046802910b241c411482a305020d5403482ff0c6241cc14f889301863a5405d80e1005a40a2046c029001e0a0c05f806905fe01ec0618ef68053003c1418011017e01e4105885d0eea2164318829f0146008402b8029018e3a4c30d901900e20384439808d116a043402084ad0b7611b2014c0a3001e0a0c0088021017e01ec14f80790416217402b8775019a0434014846b08fa027c7758e8900e20242014c011001e0a0c05f80790416217401980a3004201ec14f885900ae033408687930302016c44980c905020d5432f815b20e6040c2328467091a063c28c840f0dae147421281430052086480640cd9dda05a474540c98146008403d800f050602fc14f80790416217442c80570f26060402d90730192027c3228bdb08fa2e9424686bd01f60c3421286d71ff9032615b800f04f2224c0c08283002202fc03c820b10b218c414f807b00660a4c07c80a3004203240d0802d805a00a2064ca010f161e043c38a071412282c35182310191027e008809f021a)) (q (ReplayFast.packedGroup 6 0x3f0c00380051f7a1ffc7df40118022002c02b8001004a04cc00688b300ba3c847cc8f95000e0012008c00b00ae00040128133001a010c4598055002a1db47058e3d000a38e2006c01f0006003400580511fd604cc00e8011000e411431f894902621bb400d8f1b1d6e01c400c401d800640fc006c0030022002c00e8fbb00523bec0108013008600347c88023012a0002010c003001601440108fe48053000c00580511fca05cc010c0151c69004600880030012409a00ec0590041004602b800100b20024816400580a60154857802d11921f0c1758011169a01bc27b8c71117209142c28087022e147c3ae9175000900260148003001601440758003003a00ac00480931d81002600780710056002c02b8001000e016404c805d0126074c79080091c1500ae001800b00ae00040998e350cf2012481d4029801600a4012c00302b2002a00cc057007a000600f802b0032192401681ab0001006e00d8bdb08fa0cdc0d14019800600ac01280191e9d0096012800a8057000c818802d1136409446480f08007002c0288003004f007c03b4003801605f4001809d014a002c02a80150eda0f6c71b4003801605f40018151004e04d4121804e8007007c39b800b004201543b69029005600dc83987e716ce168c246846b081e012c28e84ef000500ae0168047034a059c0dc4021803e1cdc02b80010059007e2ec870f0946011200dc47d033500663229035025e40c200bc00b00aa005c3b6903a802f002c0178063000e4214463875920510056014800a802300c425440038006139a006c0030019002e008806d0016026c008806d001601f400e873702bd002e001806d00ae002c62b808f003200547d8801b0c9e3ed200ac06d0016190c2a48e8700e6027a005c01f063e01b400c800b00ae00547fe400b8006002c03681ed00aa42bc00b80210416090c013c00303da06f407981c48043015c03b81230101002e0138ae105060084013848104fe025c0054027800601b4019801703da401c801801905060084235804b007e120413f801f005e188402b80270c72025c01c86ab00561b4410286f50cde4002010c02108cd00ae0018283004e18e4374806308b209fc1a4807b04fa00b444d823303da17640de8285055a185c30f855901fa025c3a486b108d21f9c235858309b6138429e83eb00d2024402f83c909b20ddc37883c703c628445568bc90bb6129c0f84027800609fc13e82570a0a1adc355402188ca028413e401f80da11c411986010069006603680331ff5005e036804d002201b47ff401180da004402b8ffd0132400c02c90050ffe005600d900080233fec00a8011099602b43228f3f025e400c02b801d12723ff401582f12009005600180191ff6015c7fe808d00ba38a43ab8f868023132c075400b8c761e42004c0030715001603f81b48007000c11080050012015c8124009805a00543848003804e000c18f800b0006015c00a81190d0600244058f4f1eae047c76040098016014400a81190d0601dc0018107001200440628fc1012a05fa008c02700ea01cc2a48e548013011c004400b82f2000c01680571ffa041c7d7873d0b123ba2001c17900063ffc0288fe4800705e47ff82030022000c0bc800b20623d4400b801f0da60be41a6903d01fe0bac01084450d0a06842fe8e348043004400a811903fa0422008c00302f2005401390311ffe40fc02883031fca00a40458e3520760da422386530a3a0222001c015004e008402d8fe50022000c49c903f000e00ec81d401180423f947a8801f207a03fc175800f012200bc303801101063a6202dc1791ffd00860bc80511ffd002600f800900ae409410180211ff60054013831f205a001c01b83030a5e079481440098406008401980270266027402b800904a604a2020c065005d007e8138017840600847ff8017000e40ea00bc2692062080c0108fff002a009c0018cb9002e0bac81e86e1007640fa00bc20300423ffc016802f00521f0c8488e35041a090c005800908a222ac057806a802b00541108837002a009c00b85490f5a01cc02040178f9a005602b817900c2016c00a810500a203ac030801f0146019c32e80171cc9019e09980670b061634233847f002e3a82033c06f010a005c01b806720e613bc0f384250dae12345b1800703a5028e099801f00c200148178f4d0b1a01bc003902b20521ffc02c902c80c30014110881a803f00141109024802b08847c68015000a1f3200ac01500ae3e3a00ac0a3002a3e24013802d00c2007c737401581460e94004802d002a3e2c39e81111dd100560058009004206dc016871b004e006c00a8e7481470e940048f9100f20444767409b80ae4042027c2a3009d021600480270109016e02d809b1dd1024e27a8092813f027c02b86c71ff9027e02b807d1ff9026e03a800e800f001c0594099800e0bd2049c0070239024600382e48077001c01d408d800e0852045c007029902260038176810f001c0e84085800e046a03ec0070925012e003804a80f7001c36a4079800e0452037c00701cd01a60038aee80cf001c4294063800e0b4a02fc0070f1d0176003807c80b7132c00e4059800e049a019c00708fa2d9c163864d0065015600382da80a7001c196404f800e043a023c007119d01060038876807f001c1744037800e0b2201ac13d001d) (q (ReplayFast.packedGroup 2 0x6001800d000a1b84012800900023d345068016800b0004004800b004a40ac002824900823d32002c009000240a40008009001600940998015009238c2000c00300aa00940058001001a00543b68e352076004c0b9863f0ffe11440078efb036601c40678e988003015c000800b004a04cc00680111e56) (ReplayFast.packedGroup 1 0x58051004e003c001801f0016000403a80071df9000e001801f0002003c03a807302623952001c00b0012000400f80791ded)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34953 : (runProg 6 (evenMask 217) (s34953,get4 s34953 0) p34953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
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
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h50 h51 h57 h69 h74 h85 h89 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s34953 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3339,(R (R Z7582 u25 25) u89 89),(R u1 Z13 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4788,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1761 u97 97),Z5727,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2461 48),(R (R Z6737 u25 25) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z256,Z3589,Z256,Z256⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5063,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u118 (R u101 Z1958 101) 118),Z5974,(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨Z2672,Z6940,Z2672,Z2672⟩⟩,⟨⟨Z405,Z3826,Z405,Z405⟩,⟨Z1379,Z5236,Z1379,Z1379⟩,⟨Z2156,(R Z6172 u74 74),Z2156,Z2156⟩,⟨Z2978,(R (R Z7126 u25 25) u89 89),Z2978,Z2978⟩⟩,⟨⟨Z645,Z4051,Z645,Z645⟩,⟨(R u96 Z1559 96),Z5409,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2292,Z6398,Z2292,Z2292⟩,⟨Z3114,(R (R Z7309 u25 25) u89 89),Z3114,Z3114⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3397,Z7621,(R u65 Z117 65)⟩,⟨(R Z933 u81 81),Z4865,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1815 u97 97),Z5775,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2482 112),Z6786,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z293,Z3644,Z293,Z293⟩,⟨(R u118 Z1140 118),Z5104,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u101 Z2018 101),(R Z6034 u74 74),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R u118 Z2777 118),(R (R Z6991 u25 25) u89 89),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z531,Z3857,Z531,Z531⟩,⟨Z1413,Z5264,Z1413,Z1413⟩,⟨Z2193,(R Z6224 u74 74),Z2193,Z2193⟩,⟨Z3005,(R (R (R Z7177 u25 25) u74 74) u89 89),Z3005,Z3005⟩⟩,⟨⟨Z677,Z4171,Z677,Z677⟩,⟨(R u96 Z1603 96),Z5548,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u101 Z2338 101),(R (R Z6498 u25 25) u89 89),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3147,Z7377,Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3441,(R (R Z7717 u25 25) u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z988 u81 81),Z4930,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1848,Z5836,Z1848,Z1848⟩,⟨(R u113 Z2552 113),Z6842,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z316,Z3684,Z316,Z316⟩,⟨(R u32 Z1209 32),Z5140,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2067 112),Z6074,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2831 119),(R (R (R Z7042 u25 25) u74 74) u89 89),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z559,Z3876,Z559,Z559⟩,⟨(R u96 Z1456 96),Z5309,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2227,Z6270,Z2227,Z2227⟩,⟨Z3041,(R Z7217 u74 74),Z3041,Z3041⟩⟩,⟨⟨(R Z723 u74 74),Z4387,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1644 96),Z5630,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),Z6560,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u118 Z3202 118),(R (R Z7442 u25 25) u89 89),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨Z186,Z3498,Z7780,Z186⟩,⟨Z1025,Z5001,Z1025,Z1025⟩,⟨(R u101 Z1899 101),Z5875,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u113 Z2617 113),(R Z6902 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z3762,Z354,Z354⟩,⟨Z1307,Z5186,Z1307,Z1307⟩,⟨Z2121,Z6118,Z2121,Z2121⟩,⟨(R u113 Z2921 113),Z7075,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z616,Z3995,Z616,Z616⟩,⟨(R u32 Z1521 32),Z5362,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2253 48),Z6328,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3080,(R Z7258 u74 74),Z3080,Z3080⟩⟩,⟨⟨Z767,Z4733,Z767,Z767⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5683,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2409 48),Z6664,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7512 u25 25) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,Z7588,(R u65 Z21 65)⟩,⟨(R Z905 u50 50),Z4797,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R Z1787 u3 3),Z5742,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2468 48),(R Z6751 u74 74),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z263,Z3616,Z263,Z263⟩,⟨(R (R Z1119 u21 21) u54 54),Z5067,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u118 Z1969 118),Z5990,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2676,Z6961,Z2676,Z2676⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3830,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1394,Z5242,Z1394,Z1394⟩,⟨Z2165,(R Z6180 u74 74),Z2165,Z2165⟩,⟨Z2985,Z7134,Z2985,Z2985⟩⟩,⟨⟨Z654,Z4121,Z654,Z654⟩,⟨(R u32 Z1574 32),Z5415,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2305,(R (R Z6407 u25 25) u89 89),Z2305,Z2305⟩,⟨Z3121,Z7322,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3418,(R (R Z7691 u25 25) u89 89),(R u65 Z127 65)⟩,⟨(R (R Z959 u3 3) u51 51),Z4903,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1820,Z5785,Z1820,Z1820⟩,⟨(R u112 Z2487 112),(R (R Z6807 u25 25) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3651,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1175 85),Z5120,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2038 48),Z6042,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6999,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z539,Z3861,Z539,Z539⟩,⟨(R u32 Z1425 32),Z5269,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2204,Z6234,Z2204,Z2204⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7185 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z688,Z4197,Z688,Z688⟩,⟨(R u96 Z1607 96),Z5581,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2344,(R (R Z6510 u25 25) u89 89),Z2344,Z2344⟩,⟨(R Z3155 u117 117),Z7401,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨Z174,Z3452,(R (R Z7730 u25 25) u89 89),Z174⟩,⟨Z993,Z4942,Z993,Z993⟩,⟨Z1856,Z5855,Z1856,Z1856⟩,⟨(R u113 Z2556 113),Z6863,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z326 u3 3),Z3704,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1216 32),Z5145,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2076 112),Z6090,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z7050 u74 74),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z563,Z3880,Z563,Z563⟩,⟨Z1466,Z5330,Z1466,Z1466⟩,⟨Z2232,Z6288,Z2232,Z2232⟩,⟨Z3047,(R Z7224 u74 74),Z3047,Z3047⟩⟩,⟨⟨Z737,Z4511,Z737,Z737⟩,⟨(R u96 Z1648 96),Z5640,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),Z6575,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3234,Z7450,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z190,Z3506,Z7821,Z190⟩,⟨Z1031,Z5013,Z1031,Z1031⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z5943,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨Z2647,(R Z6908 u74 74),Z2647,Z2647⟩⟩,⟨⟨Z365,Z3767,Z365,Z365⟩,⟨Z1325,Z5194,Z1325,Z1325⟩,⟨(R Z2133 u97 97),Z6130,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2933 113),(R (R Z7096 u25 25) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z621,Z4015,Z621,Z621⟩,⟨(R u32 Z1531 32),Z5370,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2260 48),Z6348,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3094,(R Z7272 u74 74),Z3094,Z3094⟩⟩,⟨⟨Z774,Z4745,Z774,Z774⟩,⟨(R Z1734 u2 2),Z5694,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2429 112),(R Z6714 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3319,(R (R Z7519 u25 25) u89 89),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3378,Z7598,(R u65 Z64 65)⟩,⟨Z920,Z4835,Z920,Z920⟩,⟨Z1796,Z5746,Z1796,Z1796⟩,⟨(R u112 Z2474 112),(R Z6757 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z270 u2 2),Z3620,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u85 Z1124 85),Z5071,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2002 u55 55),Z6004,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2680,Z6969,Z2680,Z2680⟩⟩,⟨⟨Z478,Z3847,Z478,Z478⟩,⟨Z1404,Z5253,Z1404,Z1404⟩,⟨Z2183,(R (R (R Z6192 u25 25) u74 74) u89 89),Z2183,Z2183⟩,⟨Z2992,Z7143,Z2992,Z2992⟩⟩,⟨⟨Z663,Z4135,Z663,Z663⟩,⟨(R u32 Z1579 32),Z5466,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u101 Z2326 101),Z6416,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R Z3131 u57 57),(R (R Z7346 u25 25) u89 89),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩⟩,⟨⟨⟨Z139,Z3428,(R (R Z7698 u25 25) u89 89),Z139⟩,⟨Z968,Z4911,Z968,Z968⟩,⟨Z1828,Z5813,Z1828,Z1828⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z6829 u25 25) u89 89),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z302,Z3658,Z302,Z302⟩,⟨(R u85 Z1186 85),Z5127,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2045 48),Z6052,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7007,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z544,Z3866,Z544,Z544⟩,⟨(R u32 Z1432 32),Z5287,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2212,Z6244,Z2212,Z2212⟩,⟨Z3028,(R Z7195 u74 74),Z3028,Z3028⟩⟩,⟨⟨Z693,Z4229,Z693,Z693⟩,⟨(R u32 Z1629 32),Z5592,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2352 48),(R (R Z6526 u25 25) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3164,Z7414,Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z178,Z3460,Z7735,Z178⟩,⟨Z1014,Z4969,Z1014,Z1014⟩,⟨Z1860,Z5862,Z1860,Z1860⟩,⟨(R u113 Z2603 113),Z6887,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z345,Z3715,Z345,Z345⟩,⟨(R u96 Z1229 96),Z5152,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6102 u74 74),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2840,Z7058,Z2840,Z2840⟩⟩,⟨⟨Z586,Z3885,Z586,Z586⟩,⟨(R u85 Z1500 85),Z5338,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2236,Z6298,Z2236,Z2236⟩,⟨Z3051,(R (R (R Z7241 u25 25) u74 74) u89 89),Z3051,Z3051⟩⟩,⟨⟨Z741,Z4619,Z741,Z741⟩,⟨(R u96 Z1652 96),Z5658,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),Z6590,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3260,Z7471,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3528,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1038,Z5053,Z1038,Z1038⟩,⟨(R (R Z1948 u37 37) u54 54),Z5956,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6923,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z377,Z3793,Z377,Z377⟩,⟨Z1351,Z5202,Z1351,Z1351⟩,⟨Z2142,Z6142,Z2142,Z2142⟩,⟨Z2958,Z7101,Z2958,Z2958⟩⟩,⟨⟨Z632,Z4035,Z632,Z632⟩,⟨(R u32 Z1535 32),Z5377,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),Z6362,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3101,(R Z7290 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4757,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1749,Z5702,Z1749,Z1749⟩,⟨(R u112 Z2433 112),Z6721,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3325,Z7525,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3392,Z7604,(R u65 Z71 65)⟩,⟨Z927,Z4854,Z927,Z927⟩,⟨Z1810,Z5752,Z1810,Z1810⟩,⟨(R u112 Z2478 112),Z6772,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z289,Z3637,Z289,Z289⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5083,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u101 Z2014 101),Z6020,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R u118 Z2773 118),(R (R Z6985 u25 25) u89 89),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z512,Z3852,Z512,Z512⟩,⟨(R Z1409 u89 89),Z5260,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R Z2187 u74 74),(R Z6200 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2996,Z7156,Z2996,Z2996⟩⟩,⟨⟨(R Z669 u69 69),Z4147,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1599 96),Z5526,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u101 Z2332 101),Z6442,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3138,(R (R Z7352 u25 25) u89 89),Z3138,Z3138⟩⟩⟩,⟨⟨⟨Z160,Z3434,(R (R Z7704 u25 25) u89 89),Z160⟩,⟨(R Z983 u81 81),Z4924,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1844,Z5821,Z1844,Z1844⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R Z6836 u25 25) u89 89),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩⟩,⟨⟨Z309,Z3675,Z309,Z309⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5135,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u112 Z2058 112),Z6062,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2821 119),Z7035,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z548,Z3871,Z548,Z548⟩,⟨(R u96 Z1446 96),Z5303,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2223,Z6258,Z2223,Z2223⟩,⟨Z3032,(R Z7209 u74 74),Z3032,Z3032⟩⟩,⟨⟨(R Z718 u74 74),Z4247,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1638 32),Z5610,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2362 48),Z6536,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3182 u54 54),(R (R Z7435 u25 25) u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨Z182,Z3489,Z7767,Z182⟩,⟨Z1019,Z4985,Z1019,Z1019⟩,⟨Z1867,Z5869,Z1867,Z1867⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6892,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨(R Z349 u69 69),Z3758,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1238 96),Z5178,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2113,Z6110,Z2113,Z2113⟩,⟨(R Z2866 u54 54),Z7069,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z600,Z3979,Z600,Z600⟩,⟨(R u85 Z1512 85),Z5353,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2242,Z6314,Z2242,Z2242⟩,⟨Z3074,(R (R (R Z7247 u25 25) u74 74) u89 89),Z3074,Z3074⟩⟩,⟨⟨Z747,Z4689,Z747,Z747⟩,⟨(R u96 Z1656 96),Z5668,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2405 48),Z6632,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7494,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z249,Z3540,Z249,Z249⟩,⟨(R u85 Z1070 85),Z5059,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1954 101),(R Z5964 u74 74),(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2664,(R (R Z6935 u25 25) u89 89),Z2664,Z2664⟩⟩,⟨⟨Z400,Z3800,Z400,Z400⟩,⟨(R (R Z1357 u74 74) u89 89),Z5224,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2150,Z6160,Z2150,Z2150⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7119 u25 25) u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z639 u9 9),Z4043,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1549 96),Z5394,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2281 112),Z6380,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3107,Z7298,Z3107,Z3107⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4773,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1756,Z5707,Z1756,Z1756⟩,⟨(R u112 Z2437 112),(R Z6731 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3331,Z7537,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3341,(R (R Z7585 u25 25) u89 89),(R u1 Z14 1)⟩,⟨Z883,Z4789,Z883,Z883⟩,⟨(R Z1762 u97 97),Z5733,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2462 48),Z6738,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z257,Z3613,Z257,Z257⟩,⟨Z1095,Z5064,Z1095,Z1095⟩,⟨(R u101 Z1959 101),Z5978,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2673,(R (R Z6948 u25 25) u89 89),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z443 65),Z3827,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1380,Z5237,Z1380,Z1380⟩,⟨Z2159,(R Z6174 u74 74),Z2159,Z2159⟩,⟨Z2979,(R (R Z7127 u25 25) u89 89),Z2979,Z2979⟩⟩,⟨⟨Z647,Z4053,Z647,Z647⟩,⟨(R u96 Z1560 96),Z5412,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2295,Z6400,Z2295,Z2295⟩,⟨Z3115,Z7310,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3399,Z7630,(R u65 Z118 65)⟩,⟨(R Z934 u81 81),Z4866,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1817 u97 97),Z5776,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2483 112),(R (R Z6795 u25 25) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3645,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1148,Z5105,Z1148,Z1148⟩,⟨(R u119 (R u101 Z2019 101) 119),(R Z6036 u74 74),(R u119 (R u101 Z2019 101) 119),(R u119 (R u101 Z2019 101) 119)⟩,⟨(R u118 Z2778 118),Z6992,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3858,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),Z5265,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2201,(R Z6226 u74 74),Z2201,Z2201⟩,⟨Z3006,(R Z7178 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z678,Z4177,Z678,Z678⟩,⟨(R u96 Z1604 96),Z5573,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u101 Z2339 101),(R (R Z6500 u25 25) u89 89),(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3150,Z7380,Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3445,(R (R Z7720 u25 25) u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨Z989,Z4931,Z989,Z989⟩,⟨Z1852,Z5837,Z1852,Z1852⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6849,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z320,Z3697,Z320,Z320⟩,⟨(R u32 Z1210 32),Z5141,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),Z6076,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 Z2832 119),(R Z7043 u74 74),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z560,Z3877,Z560,Z560⟩,⟨(R u96 Z1457 96),Z5311,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2229,Z6272,Z2229,Z2229⟩,⟨Z3044,(R Z7218 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z724,Z4397,Z724,Z724⟩,⟨(R u96 Z1645 96),Z5632,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),Z6564,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3207,(R (R Z7443 u25 25) u89 89),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z187,Z3500,Z7784,Z187⟩,⟨Z1027,Z5002,Z1027,Z1027⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z5879,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2628,(R Z6904 u74 74),Z2628,Z2628⟩⟩,⟨⟨Z356,Z3763,Z356,Z356⟩,⟨Z1321,Z5189,Z1321,Z1321⟩,⟨Z2122,Z6120,Z2122,Z2122⟩,⟨(R u113 Z2924 113),Z7076,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z617 u74 74),Z3997,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1522 32),Z5363,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2254 48),Z6338,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3086,(R Z7259 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z768,Z4734,Z768,Z768⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5684,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2410 48),Z6668,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7513 u25 25) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,Z7590,(R u65 Z25 65)⟩,⟨(R (R Z906 u2 2) u50 50),Z4798,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5743,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2471 48),(R (R (R Z6753 u25 25) u74 74) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z267,Z3617,Z267,Z267⟩,⟨(R (R Z1120 u21 21) u54 54),Z5068,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨(R u118 Z1970 118),Z5992,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2677,Z6962,Z2677,Z2677⟩⟩,⟨⟨Z471,Z3831,Z471,Z471⟩,⟨Z1395,Z5247,Z1395,Z1395⟩,⟨Z2170,(R Z6182 u74 74),Z2170,Z2170⟩,⟨Z2988,Z7136,Z2988,Z2988⟩⟩,⟨⟨Z656,Z4123,Z656,Z656⟩,⟨(R u32 Z1575 32),Z5416,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2311,(R (R Z6408 u25 25) u89 89),Z2311,Z2311⟩,⟨Z3125,Z7325,Z3125,Z3125⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3420,(R (R Z7694 u25 25) u89 89),(R u65 Z128 65)⟩,⟨(R (R Z960 u3 3) u51 51),Z4904,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1821,Z5787,Z1821,Z1821⟩,⟨(R u49 Z2500 49),Z6808,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z298 u69 69),Z3652,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1177 85),Z5122,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2039 48),Z6046,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7002,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z541,Z3862,Z541,Z541⟩,⟨(R u32 Z1426 32),Z5272,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2205,Z6238,Z2205,Z2205⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7191 u25 25) u74 74) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z689,Z4211,Z689,Z689⟩,⟨(R u96 Z1608 96),Z5583,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2349 48),(R (R Z6512 u25 25) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3156 u117 117),Z7402,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨Z175,Z3454,(R (R Z7731 u25 25) u89 89),Z175⟩,⟨Z999,Z4945,Z999,Z999⟩,⟨Z1857,Z5856,Z1857,Z1857⟩,⟨(R u113 Z2557 113),Z6866,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z332,Z3706,Z332,Z332⟩,⟨(R u32 Z1218 32),Z5146,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2083,Z6092,Z2083,Z2083⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7053,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z564,Z3881,Z564,Z564⟩,⟨Z1476,Z5335,Z1476,Z1476⟩,⟨Z2233,Z6290,Z2233,Z2233⟩,⟨Z3048,(R Z7225 u74 74),Z3048,Z3048⟩⟩,⟨⟨Z738,Z4519,Z738,Z738⟩,⟨(R u96 Z1649 96),Z5649,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),Z6576,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R Z3235 u55 55),Z7454,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z191,Z3510,Z7840,Z191⟩,⟨Z1035,Z5014,Z1035,Z1035⟩,⟨Z1924,Z5946,Z1924,Z1924⟩,⟨Z2648,Z6917,Z2648,Z2648⟩⟩,⟨⟨Z366,Z3771,Z366,Z366⟩,⟨Z1327,Z5196,Z1327,Z1327⟩,⟨(R Z2134 u97 97),Z6132,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u113 Z2936 113),Z7097,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z622,Z4021,Z622,Z622⟩,⟨(R u32 Z1532 32),Z5374,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2261 48),Z6350,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3098,(R Z7275 u74 74),Z3098,Z3098⟩⟩,⟨⟨Z775,Z4751,Z775,Z775⟩,⟨(R (R Z1735 u2 2) u50 50),Z5695,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2430 112),Z6716,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3320,(R (R Z7520 u25 25) u89 89),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3382,Z7599,(R u65 Z65 65)⟩,⟨Z921,Z4843,Z921,Z921⟩,⟨Z1798,Z5747,Z1798,Z1798⟩,⟨(R u112 Z2475 112),(R Z6761 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z272 u2 2),Z3632,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5072,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u101 Z2004 101),Z6006,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R (R (R (R Z2705 u21 21) u37 37) u54 54) u55 55),Z6970,(R (R (R (R Z2705 u21 21) u37 37) u54 54) u55 55),(R (R (R (R Z2705 u21 21) u37 37) u54 54) u55 55)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3848,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1406,Z5255,Z1406,Z1406⟩,⟨(R Z2184 u74 74),(R Z6194 u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z2993,Z7144,Z2993,Z2993⟩⟩,⟨⟨(R Z665 u69 69),Z4137,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1580 32),Z5505,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2327,Z6424,Z2327,Z2327⟩,⟨Z3132,(R (R Z7347 u25 25) u89 89),Z3132,Z3132⟩⟩⟩,⟨⟨⟨Z141,Z3430,(R (R Z7699 u25 25) u89 89),Z141⟩,⟨Z971,Z4915,Z971,Z971⟩,⟨Z1833,Z5815,Z1833,Z1833⟩,⟨(R u113 Z2506 113),(R (R Z6830 u25 25) u89 89),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z303,Z3660,Z303,Z303⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5128,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u48 Z2047 48),(R (R Z6057 u25 25) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2818 119),Z7016,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z545,Z3868,Z545,Z545⟩,⟨(R u96 Z1440 96),Z5293,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2217,(R (R Z6250 u25 25) u89 89),Z2217,Z2217⟩,⟨Z3029,(R Z7202 u74 74),Z3029,Z3029⟩⟩,⟨⟨Z694,Z4233,Z694,Z694⟩,⟨(R u32 Z1632 32),Z5597,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2359 48),(R (R Z6528 u25 25) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3179 u54 54),Z7416,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨Z179,Z3462,Z7738,Z179⟩,⟨Z1015,Z4979,Z1015,Z1015⟩,⟨Z1864,Z5863,Z1864,Z1864⟩,⟨(R u113 Z2604 113),Z6888,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z346,Z3719,Z346,Z346⟩,⟨(R u96 Z1232 96),Z5160,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6104 u74 74),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R (R Z2861 u54 54) u55 55),Z7059,(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩⟩,⟨⟨Z588,Z3886,Z588,Z588⟩,⟨(R u85 Z1501 85),Z5339,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2237,(R (R Z6306 u25 25) u89 89),Z2237,Z2237⟩,⟨Z3052,(R (R (R Z7242 u25 25) u74 74) u89 89),Z3052,Z3052⟩⟩,⟨⟨Z742,Z4625,Z742,Z742⟩,⟨(R u96 Z1653 96),Z5660,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2402 48),Z6592,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3264,(R (R Z7490 u25 25) u89 89),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3531,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1039,Z5056,Z1039,Z1039⟩,⟨(R Z1950 u54 54),Z5958,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6925,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z378,Z3794,Z378,Z378⟩,⟨(R (R Z1354 u74 74) u89 89),Z5203,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2144,Z6146,Z2144,Z2144⟩,⟨Z2959,Z7105,Z2959,Z2959⟩⟩,⟨⟨Z633,Z4037,Z633,Z633⟩,⟨(R u96 Z1546 96),Z5380,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),Z6366,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3103,Z7294,Z3103,Z3103⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4758,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1751,Z5704,Z1751,Z1751⟩,⟨(R u112 Z2434 112),Z6722,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3326,Z7529,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3393,Z7612,(R Z87 u74 74)⟩,⟨(R Z930 u81 81),Z4861,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1812 u97 97),Z5760,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2479 112),Z6780,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z290,Z3639,Z290,Z290⟩,⟨(R u85 Z1129 85),Z5091,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u119 (R u101 Z2015 101) 119),Z6024,(R u119 (R u101 Z2015 101) 119),(R u119 (R u101 Z2015 101) 119)⟩,⟨(R u118 Z2774 118),(R (R Z6986 u25 25) u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z518,Z3854,Z518,Z518⟩,⟨(R Z1410 u89 89),Z5261,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R Z2188 u74 74),(R Z6208 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z2997,Z7161,Z2997,Z2997⟩⟩,⟨⟨(R Z670 u69 69),Z4155,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1600 96),Z5529,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2333,Z6444,Z2333,Z2333⟩,⟨Z3141,Z7355,Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z161,Z3436,(R (R Z7712 u25 25) u89 89),Z161⟩,⟨(R Z984 u81 81),Z4925,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1845,Z5832,Z1845,Z1845⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z6837 u25 25) u89 89),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z310,Z3677,Z310,Z310⟩,⟨(R u119 Z1192 119),Z5137,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2061 112),Z6064,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2822 119),(R Z7037 u74 74),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z550,Z3873,Z550,Z550⟩,⟨(R u96 Z1450 96),Z5304,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2224,Z6260,Z2224,Z2224⟩,⟨Z3034,(R Z7212 u74 74),Z3034,Z3034⟩⟩,⟨⟨(R Z719 u74 74),Z4335,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1640 32),Z5624,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2363 48),Z6542,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3184 u54 54),(R (R Z7437 u25 25) u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨Z183,Z3493,Z7768,Z183⟩,⟨Z1021,Z4992,Z1021,Z1021⟩,⟨Z1868,Z5870,Z1868,Z1868⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6894,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R Z350 u69 69),Z3759,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1241 96),Z5183,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2115,Z6112,Z2115,Z2115⟩,⟨(R u119 (R u118 Z2867 118) 119),(R (R Z7071 u25 25) u89 89),(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨Z601,Z3981,Z601,Z601⟩,⟨(R Z1515 u89 89),Z5357,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2243 48),Z6322,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3075,(R Z7248 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z748,Z4717,Z748,Z748⟩,⟨(R u96 Z1657 96),Z5669,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2406 48),Z6644,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7495,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z250,Z3542,Z250,Z250⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5060,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u101 Z1955 101),Z5966,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2669,Z6936,Z2669,Z2669⟩⟩,⟨⟨Z401,Z3801,Z401,Z401⟩,⟨(R (R Z1358 u74 74) u89 89),Z5225,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2153,Z6162,Z2153,Z2153⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7121 u25 25) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z640 u9 9),Z4045,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1556 96),Z5404,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2285 112),Z6390,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3108,Z7300,Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4774,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1758,Z5712,Z1758,Z1758⟩,⟨(R u48 Z2456 48),Z6732,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3333,(R (R Z7578 u25 25) u89 89),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3351,(R (R Z7586 u25 25) u89 89),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z894,Z4792,Z894,Z894⟩,⟨(R Z1763 u97 97),Z5738,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2465 48),Z6739,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z261,Z3614,Z261,Z261⟩,⟨Z1107,Z5065,Z1107,Z1107⟩,⟨(R u118 (R u101 Z1960 101) 118),Z5980,(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨Z2674,Z6952,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z447 65),Z3828,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1381 u25 25),Z5240,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2162,(R Z6176 u74 74),Z2162,Z2162⟩,⟨Z2982,Z7130,Z2982,Z2982⟩⟩,⟨⟨Z650,Z4083,Z650,Z650⟩,⟨(R u96 Z1561 96),Z5413,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2301,(R (R Z6405 u25 25) u89 89),Z2301,Z2301⟩,⟨Z3119,Z7311,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3412,(R (R Z7688 u25 25) u89 89),(R u65 Z125 65)⟩,⟨Z936,Z4891,Z936,Z936⟩,⟨Z1818,Z5779,Z1818,Z1818⟩,⟨(R u112 Z2484 112),Z6796,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3647,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5110,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u119 Z2022 119),Z6038,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u118 Z2779 118),Z6994,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3859,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z5266,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2202,(R Z6228 u74 74),Z2202,Z2202⟩,⟨Z3009,(R Z7181 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z679,Z4181,Z679,Z679⟩,⟨(R u96 Z1605 96),Z5574,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2340,(R (R Z6506 u25 25) u89 89),Z2340,Z2340⟩,⟨(R Z3152 u117 117),Z7398,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨Z172,Z3446,(R (R Z7721 u25 25) u89 89),Z172⟩,⟨Z991,Z4932,Z991,Z991⟩,⟨Z1853,Z5849,Z1853,Z1853⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6850,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R Z321 u3 3),Z3699,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1212 32),Z5143,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2071 112),Z6078,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 Z2833 119),(R Z7044 u74 74),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z561,Z3878,Z561,Z561⟩,⟨(R u96 Z1458 96),Z5312,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2230,Z6284,Z2230,Z2230⟩,⟨Z3045,(R Z7220 u74 74),Z3045,Z3045⟩⟩,⟨⟨Z735,Z4467,Z735,Z735⟩,⟨(R u96 Z1646 96),Z5634,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),Z6566,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3211,Z7446,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z188,Z3503,Z7785,Z188⟩,⟨Z1029,Z5007,Z1029,Z1029⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z5895,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z2645,(R (R (R Z6906 u25 25) u74 74) u89 89),Z2645,Z2645⟩⟩,⟨⟨Z357,Z3764,Z357,Z357⟩,⟨Z1322,Z5191,Z1322,Z1322⟩,⟨(R Z2130 u97 97),(R (R Z6126 u25 25) u89 89),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2927 113),(R (R Z7084 u25 25) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z618,Z4001,Z618,Z618⟩,⟨(R u32 Z1523 32),Z5368,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2255 48),Z6340,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3087,(R Z7262 u74 74),Z3087,Z3087⟩⟩,⟨⟨Z772,Z4741,Z772,Z772⟩,⟨Z1712,Z5692,Z1712,Z1712⟩,⟨(R u48 Z2411 48),Z6672,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3317,(R (R Z7515 u25 25) u89 89),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3372,Z7591,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R Z907 u2 2) u50 50),Z4828,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5744,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2472 112),(R Z6754 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z268 u2 2),Z3618,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R Z1121 u54 54),Z5069,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1977,Z5994,Z1977,Z1977⟩,⟨Z2678,Z6964,Z2678,Z2678⟩⟩,⟨⟨Z472,Z3832,Z472,Z472⟩,⟨Z1396,Z5250,Z1396,Z1396⟩,⟨Z2176,(R Z6184 u74 74),Z2176,Z2176⟩,⟨Z2989,Z7138,Z2989,Z2989⟩⟩,⟨⟨Z657,Z4129,Z657,Z657⟩,⟨(R u32 Z1576 32),Z5417,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2314,Z6410,Z2314,Z2314⟩,⟨(R Z3127 u57 57),(R (R Z7343 u25 25) u89 89),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3424,(R (R Z7695 u25 25) u89 89),(R u65 Z129 65)⟩,⟨(R (R Z962 u3 3) u51 51),Z4909,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1822,Z5788,Z1822,Z1822⟩,⟨(R u49 Z2501 49),Z6809,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z299,Z3654,Z299,Z299⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5124,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u48 Z2041 48),Z6048,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7003,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z542,Z3863,Z542,Z542⟩,⟨(R u32 Z1430 32),Z5274,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2208,Z6240,Z2208,Z2208⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7192 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z690,Z4213,Z690,Z690⟩,⟨(R u32 Z1627 32),Z5585,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2350 48),(R (R Z6522 u25 25) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3157 u117 117),Z7404,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨Z176,Z3455,(R (R Z7732 u25 25) u89 89),Z176⟩,⟨Z1005,Z4946,Z1005,Z1005⟩,⟨Z1858,Z5857,Z1858,Z1858⟩,⟨(R u113 Z2558 113),(R Z6884 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z333,Z3708,Z333,Z333⟩,⟨(R u32 Z1219 32),Z5147,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2084,Z6094,Z2084,Z2084⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7055,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z565,Z3883,Z565,Z565⟩,⟨Z1482,Z5336,Z1482,Z1482⟩,⟨Z2234,Z6294,Z2234,Z2234⟩,⟨Z3049,(R (R (R Z7238 u25 25) u74 74) u89 89),Z3049,Z3049⟩⟩,⟨⟨Z739,Z4535,Z739,Z739⟩,⟨(R u96 Z1650 96),Z5650,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),Z6578,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3236 u55 55),Z7455,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z192,Z3512,Z192,Z192⟩,⟨Z1036,Z5015,Z1036,Z1036⟩,⟨(R (R Z1945 u37 37) u54 54),Z5951,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6921 u25 25) u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z372,Z3773,Z372,Z372⟩,⟨Z1333,Z5197,Z1333,Z1333⟩,⟨(R Z2135 u97 97),Z6134,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z2942 u89 89),Z7098,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z627,Z4023,Z627,Z627⟩,⟨(R u32 Z1533 32),Z5375,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),(R (R Z6358 u25 25) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3099,(R Z7280 u74 74),Z3099,Z3099⟩⟩,⟨⟨Z777,Z4755,Z777,Z777⟩,⟨(R (R Z1736 u2 2) u50 50),Z5697,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2431 112),Z6718,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3321,(R (R Z7521 u25 25) u89 89),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3384,Z7602,(R u65 Z67 65)⟩,⟨Z922,Z4846,Z922,Z922⟩,⟨Z1800,Z5749,Z1800,Z1800⟩,⟨(R u112 Z2476 112),Z6764,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z284,Z3633,Z284,Z284⟩,⟨(R u85 Z1126 85),Z5077,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u119 (R u101 Z2006 101) 119),Z6008,(R u119 (R u101 Z2006 101) 119),(R u119 (R u101 Z2006 101) 119)⟩,⟨(R u118 Z2771 118),(R (R Z6982 u25 25) u89 89),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3849,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1407 u89 89),Z5258,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2185 u74 74),(R Z6196 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2994,Z7152,Z2994,Z2994⟩⟩,⟨⟨(R Z666 u69 69),Z4141,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1581 32),Z5508,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u101 Z2329 101),Z6426,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3134,(R (R Z7350 u25 25) u89 89),Z3134,Z3134⟩⟩⟩,⟨⟨⟨Z158,Z3432,(R (R Z7702 u25 25) u89 89),Z158⟩,⟨Z972,Z4916,Z972,Z972⟩,⟨Z1834,Z5816,Z1834,Z1834⟩,⟨(R u113 Z2508 113),(R (R Z6832 u25 25) u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z304,Z3671,Z304,Z304⟩,⟨(R u85 Z1188 85),Z5132,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2048 48),(R (R Z6058 u25 25) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2819 119),Z7019,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z546,Z3869,Z546,Z546⟩,⟨(R u96 Z1444 96),Z5298,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2218,(R (R Z6252 u25 25) u89 89),Z2218,Z2218⟩,⟨Z3030,(R (R (R Z7204 u25 25) u74 74) u89 89),Z3030,Z3030⟩⟩,⟨⟨Z695,Z4235,Z695,Z695⟩,⟨(R u32 Z1633 32),Z5601,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2360 48),(R (R Z6530 u25 25) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3180 u54 54),Z7417,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨Z180,Z3465,Z7751,Z180⟩,⟨Z1017,Z4981,Z1017,Z1017⟩,⟨Z1865,Z5865,Z1865,Z1865⟩,⟨(R u113 Z2605 113),(R (R Z6890 u25 25) u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z347 u69 69),Z3738,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1235 96),Z5167,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6106,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R (R Z2864 u54 54) u55 55),Z7061,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z590,Z3973,Z590,Z590⟩,⟨(R u85 Z1506 85),Z5342,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2238,(R (R Z6308 u25 25) u89 89),Z2238,Z2238⟩,⟨Z3054,(R (R (R Z7245 u25 25) u74 74) u89 89),Z3054,Z3054⟩⟩,⟨⟨Z745,Z4671,Z745,Z745⟩,⟨(R u96 Z1654 96),Z5662,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2403 48),Z6594,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7491,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3533,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1040,Z5057,Z1040,Z1040⟩,⟨(R u101 Z1951 101),Z5960,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2659,Z6926,Z2659,Z2659⟩⟩,⟨⟨Z379,Z3797,Z379,Z379⟩,⟨(R Z1355 u89 89),Z5211,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2145,Z6148,Z2145,Z2145⟩,⟨Z2962,Z7106,Z2962,Z2962⟩⟩,⟨⟨Z634,Z4039,Z634,Z634⟩,⟨(R u96 Z1547 96),Z5381,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),Z6376,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3104,(R (R Z7296 u25 25) u89 89),Z3104,Z3104⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4763,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1752,Z5705,Z1752,Z1752⟩,⟨(R u112 Z2435 112),Z6724,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3327,Z7532,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3394,Z7615,(R u65 Z115 65)⟩,⟨(R Z931 u81 81),Z4862,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1813 u97 97),Z5764,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2480 112),(R (R Z6782 u25 25) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z291,Z3641,Z291,Z291⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5097,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u101 Z2016 101),Z6030,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R u118 Z2775 118),(R (R Z6989 u25 25) u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z519,Z3855,Z519,Z519⟩,⟨Z1411,Z5262,Z1411,Z1411⟩,⟨Z2189,(R Z6210 u74 74),Z2189,Z2189⟩,⟨Z2998,Z7171,Z2998,Z2998⟩⟩,⟨⟨Z671,Z4157,Z671,Z671⟩,⟨(R u96 Z1601 96),Z5537,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u101 Z2335 101),(R (R Z6494 u25 25) u89 89),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3143,Z7359,Z3143,Z3143⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3437,(R (R Z7715 u25 25) u89 89),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z985 u81 81),Z4926,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1846,Z5834,Z1846,Z1846⟩,⟨(R u113 Z2550 113),(R (R Z6838 u25 25) u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z314,Z3679,Z314,Z314⟩,⟨(R u119 Z1193 119),Z5138,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2064 112),Z6066,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2823 119),(R Z7038 u74 74),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z551,Z3874,Z551,Z551⟩,⟨(R u96 Z1451 96),Z5305,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2225,Z6266,Z2225,Z2225⟩,⟨Z3035,(R Z7213 u74 74),Z3035,Z3035⟩⟩,⟨⟨(R Z720 u74 74),Z4361,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1642 32),Z5625,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),Z6544,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u118 Z3189 118),(R (R Z7438 u25 25) u89 89),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨Z184,Z3495,Z7776,Z184⟩,⟨Z1023,Z4994,Z1023,Z1023⟩,⟨Z1869,Z5871,Z1869,Z1869⟩,⟨(R u113 Z2615 113),Z6895,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z352 u69 69),Z3760,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1242 96),Z5184,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2116,Z6114,Z2116,Z2116⟩,⟨(R u119 (R u118 Z2870 118) 119),Z7072,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨(R Z613 u74 74),Z3991,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1519,Z5359,Z1519,Z1519⟩,⟨(R u48 Z2248 48),Z6324,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3077,(R Z7250 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z749,Z4719,Z749,Z749⟩,⟨(R u96 Z1658 96),Z5671,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2407 48),Z6646,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7498,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z251,Z3564,Z251,Z251⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5061,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u118 (R u101 Z1956 101) 118),Z5968,(R u118 (R u101 Z1956 101) 118),(R u118 (R u101 Z1956 101) 118)⟩,⟨Z2670,Z6937,Z2670,Z2670⟩⟩,⟨⟨Z403,Z3806,Z403,Z403⟩,⟨(R Z1359 u74 74),Z5230,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2154,Z6164,Z2154,Z2154⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7122 u25 25) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z643 u9 9),Z4047,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1557 96),Z5405,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2286 112),Z6392,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3109,Z7301,Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4778,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1759 u97 97),Z5713,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2457 48),Z6733,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3335,(R (R Z7579 u25 25) u89 89),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R (R Z7587 u25 25) u89 89),(R u65 Z19 65)⟩,⟨(R Z904 u2 2),Z4794,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1765,Z5741,Z1765,Z1765⟩,⟨(R u48 Z2466 48),Z6741,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z262,Z3615,Z262,Z262⟩,⟨(R Z1116 u21 21),Z5066,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u118 Z1967 118),(R (R Z5986 u25 25) u89 89),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2675,(R (R Z6960 u25 25) u89 89),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z450 65),Z3829,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1385,Z5241,Z1385,Z1385⟩,⟨Z2164,(R Z6178 u74 74),Z2164,Z2164⟩,⟨Z2984,Z7131,Z2984,Z2984⟩⟩,⟨⟨Z651,Z4119,Z651,Z651⟩,⟨(R u32 Z1573 32),Z5414,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2302,(R (R Z6406 u25 25) u89 89),Z2302,Z2302⟩,⟨Z3120,(R (R Z7321 u25 25) u89 89),Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3417,(R (R Z7690 u25 25) u89 89),(R u65 Z126 65)⟩,⟨Z941,Z4900,Z941,Z941⟩,⟨Z1819,Z5784,Z1819,Z1819⟩,⟨(R u112 Z2485 112),Z6797,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3649,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1173 u55 55),Z5116,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2035 48),Z6040,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2780 118),Z6995,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3860,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5267,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2203,(R Z6230 u74 74),Z2203,Z2203⟩,⟨Z3018,(R Z7182 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z680,Z4187,Z680,Z680⟩,⟨(R u96 Z1606 96),Z5576,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u101 Z2341 101),(R (R Z6508 u25 25) u89 89),(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨(R Z3153 u117 117),(R (R Z7400 u25 25) u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨Z173,Z3447,(R (R Z7722 u25 25) u89 89),Z173⟩,⟨Z992,Z4940,Z992,Z992⟩,⟨Z1854,Z5852,Z1854,Z1854⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6853,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R Z323 u3 3),Z3703,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1215 32),Z5144,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2073 112),Z6080,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z7046 u74 74),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z562,Z3879,Z562,Z562⟩,⟨Z1463,Z5317,Z1463,Z1463⟩,⟨Z2231,Z6286,Z2231,Z2231⟩,⟨Z3046,(R Z7221 u74 74),Z3046,Z3046⟩⟩,⟨⟨Z736,Z4509,Z736,Z736⟩,⟨(R u96 Z1647 96),Z5635,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),Z6573,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3223,Z7447,Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z189,Z3505,Z7820,Z189⟩,⟨Z1030,Z5012,Z1030,Z1030⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z5930,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z2646,(R Z6907 u74 74),Z2646,Z2646⟩⟩,⟨⟨Z359,Z3765,Z359,Z359⟩,⟨Z1324,Z5192,Z1324,Z1324⟩,⟨(R Z2131 u97 97),(R (R Z6128 u25 25) u89 89),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u113 Z2930 113),Z7085,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z620,Z4007,Z620,Z620⟩,⟨(R u32 Z1530 32),Z5369,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2259 48),Z6342,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3093,(R Z7263 u74 74),Z3093,Z3093⟩⟩,⟨⟨Z773,Z4744,Z773,Z773⟩,⟨(R Z1733 u50 50),Z5693,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2428 112),Z6712,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3318,(R (R Z7516 u25 25) u89 89),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3375,Z7594,(R u65 Z62 65)⟩,⟨(R (R Z908 u2 2) u50 50),Z4831,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5745,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2473 112),(R Z6755 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z269 u2 2),Z3619,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u85 Z1122 85),Z5070,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1999 u37 37),Z5996,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2679,Z6965,Z2679,Z2679⟩⟩,⟨⟨Z475,Z3842,Z475,Z475⟩,⟨Z1403,Z5252,Z1403,Z1403⟩,⟨Z2179,(R (R (R Z6190 u25 25) u74 74) u89 89),Z2179,Z2179⟩,⟨Z2991,Z7139,Z2991,Z2991⟩⟩,⟨⟨Z660,Z4131,Z660,Z660⟩,⟨(R u32 Z1578 32),Z5459,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2319 u37 37),Z6414,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R Z3130 u57 57),(R (R Z7344 u25 25) u89 89),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3427,(R (R Z7696 u25 25) u89 89),(R u65 Z130 65)⟩,⟨Z967,Z4910,Z967,Z967⟩,⟨Z1824,Z5801,Z1824,Z1824⟩,⟨(R u49 Z2504 49),Z6811,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨Z300,Z3656,Z300,Z300⟩,⟨(R u85 Z1185 85),Z5126,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2044 48),Z6050,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7006,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z543,Z3864,Z543,Z543⟩,⟨(R u32 Z1431 32),Z5280,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2209,Z6242,Z2209,Z2209⟩,⟨Z3026,(R Z7193 u74 74),Z3026,Z3026⟩⟩,⟨⟨Z692,Z4227,Z692,Z692⟩,⟨(R u32 Z1628 32),Z5586,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2351 48),(R (R Z6524 u25 25) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3158,(R (R Z7412 u25 25) u89 89),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z177,Z3456,Z7734,Z177⟩,⟨Z1008,Z4956,Z1008,Z1008⟩,⟨Z1859,Z5859,Z1859,Z1859⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6885,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z336,Z3710,Z336,Z336⟩,⟨(R u32 Z1221 32),Z5150,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2105 u9 9),Z6098,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R u119 (R Z2839 u117 117) 119),(R (R Z7057 u25 25) u89 89),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z567,Z3884,Z567,Z567⟩,⟨(R (R Z1488 u21 21) u25 25),Z5337,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2235,Z6296,Z2235,Z2235⟩,⟨Z3050,(R (R (R Z7239 u25 25) u74 74) u89 89),Z3050,Z3050⟩⟩,⟨⟨Z740,Z4617,Z740,Z740⟩,⟨(R u96 Z1651 96),Z5652,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),Z6580,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u119 Z3248 119),Z7458,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z193,Z3515,Z193,Z193⟩,⟨Z1037,Z5029,Z1037,Z1037⟩,⟨(R Z1946 u37 37),Z5954,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6922,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z374,Z3774,Z374,Z374⟩,⟨Z1348,Z5198,Z1348,Z1348⟩,⟨Z2136,Z6136,Z2136,Z2136⟩,⟨Z2946,Z7100,Z2946,Z2946⟩⟩,⟨⟨Z628,Z4025,Z628,Z628⟩,⟨(R u32 Z1534 32),Z5376,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),(R (R Z6360 u25 25) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3100,(R Z7281 u74 74),Z3100,Z3100⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4756,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5701,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2432 112),(R (R Z6720 u25 25) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3323,Z7522,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3385,Z7603,(R u65 Z68 65)⟩,⟨Z923,Z4848,Z923,Z923⟩,⟨Z1809,Z5751,Z1809,Z1809⟩,⟨(R u112 Z2477 112),(R (R Z6768 u25 25) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z288,Z3635,Z288,Z288⟩,⟨(R u85 Z1127 85),Z5078,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z2007 101),Z6018,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R u118 Z2772 118),(R (R Z6983 u25 25) u89 89),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3850,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1408 u89 89),Z5259,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2186 u74 74),(R Z6198 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z2995,Z7155,Z2995,Z2995⟩⟩,⟨⟨(R Z668 u69 69),Z4143,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1582 32),Z5511,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u101 Z2330 101),Z6440,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3135,(R (R Z7351 u25 25) u89 89),Z3135,Z3135⟩⟩⟩,⟨⟨⟨Z159,Z3433,(R (R Z7703 u25 25) u89 89),Z159⟩,⟨Z980,Z4921,Z980,Z980⟩,⟨Z1843,Z5820,Z1843,Z1843⟩,⟨(R u113 Z2512 113),(R (R Z6833 u25 25) u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z308,Z3672,Z308,Z308⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5133,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u48 Z2050 48),(R (R Z6059 u25 25) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2820 119),Z7025,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z547,Z3870,Z547,Z547⟩,⟨(R u96 Z1445 96),Z5300,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2219,Z6254,Z2219,Z2219⟩,⟨Z3031,(R Z7206 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z697,Z4243,Z697,Z697⟩,⟨(R u32 Z1636 32),Z5603,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2361 48),(R (R Z6532 u25 25) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3181,(R (R Z7434 u25 25) u89 89),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z181,Z3488,Z7757,Z181⟩,⟨Z1018,Z4984,Z1018,Z1018⟩,⟨Z1866,Z5868,Z1866,Z1866⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6891,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨(R Z348 u69 69),Z3756,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1236 96),Z5173,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2110,Z6108,Z2110,Z2110⟩,⟨(R Z2865 u55 55),Z7062,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z591,Z3977,Z591,Z591⟩,⟨(R u85 Z1507 85),Z5345,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2240,Z6310,Z2240,Z2240⟩,⟨Z3073,(R (R (R Z7246 u25 25) u74 74) u89 89),Z3073,Z3073⟩⟩,⟨⟨Z746,Z4677,Z746,Z746⟩,⟨(R u96 Z1655 96),Z5664,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2404 48),Z6596,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7492,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z247,Z3534,Z247,Z247⟩,⟨Z1041,Z5058,Z1041,Z1041⟩,⟨(R u118 (R u101 Z1953 101) 118),(R Z5962 u74 74),(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨Z2663,Z6933,Z2663,Z2663⟩⟩,⟨⟨Z380,Z3799,Z380,Z380⟩,⟨(R (R Z1356 u74 74) u89 89),Z5217,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2146,Z6158,Z2146,Z2146⟩,⟨Z2965,(R (R Z7118 u25 25) u89 89),Z2965,Z2965⟩⟩,⟨⟨Z638,Z4041,Z638,Z638⟩,⟨(R u96 Z1548 96),Z5393,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2280 112),Z6378,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3105,Z7297,Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4772,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1753,Z5706,Z1753,Z1753⟩,⟨(R u112 Z2436 112),Z6728,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3328,Z7533,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3395,Z7620,(R u65 Z116 65)⟩,⟨(R Z932 u81 81),Z4863,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1814 u97 97),Z5765,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2481 112),Z6783,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z292,Z3642,Z292,Z292⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5100,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u119 (R u101 Z2017 101) 119),Z6032,(R u119 (R u101 Z2017 101) 119),(R u119 (R u101 Z2017 101) 119)⟩,⟨(R u118 Z2776 118),(R (R Z6990 u25 25) u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z522,Z3856,Z522,Z522⟩,⟨(R Z1412 u89 89),Z5263,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2191,(R Z6212 u74 74),Z2191,Z2191⟩,⟨Z2999,(R Z7173 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z676,Z4167,Z676,Z676⟩,⟨(R u96 Z1602 96),Z5547,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u101 Z2336 101),(R (R Z6496 u25 25) u89 89),(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3144,Z7363,Z3144,Z3144⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3439,(R (R Z7716 u25 25) u89 89),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z986 u81 81),Z4927,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1847,Z5835,Z1847,Z1847⟩,⟨(R u113 Z2551 113),Z6841,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z315,Z3680,Z315,Z315⟩,⟨(R u32 Z1203 32),Z5139,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2065 112),Z6068,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2830 119),(R Z7040 u74 74),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z554,Z3875,Z554,Z554⟩,⟨(R u96 Z1452 96),Z5306,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2226,Z6268,Z2226,Z2226⟩,⟨Z3038,(R (R (R Z7216 u25 25) u74 74) u89 89),Z3038,Z3038⟩⟩,⟨⟨Z721,Z4371,Z721,Z721⟩,⟨(R u96 Z1643 96),Z5629,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),Z6548,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u118 Z3201 118),(R (R Z7441 u25 25) u89 89),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨Z185,Z3496,Z7779,Z185⟩,⟨Z1024,Z4996,Z1024,Z1024⟩,⟨Z1870,Z5872,Z1870,Z1870⟩,⟨(R u113 Z2616 113),Z6898,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,Z3761,Z353,Z353⟩,⟨(R u96 Z1247 96),Z5185,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2119,Z6116,Z2119,Z2119⟩,⟨(R u119 Z2873 119),Z7073,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R Z614 u74 74),Z3993,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1520 32),Z5360,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2249 48),Z6326,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3078,(R Z7251 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z761,Z4727,Z761,Z761⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5681,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2408 48),Z6648,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7499,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z255,Z3572,Z255,Z255⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5062,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u101 Z1957 101),Z5970,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2671,Z6939,Z2671,Z2671⟩⟩,⟨⟨Z404,Z3823,Z404,Z404⟩,⟨Z1360,Z5235,Z1360,Z1360⟩,⟨Z2155,(R Z6170 u74 74),Z2155,Z2155⟩,⟨Z2973,(R (R Z7125 u25 25) u89 89),Z2973,Z2973⟩⟩,⟨⟨(R Z644 u9 9),Z4049,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1558 96),Z5408,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2287 112),Z6396,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3113,Z7305,Z3113,Z3113⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4779,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1760 u97 97),Z5720,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2458 48),Z6735,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3337,(R (R Z7581 u25 25) u89 89),Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34953 ok34953)
