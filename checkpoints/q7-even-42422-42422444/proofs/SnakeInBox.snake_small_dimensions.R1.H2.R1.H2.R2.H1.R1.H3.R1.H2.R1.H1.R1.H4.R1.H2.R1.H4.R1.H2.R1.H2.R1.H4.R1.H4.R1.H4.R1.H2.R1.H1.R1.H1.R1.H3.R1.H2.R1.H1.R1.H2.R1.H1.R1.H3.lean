import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s21792 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 8043699252721969889338) (lf 1155209) (lf 1155209)) (node (lf 104466222637210) (lf 74769341005832) (lf 104466222637210) (lf 104466222637210)) (node (lf 66528037642281) (lf 1107993268392067094) (lf 66528037642281) (lf 66528037642281)) (lf 3309923)) (node (node (lf 46732801155093) (lf 725164211797442572) (lf 46732801155093) (lf 46732801155093)) (node (lf 14295834821) (lf 639588115450806284) (lf 14295834821) (lf 14295834821)) (node (lf 68727329169461) (lf 1044925280483065892) (lf 68727329169461) (lf 68727329169461)) (lf 6863008529720864587792)) (node (node (lf 999903581619609754) (lf 111059332055062) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 7583965261) (lf 1071934784021905422) (lf 7583965261) (lf 7583965261)) (node (lf 115457138711701987074490430) (lf 130849266090026) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 7822257242551085383708)) (node (node (lf 7583703085) (lf 1157555959272161348) (lf 7583703085) (lf 7583703085)) (node (lf 104576584825608357357895706) (lf 1125981278890704916) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3309867) (lf 8043618180232095678508))) (node (node (node (lf 1179963994568507400) (lf 9372026963314640552008) (lf 1179963994568507400) (lf 1179963994568507400)) (node (lf 12685058221) (lf 738665109035188232) (lf 12685058221) (lf 12685058221)) (node (lf 7449960523) (lf 738675003834531866) (lf 7449960523) (lf 7449960523)) (lf 3162487)) (node (node (lf 3691241495) (lf 141296773939214) (lf 3691241495) (lf 3691241495)) (node (lf 13490495625) (lf 76968632696844) (lf 13490495625) (lf 13490495625)) (node (lf 1684412239320891446) (lf 9224281854147646013476) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 7526974227183351070744)) (node (node (lf 99517413531813) (lf 882794047985975322) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430150867) (lf 945833992576614414) (lf 14430150867) (lf 14430150867)) (node (lf 3187075) (lf 1099009158747635754) (lf 3187075) (lf 3187075)) (lf 9371927859933582409756)) (node (node (lf 64324987412501) (lf 1157555961688080488) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241869853) (lf 84665214124054) (lf 6241869853) (lf 6241869853)) (lf 3408193) (lf 9297996778346138517550))) (node (node (node (lf 42333143965709) (lf 9372081028500401651824) (lf 42333143965709) (lf 42333143965709)) (node (lf 516157) (lf 882780298319052808) (lf 516157) (lf 516157)) (node (lf 62129856929839) (lf 1107970178647638042) (lf 62129856929839) (lf 62129856929839)) (lf 3342715)) (node (node (lf 50031738740763) (lf 1125988427059118094) (lf 50031738740763) (lf 50031738740763)) (node (lf 44535388921925) (lf 882782497342275596) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528306077753) (lf 115454224252966) (lf 66528306077753) (lf 66528306077753)) (lf 6346391615862070296604)) (node (node (lf 89464347826477860678565896) (lf 17247322150) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 9003002018649834406084) (lf 9224443971639603740686) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293461) (lf 1071984262045827122) (lf 3293461) (lf 3293461)) (lf 7600896314765679738910)) (node (node (lf 65424633258023) (lf 7231754255613330292744) (lf 65424633258023) (lf 65424633258023)) (node (lf 8523604055) (lf 1107975676205760534) (lf 8523604055) (lf 8523604055)) (lf 3162443) (lf 8855419035764380090414))) (node (node (node (lf 113261375783055) (lf 74775448076296) (lf 113261375783055) (lf 113261375783055)) (node (lf 1548449) (lf 8781532959386884407304) (lf 1548449) (lf 1548449)) (node (lf 13577380161132323012656) (lf 8781532969282489057306) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 7822104113566684741648)) (node (node (lf 85837127663781805736280084) (lf 1157555956050935828) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12322848423588720623630) (lf 945832893065084940) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1144052860663316666) (lf 1098989367538040870) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 8043537106642709839900)) (node (node (lf 846773498580074636) (lf 141303216980010) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8120901717) (lf 738671706104954900) (lf 8120901717) (lf 8120901717)) (lf 3490079) (lf 9150566932148176764958)) (node (node (lf 12416639145) (lf 666607513118081032) (lf 12416639145) (lf 12416639145)) (node (lf 1056849) (lf 127550328487958) (lf 1056849) (lf 1056849)) (lf 3424597) (lf 8855337975369133785142)))) (node (node (node (node (lf 1220749) (lf 8855419042361449857082) (lf 1220749) (lf 1220749)) (node (lf 137451571470490) (lf 909801896485765128) (lf 137451571470490) (lf 137451571470490)) (node (lf 1621361844068098088) (lf 1071967769371164694) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3244399)) (node (node (lf 99516339658901) (lf 88520081621004) (lf 99516339658901) (lf 99516339658901)) (node (lf 14362984648) (lf 9002650696090946486284) (lf 14362984648) (lf 14362984648)) (node (lf 139104933028053) (lf 1125990074983694372) (lf 139104933028053) (lf 139104933028053)) (lf 7896044212248988041232)) (node (node (lf 270365) (lf 141303216979990) (lf 270365) (lf 270365)) (node (lf 7583965201) (lf 6051225688587089690638) (lf 7583965201) (lf 7583965201)) (node (lf 9445881521099733975230) (lf 1071964470836232234) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 9297996768450533867548)) (node (node (lf 11879702697) (lf 1157562556342026308) (lf 11879702697) (lf 11879702697)) (node (lf 138003676356811) (lf 1044916484390141972) (lf 138003676356811) (lf 138003676356811)) (lf 3506477) (lf 6863008546213539004462))) (node (node (node (lf 4899282953) (lf 9372026966613175435342) (lf 4899282953) (lf 4899282953)) (node (lf 4228341791) (lf 8781388844198808289288) (lf 4228341791) (lf 4228341791)) (node (lf 7181262891) (lf 7748371185964799000602) (lf 7181262891) (lf 7181262891)) (lf 3309943)) (node (node (lf 13745439023113) (lf 141296774037518) (lf 13745439023113) (lf 13745439023113)) (node (lf 8560262142083443753096) (lf 1044912086343401484) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16712130743) (lf 9076897052742051069988) (lf 16712130743) (lf 16712130743)) (lf 7527046284777389129752)) (node (node (lf 3154452519) (lf 1044923634571608090) (lf 3154452519) (lf 3154452519)) (node (lf 46734814781461) (lf 1107963581577871374) (lf 46734814781461) (lf 46734814781461)) (node (lf 3449251) (lf 1044942872669356082) (lf 3449251) (lf 3449251)) (lf 8043537107742221467678)) (node (node (lf 93091568025198314593222676) (lf 1157559260625666158) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6241755165) (lf 1044919782924828694) (lf 6241755165) (lf 6241755165)) (lf 3522881) (lf 9298059828740921819182))) (node (node (node (lf 112710479126669) (lf 88521021857818) (lf 112710479126669) (lf 112710479126669)) (node (lf 499761) (lf 1071931485487185928) (lf 499761) (lf 499761)) (node (lf 69826438324271) (lf 1044919782924959770) (lf 69826438324271) (lf 69826438324271)) (lf 3441021)) (node (node (lf 120409073885339) (lf 1157515274120101908) (lf 120409073885339) (lf 120409073885339)) (node (lf 114912724082885) (lf 1098955282677284876) (lf 114912724082885) (lf 114912724082885)) (node (lf 9445854497302812229816) (lf 135247849472038) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 6862900449926877265948)) (node (node (lf 8560118009301034107016) (lf 141300800765990) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9003002017000365523092) (lf 909808493555531796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3473689) (lf 9002956971651933814852) (lf 3473689) (lf 3473689)) (lf 8855274911780210950174)) (node (node (lf 135252682408119) (lf 9002641686692668473352) (lf 135252682408119) (lf 135252682408119)) (node (lf 14967070927) (lf 107756703236118) (lf 14967070927) (lf 14967070927)) (lf 3342667) (lf 9298239972726016966702))) (node (node (node (lf 44531361882121) (lf 1071945231127920648) (lf 44531361882121) (lf 44531361882121)) (node (lf 1450145) (lf 8560199052099731406856) (lf 1450145) (lf 1450145)) (node (lf 9445818464106941382832) (lf 9002956948562189631514) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 8043483056850111528976)) (node (node (lf 121506572230797) (lf 88521021014038) (lf 121506572230797) (lf 121506572230797)) (node (lf 14966972619) (lf 7748542315054057996300) (lf 14966972619) (lf 14966972619)) (node (lf 14020102025499227619388) (lf 1098993765584617510) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 9371720694350722990108)) (node (node (lf 61026049810471) (lf 137449758998570) (lf 61026049810471) (lf 61026049810471)) (node (lf 8120901657) (lf 909808493555662868) (lf 8120901657) (lf 8120901657)) (lf 3260709) (lf 9372080983420424912926)) (node (node (lf 1531963) (lf 666607514460258312) (lf 1531963) (lf 1531963)) (node (lf 1826977) (lf 137447141097494) (lf 1826977) (lf 1826977)) (lf 3318163) (lf 8855392018564662329398)))) (node (node (node (node (lf 1613973) (lf 9298239979323086733370) (lf 1613973) (lf 1613973)) (node (lf 4094124061) (lf 1125974681820774408) (lf 4094124061) (lf 4094124061)) (node (lf 136905372803241) (lf 1071984262045827094) (lf 136905372803241) (lf 136905372803241)) (lf 3441009)) (node (node (lf 12147990677) (lf 1157559254048997388) (lf 12147990677) (lf 12147990677)) (node (lf 1646665) (lf 666609714020384780) (lf 1646665) (lf 1646665)) (node (lf 1135043461982617780) (lf 945846087204552740) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 9371783738148436525072)) (node (node (lf 1319069) (lf 137449758998550) (lf 1319069) (lf 1319069)) (node (lf 14027432137) (lf 738668407033200654) (lf 14027432137) (lf 14027432137)) (node (lf 1056895) (lf 1044946171204288554) (lf 1056895) (lf 1056895)) (lf 8043699236229295472668)) (node (node (lf 16174686381) (lf 1157555959674814538) (lf 16174686381) (lf 16174686381)) (node (lf 138003407790235) (lf 7453367392674450538516) (lf 138003407790235) (lf 138003407790235)) (lf 3227955) (lf 7896026214343152943150))) (node (node (node (lf 40134926082057) (lf 9372026969911710318676) (lf 40134926082057) (lf 40134926082057)) (node (lf 8523341879) (lf 882780298319020040) (lf 8523341879) (lf 8523341879)) (node (lf 16980222125) (lf 84665214222362) (lf 16980222125) (lf 16980222125)) (lf 3473785)) (node (node (lf 84628054252200188107194376) (lf 945844441963970574) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1486246157188972619) (lf 693631310979350540) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 17114783959) (lf 115454224187430) (lf 17114783959) (lf 17114783959)) (lf 7527109335172172431384)) (node (node (lf 1384489) (lf 1107974029354909722) (lf 1384489) (lf 1384489)) (node (lf 102762974726248130400518164) (lf 882783596854001678) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3358983) (lf 945866977925742642) (lf 3358983) (lf 3358983)) (lf 6862972508620426952734)) (node (node (lf 1098981675520925844) (lf 1126035157578367094) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16980353243) (lf 1125984577425457174) (lf 16980353243) (lf 16980353243)) (lf 3227973) (lf 9298086850338686091310))) (node (node (node (lf 918828892453732493) (lf 725156514947497992) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 96718788214909369626001440) (lf 882780298319118344) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 140203907735727) (lf 882790193923768346) (lf 140203907735727) (lf 140203907735727)) (lf 3359103)) (node (node (lf 119859250954395) (lf 141297176625172) (lf 119859250954395) (lf 119859250954395)) (node (lf 13758980237) (lf 882782497342308364) (lf 13758980237) (lf 13758980237)) (node (lf 69827377979483) (lf 1044942872669356070) (lf 69827377979483) (lf 69827377979483)) (lf 7822131141761518780444)) (node (node (lf 1342130966965354539) (lf 141303619682342) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 65426781003799) (lf 1125981278890541076) (lf 65426781003799) (lf 65426781003799)) (node (lf 3293467) (lf 9224317903835385970762) (lf 3293467) (lf 3293467)) (lf 7822320294045380313118)) (node (node (lf 3825655861) (lf 639585915353808904) (lf 3825655861) (lf 3825655861)) (node (lf 17114587295) (lf 130849265991702) (lf 17114587295) (lf 17114587295)) (lf 3359055) (lf 9371765743541136310324))) (node (node (node (lf 82209907429036952849055752) (lf 1107974028146950152) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1613893) (lf 9224281838754483224584) (lf 1613893) (lf 1613893)) (node (lf 2056439) (lf 9224443978236673507354) (lf 2056439) (lf 2056439)) (lf 7526983229984559317008)) (node (node (lf 34636696870935) (lf 8657354774) (lf 34636696870935) (lf 34636696870935)) (node (lf 16040845519) (lf 666610812995141646) (lf 16040845519) (lf 16040845519)) (node (lf 16980599029) (lf 1108016358136594470) (lf 16980599029) (lf 16980599029)) (lf 6862999529118679597084)) (node (node (lf 104465417232526) (lf 141301337702450) (lf 104465417232526) (lf 104465417232526)) (node (lf 14564368585) (lf 1107966880112754708) (lf 14564368585) (lf 14564368585)) (lf 3326247) (lf 9371729708147047514152)) (node (node (lf 34638576050203) (lf 7748299118475156291592) (lf 34638576050203) (lf 34638576050203)) (node (lf 2105561) (lf 127550328553494) (lf 2105561) (lf 2105561)) (lf 3473761) (lf 9298140897932261146678)))) (node (node (node (node (lf 319497) (lf 9372080998813587701818) (lf 319497) (lf 319497)) (node (lf 8389107765) (lf 9002704737087451774984) (lf 8389107765) (lf 8389107765)) (node (lf 136355549880488) (lf 1126030756914511894) (lf 136355549880488) (lf 136355549880488)) (lf 3539313)) (node (node (lf 2080579607) (lf 88520215674894) (lf 2080579607) (lf 2080579607)) (node (lf 99135754527527676485861384) (lf 9224038646573628030988) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528440148023) (lf 1071946878650040356) (lf 66528440148023) (lf 66528440148023)) (lf 9372080975723843518480)) (node (node (lf 29140078370853) (lf 88521021112346) (lf 29140078370853) (lf 29140078370853)) (node (lf 185823237144659) (lf 78068144455694) (lf 185823237144659) (lf 185823237144659)) (node (lf 2105599) (lf 1071972167417741354) (lf 2105599) (lf 2105599)) (lf 8043744272225569259548)) (node (node (lf 168229171806259) (lf 1157552661676752978) (lf 168229171806259) (lf 168229171806259)) (node (lf 9224371956933029609626) (lf 9224281845351552991252) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3391797) (lf 7600896323561772761134))) (node (node (node (lf 110512261243017) (lf 9372026973210245202010) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819325087) (lf 1098953083654029320) (lf 12819325087) (lf 12819325087)) (node (lf 138554572898476) (lf 945840589646381082) (lf 138554572898476) (lf 138554572898476)) (lf 3219847)) (node (node (lf 1269787) (lf 1157555955648282638) (lf 1269787) (lf 1269787)) (node (lf 13826097355) (lf 738667308058443788) (lf 13826097355) (lf 13826097355)) (node (lf 1144050661371592886) (lf 135247849406502) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 7896161310237346398232)) (node (node (lf 57727112241189) (lf 1157555957124677668) (lf 57727112241189) (lf 57727112241189)) (node (lf 117112149942421) (lf 8781532962685419290638) (lf 117112149942421) (lf 117112149942421)) (node (lf 3440913) (lf 1107996566926999602) (lf 3440913) (lf 3440913)) (lf 6863008537417445982238)) (node (node (lf 31339772796967) (lf 5682227753418909384712) (lf 31339772796967) (lf 31339772796967)) (node (lf 6376087639) (lf 882795691481792534) (lf 6376087639) (lf 6376087639)) (lf 3408201) (lf 9298113871936450363438))) (node (node (node (lf 43432789811215) (lf 88519813021704) (lf 43432789811215) (lf 43432789811215)) (node (lf 1564833) (lf 1071931485487251464) (lf 1564833) (lf 1564833)) (node (lf 139654084812974) (lf 1098962979258777626) (lf 139654084812974) (lf 139654084812974)) (lf 5756068777307456864272)) (node (node (lf 51129237069845) (lf 909815645347594260) (lf 51129237069845) (lf 51129237069845)) (node (lf 1695823) (lf 1071933684510441484) (lf 1695823) (lf 1695823)) (node (lf 13946297033705294348346) (lf 1126007667169984550) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 9150296715071022415900)) (node (node (lf 33538124898317) (lf 141300398063658) (lf 33538124898317) (lf 33538124898317)) (node (lf 1108007568621101266) (lf 9076491719979493965844) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3440925) (lf 9076897078030818508882) (lf 3440925) (lf 3440925)) (lf 7896161313535881281566)) (node (node (lf 8120639541) (lf 7231763262812585050120) (lf 8120639541) (lf 8120639541)) (node (lf 761945) (lf 3355787286) (lf 761945) (lf 761945)) (lf 3277139) (lf 9372080995515052818484))) (node (node (node (lf 7674638256168252833928) (lf 725160913262510092) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 178126521434181) (lf 9224317867551502254088) (lf 178126521434181) (lf 178126521434181)) (node (lf 2007157) (lf 90163309232164) (lf 2007157) (lf 2007157)) (lf 9371720687753653223440)) (node (node (lf 52231030431771) (lf 8657387542) (lf 52231030431771) (lf 52231030431771)) (node (lf 5436465225) (lf 78068144324622) (lf 5436465225) (lf 5436465225)) (node (lf 69827243663423) (lf 1126035154961088550) (lf 69827243663423) (lf 69827243663423)) (lf 9371765730346996776988)) (node (node (lf 130854635823246) (lf 141303753916466) (lf 130854635823246) (lf 130854635823246)) (node (lf 67626072694859) (lf 909808493555695636) (lf 67626072694859) (lf 67626072694859)) (lf 3522857) (lf 9371765736944066543656)) (node (node (lf 67623924949035) (lf 9076464691784659927048) (lf 67623924949035) (lf 67623924949035)) (node (lf 9445732885817342951584) (lf 137447141163030) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162467) (lf 9372062982216054931510))))) (node (node (node (node (node (lf 1220745) (lf 8043708259921224646714) (lf 1220745) (lf 1220745)) (node (lf 137451705696443) (lf 74769609441288) (lf 137451705696443) (lf 137451705696443)) (node (lf 62129453998121) (lf 1126007667169984534) (lf 62129453998121) (lf 62129453998121)) (lf 3342691)) (node (node (lf 46732801187861) (lf 738678858970333196) (lf 46732801187861) (lf 46732801187861)) (node (lf 14295867589) (lf 639588116256112652) (lf 14295867589) (lf 14295867589)) (node (lf 1675405039931916340) (lf 1071946878649942052) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 9371765723749927010320)) (node (node (lf 999903581619609742) (lf 141301337702422) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 5436448785) (lf 1098956382188781582) (lf 5436448785) (lf 5436448785)) (node (lf 140204578889967) (lf 137447141163050) (lf 140204578889967) (lf 140204578889967)) (lf 8043618171436002656284)) (node (node (lf 3288670225) (lf 1098986072023400516) (lf 3288670225) (lf 3288670225)) (node (lf 121510733439179) (lf 882786895388885012) (lf 121510733439179) (lf 121510733439179)) (lf 3326251) (lf 9372026947921477763116))) (node (node (node (lf 1122313) (lf 9372081006510169096264) (lf 1122313) (lf 1122313)) (node (lf 16980091053) (lf 7231862342004387381256) (lf 16980091053) (lf 16980091053)) (node (lf 7449960491) (lf 738675004102967322) (lf 7449960491) (lf 7449960491)) (lf 3211639)) (node (node (lf 5838725143) (lf 88520215838734) (lf 5838725143) (lf 5838725143)) (node (lf 15638143177) (lf 76969169567756) (lf 15638143177) (lf 15638143177)) (node (lf 1684415537855774774) (lf 9076743930354720194596) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 8043483061248158040088)) (node (node (lf 11611218085) (lf 909815645750247450) (lf 11611218085) (lf 11611218085)) (node (lf 119861130461395) (lf 1044913185855160334) (lf 119861130461395) (lf 119861130461395)) (node (lf 3252619) (lf 1126030756914511914) (lf 3252619) (lf 3252619)) (lf 9372026939125384740892)) (node (node (lf 33538661720085) (lf 1157559260223012968) (lf 33538661720085) (lf 33538661720085)) (node (lf 8389369941) (lf 84665750994966) (lf 8389369941) (lf 8389369941)) (lf 3440961) (lf 9371783754641110941742))) (node (node (node (lf 42334217707533) (lf 9372081032898448162936) (lf 42334217707533) (lf 42334217707533)) (node (lf 516153) (lf 909801896485928968) (lf 516153) (lf 516153)) (node (lf 69826572574799) (lf 1125984577425555482) (lf 69826572574799) (lf 69826572574799)) (lf 3375485)) (node (node (lf 1270064576834273307) (lf 1157562552718147598) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 42336231399437) (lf 909804095509151756) (lf 42336231399437) (lf 42336231399437)) (node (lf 113643749955258445950812216) (lf 127550328553510) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 6420178592157042720796)) (node (node (lf 828759099802157192) (lf 17247387686) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 8117540287063797563540) (lf 693635708220522516) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3326229) (lf 1126027458379579442) (lf 3326229) (lf 3326229)) (lf 7822257243650597011486)) (node (node (lf 65424633258007) (lf 7453115184498247565320) (lf 65424633258007) (lf 65424633258007)) (node (lf 6375989279) (lf 1125990074983677974) (lf 6375989279) (lf 6375989279)) (lf 3244363) (lf 9150566940944269787182))) (node (node (node (lf 927837191354318991) (lf 1157532865501102088) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 2105533) (lf 9076680864566774104072) (lf 2105533) (lf 2105533)) (node (lf 111225898279995991730552880) (lf 9002893898167406329882) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 5829873768000938803216)) (node (node (lf 85837127663781805736280076) (lf 1098966829697499156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12322920488879407095822) (lf 1071933684510507020) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 68727732084829) (lf 1107996566926999590) (lf 68727732084829) (lf 68727732084829)) (lf 6862963500321660567580)) (node (node (lf 1433647) (lf 134151224066090) (lf 1433647) (lf 1433647)) (node (lf 5973385241) (lf 81366679339028) (lf 5973385241) (lf 5973385241)) (lf 3178789) (lf 9298140884738121613342)) (node (node (lf 16711622839) (lf 5682263782215928414216) (lf 16711622839) (lf 16711622839)) (node (lf 663585) (lf 130849266024470) (lf 663585) (lf 663585)) (lf 3539285) (lf 9150485880549023481910)))) (node (node (node (node (lf 1351821) (lf 9150566947541339553850) (lf 1351821) (lf 1351821)) (node (lf 137451705688218) (lf 945830694041600008) (lf 137451705688218) (lf 137451705688218)) (node (lf 1621357445551554600) (lf 1098989367538040854) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3285391)) (node (node (lf 117108525703317) (lf 882794047046451212) (lf 117108525703317) (lf 117108525703317)) (node (lf 1687752) (lf 6051198665889813790732) (lf 1687752) (lf 1687752)) (node (lf 139104933028021) (lf 90163309264932) (lf 139104933028021) (lf 139104933028021)) (lf 8043618164838932889616)) (node (node (lf 270361) (lf 134151224066070) (lf 270361) (lf 270361)) (node (lf 14027448525) (lf 693632410490978318) (lf 14027448525) (lf 14027448525)) (node (lf 9445881521099197104318) (lf 1098986069003108394) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 9371783744745506291740)) (node (node (lf 11879702673) (lf 1157540566511796298) (lf 11879702673) (lf 11879702673)) (node (lf 138003407855819) (lf 1071938082557018132) (lf 138003407855819) (lf 138003407855819)) (lf 3522861) (lf 7379517380278345973806))) (node (node (node (lf 22541666230281) (lf 9372081009808703979598) (lf 22541666230281) (lf 22541666230281)) (node (lf 8523341883) (lf 9002749773083725561864) (lf 8523341883) (lf 8523341883)) (node (lf 16980517069) (lf 8781388854094412939290) (lf 16980517069) (lf 16980517069)) (lf 3408249)) (node (node (lf 84626873552489231146975240) (lf 882794047180668942) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1663051) (lf 1071933684510277644) (lf 1663051) (lf 1663051)) (node (lf 140204444672215) (lf 3355787302) (lf 140204444672215) (lf 140204444672215)) (lf 6862972505321892069400)) (node (node (lf 3691323431) (lf 1071945232335880218) (lf 3691323431) (lf 3691323431)) (node (lf 64327135158293) (lf 1125977980355788814) (lf 64327135158293) (lf 64327135158293)) (node (lf 3482023) (lf 1071964470836232242) (lf 3482023) (lf 3482023)) (lf 6862963501421172195358)) (node (node (lf 134702322458773) (lf 1157560360137310318) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389369885) (lf 1071941381091704854) (lf 8389369885) (lf 8389369885)) (lf 3547567) (lf 9371846805035894243374))) (node (node (node (lf 112711552868493) (lf 141302814277665) (lf 112711552868493) (lf 112711552868493)) (node (lf 466993) (lf 1098953083654062088) (lf 466993) (lf 466993)) (node (lf 69826438094895) (lf 1098962979258712090) (lf 69826438094895) (lf 69826438094895)) (lf 3473789)) (node (node (lf 102265185861787) (lf 81366410862612) (lf 102265185861787) (lf 102265185861787)) (node (lf 14027432139) (lf 1107962482066243596) (lf 14027432139) (lf 14027432139)) (node (lf 9445854497302006923448) (lf 137447141163046) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 7379409283991684235292)) (node (node (lf 32438747504683) (lf 141301337702438) (lf 32438747504683) (lf 32438747504683)) (node (lf 9003002018649834291348) (lf 945837291111366676) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3490073) (lf 9224444001326417690692) (lf 3490073) (lf 3490073)) (lf 9150422816960100646942)) (node (node (lf 135252682408119) (lf 9076428662987640897544) (lf 135252682408119) (lf 135252682408119)) (node (lf 14967038159) (lf 111055640772630) (lf 14967038159) (lf 14967038159)) (lf 3391821) (lf 9298276001523035996206))) (node (node (node (lf 82208726765350394861289480) (lf 1157555955245629448) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 2105521) (lf 8781559980984648679432) (lf 2105521) (lf 2105521)) (node (lf 2023669) (lf 9224317877447106904090) (lf 2023669) (lf 2023669)) (lf 9371648630159615164432)) (node (node (lf 8117414157133615939724) (lf 90170758299670) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16040714443) (lf 8560199054298754662412) (lf 16040714443) (lf 16040714443)) (node (lf 114852675792889672658288700) (lf 1126015363751493670) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 6862972507520915324956)) (node (node (lf 61027123585067) (lf 141304022384682) (lf 61027123585067) (lf 61027123585067)) (node (lf 14564384981) (lf 945837291111497748) (lf 14564384981) (lf 14564384981)) (lf 3309861) (lf 7379481348182792060968)) (node (node (lf 67624059232299) (lf 666607514997129224) (lf 67624059232299) (lf 67624059232299)) (node (lf 1810649) (lf 107756703334422) (lf 1810649) (lf 1810649)) (lf 3375457) (lf 9150539923744552026166)))) (node (node (node (node (lf 1613989) (lf 9372026955618059157562) (lf 1613989) (lf 1613989)) (node (lf 8389107771) (lf 693629111956094984) (lf 8389107771) (lf 8389107771)) (node (lf 132506789159081) (lf 1108013059601661974) (lf 132506789159081) (lf 132506789159081)) (lf 3457393)) (node (node (lf 14295474325) (lf 1125988426924900364) (lf 14295474325) (lf 14295474325)) (node (lf 57729259970569) (lf 7231790286609372577804) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023543) (lf 1125990074983727140) (lf 2023543) (lf 2023543)) (lf 8043681215233716191248)) (node (node (lf 1319065) (lf 141304022384662) (lf 1319065) (lf 1319065)) (node (lf 16174948553) (lf 738668407570071566) (lf 16174948553) (lf 16174948553)) (node (lf 1056893) (lf 1071967769371164714) (lf 1056893) (lf 1056893)) (lf 8043708243428550230044)) (node (node (lf 32439284441139) (lf 1157559258209747018) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956933029675210) (lf 7748515297854340235284) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277107) (lf 8855256906177794457646))) (node (node (node (lf 13490266249) (lf 9372081013107238862932) (lf 13490266249) (lf 13490266249)) (node (lf 4228243487) (lf 909801896485896200) (lf 4228243487) (lf 4228243487)) (node (lf 16913400012) (lf 84665751093274) (lf 16913400012) (lf 16913400012)) (lf 3506553)) (node (node (lf 972878685320454292) (lf 1157540562485264398) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 120410416455883) (lf 7748326142271943819276) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114783927) (lf 127550328487974) (lf 17114783927) (lf 17114783927)) (lf 8043618169236979400728)) (node (node (lf 26940786663461) (lf 1125988427864424474) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311307530437) (lf 945833992576712718) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293453) (lf 1044946171204288562) (lf 3293453) (lf 3293453)) (lf 8043564129339985739806)) (node (node (lf 1098979476296204436) (lf 5239505895649074839560) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832804045) (lf 90162503909398) (lf 14832804045) (lf 14832804045)) (lf 3260741) (lf 8043735274921919152174))) (node (node (node (lf 1171471) (lf 1157502079175065608) (lf 1171471) (lf 1171471)) (node (lf 1564861) (lf 909801896485994504) (lf 1564861) (lf 1564861)) (node (lf 132507191861423) (lf 945840589646479386) (lf 132507191861423) (lf 132507191861423)) (lf 3383707)) (node (node (lf 1286173) (lf 141297176690708) (lf 1286173) (lf 1286173)) (node (lf 14832738501) (lf 909804095509184524) (lf 14832738501) (lf 14832738501)) (node (lf 69827377979451) (lf 1071964470836232230) (lf 69827377979451) (lf 69827377979451)) (lf 7895918118056491204636)) (node (node (lf 1342130966965370923) (lf 141303753916454) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 14564384979) (lf 6051225691885624573972) (lf 14564384979) (lf 14564384979)) (node (lf 3326235) (lf 8781695125257353756746) (lf 3326235) (lf 3326235)) (lf 8043681222930297585694)) (node (node (lf 3825655833) (lf 639585916427550728) (lf 3825655833) (lf 3825655833)) (node (lf 778333) (lf 134148203528214) (lf 778333) (lf 778333)) (lf 3457359) (lf 7822257255745224917044))) (node (node (node (lf 79724190736521) (lf 1125988426656464904) (lf 79724190736521) (lf 79724190736521)) (node (lf 46734412161093) (lf 8781596009781667708936) (lf 46734412161093) (lf 46734412161093)) (node (lf 2023635) (lf 9076897047244492931098) (lf 2023635) (lf 2023635)) (lf 8043492064049366286352)) (node (node (lf 52228882915351) (lf 17247289366) (lf 52228882915351) (lf 52228882915351)) (node (lf 14966972559) (lf 693632409685639182) (lf 14966972559) (lf 14966972559)) (node (lf 9445872513900345000124) (lf 1126030756914511910) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 8043591149838238384156)) (node (node (lf 130854635831471) (lf 141302814277682) (lf 130854635831471) (lf 130854635831471)) (node (lf 1794139) (lf 1125981278890672148) (lf 1794139) (lf 1794139)) (lf 3424553) (lf 7379517376979811090472)) (node (node (lf 67624193450027) (lf 8559955857719852957704) (lf 67624193450027) (lf 67624193450027)) (node (lf 1777825) (lf 130849266090006) (lf 1777825) (lf 1777825)) (lf 3490145) (lf 9371927874227233570870)))) (node (node (node (node (lf 188431) (lf 7822338331533634011208) (lf 188431) (lf 188431)) (node (lf 4094009373) (lf 9224065665972369047560) (lf 4094009373) (lf 4094009373)) (node (lf 131957033337000) (lf 1108019656671526934) (lf 131957033337000) (lf 131957033337000)) (lf 3178869)) (node (node (lf 30238650343447) (lf 725164211931660302) (lf 30238650343447) (lf 30238650343447)) (node (lf 14027399365) (lf 693631310174011404) (lf 14027399365) (lf 14027399365)) (node (lf 69826975031351) (lf 1125990074983792676) (lf 69826975031351) (lf 69826975031351)) (lf 5829873772398985314328)) (node (node (lf 160531650773029) (lf 84671052693530) (lf 160531650773029) (lf 160531650773029)) (node (lf 185823505580115) (lf 78068681326606) (lf 185823505580115) (lf 185823505580115)) (node (lf 2105597) (lf 1098993765584617514) (lf 2105597) (lf 2105597)) (lf 8855419025868775440412)) (node (node (lf 1482805) (lf 1157555960211685458) (lf 1482805) (lf 1482805)) (node (lf 6241869909) (lf 9224443974938138624020) (lf 6241869909) (lf 6241869909)) (lf 3359035) (lf 8043618181331607306286))) (node (node (node (lf 900812294652559497) (lf 9298276025712291807322) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12819226783) (lf 1107960283042988040) (lf 12819226783) (lf 12819226783)) (node (lf 16913105068) (lf 1044919782924927002) (lf 16913105068) (lf 16913105068)) (lf 3244411)) (node (node (lf 32437673631771) (lf 1098966829294845966) (lf 32437673631771) (lf 32437673631771)) (node (lf 14631403723) (lf 9002749775282748817420) (lf 14631403723) (lf 14631403723)) (node (lf 2039929) (lf 137447141097510) (lf 2039929) (lf 2039929)) (lf 9372026936926361485336)) (node (node (lf 57727112241161) (lf 1157559255659610148) (lf 57727112241161) (lf 57727112241161)) (node (lf 134704470319253) (lf 7748542316153569624078) (lf 134704470319253) (lf 134704470319253)) (node (lf 3457297) (lf 1126010965704917042) (lf 3457297) (lf 3457297)) (lf 8043600158137004769310)) (node (node (lf 65424767508531) (lf 630578717172793352) (lf 65424767508531) (lf 65424767508531)) (node (lf 6376087631) (lf 909817289648668694) (lf 6376087631) (lf 6376087631)) (lf 3424585) (lf 9371900848231422787630))) (node (node (node (lf 43433863553039) (lf 725164211529007112) (lf 43433863553039) (lf 43433863553039)) (node (lf 2105535) (lf 1098953083654127624) (lf 2105535) (lf 2105535)) (node (lf 131957436039342) (lf 1107970178647736346) (lf 131957436039342) (lf 131957436039342)) (lf 6346364587667236257808)) (node (node (lf 33537051025421) (lf 909808497246945300) (lf 33537051025421) (lf 33537051025421)) (node (lf 52232104534031) (lf 1125976880844193804) (lf 52232104534031) (lf 52232104534031)) (node (lf 13946306040904549089338) (lf 945866977925742630) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 9297870667660967264284)) (node (node (lf 11068316686594672508940) (lf 111059332055082) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5973401673) (lf 9224065672569438814228) (lf 5973401673) (lf 5973401673)) (node (lf 3473693) (lf 9224480053213180903534) (lf 3473693) (lf 3473693)) (lf 8043735266125826129950)) (node (node (lf 3825541145) (lf 7748272096877392019464) (lf 3825541145) (lf 3825541145)) (node (lf 761937) (lf 107756703268886) (lf 761937) (lf 761937)) (lf 3293523) (lf 8043618185729653817398))) (node (node (node (lf 1220629) (lf 1157506477490077708) (lf 1220629) (lf 1220629)) (node (lf 178126521466949) (lf 9224443968341068857352) (lf 178126521466949) (lf 178126521466949)) (node (lf 68727597867093) (lf 882795691481808932) (lf 68727597867093) (lf 68727597867093)) (lf 7822203192758487072784)) (node (node (lf 86441664369572614550798358) (lf 17247387670) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 7583965263) (lf 78068681195534) (lf 7583965263) (lf 7583965263)) (node (lf 69826975227999) (lf 107756703334442) (lf 69826975227999) (lf 69826975227999)) (lf 7379535384781250838556)) (node (node (lf 3288719405) (lf 137449758998578) (lf 3288719405) (lf 3288719405)) (node (lf 50033349713947) (lf 945837291111530516) (lf 50033349713947) (lf 50033349713947)) (lf 3162411) (lf 8043618178033072422952)) (node (node (lf 67623924949019) (lf 9224038644374604775432) (lf 67623924949019) (lf 67623924949019)) (node (lf 2900074) (lf 909834881834975254) (lf 2900074) (lf 2900074)) (lf 3195235) (lf 9372080996614564446262))))) (node (node (node (node (node (lf 1351817) (lf 7896161328929044070458) (lf 1351817) (lf 1351817)) (node (lf 1126004373065261210) (lf 74770146312200) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 66527500509225) (lf 945866977925742614) (lf 66527500509225) (lf 66527500509225)) (lf 3178857)) (node (node (lf 1243039680132481045) (lf 1157515273583230988) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 116561924391109) (lf 7231763265011608305676) (lf 116561924391109) (lf 116561924391109)) (node (lf 16980549845) (lf 1098968476816818212) (lf 16980549845) (lf 16980549845)) (lf 7527109330774125920272)) (node (node (lf 1318945) (lf 141302814277654) (lf 1318945) (lf 1318945)) (node (lf 7583965257) (lf 1107963581577740302) (lf 7583965257) (lf 7583965257)) (node (lf 140204578824415) (lf 909834881834975274) (lf 140204578824415) (lf 140204578824415)) (lf 8855274910680699322396)) (node (node (lf 7583703081) (lf 1157559257807093828) (lf 7583703081) (lf 7583703081)) (node (lf 121510733439131) (lf 909808493555761172) (lf 121510733439131) (lf 121510733439131)) (lf 3391789) (lf 9372080991117006307372))) (node (node (node (lf 1677860873) (lf 7896161338824648720460) (lf 1677860873) (lf 1677860873)) (node (lf 4228341815) (lf 7453223270889304653832) (lf 4228341815) (lf 4228341815)) (node (lf 8255266891) (lf 7231862351899992031258) (lf 8255266891) (lf 8255266891)) (lf 3252619)) (node (node (lf 47832447049751) (lf 141296773971982) (lf 47832447049751) (lf 47832447049751)) (node (lf 14564270217) (lf 882782497342144524) (lf 14564270217) (lf 14564270217)) (node (lf 17114800375) (lf 9224317882944665042980) (lf 17114800375) (lf 17114800375)) (lf 6862900447727854010392)) (node (node (lf 12148121765) (lf 945844442769276954) (lf 12148121765) (lf 12148121765)) (node (lf 1744981) (lf 1071934784022036494) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 909834881834975282) (lf 3350935) (lf 3350935)) (lf 9372080982320913285148)) (node (node (lf 64324987297813) (lf 1157560359734657128) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241820701) (lf 882790193923571734) (lf 6241820701) (lf 6241820701)) (lf 3473729) (lf 8855337970971087274030))) (node (node (node (lf 42334217805837) (lf 88519813898248) (lf 42334217805837) (lf 42334217805837)) (node (lf 516145) (lf 945830694041763848) (lf 516145) (lf 516145)) (node (lf 69826572574767) (lf 84665751126042) (lf 69826572574767) (lf 69826572574767)) (lf 3391869)) (node (node (lf 1270064576834289691) (lf 88520618328084) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12249052440094493458444) (lf 945832893064986636) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 113643749955258445145505848) (lf 130849266090022) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 6641539521041959993372)) (node (node (lf 1044936280432255140) (lf 141300398063654) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 9003002018649834406036) (lf 81366410772500) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3408153) (lf 1126035154961088562) (lf 3408153) (lf 3408153)) (lf 7896044219945569435678)) (node (node (lf 65424633159703) (lf 7748263089678137262088) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523603999) (lf 2818883606) (lf 8523603999) (lf 8523603999)) (lf 3260747) (lf 9371927869829187059758))) (node (node (node (lf 113261375897743) (lf 1157540562082611208) (lf 113261375897743) (lf 113261375897743)) (node (lf 1515681) (lf 9224254817156718952456) (lf 1515681) (lf 1515681)) (node (lf 13577380161131920359472) (lf 9076680874462378754074) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 6862891436130552741904)) (node (node (lf 85837127663781805736230924) (lf 1157559254585868308) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14027448523) (lf 1098955282677383180) (lf 14027448523) (lf 14027448523)) (node (lf 68727732084797) (lf 1126010965704917030) (lf 68727732084797) (lf 68727732084797)) (lf 8043555121041219354652)) (node (node (lf 61026184060971) (lf 141303619682346) (lf 61026184060971) (lf 61026184060971)) (node (lf 8120901705) (lf 81367216209940) (lf 8120901705) (lf 8120901705)) (lf 3195173) (lf 9371927861033094037534)) (node (node (lf 16711622837) (lf 6051198663690790535176) (lf 16711622837) (lf 16711622837)) (node (lf 106390194915959185433296928) (lf 134148203560982) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391835) (lf 9371846809433940754486)))) (node (node (node (node (lf 1613965) (lf 9298140900131284402234) (lf 1613965) (lf 1613965)) (node (lf 4094124085) (lf 1071931485487022088) (lf 4094124085) (lf 4094124085)) (node (lf 1621361843598065704) (lf 1107996566926999574) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3375473)) (node (node (lf 14295441557) (lf 1157555955514064908) (lf 14295441557) (lf 14295441557)) (node (lf 1753288) (lf 666609713215078412) (lf 1753288) (lf 1753288)) (node (lf 136905641074869) (lf 882795691481841700) (lf 136905641074869) (lf 136905641074869)) (lf 8855274904083629555728)) (node (node (lf 270353) (lf 141303619682326) (lf 270353) (lf 270353)) (node (lf 14027448521) (lf 9002704740385986658318) (lf 14027448521) (lf 14027448521)) (node (lf 9445881518900173848766) (lf 1126007667169984554) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 7822320292945868685340)) (node (node (lf 16174686383) (lf 1044946175029739594) (lf 16174686383) (lf 16174686383)) (node (lf 120410684874907) (lf 1098959680723894292) (lf 120410684874907) (lf 120410684874907)) (lf 3162419) (lf 7600878309163263246382))) (node (node (node (lf 40133852274697) (lf 8043744303011894837332) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228309039) (lf 74769609572360) (lf 4228309039) (lf 4228309039)) (node (lf 16980517037) (lf 9002749782979330211866) (lf 16980517037) (lf 16980517037)) (lf 3424633)) (node (node (lf 84628054252200188107210772) (lf 1157532865903755278) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1486246156383649867) (lf 1125976880844029964) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 140204444672183) (lf 107756703268902) (lf 140204444672183) (lf 140204444672183)) (lf 7822230218754297856024)) (node (node (lf 3691372583) (lf 1098966830100152346) (lf 3691372583) (lf 3691372583)) (node (lf 64327135043605) (lf 78068681359374) (lf 64327135043605) (lf 64327135043605)) (node (lf 3514795) (lf 1098986069003108402) (lf 3514795) (lf 3514795)) (lf 7527046288075924013086)) (node (node (lf 846777897163456660) (lf 1157562559160598638) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14832853205) (lf 1098962979258581014) (lf 14832853205) (lf 14832853205)) (lf 3178821) (lf 7822347324439237607470))) (node (node (node (lf 13758734477) (lf 134151224172660) (lf 13758734477) (lf 13758734477)) (node (lf 1056825) (lf 1107960283043020808) (lf 1056825) (lf 1056825)) (node (lf 13503584176538449985582) (lf 1107970178647670810) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3506557)) (node (node (lf 119857371906203) (lf 81372517810196) (lf 119857371906203) (lf 119857371906203)) (node (lf 121509793849541) (lf 1125976880844161036) (lf 121509793849541) (lf 121509793849541)) (node (lf 9445854496202495295672) (lf 909834881834975270) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 7526983236581629083676)) (node (node (lf 1342104577880981547) (lf 141302814277670) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1761367) (lf 1071938082556788756) (lf 1761367) (lf 1761367)) (node (lf 3522841) (lf 8560235117180634153034) (lf 3522841) (lf 3522841)) (lf 9297996769550045495326)) (node (node (lf 16510288055) (lf 9224002615577585745928) (lf 16510288055) (lf 16510288055)) (node (lf 17114587351) (lf 115454224154646) (lf 17114587351) (lf 17114587351)) (lf 3457357) (lf 9372062977818008420398))) (node (node (node (lf 82209907429036952849072140) (lf 1098966828892192776) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 2105505) (lf 9002920909869565952008) (lf 2105505) (lf 2105505)) (node (lf 2056437) (lf 9003056027753991962650) (lf 2056437) (lf 2056437)) (lf 6346391609265000529936)) (node (node (lf 8117414157133615890572) (lf 2550407190) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13893197967) (lf 8781559983183671934988) (lf 13893197967) (lf 13893197967)) (node (lf 14020102025499227422780) (lf 1126027458379579430) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 7822203199355556839452)) (node (node (lf 61026049810447) (lf 141300398063666) (lf 61026049810447) (lf 61026049810447)) (node (lf 14564384969) (lf 1071938082556919828) (lf 14564384969) (lf 14564384969)) (lf 3326245) (lf 8855220874082240544808)) (node (node (lf 67624059232283) (lf 7231790284410349322248) (lf 67624059232283) (lf 67624059232283)) (node (lf 2105565) (lf 111055640870934) (lf 2105565) (lf 2105565)) (lf 3408225) (lf 9371900852629469298742)))) (node (node (node (node (lf 122889) (lf 9298276008120105762874) (lf 122889) (lf 122889)) (node (lf 4094074925) (lf 7231817306008113594376) (lf 4094074925) (lf 4094074925)) (node (lf 136904835670185) (lf 1099009158747635734) (lf 136904835670185) (lf 136904835670185)) (lf 3482023)) (node (node (lf 117110136348821) (lf 725160913396727822) (lf 117110136348821) (lf 117110136348821)) (node (lf 12101532535098593321028) (lf 7748299120674179547148) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 69827109511255) (lf 882795691481907236) (lf 69827109511255) (lf 69827109511255)) (lf 9371864802941729341456)) (node (node (lf 1319057) (lf 738678859909857306) (lf 1319057) (lf 1319057)) (node (lf 1728595) (lf 7453223274187839537166) (lf 1728595) (lf 1728595)) (node (lf 1056889) (lf 1098989367538040874) (lf 1056889) (lf 1056889)) (lf 7896161312436369653788)) (node (node (lf 168228903354419) (lf 1157560357721391178) (lf 168228903354419) (lf 168228903354419)) (node (lf 8191345281055680184474) (lf 8560172037099036901396) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3309875) (lf 9150404811357684154414))) (node (node (node (lf 110511187435657) (lf 9372026971011221946454) (lf 110511187435657) (lf 110511187435657)) (node (lf 8523341871) (lf 945830694041731080) (lf 8523341871) (lf 8523341871)) (node (lf 16913399980) (lf 882790193923670042) (lf 16913399980) (lf 16913399980)) (lf 3539321)) (node (node (lf 972878685320454280) (lf 1157552657113350158) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 119860593524939) (lf 9076491715581447454732) (lf 119860593524939) (lf 119860593524939)) (node (lf 16577650871) (lf 130849266024486) (lf 16577650871) (lf 16577650871)) (lf 9297996766251510611992)) (node (node (lf 31338833174565) (lf 1157562553523453978) (lf 31338833174565) (lf 31338833174565)) (node (lf 121510330785989) (lf 1071934784022134798) (lf 121510330785989) (lf 121510330785989)) (node (lf 3375377) (lf 1071967769371164722) (lf 3375377) (lf 3375377)) (lf 6862999530218191224862)) (node (node (lf 1098981675319459988) (lf 5460866824533992112136) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16980353237) (lf 90162772344854) (lf 16980353237) (lf 16980353237)) (lf 3293509) (lf 8855392014166615818286))) (node (node (node (lf 2080514063) (lf 1157503178686709768) (lf 2080514063) (lf 2080514063)) (node (lf 1564857) (lf 945830694041829384) (lf 1564857) (lf 1564857)) (node (lf 140203773255855) (lf 1044919782925025306) (lf 140203773255855) (lf 140203773255855)) (lf 3506559)) (node (node (lf 15944730714125) (lf 882794047583322132) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931085) (lf 945832893065019404) (lf 13758931085) (lf 13758931085)) (node (lf 68727731871803) (lf 1098986069003108390) (lf 68727731871803) (lf 68727731871803)) (lf 8043492070646436053020)) (node (node (lf 1417261) (lf 141304022384678) (lf 1417261) (lf 1417261)) (node (lf 14967038163) (lf 693635709025861652) (lf 14967038163) (lf 14967038163)) (node (lf 3375389) (lf 9224444004624952574026) (lf 3375389) (lf 3375389)) (lf 8043699237328807100446)) (node (node (lf 8120639543) (lf 639585916695986184) (lf 8120639543) (lf 8120639543)) (node (lf 778329) (lf 135247849373718) (lf 778329) (lf 778329)) (lf 3162451) (lf 8043618184630142189620))) (node (node (node (lf 7674638256168252850316) (lf 725157614727577612) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1459212463857270853) (lf 9002956938666584981512) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2056403) (lf 9224480007033692536858) (lf 2056403) (lf 2056403)) (lf 6420223621556246741008)) (node (node (lf 34636696870927) (lf 2818842646) (lf 34636696870927) (lf 34636696870927)) (node (lf 16040714383) (lf 738668406630432782) (lf 16040714383) (lf 16040714383)) (node (lf 2089087) (lf 1108019656671526950) (lf 2089087) (lf 2089087)) (lf 6863008536317934354460)) (node (node (lf 130853696299150) (lf 141303216980018) (lf 130853696299150) (lf 130853696299150)) (node (lf 52232909840411) (lf 81367216242708) (lf 52232909840411) (lf 52232909840411)) (lf 3457321) (lf 8855256902879259574312)) (node (node (lf 67624193450011) (lf 8781316786604770230280) (lf 67624193450011) (lf 67624193450011)) (node (lf 2105553) (lf 134148203626518) (lf 2105553) (lf 2105553)) (lf 3514795) (lf 9150666024534118629430)))) (node (node (node (node (lf 319503) (lf 8043735289215570313288) (lf 319503) (lf 319503)) (node (lf 8389107757) (lf 738665108229881864) (lf 8389107757) (lf 8389107757)) (node (lf 1117024664621220008) (lf 1126034055449444374) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3277173)) (node (node (lf 47830836387863) (lf 1157515273717448718) (lf 47830836387863) (lf 47830836387863)) (node (lf 14564270277) (lf 738667307118805004) (lf 14564270277) (lf 14564270277)) (node (lf 1684415537923154006) (lf 7453367401470543560740) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 6346382606463792283672)) (node (node (lf 160532187643941) (lf 88521021145114) (lf 160532187643941) (lf 160532187643941)) (node (lf 185823505596499) (lf 882783596853903374) (lf 185823505596499) (lf 185823505596499)) (node (lf 2105593) (lf 1126015363751493674) (lf 2105593) (lf 2105593)) (lf 9150566931048665137180)) (node (node (lf 29140480991253) (lf 1157559258746617938) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869901) (lf 738675003700232214) (lf 6241869901) (lf 6241869901)) (lf 3350935) (lf 8855274920576303972398))) (node (node (node (lf 1155085) (lf 9372063002007264231514) (lf 1155085) (lf 1155085)) (node (lf 17114325167) (lf 1125974681820905480) (lf 17114325167) (lf 17114325167)) (node (lf 1957999) (lf 1071941381091803162) (lf 1957999) (lf 1957999)) (lf 3277179)) (node (node (lf 50029859676187) (lf 1157559254183215118) (lf 50029859676187) (lf 50029859676187)) (node (lf 14631420107) (lf 76968632827916) (lf 14631420107) (lf 14631420107)) (node (lf 66528440393833) (lf 107756703334438) (lf 66528440393833) (lf 66528440393833)) (lf 9372080980121890029592)) (node (node (lf 57727112224777) (lf 2818883617) (lf 57727112224777) (lf 57727112224777)) (node (lf 134704738771141) (lf 9003083042754686468110) (lf 134704738771141) (lf 134704738771141)) (node (lf 3490065) (lf 1071972167417741362) (lf 3490065) (lf 3490065)) (lf 7379535385880762466334)) (node (node (lf 34638307680295) (lf 630578717441228808) (lf 34638307680295) (lf 34638307680295)) (node (lf 8523604059) (lf 945846087204503574) (lf 8523604059) (lf 8523604059)) (lf 3490121) (lf 9150548926545760272430))) (node (node (node (lf 95668115996815) (lf 88519813152776) (lf 95668115996815) (lf 95668115996815)) (node (lf 1548473) (lf 1125974681821003784) (lf 1548473) (lf 1548473)) (node (lf 139654017433774) (lf 1125984577425653786) (lf 139654017433774) (lf 139654017433774)) (lf 6862873421732043227152)) (node (node (lf 51129237069837) (lf 1157540562887917588) (lf 51129237069837) (lf 51129237069837)) (node (lf 61028197556239) (lf 882782497342373900) (lf 61028197556239) (lf 61028197556239)) (node (lf 17114833147) (lf 1044946171204288550) (lf 17114833147) (lf 17114833147)) (lf 9371657643955939688476)) (node (node (lf 11068316686594672459788) (lf 141300800765994) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8120901719) (lf 738671705299648532) (lf 8120901719) (lf 8120901719)) (lf 3490077) (lf 8043744273325080887326)) (node (node (lf 8120639529) (lf 8781289765007005958152) (lf 8120639529) (lf 8120639529)) (node (lf 729169) (lf 111055640805398) (lf 729169) (lf 729169)) (lf 3342675) (lf 9297996782744185028662))) (node (node (node (lf 29139004497941) (lf 88520081457164) (lf 29139004497941) (lf 29139004497941)) (node (lf 117111747322053) (lf 9224479997138087886856) (lf 117111747322053) (lf 117111747322053)) (node (lf 68727597867061) (lf 909817289648685092) (lf 68727597867061) (lf 68727597867061)) (lf 6862999522521609830416)) (node (node (lf 86441664369572614550798350) (lf 107762944606230) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5436465169) (lf 909805195020648462) (lf 5436465169) (lf 5436465169)) (node (lf 115457138711704186634616894) (lf 111055640870954) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 7527109337371195686940)) (node (node (lf 3288719377) (lf 141304022384690) (lf 3288719377) (lf 3288719377)) (node (lf 67626072694811) (lf 1071938082556952596) (lf 67626072694811) (lf 67626072694811)) (lf 3244331) (lf 9372026945722454507560)) (node (node (lf 67623924883483) (lf 693629111150755848) (lf 67623924883483) (lf 67623924883483)) (node (lf 1908841) (lf 945863679390810134) (lf 1908841) (lf 1908841)) (lf 3228003) (lf 7822320309438543102010))))) (node (node (node (node (node (lf 1613961) (lf 8043735281518988918842) (lf 1613961) (lf 1613961)) (node (lf 1126004373065261210) (lf 882780298318888968) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1621361844068098120) (lf 1044946171204288534) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3211625)) (node (node (lf 1243039680132513813) (lf 88520081588236) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 14430101705) (lf 8781289767206029213708) (lf 14430101705) (lf 14430101705)) (node (lf 16443416757) (lf 1107975676205776932) (lf 16443416757) (lf 16443416757)) (lf 7822257235954015617040)) (node (node (lf 270367) (lf 130852689133590) (lf 270367) (lf 270367)) (node (lf 5436416017) (lf 1125977980355657742) (lf 5436416017) (lf 5436416017)) (node (lf 9445881521099734106334) (lf 945863679390810154) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 9150422815860589019164)) (node (node (lf 7583703057) (lf 1157560357318737988) (lf 7583703057) (lf 7583703057)) (node (lf 122610245066955) (lf 945837291111596052) (lf 122610245066955) (lf 122610245066955)) (lf 3457325) (lf 7822230230848925761582))) (node (node (node (lf 4899151881) (lf 9372081008709192351820) (lf 4899151881) (lf 4899151881)) (node (lf 4228341807) (lf 7748371176069194350600) (lf 4228341807) (lf 4228341807)) (node (lf 8255266859) (lf 7453223280784909303834) (lf 8255266859) (lf 8255266859)) (lf 3277175)) (node (node (lf 5838921751) (lf 88520215904270) (lf 5838921751) (lf 5838921751)) (node (lf 15638012041) (lf 909804095509020684) (lf 15638012041) (lf 15638012041)) (node (lf 16712130775) (lf 9076870031144286797860) (lf 16712130775) (lf 16712130775)) (lf 8043492068447412797464)) (node (node (lf 30239724216359) (lf 1157540563290570778) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327135158341) (lf 1098956382188912654) (lf 64327135158341) (lf 64327135158341)) (node (lf 3416479) (lf 945863679390810162) (lf 3416479) (lf 3416479)) (lf 6862945487022662680606)) (node (node (lf 93091568025198314593337364) (lf 1157562558757945448) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389369933) (lf 909811792090447894) (lf 8389369933) (lf 8389369933)) (lf 3506497) (lf 9150485876150976970798))) (node (node (node (lf 1206988891270283277) (lf 88520082333708) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 499769) (lf 1044909887320309768) (lf 499769) (lf 499769)) (node (lf 62129856700463) (lf 945840589646413850) (lf 62129856700463) (lf 62129856700463)) (lf 3416479)) (node (node (lf 120407194837147) (lf 725164212334313492) (lf 120407194837147) (lf 120407194837147)) (node (lf 12249052440094493409292) (lf 1071933684510408716) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 113643749955257345633878072) (lf 134148203626534) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 6715326497336932417564)) (node (node (lf 1044936280432255112) (lf 111061479538726) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 9002984002601856041108) (lf 81366679207956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3424537) (lf 8781596042767016542276) (lf 3424537) (lf 3424537)) (lf 8043618172535514284062)) (node (node (lf 12752191671) (lf 8559919828922833928200) (lf 12752191671) (lf 12752191671)) (node (lf 14967070935) (lf 3355754518) (lf 14967070935) (lf 14967070935)) (lf 3293515) (lf 9150666020136072118318))) (node (node (node (lf 9346855575561) (lf 1157552656710696968) (lf 9346855575561) (lf 9346855575561)) (node (lf 2105529) (lf 7748542312855034740744) (lf 2105529) (lf 2105529)) (node (lf 16175194345) (lf 8781596019677272358938) (lf 16175194345) (lf 16175194345)) (lf 7822122127965194256400)) (node (node (lf 86322065875085) (lf 1125988427461771284) (lf 86322065875085) (lf 86322065875085)) (node (lf 14027448463) (lf 1125976880844259340) (lf 14027448463) (lf 14027448463)) (node (lf 14020102025499227619420) (lf 1071972167417741350) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 9297933718055750565916)) (node (node (lf 25841409253391) (lf 141303753916458) (lf 25841409253391) (lf 25841409253391)) (node (lf 5973286937) (lf 882786895388786708) (lf 5973286937) (lf 5973286937)) (lf 3227941) (lf 9372026940224896368670)) (node (node (lf 16711622825) (lf 666607514191822856) (lf 16711622825) (lf 16711622825)) (node (lf 2105567) (lf 135247849406486) (lf 2105567) (lf 2105567)) (lf 3490139) (lf 8855364996966898057270)))) (node (node (node (node (lf 1351829) (lf 9371927876426256826426) (lf 1351829) (lf 1351829)) (node (lf 4094124077) (lf 1107960283042856968) (lf 4094124077) (lf 4094124077)) (node (lf 136905372803273) (lf 1126010965704917014) (lf 136905372803273) (lf 136905372803273)) (lf 3408241)) (node (node (lf 117110136316053) (lf 1098966829160628236) (lf 117110136316053) (lf 117110136316053)) (node (lf 1753294) (lf 666609713483513868) (lf 1753294) (lf 1753294)) (node (lf 139104664330421) (lf 909817289648717860) (lf 139104664330421) (lf 139104664330421)) (lf 9297996761853464100880)) (node (node (lf 1319071) (lf 141303753916438) (lf 1319071) (lf 1319071)) (node (lf 16174948559) (lf 738668406764765198) (lf 16174948559) (lf 16174948559)) (node (lf 2105473) (lf 945866977925742634) (lf 2105473) (lf 2105473)) (lf 8043681221830785957916)) (node (node (lf 11879686313) (lf 1157552661139882058) (lf 11879686313) (lf 11879686313)) (node (lf 138003407855771) (lf 1125981278890770452) (lf 138003407855771) (lf 138003407855771)) (lf 3195187) (lf 7822239238048180518958))) (node (node (node (lf 40134926016521) (lf 9150548947436481200212) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228309023) (lf 74770146443272) (lf 4228309023) (lf 4228309023)) (node (lf 16174915757) (lf 9224110711864247484442) (lf 16174915757) (lf 16174915757)) (lf 3449251)) (node (node (lf 84628054252200188107210760) (lf 909815644944941070) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1486246157188956235) (lf 6051225687487578062860) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 136905775308983) (lf 111055640805414) (lf 136905775308983) (lf 136905775308983)) (lf 9371765728147973521432)) (node (node (lf 1324087980348211239) (lf 1157559254988521498) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 102762974726248130400632852) (lf 1125977980355821582) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3547567) (lf 1126007667169984562) (lf 3547567) (lf 3547567)) (lf 8043555122140730982430)) (node (node (lf 1098981675520925860) (lf 1157562559563251828) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832853197) (lf 1107970178647539734) (lf 14832853197) (lf 14832853197)) (lf 3195205) (lf 9150512897748741242926))) (node (node (node (lf 112711552966797) (lf 137449759055994) (lf 112711552966797) (lf 112711552966797)) (node (lf 1056817) (lf 1125974681820938248) (lf 1056817) (lf 1056817)) (node (lf 140203907735759) (lf 1125984577425588250) (lf 140203907735759) (lf 140203907735759)) (lf 3539325)) (node (node (lf 981886983952629915) (lf 88520618491924) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 13758980293) (lf 76969169731596) (lf 13758980293) (lf 13758980293)) (node (lf 2056315) (lf 945863679390810150) (lf 2056315) (lf 2056315)) (lf 7600770212876601507868)) (node (node (lf 1342130966160048171) (lf 141303216980006) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 65427317907539) (lf 1107966880112623636) (lf 65427317907539) (lf 65427317907539)) (node (lf 3244315) (lf 8781596046065551425610) (lf 3244315) (lf 3244315)) (lf 9371783745845017919518)) (node (node (lf 16510337207) (lf 5460875831733246869512) (lf 16510337207) (lf 16510337207)) (node (lf 17114587343) (lf 127550328455190) (lf 17114587343) (lf 17114587343)) (lf 3490125) (lf 9372080992216517935150))) (node (node (node (lf 82209907429036952849072136) (lf 1157559253780561928) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9445588753034933305504) (lf 9076707886164538376200) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2007251) (lf 9003083049351756234778) (lf 2007251) (lf 2007251)) (lf 6862900443329807499280)) (node (node (lf 17044242358287) (lf 10804838422) (lf 17044242358287) (lf 17044242358287)) (node (lf 131405532717199) (lf 9224317869750525509644) (lf 131405532717199) (lf 131405532717199)) (node (lf 14020102025498824769596) (lf 1099009158747635750) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 8043564128240474112028)) (node (node (lf 61026049777679) (lf 141300800766002) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711885015) (lf 1098959680723795988) (lf 16711885015) (lf 16711885015)) (lf 3211559) (lf 9150368779262130241576)) (node (node (lf 67624193450035) (lf 7453151213295266594824) (lf 67624193450035) (lf 67624193450035)) (node (lf 1810593) (lf 115454224252950) (lf 1810593) (lf 1810593)) (lf 3440993) (lf 9371909859828724056118)))) (node (node (node (node (lf 188425) (lf 9372062984415078187066) (lf 188425) (lf 188425)) (node (lf 4094074909) (lf 7748326140072920563720) (lf 4094074909) (lf 4094074909)) (node (lf 136355549880520) (lf 1108016358136594454) (lf 136355549880520) (lf 136355549880520)) (lf 3506545)) (node (node (lf 954862087519273109) (lf 1157506477624295438) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12101532535098593320968) (lf 9002677717688710758412) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 69827109511223) (lf 945846087204618276) (lf 69827109511223) (lf 69827109511223)) (lf 9372026932528314974224)) (node (node (lf 1351717) (lf 84664945745946) (lf 1351717) (lf 1351717)) (node (lf 1522266157846528083) (lf 9224110705267177717774) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1056881) (lf 1126010965704917034) (lf 1056881) (lf 1056881)) (lf 8043735265026314502172)) (node (node (lf 168229171789875) (lf 1157562556744679498) (lf 168229171789875) (lf 168229171789875)) (node (lf 9224371956933029675162) (lf 9002920916466635718676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326259) (lf 9297978763947629002798))) (node (node (node (lf 110512261177481) (lf 9372081014206750490710) (lf 110512261177481) (lf 110512261177481)) (node (lf 8523341855) (lf 1071931485487153160) (lf 8523341855) (lf 8523341855)) (node (lf 16107798700) (lf 909811792090546202) (lf 16107798700) (lf 16107798700)) (lf 3187075)) (node (node (lf 7969822190145161560200) (lf 1071945231530573838) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 119860593524939) (lf 738667307253137420) (lf 119860593524939) (lf 119860593524939)) (node (lf 140204310192311) (lf 134148203560998) (lf 140204310192311) (lf 140204310192311)) (lf 9371783742546483036184)) (node (node (lf 22542605918217) (lf 1157552658589745188) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510330785941) (lf 1107963581577969678) (lf 121510330785941) (lf 121510330785941)) (node (lf 3408145) (lf 1098989367538040882) (lf 3408145) (lf 3408145)) (lf 8043591150937750011934)) (node (node (lf 9002857885867424645268) (lf 630578716099051528) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832738461) (lf 90163309215766) (lf 14832738461) (lf 14832738461)) (lf 3342661) (lf 9150539919346505515054))) (node (node (node (lf 25840603766799) (lf 1157506477221642248) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564849) (lf 1044909887320375304) (lf 1564849) (lf 1564849)) (node (lf 139654084813006) (lf 1071941381091901466) (lf 139654084813006) (lf 139654084813006)) (lf 3539327)) (node (node (lf 33537051025429) (lf 909808493555621908) (lf 33537051025429) (lf 33537051025429)) (node (lf 8117504253868195217548) (lf 1044912086343565324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69827243499579) (lf 1107993268392067110) (lf 69827243499579) (lf 69827243499579)) (lf 8855148809891132719132)) (node (node (lf 24741897609229) (lf 107762944606250) (lf 24741897609229) (lf 24741897609229)) (node (lf 16577650899) (lf 7748326146669990330388) (lf 16577650899) (lf 16577650899)) (node (lf 3391773) (lf 9224444009022999085138) (lf 3391773) (lf 3391773)) (lf 8043708244528061857822)) (node (node (lf 3825639449) (lf 639585917232857096) (lf 3825639449) (lf 3825639449)) (node (lf 778321) (lf 137447141064726) (lf 778321) (lf 778321)) (lf 3227987) (lf 9372026952319524274228))) (node (node (node (lf 7674638256168252850312) (lf 1157503178955145228) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 178125984563269) (lf 9076743914961557405704) (lf 178125984563269) (lf 178125984563269)) (node (lf 137455464251602) (lf 90162772361252) (lf 137455464251602) (lf 137455464251602)) (lf 6862963493724590800912)) (node (node (lf 52228882915343) (lf 10804871190) (lf 52228882915343) (lf 52228882915343)) (node (lf 8781650092566125297806) (lf 78067875889166) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69827243729007) (lf 1126034055449444390) (lf 69827243729007) (lf 69827243729007)) (lf 8043600157037493141532)) (node (node (lf 1071961176731410574) (lf 141303619682354) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 67626341195803) (lf 882786895388819476) (lf 67626341195803) (lf 67626341195803)) (lf 3506473) (lf 9150404808059149271080)) (node (node (lf 32439015923739) (lf 9002677715489687502856) (lf 32439015923739) (lf 32439015923739)) (node (lf 1712289) (lf 135247849472022) (lf 1712289) (lf 1712289)) (lf 3539297) (lf 9372026953419035902006)))) (node (node (node (node (lf 319511) (lf 9150539933640156676168) (lf 319511) (lf 319511)) (node (lf 8389107741) (lf 738665108498317320) (lf 8389107741) (lf 8389107741)) (node (lf 8255299691) (lf 1126035154961088534) (lf 8255299691) (lf 8255299691)) (lf 3309941)) (node (node (lf 47832447000599) (lf 88520215805966) (lf 47832447000599) (lf 47832447000599)) (node (lf 15638012101) (lf 76968364261388) (lf 15638012101) (lf 15638012101)) (node (lf 1684415537923153974) (lf 7748542328248197529636) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 6862891440528599253016)) (node (node (lf 160532187676709) (lf 88521021210650) (lf 160532187676709) (lf 160532187676709)) (node (lf 120410953392339) (lf 909805195020779534) (lf 120410953392339) (lf 120410953392339)) (node (lf 2105585) (lf 1126027458379579434) (lf 2105585) (lf 2105585)) (lf 9298140883638609985564)) (node (node (lf 64324987412517) (lf 1126015366369067090) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369947) (lf 84664945688598) (lf 8389369947) (lf 8389369947)) (lf 3375425) (lf 9150422825756193669166))) (node (node (node (lf 24740957921293) (lf 9372063014101892137072) (lf 24740957921293) (lf 24740957921293)) (node (lf 17114325151) (lf 74770146476040) (lf 17114325151) (lf 17114325151)) (node (lf 69826572574827) (lf 1098962979258679322) (lf 69826572574827) (lf 69826572574827)) (lf 3309947)) (node (node (lf 50031738724379) (lf 1157560353694859278) (lf 50031738724379) (lf 50031738724379)) (node (lf 1679437) (lf 76969169698828) (lf 1679437) (lf 1679437)) (node (lf 66528440393817) (lf 111055640870950) (lf 66528440393817) (lf 66528440393817)) (lf 6198817663272125448220)) (node (node (lf 89464347826477860678582280) (lf 10804871206) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 134705007206597) (lf 9076870019049658892302) (lf 134705007206597) (lf 134705007206597)) (node (lf 3522833) (lf 1126015363751493682) (lf 3522833) (lf 3522833)) (lf 7527109338470707314718)) (node (node (lf 30239992635415) (lf 630578717978099720) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376087583) (lf 1071946878649925654) (lf 6376087583) (lf 6376087583)) (lf 3539273) (lf 9371909855430677545006))) (node (node (node (lf 113260302041231) (lf 88519813185544) (lf 113260302041231) (lf 113260302041231)) (node (lf 1548465) (lf 7453367386077380771848) (lf 1548465) (lf 1548465)) (node (lf 1974385) (lf 8560172040397571784730) (lf 1974385) (lf 1974385)) (lf 7526956208386795044880)) (node (node (lf 85837127537679366701088780) (lf 1157552657516003348) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 61029271330831) (lf 909804095509250060) (lf 61029271330831) (lf 61029271330831)) (node (lf 16846119099) (lf 1071967769371164710) (lf 16846119099) (lf 16846119099)) (lf 6862945485923151052828)) (node (node (lf 11611185293) (lf 141301337702442) (lf 11611185293) (lf 11611185293)) (node (lf 5973401625) (lf 738671705568083988) (lf 5973401625) (lf 5973401625)) (lf 3359007) (lf 8855419026968287068190)) (node (node (lf 8120639513) (lf 9224011622776840503304) (lf 8120639513) (lf 8120639513)) (node (lf 1056857) (lf 115454224187414) (lf 1056857) (lf 1056857)) (lf 3391829) (lf 9371783759039157452854))) (node (node (node (lf 46731190542357) (lf 141296639590412) (lf 46731190542357) (lf 46731190542357)) (node (lf 13758963909) (lf 639588114377064460) (lf 13758963909) (lf 13758963909)) (node (lf 66528305913909) (lf 945846087204519972) (lf 66528305913909) (lf 66528305913909)) (lf 7822230214356251344912)) (node (node (lf 86441664369572614550765582) (lf 111061479538710) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5436448841) (lf 945833992576483342) (lf 5436448841) (lf 5436448841)) (node (lf 115457138711704186097745982) (lf 115454224252970) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 7600896313666168111132)) (node (node (lf 3288702993) (lf 1157552660737228868) (lf 3288702993) (lf 3288702993)) (node (lf 67626072629275) (lf 1098959680723828756) (lf 67626072629275) (lf 67626072629275)) (lf 3260715) (lf 9372080988917983051816)) (node (node (lf 94905178124558541550600218) (lf 738665108095549448) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66528037642313) (lf 1071964470836232214) (lf 66528037642313) (lf 66528037642313)) (lf 3260771) (lf 8043681238323460374586))))))
set_option maxRecDepth 524288 in
private def p21792 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a0c01c80788113013c03d851f0a3610cc21a80330a3214743fc87f70a1e0cec263862b0c5a18cc29385290a5a1914308854b01121abc08580b1004615cc341808b830e0c2423240898a3614643fd850f011602243f687d107460f8e10c84ee8677077c0ec86af01121f42027c0830a3e146c21984350a320fb4136826306760f8c37c804f01d90f8e01985190a3a1fe428f87f70a361fec28783f104da099c1d5821f09de0ce4322824b03ba077c29387790d5e183c05b846500720c143f2433b8a3214743fc851b0ff60fc41f6847908f60d143f64339843e0eac26384ef0c5607be32386448107147c28d8433086a00cc28c851d0ff21fdc3fd850f07da09b413180830ef207740c2833900f60cec1f184c70c5618b429385290c8a184423283db061213bc341821f009607ba1f1c33900f6146428e87f907e209b4133836901661aba19dc33900f6146c28c851d0ff21fec133826308f211f40d887d08673146428e87f901061de40ee83150a3e146c219843500661fec28783f104da099c19d87ed0672177c31084c708fa1f441f185490ae61a0c01586af011e02da2b9c3f504da09ac2cc45498a3e147420c886687c7146428f87f7030a14743fc81dd0066143c01181410ae615d4294852b0c22152423283e3060a0c2405887e50d0600d435746218a1e146c28c87fb0a3a1fe4019831501061de40ee833b0fda0d7419087ee8bbf146428f87f7030a14743fc81dd0a3610cc21a80330a1e0fd4136826b0c5a18c4294852b0c2215d423281410612008c3418599809601e219dc47b06c20e8c263832f1bb618aa19cc0830a3e146c21982bf086a055401985190a3a1fe43fd87ed0b6a237c19d8339134625fc23e859904f516d628e851f083116662db856d023d15362b5834f8bd216d2041c51f0a3610d428c851d0ff21fec133826304b611bc23a8dd50fa211f46ff8e008067020c2378032819314bc2a64083819200ce28c851f0fee14743fc83ff0fca10043bc851b0ff6143c1f6826d04ce098c21a84331baa1f4423e8219006609c416a827d0fda0d841d184ef0c9214a42f0833100f6020c0f7c0ed0df100ce28c851d0ff2147c3fb83ff0fca10043bc83fd07ea0fc401982a88193147c28d843508660afc70385190a3a1fe428f87f707fe1f94200877907ea0ff41f882a900721abc1b481df006e1a0c1848187021a008c23c851b0ff6143c1f6826d04c60d3c24383430fa201ec10c80b10a8a151c29385290b32191429c85a3034e13bc274807104a20eac1cf803d03de1be43f987df019203aa1a7c5190a3a1fe41b481df0a3e1fdc184810d08f210043bc83ff0a361fec287826704c612443f68121074606b403d80b10a8a151c2a585270a5214b42ef85ef0c660cc419783e5098609dc1a784a30b5a18dc3104e078a3e146c21984350a321fdc28e87f907fe1f94200877907fa09ac133827d09220484702c2a10291380e4d3898f06f22662700c2030fbd37fe4d7896503f225da6fec2771bf70fec2d68df98c6e17e26fbc0e11beb1574296864d09dd37ce0fc8d9c8b830b0c2e04df187ea0fc40068001055137be0d2811e9bdb05546b14deb8a3e146c2194de988221332373c22d03a2094210ec21d0426083c373421d8dc608743844de79bba03926f2c4710395378e13e83b305ad37862d082509ac70fec6b1814e994b32941284ddf8a5e17da6eec3e50aae191c2f645858c8e16126edc6470bbd17ce29685f307c9376610e83a702ba0b1c2c485cf8bea173a652c59f0ca3194c3284ca1994a0dec6504dd78c8e16620d4c1a904a2166432385a0910b03142eb854f8c4a153a110c4150999063e0c7822102422214441826e9b9f044c6e783f104dd37560908221035d374e13e82a8927f24fc4a0826e91a3182c2bf48cf919e23441374dd19af205426e7c113016937362e185d69b97087c6e5459b8ca6166a280c5110a01372e28983ab04a203942d08dc98c8e155a6e3c2510c2618542d24dc58c4a18ea2e8c6530ba117ee2fd83fa914b05a40b788a49b870fd4136826b009601d26e0c2d91ae9149629285828ae314942b84dbf8a3e147420184050fe9366628f851908ad170e31285c291f736644bc81c511f51fae4cd89a90a3a14641f883ed0682260419383190fd612543f64dbd864e369a2b6c5250ad936ee2118d6e9b73147c28d8d9e8af7363c2bd4db7864e36d618d8db384f636c66b885d48fcf112c22287e69b5f0d3418e4dad88fa11ec6d5c1971b360c6a6d4c5e90bb517fe2ff83fa9b4f0fec18d85ff8bfe176630585d89b4b0a7c20b4da385220a2a6d0c169029d367e16784329b3b0c740cc8d9b8bb617a42ca4d99838236526cbc1c11b070fec6c18198810f03540434d95837e243a6c9c5ff07f5364608f858d8b1a363e31b85629b1b36246c5cd8307f536260cf81969b0f35842e14d8587f6065c6c1c5ff1b03182c2c94d7f9aca05426bec49b0f9935d66ba82b09af7171c15845c1855e170413b4d798b02171e2f485c69aef35d41574d5d884635726bacd6b0b8535ce157827b0b8317046b8c6370b5901ce03980608afb15f40a84d6f87f6358c0a94d6d8c4a15f26b5c5231ad317f41fd4d67869a0a3a6aecd5d1acb0fec6b1c57d1ac318942fe456f8c7215ba6afc1690846054a6aec16902a5051613582670289) (ReplayFast.packedGroup 6 0xa44047885310ca010418d85d50502148443185ad04e9023e28f8519040e02e414188310a3a20fc135825b04c6099c0478dcf0d76077c1b480d310720e341c8851b1082087c1d581090a1e02a407085570a4e18ac17c83fd098e131423c849308ed0be61fa83f105020aa2141c5190a3a147c41f826b04b6098c1338dcf0d76077c1b483f504da25e403c86970a36210410f83ab0212143c1f8847b00fe382c07085270ab2151431585290162131c2f0802d07fa0cc441082710551034e1b9820701a60f9c136825b057a03341768102840f023c28f851907ce09b4133825b02021d9c1038839017a0a0c35d809b00660be46f2893485f3146c28c851f1082098c12d84cf09aa37c2141c5190a3e096c1f3826d02021d9c05e851b1082087c1d581090a1e0fc413382f8840f146c28c851f1082087c1d581090a1e0fc41368267040e0a0c35d82f9816601ec4c58df68507081c28c851f04b60f9c047826d02021d9c28d88410a3a20fc1f8809d013620d40198283063e20c2141c1df06d2087c1d581090a1e099c12d847b00fe03842ab82f90395081e28c851f04b60f9c047826d02021d9c13180f30176204c21c883105061aec03f82068507147c28c84391062096c1f3808f04da04043b380bb102603cc1f8826704c602cc03d82078506133c10344398a32147c13683f104ce10e435d80b30a32147c21c808d0d7510e628c851f04b60f9c047826d02021d9c1f8809d013620d4019831f863e12d41ac42f98a4e124c31584c28507146c28c851f1082087c1d5810912f2147441f850f07ea09b4135847b06c213ac32285270a8a17b41f28deb056620a417e82f90d2e208403c85f9006a008c3be86bb03ba02c20ecc51f0a320044003827f05062084418887f1c19075628f851b0871023e28d85190a3e21041d581d50a4e023c287851d107e19141f187d7043e13bc23c8548811f00140ea85270aae146c28c851f10820eac08489790a3a20fc1fa826d04d601e434b8e0b1062383c23c847d0fae1a0c3f9803f0f0604840ec8821083a023c70641d98a32147c1fa81d50a4e37ac705883107e207646e946838a3e146470588310aae0fc41f6807b1c121a0c1a54e0f8a3e14640ea85270c8a146c420821f0756143c2774e098a32147c136826707e201ec05b86bb00fa1f5c1fa826b12f201e434b8821083a3824090803f0f05383628c851f07ea09ac136897900f21a5c1f88267016e215c01686ba9c17146428f86450a36210410f83ab0a3a20fc287847b09dd21fe28f851907e209b4133807b00fe21fa704c5190a3e0fd4135826d12f201e434b851b1082087c1d5810907e2099c072885300f600b443fc0b70d75076628c851f07ea09ac136897900f21a5c0ea85270c8a146c42083ab0a3a20fc287841910fe00fc3c1812107c61f5a0eac5190a3e04244bc851d107e143c1fa83f107da09b413585450c56075435d836903be02bc056802300f601fc03c88310d2e00b44108683055207641a5468384fa37aa0ecc47907fa131a0eac5190a3e07643eb862b0a3a20fc1f8826d04ce096c059898b011e243441883610d060754019846b03951a0e136826707e202cc4c5890d04b6146428e851f107e143c2618493039600cc237868283b3146428e851f107e15140ec86bb07e209b413380b304d6099c131825b0006373a0ecc1d902120da403e80ac9c0f042c1d5807d0fe51f9608587e48d07146428e851f107e0fc41f3890f06b21a0a2d1c251015e168c2a3c62f0a8d38060d686129bff168c1284df1840a204a4bcc51f12f214741358267001600040a1841d083237c26eec51f0a3211626eac2f508ad365608580b100e2361e2a3862f0a71025641880950fad262e28d85190a3e210428e883f08f611f4418808f0fad25fe0b6894e92f309ac133826304b600046e74959821202f41df8ddd01c51fe62fa854a8fef25644c08169128900be201802e8fe7087c07243e388fa0f8a3f7c51f0a3610d22bec4010af91fb61f2853b8a8e18bc2f7452b8a5614ea2afc6530abd1f96058852d01c9188e31c86228fa30c646cd81948ef3070c01946f984ce096c0e346af86f237ca017c02f10cd1a0e24c88348c67147428d85191086126441b441d8a3e147420e8519107e1aec3be8821080a00c4433463192f236544a9462184f615362a6811c8a5f14bc29f457d8056219a291c5230af9184e28e851b07e20fb4248846f068517e61fa826d04d600dc03c45df838200ca2dccdfb04f516662fc83fa8af30fec6c382ac8aeb153408d454984ce098c0d7452d8aae191c2a243658a56184a1aec00b036d0cee28f851d083200e420b430584e20a5603d834a811314bc2bc40838a3e147420b404f830e0c2403840338a3214743fc851f0a360fc41f683e70866020c019835d06c20d943f787ed0fca09f41a0846b06b100ce041851f0a3610cc01985190a3a1fe43fd850f07e20fb41f3804f00f6022423c847b08fa1fb43e88341011e025413882cf04fa1abc37c87e502160eac10f82950a4e155c32280e109da02e41ca87f306fa0dfc4c542958a32147c3fb83050b720a52044c04f00f600cc28c851d0ff2147c3fb851b0ff6143c1fa826d04d6022437c81090756087c19c84ef049607740ef86450c9a1de435785270a5a183c2ae846501ca0c14184803d0fca)) (q (ReplayFast.packedGroup 6 0xd4027851b0a3209ac131802f000a000c0b082fb0f0a24ec448815712c900be28d851f08660fd4135826d00f200d401783ed04b60b5c17680611b3205ca01ac075011e146c28c851d108600d441183ff0026061201ac51b0a321474421808f054200d4200877f04ce09ac0a34035854200d400788670a36146413683f104ce237c05b80a8806b146c28c851d1086023c135826702921dfc2008184805f146c28c851d1086023c1358267005e00d40248075116a0ffc20088231c0a1dfa03ac51f0a3a3692024c035009e146c28c851d108609b41fa826b009211cc0c780750d3201dc153808280eb01d4192802f006a2274456804f117a0bec28d851900060024046809310aa21dc35e8725005a00ac01f857504f101d60278035117a00bc28d85190a3a210c1338263106611fc0d787d8809300d4456804f117a146c28c83f107da01d4459403584da0fc413381ad006a0a9c05a81ad006a0a7c017804f07e20fb41338263028a0d040d78048828b146c28c86bd0a32146c1fa826b04da06b401a82a700ee1a641f3826704b6040c3b4805910560a1c23982748093146428d87d9005e06b401a82a7053e00e41fa826b04da01dc34c804f0a3a210c419847f10de019c00488908073013c28d851904da0fc41f6826704c606dc05b82fb06961f6435e814511c900d60d6802f009e146c28c851d1086023c1f883ed04d6099c1318035036e07543ec84010efe0524150803900920d2c35e8145810220ca01ac02f0a36146428e8843011e00d420081450efd00d603d81ad0a36146413683f104ce00d435e8003016900d628d85190a3a210c1b48034830b013c4d189370a3614641338263035e25cc0cf87d8806b077401182a1006a06120eec02f0a36146428e8843011e09b41fa826b04ce01dc0a48360830b146c28c851d1086077c425808f0a1e219c05881850a9617d430b8464835b06b4047851b0a321474421882307fe020c433802f0006075602789a3126e146c28c826704c60cc20d6c51b0a32208c13683f507e209ac133802300ee1a6401680b50d79063e45e88b5097a22fa03ac341064e20ca017c00f0a36146413683f504d600bc34c800500ed00be002800b0a32146c136826707e202dc35e8117009e023c1f6826301da06b4392807f00fa20cc3ec834b00ea00fc0208785104e048413e877f0b6a00ba03ac2710a36146428e8843011e099c12d885300ea00ac411877f04fa063c0ea41ad90f6215c033889680eb0da41848187021a0ffc0168071053214fc2d585be8093013c28d851904ce098c47281b711921f640cf88d2806f01fc1d287e4806b008c027851b0a321474421808f04da0fd41f883ed04d60f741ed830906021a644138075006e00d40258049007a1dfc35e87850e4a077410d87e500fe06b2198c8df036e06943ec4185811e146c28c8185030e1dfc01b869885f7013c28d85190a3a210c1f883ed04ce098c0db834b0fb211fc41941ad80f60d2c41941818bea14f2092c187061201b2027c12507fa11e428d85190a3a210c28f850f0872013c0c086bd03be0da4263862d0c5e18440d685f9083106b61fe808f0a361464287808b0d310606092833b0301013e09281810a361464027833b0d79013e01e8181004604941fe84790a36146428e8843011e143c08581df06d2131c316862f0a7206b40278698835b14740c081250872147c01b8418830310e428d85190a3a210c23c826d04ce0cc41f880b70d7a077c09283fd0a1e0da4263862d0c5e184414f85b508ee0a1c415808f05f60cc4309812507fa146c28c850f04ce098c0d681210f0a060423244778a32146c136826706620fc405b86bd08d6146c28c826704b609d221cc51d024a147c20b43618d3215f43bf41258a32146c198851d1086023c13683f507e2099c20e8125016e0aa435e882307fe0d82092c001024902a605486bc883b0034092436191be219c054c0a9120909d60e582750ff50cc60048124805f00bc411431f8212087c17cc3ab1bea1fca092c1250fdd09d628d85190c6609d441b412584d6098c0b0800f02490a0e32682818bea1572092c1250026184a13ac09f121d081e0f785a0818f031c390870b01821b72063c0c70e9e02f440741d985da0af2075c51b0a321382069cdc708c9031e05f80bb0ec902ce0fe8150812b025433580450cf1025602080430dd102464a689a5038225ca047c51f0a320fb4136826312f2023c39180ed000602544bc809101662242048c9790a32147c047872304c60fb413680ed0a3a146c0488093092102ce6f585190a3e0fd4135826d12f201e434b809507da098c047872301d603b44378067117a004416b82ed057a031c02f409584c625e41f6826d0a32147c047872301da146c420851d107e11ec23e8094811f37ac1fa8979011e0fb40ec82d6811f146c28c851f1082087c1d5851d107e0fc41368267040e02e4047802301a620c414086bb04ea02ca140c3610212077c03f80b10a5a038213ac003011d034e04782070a3e14640698839071a02e428d8841043e0eac084850f07e20fb40038343068201ec23c8df6811f147c28c820701720a0c418826b04b6098c1338dcf01a620e41c6851d07e20fb4047841d082e052400780130685023e28f8519040e02e4141883107ea09ac136897900f21a5c0698839071a) (q (ReplayFast.packedGroup 6 0x146c21983f507e20b5441182a880e70aac03982d91bba147c28d8433057e06bc4b048238a36147c21982bf1bba0a44150898104ee208c4b048338bf617c420640738516146c28f843307ea09ac0a1807305aa0a8403c806080e70fd41f883ed055201cc16b41438a3e146c21a843307ea0fb413582670b6a01d415382d702be050a418c16d02d22282415c47b135d20a60b48d6283ab147c28d81d4904f063c28f851d0a321f1c22187cc904710a46fd482185a20ae22bac1570ae9204e0fc85f889f321ac4d0813b129d13060c38309043e0eac084864d0c2e13b4277846108ca130427c82508ff7115428641e383c6132a3f9c0190977007c503418b831601e2250c4bb09411fc651887ef802e2f2234bc1f70d2d1f8e148828c8fc32f3400b8a348fbb07bc6f047d9803e2fca3ebc01f19891f4600d8bc88f7f070c0cc47bd820201923d3c01f14151e96145836d06b109be493892504dd1e460e0812e8f0b07040ca47838542051a3bfc32716dd1df600c8a548ef30d34144463986f635a41fd85c31b5218e2308c6110c051dde18c877585220d3414645c98e1617223b9c34d094518ae31582b08a47078c26442558a46159a0e7c2a1051907360e7825503991dbe0e18d828edb0064514476b803e2ee23b3c01f1539184e25e86128c770a4431d47258562373418d40e9819a044407483f88e470cac18c47218386194a385c525029d1ba60ef85a88dcf0a6c14546dd853e0a2a35dc16d029d1a5e0e085da8d07158412846098c1218a233cc29f051919ae1b784c88ca7067c0ca464782ce053a322c4bd0905190630483fa8c7b06840ca45058a0a115a31dc60b051518e630182b10c230d34308463786f60a2c14682d9069a0ac46e686028c6736a42b5463185ea0a2a317c32b03421f42316c2910c570b64145462786521812312cd910329187625e861b8bf6188c2504615864e0c62309c49d080e13d422f84568c230b64147460b85b20ab2304cda90631181e0e18bce8c0b36cc18c40e781ce034213ac37304e9180e1bd831c8c0311842ffc3650bd5042e0848de681db0c1c0764035821600d217cc10905f10ce628983388beb0e844ac403786c600da2f4c1091b9505161b1814480ef144c03b43e38a2a0f8a2f3c51d1bd116ae0f081c68443147411044c78a2a131a071c10901c5038608480e081bf042406f40e58212039227ec51109f913fe28884fe80d7043403544e98a2613a2038c10d00e101b6086806c88cb145c23240b1821602c2056c10b015902ae08580aa815f042c05744eb8a2613aa277c51309dd139e28984e689db144c27644618a2e11822c5c5ab0b1516f62fa85e68b3b17d42de45618bea15822cbc59d0b2d154e2ce85528a8716742a145518bd215422a0c5e90a8114ce2f485328ba718542e945cd8c2a17322c3c6150b0d16ee31785ba8bcb191c2f245cb8c8e172a010c653004117de305861c8be318e430345ef8c6e186a2f6c6370c090fee30083fa87cb17dc1f245eb8be20f922d3c5ef07c916962f683e48a6317ac1f242518b4e0942083c5a504a10086298802081f7041c07d40fd820e03f2037c10d00dd03fe08380fe8127146c0494125821a0492045c51701150c461888de280f3045403c4103821e040a080c10f020111a628f84688bfb10a415744cd8a3a1332286c5190a19132e28e84ca89931474264450b8a32142a284c5190a11141e28c850689e7146c27945f98332164c0a845a984a20f946ef85a88b3f167c12845e184a216ac2d445db8332054c2c9c8d10b2516fe00f8bbc8b5b0bd414745a1829e04a408d421987f6360c30085fd0bd218942ed863b04320c722c6c3790562160e6e6831c82f30fec6b0860882eb05d412b81788afb1084156433b883e0cea2bac3dd0235158e1b98d748abb107c21289908987130c4aa4557897a12822a5c38d0579152623d87ba8a7f182c31344638c1618f2201c51d08c6100c3b783ff0ed514f629e816702de258229ec97f128113162c6819687bb0fec6fc85628663096c13381c908ee13141ee8330889b11344614207840e077428d8033040e134c3f8453b883e13dc294c4db1ad618ea293c37d0871118e28f851d08c514864a78975037e2422262c955134e0f74261c97d037e244a240c15702a111de47d88f30c62070c4a144038802100c3d344638f8e1db420287a4889b096c13381c91172228445f88a909ee177a198c3311349111e2c184db0b3a190221cc5ff06390f7628f851d07ba36fc3f084010fc510662138d6e87bb147c28e87750eee0ffc3b94361837e360a19dc4f7089902de28e8519016d0cc64d0890512e613dc3bc40b7816e0cc424b84950f210cc628c851d016e00cc24c87be85f7007c487409184ce096c0e48091006509d616c82b084db180c1fd42198936136a103c51b00661f6c26887dc83bb135c26a802e83ab37b421a41af885215e20d6c2bf0af1063e2258447011d061602c805b0e650516084807f03b602c2076c02d02fe00fc6ca40b78f2a35f43de40b586220ebc1fc40a98a2e118a049c48f076a13ca046c51b03ca122c2644083822203b203bc21f09d900e610c851302f61b9c1038038809f043402083a901c90126084821b007e039201cc51307461204277403583be0da41f2853b015900be01780350002002c0048038805f) (ReplayFast.packedGroup 6 0x2b2105c46708b503a62338436805f00bc07440b5805e02d2104c02f07f106d61048253041506ce0da825d03650fd61fa8762896b02f4384449f83f2106224ec7a10f4613443cd447783f23612226c597032d11262a68278888f0dcc6d744458656369a220c1a1006510fe3888755017620021c7c38f019910e6360872f017e1caa20ec3510c8110366d482b105b236bc1474403869a3704147440183fa054a1fac80d01761c7a1f8c1f90bb50fb61bd831a84c70c9c13c404b8096098a1f3cd8103290cee1a88438866305b46b74321871a0aea04fc7450e72027c35242fb89a21d3a159c1c30c350ab6292815284d7124c27e4267833e00ca131c4f70939096e2f78598840f069408e41dd82ae37ba0b8c4290b920ab2017c02f0a3e1464135825b02e637540b841d59076134c405417982f20cea0e3c423029d06b61768820831f111c0a9415f857e09da0a1c3270c81049e193831682470b0c31340eb8842039e1618578816f07bc2d240919bf609e2047cd7b0b01020e0fc8d8280eb0de418e407386f210e2033c4bd09ee013624f804b8a7e364a019cd8b032900be017804b1bba1fdc28d851f08660b3c033802f031e0afc6ee803308e201cc0268579129101ce210855d132d0136033802f02d2146c28f8433059e01cc4ae40338a36147c2198075059e0134033802f031e0afc28e826704b6072401984450892020c047896f1292263c0e084bd0fe9023e033851b0a3e10cc15f802f009a0b3c03a8033031e11242bc40738a36147c2198067005e063c0d6403384ce096c0e4818f011e0244019844100e6020e2bc899480e712f41fd8d930bf6171c29f85f1093a0d341468291081a049c1568948809b012c0338073016e11ac0268083130d02de20e80738a36147c219804b130a0b3c4c98067005e063c15f80e6809b11b4235898909ee261a017c04b0a36147c219851d0a320fc41f6804d005e1f34039812308e611ac05b851907da0f9c167807507261f1470180750a3a14643e6808f04d6099c07541238a3a146402687cd011e012c13582670246261c03a80eb1349048e28e8519009a1f34047804b04d6099c0418075012203ae20083ff0ee21e0c3d540b7930a0d042a44083928a099c12d81c90bbe25b2039c04d0096099c12d8471010607244a2896d0bbe261a026c04b00ce147c28e851b07e20fb4133825b00e611b423a84710392020c4a2896d130e0d044c281c1009a1e5423d87968107146c28f843300ea0b3c238847508da019c15f84350106264c21081d512c9020e133825b039202dc4a9894d0106252205bc1550a3a02dc4b78995131e070425e8794816f0fc41f3842101d60d6405b40eb9ac6259a041c421097a209c2bc407384ce096c0e3804b00ce146c28f84330a3a14641f683e7010611cc23584b901d6050c26181230f921f1c26880730f8225b416783928247130c1a6851f0a3a146c22181230f961ec414384170f520ffc4a68905037e25ca091c4430a3a0fb41f384d102461f0c3d782b30725050e4bb890d037e2542091c4d108f601cc4b883171b52050a039c4d100e6240c0df894a81d7147c28e851b0f2a1e4c3cb84430f1a0a1c20b878b07fe269c4cc89a312e6134403940838a3e147428d83f107ce11dc3ca8797010613dc05b8359064211bc415804c81070bec4a9404d8fd211143c7404b809609c428f851b086a10cc28e85190a1e0fc41f6826304b6013415582d103ba10fc09184cf08ea0d0407582b305da13846e182010172003c041815f0f761ed43db87b90dda1ecc33d83a109820ef42de838082bf057c4ce832911c9057e193832d11b903ae091847503ba0134025806701d6137c15e40eb87da09c41f88341066203ac1c8820702be1e62103c207064e257c4b881f7124d0cc628f85190f761ed422187ac840f25944bb81f7125d048e21f851b0a3e10d4091820682bf147c28c815f0f45081e131825b087e080c0ee851b0a3e10cc02682711bba0fd41f885b5040e1134198420789f20a341458403096a0acc4a689a712e624140df820689f30fd41f8844d800a0aa221fc51b0a3e10cc02682d1087e10d20eec51b0a3e10cc02682d1086a09ac131816100ce147c28d8435086607741768061000a15ca21fc26b04c605820eec26b04ce098c12d88a5106224fa026c2710a36147c21983f507da0b5c026843482bf110c3ce40e7884215e2025c2710a3e146c21a84331bba0fd41f883ed07ce098c12d846d08de11ac0ee82d70726012c0af8203087e039c1ac8101051e017417b443f84ce098c70041dd8a36147c235846d00ce10d40aa8ddd08ee098c12d82030a3e146c37c803303ba1e243c98797087e134c136870b12d50776019851f0a7a1f9c176844c828710fc1fd40679bba146c28f8433086a019c4c88db91302050c4a7897502aa0afc133825b0a4226ac0e481dd133611d44d68961092307e42138d9683bb260428e851b03ba0c9419383291352238424881ab033613e20eec315130209ec0ee85b3135a176423687ea8a4311cc238846b133626b44d4832703b913e6312893883bb09ec2db85b30b2e17640cc81dd0635050e6ee852080e7134c6d6406780e6377445c851b0a3e10cc21a8dc307ea0aac1f382f707da09ac133828b0286208c44682d7054221ac0a384f90a7a019c33a48238a3e)))) (q (q (ReplayFast.packedGroup 6 0xa0e42484a5123e07e421e810f020a044408987310d561bac1df805907421e64227834283e7043c08880cf021e044c25884b3123e07e4474809f0f6e015c44d40fd887a0a0c0878111019e24b442483f304ca128c07e84cd03d7119c22c40fd82fa043c08281130bb607cc0f584d50d7a1da442183bf00ae127407e45db82fa043c08281130e9e1adc40c8817077e015c11980fd09ca12760ef86828507043c08880cf125a0fcc13284f509ae0ef4268849d0e9a08d402b80fd0ac21954280849309920a0a20cc0fb021e0444067893307d209841f782590a16037c27984188947127426a87ce8833043c08880cf1256247c0fc849d02d22462141c10f0222033c4958849020a044c40687090d6a20541d084bd06d224a41808467102103ee0878111019e24cc0878111019e247c0fc81630831037e049810f0222033c4998427022611e404a846b123e24c40fc87470d66203c06f8237078a13dc404892b0612038c22c860d02c6157c07d809b0bb5038e0c3846081bf044438180df0f0210b4217880d10020eac10f804101c5037e0888703021e033c06f821b007e10ac40683ab01c713bc14180e286871e743cf83690603061c184860085a30da437441ab89ee128a070c2d1057502560878111019e24cc04a809281bf055408a811100a22204021803f0df902560878111019e0994130826904b211ac237891f04de07e41bc8923012a0aec12c826104ca09a413783f302220fbc16882cf110224840ab803f122a003c1a188c706521c0204ac10f0222033c49884271026070c4744093821e044406789330d320254049891f022a109c0878111022607e4337865d0cca1a4433e83bf074208dc03e821701c2026c2fc409384c20fbc0878111019e24cc08a86990d1e13cc04a8849020a09a40898093123e07e433786770cba199434383bf086210b41d0836300fe1a1434688c7060206ac2d281611b9200f406f4699821e04440678933022a1a2c34ac1f9123d02560aa810f0222033c4998265022a09841f7826904b21a3c2798095122a055c440805105a21a64491409584c20fbc0878111019e24cc08a868f09e6055400588810f761a14022809509ae1992342c68509ae1a523ddc10f0222033c00788c7022a1a3c132826104d209643dd8923059e2484242846f123e09bc0fc83290d0d1eee0878111019e0994130826904b21a661bc846f04dd1a3e34784d509a21a42347c68f09ae1a623dbc115021e1eda3dcc37904dd160e2c182ae897f12fc2fa476586f235da17dc2fb09aa134c3b242fb85f61d1a3dac163022a043c16c80630f691ede0b1805c8f6b016c44d47ab819214bc3d547af821e0a1c175873d07fe263238fc71f0612061c2d4825101b203740c087f9024a03bc056471f830e1c7a3d6c18706d2077c10f87ad0e3f03e407b80f304a206043fc871e8f5b087c1d58309030e0da40ef85a907ca03d4078852f024a035401a422f821e1d1c0888237045e031c25687da8f531fe40c083670f5917261f9810f03b6075c3948737091a0882255c3f304ca043c32b864f09fa124c264847909121eba19fc3f307d2099412c84ab067e1322291c10f02220894115873b09f712b406344eb83b6060c01582510b9206043d440a9821e044405d84ad018e0454339830904220fcc1328105011a132c291878d0ec613841fe8479136213ac325864d06ca17cc27d80a8895b0fcc1f48259095a0cfc29147b387d209643d8c50d08e2142a3d7c4eb0ec51eb601683070f5702c43d4c0d500e1172601581830b9202c23d1c48d0e2d1e860878111018202fc26a86da8f2f0454087866f030e1d223cac10f02221d2c05e8706896b043c08884b48f270454087866f06120bf43a4844f0e811e3e087811102261a7c05e86a48e3f049406a80ac8e3b0454082811102261c0c38f871d0cd21a8c38d81ed03ea144c0ef81870612178430c84608ec31c7405d87608f1b02ec1d587628d4f043c08881130d4e02ec351478b8136074c34180fe8f13043c08884d709a60fd23c1c10f0222134425ac4b50e991a5e0b4869686e30dc4104454d85160a3c086c291069a1532084c1570235011e084810d008d0cfe236850883cb079424684cc867b0cf419f82088ee30b3c15d430d851a0c34147472f8b7a0df4442430b85760c2c15e472b861e11a21e8c3d10a111c9619386448e17108c1fd46f986520c6a1e4c25d07920aea376c29f0835140e28184568cf706fc44c4127864e1524093467586a236722efc115021e0bb402f45558bfa10a46e840e181c203ec2af85548b93151c6ff42538482090c12980e48a8304540898131005600ec428444980fe01f422440278a820d3c042802704f116f61be831c8b6b0a9c14540a9830e0c2405441e183be0da40578d8700dd06260f08189028d15ce1be831a86e30dc41b5828c8abb0c9c2a6c3190a9336c413c453d85da0ae2296c28b051e143e1e3850e8a430b0c13b451f86f21c9228ec3790635146e149827686270c4c2344519879e1fea287c36d0169078e25481e284730b3414e8208820708e40814343801e0d0a27cc2030195130e1f983ef000e000c1a1418d861e114c0c6846889830f2c1044083884e020a25cc38b0575116e25485228443079c11043f9875607bc6e4858509da038c0fe815a84bb0b3c15c42538a5a) (q (ReplayFast.packedGroup 6 0x5fc23c80d702261acc087874701260fcc132826107de11f423d836903be1f5440380f900f606dc1a5811704e2376207cc3ab0a2617a407c810a81cb11e406b81150d16044c359810f0e8e024c1f9826504c2036c08685130756013c1258183030e1dec40485e7085e033c400847d06d20c0c02087d5024206dc03d80e50216156407985470159013e06d810d07560454345810f0e8e0fa41fb8125101210bc40083030082013c29585cd00da0b14029805700b20aac3cd880308a60bda027c1150d16036c0868125101210bc400804101ae044c359826504c2156c0278e0700f606c43ea41258756144c06b81150d16044c359810f0e8e024c1f98265020a04443d68309019e133411783fd0116185c30c83650302178414181d30ef6029411084ad0ffe031c1b383c50bd5036e06b81150d16044c359842d0862202440080410752036c2ad80e500f6049403e87d4824b099413081b081b704543458309030e0fa41fb852b0b9a0d9409282c508c2014c16e82ab087a0bdc40140d78126091c124821b01b6085c06b821f0f021f54406842d1012101c08a868b0612044c35983f300e236540c0836306d2185c40380cf08ca0ff40f24407822a1a2c08980250d650fd62778303016d034e0c3830901a50d0e08881150cd21c0c049817f030e1b9421681ea865f10ac3c142ef861217fc04542c1860601042d285cb058901a60878111012611b415881f3017a03f406383bd0a22045433783a10f1e11e408281130912122c04b87430e6a0d8c03f81d700d107ce04982b10f1e11b423c8115021e041408881130cca1b2407e83bf018e14440f984890916025c38086f107360d8c0eb808100d3239c1bf837d11b20cbc07085e31bb621e406485a500d202c20f9c10f02221b2411b83bf022a19943c783f304ca044c25a8783073e139c321864b0ca20d9427e84ff092610f426583fd01161c14208840f03e61b7a158c46d08f2024c1f98265022a043c0888113017e0304331869b01fa031c26b83bd04560ac436d821309d2190c325865106ca13f427f8493087a132c1fe808b0dae104420781f30d7d0ac6087811302221a6c244848b012e1b44362808111cd069e0878111012611b407e80c70daa08a43538479020a07b43c481fb0912122c38b86f303ae02046f08dd7034d07ae08781110e3602ec3af4031821e044404983e904b2142406383f304ca132c35381150226119c208840f00760ac40f5802b00621a4a158c10f02221b8405d872884df11ac13742838056076c03880db0bc109be1f982650996045434581130d66119c208840f0ef607ce01d802b03d721cc43884f710d103f61f4825901f9033e04980cf10150436049810f02220fd207dc3f304ca09841f7807b00fe01f40d883450fa5033e08781110ec10296049810f02221f6c39c80bd0de9024e0498471012611d413283f3012611b4264810f0222033c49880a5110224740708923085224b4130826904b209bc08688e906a207cc07d892103d6190207dc10f0222033c04980a511020384491846d125a21241f983ef022609c407d8341104a1ae44178759100a20b438a82c106d208442fa41f384b209840878111019e0994134826f11d224c41a8809308da0294440892d057e0b5449080fb0c0904360878111019e029444080e107e60d3412c8261021e0444067826504d209bc049846d014a220449683ef12460034490834101f6043415f8604821b043c08880cf012611b449680a51102003449080fb022a014408681f3050624a4000829310b50a0e13283f308da13241f48259082e119c216850d09c107ce0878111019e024c236892d01f609941f984c912620294424881b0e1a1ff43a8881f103a0b0410884be83d70cac00888c683ab13842388518814b043c08880cf014a24720bcc4550f650296052810f0222033c049846d125a05e43b8892082f303ec15d82bf04f60d3c385892b05d60af207dc26504c209a412c832708ea09ba06fc423105102960878111019e248c48e8429014a15e40878111019e248c48e8429123200f4049846d125a037c0aa8157122a03ec49485fb0be205e4238893082f3045408984bd02f2117c2038409052204c409d803b10b505e61fb83ef086e004c16b40fb85b209a412c80fb02e6119c22b84dd086903ee16c8115021e018c105889b05ba24aa06fc10f0222033c16c84291aca04540878647029e226c0b18062814b043c08880cf12460b0c4908919000e006442d4093821e044406780931239025620f817881270fa412c809301fa037a049c10f0222033c07d8095083224cc1f983e904ca09841f7825909e624b404989310a1213240f58929097a075441e40938832124c0878111019e24b413083ef09e6025449980fb087a21241f98265014a07cc049845902fa119c2668695021e041408987470d662034407880b046e0f14272850103be32920f9c10f0222033c213811509ea247c0fc874709b61a2c02b863f0f6a226c2e3880305de0ac449140a5821e044406786950f35025613083ef012a13cc052409587d2096404a80fd88d61422052c10f0222033c49983e9022a096407e80930a12247c0fc866f096212cc3448681014a23a207ec41901f6043c08880cf12660fa4132811504c209a412c80fd0a1207cc141889b00c60bbc49184730f71) (ReplayFast.packedGroup 6 0x17cc24983630f461322035c11100621c0c08786d50452044c35181150cd2024c1f9810507c20f6c181830905fa10fc0f58713085e10ac086821d009e13b432785e103b6074c0ef86e10dee033c20881e2809f024c1f4810f0222096426784d30093031c227850a8063024c08a810f009e1a9c05d8673009202a4018824303ea148c0678369015a04343c680770c92192c2a3852b016e02c405780d5003601aa05bc093009e02ec08781150ce61a9c02480a90062090c0fa80ad0f1a043403b864d0f521d4c3258365044e1ccc112873b004600ac394818907fa104c04581ea815b024c02786a70176012405480310a46033c1b4810f022208ac06382270e66089439d81f1022a19cc10883e9020a0fdc05681eb061202dc21c84310eaa01041d480d90c2e06042e785f300da0b1416d805305561d5c22a82f681b304540878673061209a412c80e301af10f40b940b7861200fc0ad85890b0a0604307807108ca008c01583fd03121ca2056c10f022a19cc088842b085a1d540288041111102a608a810f0126013c05d86730222145c28981eb0ec610ac216875500a201044234049822a043c049804f017619cc1f4825902fa061c39981eb016e04540878093009e02ec339818703d604440bf8439085a043427082fb12d207dc4bd4031821e024c02780bb04221a9c082811104c20fbc01883d507b20d7c1b1836906ce1d743ad80cf0ea60cfc2e480c70bc212ac2678789091213ca018c10f0126013c05d86a7022201240e981df03ae1cec0678737095a031c03f810d0f1a13843c480770c9a190c32880ad07821d742578031015207aa056c115021e024c02780bb0ce604142f9830909fa07ac249803080ff0fcc13083ef011a122c23884f2809304540878093009e02ec33982110d4e0fcc082811107ee041c2f08de104a2161c2e683650c9e37243fc87a90ea601fc27580ad009216a43c683a901b20e9421f80b10eb610ac011827d03d60aa41fe80d28093024c02780bb021e1ca43a981150ce608441fb826907a6035c23081eb082611a4024810d09da0bec2278451030a1d5a024c115021e024c02780bb0ce608443538111085a10ac21c8755007e05740248449058d035e0878093009e02ec1f4811104b210f416f8757050e1d741e087b1018d02b6082804f0422378403f85e10c9e041c1b2852b022a043c04980bb0ce60fa4088825901ba01b41e9803f008210e421f8431085e04340f584ed01c6133c17d843d0a1501fe08a810f0126013c05d8673042204441818309087e07ac215842f021a10e401f83f8809f024c1328115021e0414088825902261d1c359868b01ae02b403f80e5019e14541b4804f08da03f40638237078a1c7c40480ed07fa03e4401818d0f3611ac0be80570f16072405240f9820a024c0878747022a1a2c08986b301ca033c28a836900fe035c088804f08da03f406382370e3e20241e280ad05fa016406e817f0f0210b408683ab0be6193427740dd820e16a429580dd00d9013e08986b301ca033c1b4851500fe035c08a868b021e1d1c0498105022209841f7804f10121eb438f880d046e13cc06dc4dd018d013e087874701260fa40888259009e08dc11980c70f3602de22887b0809f044c35980e5019e0da428a807f015a035c08a868b020a04441fb826901da0ff423480b70bc2013c3278781007e223c028842b021a0eac27740b782261acc07280cf06d2145405680d7022a1a2c087874701260414088817f02fa1e043cd80db085e11440868801018e0eac2778303078a02da076c5150672131c4068635085a17840bf878081cb01fc05680d7022a1a2c08986b301260fcc1328105045e039442684cd07fa034c40485e7081e1dec01d802b10d90396049822f00fe02b406b81150d16044c359810f0e8e0414088846d01fa031c28880e51012061c38f85e107b20d8c327880709de122440640e5821e0444049846d01fa09bc063407f815a035c08a868b02261acc087874701260414088824d03a6077c0eb80a5019e1f5425680c7078a0394245848d021a201c1d5836300fe13bc17c864d007e01042f98781087e0c24217880881cb044c35981df019e074c05283f308b502b608986b307e611e405681d303be029422d80ce815b09841f7847901f2203427981130d660fcc056807b00fe201c23a8344815b045434580e50f0205fc06b81130d66024c08280ad07be0f641b48049019e0a041178250815b09841f7847901f2203427981150d1603943c081130d66024c1f9810f022203b43ff80ad07520e9421f880704fa11d41a040ad822a1a2c08986b301ca1e0407687ff007e05fc23c80d7021e1d1c04983f3020a01243f28559050200ac2a3877b015a088407880cf0a2a094207cc1150d1603943c0803f02fe044c359810f0e8e024c1d5810b019e0da40ef80f900f617a4078825281f3042c067847b100e11f43ea81130d66077c07c81150d1603943c0803f02fe11e406b809307e6099413083ef036e0d2c08b827d02ba1ffc3d48588821711e408a868b01ca1e040bf81251012144c06b81130d66024c1f98265020a133411785e7081e1dec3ff81db0f52094207cc479022a1a2c072878102fe0494404803f02261acc1f982650222200402880f9019e13342f3840f0a821dea07cc1150d160c0c0728781007e))) (q (ReplayFast.packedGroup 6 0xfcc1328115021e04140888113007602f41d080bf0cde1a943a5805700d2088426685e70e7a0ff402787490f2e0d9c28b808b0c2e1ea42f981d3077a13ec052406980ae00c4049803b017a043c05f874b074204441fb826908f211b407e8069018e12d41de8783043e13bc321865100d609143cb84ff082210f4234406b88f200ec0498031017e02f4087874b00d212d410f83a109de192c1b286430ca2044423680fd018e1e0c1de8057022a19bc1f9826500d6090c27e849309960ff4208804f08ca1d22035c4790076024c01880bf017a043c3a58069096a087c1d084ef0c9e1934088846d01fa031c2888057020a17840358231014901ae08781130d4a045433783f30f521cf420a81e280af00c4049803b017a043c05f874b02261a9408a866f07420444393802b00ae11e423680fd00d2031c25a8783043e13bc43986490a8e05143a1846f0985015e0498031007602fc089810f017a1a9408a866f0056060c3a583f304ca044426484cd009e015c038803f008210e439f8431096a129425484a708e20bec04f891080af043c08a866f04ca0fcc266804f07fa044c352802b0306076c1f785390302151c2dd8617028a11943a18749081e1cf41b38299060a02c2027c309060e1d24207873c807700c404983f304ca0454088805703e61334027806b0f1e199401d807f06120c1c382840f0df501fe08a81110cca1b7c015818300fe01ba01dc1150222199436f802b0306076c08786c904ca0fcc26683fd020a098407780f500761c1428b808b01a6185c30c87f9011202ac0a0807b022e068c0db86f080770454089840f0076216203fc1150222199436f802b0306076c08786c9077e09941f984cd07fa04141f781130a72060429785470b76185c2328705081e00ec37d884506ce0a641f280b104e20e6c03d834b0e0101ae13283f3006207cc26683fd01260454087811104c2044c06086630d361afc0ed8183005601fc36b840f08ce00ec365886910da0d9c183806b0aee050409f8117011a01bc29c8547016201ec0d281b70d890236087811104d20964029816f02ee1b0a035c111022a043c331830702261a6c1b3806a80ff043c0898111012600c4060869b022a198c015818303b60c2404586170c320604044806f003a04fa027c0930062015c13283f303e613341fe804f044201fc08a810f02221e3c33286c90e0a1bec0c38309011600b430b818100aa01ba03fc26507e600c40f984cd07fa024c08a810f0222044c06086630d361b5c365830901160d9c016861700d7167414b4057821e04443ca80c10db1013e01883f304ca0444027870703e6179a027c03101260fcc132810f0222030436c82b10bcd00c604983f304ca045408880310e0619a402b8183030e1b840f5804f019e179c208846b0995013e01880570126044438181150cd2061c0f5806b03061b84125810f0daa044c351825906d2013c057809b0b561bda027c03100ae0d0c0868111022a19a40bf86e501261c0c0c381eb085e1c441d383030492093c08786d5020a15142a381ef0b4e13b41e1804f0e2501b607780f70fda02ba035c111022a19a40c186e102261a8c1328269004600b43878413028d01661b481df0b45015e0888115006219a408786d500aa015c035811100621c0c049810f0daa08a408986a3022a19a4082826107de016426781ed09e603f40638511078a069c06781df0b3e041c2af852b01fe005c0374059822200c408986a3022a19a4012805700d604440188703021e1b5411481150cd20fcc132810500de060402c807f019e1324036808d08da1bcc427820d04a101fe0888115006219a4035810f0daa044c351826504b2078404d81cb0ded01660888115006219a4035806f0a6a19440c08703021e1b5411481130d46024c2498059019e078404d809d01e61bdc38c84fd096e031a02cc057022200c4381810f0daa08a4082806d00fe0944106805880ff0444049810f0a22036c427406d8226044401886a303ae016603f86f280af01ac08880310e06024c08786d50452045433480a907a602b402b80c700b202dc037853500da194413540b7822604443518115004a19a2036c0a9015a04440188703021a084c289810f0daa08a408986a307e609940828537030207bc12884e903be11e426480ce80b3015c270810f0222024c05480ad00621b54077891080af044408780310daa045433480590e2601b402b81790ddd01b6018811100b21c4c08680a9021e0f4c38182130a2601ac36a822902261a8c08a8669020a1e2c37b84ad019e077c08382510a56158403780ff005a027438782870e3101660888031021a02a41d18717021e024c1d3843f07a61c0c109851300d61b5411481130d460454334810500b21e2c37b84ad019e077c083852b0ba601bc036802d007a1c3c18882ab05c102b6086810f022200c4381809307d2096426781fd09a6138c063850908d6258a054c11100621c0c08682130a2601ac08786d50452044c35181150cd2024c08280a909a6031c027871300b20f0c3c582d10dee12b4067404f899e0fa412c810f0222024c08680310e06134c06385090a1610f402784a50e3902a608880310e06084c289806b021e1b5411481130d46024c1f98265020a13b4321864d0c9e19442f081d303be075c37b80cf0de612b406383c509fa) (q (ReplayFast.packedGroup 6 0x1b5a027c10f022209841f7839f07361b6c36884dd090a13ca024c26904b2035c2304037821e04440498035018e00ec0188025017e044c060869b06d20454331851507d2096401b8619009210e4107817f00aa0f6c1cf839d0db61b3421586d7009e118202ac64f021e041408883e509da00b436d4049822204540878663020a01241f2830306121b3421786d68093043c0888054806f00ec0498031004a02fc08781130222030434d81df022a198c28a8105009210e401b8055873e0e7436d84310d9900de0498111021e00c401280c1020a00ec28a80bf022a198c089869b03be012421c8035018e0da41f48259006e1b6c21686d70602013e21e84dd0a150126107817f0bc100de01d80930062009405f810f02260444060869b03be0da408a86630a2a041410984ed0bc219340c3817f0be61b5c21c8303085e1b3201ac03b012600c401280bf021e044c08880c10d36077c1b481150cc6145408284d7077a08ac01a86db073e084c276864d0c9e17cc2f08303061205fc36686d7085e10e201ac025045600c41de84d70076024c05f810f02260444060869b03be04543318515020a00d41ce86cd085610c436b8439030e083c06985e107fe195c36584ff09fa110c24a86cf050e1b4a01ac0930062009405f80c1005a08ac1de84d70076043c08981110d360da428a8265020a0964298865109fa124c24b81cb0d8d00b60888115021e198c18183090d9a10ac36b40258062043c0888093005a11b401a80bd01fa031c1de81150cde0e8401d878f06d21454082802505820dfc1bd846f133d00960188093006a02f40878111005a11b407e80c7077a045433783a100761e3c0ef83690a2a1cfc0128049085e10e410d803f0fca01f439a8037090e1d0a024c10f022a19bc08287490f2e0c2402d4025821e0454012866e806b024c018878f022a04443328025021e0444049802d08da03f406380310d920efc08a866508f200ec3c781df06d21454082803500921c14027824902fe1b8c217842d0dfa0fd425a404f822204143c781150cca043c36483bf00921c1411b80570606013c19786fc8093061c1848056806b043c08886c9012600b423680fd018e08dc01881150cca1e3c01d8515020a0e7c1ce839b00ee12d437e87010e0a10c424781870dc61bc410a809900b100b60188093006a02f43c7806b012600c40248035017a04441ce86fd07361c0408a8665005a1c1401d878f00aa01a2035c111022a00943324069822a04443328309030e077c1b483f307de01bc29c81810a8e185c058808b00f60ffc1a5827d0df5012608a81110062024c01a80bd0cca00b43828309030e0efc01d878f03be0da428a810507ca14bc012806d00dd00b608a81110062024c01a80bd0cca0efc01d878f03be0da428a83e9021e041412c807700921b7c03483e50bd617cc29780c90b9a193401686e302fe01c437e842b00d612d410e84cf09a216a406382330a161144375402d80ee045408886650f1e077c1b4826504c209a421684b507c61bc409081b700f602c4011802d0292104c37d4071822a044433283f307ee05fc0218071058e008c01682710df6104c154406b80ee0444217842b043a13b425a40698062024c01a80bd0222012436f81150cca00ec3c781df0a2a043c18182fd060e1bf437f86fb085e104c371806b02fe031c11b808d009d01260498031017a01dc08a81110cca0efc01d878f03be0da428a83e9021e041412c806906060bf437e86ff085612d403f84cf09a2012203fc0bd0222045433281050f1e0efc03b806906061bf421584b5085e08740158183009e13b407886490a8e02ba03bc111073e0e7425a842b0df901a6015818300af01b41f2852f00dd013e08a81110cca04141ed83030dfa10bc215821d096a178432784ec806b00ec04980310f1e077c1b483f3022a043c08883ef0cde1b241d080570e4e00ac02780c7006a023418183090e7e1d24217842b0872138410d803f112600dc3f282d5052a1d0a027c10f00ae1c9c01d803101260fa412c804f0f261ec2027c78f021e0454337802b0306044436483a103be0da428a810504c20fbc3d5864f07ca0ddc0274057821e0454337809302220fdc13480570f2e05fc0be84390e6210bc39f8303006a01a4228846880af00c408781110d920e8408a866f0076024c3c781df06d214540828057018e0ef4044873d00fe023401a830306120bf439f87490e8210bc215818d087212d4398821b09da08d43ee4035812600c40878111018e02341de86c9074200ec3c783690a2a0fcc1f48265020a09841f78259022617cc3268077096a13cc238847501f600d40e58359013d023613083ef099e13cc3c1407f821e0454337810507fa104c03f4089805a0c1c02dc7ab07c9015e018810f02221b241d081150cde00ec049878f06d21454082805700b60ff4034807f85de1d22034c3e904b2119c3d8405b821e0454337810507ee09a4034874908d201ac21e879308a21d0429887310ba2016c171406987d2041412c8301087a1ec202bc10f012600c401d83e904b20dd41dd83b90e821d1402b806b0e921ebc034406b87ee09a4227846880af043c1dc874507ae0fa412c83fd00ae11943a4846700d312c42864057821e0ddc08886c9074209841f7860f03de013e03b84b509ba13ca01dc0310126) (ReplayFast.packedGroup 6 0x6fc0c0423185d6359c02d418583f615cc0c185dd0b2e06640df824882ff0c9c1b040f981f205fc6aa801b1682005c17685b514f505fe07c818504620c9c235817e846307ec2b985dd0b2e06640df8183164a0bb42da8230830707ec1be818281f303e415d80b9062a038c00d801f1655038e17680e3049d0d8600f8cf681f303e40fd841f06c20d941a6846b064e022c15b4365883e149a171c2ed16550b16176828a81f30d9407c82e304da036416242e388460b8a1b4cc89003a2c5a1b3c01b165d0d9618c8da907f6107c15d83191b520fec20f870b1976007430282bf0a7a2cba1b1c4f108750d7e2338416860b0684182404b864e012a0ffc59b03fd0d260df80828687070c1a143479b020ac21a2c1c30ce90d0e1a881aa8683005c51740b1884a02c2177c42105dd0cfe1e6850686770a045f1841f17d10ce600e8b2c865f00644eb431188521084680430b885210945f4430988ce106a183c42504d90c161968644860707dc211876e860310842148d1885fb007458842fb884a01ca0f7c42303dd0bde00c89e4820b006c59540a1814204120d5c41f03550af619482b9057a0afc1b982f685130a9414442f988461a5a17bcdb30df10ab62cb82ac85df0dec19d421983f20de410c42e3803e0b8665d841f19690916122841f149d0b7e212842919750b760df82db833a06542cb81e485ab109c2118d5685a30b1c68784251a390b1e21384291aa103be07780c4858b007c65d42c19a2e107c68942bb803e339215bc01714710ace2cb817c8563066405080c4855b0c9c0be42a98b8e103214cc2c302ae1552072c32701c90a5e22584da852b04ac0ca407386f2100c0394293889a0792141c42506f236f2102c0151479050619385490281016612c83ef04c2081402c42818846109c60c427d83f22f12137c4230852302210bc1c3042d02fe05f810a84d70bb46b3426783fa14ea129c447056d09460e18266849f0bb41474097812e2312126c01b1651092e00d8bd28357364c29f81aa8493005c4e9418d864e0632123c0170036274a122cbe3002e2922121c015140103761a880dd0f7d090600b8a6c847f321c2358c8484770ca42a6423983ca165c31e4237803a2cea11ac019148908ce1a685ac8463005c51b422f85ea16d2115c01f19c508a600c8a04844f0bb42da4225802e284a110c017003e28ca10fc01f1809087600f8cb48437007c6784217975e06fc6204213803e32e20afc29102bd08462b681e4841b35a40b68d6d080107d6214863883e700745e241f18bba16dc02541ef83ee360c0f6c26d025a0ab20f5c01d15e90796194817c83c7007457841e1865a2dea0efc2f305ce08220edc0f307f503861c880e083af006c58541d596320bd465a41d385ea15320e4c37b084207220e5c2770c5a15e20e4c1c91b5218446ba41c988420fea0dbc3910575069e00f8caa834707e40cc418f854e18da0c6c351038618242ab41899b5218a20c3c1f71abd061600f8cde82ef007c0bb418381de221418d409d8bbe02720c0c01b164d05fe00f8cee82fb17742db80e481630ca40588146809709ec025831a82f3007c65740b1852202c20bbc01b163d05be00f8cdc82bb070c0d5409d8a7a0bb404e415b86560c6a090c12104d9034e21480d2829307dc08085931b11051e1948090828b007c6704141864e0fb205dc32d017504fe09c8108824b0ca40924127833a2a5a092c32716fd033e0d080ce824315b4085410d87220af2085c19d0239041e0d08daa820b07ec397410183ee054207fc0a11b3903f6194819d0c4103ee319820681f30df420f8da681ef08ec08040f58ad603ce1a785c70c7609da078c11f0ad603b61a78da901cb1ddc13c40e3857a0ae41e383af072d00b66fd802c81bb366c18c40db884609b206cc1f70b2e029c0cc40d7897a0aca069c1f71b19033e0fb819681930af418584c0818f0d4c151828c8183047405fc3e70ad102f606583988177363c6b885ef023a09e42028482816f10a403b40ad815a2c92058c093051902b600f8b008157067c59a40a98ad60472052c19f0f09027e148812680ef0fec1a7809300ed027629682bc8137007c57c4093869a1902046c01f15f501ee03d83fa81130224587408b854e0a32044c01f15e901fe593801f160501ee1a780778fc609e2038c01f176101be58f806d803e2bf2035c34907d60d1a034c379084a369a02dc1fb06fa367202cc3970049015e00f8afe80ab0bac145828f0572143c15e404f9b4e16e4025c373057e0aea024c41f009500ee213818e806f0a6c11c4035859e0f22018c23f07a100b61498278804b0fa4087811104b2024c0188025017e030401a80c7007600b41e983d707761b3c01b86db042613b432583650f62044408a810f0cc610f422780e30dad00de0878111012600d406384dd04c20fbc01b403b84c20fbc26787a1006f03f4279402d821e04440498035018e00ec0188025017e044c060869b06d20454331851507d2041412c80370482089c361804f005a1b6c276864d0be60c2417e86d70d9e11440ea850a805b00ec28a80930062009405f80c1021e044c088869b06d200dc1208035018e089c361804f00aa162c0f88245022a198c082826904b200b42f5836500921b3402b8439085a1b5c06b830080af010c0ad4049805a043c088842b0092))))) (q (q (q (ReplayFast.packedGroup 6 0xac00d802500c606dc03e85df113501f60128063097201f42ef88b080fb018c015805b0335018e03e802f022a04440288063005501f605082c300f90286015802f007e026404bc0a1012d00fe08881130d42045408986a9007e197a050c115021e044405086cd007e19c2050c115021e044402280430cc5025e08a810f02221cb436080410cd902060ab8255021101f6015801f128d018e00f888680bb10942c640598056006c015801f0bbe227a012c3f304ca044413083ef04d20964101805903d200940d8834b02e6017403e806312d22474467896303f6025a031c1110226018c050892d11c60354380869f01021bc2050c06301420b8c46340a182220bbc473809781aa0cb4380407d8222260c4ab892111aa068403180d50de101760b982b103d2177c130802b04b2080c08a811104ea01440008155002e092442f885b03f2025a012c26104b2080c0878111019607a402c826104b2080c0508009111e224c4448881084e07e4012807d02a6058c02e85951b12003c44140a1814207a2077c15702910286158802b04c2096410180a10056018c00f8919003603bc177c02b004a0dcc089809705de154406180c50132011435842ef884e0fea0f4c26104b2080c015831f03d20ac2171c32d03421f4a02cc46f00b10aee00d88aa84eb00ac00d887481df177c460405d86e600ac08a810f0aa203bc02e887480fb00ac012837300f9025e015802506e6025a0f4c01b0337177c45340a18036177c4514097814201f62c0857f0aa20d1a031c1f703f224ca015c07d05de018c015846d1215018e1558173056100ae031887d08f200ac132826100120d72031c2bb11fe025c17188990056066c47b8063001e23aa031c429022a043c0ab811f0ad6159c2e38d6d02a2053c0f48163004a09d403142bb85c6177c44c409788f209840158265036100ae015807d85c62262015c2bb00fa00ac47e8115021e017c16c809705860bbe2ef88fe812f09ec2d885c30bbe0bbc47f857d120d01f615d88fd0222044c192832d012d00ae43e8009118a002c47581a50bbe11e415d8009118a0fcc1f7834b11fa0cb403e81150222044c356802f00a2002c00082bf11d621640158620863f043c08880ca85e307740ab82548577001c15d88ee80fb045408881130cfe199c03e866085d7067c06040bd817a0aec00b88ee8577006405e4241826e0472100c1c10c7902fe0ce80be80b301640b9c10f0222098412c84f880b30fa402c414f8852053a017c20105c60bac15d8173005e055417788a3115e0bbc45888a70852227c007889505e20b6433d82410bf10bc6147834d0cf61abc31788c108da22ea177c115021e0bd402f4173822a043c134825902e6017445b42bb85c60aea175c10f0222098412c838f09f1080612c83e904c20fbc1008025073211d41ca42bb84d2096421e8173022a043c02e82ba82c3108c35d408f811e053a017c26904c200bc0b042b187d20fbc1cc82b085c7007400d88ee8577226400f889e856300941308259040509264398017122102f642e801f10b100be1f4810f022209841f78259005e092423a8203017909261f4810f02220fbc1ca839309be032a017c3f307d2043c13083f704b200940178200848307a42b1802484630f2c1ac422b858635ca111c5a50bca0e02110c8f5003e24f20f0c1e1185e30a41bc8c2683c332841bf837d193d075e0c68ccf19aa0cac5b3418d831a1dfc5b5418d865a0ca4674418385e214120bcc4370866088c0b7c3b509e505161d6836b078e08220a0c2c3055d043658c810180362f1207fc46708ad038e19381e081b30bb408640b38a260c7a050c4270165027e00f81d680b7036404f805b01c607ec0fb80a1003e32e465d8cb3031a03e62368cb68143038c0fb81fb003e11c465d405b813e02840b7801f19c60d440e1818d00b605142368ce4814311c415d801f014232ba071c37b01c603142a785910bae0664053860281c7028c07f40dd8846036c292810081b3027c06c801f013a03741a881c300b6006c5958b23031a11b459340dd813a093206cc471062a007c06c81050172038a06cc01f01720c5400d80dd0143028406c842704d90286050805a81bb038c58c409f81ba027c07c801b003e05040bc81f7195e0bbc0ea80170b6a28b20bcc01f00361efc1a2859706f632bc58f80db19be08bc110414188da007c1a881c30036016c17185b5030103e600f8cb901f2338c2148017031e28ea07cc01b002e2ca41138a3a81bb060c193809f028203e411580dd03ee05e207cc32701f20d4406e8605003607dc15f853d02fd03e6193801f197203e415f853d0499060e0c1801b002e007c51c8227164d060e00f818319c1027e235809e8283006c00f837b063605f42ea85530b2e35c4158827903ee0a4414581850c6d027e04f818302820a4400f801b051618dc2148185884207520c1c01f0036005c5938a390b6a0a9c17a8637084233ba0c0c0171479027e238809e82ff007c58c40f984f6181406c85b6813f027c07c82bb08d605fc18a80b901c6060c2ee818103ee0d9a0c1c2eb1ace0c620c0c597033206fc082409f81f20604235809f064e33840df805b069a022c120409f83f60df42b981830bba165c0cc81bf19c22c7c17a85ad05160d3404f418188d60bac2da83150172038c0c283270462) (ReplayFast.packedGroup 6 0x117c21b42e398920b8c62a42ad855a0a32145c2c301e5078615a828b03c10b8e0fc8d96855b0d3403a428b884a0de41fd85c70282364c2ec86f901320b642da801913c600244dc41e1856a0824136859718ba1e1400c819d1436000c5ad4191816e062418a82b503c230bc2128d9307f617642e386f902822d4c0048aae831306240c8415f8612057c074425d803e27f212cc2c30b71085e16c80e6838b007c54d800113f9062605b8189188630c461982170105062615a81c504120e1413685970312007c5d68653174508262128429189d07160c4846f18d6311c0418c52831307040e28ba282970a2c14640b7816e052c0c881891876308461a8c33041211b461f4209864e067c39280ed0c3d06260c48c5f184a04e462882e308da318a0c4c2b50412096409c846d03120704060819f04b9062662c8189174509662368c6d055a31540528c6c8413308c214846d04b1052e0c880b7041104be0a5812e8413082423a8c38841311b4104825d06be07040cf80c10272007c5d4435f803e2e8a12ec01f175908261c28c20816f0ad4236820904ba31946398327016e313212ec20908da0ad412e837118c6309461a8c6118a2070405280190b1e2854311808b054e0d34250835e86e30ad4236820904ba0dc2159c2b301490dc615a8381070610a41b88c3d186630fc0f4837501510dc66c985991b0235c41c78327014a098c62b829106e204c4184438f98de007400c8b0d045e28621c1cc3118960ab41c1437582620dd21c0cc21185630b46118429003a050c1198b0884bb108412e8c63184a30d46c98d81014a314212ec421071e09646c98d8104ba17ec2b78d931b0205a400f80df07022e8a1c7c42104b2364c6c0838f04bb30cc61f819f04ba194a1c7c4211b2636041c1cc4b014a311212cc337185908260c8846d056a0e0c23a8c3918ce006450b808b054e0964104438388420e0c23a8c39185231a406f8c5302ae07042208ab300122d5a1c2c01f17390e0e23a8c4687031e1408c879086ef056c61a437585220c221b8c26d0b7215b415f811b02aa03a2054c327033e03b4054418986a207140c4425d8286126412e42e5826e0482145c2e505150ad615a8c3686df05b46dd436d803e28321b5cc87033a2dc21b3c49f183d0c3e664801f17ed0b961a98058859b0f3c28342b5803e2e9a14ecdcd0a390a1e33c86dd069a0b6402e425d864e06c20c5c30f04b905260c5814884af1cac12e418b86660a7414241498492062c14d82e9029109561d783b3064501e603c835506a609541728287047a0a1203cc6e706aa0d4c12a80788317092403cc29b0569017e02f80790316095c3de4255859a095205fc139017d01f6020824900fa1dc20a4c1490085027e04f8af286cb00745cf436186b217ea14dc38705350d76165804286b3188c2f8861282cf33ec598816719790d5e14f8630862f0dec0f3831686970064528434799b20de46674341884e18720c4c6150312155a19ec427084a2b4a19bc06107f50846108810a81eb10a416180f50211013625e804c866b31dc196c019143d09fe13f8b1a848f2c6c00a8a2e8487090c00f82468487090c57b801913a1090e00e801b0485081e10386330e45092e1258b26863f007c6034313811a2c6a05fc1c1017d0bbe5e282eb802e28b2171c1c105d50b5e0ce84c502150b2600c8a628393072468442bb803e2f6a0adc01f174903ee07d815a8563007c5fd42af803e2faa14dc3830085035623680d484c3067c09e811c842f085c1304297884a1d920b0c0db0a4a058213fc01b178d09d60ab80de84d3007c5f142658382070c5e8408f8852023a130cb9f03822eba0ffc1ff0b3d0646620801f175d049e0c8846881ef0e1419b832281cb049c0d0819f151501861a78da901c9017e02f80f700c1038e00c8a2681ab038c06a8d1a84b72e1c5c683271705049e55d812715c909661b6836f06bd0956164804284930b94373406385d20b94031423d86aa0cd4021423184b61912104c28d04620a2a04cc4250131080e213847683d30c9c2ae819f04f205f42d985970bee065424c848283cf175c2e1862a804b0e34166827f051a0d4c01241df833e055c31241c7897a20ca081c157029d03460b481c6819b033408180d083970b0c0e541b184b6120a0cdc357181905ce22e828f09ea1dca0a9c23d0a11052619a8285050e0c8a0a2cda50dda079c3358678824b10a42dc411586f210a40fc851f0636175c6b68dc5052e054a089ca2f1472067c50e4111838606fc51d410f803a2cc2071c0e31a0e0cac5bb40d5824a342a065cb97033a34da064c341178d02f600f8bb4816b055c08f403b89ee07f40b4803a814302845108a2b03422792050c0a114b606944f540a1833e06744fb409986f235d204bcc6b03f2314a012c025019101f6012814480c700941b84059804a077a02ac02500a90146012833c806f009401b4045804a02d2021c0250411010601282cf050a0a7c14e829b006a01543b88209076210cc21d8191062500fe176825c805710941bc8582804b00ac012402f86f20aba015c0070179009602c80bd07de0fdc012800105ad009601580250576177c012802b022a0444089802f00a2018c4458099007e010c02080450cb5010e08a8111022600fc34e80430cb1018e01281150222014404b888a804b)) (q (ReplayFast.packedGroup 6 0x3943be801901d604cc51f40eb80ae294a050c0e5014203ac02b8019148a299c12d89f081d70284072877c8143039405087f2814b09e408f40a181ca0294075817d02e2006423680a082fb0064099c42908da0cdc52d40eb81ca039e00c832e819700644f440a581ca015c073846d08e2083c0be856d0b2e029409b82410152032a073c05706ed039600180e4816f06742cc8d930066363c6c081bd0372042c08f8197026602da072c19500da039407381d3039203ac12dc19d02e310a408e40eb80022b82073c03d01d6039c6838b93045e067408d8d4681cf00f4094822f0b6a0b6407340eb9a4e33fc11785b505b205c2072c19500da03ac12d829508520474000846d01c90a56036825b052a000456e429584ba10a41c9425d80022a4212dc12b03ea0c642108001045e2b620fac001159d03ae09480ea81fb09ec0c785b681d70aec16180eb065209ec2d885b70b86165c0fa819d052a03f20fac22f0b6a0c4430540eb845e16d45be82d901d5065603680d100ae133c05c8195003e2fb45a4822f04de0c620cac2211a0a33f4687895b032a2de20e9c00115a907260008a9483370004549412b80022a3a069c01f17f9034623a805700e201b4068812b0322001c069801906ae29ca069c01901a62954522846b05f229da0c8c007061104ae23a81910256034402b807108da0064069ca55148a034c53a4191825603440368191045e11d46a3842108da349c6a4819f02390646036805700e204ac068819b045e16d400082d908ea0c0407381f701a6365c2368190833704ac23a85b505b201b4000822f01a2039c0b8cd3d15c205a4161815702e1039e18080e715a9063e2b685250b4104ae02b83090716034402b807100da04ac00f822f03ee074a095c05708ea343a07dc5ad03363012068c05700e203ec068825b00da00641ab8271056a108412e40d181f6034402b846d000e19e4008834d08e200645368a6f13de070431740fb81f6015c03881f501f6015c038806d025611b40c7822f0549063e2d6822f0c620d34148855d054d04ae23681c906f604ac0c784211b7a0a9e00c8a4a831f0064524412b86f60b8c69080011b6e0b0c56c40fb81a2015c038806d01f607dc1538d5d06e216b4318846d069a0a44095855d031d0dc600c8a6a854f015c03880d101f6007c0fb806d045e074e6ae800115da055c06f8c08831f006452f412b803229b207dc0571a0a034402b807100b62f72043c20f01da05f42ca8543010e02a4095865281a3015c038837100da03ec008805700da01c41b880fb070a03440c7800908da0d2c1bd8382831f08bc03640d180ae01b4038837101f60e140c78009072a0dec00c8a5101a226fa0c7c37100ae01c41c28429031d03ee07d81d304b710a412e41d3800e0dda07dc1d306f60a9c12d8b8305ea11b42da8d2d01f6294212dc42906f6369c18a832908da096a153c2a706ea0d2a1cac01914b10dd6214837b1b7a00642368a5a854f0dec1538d2b0b6a00040b482d906ea2b72153c42906f6000415382c301a236d41948b8a854f2a4419482a681a310a40ab81411af203420e9cb851a4a0ca41ca81d31a690e561bb842307270ca41c8c09301150c5e00489ca854f0a9c045834d062d0c2600c8308871f007c5a4438b80ae0e1600f8bec8707006452d89bf058636da1c0c019147d03ee09b80fa86ef0064529431b8032290a0a7c01913d5023623880a480db026c02b808d003a01b4214814f00320c640048001139d0476136811d00650c660ce8121025600ca0a7c01f14fe04a60ab842904da15d42928129029d04762b6812b023909e6111856a832b067419482230ad61654085811f026a04cc0ca4223869e36a413d82790632088c18d4195832a065c0de80b684470ee41ce835b05fe088a1bac157011d0dc600f8bd886bf0064504432f803e280a184c01f14110b8e210818e856b34240038a4885670c9c15942a58032290212ec29f0c6d02965298a6d014a29ba107c329064e2e5a043cb970196021a104c01f176d07fe1c581d883db0b3c0db408d803a02320f5c01d065d078617c8bc0808b0a940224057813a015c00f81ea838b11c4526419188e235620c3c01d150502ae59b8187167d015e02b809d0002090a02bc191013a015402b8019003a277413a89b280af064404e805500ae001c00e846d01562ce413a8a84815700740e280610ad61c2c54381570156047a0e2c01d167a09d45444191813a026a02bc475003a027402b411b8846055c08d811e8137007404d415b8652096205bc20f03fd01c615a80b700e206440ad81c508d6310c61f8379084a11140088b54838b01c40e280b682b70ad403881911886109405b8c35038a0de4235815a838b11cc61c415b9b7a30fa038c1e1000e01c204bc3dd04c101c60ad809703220ad40388379084a00641fd85c70282071204bc191016e0ad4104847318d6311c629809703da020a0c8c471016f064405b825d000e284a12ec191002e2e7a0f0c01904b9064605b8019000e09720c4c1370ae9046e2bd8da0816f0ddc05b82b50312046c63a8379084a364c1fd85d90b8e1be40a08b5900122ad208dc0b703120ad408d82fb1885026604c82d91ace01d208dc191016e062415a81e100e210946c985d90b3217b46b88d8f055a0a4413b82bf05c604e408d840b02aa) (q (ReplayFast.packedGroup 6 0x33e40fc80db0106165c00b81970222000c002836a838b007c0e181c503bf020c0c041c5800a04ae0e18423010604ac644417f802e28ea0bbc303044901be03782ed0a95052e214807882670a7c33c814b02660b4c1424103893e03de6078bc302062ab2056cc1d08822d4202cc34d051e03dc02c40ab80de2f745ec8be717d207ec27b837f0a51027e04e801a80df10f4210807880c7107c6598cb900ce32da00dc47300de006c031809e80df006c189801b00de0154056801b01562c1457b82f915f102ae00d806f00aa02ac211817e820b005450940cd83fa357200dc0cd0036018c1b240cd803611d4037805503e600740ef406380de0e3419080cd0a9609540318322819b01bc190838d06a60d5406683b706b901be0bb810500dd0526657808319c901e60e282c10846355201bc07902920a3414782e9006d08160fb8dba83bf2f5c5e882810419076e1a08c0a8397107c0e5409585b20252073cabd00122d8a044c089003a039a0e9c01f1805072e0fc8330839306745b4417782ee00740828bca82ef04140bb41c5884e0b020decb1f008e2c5201dc37f007506e60d08c8483232d740cf8b6e815709b42928d931b0205fc0fb87bf01562ca20c1c1f91ab9041623981050322060c23a8afb160a2c1c2488af8834b10a42128d0c8337109468f4199885210842128d22832b10a42128c92832300740824183803e04120bccbe903562f8a0b8c2c303b5057e1458aaa824b0b0c092414f97662f5c5e98a01084a025a0a2c19f0461046e2148a4e820b11d4239814f020a046c58e4105829e2cac2128105165205140af414f88ea041400d814f0036057c2128bd682bf0fec1a7800b03962a7a082c47508e604120a7c11b179104160828bb3178e2f5c2128d931b0209f46c4814d88de2f4a082c105049a0516183827f0b2e070c00d81a3163104de16781788177069405d4133866608f2098c2cf087500960128320808f045c023412b838600cc0ce801716e6000c51e40c18a762f52021c46f018211cc212812b1766320c6438c85038606ac220834d16ba0a3c146830d008504ae2398425178a32e41288cb680870bcc15180f700850306239846f178a32e46568cb718ee070c390819f018218942ca815502620d3c0af411b800e090a084c37f04cd03f61028b2a81d7119c0a240e780362eca06fccd71792335456081c303bd0356589801b176d03466618abf197a085c2da40b985ce1b9a052c01f1775028602385be811b011c1044087803201b600f89fe808f11d4036801f008e2d2c00c8003141501b600f806d008e015c23a8c0480db11d4036801f008e096c5ef406d803e011c23a8bee808f011c05c806d010e02342148129023a00640cf800d02f902360738087800e011a036c047001a011c036800700ae021c052813f003215a42368d810119021e00380de80db011c050806d00ae021c068800d0032291c09489c681a301b4050804700ae021c00f800117c204a4554408781fa3442023c0b9008e021c06a813901a203ac214801f003204845528001001227b2075c0d1008e2b4400082a481a3021c02380b901a210a40b883190032067c0758001001211b44fb40eb81d6000c0be40eb88da2a5a068c01f01aa04e402380b904222a84004801901a1035600f80b9010e028402380eb08520c6406a8001001200644f940d581422aa2043c01f008e015c043835e814b00644e1408780ae046a023c01f008e02e40438129014a0a940948139003211b40548a4a814b011c0948bdb00da011c0438139062a0b0c05286310b5a0bd414882770b5e17c4205845f0306140c3d240a5808e04a45f182c3062a10842dc800301a9021e09480a117c1011e00f805706be042405c805717ba055c09f856b0ace15a42998d6d1b02011c05281f717f6015c05c84cf0006021c1948901044502960cc812d0299021e267846d010e0292084c0a100ae0c7a05cc01f08e202e4050806d00ae2f640848429001a2fc40728aa2821334e4699800d02722b7c084856504ea34d42d682f50c6211b41a6829106b234da07ec00d15d6006413a8a691aa60a8431840b981722f6c02b8bfb0032281c000812a817302e402b832917b22fb407e8aa30032000450240fd88520b0c0ab80fc8237000455340eb95ae000400c8a46817303ac05c80a102362f6c004812b82522a9208dcb77172a10a409c80190aea066c4f640eb817202840758bd9014200245f8813901ea2a8a075cb8916ea04e407a825d029d039609c857481a304ac4f440b980ae2fb205bc34d05220d642b240a597222e5c46d88d7041e067c05240a188ea028400880e500da028402b80b9016e02840038234816f039405080b700da015c05cc0b90032001c094801f001a26da05cc019000e27bc0ce800d06ae046c4e140b781420884072806d01a2001c13880b900ae133c0758357003227a443082b5084202da075cb79148604dc33c834d08da081c68a40e581420394075800d000e006409489be8237046c1b640eb80ae0642072c0a1000e039a06fc05706350286036805701ca0284075801901be290452f80090252270206fc0df026629140048129138904ce0998171033e04a4004817d88da2722099c46d038a0acc52540df94ce290c00489c302ae037c53585ad0c6211b41a682910aba29b2075c0e50696) (ReplayFast.packedGroup 6 0x2ee04a800119722af45b182c3065209ec2d985f708da0c1465b40ad815a11c40018b67195a006c667834719b207e42358cd503ae041a05cc15702c102b665680ad000a31ea056ccd70036333c05680b9068e33640fc8345179102e62148cd70036333c2368cd503ae05141c88cd0815b10a40048ac102ae02b42368cd903f235fa056c00901bd00ae2128379058617043ba802a8157068411840a78036087a04fc01b01a5025e24f812d0105025600d8cb0812311ac5e9407b82d20fc2037c385197d006e239801a80cf28cc00b8bca80cb007c00c8a1080c706045eb4059802e2f5a026c0171765012600f830b17b900de19e8ada8063011c3b54021839231f200dc031061e008400d804905ea16b423a8355006d0126018804917b200845e38bf302d211d45fc8229012a16d2024c01f00420124010809f006211d46558063197e0ff400b8a2f00020342021c17f17a900c600d80310b5a0d5401082f508ea00de105815301fd00c60218031009a2f9c60b816908ea0d9a018c0430042027c0e0804d006211d42378049006e30240c18c0e806f09bc01b816917fe305422083fb169a00240af403787e202b4004800f1ad235b407b4031809a010c0e08021013e006c06381cd17c62f74210847500622fa427b803708de2f94220817900b22d1a01bcbe9006e2e82026c01f0087010c6788bd5022232e2021c09f00862f445e2826f08ea2f5c0fc846f17a6036c2cb8d8d032e2ecc0d0820e8087027c021847502960132024c0490035017e0c8819d0371013602f846f000a04ac67782511905012605c81328087070c01081cd003632d423a82e1197613dc2378cb7006201340248043195e09ac0d54043803632ec021800f08822d8a026ccbb186200de0da81fb0fbd00c619f82cd051d008600d80210c6201541488031006e2f1c5f68bf717b22fc4214846f17ea071c09c813b00f62eda01bc031004200dc00f804c80c710a42138d3a809b006c2d6834d0c620a4402a82f51992330c65f842908de0d846634037834e00c6010805500360bd418a803708ea11bc026806700c603ec60f842903f235bc0b1806500621172031c01b0b5a0d3402a81c100c6301c0ed8c0e80c710a40e0801b0b5a0d3431882f51b26186c29f806f054205cc0b1806280df0a4404180331806307423f809080cf007c026c47508de00dc00d80210b5a0d34318829100aa0bd4026806719ea33e40fc842702fe000c000800516e22b2c1788c8680cf070c0a484290c36020c67684bd19ed018e00c849f1421017e0e181de809b01545ea8bcf17962f4c2148360806f006c01085ad069a015423a846f006e01345ee8be517ce2f8418581c10c3901360108055003616b41a6847508de007c01b403b8336344201bccaf196e2f146598cb905be035a012c04701790086010805f00ce00dc012800d08ea00442378013029609b42b6803b009a3504571813f1931013600f804c8077331c55f8b6503ba31e201bc06700be008401b806f012e1f64031801f17462fb401d8bf8812f33146648c33197e0424665406f80be00840378047012e004c5db40978042017c00f806f978e005c0038a2e80cf017c0d38bd880bf0084053805f004a0034003847508de004c033814b00de007c60a8c11141a025c5df406f803e05a406d85250205019e010805f08ea11bc0098007014e09a4037801f17ca2f845da80971405017e0538021006e019c134805f029602ac60b83491ab502ae13281fe80bf0084053806704d2011c02f8013194d017e00f805e80cf008405380ab02d202ec2378067003e08145d740678846070417c801f175a2ec40338ba8817700dc023801300e2007c0f040ab804200dc0538475003e02ac5d040a78042029c0128007002611d423780bb017e33c41038cb4817f0bbc095817e81772f3c0a78bca814f029c6788cb5187a09940fb801b013a071466f40a78042029c5cf8bc5084605340fb8d8d00262eca053c0210092001c0bb817e8093001c1754021804201245f98bc7009a2f6203dc0051409013600c8a05000200145518275176d012601087d7003e00846558cc91986108c2378cc7097a11d466584f70092029c026406398b603346a2402180c600845e88c17182200645068003000a2d3405f8bbe80bf07045d5808303ee30646cb81f304dd0086031802117aa2f9c6008c13084611bc60d85990032283c0018005169e02ec5e040218042018c02f846f00f605a421181c10032127c23a80ad0006284203dc1c117ca00645018475000601bc2208b4680bf018c5e28bc9179e108c2378bd3097a11d45eb81f9018201241b9834d06460c9403d405380162a7a010c06300422ebc5ea81ef17cd008601081c108de014c21182f9175a006422089fd00062d0a029cba108ea017c05540218036014c5cf8bc5179223b44788bcf03ee108c38580db1b76360c06e834f0b2e05ac0b281bb02aa065c10a859f0042146c15f820d17a636340678bb3041f003c5a2420d973e027c5e5810906c62f5a031c063043a086c103c265003e020c23a8cf283ff020c6cb81f718e107162148d8280c70714031411188ea0442031c063042501be037801a80c711bc23a81c3003e018a02fc01b05da0ae40ec882105960e1c14d805f06a60a22031c063197507ce0ff801a838b11d40e2801f0223)))) (q (q (ReplayFast.packedGroup 6 0xca4054809f1b4e00741b981d913ad01ce00c800f003601cc52289e9137a0ca403d82bd003a0bb44ea407b949e01ec0508a4280e70064039800f0156025c4fd40ab803601540558329012e29ec2118da7003a0dcc0ec89de815729e40c18a7280e7006403d8073012e2732039c01b001e01cc04b89fb02b629c2054c2c3011b0ca414e808c814b109c2118b9a81430de4115409f8042294a04cc09d0485024e0108242811b0de42fe408b803a00644ef407d8042021a021c01b0085009608b802480d30aac034405f80aa010403e81370cf2095c02f825f02dd020600d8bbc80f701ec212811a80f729c42138a4280bf367c0c5805e80f3109c53d405d9aca0172035c35102b9017e09881271b3d01760fc84808087010c64b405b833201e2014c43d005101361948093049d00a600d80288067308402d8bb2805300a4010803300ae016404e82ab18ee013463c817518fe00f40b6846d036601ac02f878680b3001c014404d837a015c58740438102327a019c033005200ee155803a807b2d741948c7a806700cc06a803d05fa31da01ec36903f2072c6ae8b0e80670274019403985da08ea019c0a518f900a60148019009900a60368a1c804f0de414f81e7055900960148027084a10a400c8047055600945274027805200641558029004e007c012831900222782014c029055600940214029804e00cc33c86dd05b20d3401c802900de017402c4033807200a401e82df033a0484019813d0c0d00f601c802705be01bc1fd8da9013200445b9403980f60674014802700de00e4195803d085211043208499036100f6037832b002a00f433c86dd069a0614320403d802a022c210803c8117048409e8cb280f700e40cf802700f610a42cc8d8f023e00340ab8011151901ee013801116c500f658c8cb3196a07541308631016e16b201cc029002e11b45e94029805201bc155802505f628f2014c029085200e2014c0270556009401480390b32363c0ab811f08da044a01cc2ab004a28b2014c2ab004a00344dd4027804e01bc01480390032011c155802514fa10941bc831907f627e42e38141062d00e600c81c100de0b6c17d8047055600944fd8009139a04a45274029804e00a41558025059100a6013804700de00640d281c1055600945328a4106f2007403d8df313b208cc530402781160aac012806f004e0b7c1fd80ed065200a401c80f3002e0b0c54f403985be364c231826d0b2e149401e800901ce232c5b981f906f2020c24f8151032e00e426c4029945a279c05e80091375009e045806f011a009c214846d197232dc054802903d1009e045808d00de0fec01380ed00c2027c07982c304e6030204fc00908da2dba046c06f0556009400d8a2d085202f41fd89bb01da11b4004818c81170aac01287f0804f0674194802680df0234037808a811f00744ed408d8032006c15580250f4d022e1558025003628d2040c01b0102022c046801900dd023621482ab004a006c51a8129138a002418c89f08117006c658801b0556009411a408198fe006c155802501c501be00d806e80e7025c53c406f802e2f32010c02100de00ee0038005004201a40008073010200ec04585b5069a0b64046808f013e022c1a6812300062d8204fc5b505b2022c1a68003013d023e55c804700ba2b9a046c5b505b2325456e804702ae34bc1bc808f02ce05a41178d2a807710a40398001014202ac161803b052e023464d403b8586011c01d82971a8502ae21480011572011c573837907f636a437c80a780062a42050cd29192a039456e408180420204034409f808e048c02e8b8e810307d403982af05860a5c64580471a0501ce00d8d270002006c64b80471a7e10940b88ae080d3001c0108069197a000405e8abe80d30084655403780363302018c32b015500860028007004a00c4052802080630094010803700d200c4001807303f20e3c0ce829280e7011c5cc82dd181d01a600d8c9f008e00046a882c715d207e404082750272353c6a6822f046d00de0108037004a029201bc0250042029c0188003006e06fc5ee403785b62de2018c0250562008601b8031004a333463e80011586055c0018b6900420ca40784037804a32ba018c0250036336a012c007000a00dc0128031015a01a403981290586007c14b8bc280e701a40568025000210a43b38319012e000c54c4069815a00c40128001017a011c3b34037800a009401880ad000201cc05e8036807704e407a40378036025c5774025800a027c0188025015a00040348425006e0b0c05d803b01160d3431380a0817706542128139042202860018b8080d300041fd85c70006028418c832900d2324a050cb81151e0de40a0409f803600c4000802515aa0b440b8407380360282012c005004a02b2018c0ad006202ec214809f00e6074a018c0ad000a00c205dc2bb015b02b405d80bf017a031c0008471159a0a0c2358ac8818f006c2388ceb03f2006c0008ac5085235940a88157000a31fa05fc0bf018e000405e84291596086456640c7800202f421483fb08da018456440c187f60d3c131846d159102fe00d8001158a02f6161842907f606bc1a782d91b46148205dc0ad0176000404a8abd08e202f205dc0ad000202ec04a8003157a2d8c65982c30652022c1a686048177000404a800301762af405ec02b1975) (q (ReplayFast.packedGroup 6 0x2f1a018c025002e00da012c073008e015c021807300ae011c00c802508da00840308a2a804b0064023807300ae00a464e803b1445005e2388031004a00a4029802100ce006c032801680a7006c014802500ca06dc15f80b7013a00d401487d0804b000c04c846d012a019c012805300c2003c02140538052003c63d4017802e28c406989ba806303840338471004a006c014800900ca002c037807918f500a60f684710052019c018802503da00a40474031805211c423a801318f231fc643801116ba012423680eb012a00c46404029802607b400880470052014c02380130412011c008801303da01ec01082f680f711d4238846d008e004c02e807b194632a419580db0b5901ee0f6801308da011c05c802100f502e60e080b881bb037c03380dd16c6038c656832901a5038e00382ee81bf027408640dd81ba003c63b40dd81ba004465640dd80ce006c6588cab004a034c193846b0129036e1a680ac81b3006c658832b015a0d341278035002a28b400d8cb1015a0d3403c81cf1959005e00b8026809b055c06b4045808a0132018c0450061035e0228d7e805b011401640d5808a1202069c04504b103460228170819f01140c740cd808a0472064c04505c9031e0228120818301146b740bf808a0aa205ec0450c7102ee0228dbc8173011422040b7808a16e205ac0451b1902c60228da6815b011432040a9808a364a053c0451ad1029602284d88143011426d409f808a054204bc0451b0502565e9809500ce00ec15b4095813a092a049c045028d02460b0803480ff067c05a406b808a09b202fc0450839012e0228dfc806b024c01a804b163900d6035803500bd01ae035846b165101ae0228d930a7e00d4595801b164201545928b1b00d62bda01ac0350096004c58e40359632012c58e808901222a0458d803503da2c2a01ac04501de00d403f40918096003458e407981da0232030c0610119012e02283fb00f2006c590804b08d601fa025cda9069e012a046c04507f501e6594804500362c8458d802706a2050c03f801b164201542368b2506862caa027c045009d01de022831880d301146b2405d80e6011c0444045808a01740138bc6808b005c022406588da075a02ec0190089016e0398056809300a4641404580ca0114023807300ae0124214802114490126023807300ae01746474045808a019400f805506750116022804900c9011600d842700ca01a4022805a80d301940348423084e01dc02a80071a9501de2138423003a015416a8b410072000c052406980aa0914211807880cb01a42148065004228ca032c05500c901a6032805500ca28b40038cad195e0b7c00d8cb1010e01a455e82c302022c64119860480d30004516406580ca01a403b8007195901de04a800300ed021e19380f880ef043465a8421195e00e45b1406980ca108c213842919e6337c00d8ce7000e334c0348001158e000c0028b6d190607c42b681dd00ed01a6193807680cb28b42118a3680bb011c155802100e6021a029c0210ed9011602a802100c900d61248034804f01140298bb3004e2f2c02a8bd1178a003454f80b900b9009e5e28045004e2f3c0298bb300d2280409e802508e22f5c0fc82d7013d014e0098045978a01140298bcb000a280400a805d813a2bda029c0451792006c5e6842900ba2f4c193825900a5017602e846d17ad017600d8bcd00ba0b0c029405d811a083a022cbb300ba02440228bd68123006c5e68a01012e2f4402a8bcb01420244012409780362f345e48bc503f2005457b809d17960de408a829906522a7c0048b4480bb01145eb80210002015454f833b00ba2f12022c0970042000454f8bc500aa2f4400d8bcd0e1602e46d4804515ed025e04c8097179502860508283179102861bc8425088a027e0088b44804f001c1218bc500362f341ab86dd00262f441768bb308462f2c0138bd7178e025e238802480df006c0378cda811f0084064407788da33ba033c02100cd01460828b0a8083092402f8035806a0144020404d812e013403b800103d501de0c3804d8142023c03b804d012e00640538001001227aa04bc097013d029e05389be8143027c0478077008e00640108a5d14a602c414b89eb058600244df4077813e006c03b8d3100aa34f413a8ae1003a06b4599408f8142043c04780a9015706b401040a981420d2a047c0a1021e028404f8add01ca34a40478a51044e0082047c09f011e0286006809f014202a40108055003a2a0c13a8b34815307ac050c007007e027c0508047003226fc52e8a5301ca009c52b40a1803600640038a54813f01cc104409784da055c0c74081803e0202047c18915b901ee00c8a2a805f109401740778036006401d8a5480e7002c039404585da076429e8373071201143bc831c80e7001400c8073002612ea039c00f003201cc51f89bf13d6006c52a8329024a027c01c801d13ad01ce039801900ee003c4f48471149a070400d8a4508da08e45254077801e01dc238807b00aa27d44fc82f9003a278c06c89ce80f701ec01c824280f7015400d8a7314ee023c17c80d9142d01de0078077136a270c214847113960704220817c80ef003c03b80bd13dd01de03d832900ee10a40f2859708da11c4536820114dd01ee00d89c5017a299a039c019001e01cc52e8a3f137e27ac213801b14aa) (ReplayFast.packedGroup 5 0x3202006c08101120034008809d19390046044801f00f9003600c82ab004201b2003c07506f2126c05040038022001c0068003003a002c039801101ba2af2001c00d001e000c19a401d96be0ca403c40118036003464880731961001e003800d0021001e006801318ee001c1964011995a01cc646400d802200a40008019004e009400e800d0002011c4de8a430056293a012c027004a00c400fc0a90bb20bb4162829100960afc129824e803b00040188027003a007c0108af90072000c5a34031802200a615d8000804b026c0004011804a00840008029027201ac2b6801102160e02008c0010022032a014c025004e00040238019148e290c1438a4e804b00fc000801103c601dc19c400d801a00a4000802500ee33ea012c0270052009400080a90bb21be419480b7073a024c17f80ad07720d6c0358543044223e401885a7018e06742a380c9026a02bc04240298012000400e8af10156032a013c02500362f7a012c01f000300040148027002e008c17d8067008232b402980dd01cd0006014800100ca0094033400180be00ec0008abf02ae01540b08cc4800300040d682468077009c02181f90075010e02a806b0a4a165c06a8197033a010c1b7805e8053006c0138cb11982005c03780550046339c0fc81cb0051009e00d80271962330461c81f700de0154673836f0053035c01a8157035a2b12013c1170052013c026802700e20b3c29e800700a10136027802919560184006804d157d013e014804f197a32ac619806106fa01ac05380d7017602c42a98dc502ae0ca406180b30149013e0148117009e01c4618805500c230f403581cb0a4a00d406a81ad1561013e014802783f60df404685511b5203142de80a3004d00a6011805b0052019c0318cbd08da0254193804e80c7008c02d807f00c632b4043807880c707dc05a806280ff008c02d8029186a246c48b808d044601ee193806280b700a4033846d012a016c6198c31001a01ac558856d00fd016e236809500b602d40fb807a80b700346558abf02ae015402d4029822e0aac014407b802203645b1406580ce045c1bd8379007601c202fc09d0069016e02d8cab00be0274048406388da0252030c1f903fa30ca02fc04519890176067806a80af011463c40538652013a021cac700122db201dc017004500de025801505220b1401a4023804600840314023804600dc66c40238046001c51e4023804600fc01d4037803633ac0218b73065200da021c00300c500de00d8036807703f402e808a806f01e46754031978e01145ec4029817a01c2012c0bf0119005e0128017005232f42368095006211c4664832700be))) (q (ReplayFast.packedGroup 3 0x160038009000a01cc51880730fdd0026003800900e6008c005807b00f1002e006801b00e6019c068800b1589003600d8073000a28d40398015006a14f415f80368013001c0048007001e01e40038329064e002c0398a8d119a232c0538d6d16ca000c0fc82030106127c04f81d102f608b40ac81a88013006c03980050fc1001e00380570005001e0068c7b000e006c0198c7e800f00340038067013a0222003c01b0006003400b8c8903f231fc63d83790176002401785c51b021764231823f000e068a004c01b0006003400b8c8903f231fc63d8069013e055404482bf05862adc0558009143a00f4024802d01d2) (q (ReplayFast.packedGroup 1 0x1ac2b88009019a002c08c812f012d002e0028001000e000c066812d03260302004c001000a0174001400780020114001400180020016002801300b2) (ReplayFast.packedGroup 0 0x1400380010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21792 : (runProg 6 (evenMask 217) (s21792,get4 s21792 0) p21792).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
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
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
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
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h66 h75 h83 h85 h89 h99 h114 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u121 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u117 117)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s21792 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z5720,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z6766 u75 75) u83 83),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2646,(R Z7360 u75 75),Z2646,Z2646⟩,Z3773⟩,⟨⟨Z475,Z6042,Z475,Z475⟩,⟨(R u66 Z1753 66),(R Z6888 u83 83),(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨Z2965,(R Z7495 u83 83),Z2965,Z2965⟩,Z4838⟩,⟨⟨(R Z773 u75 75),(R Z6263 u75 75),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u48 Z2044 48),(R Z7064 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3236,(R (R Z7639 u85 85) u89 89),Z3236,Z3236⟩,Z5141⟩,⟨⟨(R u32 Z1216 32),Z6556,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2319,(R Z7237 u85 85),Z2319,Z2319⟩,Z3524,Z5459⟩⟩,⟨⟨⟨(R (R u3 Z113 3) u35 35),Z5785,(R (R u3 Z113 3) u35 35),(R (R u3 Z113 3) u35 35)⟩,⟨(R u96 Z1556 96),(R Z6795 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u49 Z2693 49),(R Z7398 u83 83),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3850⟩,⟨⟨(R u3 Z529 3),(R Z6120 u83 83),(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u99 Z1848 99),(R (R Z6920 u75 75) u85 85),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7545,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4912⟩,⟨⟨Z920,Z6310,Z920,Z920⟩,⟨(R u121 Z2112 121),(R Z7100 u83 83),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3318,(R Z7682 u85 85),Z3318,Z3318⟩,Z5186⟩,⟨⟨Z1317,Z6660,Z1317,Z1317⟩,⟨(R u48 Z2352 48),(R (R Z7295 u75 75) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3615,Z5540⟩⟩,⟨⟨⟨Z262,Z5871,Z262,Z262⟩,⟨(R u32 Z1627 32),(R Z6819 u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2791,(R Z7421 u83 83),Z2791,Z2791⟩,Z3872⟩,⟨⟨Z634,Z6166,Z634,Z634⟩,⟨Z1925,(R Z6961 u83 83),Z1925,Z1925⟩,⟨Z3067,(R (R Z7581 u83 83) u89 89),Z3067,Z3067⟩,Z5058⟩,⟨⟨Z1015,(R (R Z6404 u83 83) u85 85),Z1015,Z1015⟩,⟨Z2183,Z7169,Z2183,Z2183⟩,⟨Z3418,(R Z7719 u89 89),Z3418,Z3418⟩,Z5260⟩,⟨⟨Z1375,Z6721,Z1375,Z1375⟩,⟨(R u48 Z2407 48),(R Z7318 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3661,Z5577⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z5983 u85 85),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1650 96),Z6844,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2864 u54 54),Z7449,(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z4744⟩,⟨⟨Z694,Z6220,Z694,Z694⟩,⟨(R Z1999 u35 35),(R Z6985 u89 89),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R Z3155 u117 117),(R Z7609 u83 83),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z5083⟩,⟨⟨(R Z1142 u85 85),(R Z6480 u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2254 48),(R Z7204 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3465,Z5304⟩,⟨⟨(R u96 Z1444 96),(R Z6748 u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2468 48),(R (R Z7337 u75 75) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3710,Z5668⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z5743,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6771 u75 75),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7373 u75 75),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3821⟩,⟨⟨Z497,(R Z6054 u85 85),Z497,Z497⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z6898,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨Z2984,(R Z7500 u83 83),Z2984,Z2984⟩,Z4853⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6280 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2050 48),Z7068,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3260,(R Z7648 u85 85),Z3260,Z3260⟩,Z5146⟩,⟨⟨(R u96 Z1232 96),Z6568,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2335,(R Z7242 u89 89),Z2335,Z2335⟩,Z3533,Z5521⟩⟩,⟨⟨⟨(R u3 Z151 3),Z5834,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨(R u32 Z1575 32),Z6802,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u49 Z2700 49),Z7404,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3856⟩,⟨⟨Z567,(R Z6128 u89 89),Z567,Z567⟩,⟨Z1870,(R Z6926 u75 75),Z1870,Z1870⟩,⟨(R u121 Z3029 121),Z7564,(R u121 Z3029 121),(R u121 Z3029 121)⟩,Z4957⟩,⟨⟨(R u3 Z942 3),Z6326,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z2145,(R Z7105 u83 83),Z2145,Z2145⟩,⟨Z3333,(R Z7691 u89 89),Z3333,Z3333⟩,Z5203⟩,⟨⟨Z1333,Z6692,Z1333,Z1333⟩,⟨(R u48 Z2363 48),(R Z7301 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3619,Z5549⟩⟩,⟨⟨⟨Z288,Z5895,Z288,Z288⟩,⟨(R u32 Z1633 32),(R Z6825 u85 85),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2802,(R Z7428 u85 85),Z2802,Z2802⟩,Z3876⟩,⟨⟨Z654,Z6180,Z654,Z654⟩,⟨Z1951,(R Z6968 u83 83),Z1951,Z1951⟩,⟨Z3101,(R (R Z7586 u83 83) u89 89),Z3101,Z3101⟩,Z5062⟩,⟨⟨Z1041,(R Z6420 u83 83),Z1041,Z1041⟩,⟨Z2187,(R Z7180 u75 75),Z2187,Z2187⟩,⟨Z3436,Z7751,Z3436,Z3436⟩,Z5264⟩,⟨⟨(R (R Z1408 u83 83) u89 89),Z6728,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 Z2429 112),(R (R Z7322 u75 75) u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3670,Z5582⟩⟩,⟨⟨⟨Z366,Z6014,Z366,Z366⟩,⟨(R u96 Z1655 96),Z6857,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2891,Z7471,Z2891,Z2891⟩,Z4763⟩,⟨⟨Z706,(R Z6234 u75 75),Z706,Z706⟩,⟨(R u99 Z2014 99),Z7009,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R Z3180 u54 54),(R Z7615 u83 83),(R Z3180 u54 54),(R Z3180 u54 54)⟩,Z5101⟩,⟨⟨Z1161,(R Z6490 u85 85),Z1161,Z1161⟩,⟨(R u48 Z2261 48),(R Z7219 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3493,Z5312⟩,⟨⟨Z1466,(R Z6752 u85 85),Z1466,Z1466⟩,⟨(R u112 Z2476 112),(R (R Z7342 u75 75) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3756,Z5689⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z5748,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u32 Z1522 32),(R Z6778 u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2672,(R Z7384 u75 75),Z2672,Z2672⟩,Z3828⟩,⟨⟨(R u66 Z502 66),Z6092,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨Z1818,(R Z6906 u89 89),Z1818,Z1818⟩,⟨(R Z2998 u114 114),(R Z7505 u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4858⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6290 u75 75),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u112 Z2067 112),(R Z7083 u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7661 u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5160⟩,⟨⟨(R u96 Z1242 96),Z6616,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2341,Z7249,Z2341,Z2341⟩,Z3557,Z5526⟩⟩,⟨⟨⟨Z161,Z5849,Z161,Z161⟩,⟨(R u32 Z1579 32),(R Z6808 u83 83),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u118 Z2780 118),(R (R Z7411 u83 83) u85 85),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3862⟩,⟨⟨Z591,Z6142,Z591,Z591⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6933 u83 83),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u121 Z3037 121),(R (R Z7571 u83 83) u85 85),(R u121 Z3037 121),(R u121 Z3037 121)⟩,Z5003⟩,⟨⟨Z989,Z6342,Z989,Z989⟩,⟨Z2162,(R Z7118 u89 89),Z2162,Z2162⟩,⟨Z3340,(R Z7705 u89 89),Z3340,Z3340⟩,Z5224⟩,⟨⟨(R Z1356 u89 89),Z6710,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u112 Z2377 112),(R Z7306 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3635,Z5564⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5954,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1642 32),(R Z6829 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2822,(R Z7434 u89 89),Z2822,Z2822⟩,Z3880⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z6188 u85 85),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u118 Z1960 118),(R Z6972 u85 85),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z3108,(R Z7591 u83 83),Z3108,Z3108⟩,Z5066⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z6440 u83 83),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z2205,(R Z7187 u75 75),Z2205,Z2205⟩,⟨Z3447,Z7802,Z3447,Z3447⟩,Z5270⟩,⟨⟨(R u32 Z1414 32),(R Z6732 u75 75),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2437 112),(R (R Z7328 u75 75) u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3680,Z5597⟩⟩,⟨⟨⟨Z379,Z6022,Z379,Z379⟩,⟨Z1712,Z6862,Z1712,Z1712⟩,⟨(R u121 (R u113 Z2930 113) 121),Z7485,(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩,Z4775⟩,⟨⟨Z736,(R (R Z6243 u75 75) u83 83),Z736,Z736⟩,⟨(R u99 Z2020 99),(R Z7041 u85 85),(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨(R u118 Z3189 118),(R Z7628 u83 83),(R u118 Z3189 118),(R u118 Z3189 118)⟩,Z5116⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z6508 u89 89),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2279 112),(R Z7225 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3506,Z5339⟩,⟨⟨Z1480,Z6757,Z1480,Z1480⟩,⟨(R u112 Z2482 112),(R (R Z7347 u75 75) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3761,Z5700⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5752,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u32 Z1532 32),Z6790,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7394 u75 75),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3832⟩,⟨⟨(R u3 Z517 3),(R Z6106 u75 75),(R u3 Z517 3),(R u3 Z517 3)⟩,⟨Z1844,Z6916,Z1844,Z1844⟩,⟨Z3009,(R Z7518 u89 89),Z3009,Z3009⟩,Z4903⟩,⟨⟨Z894,(R Z6298 u83 83),Z894,Z894⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7095 u83 83) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7669 u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5178⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6632,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2345,Z7271,Z2345,Z2345⟩,Z3564,Z5534⟩⟩,⟨⟨⟨Z187,Z5865,Z187,Z187⟩,⟨(R u96 Z1601 96),(R Z6815 u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7416 u83 83),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3868⟩,⟨⟨Z618,Z6156,Z618,Z618⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6948 u89 89),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R Z3050 u115 115),(R (R Z7576 u83 83) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5036⟩,⟨⟨Z993,Z6388,Z993,Z993⟩,⟨Z2171,Z7133,Z2171,Z2171⟩,⟨Z3394,(R Z7710 u89 89),Z3394,Z3394⟩,Z5247⟩,⟨⟨Z1362,Z6716,Z1362,Z1362⟩,⟨(R u48 Z2402 48),(R Z7310 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3653,Z5570⟩⟩,⟨⟨⟨Z309,(R Z5966 u75 75),Z309,Z309⟩,⟨(R u96 Z1646 96),(R Z6835 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7441 u89 89),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z4733⟩,⟨⟨Z678,Z6202,Z678,Z678⟩,⟨Z1977,(R Z6978 u85 85),Z1977,Z1977⟩,⟨(R Z3130 u57 57),(R Z7596 u83 83),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z5070⟩,⟨⟨Z1103,(R Z6456 u85 85),Z1103,Z1103⟩,⟨(R Z2238 u75 75),Z7200,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3454,Z7830,Z3454,Z3454⟩,Z5292⟩,⟨⟨(R u32 Z1426 32),Z6738,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2461 48),(R (R (R Z7332 u75 75) u85 85) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3703,Z5652⟩⟩,⟨⟨⟨Z405,Z6034,Z405,Z405⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6868,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2946,(R (R Z7490 u83 83) u89 89),Z2946,Z2946⟩,Z4812⟩,⟨⟨Z740,(R (R Z6247 u75 75) u85 85),Z740,Z740⟩,⟨(R u48 Z2035 48),(R (R Z7056 u75 75) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3226,(R Z7632 u83 83),Z3226,Z3226⟩,Z5137⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z6528 u89 89),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2312,(R Z7230 u85 85),Z2312,Z2312⟩,Z3515,Z5362⟩,⟨⟨Z1484,Z6762,Z1484,Z1484⟩,⟨(R u112 Z2487 112),(R (R Z7352 u75 75) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3765,Z5706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z5727,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z6767 u75 75) u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2647,(R Z7361 u75 75),Z2647,Z2647⟩,Z3774⟩,⟨⟨Z478,Z6046,Z478,Z478⟩,⟨(R u66 Z1756 66),(R Z6890 u89 89),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7497 u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4848⟩,⟨⟨(R Z775 u75 75),(R Z6268 u75 75),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u48 Z2045 48),(R Z7065 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3248,(R (R Z7642 u85 85) u89 89),Z3248,Z3248⟩,Z5143⟩,⟨⟨(R u32 Z1218 32),Z6558,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2326,(R Z7238 u89 89),Z2326,Z2326⟩,Z3525,Z5505⟩⟩,⟨⟨⟨Z141,Z5788,Z141,Z141⟩,⟨(R u96 Z1560 96),Z6796,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u49 Z2694 49),(R Z7399 u85 85),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3852⟩,⟨⟨(R u3 Z530 3),(R Z6122 u85 85),(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u99 Z1852 99),(R (R Z6921 u75 75) u89 89),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7550,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4916⟩,⟨⟨(R u66 Z921 66),Z6318,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7101 u83 83),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3322,(R Z7684 u85 85),Z3322,Z3322⟩,Z5189⟩,⟨⟨Z1324,Z6664,Z1324,Z1324⟩,⟨(R u48 Z2360 48),(R (R Z7296 u75 75) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3616,Z5541⟩⟩,⟨⟨⟨Z263,Z5872,Z263,Z263⟩,⟨(R u32 Z1628 32),(R Z6821 u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2795,(R Z7422 u83 83),Z2795,Z2795⟩,Z3873⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6168,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1931,(R Z6963 u83 83),Z1931,Z1931⟩,⟨Z3075,(R (R Z7582 u83 83) u89 89),Z3075,Z3075⟩,Z5059⟩,⟨⟨(R Z1036 u83 83),(R (R Z6408 u83 83) u89 89),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z2184,(R Z7173 u75 75),Z2184,Z2184⟩,⟨Z3420,(R Z7722 u89 89),Z3420,Z3420⟩,Z5261⟩,⟨⟨Z1376,Z6723,Z1376,Z1376⟩,⟨(R u48 Z2410 48),(R Z7319 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3665,Z5578⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5992,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1651 96),Z6846,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2865,Z7450,Z2865,Z2865⟩,Z4751⟩,⟨⟨Z695,Z6222,Z695,Z695⟩,⟨(R Z2002 u35 35),(R Z6988 u89 89),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z3164,(R Z7610 u83 83),Z3164,Z3164⟩,Z5091⟩,⟨⟨Z1148,(R Z6482 u85 85),Z1148,Z1148⟩,⟨(R u48 Z2255 48),(R (R Z7215 u83 83) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3488,Z5305⟩,⟨⟨(R u96 Z1446 96),Z6749,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2469 48),(R (R Z7339 u75 75) u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3715,Z5669⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z5744,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6772 u75 75),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7374 u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3823⟩,⟨⟨Z498,Z6062,Z498,Z498⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z6903,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨Z2985,(R (R Z7501 u85 85) u89 89),Z2985,Z2985⟩,Z4854⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6282 u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u112 Z2058 112),(R Z7069 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3261,(R Z7649 u85 85),Z3261,Z3261⟩,Z5147⟩,⟨⟨(R u96 Z1235 96),Z6604,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2338,(R Z7244 u89 89),Z2338,Z2338⟩,Z3534,Z5522⟩⟩,⟨⟨⟨Z158,Z5837,Z158,Z158⟩,⟨(R u32 Z1576 32),Z6803,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u118 Z2774 118),Z7407,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3859⟩,⟨⟨Z586,Z6130,Z586,Z586⟩,⟨Z1871,(R Z6928 u75 75),Z1871,Z1871⟩,⟨Z3031,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3031,Z3031⟩,Z4968⟩,⟨⟨(R u3 Z944 3),Z6334,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z2146,(R Z7106 u83 83),Z2146,Z2146⟩,⟨Z3335,(R Z7693 u89 89),Z3335,Z3335⟩,Z5211⟩,⟨⟨Z1353,Z6696,Z1353,Z1353⟩,⟨(R u48 Z2364 48),(R Z7303 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3620,Z5550⟩⟩,⟨⟨⟨Z289,Z5930,Z289,Z289⟩,⟨(R u32 Z1636 32),(R Z6826 u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2807,(R Z7431 u85 85),Z2807,Z2807⟩,Z3877⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z6181 u83 83),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u118 Z1953 118),(R Z6969 u83 83),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z3103,(R (R Z7587 u83 83) u89 89),Z3103,Z3103⟩,Z5063⟩,⟨⟨Z1044,(R Z6424 u83 83),Z1044,Z1044⟩,⟨Z2188,(R Z7181 u75 75),Z2188,Z2188⟩,⟨Z3437,Z7765,Z3437,Z3437⟩,Z5265⟩,⟨⟨(R (R Z1409 u75 75) u89 89),Z6729,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2432 112),(R (R Z7324 u75 75) u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3672,Z5584⟩⟩,⟨⟨⟨Z374,Z6016,Z374,Z374⟩,⟨(R u96 Z1656 96),Z6859,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u121 (R u113 Z2921 113) 121),Z7473,(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩,Z4767⟩,⟨⟨Z721,(R Z6238 u75 75),Z721,Z721⟩,⟨(R u99 Z2015 99),Z7010,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z3181,(R Z7617 u83 83),Z3181,Z3181⟩,Z5104⟩,⟨⟨Z1163,(R Z6492 u85 85),Z1163,Z1163⟩,⟨(R u112 Z2269 112),(R Z7220 u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3495,Z5330⟩,⟨⟨Z1475,(R Z6753 u89 89),Z1475,Z1475⟩,⟨(R u112 Z2477 112),(R (R Z7343 u75 75) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3758,Z5690⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z5749,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u32 Z1523 32),(R Z6780 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2673,(R Z7386 u75 75),Z2673,Z2673⟩,Z3829⟩,⟨⟨(R u66 Z503 66),Z6098,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨Z1834,Z6907,Z1834,Z1834⟩,⟨Z2999,(R Z7511 u85 85),Z2999,Z2999⟩,Z4863⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6292 u75 75),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u112 Z2073 112),(R Z7084 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7663 u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5167⟩,⟨⟨Z1255,Z6620,Z1255,Z1255⟩,⟨Z2342,Z7250,Z2342,Z2342⟩,Z3559,Z5528⟩⟩,⟨⟨⟨(R u66 Z183 66),Z5852,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u32 Z1580 32),(R Z6810 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R Z7412 u83 83) u89 89),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3863⟩,⟨⟨(R Z614 u75 75),Z6144,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1899,Z6939,Z1899,Z1899⟩,⟨(R u121 Z3038 121),(R (R Z7572 u83 83) u85 85),(R u121 Z3038 121),(R u121 Z3038 121)⟩,Z5007⟩,⟨⟨Z990,Z6346,Z990,Z990⟩,⟨Z2164,(R Z7121 u89 89),Z2164,Z2164⟩,⟨Z3378,(R Z7706 u89 89),Z3378,Z3378⟩,Z5230⟩,⟨⟨(R Z1357 u89 89),Z6713,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u112 Z2385 112),(R (R Z7307 u75 75) u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3637,Z5567⟩⟩,⟨⟨⟨Z300,Z5956,Z300,Z300⟩,⟨(R u96 Z1643 96),(R Z6831 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2823,(R Z7437 u89 89),Z2823,Z2823⟩,Z3881⟩,⟨⟨Z671,(R Z6192 u89 89),Z671,Z671⟩,⟨(R u118 Z1967 118),(R Z6974 u85 85),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z3109,(R Z7593 u83 83),Z3109,Z3109⟩,Z5067⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z6444 u83 83),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u99 Z2217 99),Z7188,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3449,Z7804,Z3449,Z3449⟩,Z5272⟩,⟨⟨(R u32 Z1419 32),(R Z6735 u83 83),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2456 48),(R (R Z7329 u75 75) u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3684,Z5601⟩⟩,⟨⟨⟨Z380,Z6026,Z380,Z380⟩,⟨Z1723,Z6865,Z1723,Z1723⟩,⟨(R u121 (R u113 Z2933 113) 121),Z7486,(R u121 (R u113 Z2933 113) 121),(R u121 (R u113 Z2933 113) 121)⟩,Z4779⟩,⟨⟨Z737,(R (R Z6244 u75 75) u83 83),Z737,Z737⟩,⟨(R u99 Z2021 99),(R Z7053 u75 75),(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z3207,(R Z7629 u83 83),Z3207,Z3207⟩,Z5122⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z6512 u89 89),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2295,(R Z7226 u83 83),Z2295,Z2295⟩,Z3510,Z5353⟩,⟨⟨Z1481,Z6758,Z1481,Z1481⟩,⟨(R u112 Z2483 112),(R (R Z7349 u75 75) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3762,Z5701⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5754,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u32 Z1533 32),Z6792,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7395 u75 75),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3842⟩,⟨⟨Z518,Z6110,Z518,Z518⟩,⟨(R u99 Z1845 99),(R Z6917 u75 75),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z3018,(R Z7521 u89 89),Z3018,Z3018⟩,Z4904⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6299 u83 83),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7096 u83 83) u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7670 u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5183⟩,⟨⟨Z1307,Z6640,Z1307,Z1307⟩,⟨(R u48 Z2349 48),Z7289,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3589,Z5537⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5866,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1606 96),(R Z6816 u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z7417 u83 83),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3869⟩,⟨⟨Z621,Z6158,Z621,Z621⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6956,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z3052,(R (R Z7577 u83 83) u85 85),Z3052,Z3052⟩,Z5053⟩,⟨⟨Z999,Z6392,Z999,Z999⟩,⟨Z2172,Z7145,Z2172,Z2172⟩,⟨Z3395,(R Z7711 u89 89),Z3395,Z3395⟩,Z5253⟩,⟨⟨Z1364,(R Z6718 u83 83),Z1364,Z1364⟩,⟨(R u48 Z2403 48),(R Z7312 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3654,Z5571⟩⟩,⟨⟨⟨Z310,Z5970,Z310,Z310⟩,⟨(R u96 Z1647 96),(R Z6836 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7442 u89 89),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z4736⟩,⟨⟨Z679,Z6203,Z679,Z679⟩,⟨Z1992,(R Z6981 u85 85),Z1992,Z1992⟩,⟨(R Z3131 u57 57),(R Z7605 u83 83),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z5071⟩,⟨⟨(R Z1119 u54 54),(R Z6463 u85 85),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u48 Z2247 48),Z7201,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3455,Z7851,Z3455,Z3455⟩,Z5293⟩,⟨⟨(R u32 Z1430 32),Z6741,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2462 48),(R (R Z7333 u75 75) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3704,Z5658⟩⟩,⟨⟨⟨Z459,Z6036,Z459,Z459⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6880,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2958,(R Z7491 u83 83),Z2958,Z2958⟩,Z4819⟩,⟨⟨Z747,(R (R Z6252 u75 75) u89 89),Z747,Z747⟩,⟨(R u48 Z2038 48),(R (R Z7057 u75 75) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3228,(R (R Z7633 u85 85) u89 89),Z3228,Z3228⟩,Z5138⟩,⟨⟨(R u32 Z1203 32),(R Z6530 u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2313,(R Z7231 u85 85),Z2313,Z2313⟩,Z3517,Z5368⟩,⟨⟨Z1485,Z6763,Z1485,Z1485⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7354 u75 75),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3767,Z5707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z5732,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R Z1515 u89 89),(R (R Z6768 u75 75) u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2648,(R Z7370 u75 75),Z2648,Z2648⟩,Z3793⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6048,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1759 u97 97) u114 114),Z6891,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u121 Z2978 121),(R Z7498 u83 83),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4850⟩,⟨⟨Z777,(R Z6272 u75 75),Z777,Z777⟩,⟨(R u48 Z2047 48),(R Z7066 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3251,(R Z7644 u85 85),Z3251,Z3251⟩,Z5144⟩,⟨⟨(R u32 Z1219 32),Z6560,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2328,(R Z7240 u89 89),Z2328,Z2328⟩,Z3528,Z5508⟩⟩,⟨⟨⟨(R u3 Z146 3),Z5796,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u32 Z1573 32),Z6798,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u49 Z2698 49),Z7401,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3854⟩,⟨⟨Z531,(R Z6124 u85 85),Z531,Z531⟩,⟨(R u99 Z1853 99),(R Z6922 u75 75),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u121 Z3026 121),Z7551,(R u121 Z3026 121),(R u121 Z3026 121)⟩,Z4926⟩,⟨⟨(R u66 Z926 66),Z6322,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨Z2136,(R Z7103 u83 83),Z2136,Z2136⟩,⟨Z3328,(R Z7689 u89 89),Z3328,Z3328⟩,Z5192⟩,⟨⟨Z1327,Z6668,Z1327,Z1327⟩,⟨(R u48 Z2361 48),(R Z7297 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3617,Z5547⟩⟩,⟨⟨⟨Z267,Z5875,Z267,Z267⟩,⟨(R u32 Z1629 32),(R Z6822 u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2796,(R (R Z7423 u85 85) u89 89),Z2796,Z2796⟩,Z3874⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6170 u75 75),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R Z1948 u54 54),(R Z6964 u83 83),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z3077,(R (R Z7584 u83 83) u89 89),Z3077,Z3077⟩,Z5060⟩,⟨⟨(R Z1037 u83 83),(R Z6412 u83 83),(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z2185,(R (R Z7175 u75 75) u83 83),Z2185,Z2185⟩,⟨Z3433,(R Z7732 u89 89),Z3433,Z3433⟩,Z5262⟩,⟨⟨Z1380,Z6724,Z1380,Z1380⟩,⟨(R u48 Z2411 48),(R (R (R Z7320 u75 75) u83 83) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3666,Z5580⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z6004,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1653 96),Z6847,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2866 u54 54),Z7451,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z4757⟩,⟨⟨Z697,Z6224,Z697,Z697⟩,⟨(R u99 Z2004 99),(R Z6989 u89 89),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z3165,(R Z7611 u83 83),Z3165,Z3165⟩,Z5097⟩,⟨⟨Z1152,(R Z6484 u85 85),Z1152,Z1152⟩,⟨(R u48 Z2259 48),(R (R Z7216 u83 83) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3489,Z5306⟩,⟨⟨(R u96 Z1452 96),Z6750,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2471 48),(R (R Z7340 u75 75) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3735,Z5671⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z5745,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u32 Z1520 32),(R Z6775 u75 75),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7375 u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3826⟩,⟨⟨(R u66 Z500 66),Z6088,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R Z6904 u83 83),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨Z2988,(R Z7502 u85 85),Z2988,Z2988⟩,Z4855⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6284 u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u112 Z2061 112),Z7079,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3262,(R Z7651 u85 85),Z3262,Z3262⟩,Z5150⟩,⟨⟨(R u96 Z1236 96),Z6606,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2339,(R Z7245 u89 89),Z2339,Z2339⟩,Z3553,Z5524⟩⟩,⟨⟨⟨Z159,Z5838,Z159,Z159⟩,⟨(R u32 Z1577 32),(R (R Z6806 u83 83) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u118 Z2775 118),Z7408,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3860⟩,⟨⟨Z588,Z6132,Z588,Z588⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6931 u75 75),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z3032,(R (R Z7568 u83 83) u85 85),Z3032,Z3032⟩,Z4984⟩,⟨⟨(R u3 Z953 3),Z6338,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z2156,(R (R Z7107 u85 85) u89 89),Z2156,Z2156⟩,⟨Z3337,(R Z7694 u89 89),Z3337,Z3337⟩,Z5213⟩,⟨⟨(R Z1354 u89 89),Z6700,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u112 Z2375 112),(R Z7304 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3632,Z5559⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5943,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R u32 Z1638 32),(R Z6827 u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R Z2813 u51 51),(R Z7432 u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3878⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6183 u83 83),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1955,(R Z6970 u83 83),Z1955,Z1955⟩,⟨Z3104,(R Z7589 u83 83),Z3104,Z3104⟩,Z5064⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z6428 u83 83),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z2189,(R Z7184 u75 75),Z2189,Z2189⟩,⟨Z3439,Z7797,Z3439,Z3439⟩,Z5266⟩,⟨⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z6730,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨(R u112 Z2433 112),(R (R Z7325 u75 75) u83 83),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3675,Z5585⟩⟩,⟨⟨⟨Z377,Z6018,Z377,Z377⟩,⟨(R u96 Z1657 96),Z6860,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u121 (R u113 Z2924 113) 121),Z7476,(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩,Z4769⟩,⟨⟨Z723,(R (R Z6241 u75 75) u83 83),Z723,Z723⟩,⟨(R u99 Z2016 99),Z7012,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R Z3182 u54 54),(R Z7622 u83 83),(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z5108⟩,⟨⟨Z1164,(R Z6496 u89 89),Z1164,Z1164⟩,⟨(R u112 Z2273 112),(R Z7223 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3496,Z5336⟩,⟨⟨Z1476,Z6754,Z1476,Z1476⟩,⟨(R u112 Z2479 112),(R (R Z7345 u75 75) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3759,Z5692⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5750,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u32 Z1530 32),Z6783,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2674,(R Z7392 u75 75),Z2674,Z2674⟩,Z3830⟩,⟨⟨Z504,Z6102,Z504,Z504⟩,⟨(R Z1839 u35 35),Z6910,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z3005,(R Z7512 u89 89),Z3005,Z3005⟩,Z4875⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6294,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2083,Z7087,Z2083,Z2083⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7664 u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5172⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6624,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2343,Z7251,Z2343,Z2343⟩,Z3560,Z5529⟩⟩,⟨⟨⟨Z185,Z5859,Z185,Z185⟩,⟨(R u32 Z1581 32),(R Z6811 u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z7413 u83 83),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3864⟩,⟨⟨(R Z616 u75 75),Z6148,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6944,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u121 Z3041 121),(R (R Z7574 u83 83) u85 85),(R u121 Z3041 121),(R u121 Z3041 121)⟩,Z5010⟩,⟨⟨Z991,Z6348,Z991,Z991⟩,⟨Z2167,(R Z7124 u89 89),Z2167,Z2167⟩,⟨Z3392,(R Z7708 u89 89),Z3392,Z3392⟩,Z5236⟩,⟨⟨(R Z1358 u89 89),Z6714,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u112 Z2386 112),(R (R Z7308 u75 75) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3639,Z5568⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5960,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u96 Z1644 96),(R Z6832 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2833,(R Z7438 u89 89),Z2833,Z2833⟩,Z3885⟩,⟨⟨Z676,Z6194,Z676,Z676⟩,⟨(R u118 Z1969 118),(R Z6975 u85 85),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3115,(R Z7594 u83 83),Z3115,Z3115⟩,Z5068⟩,⟨⟨Z1095,(R Z6448 u83 83),Z1095,Z1095⟩,⟨(R u99 Z2226 99),(R Z7189 u83 83),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3451,Z7814,Z3451,Z3451⟩,Z5280⟩,⟨⟨(R u32 Z1420 32),(R Z6736 u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2457 48),(R (R Z7330 u75 75) u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3697,Z5603⟩⟩,⟨⟨⟨Z403,Z6030,Z403,Z403⟩,⟨(R (R Z1734 u2 2) u33 33),Z6866,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u121 (R u113 Z2936 113) 121),Z7488,(R u121 (R u113 Z2936 113) 121),(R u121 (R u113 Z2936 113) 121)⟩,Z4785⟩,⟨⟨Z738,(R (R Z6245 u75 75) u85 85),Z738,Z738⟩,⟨(R u99 Z2022 99),(R Z7054 u75 75),(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨Z3211,(R Z7630 u83 83),Z3211,Z3211⟩,Z5127⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z6520 u89 89),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2310,(R (R Z7227 u85 85) u89 89),Z2310,Z2310⟩,Z3512,Z5359⟩,⟨⟨Z1482,Z6760,Z1482,Z1482⟩,⟨(R u112 Z2484 112),(R (R Z7350 u75 75) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3763,Z5702⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5769,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1534 32),(R Z6793 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2679 u115 115),(R Z7396 u75 75),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3847⟩,⟨⟨Z519,Z6116,Z519,Z519⟩,⟨(R u99 Z1846 99),(R Z6918 u75 75),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7523,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4906⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6302 u85 85),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7097 u83 83),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7672 u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5184⟩,⟨⟨Z1315,Z6644,Z1315,Z1315⟩,⟨(R u48 Z2350 48),(R Z7293 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3613,Z5538⟩⟩,⟨⟨⟨Z247,Z5867,Z247,Z247⟩,⟨(R u96 Z1607 96),(R Z6817 u83 83),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2787,(R Z7419 u83 83),Z2787,Z2787⟩,Z3870⟩,⟨⟨Z622,Z6160,Z622,Z622⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6959 u83 83) u85 85),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z3054,(R (R Z7578 u83 83) u89 89),Z3054,Z3054⟩,Z5056⟩,⟨⟨Z1005,(R (R Z6401 u83 83) u85 85),Z1005,Z1005⟩,⟨Z2176,Z7167,Z2176,Z2176⟩,⟨Z3397,(R Z7714 u89 89),Z3397,Z3397⟩,Z5258⟩,⟨⟨Z1371,(R Z6719 u85 85),Z1371,Z1371⟩,⟨(R u48 Z2404 48),(R Z7313 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3658,Z5574⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z5978 u83 83),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1648 96),(R Z6838 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7443 u89 89),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z4740⟩,⟨⟨Z680,Z6208,Z680,Z680⟩,⟨Z1993,(R Z6982 u89 89),Z1993,Z1993⟩,⟨(R u121 Z3132 121),(R Z7606 u83 83),(R u121 Z3132 121),(R u121 Z3132 121)⟩,Z5072⟩,⟨⟨(R Z1121 u54 54),(R Z6464 u85 85),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u48 Z2248 48),(R Z7202 u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3456,Z5298⟩,⟨⟨(R u32 Z1431 32),Z6744,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2465 48),(R (R Z7335 u75 75) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3706,Z5661⟩⟩,⟨⟨⟨Z471,(R Z6038 u75 75),Z471,Z471⟩,⟨Z1749,Z6883,Z1749,Z1749⟩,⟨Z2959,(R Z7493 u83 83),Z2959,Z2959⟩,Z4827⟩,⟨⟨Z748,(R Z6254 u75 75),Z748,Z748⟩,⟨(R u48 Z2039 48),(R Z7060 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3234,(R (R Z7635 u85 85) u89 89),Z3234,Z3234⟩,Z5139⟩,⟨⟨(R u32 Z1209 32),(R Z6532 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2314,(R Z7234 u85 85),Z2314,Z2314⟩,Z3521,Z5414⟩,⟨⟨Z1486,(R Z6764 u75 75),Z1486,Z1486⟩,⟨Z2628,(R Z7355 u75 75),Z2628,Z2628⟩,Z3769,Z5710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z5733,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R Z1516 u85 85),(R Z6769 u75 75),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7371 u75 75),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3794⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z6050 u83 83),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u99 Z1796 99),Z6897,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u121 Z2982 121),(R Z7499 u83 83),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4852⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6278 u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u48 Z2048 48),(R Z7067 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3258,(R Z7645 u85 85),Z3258,Z3258⟩,Z5145⟩,⟨⟨(R u32 Z1221 32),Z6564,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2332,(R Z7241 u89 89),Z2332,Z2332⟩,Z3531,Z5514⟩⟩,⟨⟨⟨(R u3 Z150 3),Z5816,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨(R u32 Z1574 32),Z6799,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u49 Z2699 49),Z7403,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3855⟩,⟨⟨(R u3 Z532 3),(R Z6126 u89 89),(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u99 Z1854 99),(R Z6924 u75 75),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u121 Z3028 121),Z7562,(R u121 Z3028 121),(R u121 Z3028 121)⟩,Z4932⟩,⟨⟨Z941,Z6324,Z941,Z941⟩,⟨Z2144,(R Z7104 u83 83),Z2144,Z2144⟩,⟨Z3331,(R Z7690 u89 89),Z3331,Z3331⟩,Z5197⟩,⟨⟨Z1330,Z6672,Z1330,Z1330⟩,⟨(R u48 Z2362 48),(R Z7299 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3618,Z5548⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5879,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1632 32),(R Z6823 u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2797,(R Z7427 u85 85),Z2797,Z2797⟩,Z3875⟩,⟨⟨Z648,Z6174,Z648,Z648⟩,⟨(R Z1950 u54 54),(R Z6967 u83 83),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z3078,(R (R Z7585 u83 83) u89 89),Z3078,Z3078⟩,Z5061⟩,⟨⟨(R Z1040 u83 83),(R Z6418 u83 83),(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z2186,(R (R Z7176 u75 75) u85 85),Z2186,Z2186⟩,⟨Z3434,Z7750,Z3434,Z3434⟩,Z5263⟩,⟨⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z6725,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R u112 Z2428 112),(R (R (R Z7321 u75 75) u83 83) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3668,Z5581⟩⟩,⟨⟨⟨Z354,Z6008,Z354,Z354⟩,⟨(R u96 Z1654 96),Z6856,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u118 Z2867 118),Z7470,(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z4761⟩,⟨⟨Z702,Z6230,Z702,Z702⟩,⟨(R u99 Z2010 99),(R Z6991 u89 89),(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R Z3179 u54 54),(R Z7614 u83 83),(R Z3179 u54 54),(R Z3179 u54 54)⟩,Z5100⟩,⟨⟨Z1160,(R Z6488 u85 85),Z1160,Z1160⟩,⟨(R u48 Z2260 48),(R Z7217 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3491,Z5309⟩,⟨⟨(R u96 Z1457 96),(R Z6751 u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2475 112),(R (R Z7341 u75 75) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3739,Z5683⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5746,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u32 Z1521 32),(R Z6777 u75 75),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2671,(R Z7376 u75 75),Z2671,Z2671⟩,Z3827⟩,⟨⟨Z501,Z6090,Z501,Z501⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R Z6905 u85 85),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨Z2991,(R Z7504 u85 85),Z2991,Z2991⟩,Z4857⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6288 u75 75),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u112 Z2064 112),(R Z7082 u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3264,(R Z7660 u85 85),Z3264,Z3264⟩,Z5152⟩,⟨⟨(R u96 Z1238 96),Z6608,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2340,(R Z7247 u89 89),Z2340,Z2340⟩,Z3555,Z5525⟩⟩,⟨⟨⟨Z160,Z5840,Z160,Z160⟩,⟨(R u32 Z1578 32),(R (R Z6807 u83 83) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u118 Z2776 118),Z7410,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3861⟩,⟨⟨Z590,Z6138,Z590,Z590⟩,⟨(R (R Z1896 u5 5) u33 33),Z6932,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z3035,(R (R Z7570 u83 83) u85 85),Z3035,Z3035⟩,Z5001⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6340,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z2159,(R Z7117 u85 85),Z2159,Z2159⟩,⟨Z3339,(R Z7696 u89 89),Z3339,Z3339⟩,Z5217⟩,⟨⟨(R Z1355 u89 89),Z6708,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2376 112),(R Z7305 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3633,Z5563⟩⟩,⟨⟨⟨Z293,Z5951,Z293,Z293⟩,⟨(R u32 Z1640 32),(R Z6828 u85 85),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2821,(R Z7433 u85 85),Z2821,Z2821⟩,Z3879⟩,⟨⟨(R Z668 u69 69),(R Z6186 u85 85),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u118 Z1956 118),(R (R Z6971 u85 85) u89 89),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z3105,(R Z7590 u83 83),Z3105,Z3105⟩,Z5065⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z6436 u83 83),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z2201,(R Z7186 u75 75),Z2201,Z2201⟩,⟨Z3445,Z7799,Z3445,Z3445⟩,Z5267⟩,⟨⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z6731,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨(R u112 Z2435 112),(R (R Z7326 u75 75) u83 83),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3677,Z5586⟩⟩,⟨⟨⟨Z378,Z6020,Z378,Z378⟩,⟨(R u96 Z1658 96),Z6861,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u121 (R u113 Z2927 113) 121),Z7483,(R u121 (R u113 Z2927 113) 121),(R u121 (R u113 Z2927 113) 121)⟩,Z4773⟩,⟨⟨Z735,(R (R Z6242 u75 75) u83 83),Z735,Z735⟩,⟨Z2019,Z7021,Z2019,Z2019⟩,⟨(R Z3184 u54 54),(R Z7627 u83 83),(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z5110⟩,⟨⟨Z1167,(R Z6504 u89 89),Z1167,Z1167⟩,⟨(R u112 Z2274 112),(R Z7224 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3500,Z5337⟩,⟨⟨Z1479,Z6756,Z1479,Z1479⟩,⟨(R u112 Z2480 112),(R (R Z7346 u75 75) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3760,Z5697⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5751,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u32 Z1531 32),Z6786,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7393 u75 75),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3831⟩,⟨⟨(R Z508 u73 73),Z6104,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R Z1843 u35 35),Z6914,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z3006,(R Z7515 u89 89),Z3006,Z3006⟩,Z4900⟩,⟨⟨Z883,(R Z6297 u83 83),Z883,Z883⟩,⟨(R (R Z2105 u9 9) u33 33),Z7094,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7666 u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5173⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6628,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2344,Z7269,Z2344,Z2344⟩,Z3561,Z5530⟩⟩,⟨⟨⟨Z186,Z5862,Z186,Z186⟩,⟨(R u32 Z1582 32),(R Z6814 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z7415 u83 83),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3866⟩,⟨⟨Z617,Z6154,Z617,Z617⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6946 u83 83),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z3044,(R (R Z7575 u83 83) u85 85),Z3044,Z3044⟩,Z5011⟩,⟨⟨Z992,Z6380,Z992,Z992⟩,⟨Z2169,(R Z7126 u89 89),Z2169,Z2169⟩,⟨Z3393,(R Z7709 u89 89),Z3393,Z3393⟩,Z5242⟩,⟨⟨Z1359,(R Z6715 u75 75),Z1359,Z1359⟩,⟨(R u112 Z2389 112),(R (R Z7309 u75 75) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3641,Z5569⟩⟩,⟨⟨⟨Z308,Z5964,Z308,Z308⟩,⟨(R u96 Z1645 96),(R Z6833 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7440 u89 89),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3886⟩,⟨⟨Z677,Z6201,Z677,Z677⟩,⟨Z1972,(R Z6976 u85 85),Z1972,Z1972⟩,⟨Z3121,(R Z7595 u83 83),Z3121,Z3121⟩,Z5069⟩,⟨⟨Z1101,(R Z6454 u85 85),Z1101,Z1101⟩,⟨(R u99 Z2229 99),Z7195,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3452,Z7829,Z3452,Z3452⟩,Z5287⟩,⟨⟨(R u32 Z1425 32),(R Z6737 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2458 48),(R (R Z7331 u75 75) u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3701,Z5649⟩⟩,⟨⟨⟨Z404,Z6032,Z404,Z404⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6867,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u121 (R Z2942 u89 89) 121),(R (R Z7489 u83 83) u85 85),(R u121 (R Z2942 u89 89) 121),(R u121 (R Z2942 u89 89) 121)⟩,Z4802⟩,⟨⟨Z739,(R (R Z6246 u75 75) u85 85),Z739,Z739⟩,⟨Z2027,(R (R Z7055 u75 75) u83 83),Z2027,Z2027⟩,⟨Z3222,(R Z7631 u83 83),Z3222,Z3222⟩,Z5133⟩,⟨⟨(R Z1199 u83 83),(R Z6524 u89 89),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2311,(R Z7228 u85 85),Z2311,Z2311⟩,Z3514,Z5360⟩,⟨⟨Z1483,Z6761,Z1483,Z1483⟩,⟨(R u112 Z2485 112),(R (R Z7351 u75 75) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3764,Z5704⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5771,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u32 Z1535 32),(R Z6794 u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u49 Z2692 49),(R Z7397 u75 75),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3848⟩,⟨⟨Z522,(R Z6118 u83 83),Z522,Z522⟩,⟨(R u99 Z1847 99),(R (R Z6919 u75 75) u83 83),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7539,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4910⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6306 u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2110,(R Z7099 u83 83),Z2110,Z2110⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7677 u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5185⟩,⟨⟨Z1316,Z6650,Z1316,Z1316⟩,⟨(R u48 Z2351 48),(R (R Z7294 u75 75) u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3614,Z5539⟩⟩,⟨⟨⟨Z261,Z5870,Z261,Z261⟩,⟨(R u96 Z1608 96),(R (R Z6818 u85 85) u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2789,(R Z7420 u83 83),Z2789,Z2789⟩,Z3871⟩,⟨⟨Z628,Z6164,Z628,Z628⟩,⟨Z1924,(R (R Z6960 u83 83) u89 89),Z1924,Z1924⟩,⟨Z3055,(R (R Z7580 u83 83) u89 89),Z3055,Z3055⟩,Z5057⟩,⟨⟨Z1014,(R (R Z6402 u83 83) u85 85),Z1014,Z1014⟩,⟨Z2179,Z7168,Z2179,Z2179⟩,⟨Z3399,(R Z7717 u89 89),Z3399,Z3399⟩,Z5259⟩,⟨⟨Z1374,(R Z6720 u89 89),Z1374,Z1374⟩,⟨(R u48 Z2405 48),(R Z7316 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3660,Z5576⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z5982 u85 85),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1649 96),Z6840,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2840,Z7447,Z2840,Z2840⟩,Z4742⟩,⟨⟨Z693,Z6212,Z693,Z693⟩,⟨Z1997,(R Z6984 u89 89),Z1997,Z1997⟩,⟨(R u121 Z3150 121),(R Z7608 u83 83),(R u121 Z3150 121),(R u121 Z3150 121)⟩,Z5077⟩,⟨⟨(R u118 Z1140 118),(R Z6468 u85 85),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2249 48),(R Z7203 u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3460,Z5303⟩,⟨⟨(R u32 Z1432 32),Z6747,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2466 48),(R (R Z7336 u75 75) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3708,Z5662⟩⟩,⟨⟨⟨Z472,(R Z6040 u75 75),Z472,Z472⟩,⟨(R u66 Z1751 66),(R Z6885 u75 75),(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨Z2962,(R Z7494 u83 83),Z2962,Z2962⟩,Z4831⟩,⟨⟨Z749,(R Z6262 u75 75),Z749,Z749⟩,⟨(R u48 Z2041 48),(R Z7061 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3235,(R (R Z7636 u85 85) u89 89),Z3235,Z3235⟩,Z5140⟩,⟨⟨(R u32 Z1215 32),Z6548,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2315,(R Z7235 u85 85),Z2315,Z2315⟩,Z3522,Z5417⟩,⟨⟨Z1490,(R Z6765 u75 75),Z1490,Z1490⟩,⟨Z2645,(R Z7358 u75 75),Z2645,Z2645⟩,Z3771,Z5712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21792 ok21792)
