import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s14727 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 10067296278) (lf 2113542) (lf 2113542)) (lf 16980091053) (lf 16107815086) (lf 8043618181331607306286)) (node (node (lf 783713206245908618) (lf 8707745999584586399782) (lf 783713206245908618) (lf 783713206245908618)) (lf 119310502125765) (lf 3244301) (lf 747672312853348360)) (node (node (lf 52228882915343) (lf 999506) (lf 52228882915343) (lf 52228882915343)) (lf 16174948557) (lf 3342675) (lf 7231799294908138962958)) (node (lf 11745419407) (lf 14832853205) (lf 9150296715071022415900) (lf 11006148628))) (node (node (node (lf 2617368583) (lf 891820483057057818) (lf 2617368583) (lf 2617368583)) (lf 17114325151) (lf 8121147479) (lf 88520082333708)) (node (node (lf 7674638256168252833928) (lf 11141070886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 119860593516682) (lf 3277083) (lf 5534662810227242549260)) (node (lf 160531650773029) (lf 14497259716) (lf 3482023) (lf 7453367389375915655182)) (node (lf 12282405011) (lf 14967070879) (lf 7600896313666168111132) (lf 108859570569236))) (node (node (node (lf 756688309946753156) (lf 671770) (lf 756688309946753156) (lf 756688309946753156)) (lf 9445588753034933305504) (lf 114852675792889672121417788) (lf 1318994)) (node (node (lf 963857191877664914) (lf 13154304068) (lf 963857191877664914) (lf 963857191877664914)) (lf 130305886822541) (lf 3326251) (lf 7305649320498383061004)) (node (lf 11678318759) (lf 5973286937) (lf 3391869) (lf 78073110872078)) (node (lf 3825655833) (lf 1826977) (lf 9371927859933582409756) (lf 747680004065935382))) (node (node (node (lf 112709673787531) (lf 882795692421578788) (lf 112709673787531) (lf 112709673787531)) (lf 5839118407) (lf 3162371) (lf 74774978134024)) (node (node (lf 1270064574955225115) (lf 1062958371630317638) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 14966972619) (lf 3342663) (lf 909804098730672140)) (node (lf 7315234853) (lf 50033349713947) (lf 8043618164838932889616) (lf 10066509844)) (node (lf 12752224443) (lf 1639371844329504812) (lf 8043699237328807100446) (lf 107762206408726)))) (node (node (node (node (lf 9799024772) (lf 82471560331286) (lf 9799024772) (lf 9799024772)) (lf 4228243487) (lf 13577380161132188794928) (lf 9150566945342316298294)) (node (node (lf 927837191354310794) (lf 108862791794726) (lf 927837191354310794) (lf 927837191354310794)) (lf 972891882211819656) (lf 3490065) (lf 891787498513547272)) (node (node (lf 999903581619609750) (lf 8188248146) (lf 999903581619609750) (lf 999903581619609750)) (lf 16174948497) (lf 3375457) (lf 675618017350172686)) (node (lf 3288670225) (lf 14832804045) (lf 8043537106642709839900) (lf 91264968343572))) (node (node (node (lf 4765048839) (lf 107759924707354) (lf 4765048839) (lf 4765048839)) (lf 1056817) (lf 13872528070710259286072) (lf 88520082276364)) (node (node (lf 46732801155093) (lf 891820486278299716) (lf 46732801155093) (lf 46732801155093)) (lf 42336231399437) (lf 3490077) (lf 8707502790911056789516)) (node (lf 95119098552453) (lf 65426781003847) (lf 3309941) (lf 882783600478027790)) (node (lf 1532051) (lf 17114587343) (lf 9150422815860589019164) (lf 111058459639828))) (node (node (node (lf 900812294652559497) (lf 8187953178) (lf 900812294652559497) (lf 900812294652559497)) (lf 178125984563269) (lf 2089087) (lf 2105462)) (node (node (lf 13745439023113) (lf 909835981883523142) (lf 13745439023113) (lf 13745439023113)) (lf 8707854109071898132620) (lf 3375425) (lf 91268860657676)) (node (lf 22542605918217) (lf 14564384921) (lf 3506557) (lf 9530425358)) (node (lf 12416639145) (lf 1810593) (lf 8043564129339985739806) (lf 10066542614))) (node (node (node (lf 7527046280383705464964) (lf 909817290185850916) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12027664488512367419398) (lf 3260675) (lf 7453160220494521352200)) (node (node (lf 15944730714125) (lf 13556662346) (lf 15944730714125) (lf 15944730714125)) (lf 13893165199) (lf 3260747) (lf 76974001897484)) (node (lf 130304007577765) (lf 122060556427466) (lf 8043483061248158040088) (lf 90162369609748)) (node (lf 4094074909) (lf 132507057627309) (lf 8855419026968287068190) (lf 891795195094941718)))) (node (node (node (node (lf 11074117765) (lf 11006148634) (lf 11074117765) (lf 11074117765)) (lf 12819325103) (lf 68727597867093) (lf 7896161328929044070458)) (node (node (lf 26939175837705) (lf 111061815083046) (lf 26939175837705) (lf 26939175837705)) (lf 181424653697099) (lf 3211543) (lf 891787501197901832)) (node (node (lf 270365) (lf 999542) (lf 270365) (lf 270365)) (lf 185823505580115) (lf 3490145) (lf 78070828711950)) (node (lf 11879702673) (lf 6376087631) (lf 6862972507520915324956) (lf 91267384262676))) (node (node (node (lf 40133852274697) (lf 108857154650138) (lf 40133852274697) (lf 40133852274697)) (lf 1564849) (lf 69827377979451) (lf 1318938)) (node (node (lf 1237015) (lf 909834884787814468) (lf 1237015) (lf 1237015)) (lf 100344827939109294114897932) (lf 3227941) (lf 76973598736396)) (node (lf 98967322140804) (lf 119311441649815) (lf 3473785) (lf 891790799732785166)) (node (lf 12685058213) (lf 778321) (lf 7822338307344378200092) (lf 129749620506644))) (node (node (node (lf 111060205011083) (lf 8188231706) (lf 111060205011083) (lf 111060205011083)) (lf 116561924391109) (lf 1056895) (lf 76974940848136)) (node (node (lf 828750302635278472) (lf 13288226886) (lf 828750302635278472) (lf 828750302635278472)) (lf 43435743043599) (lf 3506497) (lf 7453376395475658784780)) (node (lf 97318121808009) (lf 14564270233) (lf 3473791) (lf 78073513803790)) (node (lf 12416622745) (lf 1712289) (lf 7527109338470707314718) (lf 738672807764066326))) (node (node (node (lf 1171471) (lf 1062939679261343780) (lf 1171471) (lf 1171471)) (lf 14362935495) (lf 3350935) (lf 891787497707880456)) (node (node (lf 51129237069837) (lf 13556957258) (lf 51129237069837) (lf 51129237069837)) (lf 5436448785) (lf 3490125) (lf 76974002176012)) (node (lf 846773498580074636) (lf 6241869901) (lf 7822338305145354944536) (lf 111055640674324)) (node (lf 8389107741) (lf 131957301805228) (lf 8043618178033072422952) (lf 909809593604456470)))) (node (node (node (node (lf 1543577607) (lf 91264968343578) (lf 1543577607) (lf 1543577607)) (lf 12819292319) (lf 1675407239156768852) (lf 9150566947541339553850)) (node (node (lf 79724190736521) (lf 91267653058598) (lf 79724190736521) (lf 79724190736521)) (lf 120410282221707) (lf 3473689) (lf 9127772168)) (node (lf 1319069) (lf 46734814781461) (lf 3244397) (lf 738668409717555214)) (node (lf 16174686381) (lf 8523603999) (lf 6863008536317934354460) (lf 107760058925076))) (node (node (node (lf 92918464454789) (lf 108859839004698) (lf 92918464454789) (lf 92918464454789)) (lf 1548449) (lf 1702429936633724986) (lf 107762945048644)) (node (node (lf 10256777044238889312262) (lf 107760059039812) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 112713566560397) (lf 3162411) (lf 675616915422625804)) (node (lf 2751782919) (lf 122060220711062) (lf 3244411) (lf 909805197839646734)) (node (lf 101717107859607) (lf 1827037) (lf 8043744272225569259548) (lf 999444))) (node (node (node (lf 42334217707533) (lf 747687703600218148) (lf 42334217707533) (lf 42334217707533)) (lf 1630279) (lf 2105599) (lf 891787497707831304)) (node (node (lf 50029859676187) (lf 13288505414) (lf 50029859676187) (lf 50029859676187)) (lf 114912858300559) (lf 3227973) (lf 891789699952721932)) (node (lf 19998916652) (lf 52232909905995) (lf 7822122127965194256400) (lf 747680004065902612)) (node (lf 16711622809) (lf 581671) (lf 9150422816960100646942) (lf 91269531746326))) (node (node (node (lf 25840603750407) (lf 11006853156) (lf 25840603750407) (lf 25840603750407)) (lf 44535120437257) (lf 3547567) (lf 90169080578056)) (node (node (lf 17044242358287) (lf 111058862653514) (lf 17044242358287) (lf 17044242358287)) (lf 14027448521) (lf 3195219) (lf 78070828662798)) (node (lf 3154436111) (lf 6241820701) (lf 7526983236581629083676) (lf 7919058964)) (node (lf 16980091067) (lf 16174932143) (lf 8043618180232095678508) (lf 10067001366))))) (node (node (node (node (node (lf 1138821) (lf 10067329046) (lf 1138821) (lf 1138821)) (lf 4228341791) (lf 17047339182) (lf 8043618184630142189620)) (node (node (lf 927828394321764490) (lf 882796794214907942) (lf 927828394321764490) (lf 927828394321764490)) (lf 110514274869385) (lf 3244303) (lf 107761266884616)) (node (node (lf 52231030431771) (lf 129750157590610) (lf 52231030431771) (lf 52231030431771)) (lf 14027432081) (lf 3473751) (lf 7453160223793056235534)) (node (lf 855780697969049742) (lf 14832853197) (lf 9297870667660967264284) (lf 882796790993436692))) (node (node (node (lf 4764852231) (lf 909834881834975258) (lf 4764852231) (lf 4764852231)) (lf 499769) (lf 8523800663) (lf 725157614727577612)) (node (node (lf 1237139) (lf 1062940779712708646) (lf 1237139) (lf 1237139)) (lf 1679437) (lf 3293467) (lf 7453124193896525578252)) (node (lf 160532187643941) (lf 14765695172) (lf 3506545) (lf 882783597793673230)) (node (lf 1499317) (lf 14967038159) (lf 7822257242551085383708) (lf 108859839004692))) (node (node (node (lf 900803498022609028) (lf 129749620506650) (lf 900803498022609028) (lf 900803498022609028)) (lf 1613893) (lf 114852675792886373586534460) (lf 2105426)) (node (node (lf 963870386017198226) (lf 13154336836) (lf 963870386017198226) (lf 963870386017198226)) (lf 8707854109071898132676) (lf 3457325) (lf 738667310205927436)) (node (lf 12215189671) (lf 8120901657) (lf 3416479) (lf 78073513525262)) (node (lf 3825541145) (lf 1810649) (lf 6862963501421172195358) (lf 891795194289274902))) (node (node (node (lf 112709673787525) (lf 107763145932836) (lf 112709673787525) (lf 112709673787525)) (lf 47834057990151) (lf 3195139) (lf 6124994647185017716744)) (node (node (lf 1270064576834273307) (lf 108859570946118) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 122609439694991) (lf 3457353) (lf 9395912716)) (node (lf 7315234829) (lf 67626072694811) (lf 7822338300747308433424) (lf 82471156891668)) (node (lf 4094124077) (lf 1639378441399271468) (lf 8043708244528061857822) (lf 882787998256103446)))) (node (node (node (node (lf 9463472261) (lf 747687700647411738) (lf 9463472261) (lf 9463472261)) (lf 8523341871) (lf 16175177937) (lf 8043681238323460374586)) (node (node (lf 1187857) (lf 8707755006783841157158) (lf 1187857) (lf 1187857)) (lf 972891882211803272) (lf 3522833) (lf 8707754990291166740488)) (node (node (lf 999903581619609742) (lf 15838658668) (lf 999903581619609742) (lf 999903581619609742)) (lf 50033618231379) (lf 3408225) (lf 675618017618608142)) (node (lf 7583703057) (lf 16980353237) (lf 6862963500321660567580) (lf 11140382740))) (node (node (node (lf 1122313) (lf 107760058925082) (lf 1122313) (lf 1122313)) (lf 96718788214909369626001440) (lf 17181909176) (lf 88520216166414)) (node (node (lf 1243039678521868309) (lf 891820486546735172) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 59928551710733) (lf 3359007) (lf 639588120819515404)) (node (lf 810742502202318980) (lf 47834326425623) (lf 3252619) (lf 108861181181966)) (node (lf 102266796671122) (lf 14966972575) (lf 9297996768450533867548) (lf 111058593857556))) (node (node (node (lf 9597722763) (lf 950298) (lf 9597722763) (lf 9597722763)) (lf 178126521434181) (lf 115457138711704186634616894) (lf 1319034)) (node (node (lf 84628054252200188107210772) (lf 111063962566726) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8707854107422429315212) (lf 3408193) (lf 747674512145039372)) (node (lf 97318121824421) (lf 14564368585) (lf 3539325) (lf 9530458126)) (node (lf 12416639129) (lf 1777873) (lf 8043591150937750011934) (lf 82471156924438))) (node (node (node (lf 7527046286980976582794) (lf 111061680865316) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 118211393167559) (lf 3293443) (lf 675614716399370248)) (node (node (lf 33537051025429) (lf 111058593923146) (lf 33537051025429) (lf 33537051025429)) (lf 8191291231262545068174) (lf 3293515) (lf 9396191244)) (node (lf 103915460010125) (lf 14765744330) (lf 6862900447727854010392) (lf 91262015455252)) (node (lf 8389107765) (lf 139104127393965) (lf 9150566932148176764958) (lf 108861718052886)))) (node (node (node (node (lf 13221601413) (lf 90168141053978) (lf 13221601413) (lf 13221601413)) (lf 12819325087) (lf 68727597867061) (lf 8043735281518988918842)) (node (node (lf 82209907429036952849072140) (lf 909818392381833254) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 181425459003467) (lf 3277079) (lf 111059801817096)) (node (node (lf 270361) (lf 8188248180) (lf 270361) (lf 270361)) (lf 185823505596499) (lf 3514795) (lf 78073110413326)) (node (lf 16174686383) (lf 8523604059) (lf 8043564128240474112028) (lf 91267652698132))) (node (node (node (lf 9740205143287027277830) (lf 13288128538) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 1564833) (lf 68727731871803) (lf 2105370)) (node (node (lf 17044108140551) (lf 909834885056249924) (lf 17044108140551) (lf 17044108140551)) (lf 130306155323595) (lf 3260709) (lf 76973732954124)) (node (lf 98967590576260) (lf 122609976533143) (lf 3506553) (lf 909805195557945358)) (node (lf 103366442524836) (lf 761937) (lf 8043699236229295472668) (lf 7919517716))) (node (node (node (lf 1155085) (lf 7231871364596804927524) (lf 1155085) (lf 1155085)) (lf 112163609419908) (lf 1056893) (lf 7231763262812585050120)) (node (node (lf 972878685320454294) (lf 108859436449862) (lf 972878685320454294) (lf 972878685320454294)) (lf 100948774286038799349235726) (lf 3522881) (lf 108861046964236)) (node (lf 828759099802173576) (lf 16711884953) (lf 7822104113566684741648) (lf 78073513820174)) (node (lf 16711622837) (lf 9445732885817342951584) (lf 7600896314765679738910) (lf 90170020102166))) (node (node (node (lf 25840603766799) (lf 90168141430820) (lf 25840603766799) (lf 25840603766799)) (lf 14362984647) (lf 3449251) (lf 9127018504)) (node (node (lf 85837127663781805736280076) (lf 13556990026) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 5436416017) (lf 3359055) (lf 78067070566414)) (node (lf 1062952877965025444) (lf 8389369947) (lf 9298140881439586730008) (lf 5503139860)) (node (lf 12685107381) (lf 138554371571884) (lf 7822230229749414133804) (lf 111060741341206)))) (node (node (node (node (lf 2617319431) (lf 11140382746) (lf 2617319431) (lf 2617319431)) (lf 17114325175) (lf 1675405039931916340) (lf 9298140900131284402234)) (node (node (lf 6493974569610265067656) (lf 129753513033766) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 119860593524939) (lf 3490073) (lf 9127804936)) (node (lf 1319065) (lf 64327135158293) (lf 3309933) (lf 90169483231246)) (node (lf 11879653521) (lf 14967070935) (lf 8043600157037493141532) (lf 909835981346619412))) (node (node (node (lf 110510650499205) (lf 111056177938458) (lf 110510650499205) (lf 110510650499205)) (lf 2105533) (lf 2072701) (lf 17248600134)) (node (node (lf 100615985488019) (lf 107760327475268) (lf 100615985488019) (lf 100615985488019)) (lf 130306960629963) (lf 3244331) (lf 675616917838544908)) (node (lf 3154436103) (lf 1777753) (lf 3277179) (lf 909805198242299918)) (node (lf 12819292327) (lf 1827033) (lf 8855419025868775440412) (lf 7919796244))) (node (node (node (lf 42334217805837) (lf 91270471270436) (lf 42334217805837) (lf 42334217805837)) (lf 47834058006599) (lf 2105597) (lf 909801896485748744)) (node (node (lf 50031738724379) (lf 13288521798) (lf 50031738724379) (lf 50031738724379)) (lf 14027448519) (lf 3260741) (lf 891789700221157388)) (node (lf 19998916654) (lf 67626341195859) (lf 8043483056850111528976) (lf 891795194289242132)) (node (lf 1531963) (lf 1941613) (lf 9297996769550045495326) (lf 8707610882799672016918))) (node (node (node (lf 43433863667727) (lf 7305793449980110340134) (lf 43433863667727) (lf 43433863667727)) (lf 48933166948361) (lf 3178761) (lf 7231871349203642138632)) (node (node (lf 34636696870935) (lf 15838576722) (lf 34636696870935) (lf 34636696870935)) (lf 16174948559) (lf 3227987) (lf 9529622542)) (node (lf 11879702695) (lf 8389369933) (lf 7600770212876601507868) (lf 8187494420)) (node (lf 12685058221) (lf 17114456239) (lf 9150539918246993887276) (lf 1062931982679949334))))) (node (node (node (node (node (lf 1204357) (lf 82471291879446) (lf 1204357) (lf 1204357)) (lf 8523341883) (lf 1974385) (lf 7822257256844736544822)) (node (node (lf 927837190414786698) (lf 882796794349125670) (lf 927837190414786698) (lf 927837190414786698)) (lf 119310502109321) (lf 3440913) (lf 882780301674709000)) (node (node (lf 86441664369572614550765582) (lf 129750291808338) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 16174948553) (lf 3490135) (lf 82472901722126)) (node (lf 3288719377) (lf 16980353243) (lf 9371657643955939688476) (lf 891803990382395412))) (node (node (node (lf 2617434119) (lf 107757643005978) (lf 2617434119) (lf 2617434119)) (lf 499761) (lf 8523800631) (lf 17248124940)) (node (node (lf 29139004497941) (lf 108864805060676) (lf 29139004497941) (lf 29139004497941)) (lf 44535388921925) (lf 3391773) (lf 639588118403596300)) (node (lf 160532187676709) (lf 120960776315076) (lf 3539313) (lf 107761669537806)) (node (lf 1482899) (lf 17114587351) (lf 8043618171436002656284) (lf 111056177938452))) (node (node (node (lf 900812294115631236) (lf 7785299994) (lf 900812294115631236) (lf 900812294115631236)) (lf 46734412161093) (lf 140754468700348) (lf 17248911468)) (node (node (lf 963870386419851410) (lf 107760059318340) (lf 963870386419851410) (lf 963870386419851410)) (lf 8117504253868195217548) (lf 3506477) (lf 90169349013516)) (node (lf 12215238823) (lf 14564384981) (lf 3441021) (lf 129751902421006)) (node (lf 8120639513) (lf 1810641) (lf 8043555122140730982430) (lf 909809593067192342))) (node (node (node (lf 6346382602072256233604) (lf 108862657576996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 5302181895) (lf 3227907) (lf 7231799291609604079624)) (node (node (lf 1270064576834289691) (lf 108859839381574) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 13893197967) (lf 3162443) (lf 1062926485121810444)) (node (lf 90673421238059478307602444) (lf 67626072629275) (lf 5829873772398985314328) (lf 82471291109396)) (node (lf 4094124061) (lf 139104396091597) (lf 7896161313535881281566) (lf 882787998524538902)))) (node (node (node (node (lf 11074084997) (lf 909817289648668698) (lf 11074084997) (lf 11074084997)) (lf 8523341855) (lf 16175177905) (lf 8043699252721969889338)) (node (node (lf 9346855575561) (lf 891803993872318502) (lf 9346855575561) (lf 9346855575561)) (lf 1663051) (lf 3178773) (lf 891787500795248648)) (node (node (lf 1318945) (lf 966772) (lf 1318945) (lf 1318945)) (lf 1522266157846528083) (lf 3440993) (lf 891790796242763790)) (node (lf 11879702701) (lf 14832803997) (lf 8043555121041219354652) (lf 1062940778772611092))) (node (node (node (lf 13745036271623) (lf 107760327360538) (lf 13745036271623) (lf 13745036271623)) (lf 1564861) (lf 140754200232120) (lf 90170758299668)) (node (node (lf 1243039680132481045) (lf 909834882371895364) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 59928820162573) (lf 3490079) (lf 747674506507747340)) (node (lf 98967590600869) (lf 65426781003799) (lf 3424633) (lf 891790799330131982)) (node (lf 1482805) (lf 17114587295) (lf 9371783744745506291740) (lf 111058862293012))) (node (node (node (lf 13624254603) (lf 966682) (lf 13624254603) (lf 13624254603)) (lf 178126521466949) (lf 14093889002893577273406) (lf 2105466)) (node (node (lf 84628054252200188107210760) (lf 909835984299442246) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 8707854109071898083468) (lf 3440961) (lf 882782498282045452)) (node (lf 101716168335525) (lf 14564368537) (lf 3359103) (lf 1062927585304739854)) (node (lf 16711622839) (lf 1777825) (lf 6863008537417445982238) (lf 82471559577622))) (node (node (node (lf 7527046286980775231620) (lf 909817292870205476) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 117661570236615) (lf 3318163) (lf 82472499068936)) (node (node (lf 51129237069845) (lf 111058862358602) (lf 51129237069845) (lf 51129237069845)) (lf 5436465225) (lf 3342667) (lf 9396207628)) (node (lf 130304812884133) (lf 14899962058) (lf 8043492068447412797464) (lf 107756703137812)) (node (lf 4094009373) (lf 138554573168844) (lf 9298140884738121613342) (lf 891795197510860822)))) (node (node (node (node (lf 13221798021) (lf 882796790993436698) (lf 13221798021) (lf 13221798021)) (lf 17114325179) (lf 66528305913909) (lf 8043744288718243676218)) (node (node (lf 82209907429036952849072136) (lf 11140743206) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 181425459019851) (lf 3408153) (lf 909801899438981128)) (node (lf 270353) (lf 1744981) (lf 3539297) (lf 78073513066510)) (node (lf 11879686313) (lf 6376087583) (lf 6862999529118679597084) (lf 107757643005972))) (node (node (node (lf 9740205152083120300038) (lf 108859436351514) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 2105535) (lf 69827243499579) (lf 90170758676516)) (node (node (lf 30238650343447) (lf 13154009156) (lf 30238650343447) (lf 30238650343447)) (lf 121509793849541) (lf 3309861) (lf 6124994649384040972300)) (node (lf 1368103) (lf 122060287959190) (lf 3187075) (lf 111060204470286)) (node (lf 1499191) (lf 1056849) (lf 8043708243428550230044) (lf 950292))) (node (node (node (lf 24740957921293) (lf 7305658340891777351716) (lf 24740957921293) (lf 24740957921293)) (lf 116561655931012) (lf 1056889) (lf 78074452492296)) (node (node (lf 972878685320454280) (lf 108859570667590) (lf 972878685320454280) (lf 972878685320454280)) (lf 12322848423588720590862) (lf 3547567) (lf 8707754992490189996044)) (node (lf 828759099802157192) (lf 1794139) (lf 5829873768000938803216) (lf 82465117093908)) (node (lf 12416524441) (lf 974919) (lf 8043618172535514284062) (lf 7453232285785140805654))) (node (node (node (lf 43432789811215) (lf 11006804004) (lf 43432789811215) (lf 43432789811215)) (lf 1646665) (lf 3482023) (lf 6125057697579801018376)) (node (node (lf 85837127663781805736230924) (lf 111058594201674) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 7583965201) (lf 3457359) (lf 738668406630416398)) (node (lf 1062952877965025420) (lf 6241869853) (lf 6346391615862070296604) (lf 213012)) (node (lf 12685107373) (lf 17114734799) (lf 9150395803058917769260) (lf 909809596020375574)))) (node (node (node (node (lf 4764803079) (lf 91267384262682) (lf 4764803079) (lf 4764803079)) (lf 12819226783) (lf 1675407238955171892) (lf 9371927876426256826426)) (node (node (lf 7674566190327676371080) (lf 11141021734) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 113263389532298) (lf 3522841) (lf 74774710485000)) (node (lf 1319057) (lf 64327135043605) (lf 3285391) (lf 7453232281387094294542)) (node (lf 16174686377) (lf 14967070927) (lf 7379535384781250838556) (lf 13288128532))) (node (node (node (lf 110512261177481) (lf 13556596762) (lf 110512261177481) (lf 110512261177481)) (lf 1515681) (lf 68727732084845) (lf 13557309514)) (node (node (lf 118209782210711) (lf 129755526299716) (lf 118209782210711) (lf 118209782210711)) (lf 130305886871693) (lf 3260715) (lf 891789696731136012)) (node (lf 100617059377319) (lf 5973401673) (lf 3309947) (lf 9530130446)) (node (lf 12282290327) (lf 1827025) (lf 9150566931048665137180) (lf 8188231700))) (node (node (node (lf 1207006484530069517) (lf 747687705881919524) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 5839069255) (lf 2105593) (lf 9126969352)) (node (node (lf 50031738740763) (lf 13288554566) (lf 50031738740763) (lf 50031738740763)) (lf 13893198023) (lf 3293509) (lf 111060070252556)) (node (lf 1417261) (lf 52232909840411) (lf 6862900443329807499280) (lf 909809593067159572)) (node (lf 4228341787) (lf 68726792233005) (lf 9371783745845017919518) (lf 747680009703178262))) (node (node (node (lf 9961593105864873598982) (lf 882796791933206566) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12101460473106039095304) (lf 3211529) (lf 91268592222216)) (node (node (lf 52228882915351) (lf 950354) (lf 52228882915351) (lf 52228882915351)) (lf 14027448465) (lf 3277139) (lf 78073110364174)) (node (lf 105015105872015) (lf 6241755165) (lf 8043492070646436053020) (lf 747687700647411732)) (node (lf 12685058205) (lf 17047617742) (lf 9298113870836938735660) (lf 82471291600918))))) (node (node (node (node (node (lf 1204363) (lf 82471560314902) (lf 1204363) (lf 1204363)) (lf 4228309023) (lf 13577380161132188794928) (lf 8043618185729653817398)) (node (node (lf 927837191354318991) (lf 882796794617561126) (lf 927837191354318991) (lf 927837191354318991)) (lf 7969930299079227113608) (lf 3457297) (lf 7453376393276635529224)) (node (node (lf 999887088878010510) (lf 129750560243794) (lf 999887088878010510) (lf 999887088878010510)) (lf 14027399313) (lf 3318163) (lf 675618017215954958)) (node (lf 3288702993) (lf 14832853149) (lf 6862945485923151052828) (lf 909818389160312852))) (node (node (node (lf 4764917767) (lf 13153894426) (lf 4764917767) (lf 4764917767)) (lf 466993) (lf 7986667575) (lf 88520082227212)) (node (node (lf 46731190542357) (lf 891820486144081988) (lf 46731190542357) (lf 46731190542357)) (lf 59928551710789) (lf 3473693) (lf 78074720927756)) (node (lf 99517413531813) (lf 1761367) (lf 3277173) (lf 8707745986390446866446)) (node (lf 1499283) (lf 14967038111) (lf 8855274910680699322396) (lf 13556596756))) (node (node (node (lf 900812294652502148) (lf 7919517722) (lf 900812294652502148) (lf 900812294652502148)) (lf 1459212463857270853) (lf 1153060608667254972) (lf 2105460)) (node (node (lf 1253401) (lf 107760327770180) (lf 1253401) (lf 1253401)) (lf 8707800064226900869260) (lf 3350935) (lf 7231871351402665394188)) (node (lf 1384489) (lf 14564384969) (lf 3473789) (lf 9530408974)) (node (lf 12416639157) (lf 2105565) (lf 6862972508620426952734) (lf 82468875223062))) (node (node (node (lf 7526974222789667537028) (lf 8707755005684329529380) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 5839052807) (lf 3252619) (lf 7305586267904576503816)) (node (node (lf 1286173) (lf 108859839397958) (lf 1286173) (lf 1286173)) (lf 14966972615) (lf 3244363) (lf 76973599244300)) (node (lf 97318390243469) (lf 14899970267) (lf 6862891440528599253016) (lf 82471559544852)) (node (lf 8389107771) (lf 139104396091565) (lf 8043735266125826129950) (lf 7453376400973216923670)))) (node (node (node (node (lf 13221568645) (lf 90165456699418) (lf 13221568645) (lf 13221568645)) (lf 12819325111) (lf 1153054011597390000) (lf 8043708259921224646714)) (node (node (lf 26939175854089) (lf 909818389697478694) (lf 26939175854089) (lf 26939175854089)) (lf 1486237360290627659) (lf 3277077) (lf 891787500929466376)) (node (node (lf 270367) (lf 999540) (lf 270367) (lf 270367)) (lf 185823237144659) (lf 3473761) (lf 909805195020681230)) (node (lf 11879702697) (lf 16980353229) (lf 9297933718055750565916) (lf 91267250044948))) (node (node (node (lf 22541666230281) (lf 909835981346619418) (lf 22541666230281) (lf 22541666230281)) (lf 1564857) (lf 69827377979483) (lf 91270269943828)) (node (node (lf 1243039680132513813) (lf 111063828348996) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 59928551661581) (lf 3178789) (lf 891789696731086860)) (node (lf 94569275629700) (lf 103367511432038939215052822) (lf 3449251) (lf 891790799464349710)) (node (lf 64324987297813) (lf 778333) (lf 8043681221830785957916) (lf 671764))) (node (node (node (lf 13624270987) (lf 999450) (lf 13624270987) (lf 13624270987)) (lf 117111747322053) (lf 140754602934462) (lf 7305541231908302716936)) (node (node (lf 84628054252200188107194376) (lf 909835984567877702) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1695823) (lf 3473729) (lf 107761535320076)) (node (lf 92919941079177) (lf 16711885001) (lf 3383707) (lf 78073245368334)) (node (lf 12416622761) (lf 2105553) (lf 7379535385880762466334) (lf 7453223278585886048278))) (node (node (node (lf 7527046286980976582788) (lf 11006525476) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 13826064583) (lf 3326211) (lf 675614718815289352)) (node (node (lf 33537051025421) (lf 13556940874) (lf 33537051025421) (lf 33537051025421)) (lf 5436465169) (lf 3457357) (lf 9396240396)) (node (lf 130303739076749) (lf 6241869909) (lf 8043618169236979400728) (lf 108856348983316)) (node (lf 8389107757) (lf 138554573168812) (lf 9371927861033094037534) (lf 891795197779296278)))) (node (node (node (node (lf 1006706695) (lf 909818389160312858) (lf 1006706695) (lf 1006706695)) (lf 12819292335) (lf 68727329169461) (lf 8855419042361449857082)) (node (node (lf 82209907429036952849055752) (lf 91267250405414) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 120410416455883) (lf 3424537) (lf 9127477256)) (node (lf 1319071) (lf 64327135158341) (lf 3178861) (lf 7453223274187839537166)) (node (lf 11879686289) (lf 6376054863) (lf 8043591149838238384156) (lf 13153894420))) (node (node (node (lf 9740205152083657170950) (lf 108859570569242) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1548465) (lf 1702428837122097210) (lf 17248583748)) (node (node (lf 47830836387863) (lf 1062957271447388228) (lf 47830836387863) (lf 47830836387863)) (lf 130305886871749) (lf 3326245) (lf 7305586270103599759372)) (node (lf 3154452519) (lf 118761685827734) (lf 3219847) (lf 8707773007988211138574)) (node (lf 12416639143) (lf 106390194915959185433296928) (lf 8043735265026314502172) (lf 966676))) (node (node (node (lf 42333143965709) (lf 7453232293481722200100) (lf 42333143965709) (lf 42333143965709)) (lf 116561924366468) (lf 1056881) (lf 747672307484491784)) (node (node (lf 32437673631771) (lf 108859839103046) (lf 32437673631771) (lf 32437673631771)) (lf 114912858300615) (lf 3178821) (lf 891789699818504204)) (node (lf 19998818348) (lf 67626206978131) (lf 6862891436130552741904) (lf 738672804676943892)) (node (lf 16711622825) (lf 974887) (lf 8855274911780210950174) (lf 747680007018823702))) (node (node (node (lf 43433863553039) (lf 11006820388) (lf 43433863553039) (lf 43433863553039)) (lf 40136939708425) (lf 3514795) (lf 738665111182671880)) (node (node (lf 120958896832669) (lf 111058862637130) (lf 120958896832669) (lf 120958896832669)) (lf 14027448525) (lf 3162451) (lf 909805195020632078)) (node (lf 1433647) (lf 8389369941) (lf 6862900449926877265948) (lf 7784841236)) (node (lf 12685107357) (lf 17114734767) (lf 9297969755648862617644) (lf 909809596288811030)))) (node (node (node (node (lf 1543626759) (lf 91267652698138) (lf 1543626759) (lf 1543626759)) (lf 17114325167) (lf 8523817079) (lf 9150539935839179931724)) (node (node (lf 7674638256168252850316) (lf 11141038118) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 119860459298954) (lf 3244315) (lf 74774978936840)) (node (lf 1351717) (lf 14765719765) (lf 3457393) (lf 91268994875406)) (node (lf 16174686353) (lf 17114587355) (lf 7527109337371195686940) (lf 108859436351508))) (node (node (node (lf 110512261243017) (lf 111058459639834) (lf 110512261243017) (lf 110512261243017)) (lf 1450145) (lf 68727732084829) (lf 17248632906)) (node (node (lf 819742003801809042) (lf 13154287684) (lf 819742003801809042) (lf 819742003801809042)) (lf 130306960629957) (lf 3309867) (lf 76971317084172)) (node (lf 100067236446375) (lf 8120901705) (lf 3342715) (lf 1062927584633438222)) (node (lf 105015642742935) (lf 2105567) (lf 9298140883638609985564) (lf 8188248084))) (node (node (node (lf 1207006484530167821) (lf 747687706284572708) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 4899528711) (lf 2105585) (lf 74774709698568)) (node (node (lf 1270046982769180699) (lf 1062958371496099910) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 113813078204559) (lf 3342661) (lf 909804098462236684)) (node (lf 3020201997) (lf 67626072694859) (lf 8043492064049366286352) (lf 82468875190292)) (node (lf 8254873627) (lf 1639378441600868396) (lf 8043681222930297585694) (lf 882787995840184342))) (node (node (node (lf 113810124955787) (lf 107763280150566) (lf 113810124955787) (lf 113810124955787)) (lf 114912455614661) (lf 3178765) (lf 747672312719130632)) (node (node (lf 34636696870927) (lf 966738) (lf 34636696870927) (lf 34636696870927)) (lf 14027432137) (lf 3293523) (lf 6124994650483552600078)) (node (lf 12819226791) (lf 8389369885) (lf 8855148809891132719132) (lf 909817289648668692)) (node (lf 16980091061) (lf 17047617710) (lf 9298276000423524368428) (lf 10067279894))))))
set_option maxRecDepth 524288 in
private def p14727 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x63412043018602103a4d7c3170f1d091e12384d909760a4416789af04e509de13b867293ab0bec13749d3803611ba264c4c90229274625d829293730f5c4dc4247848e09d413889af864e26ba4e7c30f139b09d4193827093970a8c12b49c987aa21924ddc2a7049901be23289ad097626ea035c06f000601aa4e3c2db1331269613789a504e112c6258891502b127161418270938705dc4c34995932a09324e0c4bf137f137427589bd849226ee4b8829093730f5444449b78026094a4dac3d710fd26ce1eb88949363135c12449af861e13ec27b84bb09ae0a444b882469283250418949ad932a09224d5c01908d126a614a89a7927e0c424d2c2e70669268e00b870093430c6c187497d86c225f24cfc93f0529267627e830e9337003c1418254933309fc1374663803a198a4cbc9310625265626b800082f305e40ab499386c20a4c18882a3062a095a4c8c147028504ae0a7812a931f005c23744938192006405c849308d1263600b846a931711bc2768290931305ec0a5814080bb023402e49878892100a4c2c2a7063209324c1c29513030c9c167827292ff0d841378271059e0c9c4bec295127e141a4bdc915095e256a4bcc01908d525de49984b492eb06040a0497385d209ba233c145028605dc0a3846692e309d4167826e88cf119c0ab496f863214624b6c017011a1194240805c92d706f40a24961802e19b24adc1210b5b055c29bc14702ee0502295c317061d149e00a82568a430054099451d86c225042834519861e145649b824c8a27100420283e08a0f0d841894505880e147c285438387060d9a243c113090d113600785ac8853114c4ad41eb88aa07aa088c455085103ce08880f288971144225411588a2113204bc115012d024e08a8092819f044c06740cb8226032a066c1130199110e22984428883114c220440788ae101a263c5130a0912b628984ac88df131c23744a38a0e128a27ac52109e913be29084ee89871484261450f8a3a149a250c51d0941123e28e848e8a1b14ac28c44818a56120223ec53708f90ede28a83b68a17143c1db45098a1a0eda268c50b076d133e28483b6845713441154461899e08aa000c461000111be237800088c7118c0004095822a0252082c10f0209257622d895c90e704744b0461d802a0952288c1150c39102622b840883fb0d2c0fe4213822e084a22ec2ff10e5028608e80a0813b047404e409b823a026a04fc11d013d042608b810881ab046c06a40d38236034a216c45d085910ae22e842a8217045c085444f88b2113a223c45b088d111622d844489a708ac1db851109a5135611584d509a525a6174827280d3012c04c806892cf003c144446988d20002281c4f50a42140a29dc51d0a752596319863f12c70d9414a4929837a031229fc4390a720c4a260c4c10872131c29f448380ea01dc2e4407d81f2007c03e80011252120a4b0c197013d257e17f838307a525761c5844492b707c422042c987720ef41644959868e0e8c17c83d289570edc255810481eb045402b837d01e9255e08881ed00aa03d2243c1c506860edc24380ca8913144c244461d83160bd404945c1801e0a0c12944a98a2612a22d6c283008d161630e85c10b5a03742c2461d92ae177406c861c92af036c06b85ee8a9f077c0ac452f82260dfc052854e892f14bc24b44cd899a08aa4aac113019e025c242c4970a5e121224dc5130935254e027800892a3117c22c83fc929f0a8c4a7454f83e203d20f5c41303d512ae25585088a630edc243c4970a5e143223ac475090d12ae2a784aa89172544091447988f2122a28fc4750a3d138e298852109c5049e09381b28a870134004440983160bd420441eb83d6110a2a0c5430a81254625a84dd8a0e137224ec4790939253e22f845b07d9163e18984fd800213f428e84688a6b245427d447b8192000401b8461070f14d423d4125835e0492143c35f0621084e109810a83df07bc0f381e30b1d07be2c581ef0b5507f617f828681ef0e1c0fe80f6831f063c09e815281ef046407b42eb831a05d2143c24f050d0a5e17c839d0a5a0bac1e98297129b0d2c12b494588be2512439c24f07120b12207c45f081d14b61c0838304ad132e265822a85d70be417583d2899313241154107822e041a175c28105d5144623c851488e711cc296447788ee14441db44f183de0dec1ee81650562131428984f0899313242a6c54f0a9921b6439836110d9252e188894981ca251e27d849f8a56127a4a2c305081d250e093815481a3046c06844e7849e0a2a248c4e709212496492815892830a4c49fc4bb09f512962a184a48a7313ec27fc52b0a7113ce2a784f288db0c4427f841d08da14a21efc3df0972145e29a851689271474249492b92560a5249ec4f902b511962328000927705e40ad492f809624ba238c471098113e625f846b800211b423544e78a6e13e225dc52b09cd119e25d812108ce12c225bc471096d24e600982b904ad24de26b84f6891b14d4246493581d2038a499c50709fd24c628e84fc925f004c00440af81d202ba257c535095d11fe29a847e925b0a4c495c00109ce24a62958464924f24841244925897e13ae28384ea92470a9c149492189ca135e29a84d6923f012c04c8084923b028c004491b800212bc29a8460923303a402f49178096002248ac52b0975) (q (ReplayFast.packedGroup 6 0xbd408d856f079a25541a181d30ad917a62fc8603023a158408d856f047a08fc015802f128617c22e6c119023a156c2d28631081e061c0c5858d07ce16ee08b81190b76035c2f4456d8c6215b430c45758c62045c08c85748adb045c08c856c8b3318c408b81190c0e173406c85988bbb062c203450583160bd428245bd809a0af414f44f989f2055a219c5bd086610c42f745bd8bba1752207c40f0c61144624e84791479103e207864a890f0b7431e418f841a08242c283f70c01045630783f90c01040e1cc811481e300ac017818f0be1032e08182f50316134c11580ed01e2122424d851101f2032a081c18b020511ee0c58343038a07c423d81038206040407e822b0912126c2de447b83e20dfc17a818b0686071426983b701fe03ec23c851101d2121a1a0c49b09120d0417941c383860624017822b08f6122451d42f380620bcc51ec0cf147703a404b447b805e062423d80ce947300ac144444b883e112a51ac3cd047a10b2207c3c10466113c2074a33822e046406e80db0866160a2f5c11d022e15740c585d68b53045c08c85d901b216a229dc117023214ea2b5c11d022e157417a82ef0bae0fd42e94567822e046408d856701b215aa2dec51101d2032a2b6c5bd01ae17aa239c0d706fe17b2228c1170232046c2b680d70ad1111e22a81c5068611cc088440f879208e4223811d022e04641e8823f0b0a28cc2ed856108a2062c2074451823216941e48239088e186c1bf81f1022e17541cc820d08a20f4411f8a37146a103e2078616946b043408d856f023a15841e6823d05ea134c1a18a34946f046c2b783cd047a071451ac42d0c3128ce08b8119086a10c42ba45db822e0464217853b8a76176a518c2b90026254414f89d5052e094a517c329134105ce11f8239023204740b94a2d84de09cc13a8327142904860af8120941f289c50741d383a610b2515c2b7053d28a6014846e944f09c417c8272944b08040c681709293262c1b18948944705bc50c82c10c7f0fc431f83f2944313b414a43ad875a113a50fc28104a9287618c83109437123c25945398016245a21bc3110a7210da4ffc317126e27fa266c43d08d912be08e811705be020a20ec43d063a06bc20e447b892e1332054c4d7095e092c0548122839f029c052847a838f073c0e3814283ff07ec0ff83f2943300440b7813293170d8c18940478082011c1838872890b008c168898a867307141a180cd090a025219bc33907760cda0c7c1c9031d285e1b18310834b0d2c1a2827082d70694099416982da05a4120416782ce05ac1204a15861e24de49b824a93ab013c16f829c8b5709ac2d589f1071218724a2c94513aa103a509c26f04e60d1c1454a1185ca0a720dfc1bf0289072e0e58142941f0a2c1384a0d84420eb408543a9873e113a10dc3a90435064e1fe84030326103a2d5c5ab074618741a283d2873b005412b829f13e20d2c1ce838105f20f4a2e1c26f04e60e6c2e14a0b874e27ba504c35f13512816006814f0595280e0c0814493af0e241e942cb825e07ec09842c785960f14163412b801a04aa4dbc1d5017d2606064803692bf0d7c4af4965865225f22e1c3470b85257e14a893f06250ad615a828107a525661d583ad080506560ca81f50481253e18e824a8c9b0c141444647823a046c006814f00811916280830e8c8724dc188463f802a07fc1f2895d04ad18ee1d381068c6f0a9c14840f386fe1504252844103be03ca319c3a50435021e04380bd874e02f410c81088437086c2274625856e0a720cfc19f0141171616089b6846b08d44eb45c3846a257a2d5c23512b10a5e11a829687a708d41e94241846a090222cc16108cd08d622c82348aeb280c2f6453b81b216aa28cc9330a51122e4bb831088f7122c1254235846a193208ac20d0229116e18b851887bb16cc2f080d70c190f3e2ba85c501b6170a1e3c09900850efe00c847a86d30a54167894f04e50c364c0830c847713fc48a815907ba10da11ac63f0c76116c3228965059e09cc1938a09046a08ec15182ab0c4a004c12b83150c86281418684fb09fe191a11dca090c7e14ec14942359412116c322863f079e0f1c1df823b046a0b0c31b82a70c6607841b481df0c19282631f83650c6525964b2853b8c7e13a429d864306be2814323c45b0c8a10dc21e8646940f077c0ad4a0583be18ca501c61b01ae16fa034c00b00d114261b0831088e711cc284492584ea092a286c92505250f8628683e093e7013c04445dd885e17724a8c04d05720a720b9c17300c919260068648929f0c9c1894649829e04ba22fc1af0245116e4a882cf129e27cc0bb845f08b613b4238864902ad253e22c863f129e0a42500c501134119260ae83ee8aa31544203445988b218ee31d83d50c91116622f845905ba0ff2260c4c102b5265e4cb84da93ff0c5c18640bb81760422268c54109a127f615183150a4d27ee1af831293f3057c25781208aa3147c2a849f7829e05024fac04d057a0a724f9c45f08b20ffa0e6c1cd085927c600a825293df087408549ed807e075406a49eb8112020c0c8c1910141199e00d80250ccd27a614583bd0669279e196849293cb150426549e3865a0c3a4f0c4f902b1017e074805f090211920dbc14d036e050a4efc3ab0215277600f806e93b711a425080e093b3042404449d783f6) (ReplayFast.packedGroup 6 0xdcc1b8853b07ca167a03ac02f031201d41db84790129024608e81190aae0f6c08683b305e2167c1f483e503de14ec26a854b088101ce08b811d0aba18c4207811900e617ac0c38185079e171c1f485d105e20fdc0484073805a045c08c857706ea04742ae806b0c62159c0e28455081e0f6c08680730b0a01dc04882f105ea0bbc2e885d70ba60fa41f283f9079e14ec2e381ed0882082c4f240918c6200b408b81190b0a01dc1c9857706ea01ac2b3834308aa103c1ed810d04720f2423b85490852111429d407784720f2422285da80e700b408b81190aee0dd403586310ace07141a18455081e01cc08b81190aee04742ae83cd021a0f4404785d707ea15ac1fb85d3099e0edc2e384f308f21274288807705aa0bcc01582590512173a047c3db021a1412039c1170c6200b42b3806b081e0f6c1d8835d0722174c1fa85d7022e04642bb811d0aba07141a183cd07a2121c2ee85230a4a0d042888a390b9d01ae0168631079a08f408b806b01b2036c21685d880d700b431883cd047a10b408b81190b5203742c0402d879a08f40f4840f00d600b431881190b4a04742ad818b0b7601cc2e68575030e16341f485b306f60bc41138229022e15f408d856907b604341a1808f019a02d407e859b08ee15240f581a30b2d023e035802d0b9a15d408c811d0ab6061c2c6840f0c6216940c585bb07d216cc1bd822507b612542a080eb088101d607c81010a620332039c119023a156c0c48589030a164c0c3858d047a08fc0158091011e05540a9816f0302188a016c1d3019604640358631022e04742ad857501ae0dec1bb83dd0b6e03b4039802d00ea0252016c11b023215a408e855b006200b42d789ad049e18e203ac11900d616942ba81e708a6045c2be8203023615a41e6823d021a1224067822a80e701ac08c81170afa04742ad80750b6a01cc2c986310126161407680cb0b4a103c1ed83f9020615442dd40938232045c035857d023a156c04985b5016e01cc1fd8592816f01ac08c80930b6a15d406b83770b6e045c318837b07ba0ebc2d281e708a6032c2be8203023615a408e855b021a28d42b681c508c208ac23a84ad012a04140158031016e16bc2dc826b03f9024e08c806b0aea035c1bb85b7022e18c41bd83dd075e16940f38453019615f4101811b0ad204742ad810d00ea28d42b681c508c211d427a8095012600ac01880530b5e11740fe828d04b20b4a076c11900d616940ef863081af15d406b80eb878208cc08b81190c6215d403585a50862113c2c240d7823201ac2d281e708a6045c2be8203023615a420783db079a08f408684410a961354067c1c503d1032e08c806b0b4a045c2be8203023615a408e855b0c62103c1ed83cd021a0ed41d982f105ea0bbc1ee85bb0b6a0fa41f2857503de032c220854b09aa07040e281cd0b35032e3188117023210c4053c3f50b0901ae31880a7019e01ac0ee80ca80d7047408b8631014e035c2af840f0232115c22985bb0bda0f941f385e100d6015c31040cf823a045c31880a701ae157c0c2818b0b9216ec1fb811d022e18c405380d70abe062c2dd840f0232061c1e783e90bc2015c1f384730aea11441ed823d047210cc21486290a9205bc254852f0366172a065c631014e11440658343019d032e31880a708a2032c0e280cf946a15b2065c11d022e18c405380d70abe079422883cd021a04641e8846109aa132c11584c309de147c2a584a509360d042ef80cb038603ac07884d306fa03b41bc83dd019e04542f340f18c62029c06b8117023a157c0f2840f07b60ebc20385bb01e215d4220843307ea0fdc24185e281e3047408b8631014e035c2af81e508a2103c1ed811907ce0f941e785e100aa05944ab81cf056103ae08680a703ca132c06584610a3e11d408e81170c62035c2af840f07b60464049805500ae0f3c1ee83e90bba16ea065c11d022e18c405380d70abe079420783db02320bc417a83dd0b760f941f48575079e015407940a7823615bc51a856d0686115451b80eb023a158408b85d50c620434053861703160bd406580ff01f6082410383390c0203c42cc40a7822e17543188119031e28d42b68455146e03d4075811d0ac2103c1ed810d023207c426a80a70a9617e402a862700d60f942ba837f088507c608d856f146a15b41a1845501ea03ac08e8561022e1754318840f07b6043408c8187030a17e430081d307d20fdc2ba860d0b0a0dfc22182f1073213420e6c1cd0ad903d611c83c901ea111430d41158056139a07aca350ada104430984130c06046c2b781c5022a04742b080f50bf201540c380eb0c62103c1ed83cd047a08e41e481b3064a047c12781650c160d042624115879a08f430681e9023a158417880f50bf201540c383cd047a08e41e484130822180c30981b3064a047c12184f081eb04742b083cd047a08e40e98575014e06242f8842d0ada104c0938602814f074c2ba811d0ac2045c2ea840f03e2185c1f4860d05e2015c0538475012601cc03a8114814f04742b0840f03a615d40f8861707d21834075811b0ade0f341e484a701ea029c18f861283e3114c08e8561023615bc08b85d50c620f3411e810d08f607a6216856c83a708e41e4844481df147c20340eb8c62103c111822503da03bc0f480eb03e217e4301861b07ce185c2f4811d0ac2))) (q (ReplayFast.packedGroup 6 0xd720bcc46b02f10df6153824686f70a9c3b4812705be13b21b9c2a706e50de600f89ac86ef0ba4516422592d20ba40c08a0312ea00f41128086807b25a41748181140625d4043803d04dd0dd625080e486e7049c4bf84e504ea26c21b8c2df0e690dbe00c865486db03e44a540ed813e03b21b5c00705ba03bc1e8864714250d7623783118a02137c0ee40dd849a037418840bd800e25a40c08a0305d202f40444173800a001c16e80ef053a0f241e8817305990d0e0b0801f000225ec23242df803e11ba076c9d505be03b21a0c36112450ce618d8310842b0b4410a8a20864b028c3e4432381461fca190c2a300d10c26195850680fb0b4403e426384c6141a17ec3170a11097e18b825e85eb058c0ac42f381461d7a178c0a30ff10bbe05187c682130eac08442d382c6246215ac15f0249088618c831704410ac618c828983ca097e133825f142909ae18c83170f69093e2638532847f0f5447f423d82c212d425f895a82f312fc0bc422b804611aa114c3d910fd089e1ea88c0844b066c0e4422382ee281a110c0a30ec50856011846e841f031c05641c9828205140e4815482a70c5c0a94207835e0c6c103420d86c20a9c0f38984841725dc22f4207815a286c22f4117804e0cac08b404581320014022420586c2035a101c31b01ad0796237811a816b0d84495408f87b2216a022c0b5011e0112020c1e5008107f61f084d883e305840f7c1df13c107b600e80270cd507ae0038099123e020c0f4c21d0211079e4e884d883cb034406983510089078e4b8863683bb273c12541d3859e26a20e7c2a700dd0736150829d07360e0a0e1c02708d507061af84cc81ef03dc03641a382fe0512079c0f101e5067e107818a831f06e44db8142831708440a2418989be092a0c3c2db081610020c2c17702b505ae395816587aa1d220a9c6430495049e1b08292823b10f421b411b8a02137c187825d049504661c08389053d045e23785010a0d04561b0829482271d241eb871e821b00942374105938204ec0ab410386c224b2080c4fd142d03fe19183c3064103f621e83e281f7143c25940f58a32106a079c6f9063a1d02078c31706321bf206ec35501b903be16e829d01db170c15040eb85ba28b206ec2a3053d036e073815d00d9036615182751359035e27e8310819f044c22340cd809a28c2065c27f056902de1ce829c80eb0bdc03a40b580160f1a053c00502d5027e02784ae812f08841d640958612067a049c215075102461a889ec811f0754069407785fa027a03ac2f904a501ce1b683b906d501ae0bd814480630e14222402f802205bc097402d822e046420783db0c6200b401780db01ba01cc2c2806b00620ebc1d883910af6074c2c181e70882151c28f8119023a045c2aa83f50bba15fa035c2390792111451940318c6200bc0ee8117023218c4035802d005e036c08d80dd0aca0d0c08e855508aa103c1ed80750a4a01dc1e781e3030e00c41d9837306e2160c2bc83e5080e15fa018c54b07b6045c0868119076e1104018858280ef046408e81170aaa043403b83b705e20bd42bc83e90afd01de08b8119011d01d60358631005a00bc06d81170236046406e8565038a04742aa8455081e043403b83cf00ea023e1b983710b060fac2bc40758c62046408b802d005e0374086806b08aa036c08e8555023615940e28077079e0d0c20783db00ea160c1f385050afd01de0f1818709a901d60358631005a00bc06d81170236046406e8565038a0d0c08e855508aa103c1ed810d03ce110426a85490316061c23b857f079e0bc41f4857880e701ac318802d005e036c08b811b023203742b281c5068604742aa8455081e0f6c086843507260814039858306e6079c22085490a9611dc26a82f105ea061c2bc857f07d20f3a039c02f040a00b41c9843500d618c406d81170236046406e8565038a04742aa8455081e043403983710af20f941f5857f079e062c0f184c880e7103c318802d005e036c06e8031040a0e4c21a806b022e046c08c85650686115408684cf0a9a112a018c119023a045c2aa82f105ea15e41f2857e805f0464016863100e603642b3807506e20dbc2d18031081e18c4016807301b2046408e8557005e169c17a818b00d6159c0e2834307b601dc07c80cd01de1262018c1190062167a03bc11d0232155c17a818b012a122429184088063047408c8557079a0f44015803109ce167203ac11d023200b4318807301b2155c01785a7072a01ac2b3834308aa023c207402f823a0464016863100e603642ab839500d6159c0e2834308aa103c1ed8117021a024c017858700ea0edc285847708f213bc2a480970b16061c048859f07ca01dc29d81ef085e134c2c2820907ee164204bc09302320f6c11e823907ce14ec0f581270b29024608e81190aae0f341e8818700b2025c158802b0062090c145859c80ef024c1ed811907d20f940f784410a7501d6016863100e6036408c811d0aae01ac2b381c508aa103c08b82f105de167c2d083e90b160fd40c38585041a01dc048402f881e18c401680d90126047408c8557072a01ac2b381c50686115408b810d00ea0bc4177859f0b420f9429d802f085e029a017c0d9023204742ab810d0ace0e54049807505e2167c1f2853b07d207bc017818907b6024422080fb0a8a125c06640938232) (q (ReplayFast.packedGroup 6 0x7ae00881ea86870264025896905d2020c48f83a703d100f61f38975007a06760ce894486230b7413742bd891e02aa04fc09f009e03ba144c04d01dd09f6006813081bb140426f80dc849b0f54376423b887605741f9422187aa21320f5c131026605340b3417386be190c4dd411187a21a6a036c329061d01160b9804502220114036804502e61e72088c76f07aa1de2036c3d502220cac01387b909fa262a022c319051201b418c80a302e61f0c41c8221105e28241af82cf143a079c27b850112620aa426b82df13561af4125870d0ce207ac13a83bb0089088603680a302e61f0c18c800706220b94386883705be0cb4322406d8562028c13e817304420c6450e84f709ae0934498850109f6001400382bd05be11bc4d5802500da1a44467888d0e620ea41548181059e247c36d406d8546245424f81df086e24d40718159047610ec073815d00da0fcc36a42bd8442287427d84ff122a1f9c3f781df0752281c21c82cf138509f618c80a302e6001c121831105c20b940d381a9020e0cdc07f827d057a239c398832d01f2179215eca170a020b7c397832d03be184213ec7ed0fde077c30284270c2108861b18361119d07be1b188ce830f0f5c1ec87a082f303e44a4417383de090c00381cd00e605cc0bc81a901fe0dc43d487ad062e0d0a0bcc007039a05cc1e7897f04ea0eb423781d305be00940bc80bd0df905ce0c38771086209f41748172830f061c18c843104fa03b41748382830f1dec3bb816f862e03b207bc5bd057a05bc07b8a18807b0ba44b48181007a09bc1a38187051507be1218007014606a40e68073044203fc0f783e10fee0d0e1b1834e83df090c07f8221000e073403981a906a20d0c0f7435187ba10a41b0834f83be184a1a1c2cf086107be1d481ef085d0d0600f824e8677251c49a431186320a7415082a306aa145450e40b98032032405c430d90360f5c42642f387920d9a177c361134e049a076c0ed14590b0e18b8310848f0aa4123424f86be07c6237858f09da260a0eec31703b901a60b7806883df0d7c1ce41d3876204320e7c471075905e63c9878f02a70d8c0a9410d862e24dc17e410586c2224a076c35f03a5036605187fc80df10cc051817900de041406c80ed111e1fc4476802503e103b60bc806f020a03b4218827d05d2028c23881cf05be043438e41cf8faa1fdc38181df127501be082837301b2073c051806f004a2252037c06f0fad05e607680d9017a07bc13e81790e66028c1a187f083df036423884b7072105e626f84ed080d041606c824f02f2041441d83b30e22036405e806f103105e608280ed04fa10c416782e906320f1c0b9c2df0e1d041617780ed06320df41f040ed800e05cc07682f30f12103c0e687a481db04140bc817301da0dcc06c81610f5a1e1c01281ee82f303b41b9810507e905ce06c811f07b6090c0f1817301b20fd41a180bd0ded03b6161876b01b2001c0b0806f02f203b2161c3dd01b2001c0f1834301db1dc407686f2854f108c21c424f823e093a082c24307b6036408f817280df0584153810500dd0a3e00f80f906ea11a2106c2a7041a0b3c14784e509d2135c4988249139a0c4a106c26f04e609d4193899704910446051876481d7028c3ac40d981b204440758111041a0f8a127c24307b605ca106c11101b203ac1bf8111041a001c31780ee841b090c1b5411181b20d041bd83e5041a11043ba800507a20a9c1ed82430632261426c84db097624c4186835912de0c9c513827104b2283c1e1833b034a0d3c1a882c30c3e15c421081c5065e093c088444181b20dcc1f2420d81b20dfc1f2837b01461d6410687c087cb0c8c1bdc3e506f510d600f8409865a163a1bdc37b0f4d0f46323840886f70dec1b8438385be1c521bdc2a70632091a1b8c43104fa0ba41b8434186820f4406c831906fa0d0405187ce86830e0c3b480d9070610d41a084e91262141c193896906f61bd221ac77f0707036418c837d08620ba41c1871686ff0dfc219c007039910c618c8a2c885f028c3e6442981461d9a0e6c2dd03990dfe1bf80d90eea0c641be831904fa28b4174870f0837008423743e181461f121bfc37f01b20f941f087a687eb028c3ae43e186320f84191437f81b20dfc1f2c2a704d6091a1bfc02506fe1e9a1f1c28d07e907360e6827285e30d9414940d981b20bc21dbc3d711fd03661f183b7000e03bc06c809f003e18aa06cc00705ba09bc06c829c876f001420d83e500320eda20dc025076d0fae0a181a102610f96320889508121a5a1f1c0b107d621a4153806f07c60f9400c803d0ced103e01281ce881328144fb814f0c92050c098818d042e071c1204407854e26f21fbc2ff142508d60e3823487eb001c31680ef0efd0fae003863501dd0fa600c898087cf0ba40c0840087cb1f44012885887c71f4400f871887c30d8415381e687bb028c3aa4179804205e21e8c0a30ead0f3e18c8a2d059e0ea2075c31901d509f618c8310847b0444271827c83c7078c11e43cd8b5a04821e3c637124226ea1dbc1cf11d10ed616e827283c70a9c26e84eb03c609221d9c2a713b90ec613a897e875f0e9c041435d862e0d720f3c1e704990eb61b0850109da260c28343a986c20e764cf8a1c8727022c0738066830b06140a2439182c2256a186c30d051d0e0e00f837f8632) (ReplayFast.packedGroup 6 0xadc16c8a2b04ae14b418f405b84be079202cc255032e094a02ac0550ab201642d8405580aa016c2b140f5862e03d4295434b803e0c5c196899c843718cc10d8272851f0c6c4ce42698d920f5c376424583be0a3a08dc269048a046a183c00b0a850846196845a83f308440fc403b80760c1c050406784620e2a032c06500ce05741b442e387c214dc09042d385560b4a08cc007127204f44a8811906960b8c1e340d1839603420d7c9c5064e06ba1c5c19b0101083e107838b0bf6105c2ff438b882a104c2fe420f8bee17d420885f2835f0c6c0d789a1071613dc0a3848d041e11321c5c45f12ee2682083c63b020e0eac139436f86de1c120e5c1d503950dfe1b18338839f073c503420b84160ce21bac99f06710d660e7854e86a3001c13983af03d103161ba80c48177086405d430b80fe277a04ac6a502be1c6203ac00f138a0a0c03a809504dd01d603a8998859318fc2904043801e010a142c31b059104f60098350811300341e84083800a001c0448083027a0a140c8413d800e04f44f5430985560d7c49642f987b21e7a170c3a307dd0b6e39b872705521aa2142c30304a5084e1d0821280bb058c02e4043850a18741a6804284d311bc27084ed04d2046a16cc2b7129a0e2a16bc4dd12660772166c3630676285a11dc54f03be0f720b4c16904760b26245812481ef013400880f684970ef412541b380960264040406b837a01ac0d9824083d3020c0f48084852b1d6c3b283290ebd09de1b3829a84a30f64452424b85c2064a10fc29b06e209ca0cac2d7133105a618d81af08d904f617c8307010504ae16c829c816f013405b40a785ce0b6a04bc0030399024e035824080fb025c10f81b702f609040fa8195026606dc04b817b032a087c12081f50302283409583fb03b605dc2248003002a00442278093077a0e941508a1306fa029c0ad84bf09ba01f413b84c080fb24cc26e807d049604f43dc407d905a1ca403e88b2827b287442486e903da0e3a053c1ef0982237203ec07d05a21f8c4b287de812f087c0db817b048206c40c083fb02ee11240f58a05012e113c1dc83bd07760e941cf827306fa0b3409e81ab000e029c150831f02ba05a41648251061207bc14a804511ba08d4418430982ae12fc499830b06b20e1c11a88b30fca0c2445d4359808a07b4235430b92660c2c022822b0e210c2e3b68825105228bc41542cd836e05ec1208a0506fa09cc0d881eb030205dc096814306fe05740b481b5059a0a6c1858157097e13741ac8277870e092e125827706c60d84115873a84ef08ac1c8424b879e09dc125894f07a50d660ab84bf12660f54426823511f220241848908861707bc46e82350f861dbc41b867113ce20c214ac821046a22aa134c26906160a5204ac3a306b100de00a8521025e06b40a3837b07d20c5401b408785d2021c04a8400879309bc139828106660f1a17bc2b70fbd09c6137827105ee0f220ffc1ff02651086417804d0d7909de13b883285db0f5440042d585aa0a6a10bc2ed042d103e141826e880f087c22743ed87da28941f843ff8462113a128c25712ce09421a9c347078d07e60fc824085ab0e84085421d85fe0f1a0ecc35303b210b210bc39705a907ce0f9886702c61b020f9c16102be1b520d9c145043a08b40e38143017e03141a481b3029e03520cac1f3042209020c5c133026206ac0c58194810f0ba40438968805b00540a0814306fe04bc10b802c816f0ae405b43f58872270c0ad43ef874a0ff21f2c3a3074a100a16dc2db078d0f8e160825687c3057c27c4199833210021eec4bf0946038a1e9c3170ee50f3e41f884506be21421e6c4df096e136448a815f079908d60ef84c0805b00b411a4359805a0d62163c02d058d0dc6016837082a300b40a841eb805a07aa144c02d0511033601680cc82cf00b40b34169805a05a21e4c02d0b5506560168194819700b406540b7805a02da14bc02d052d0f1e01683d2848300b412040ef805a0adc12b800301dd0f0e1af894080f711bc276807b05290f0615b86250006094a1d9c2b707d90ec609e83fe84730cac013858e84670d94147402d847208cc01641e1809e284203dc07b127900b60f0802c85e7007c07c89da805b0bcc01640dd88de03721c4c15f02ad0ad615a815f096100de13a861c806b0e2401a4001806e00021c7c469094224d21c5c2b704a50e2623e846286d30a8c28642f387820bca1a2c93309d60da20cbc389063d05460358145043a0902024c01502a2065c02441e78552079a163c34507160f4a162c2f7058a0b1c1c783ee83df0ec441781ef11910ec61d488d706ca20c21d4c36106be20e216ac25b05a9065e0cb812e871b0e3418f41bf82fe06fa1cec1bd02850e46388873306ca1d0a1c3c38707220d841b188b2872322ec1b288ac870f20b4412835f10450e0e1c18813101e0d7c406438390da0d941b1886886ff00540984105820a226440c8365111d0416082836306be205a082c105103d0df605189288213042443e888306361e0a084c109135e1e22084c31d0632225a054c337066a0d1c1374081810204240424037870e0524054803686f7032405643758662035405f437387e20fb4100895c86e30e041a2839b07a50dae154829286b30954129834513ad0d4615c8252869f0d8c14740dd862e037207ec2af01f9)))) (q (q (ReplayFast.packedGroup 6 0x1a7c3df809f1011022e1ea829706561fd2042c92b0b1e0b3c12d8329010a19bc01ac08b006907861ea88f0813f0cac04f40fb87aa21da01cc03912a5037e0af80de809f058407d81248073013c172818103c2021401c8140812325ac0de8143012201220cdc19b0091065e0028007032d0bae0ef82cc85c7023c43242e1922a281a16ec653003e08c215dc46f05750b2e01e872485770eb40c142b5803e19aa159c35f06d50a861af8344853309b442d42978d2a1fd424987aa85170134448403782ba00da144c2a9124e0daa07dc0fb083909de1eb869884e30f5c488426d87ae21da017c02f143206c412a425f82fe0952125c01f12c10926167896280d7028c035418b836e062a11ec33f0479091615b837280630adc01841cd87b207320b4c31b02d1043e08784aa846f088c0c142338cde005c384423193461992111c1df046504e61b08182826f04e423584b5026d087e18c8376843b006c0128668842f0f64465419987b21aba09bc3e1026e048209cc13b027206641c442158f2e1e7403a865c84030f5c47841fd86c208520fdc205062a095c151810283eb0c6418b87a8827b004c14b813c83d30c2c16a4119928e038a054c2b9015204620e6c3d711b5067645a806f11f5066e0e581548307213403f81831099064e00c81f08307060c186883d00ea2104408884b109e1dd40c9835f041606f44c84193909e19cc3e4835f0181060e11088330306209a0c8c01703e1060e420883d109e05bc42540c387ce06744ba40c1865a00642c7407f87aa20ca033c067039101de18c817280c313f4143405b862e016a02cc2a91329012605f8a0b0185010e13889f0801f003c141899b0b8201641988043069a09b40308049018201fc03b417586f6123c24684db09ee0772095c33d025505c61cd835282570e5c12d82170a060cba077c93f050d028617d8305078100c61d98a2b07e20804018406387720eec18f403983360c0c03180390141037e074823a8197004c2a140b983d202840c8823113b102a6027812a812b077c054404d85ba025413782730666060c182804d128a0ffc0c9404d85ba02541398331066609bc0c18305078e0c9c02682bb043e03bc06582dd012a09cc198833304de060c18283c705760a6c1aa832704ea01344ff80b90632285205cc7bd02b21dda04fc313092202e204ac04d05ba025406f83b5064e027c065c8c302b2209a054c3630a7d027e16e83b504de0a6c15b80ca812b0b741da809501520a6a04ac04d076a0c9c151845b05ba02541378275013e1f2c22d89ad003e1c4a0acc36302b1037e06f836707360ed206fc2dd01bd025616e809505360ed4054c39b015105660ef898b0a7e13ec22489150446100a04ac2dd012a037e1dc80a90769025616e809504de0d1c1da40958546013416e809f04de0ed413a82ff064e0f1c1f28177012a092204bc1df069d025626c84df09b624544988a070a56025416f8750812b281c403404d85ba025c14d826f01be05c402682750546027c3fc83790225013616e809704de0ed41a3829b05fe056416e8097054209bc1da834705360bfc13a82a3009a037c121809f0516022412484d909be24540ba81cd012a0f34407409585be1d0c04a854e839b0f343e841758d4a0b7c35c417185ba025c13783b5068e0a6c17f81598666092c122409781be090c16e8355039a013414c826f076a0e6c1a38367078a0e140ac809705160fcc044815d05c224040ef854f097e128c4d98269126a1eca04bc159039a0b7402680970306067409782cb02e905660e680df05ba09bc13a804d02b205c4202818282e307ec0b8890102be07d4421890303be0ad43d841fb90e21b0c10e816303f907d615781fc82e31ba437386e50d7e10f40b083df0a9d05660e6804d076a0e6c1b38385053205640c1840d02e20fca0acc1cd076a0e6c1b3838505320fcc1da839b05ba09bc1a38433013e07ec0fa8237045a06ac19a81bd02b1087643882af0d8507f60fe8248832b0edc44a418385ba10041fe825f080d056622781830805037e16e80df053a0a6c0268355076a0e6c13b838102b203bc45d86cd104a077c3ca82f71269056616e80df05360a741da839b04ee0e041aa804d032a22dc45d86cd104a058c0ef8159097e128c49a8794832b025c12b40df876a087406f82dd032a1f7c065826e832b087415182dd04de0ccc14482ff019622dc45d86cd104a058c0ef8194843b037c16e83db05760bac13983310439037e16e8273013e037c18082b70e46007c16e89f50d9a0acc188824b07ca05dc13782e3051602241f0886086230d1c188430181be0b7404f829b06aa0ed41cd8277070203bc4128723117603e40ef80e505ef128425184bd0a7a0fd2125c2bb05660f1a122c301032506560ac84b90a2e064c203851281bf0b7404f819505ee0914150804d04de0ed406588250e4622ec36680f903be058c0ac84bf0946037c07487948197032c1d2824a8603101c227840104620c02122c2dd04890bde16e829b048b0ed41cd80b10151065616e809f120e1cfc0ca829b06aa0914421419585ba22dc0ca819304de0ed41d280ca85d70bdc3fd42e185c2211a171c8b907ae21f2170c3d71031087613782730666087212fc2dd05c209ca0ccc9f9097105d6175819902e909560a5814d0481079648d82e2832f) (q (ReplayFast.packedGroup 6 0x32a091c2a901df0c6407780c682371ef415987a88203040441e410d86be079a078c167025d037609389fd0a11036611f88d0818f0d7c14940a7938e029c0d28a1e817f0f6446e40b1840202a602681cc812302a409e408f80ce2162011c11f0045019e033803e80931c6c437803f04da012442a804d10ae217c1af877d10ba0c6c19c837509ee140416784d7011e103c137892510a5023e4c786748117274c280833880f700840f84079851a04e2024c08f007f008c437803f00461c6a01fc02310ee0f540118049007e060c03c81bd0fa501e60a2817710ca21e40e7886a807f008c01f8049804601344e4403f870610d2011c07b0e7a01ec11f807b0092235403d804900f2008c475808b04861ff406c81bd12d6050c0bb814703c6119c06e890502ba26fc15183f108160fe413782731426282c01f80be811723ac11b8908809301e403d808b11d22404048896b02ee06f40518079030601cc024836503b20aec11a409180f61fe2045c08b00f601e40c182231201022e03d807911d101ee045807b02d6008c03c807b01221cd402280b102de0a840868706816301143a8870b05ae0432048c07b004601e439a80910e5e1d4c0b7874e812301ec0b5802300f201ec39a832d030625fc13a80f1142901ee011807b023602c203dc02300f2024405880c702461fb447388e3037a01ea091c045024605bc1508805021b06f44b5814302ee0432091c045101206f44b58913028605dc16b810d828e0372063c0c704c6239a063c2df09be14041a081dd122502c6048802300f202c447c87f5037a23d403dc07b030502c613188f881230f5401180790122027c0228183032206f40a18145028e05dc06e893305fa2362048c02300f202c404880c681bb12d425f8122812301140c1897f04ea043404887fe818f008c03c80b1008a23bc16b84b5097e1fcc0de896b028605dc0a3812281630cb400f8409133a0c640c1809706c21eb203cc079047e0134468807980f2022e01183d500b6243203cc079009a05aa03cc0230116013402280790162031c00b87c3037a119c0af80dc8247048c0ad81ad031d037633883070d79031e14680dd03ca108203cc08b009a0114058831700f204040aa88e680f3031c0ef8363142e252c27d807905c1031e3f781bd028a050c0248147018e081c3d14155862e013414a80dd132a26743f782a3064e06fc0f4837c8163013446c408b8116025c02680b1069620da058c097009a20d2045c04d11ca0d2c473407b862e077c0458a1680630d7c2c740238046089c03d402380f608fc03d82590062008c0aa816a804709640d9816b004602c20aac02307aa07840da891081630794126403180f6059403d803103860782018c16504b200c40aa83d505da02c4485415587aa244404b884c806300c415b80030197095c12982d90c9a0912058c1bd08b10286196817880f701ec0b5807b05961cf402680a10e0a25ac0de817b028602c403a815481631c144b580a3037a072a050c07501621d2c1b7824f0e6901ee03d88d100f622940cd81bd037e050c05088dd013e0d7c0a388d904161e72050c1bd028a032c05081f308cd028606582b707da02841fc829d05360f0416a80030a5a05c41be419b833606460f781830322025c3f5419b81961fac00f88dd012e079435e419191ce10d43f7407b80f622d4130819112021fe4026823683230134474418f83b606aa03dc25b052e0d0403d804d0fc225ac0bb81cf030501ee1a0835f00f6028c0c880750cd901ee026818f03360d040c1835f03be25fc03d82830465063e1af82a712d606f40bb817b028601d40aa81c7031e075c0d5821303b6130415dc425083e1822153c34106be01340c1897f03220a0c336429784b60134457804d04c60c8c02682970fea066e0cd896a852f013414b801700ea1a4a14bc04d03060a560ef836308d6163c29e82a684c7025c0c1425b8492230c12d880304c325ac051819b837a05ec0a180750335072e0e5804884b7013400f82ba849301344794159859e056208dc2d102350896195898a83930abc351411b804611bc08d8484822b13ac499846b04c604520e1c1fd030506d6234893106be27ec130892a81cb0d7c48740318c4a00c420683f9039101ee23484a100f603920d9c13d060d032e09e80ca814f029c1e441a780260f8a09ec00712a20ae409e829e812b0d9404a409f83c2232a01cc09f007106164bc8688824300144c940b584c202d2033c067034e280a07dc36505e20a8c06d40df86420a4a06dc005000e077c2a780db01c502ee50b85350a9d027e0c08a0305ca27cc4ac80ba812b09241fa408585520f0a033c225010a2344042803910ca0604501818303de06f403387a10f461e6c3ad832d0129019e50181bb037a060c4ba8147036a060410588e501be03ec0338095065a027c36c83190a72081400c868e80cf25d40c086b7009614e403340fb919a1f9c36889e703661a1a04fc6d9125e22a2045c4fb122a0612042c23f007203ec0c08a0312ea060c0de81bb028e02140d9808b07aa027c09081170ec904861b080df022e1aea04fc1171011022e045836307aa1eac06f86de81171fdc37081c3096a0482042ca03037a25d40da818101160d840a381b507aa027c04a832b052a19bc06f801d010a012c35d409592fa02541678986813f) (ReplayFast.packedGroup 6 0x228200fc043008a000400f888700860114000801f102a1e0c02586c703be0424166401f8002007c40d4083893e128427d84e90241007e00080a3003e1f6202bc36105a60aac23f84e50525007e02580430002028c003804d138e01d408280731122007c174896901720e9c041401f8e3e007c083809d01f20bcc04b81030abe015c365407d83be0282025c00101461f64025807500f7010c0228001136a2212025c043008a000402587830cf60064442832d051e2272025c001019a2244021804b00f6021403e8680810b0004066804b0f2101f600c8005000e0324231810308fa0a8c129825704ea0c54019839300c901ee000881c80970004448804310360d84060867c8087000444a88ff00ce0014021807100f605140dd804b033a036203dc067000a01c4099815d008601e4051817700fa055c02584bf08d607b40ce816480e3019c03d81a1036201c203ec17702fa055c01f84bf08d6005c15a407b80ce00141f540798112019a021c04300ce022401681470d2e028c3d783bf0ff1010e033827500860f54468402591020094026889102c20d64443407184be0512037c22d04320542035c789041a01e43c440218042009c331406987aa227a032c0c9057a26aa012c22910f5007e00f80250e3d01560a7839c807f05ac01f81b7011201540d681b100ca01a4035870480d31d1c39e872504d619540ba86fa80cb00fc0d8802d04aa01860dd81a280ab00fc02a801500c2028c0de818a80c300fc3a3805501121d2c39e836f00c20334034873480c3011c3a286a70612013439a405580aa057401f80470e8e02243a581b700ca06ec0de816700c21cf418b806f0d420434026870280df01bc16b86ab0e9a146c07e406f862e0844196830f09ee013426b82db13760722030c04d00c1019602a803f008e050c094818b0e4a01bc022873e80ab00fc023874701121d2c0db81330a4204b4002801101fe052c04d8945085601c40a281ab00fa067c0fc8241041e01341fe806503ee0b9c4f780c500c203cc02a86a502de1a8a038c047007e052c4a2821b076101b650789e91349011e023816a80d3056c37d406180c21c8a032c04d00ca0fe4162406587ee09ba023c73d009a1d2c39a874702de1c940268735007e02243a5804706de093a023c015014e0afc02340618e52194c390870106be064a014c1b7029e00a4324405b829e09f2025c131026605b412a40498086019a01bc03701a9011e020816d03fd01064c481bf048206e40df8255028500de0e881d5026100a60208047005221ca01ac04d019500c64c581df0675006e32b81690cfd00060e68001076e01341eb8135022623c4138835f00f500060e6804d006e073402480310002087c00d87b9049e1e9a000c3d712e609d400d80010f6500c60248037039a00c41eb83b70292006c025892f014600d2025c8b1049e231a01ac97304ea0ba401a8350806325a4193804b026e006c36e80310ddd00de0e6804d009207340308065008a01a410f853900e200dc02d824f0cc101a609a813704d10196034806504ed01a6034813712e60a0c3674069826e1942030c1cd0092012c0328696809704dc371400b8132002c025836503be0182032c00b02aa0d0a024c1cd009a0194007804900da01a40228539001e01244b982750cf21e0418c89d3031101b6007804912e609d4032806910d61b140c18361051101a6007886e80cb003c034867900ca21ba034c04912e60a0c4314065801e01244b48327001e1e0443a89d3140100de01b865a80c3019407380e3047612840ae84e901bd016e1eb801b0cbd016600880f0806f14e437b40298796034a007c0a9001d00860148666801f0edc02d801100b2003c02281f5122e00dc47b87390042040201bc03700b60edc00780590022011448b873508360b0a007c00f00b300dc1db805900c21ed403087b900c20c5c14384fb012a1dd2030c31901da09c202dc05b0161003e00788ae80b700dc1db805900b6018435887bd023613b4042841b064e25a437e4061862e091c1eb86b280b7016c03081230dd5018602d8319048e1bc202dc31902de091c3774059876e003c3cb88bf11860c6c093806109f604ec48a8a07104d00de1db800f006e085c12881870632016402d88e501de01840b982a30042006c46f872d00d21a3202dc011017e0c641af8127141203bc030808b07ae13ec27b82a50042009409d8915091a135c0ab894f02ba04ac09981ad01ea02b40e2823c80b30c64014805b14520184280806d122500de1db800f042e094401b82f900b20f643d14059862e0d7c0f38198806f0c6401b80c711ca1bc40148058818f0c64091806100521b5a01bc31900b600dc36d83a903cd00de02d81230da5003e0588037018e028c00a891d001e073206ec4fb09d20372063c0c7076d05c61eb87b6818f09c400a82770036031a01bc17100ea05c40bc8249043a1e9c34987f3006e077c41e417982e20edc03a83d71222093c00d80250cd905c61ec88cb07b20edc1218171005602fc3f5821511b200940ad417187b20edc00a866702e2031c0fd883882e31a34348815b0cb105960c287e8806f26ac23189e1091e11f401b40c793a6018427683151396031a04ac1df122a12ec27f809482b70c6c03041558096247209ec31905dd032e00a80ca824f0d7c19c40cb856e))) (q (ReplayFast.packedGroup 6 0x34403683cb013a154c06487f8803f002c47e40178016022439e801102c60abc4b686968023002c00886e28017002c01f4011837600d2005c04d011206f4125826b06ba035c07288ee800b006c011800d0286022400880890286053401080050016010c0854011829a05140bb803f00fa06c401681db049624f2006c0250045000e00188b5117a22fc3cb88c3003e209a001c003004201344574003916a006c01188bf0006209c07f828d070e01cc4618797005e077c18d819f0c25000e0018827051a005c0328018800722d44618827002200340018027097e281c0bb8141029605140de81bb00ca0064127897f00f600ec0404027822a0a8400c4025807a0082011c01b001e21fc00d8023001e2282011c01b004600a40184023801e008c00e8019021203b2011c00f1129006e033800110a6008c00d88908047019c405808f00ce00840e9889c8037013403382e2802f00f4028800880270084026802b113a090c44a8013063600ca009c02311362254448811f004a009c2e282c10026016c14181830e3e081400b801a804f009c3644033862a009c01187830f1a069c356402b9142047c44a810911220a1c27d80950305009e026815f112a009444e828500910096448811f0271008e1ed802b004a22540148891003a006408f80330046009c4b486c9064e060c155851c8067225400e8019113a00cc25a8049035e263433e4033913a058409280488057047c00e80190072007400c88a1005600ca01cc06b051500ce44e88a1009e1e22014c04d0041009643e80251029008600e8019800200640338888803300a436980d90f3a006401c82a90065006601c88a5003207bc06c88dd106600840ef89350f3900e600c809e805300a40308035836e07ac0d88058806704f44194029801e222200cc019106e01fc00cc8d901b200cc18b828d0052006432c8691003e0bac34580f70c9d006601988dd062e0d8c0a981df142e035c13d8279086e252c27d80170032114c21f891509fe281c0378209021d00ce1468029006a1a34453800f113a00cc3a3801711c6234c14a88e4806b00d4452800f01b200e43c2888b003e228201cc033007e005406c88dd012e1fac02081bd0362017a01ac28d0052032c4524029813e0154033804b00d20034014401f86c6077c00f403380ce005402b400780ce001c061402b80ee0a2a00ec045010600e4033823f00f2007401583d504b21edc0b582b1044e08ac237846508c602dc2948501090211f4126808d121a00d4488831b04062684485843d06ae0d6c12e805d083200cc15680ce810708fc12c822100ca027a03cc3d50d3201e4022407d82fe024a03dc2dd003208c2038c04d00a1008e011871e80df0e541cc8438806f0d2401b4055839a015202cc25500b101a6006805680cb0d84032897d04ca163a032c2670169001600280c480bf00140c5405b800a245a02bc00512a501564dc889e80970014183402980aa00a2024c1710f1501161ec8068808708bc03740418082019a018c00f112100b600281aa804f00144974009800a0022010c49f0942037200fc31b0239002e1d583a704e5001e0c08a030112288c04340058086001c0338005003e002c02d8021065a1dd43398019051e212a010c0050649007e002884c801701c40034005800e019c0db8021000a06840d8801e800b009c0bb80430016001c0338005014604cc0ae8157097e24cc3b087ff06fe200a013c0430016001c0338005014605140d0813302ba1d843ff8803063602ea010c061000d007e0028255048204bc0c6813e8017001c033800b003e00b40a3804904ea009c1df804300420014088807d017a00fa013c021003e001c02180bd0f7201f401f4021800e007c0218021017a1efc04b803e8043001c033800b003e00b40a3804904ea0efc044802100860c6c05e869f007e0d8c0ef836c80431eec1df869c803f010c00f832d0016001c03383d50f3a008436988dd06c6262c27d849f122a12ec06d80fb0572027a010c32d00420c6c472836300610086074832d13c6267403284fb09ee127c24680af015606b4059805b01c20d8c348401f8016001c033804312220d8c0ef823906c6238c3d0831b086e0b3421e86d914462382005c043008a028c3f0800700ce010c022800b0f32231418d808900860114342801901ae0d8c463400b800e019c0218045065a02243cb8683117e006414740078002206c042807b00860004051800700160d541b18105053e1f743c9819701220a8c01388a30d96058c02f400b80f60004010800b032e024400f879301d21b2a00fc085008600040ef801f01d61e3435682250a6a0bd200fc00101d21b22005c021010a01ec00f80430002028c448809901d2012c02b800b0d69015e021800111220214195815912bd012e042800101461f7402586ca8043021403d80430002028c01081971122020c08b87dc8043021403d80430002028c01088910132020c3ee88a30096015c045408383be020c071409980e60004042801f0086028c0758793065606a40ef83370c290086042807b0086000405180910042022e35a86cb03be04641124021810a010c00080a304721f7401087da810b007c00088888043058c11d400b8042002c0fe86fe8043001401081fa8097010c195800111220d844a08507054613ec24f891501b6) (q (ReplayFast.packedGroup 3 0x3c00288948013001400788a10a4e0c5400c89f104fe0a0400482c902ba02ec40d4009800a003c450801900ea0054007803106be0c5444e8a09059e012444d827300c60e3421e81c1006e0dc41638573014a16fa003c2a3001e000c002889d0062001c167829109d224c40248195024e2282003c003003a00641398327054600140078031032a0f0c4504005800e00140a2806702fe00d2003c00514060022002c005003a001c00c400580ce00840dd803500090026010800580ce005403880088007008400d8023000600340028011002e002c47d801f00161eba00fc08900161a5c023808d00a6007c18e80ff037a) (ReplayFast.packedGroup 1 0x4002801300050016033811f0007001c00180050531001e00e8019009a000c00e80070012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14727 : (runProg 6 (evenMask 217) (s14727,get4 s14727 0) p14727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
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
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h21 h50 h51 h52 h57 h67 h74 h77 h85 h89 h116 h119 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u55 := (R u119 Z2787 119)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have good : Claims4 f s14727 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R Z7386 u52 52) u116 116) u123 123),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,(R u96 Z1560 96),(R u119 (R (R Z2836 u115 115) u117 117) 119),Z5537⟩,⟨⟨(R Z347 u67 67),Z7592,(R Z347 u67 67),(R Z347 u67 67)⟩,Z1846,Z3375,(R Z6816 u123 123)⟩,⟨⟨Z739,(R (R (R (R Z7822 u52 52) u105 105) u116 116) u125 125),Z739,Z739⟩,(R u112 Z2070 112),Z3706,Z7058⟩,⟨(R u119 Z1193 119),(R u112 Z2375 112),Z5070,(R (R (R Z7209 u52 52) u74 74) u116 116)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7444 u77 77),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u96 Z1608 96),(R u51 Z3007 51),Z5879⟩,⟨⟨Z405,(R (R (R Z7622 u52 52) u116 116) u125 125),Z405,Z405⟩,(R (R Z1923 u97 97) u117 117),Z3446,Z6885⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z2186 u74 74) u105 105) u122 122),Z3830,Z7129⟩,⟨(R u89 Z1283 89),(R u112 Z2431 112),Z5140,(R (R Z7263 u74 74) u123 123)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R (R (R Z7468 u52 52) u77 77) u105 105) u116 116),(R Z188 u67 67),(R Z188 u67 67)⟩,(R u96 Z1658 96),Z3182,(R (R (R Z6630 u52 52) u105 105) u116 116)⟩,⟨⟨(R Z560 u67 67),(R (R (R Z7757 u52 52) u116 116) u123 123),(R Z560 u67 67),(R Z560 u67 67)⟩,Z1969,Z3525,Z6950⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u48 Z2260 48),Z3874,(R (R Z7155 u105 105) u122 122)⟩,⟨(R u32 Z1419 32),(R u112 Z2476 112),Z5186,(R Z7294 u77 77)⟩⟩,⟨⟨⟨Z277,(R Z7524 u105 105),Z277,Z277⟩,(R u51 Z1782 51),Z3317,(R (R Z6763 u74 74) u125 125)⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z7789 u123 123),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,(R u119 Z2017 119),Z3651,(R Z7015 u125 125)⟩,⟨(R u21 Z1102 21),Z2313,Z4854,(R (R (R Z7182 u52 52) u74 74) u116 116)⟩,⟨(R (R (R Z1516 u77 77) u85 85) u125 125),(R (R Z2757 u50 50) u53 53),Z5280,(R (R Z7356 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R Z7397 u123 123) u125 125),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,(R u32 Z1580 32),(R Z2866 u52 52),Z5699⟩,⟨⟨(R Z352 u67 67),(R (R Z7599 u52 52) u116 116),(R Z352 u67 67),(R Z352 u67 67)⟩,(R Z1869 u116 116),Z3397,(R Z6849 u105 105)⟩,⟨⟨(R Z773 u77 77),(R (R (R Z7832 u105 105) u123 123) u125 125),(R Z773 u77 77),(R Z773 u77 77)⟩,(R u112 Z2076 112),Z3758,(R Z7066 u123 123)⟩,⟨(R u32 Z1218 32),(R u112 Z2385 112),Z5083,(R (R Z7220 u74 74) u105 105)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7450 u77 77) u122 122),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1640 32),(R Z3077 u52 52),(R Z6098 u125 125)⟩,⟨⟨Z475,(R Z7739 u123 123),Z475,Z475⟩,Z1931,Z3456,Z6896⟩,⟨Z921,Z2203,Z3848,(R Z7136 u125 125)⟩,⟨(R u121 (R u89 Z1299 89) 121),(R u112 Z2435 112),Z5145,(R (R Z7269 u74 74) u122 122)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R (R Z7473 u77 77) u105 105) u125 125),(R Z192 u67 67),(R Z192 u67 67)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3211,(R (R (R Z6668 u52 52) u116 116) u123 123)⟩,⟨⟨Z567,(R Z7769 u105 105),Z567,Z567⟩,Z1974,Z3614,(R (R Z6965 u52 52) u116 116)⟩,⟨Z992,(R u112 Z2275 112),Z3878,(R (R (R Z7161 u52 52) u116 116) u123 123)⟩,⟨(R u96 Z1444 96),(R u112 Z2480 112),Z5230,(R (R (R Z7301 u52 52) u77 77) u116 116)⟩⟩,⟨⟨⟨Z296,(R Z7539 u105 105),Z296,Z296⟩,(R Z1787 u33 33),Z3323,Z6771⟩,⟨⟨Z676,(R (R (R Z7797 u52 52) u105 105) u116 116),Z676,Z676⟩,(R u119 Z2022 119),Z3666,(R (R Z7021 u105 105) u125 125)⟩,⟨Z1134,(R (R Z2345 u77 77) u125 125),Z4916,(R (R Z7188 u74 74) u77 77)⟩,⟨(R u32 Z1531 32),Z2776,Z5303,(R Z7363 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R (R Z7405 u52 52) u77 77) u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1600 96),Z2958,Z5732⟩,⟨⟨Z365,(R (R Z7606 u52 52) u116 116),Z365,Z365⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3424,(R Z6855 u125 125)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R (R Z7842 u52 52) u116 116) u123 123) u125 125),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3762,(R (R Z7075 u77 77) u105 105)⟩,⟨(R u96 Z1235 96),(R u48 Z2403 48),Z5104,(R (R Z7225 u74 74) u123 123)⟩⟩,⟨⟨⟨Z159,(R (R Z7454 u77 77) u105 105),Z159,Z159⟩,(R u96 Z1645 96),Z3109,(R (R (R Z6326 u52 52) u77 77) u116 116)⟩,⟨⟨Z512,(R Z7746 u123 123),Z512,Z512⟩,Z1950,Z3491,(R (R Z6914 u74 74) u122 122)⟩,⟨(R (R Z933 u81 81) u114 114),Z2224,Z3862,(R Z7144 u125 125)⟩,⟨(R u89 Z1338 89),(R u48 Z2458 48),Z5158,(R (R Z7273 u74 74) u105 105)⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),(R (R (R Z7487 u77 77) u122 122) u125 125),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,(R (R Z1759 u97 97) u114 114),(R u48 (R u32 Z3274 32) 48),(R (R Z6725 u52 52) u116 116)⟩,⟨⟨(R Z612 u74 74),(R (R (R Z7776 u52 52) u105 105) u116 116),(R Z612 u74 74),(R Z612 u74 74)⟩,Z1990,Z3618,Z7001⟩,⟨Z1027,(R u112 Z2286 112),Z3884,(R (R Z7171 u122 122) u125 125)⟩,⟨(R u96 Z1451 96),(R u112 Z2485 112),Z5259,(R Z7313 u105 105)⟩⟩,⟨⟨⟨Z300,(R Z7547 u105 105),Z300,Z300⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3328,(R Z6784 u77 77)⟩,⟨⟨Z680,(R (R (R Z7806 u52 52) u116 116) u123 123),Z680,Z680⟩,(R u48 Z2045 48),Z3677,(R (R Z7035 u122 122) u125 125)⟩,⟨(R Z1142 u85 85),(R u48 Z2350 48),Z5022,(R (R Z7194 u74 74) u77 77)⟩,⟨(R u32 Z1535 32),(R (R Z2783 u114 114) u117 117),Z5368,(R Z7370 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R (R Z7416 u77 77) u105 105),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u96 Z1604 96),(R (R Z2967 u50 50) u57 57),Z5744⟩,⟨⟨Z380,(R (R Z7617 u105 105) u125 125),Z380,Z380⟩,Z1906,Z3436,(R (R (R Z6872 u52 52) u116 116) u123 123)⟩,⟨(R u112 (R u96 Z819 96) 112),Z2145,Z3813,(R Z7088 u105 105)⟩,⟨(R u96 Z1242 96),(R u48 Z2411 48),Z5127,(R (R Z7255 u74 74) u123 123)⟩⟩,⟨⟨⟨Z179,(R (R Z7460 u77 77) u125 125),Z179,Z179⟩,(R u96 Z1650 96),(R (R Z3131 u53 53) u57 57),(R Z6566 u125 125)⟩,⟨⟨(R Z536 u9 9),(R (R Z7752 u105 105) u123 123),(R Z536 u9 9),(R Z536 u9 9)⟩,Z1957,Z3517,(R Z6925 u105 105)⟩,⟨(R u51 Z946 51),(R (R Z2241 u105 105) u123 123),Z3869,(R Z7149 u122 122)⟩,⟨Z1394,(R u112 Z2472 112),Z5178,(R (R (R (R Z7282 u52 52) u74 74) u116 116) u125 125)⟩⟩,⟨⟨⟨Z263,(R Z7494 u105 105),Z263,Z263⟩,Z1765,(R u112 (R u96 Z3300 96) 112),(R Z6755 u74 74)⟩,⟨⟨Z622,(R (R (R Z7784 u52 52) u116 116) u122 122),Z622,Z622⟩,Z2007,Z3635,(R Z7007 u123 123)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z2306,Z4761,(R Z7175 u74 74)⟩,⟨(R u96 Z1458 96),(R u51 (R u49 Z2591 49) 51),Z5265,(R (R Z7326 u52 52) u116 116)⟩⟩,⟨⟨⟨Z317,(R (R (R Z7556 u52 52) u116 116) u125 125),Z317,Z317⟩,Z1831,Z3339,(R (R Z6800 u52 52) u116 116)⟩,⟨⟨Z735,(R (R Z7817 u123 123) u125 125),Z735,Z735⟩,(R u112 Z2061 112),Z3699,(R (R Z7046 u74 74) u105 105)⟩,⟨(R u21 Z1160 21),(R u48 Z2361 48),Z5064,(R (R (R Z7200 u74 74) u77 77) u123 123)⟩,⟨(R u96 Z1549 96),(R u119 Z2823 119),Z5459,(R (R (R Z7377 u52 52) u105 105) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z7387 u52 52) u116 116) u125 125),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u32 Z1575 32),(R u119 (R (R Z2839 u115 115) u117 117) 119),Z5603⟩,⟨⟨(R Z348 u67 67),(R Z7594 u122 122),(R Z348 u67 67),(R Z348 u67 67)⟩,Z1848,Z3385,(R (R Z6842 u52 52) u116 116)⟩,⟨⟨Z740,(R (R Z7824 u105 105) u122 122),Z740,Z740⟩,(R u112 Z2071 112),Z3721,Z7060⟩,⟨(R Z1195 u85 85),(R u112 Z2376 112),Z5071,(R Z7217 u74 74)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7445 u77 77),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1632 32),(R u51 Z3016 51),Z6030⟩,⟨⟨(R u89 (R u65 Z446 65) 89),(R Z7626 u125 125),(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,Z1924,Z3447,Z6893⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z2187 u74 74) u105 105) u122 122),Z3831,(R Z7130 u105 105)⟩,⟨(R u121 (R u89 Z1284 89) 121),(R u112 Z2432 112),Z5141,(R (R Z7264 u74 74) u125 125)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z7469 u77 77) u105 105),(R Z189 u67 67),(R Z189 u67 67)⟩,Z1712,Z3184,(R (R (R Z6632 u52 52) u105 105) u116 116)⟩,⟨⟨(R Z562 u67 67),(R (R (R Z7758 u52 52) u116 116) u125 125),(R Z562 u67 67),(R Z562 u67 67)⟩,Z1971,Z3531,(R Z6952 u105 105)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u48 Z2261 48),Z3875,(R (R Z7157 u105 105) u125 125)⟩,⟨(R u32 Z1430 32),(R u112 Z2477 112),Z5211,(R Z7298 u77 77)⟩⟩,⟨⟨⟨Z286,(R (R Z7525 u52 52) u116 116),Z286,Z286⟩,Z1783,Z3319,Z6766⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z7794 u122 122) u123 123),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z2018,Z3656,(R (R (R Z7016 u52 52) u105 105) u116 116)⟩,⟨(R u21 Z1105 21),Z2314,Z4869,(R (R Z7185 u74 74) u122 122)⟩,⟨(R u32 Z1521 32),(R (R Z2759 u50 50) u53 53),Z5287,(R Z7360 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z7398 u77 77),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1581 32),(R u119 Z2869 119),Z5712⟩,⟨⟨Z353,Z7600,Z353,Z353⟩,(R Z1870 u116 116),Z3399,Z6851⟩,⟨⟨(R Z774 u77 77),(R (R (R Z7835 u52 52) u116 116) u123 123),(R Z774 u77 77),(R Z774 u77 77)⟩,Z2084,Z3759,(R Z7067 u125 125)⟩,⟨(R u32 Z1221 32),(R u112 Z2386 112),Z5091,(R (R (R Z7221 u52 52) u74 74) u116 116)⟩⟩,⟨⟨⟨Z141,(R (R Z7451 u77 77) u123 123),Z141,Z141⟩,(R u32 Z1642 32),(R (R (R Z3100 u116 116) u122 122) u123 123),(R Z6142 u105 105)⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z7740 u125 125),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,Z1934,Z3460,(R Z6899 u123 123)⟩,⟨(R Z930 u81 81),Z2204,Z3854,(R (R Z7139 u52 52) u116 116)⟩,⟨(R u89 (R Z1301 u81 81) 89),(R u112 Z2436 112),Z5146,(R (R Z7270 u74 74) u123 123)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R (R Z7476 u52 52) u77 77) u116 116) u122 122),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3234,(R (R (R Z6670 u52 52) u116 116) u125 125)⟩,⟨⟨Z588,(R (R Z7770 u52 52) u116 116),Z588,Z588⟩,Z1975,Z3615,(R Z6970 u125 125)⟩,⟨Z1016,(R u112 Z2279 112),Z3879,(R (R (R Z7162 u52 52) u116 116) u125 125)⟩,⟨(R u96 Z1445 96),(R u112 Z2481 112),Z5242,(R (R Z7304 u77 77) u122 122)⟩⟩,⟨⟨⟨Z297,(R (R Z7540 u52 52) u116 116),Z297,Z297⟩,Z1796,Z3325,(R Z6772 u105 105)⟩,⟨⟨Z677,(R (R Z7801 u105 105) u123 123),Z677,Z677⟩,Z2025,Z3668,(R (R (R Z7024 u52 52) u116 116) u122 122)⟩,⟨Z1138,(R (R (R Z2346 u77 77) u105 105) u125 125),Z4926,(R (R Z7189 u74 74) u77 77)⟩,⟨(R u32 Z1532 32),Z2780,Z5304,(R (R Z7364 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z7410 u77 77) u125 125),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1601 96),Z2959,Z5733⟩,⟨⟨Z377,(R Z7611 u125 125),Z377,Z377⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3427,(R (R Z6857 u52 52) u116 116)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7852 u122 122) u123 123) u125 125),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3763,(R (R Z7079 u77 77) u122 122)⟩,⟨(R u96 Z1236 96),(R u48 Z2404 48),Z5110,(R (R Z7226 u74 74) u125 125)⟩⟩,⟨⟨⟨(R Z163 u2 2),(R (R (R Z7455 u52 52) u77 77) u116 116),(R Z163 u2 2),(R Z163 u2 2)⟩,(R u96 Z1646 96),Z3115,(R (R (R Z6328 u52 52) u77 77) u116 116)⟩,⟨⟨Z517,(R Z7747 u125 125),Z517,Z517⟩,Z1953,Z3493,(R (R Z6915 u74 74) u123 123)⟩,⟨(R (R Z934 u81 81) u114 114),Z2233,Z3863,(R Z7145 u105 105)⟩,⟨(R (R Z1359 u74 74) u122 122),(R u48 Z2462 48),Z5160,(R (R (R Z7276 u74 74) u105 105) u123 123)⟩⟩,⟨⟨⟨Z247,Z7491,Z247,Z247⟩,(R (R Z1761 u97 97) u114 114),(R u48 (R u32 Z3280 32) 48),Z6738⟩,⟨⟨(R Z614 u74 74),(R (R Z7779 u105 105) u122 122),(R Z614 u74 74),(R Z614 u74 74)⟩,Z1999,Z3619,(R (R Z7003 u52 52) u116 116)⟩,⟨(R Z1040 u116 116),(R u112 Z2287 112),Z4744,(R (R Z7172 u123 123) u125 125)⟩,⟨(R u96 Z1452 96),(R u112 Z2487 112),Z5260,(R (R Z7314 u52 52) u116 116)⟩⟩,⟨⟨⟨Z308,(R (R Z7551 u105 105) u125 125),Z308,Z308⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3333,(R (R (R Z6787 u52 52) u77 77) u116 116)⟩,⟨⟨Z695,(R (R (R Z7807 u52 52) u116 116) u125 125),Z695,Z695⟩,(R u48 Z2048 48),Z3680,(R (R Z7038 u74 74) u77 77)⟩,⟨(R Z1143 u85 85),(R u48 Z2351 48),Z5049,(R (R (R Z7195 u74 74) u77 77) u105 105)⟩,⟨(R u96 Z1546 96),(R (R Z2785 u114 114) u117 117),Z5436,(R (R Z7371 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R (R Z7417 u52 52) u77 77) u116 116),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z1605 96),(R (R Z2970 u50 50) u57 57),Z5745⟩,⟨⟨Z400,(R (R Z7618 u52 52) u116 116),Z400,Z400⟩,(R (R Z1918 u97 97) u117 117),Z3437,(R (R (R Z6873 u52 52) u116 116) u125 125)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2146,Z3816,(R (R Z7089 u52 52) u116 116)⟩,⟨(R u96 Z1244 96),(R u112 Z2428 112),Z5133,(R Z7257 u74 74)⟩⟩,⟨⟨⟨Z180,(R (R Z7461 u77 77) u105 105),Z180,Z180⟩,(R u96 Z1651 96),Z3158,(R (R Z6580 u52 52) u116 116)⟩,⟨⟨Z550,(R (R Z7753 u105 105) u125 125),Z550,Z550⟩,Z1958,Z3521,(R Z6930 u123 123)⟩,⟨(R u51 Z955 51),Z2242,Z3870,(R Z7151 u125 125)⟩,⟨(R u89 Z1397 89),(R u112 Z2473 112),Z5183,(R (R (R Z7290 u74 74) u122 122) u123 123)⟩⟩,⟨⟨⟨Z267,(R (R Z7495 u52 52) u116 116),Z267,Z267⟩,Z1770,(R u112 (R u96 Z3306 96) 112),(R Z6756 u74 74)⟩,⟨⟨Z628,(R (R (R Z7785 u52 52) u116 116) u123 123),Z628,Z628⟩,(R u119 Z2009 119),Z3637,(R Z7008 u125 125)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z2307,Z4763,(R Z7179 u74 74)⟩,⟨Z1466,Z2734,Z5266,Z7327⟩⟩,⟨⟨⟨Z320,Z7588,Z320,Z320⟩,Z1833,Z3351,Z6808⟩,⟨⟨Z736,(R (R (R Z7818 u52 52) u105 105) u116 116),Z736,Z736⟩,(R u112 Z2064 112),Z3701,(R (R (R Z7047 u52 52) u74 74) u116 116)⟩,⟨(R u119 Z1181 119),(R u48 Z2362 48),Z5065,(R (R (R Z7201 u74 74) u77 77) u125 125)⟩,⟨(R u96 Z1556 96),(R u119 Z2833 119),Z5491,(R Z7378 u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7395 u122 122) u123 123),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u32 Z1576 32),Z2840,Z5656⟩,⟨⟨(R Z349 u67 67),(R Z7595 u123 123),(R Z349 u67 67),(R Z349 u67 67)⟩,Z1859,Z3394,(R Z6846 u123 123)⟩,⟨⟨Z749,(R (R Z7825 u105 105) u123 123),Z749,Z749⟩,(R u112 Z2073 112),Z3722,(R (R Z7062 u52 52) u116 116)⟩,⟨(R u32 Z1209 32),(R u112 Z2377 112),Z5072,(R Z7218 u74 74)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z7446 u77 77) u105 105),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1633 32),(R u51 Z3017 51),(R (R Z6080 u52 52) u116 116)⟩,⟨⟨Z471,(R (R Z7735 u52 52) u116 116),Z471,Z471⟩,Z1925,Z3452,(R Z6894 u105 105)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z2188 u74 74) u122 122),Z3832,(R (R Z7131 u52 52) u116 116)⟩,⟨(R u121 (R u89 Z1290 89) 121),(R u112 Z2433 112),Z5143,(R (R Z7265 u74 74) u105 105)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R (R Z7471 u77 77) u105 105) u122 122),(R Z190 u67 67),(R Z190 u67 67)⟩,Z1723,(R (R Z3207 u122 122) u125 125),(R (R Z6656 u52 52) u116 116)⟩,⟨⟨(R Z564 u67 67),(R (R Z7766 u122 122) u123 123),(R Z564 u67 67),(R Z564 u67 67)⟩,Z1972,Z3533,(R (R Z6953 u52 52) u116 116)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u112 Z2269 112),Z3876,(R (R Z7158 u52 52) u116 116)⟩,⟨(R u32 Z1432 32),(R u112 Z2478 112),Z5217,(R Z7299 u77 77)⟩⟩,⟨⟨⟨Z294,(R (R Z7533 u52 52) u116 116),Z294,Z294⟩,(R u51 Z1784 51),Z3321,Z6769⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z7795 u122 122) u125 125),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R u119 Z2019 119),Z3661,(R Z7017 u105 105)⟩,⟨Z1121,Z2315,Z4904,(R (R Z7186 u74 74) u123 123)⟩,⟨(R u32 Z1522 32),Z2774,Z5292,(R Z7361 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z7403 u77 77),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1582 32),(R u119 Z2870 119),Z5720⟩,⟨⟨Z354,(R Z7604 u125 125),Z354,Z354⟩,Z1871,Z3412,(R Z6853 u122 122)⟩,⟨⟨Z777,(R (R (R (R Z7840 u52 52) u116 116) u122 122) u123 123),Z777,Z777⟩,(R (R Z2105 u9 9) u33 33),Z3760,(R Z7073 u77 77)⟩,⟨(R u96 Z1229 96),(R u112 Z2387 112),Z5097,(R Z7222 u74 74)⟩⟩,⟨⟨⟨Z146,(R (R Z7452 u77 77) u125 125),Z146,Z146⟩,(R u96 Z1643 96),(R (R Z3101 u122 122) u123 123),(R Z6178 u74 74)⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z7741 u105 105),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,Z1940,Z3465,(R Z6904 u74 74)⟩,⟨(R (R Z931 u81 81) u114 114),Z2205,Z3860,(R Z7142 u122 122)⟩,⟨Z1307,(R u112 Z2437 112),Z5147,(R (R Z7271 u74 74) u125 125)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R (R Z7477 u52 52) u77 77) u116 116) u123 123),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z3235 u55 55),(R (R (R Z6672 u52 52) u116 116) u125 125)⟩,⟨⟨Z590,(R Z7774 u123 123),Z590,Z590⟩,Z1976,Z3616,(R Z6994 u105 105)⟩,⟨Z1017,(R u112 Z2281 112),Z3880,(R Z7165 u123 123)⟩,⟨(R u96 Z1446 96),(R u112 Z2483 112),Z5247,(R (R Z7306 u77 77) u125 125)⟩⟩,⟨⟨⟨Z298,(R Z7545 u125 125),Z298,Z298⟩,(R (R Z1812 u97 97) u115 115),Z3326,(R (R Z6773 u52 52) u116 116)⟩,⟨⟨Z678,(R (R Z7802 u105 105) u125 125),Z678,Z678⟩,(R u48 Z2035 48),Z3670,(R (R (R Z7025 u52 52) u116 116) u123 123)⟩,⟨Z1139,(R (R (R Z2347 u77 77) u105 105) u125 125),Z4932,(R (R Z7192 u74 74) u77 77)⟩,⟨(R u32 Z1533 32),(R (R Z2781 u114 114) u117 117),Z5305,(R Z7368 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z7413 u77 77),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1602 96),Z2962,Z5738⟩,⟨⟨Z378,(R (R (R Z7612 u52 52) u105 105) u116 116),Z378,Z378⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3433,(R Z6861 u123 123)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2136,Z3764,(R (R Z7081 u77 77) u125 125)⟩,⟨(R u96 Z1238 96),(R u48 Z2405 48),Z5116,(R (R Z7250 u74 74) u105 105)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z7458 u77 77) u122 122),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u96 Z1647 96),Z3121,(R Z6374 u105 105)⟩,⟨⟨Z518,(R (R (R Z7748 u52 52) u105 105) u116 116),Z518,Z518⟩,Z1955,Z3495,Z6919⟩,⟨Z936,(R (R Z2238 u105 105) u123 123),Z3866,(R (R Z7146 u52 52) u116 116)⟩,⟨Z1360,(R u48 Z2468 48),Z5167,(R (R (R (R Z7280 u52 52) u74 74) u116 116) u122 122)⟩⟩,⟨⟨⟨Z261,Z7492,Z261,Z261⟩,(R (R Z1762 u97 97) u114 114),(R u48 (R u32 Z3283 32) 48),(R (R Z6742 u52 52) u116 116)⟩,⟨⟨(R Z617 u74 74),(R (R Z7780 u105 105) u123 123),(R Z617 u74 74),(R Z617 u74 74)⟩,(R Z2002 u55 55),Z3620,Z7004⟩,⟨(R Z1041 u116 116),Z2295,Z4751,(R (R Z7173 u74 74) u77 77)⟩,⟨(R u96 Z1456 96),(R u51 (R u49 Z2589 49) 51),Z5263,Z7324⟩⟩,⟨⟨⟨Z309,(R (R (R Z7554 u52 52) u116 116) u122 122),Z309,Z309⟩,Z1818,Z3335,Z6793⟩,⟨⟨Z697,(R (R Z7815 u122 122) u123 123),Z697,Z697⟩,(R u48 Z2050 48),Z3684,(R Z7039 u74 74)⟩,⟨(R Z1145 u85 85),(R u48 Z2352 48),Z5058,(R (R (R (R Z7196 u52 52) u74 74) u77 77) u116 116)⟩,⟨(R u96 Z1547 96),(R u119 Z2821 119),Z5440,(R Z7375 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z7421 u77 77) u123 123),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u96 Z1606 96),(R (R Z2971 u50 50) u57 57),Z5746⟩,⟨⟨Z401,(R (R (R Z7620 u52 52) u116 116) u122 122),Z401,Z401⟩,(R (R Z1920 u97 97) u117 117),Z3439,(R (R Z6881 u122 122) u123 123)⟩,⟨(R u112 (R u96 Z823 96) 112),Z2156,Z3823,Z7099⟩,⟨(R u96 Z1245 96),(R u112 Z2429 112),Z5138,(R (R (R Z7259 u52 52) u74 74) u116 116)⟩⟩,⟨⟨⟨Z186,(R (R (R Z7462 u52 52) u77 77) u116 116),Z186,Z186⟩,(R u96 Z1653 96),Z3163,(R (R Z6606 u52 52) u116 116)⟩,⟨⟨Z557,(R (R Z7754 u52 52) u116 116),Z557,Z557⟩,Z1960,Z3522,(R Z6937 u77 77)⟩,⟨Z967,(R u48 Z2247 48),Z3871,(R (R (R Z7152 u52 52) u105 105) u116 116)⟩,⟨(R u89 Z1400 89),(R u112 Z2474 112),Z5184,(R (R (R Z7291 u74 74) u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z7498 u122 122),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u51 Z1773 51),(R u112 (R u96 Z3309 96) 112),(R (R (R Z6758 u52 52) u74 74) u116 116)⟩,⟨⟨Z634,(R (R (R Z7786 u52 52) u116 116) u125 125),Z634,Z634⟩,(R u119 Z2015 119),Z3639,(R (R Z7010 u52 52) u116 116)⟩,⟨Z1095,Z2310,Z4773,(R Z7180 u74 74)⟩,⟨(R u21 Z1480 21),Z2754,Z5267,(R Z7331 u125 125)⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z7590 u105 105),(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z1843 u52 52),Z3352,(R (R Z6812 u52 52) u116 116)⟩,⟨⟨Z737,(R (R (R (R Z7820 u52 52) u105 105) u116 116) u122 122),Z737,Z737⟩,(R u112 Z2065 112),Z3703,(R (R Z7050 u74 74) u122 122)⟩,⟨Z1191,(R u48 Z2363 48),Z5068,(R Z7202 u74 74)⟩,⟨(R u96 Z1557 96),(R u119 (R (R Z2834 u115 115) u117 117) 119),Z5492,(R (R Z7381 u105 105) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7396 u122 122) u125 125),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1578 32),(R Z2864 u55 55),Z5658⟩,⟨⟨(R Z351 u67 67),(R Z7596 u125 125),(R Z351 u67 67),(R Z351 u67 67)⟩,Z1866,Z3395,Z6848⟩,⟨⟨(R Z772 u77 77),(R (R Z7826 u105 105) u125 125),(R Z772 u77 77),(R Z772 u77 77)⟩,(R u112 Z2074 112),Z3756,(R Z7065 u122 122)⟩,⟨(R u32 Z1215 32),(R u112 Z2378 112),Z5077,(R Z7219 u74 74)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z7447 u52 52) u77 77) u116 116),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1636 32),(R u51 Z3019 51),(R Z6090 u122 122)⟩,⟨⟨Z472,(R Z7738 u122 122),Z472,Z472⟩,Z1930,Z3455,(R (R Z6895 u52 52) u116 116)⟩,⟨Z920,Z2189,Z3847,Z7132⟩,⟨(R u121 (R u89 Z1296 89) 121),(R u112 Z2434 112),Z5144,(R (R (R Z7266 u52 52) u74 74) u116 116)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R (R Z7472 u77 77) u105 105) u123 123),(R Z191 u67 67),(R Z191 u67 67)⟩,(R (R Z1733 u33 33) u50 50),(R Z3208 u125 125),(R (R (R Z6664 u52 52) u116 116) u122 122)⟩,⟨⟨Z565,(R (R Z7768 u123 123) u125 125),Z565,Z565⟩,Z1973,Z3613,Z6961⟩,⟨Z989,(R u112 Z2273 112),Z3877,(R (R (R Z7160 u52 52) u116 116) u122 122)⟩,⟨(R u96 Z1440 96),(R u112 Z2479 112),Z5224,(R (R Z7300 u77 77) u105 105)⟩⟩,⟨⟨⟨Z295,Z7534,Z295,Z295⟩,(R u51 Z1785 51),Z3322,Z6770⟩,⟨⟨Z671,(R (R Z7796 u123 123) u125 125),Z671,Z671⟩,(R u119 Z2020 119),Z3665,(R (R Z7019 u105 105) u122 122)⟩,⟨Z1133,(R (R (R Z2344 u77 77) u105 105) u125 125),Z4910,(R (R Z7187 u74 74) u125 125)⟩,⟨(R u32 Z1523 32),Z2775,Z5293,Z7362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z7404 u77 77) u105 105),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 Z1599 96),(R Z2892 u116 116),Z5727⟩,⟨⟨Z359,(R Z7605 u105 105),Z359,Z359⟩,(R (R Z1892 u33 33) u53 53),Z3417,(R Z6854 u123 123)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R (R Z7841 u52 52) u116 116) u122 122) u125 125),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3761,(R Z7074 u77 77)⟩,⟨(R u96 Z1232 96),(R u112 Z2388 112),Z5100,(R (R Z7224 u74 74) u122 122)⟩⟩,⟨⟨⟨Z158,(R Z7453 u77 77),Z158,Z158⟩,(R u96 Z1644 96),Z3108,(R Z6182 u74 74)⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z7742 u52 52) u116 116),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,Z1943,Z3488,(R Z6908 u74 74)⟩,⟨(R (R Z932 u81 81) u114 114),Z2214,Z3861,(R Z7143 u123 123)⟩,⟨Z1327,(R u48 Z2456 48),Z5152,(R (R (R (R Z7272 u52 52) u74 74) u105 105) u116 116)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R (R Z7478 u52 52) u77 77) u116 116) u125 125),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1749,(R (R Z3260 u123 123) u125 125),Z6722⟩,⟨⟨Z591,(R Z7775 u125 125),Z591,Z591⟩,Z1977,Z3617,(R (R Z6995 u52 52) u116 116)⟩,⟨Z1018,(R u112 Z2285 112),Z3881,(R (R Z7170 u122 122) u123 123)⟩,⟨(R u96 Z1450 96),(R u112 Z2484 112),Z5258,Z7312⟩⟩,⟨⟨⟨Z299,(R (R (R Z7546 u52 52) u105 105) u116 116),Z299,Z299⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3327,(R Z6777 u123 123)⟩,⟨⟨Z679,(R (R (R Z7805 u52 52) u116 116) u122 122),Z679,Z679⟩,(R u48 Z2039 48),Z3675,(R (R (R Z7026 u52 52) u116 116) u125 125)⟩,⟨Z1140,(R u48 Z2349 48),Z5007,(R (R Z7193 u74 74) u77 77)⟩,⟨(R u32 Z1534 32),(R (R Z2782 u114 114) u117 117),Z5306,(R Z7369 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z7415 u77 77),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u96 Z1603 96),Z2965,Z5743⟩,⟨⟨Z379,(R (R Z7615 u105 105) u122 122),Z379,Z379⟩,Z1899,Z3434,(R (R (R Z6863 u52 52) u105 105) u116 116)⟩,⟨(R u112 (R u96 Z813 96) 112),Z2144,Z3810,Z7087⟩,⟨(R u96 Z1241 96),(R u48 Z2406 48),Z5122,(R (R (R Z7251 u52 52) u74 74) u116 116)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R Z7459 u77 77) u123 123),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u96 Z1649 96),(R (R Z3130 u53 53) u57 57),(R (R Z6548 u52 52) u116 116)⟩,⟨⟨Z519,(R Z7749 u105 105),Z519,Z519⟩,Z1956,Z3496,Z6923⟩,⟨(R u51 Z943 51),(R (R Z2239 u105 105) u123 123),Z3868,Z7147⟩,⟨(R u89 Z1388 89),(R u48 Z2471 48),Z5173,(R (R (R (R Z7281 u52 52) u74 74) u116 116) u123 123)⟩⟩,⟨⟨⟨Z262,Z7493,Z262,Z262⟩,(R (R Z1763 u97 97) u114 114),(R u48 (R u32 Z3284 32) 48),(R Z6751 u74 74)⟩,⟨⟨Z621,(R (R Z7781 u105 105) u125 125),Z621,Z621⟩,Z2004,Z3632,(R Z7006 u122 122)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z2301,Z4757,(R Z7174 u74 74)⟩,⟨(R u96 Z1457 96),(R u51 (R u49 Z2590 49) 51),Z5264,(R Z7325 u105 105)⟩⟩,⟨⟨⟨Z310,(R (R (R Z7555 u52 52) u116 116) u123 123),Z310,Z310⟩,Z1822,Z3337,(R Z6799 u105 105)⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R (R Z7816 u122 122) u125 125),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,(R u112 Z2058 112),Z3697,(R Z7045 u74 74)⟩,⟨Z1148,(R u48 Z2360 48),Z5062,(R (R (R Z7199 u74 74) u77 77) u122 122)⟩,⟨(R u96 Z1548 96),(R u119 Z2822 119),Z5441,(R Z7376 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z7422 u77 77) u125 125),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u96 Z1607 96),(R u51 Z3004 51),Z5799⟩,⟨⟨Z403,(R (R (R Z7621 u52 52) u116 116) u123 123),Z403,Z403⟩,(R (R Z1922 u97 97) u117 117),Z3445,(R (R Z6883 u123 123) u125 125)⟩,⟨Z883,(R (R (R Z2185 u74 74) u105 105) u122 122),Z3829,(R (R Z7101 u52 52) u116 116)⟩,⟨(R u96 Z1247 96),(R u112 Z2430 112),Z5139,(R (R Z7262 u74 74) u122 122)⟩⟩,⟨⟨⟨Z187,(R (R Z7465 u77 77) u122 122),Z187,Z187⟩,(R u96 Z1655 96),Z3164,(R (R Z6608 u52 52) u116 116)⟩,⟨⟨(R Z559 u67 67),(R (R (R Z7756 u52 52) u116 116) u122 122),(R Z559 u67 67),(R Z559 u67 67)⟩,Z1967,Z3524,(R (R Z6939 u77 77) u105 105)⟩,⟨(R (R Z984 u81 81) u115 115),(R u48 Z2259 48),Z3872,(R Z7153 u105 105)⟩,⟨Z1403,(R u112 Z2475 112),Z5185,(R (R (R Z7292 u74 74) u123 123) u125 125)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z7500 u125 125),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u51 Z1775 51),(R u112 (R u96 Z3310 96) 112),(R (R Z6762 u74 74) u123 123)⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z7788 u122 122),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,Z2016,Z3641,(R Z7014 u123 123)⟩,⟨(R u21 Z1101 21),Z2312,Z4779,(R (R Z7181 u74 74) u105 105)⟩,⟨(R u21 Z1486 21),(R (R Z2756 u50 50) u53 53),Z5272,(R Z7355 u105 105)⟩⟩,⟨⟨⟨Z341,(R (R Z7591 u52 52) u116 116),Z341,Z341⟩,Z1845,Z3372,(R Z6815 u122 122)⟩,⟨⟨Z738,(R (R (R (R Z7821 u52 52) u105 105) u116 116) u123 123),Z738,Z738⟩,(R u112 Z2067 112),Z3704,Z7055⟩,⟨(R u119 Z1192 119),(R u48 Z2364 48),Z5069,(R Z7207 u74 74)⟩,⟨(R u96 Z1558 96),(R u119 (R (R Z2835 u115 115) u117 117) 119),Z5506,(R (R (R Z7385 u52 52) u116 116) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14727 ok14727)
