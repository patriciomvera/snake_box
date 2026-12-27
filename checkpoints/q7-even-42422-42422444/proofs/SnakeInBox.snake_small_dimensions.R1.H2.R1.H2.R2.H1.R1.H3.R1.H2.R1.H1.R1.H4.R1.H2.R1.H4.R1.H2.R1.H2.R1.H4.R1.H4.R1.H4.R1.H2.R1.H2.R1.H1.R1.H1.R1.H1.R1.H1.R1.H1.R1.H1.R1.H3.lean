import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s22563 : Store4 := (node (node (node (node (node (node (lf 1589410) (lf 1144024267454660680) (lf 1589410) (lf 1589410)) (node (lf 16510288055) (lf 9371846803936382615596) (lf 16510288055) (lf 16510288055)) (node (lf 729169) (lf 9076743918260092289038) (lf 729169) (lf 729169)) (node (lf 3490139) (lf 1108019656671526962) (lf 3490139) (lf 3490139))) (node (node (lf 417819) (lf 7600815242275805528080) (lf 417819) (lf 417819)) (node (lf 4228309023) (lf 9371927874227233570870) (lf 4228309023) (lf 4228309023)) (node (lf 132507057856689) (lf 108856349065238) (lf 132507057856689) (lf 132507057856689)) (lf 900827137522073616)) (node (node (lf 10551816850933027127318) (lf 7379517368183718068248) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 127556839325832) (lf 9002650693891923230728) (lf 127556839325832) (lf 127556839325832)) (node (lf 69827243499579) (lf 84665751093274) (lf 69827243499579) (lf 69827243499579)) (lf 783715955963707422)) (node (node (lf 104465417232526) (lf 7379472340983537303592) (lf 104465417232526) (lf 104465417232526)) (node (lf 134704470204565) (lf 127552476479496) (lf 134704470204565) (lf 134704470204565)) (node (lf 3522845) (lf 1108019656671526948) (lf 3522845) (lf 3522845)) (lf 900815593925050414))) (node (node (node (lf 24740957921293) (lf 1080977171206242382) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622839) (lf 7822230230848925761582) (lf 16711622839) (lf 16711622839)) (node (lf 16577798375) (lf 1125981278890541076) (lf 16577798375) (lf 16577798375)) (node (lf 3309929) (lf 135253218738246) (lf 3309929) (lf 3309929))) (node (node (lf 116560313385109) (lf 9371729694952907980816) (lf 116560313385109) (lf 116560313385109)) (node (lf 401441) (lf 8855401042256591503444) (lf 401441) (lf 401441)) (node (lf 68727329169461) (lf 135247849373718) (lf 68727329169461) (lf 68727329169461)) (lf 878296495538143256)) (node (node (lf 30239724216359) (lf 7379454319987958022172) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939109294114897932) (lf 693629111150755848) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 114852675792889672658288700) (lf 9224263834251578359834) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1116982328389730334)) (node (node (lf 11879702697) (lf 7379517376979811090472) (lf 11879702697) (lf 11879702697)) (node (lf 5973401673) (lf 9395535884) (lf 5973401673) (lf 5973401673)) (node (lf 3244331) (lf 1107994367903711270) (lf 3244331) (lf 3244331)) (lf 900827139937992756))) (node (node (node (lf 25840603766799) (lf 1135024764781297750) (lf 25840603766799) (lf 25840603766799)) (node (lf 138001528610971) (lf 9298239972726016966702) (lf 138001528610971) (lf 138001528610971)) (node (lf 1117024664621465768) (lf 81367216242708) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3424633)) (node (node (lf 10268868744) (lf 9298086833846011674640) (lf 10268868744) (lf 10268868744)) (node (lf 178126521434181) (lf 135248588226582) (lf 178126521434181) (lf 178126521434181)) (node (lf 69826975031351) (lf 135247849472022) (lf 69826975031351) (lf 69826975031351)) (lf 1080953530968047640)) (node (node (lf 101166882300040) (lf 7822320292945868685340) (lf 101166882300040) (lf 101166882300040)) (node (lf 13893197967) (lf 74770146426888) (lf 13893197967) (lf 13893197967)) (node (lf 17114783935) (lf 137447141097508) (lf 17114783935) (lf 17114783935)) (lf 918826693899681832)) (node (node (lf 11289920815357227335731) (lf 7896134297435675148328) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 16846119123) (lf 115458116829196) (lf 16846119123) (lf 16846119123)) (node (lf 3408193) (lf 409642) (lf 3408193) (lf 3408193)) (lf 918834390481076278))) (node (node (node (lf 82209907429036952849055752) (lf 6641512492847125954576) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685107381) (lf 9371873829932193398836) (lf 12685107381) (lf 12685107381)) (node (lf 13429734148749316948012) (lf 8707809040083765051412) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3441023)) (node (node (lf 119857371906203) (lf 7527028270378879615000) (lf 119857371906203) (lf 119857371906203)) (node (lf 1035941177416278210) (lf 891820487016497220) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 66528440393833) (lf 1098993765584617494) (lf 66528440393833) (lf 66528440393833)) (lf 900827138327379996)) (node (node (lf 33538124849165) (lf 7822194193255813709854) (lf 33538124849165) (lf 33538124849165)) (node (lf 119860996235458) (lf 1125974681820905480) (lf 119860996235458) (lf 119860996235458)) (node (lf 3408145) (lf 945866977925742628) (lf 3408145) (lf 3408145)) (lf 900827139401121836)) (node (node (lf 134153036562613) (lf 9371729710346070769708) (lf 134153036562613) (lf 134153036562613)) (node (lf 8389369933) (lf 78068681326606) (lf 8389369933) (lf 8389369933)) (node (lf 3162443) (lf 909835981346619442) (lf 3162443) (lf 3162443)) (lf 963872585778118714)))) (node (node (node (node (lf 40134926016521) (lf 954875284275494988) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825655861) (lf 8043699245025388494892) (lf 3825655861) (lf 3825655861)) (node (lf 1892547) (lf 135249460641806) (lf 1892547) (lf 1892547)) (node (lf 3408225) (lf 9224281871739832057924) (lf 3408225) (lf 3408225))) (node (node (lf 3556974613) (lf 9371702673355143708688) (lf 3556974613) (lf 3556974613)) (node (lf 8523341855) (lf 9371864826031473524794) (lf 8523341855) (lf 8523341855)) (node (lf 132506990739632) (lf 294934) (lf 132506990739632) (lf 132506990739632)) (lf 954852740864573456)) (node (node (lf 12819095707) (lf 7527172385566955733016) (lf 12819095707) (lf 12819095707)) (node (lf 1486246156383649867) (lf 666607514057605128) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 140204578660539) (lf 1107970178647638042) (lf 140204578660539) (lf 140204578660539)) (lf 878304192522305566)) (node (node (lf 1450033) (lf 9371720700947792756776) (lf 1450033) (lf 1450033)) (node (lf 134154714382484) (lf 9076897037348888281096) (lf 134154714382484) (lf 134154714382484)) (node (lf 3522847) (lf 108856349179942) (lf 3522847) (lf 3522847)) (lf 927837191689322542))) (node (node (node (lf 1207006484530069517) (lf 1144027565989544014) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12416524441) (lf 7822239238048180518958) (lf 12416524441) (lf 12416524441)) (node (lf 66528037642313) (lf 1044916484390027284) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375473) (lf 8707908153360427843666) (lf 3375473) (lf 3375473))) (node (node (lf 47832447000599) (lf 7822230214356251344912) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564849) (lf 9372026969911710318676) (lf 1564849) (lf 1564849)) (node (lf 136905641074869) (lf 111055640805398) (lf 136905641074869) (lf 136905641074869)) (lf 819744752580083736)) (node (node (lf 1384489) (lf 9371702679952213475356) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 74770146312200) (lf 130305886822541) (lf 130305886822541)) (node (lf 139105067245757) (lf 3355754532) (lf 139105067245757) (lf 139105067245757)) (lf 774711505823563816)) (node (node (lf 11879686289) (lf 9297978760649094119464) (lf 11879686289) (lf 11879686289)) (node (lf 8120901717) (lf 909804095509151756) (lf 8120901717) (lf 8120901717)) (node (lf 3359023) (lf 14093533222) (lf 3359023) (lf 3359023)) (lf 954862087988478004))) (node (node (node (lf 96217938927759) (lf 1117024659922944112) (lf 96217938927759) (lf 96217938927759)) (node (lf 137451705688218) (lf 7896026217641687826484) (lf 137451705688218) (lf 137451705688218)) (node (lf 7315742763) (lf 891794094777843732) (lf 7315742763) (lf 7315742763)) (lf 3187075)) (node (node (lf 1269787) (lf 6715317487938654404632) (lf 1269787) (lf 1269787)) (node (lf 112163609419970) (lf 8657453092) (lf 112163609419970) (lf 112163609419970)) (node (lf 140204444672231) (lf 13153894422) (lf 140204444672231) (lf 140204444672231)) (lf 734173611149213724)) (node (node (lf 32438747504683) (lf 8043699236229295472668) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465225) (lf 1044909887320260616) (lf 5436465225) (lf 5436465225)) (node (lf 1056889) (lf 129749620244516) (lf 1056889) (lf 1056889)) (lf 954870334661230632)) (node (node (lf 29140480991253) (lf 9298113868637915480104) (lf 29140480991253) (lf 29140480991253)) (node (lf 16846119067) (lf 666610811652964366) (lf 16846119067) (lf 16846119067)) (node (lf 3522881) (lf 13153894442) (lf 3522881) (lf 3522881)) (lf 963870386754863158))) (node (node (node (lf 792713258540826760) (lf 7600743184681767469072) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12685058221) (lf 9371783759039157452854) (lf 12685058221) (lf 12685058221)) (node (lf 139104396091565) (lf 127553281785876) (lf 139104396091565) (lf 139104396091565)) (lf 734170311808974864)) (node (node (lf 85837127663781805736280084) (lf 9371702677753190219800) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259987013) (lf 5239505895649074839560) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905775554793) (lf 1108013059601661974) (lf 136905775554793) (lf 136905775554793)) (lf 927848736091652124)) (node (node (lf 130304812884109) (lf 7896017198347805163550) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132995625029) (lf 891787497708077064) (lf 51132995625029) (lf 51132995625029)) (node (lf 3522833) (lf 1044950569250865188) (lf 3522833) (lf 3522833)) (lf 927848737165393964)) (node (node (lf 31339772796967) (lf 7822230229749414133804) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794255) (lf 1107963581577871374) (lf 1794255) (lf 1794255)) (node (lf 3391821) (lf 1107994367903711282) (lf 3391821) (lf 3391821)) (lf 1135009371618508858)))) (node (node (node (node (lf 110512261177481) (lf 1080976071694614604) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825639465) (lf 7896161321232462676012) (lf 3825639465) (lf 3825639465)) (node (lf 128658297077922) (lf 81366679207956) (lf 128658297077922) (lf 128658297077922)) (node (lf 3514795) (lf 127556503011396) (lf 3514795) (lf 3514795))) (node (node (lf 46732801155093) (lf 7527046280379342618640) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114325179) (lf 7896161336625625464904) (lf 17114325179) (lf 17114325179)) (node (lf 8255332435) (lf 107756703236118) (lf 8255332435) (lf 8255332435)) (lf 1134996725959720976)) (node (node (lf 270365) (lf 7896134288639582126104) (lf 270365) (lf 270365)) (node (lf 1053962173263995074) (lf 7231790284410349322248) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1144052860663316666) (lf 1098962979258777626) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 918841536971112478)) (node (node (lf 7583703087) (lf 9297942731852075089960) (lf 7583703087) (lf 7583703087)) (node (lf 65426781003799) (lf 78074720927756) (lf 65426781003799) (lf 65426781003799)) (node (lf 3162407) (lf 135247849472038) (lf 3162407) (lf 3162407)) (lf 981880387217866798))) (node (node (node (lf 112711552868493) (lf 1080980469741125716) (lf 112711552868493) (lf 112711552868493)) (node (lf 1531963) (lf 9371846805035894243374) (lf 1531963) (lf 1531963)) (node (lf 13282196226605860044872) (lf 81367216209940) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3482023) (lf 135255500439656) (lf 3482023) (lf 3482023))) (node (node (lf 47832447049751) (lf 7822239221555506102288) (lf 47832447049751) (lf 47832447049751)) (node (lf 104466222612656) (lf 78073982910478) (lf 104466222612656) (lf 104466222612656)) (node (lf 136355885252788) (lf 135247849406486) (lf 136355885252788) (lf 136355885252788)) (lf 900809545872900120)) (node (node (lf 57727112241189) (lf 9371729701549977747484) (lf 57727112241189) (lf 57727112241189)) (node (lf 129756131000460) (lf 1044909887320145928) (lf 129756131000460) (lf 129756131000460)) (node (lf 139104597409980) (lf 127550328455204) (lf 139104597409980) (lf 139104597409980)) (lf 810740302842593320)) (node (node (lf 16174686353) (lf 7822320299542938452008) (lf 16174686353) (lf 16174686353)) (node (lf 1794139) (lf 76969169731596) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 15570108454) (lf 3424565) (lf 3424565)) (lf 981891933230809140))) (node (node (node (lf 113260302041231) (lf 1135043456478969976) (lf 113260302041231) (lf 113260302041231)) (node (lf 4094124061) (lf 7527172400960118521908) (lf 4094124061) (lf 4094124061)) (node (lf 16846266603) (lf 1062930883168059412) (lf 16846266603) (lf 16846266603)) (lf 3416479)) (node (node (lf 3959676955) (lf 6420178589958019465240) (lf 3959676955) (lf 3959676955)) (node (lf 47834058006599) (lf 107760797122598) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905775440055) (lf 1062958370958917654) (lf 136905775440055) (lf 136905775440055)) (lf 774708756574732316)) (node (node (lf 1417261) (lf 8043735265026314502172) (lf 1417261) (lf 1417261)) (node (lf 7583965261) (lf 1125974681820889096) (lf 7583965261) (lf 7583965261)) (node (lf 3416479) (lf 945863679390810148) (lf 3416479) (lf 3416479)) (lf 1116985077504344104)) (node (node (lf 64324987297813) (lf 9371909852132142661672) (lf 64324987297813) (lf 64324987297813)) (node (lf 1126020317460381850) (lf 9529638926) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293509) (lf 13556596778) (lf 3293509) (lf 3293509)) (lf 1116992774085738550))) (node (node (node (lf 96766755176584) (lf 7895909104260166680592) (lf 96766755176584) (lf 96766755176584)) (node (lf 16980091053) (lf 7822338321638029361206) (lf 16980091053) (lf 16980091053)) (node (lf 1135039063399415980) (lf 9076897043945958047764) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 756694357259911184)) (node (node (lf 103914386186381) (lf 8855211858086892765208) (lf 103914386186381) (lf 103914386186381)) (node (lf 99135164195684672269221896) (lf 639585916293333000) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905708437736) (lf 16509747222) (lf 136905708437736) (lf 136905708437736)) (lf 963877533110681628)) (node (node (lf 129754989961356) (lf 7896107270340352737310) (lf 129754989961356) (lf 129754989961356)) (node (lf 64327135043605) (lf 1098953083654127624) (lf 64327135043605) (lf 64327135043605)) (node (lf 3473689) (lf 1126015363751493668) (lf 3473689) (lf 3473689)) (lf 963877534184423468)) (node (node (lf 65424633258007) (lf 7822239236948668891180) (lf 65424633258007) (lf 65424633258007)) (node (lf 2089175) (lf 9529868302) (lf 2089175) (lf 2089175)) (node (lf 3375445) (lf 1044950569250865202) (lf 3375445) (lf 3375445)) (lf 954873085252239432)))) (node (node (node (node (lf 109962438246537) (lf 954876381639639118) (lf 109962438246537) (lf 109962438246537)) (node (lf 8120639513) (lf 9298122878036193493036) (lf 8120639513) (lf 8120639513)) (node (lf 7047274535) (lf 945837291111366676) (lf 7047274535) (lf 7047274535)) (node (lf 3228003) (lf 115462009143366) (lf 3228003) (lf 3228003))) (node (node (lf 117110136316053) (lf 7379481334988652527632) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226783) (lf 9298239987019668127816) (lf 12819226783) (lf 12819226783)) (node (lf 68727329415253) (lf 127550328455190) (lf 68727329415253) (lf 68727329415253)) (lf 734173610880778264)) (node (node (lf 1315079681447624741) (lf 7822131141761518780444) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 42336231399437) (lf 81372987424776) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727732084845) (lf 7748515301152875118618) (lf 68727732084845) (lf 68727732084845)) (lf 963859941058854942)) (node (node (lf 3288670225) (lf 7527082322370501181480) (lf 3288670225) (lf 3288670225)) (node (lf 16577650899) (lf 1062926485121318924) (lf 16577650899) (lf 16577650899)) (node (lf 3457321) (lf 1098986069003108390) (lf 3457321) (lf 3457321)) (lf 1144009973803499566))) (node (node (node (lf 112161729937549) (lf 1144030864524427348) (lf 112161729937549) (lf 112161729937549)) (node (lf 67623924949019) (lf 9371873826633658515502) (lf 67623924949019) (lf 67623924949019)) (node (lf 136905372803273) (lf 9932423188) (lf 136905372803273) (lf 136905372803273)) (lf 3211639)) (node (node (lf 84628054252200188107210772) (lf 7822320286348798918672) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1728707) (lf 1098956383061966862) (lf 1728707) (lf 1728707)) (node (lf 69827109511223) (lf 115454224252950) (lf 69827109511223) (lf 69827109511223)) (lf 954852741401444376)) (node (node (lf 89464347826477860678582280) (lf 7379517370382741323804) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1504246261309063182) (lf 1125974681820774408) (lf 1504246261309063182) (lf 1504246261309063182)) (node (lf 1720445434923499582) (lf 3355787300) (lf 1720445434923499582) (lf 1720445434923499582)) (lf 837761900606865448)) (node (node (lf 3959857203) (lf 9371846801737359360040) (lf 3959857203) (lf 3959857203)) (node (lf 67626072694811) (lf 1125976880844193804) (lf 67626072694811) (lf 67626072694811)) (node (lf 3359035) (lf 16778215462) (lf 3359035) (lf 3359035)) (lf 1144013272338382900))) (node (node (node (lf 1187857) (lf 5829855753602429288464) (lf 1187857) (lf 1187857)) (node (lf 8389107765) (lf 9371846808334429126708) (lf 8389107765) (lf 8389107765)) (node (lf 68727060930637) (lf 9076680871163843870740) (lf 68727060930637) (lf 68727060930637)) (lf 3539325)) (node (node (lf 120407194837147) (lf 6346436649659320827928) (lf 120407194837147) (lf 120407194837147)) (node (lf 118211393167559) (lf 127550328553505) (lf 118211393167559) (lf 118211393167559)) (node (lf 1144050661371723958) (lf 1098989367538040854) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 819744752848519196)) (node (node (lf 24741897609229) (lf 6715371534432717832222) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965201) (lf 1044909887320277000) (lf 7583965201) (lf 7583965201)) (node (lf 3547567) (lf 1098986069003108388) (lf 3547567) (lf 3547567)) (lf 810742501865848876)) (node (node (lf 93091568025198314593222676) (lf 9372080988917983051816) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6241869853) (lf 78068681310222) (lf 6241869853) (lf 6241869853)) (node (lf 3293511) (lf 1108019656671526954) (lf 3293511) (lf 3293511)) (lf 900827140340645946))) (node (node (node (lf 679957) (lf 7822131135164449013776) (lf 679957) (lf 679957)) (node (lf 4228341807) (lf 9371873831031705026614) (lf 4228341807) (lf 4228341807)) (node (lf 13577380161132188991536) (lf 10334978070) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 810737552788455440)) (node (node (lf 103364630315148) (lf 7600842268271616311320) (lf 103364630315148) (lf 103364630315148)) (node (lf 128106595147913) (lf 7453124191697502322696) (lf 128106595147913) (lf 128106595147913)) (node (lf 2056315) (lf 909811792090529818) (lf 2056315) (lf 2056315)) (lf 1144003926019784732)) (node (node (lf 34637770743847) (lf 8855392005370522796062) (lf 34637770743847) (lf 34637770743847)) (node (lf 102762974726248130400518164) (lf 107761266884616) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3391773) (lf 1126029657402867748) (lf 3391773) (lf 3391773)) (lf 1144008874291871788)) (node (node (lf 93696104730989123407855638) (lf 8043618180232095678508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2089119) (lf 8560181040999756775438) (lf 2089119) (lf 2089119)) (node (lf 3539285) (lf 15570108466) (lf 3539285) (lf 3539285)) (lf 1080973872671359048))))) (node (node (node (node (node (lf 1122313) (lf 1144024269602144328) (lf 1122313) (lf 1122313)) (node (lf 135252682408119) (lf 7600977387255553949740) (lf 135252682408119) (lf 135252682408119)) (node (lf 12987084339227268874272) (lf 127552879132686) (lf 12987084339227268874272) (lf 12987084339227268874272)) (node (lf 3539291) (lf 1126035154961088562) (lf 3539291) (lf 3539291))) (node (node (lf 679963) (lf 7822176171160722800656) (lf 679963) (lf 679963)) (node (lf 8523341879) (lf 9372026953419035902006) (lf 8523341879) (lf 8523341879)) (node (lf 16175169768) (lf 111055640756246) (lf 16175169768) (lf 16175169768)) (lf 918823943845543952)) (node (node (lf 10551816850933027127310) (lf 7527091320773662916632) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 127556839309448) (lf 9224011622776840503304) (lf 127556839309448) (lf 127556839309448)) (node (lf 140204713140443) (lf 909811792090546202) (lf 140204713140443) (lf 140204713140443)) (lf 810737553727979550)) (node (node (lf 12752126127) (lf 7527046293573482151976) (lf 12752126127) (lf 12752126127)) (node (lf 134154714497220) (lf 9076842994153359736840) (lf 134154714497220) (lf 134154714497220)) (node (lf 3359007) (lf 1126035154961088548) (lf 3359007) (lf 3359007)) (lf 900827139535339566))) (node (node (node (lf 42333143965709) (lf 1117005968225271886) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416622761) (lf 9371756733043346669614) (lf 12416622761) (lf 12416622761)) (node (lf 15638257863) (lf 81366410887188) (lf 15638257863) (lf 15638257863)) (node (lf 3178861) (lf 9076743951245441122378) (lf 3178861) (lf 3178861))) (node (node (lf 116560313417877) (lf 6715425569931664982032) (lf 116560313417877) (lf 116560313417877)) (node (lf 96718788214909369626001440) (lf 9298122900026426048596) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 13724936103172250681428) (lf 137447141064726) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 783715955561054232)) (node (node (lf 56628003282983) (lf 7600815248872875294748) (lf 56628003282983) (lf 56628003282983)) (node (lf 130305886871749) (lf 74769206788104) (lf 130305886871749) (lf 130305886871749)) (node (lf 114852675792889672121417788) (lf 115459056353306) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1134996726899245086)) (node (node (lf 11879702673) (lf 7527091329569755938856) (lf 11879702673) (lf 11879702673)) (node (lf 8120901719) (lf 1125976880844144652) (lf 8120901719) (lf 8120901719)) (node (lf 3309867) (lf 945866977925742630) (lf 3309867) (lf 3309867)) (lf 918833290969448500))) (node (node (node (lf 43432789811215) (lf 1135024766928781398) (lf 43432789811215) (lf 43432789811215)) (node (lf 104466222637210) (lf 7379517383576880857140) (lf 104466222637210) (lf 104466222637210)) (node (lf 1080992019110232232) (lf 945837291111530516) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3449251)) (node (node (lf 12349284500) (lf 9298122862643030704144) (lf 12349284500) (lf 12349284500)) (node (lf 178126521466949) (lf 2550431777) (lf 178126521466949) (lf 178126521466949)) (node (lf 113039213253971786519593046) (lf 891820483057057814) (lf 113039213253971786519593046) (lf 113039213253971786519593046)) (lf 1116982327987077144)) (node (node (lf 127555698294953) (lf 7896107269240841109532) (lf 127555698294953) (lf 127555698294953)) (node (lf 13893165199) (lf 882780298319003656) (lf 13893165199) (lf 13893165199)) (node (lf 140204511772862) (lf 108856349179940) (lf 140204511772862) (lf 140204511772862)) (lf 918841537642201128)) (node (node (lf 1482805) (lf 9298086847040151207976) (lf 1482805) (lf 1482805)) (node (lf 14698569883) (lf 129751768203276) (lf 14698569883) (lf 14698569883)) (node (lf 3440961) (lf 134148203626538) (lf 3440961) (lf 3440961)) (lf 918841538581725238))) (node (node (node (lf 79724190736521) (lf 6715299469142098378768) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107373) (lf 7896161325630509187124) (lf 12685107373) (lf 12685107373)) (node (lf 13429788191944845393964) (lf 115458653700116) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3473791)) (node (node (lf 119859250954395) (lf 7600815246673852039192) (lf 119859250954395) (lf 119859250954395)) (node (lf 1035945575462789314) (lf 13153894433) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 113643749955258445950812216) (lf 1108000964973576214) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 918823944650850332)) (node (node (lf 59926403915789) (lf 6715425577628246376478) (lf 59926403915789) (lf 59926403915789)) (node (lf 119861130453186) (lf 9127149576) (lf 119861130453186) (lf 119861130453186)) (node (lf 3440913) (lf 1062960569982205988) (lf 3440913) (lf 3440913)) (lf 918828892922937388)) (node (node (lf 134152768102548) (lf 6715425585324827770924) (lf 134152768102548) (lf 134152768102548)) (node (lf 6241755165) (lf 891790796242862094) (lf 6241755165) (lf 6241755165)) (node (lf 3195211) (lf 945864778902454322) (lf 3195211) (lf 3195211)) (lf 981886984287633466)))) (node (node (node (node (lf 40134926082057) (lf 963882481382768716) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825655849) (lf 8855355984270085161004) (lf 3825655849) (lf 3825655849)) (node (lf 1892515) (lf 137448483930126) (lf 1892515) (lf 1892515)) (node (lf 3440993) (lf 8560235113882099269700) (lf 3440993) (lf 3440993))) (node (node (lf 5704687637) (lf 6420241635954756255760) (lf 5704687637) (lf 5704687637)) (node (lf 12819325111) (lf 7822338331533634011208) (lf 12819325111) (lf 12819325111)) (node (lf 7986913395) (lf 135247849357334) (lf 7986913395) (lf 7986913395)) (lf 954870333050617872)) (node (node (lf 12819095695) (lf 7822320290746845429784) (lf 12819095695) (lf 12819095695)) (node (lf 1486246157188956235) (lf 666607514191822856) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 138004481663163) (lf 1125984577425555482) (lf 138004481663163) (lf 138004481663163)) (lf 900809546275553310)) (node (node (lf 3288719405) (lf 6715398561528040243240) (lf 3288719405) (lf 3288719405)) (node (lf 1761367) (lf 639588115316588556) (lf 1761367) (lf 1761367)) (node (lf 3178789) (lf 127550328553510) (lf 3178789) (lf 3178789)) (lf 927848737299611694))) (node (node (node (lf 1207006484530167821) (lf 963886879429279828) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16711622825) (lf 9371765740242601426990) (lf 16711622825) (lf 16711622825)) (node (lf 66528037642281) (lf 9932406804) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408241) (lf 135254024044626) (lf 3408241) (lf 3408241))) (node (node (lf 3691241495) (lf 9371756716550672252944) (lf 3691241495) (lf 3691241495)) (node (lf 1548473) (lf 9372081013107238862932) (lf 1548473) (lf 1548473)) (node (lf 139104664330421) (lf 115454224187414) (lf 139104664330421) (lf 139104664330421)) (lf 878301993096364056)) (node (node (lf 26940786663461) (lf 9371720694350722990108) (lf 26940786663461) (lf 26940786663461)) (node (lf 129756131049668) (lf 891787497707847688) (lf 129756131049668) (lf 129756131049668)) (node (lf 139104664527037) (lf 107756703236132) (lf 139104664527037) (lf 139104664527037)) (lf 878296496611885096)) (node (node (lf 16174686381) (lf 9371765736944066543656) (lf 16174686381) (lf 16174686381)) (node (lf 5973385241) (lf 1062926485121449996) (lf 5973385241) (lf 5973385241)) (node (lf 3457327) (lf 1098993765584617510) (lf 3457327) (lf 3457327)) (lf 954870335466537012))) (node (node (node (lf 113810124972175) (lf 1135039058432458864) (lf 113810124972175) (lf 113810124972175)) (node (lf 1548349) (lf 9371765743541136310324) (lf 1548349) (lf 1548349)) (node (lf 8255266891) (lf 909808493555761172) (lf 8255266891) (lf 8255266891)) (lf 3219847)) (node (node (lf 32437673631771) (lf 7379400274593406222360) (lf 32437673631771) (lf 32437673631771)) (node (lf 116561655931074) (lf 107756703219745) (lf 116561655931074) (lf 116561655931074)) (node (lf 140204444672215) (lf 1098986069003108374) (lf 140204444672215) (lf 140204444672215)) (lf 878288799225069596)) (node (node (lf 1342130966160048171) (lf 9298077833243826683932) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 7583965263) (lf 9127100424) (lf 7583965263) (lf 7583965263)) (node (lf 1056881) (lf 409636) (lf 1056881) (lf 1056881)) (lf 963862690173468712)) (node (node (lf 64324987412517) (lf 9371900844932887904296) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407855819) (lf 81373390077966) (lf 138003407855819) (lf 138003407855819)) (node (lf 3547567) (lf 945864778902454314) (lf 3547567) (lf 3547567)) (lf 981884785264377910))) (node (node (node (lf 79724123619464) (lf 7822104113566684741648) (lf 79724123619464) (lf 79724123619464)) (node (lf 12685058205) (lf 7822320307239519846454) (lf 12685058205) (lf 12685058205)) (node (lf 132507057627309) (lf 9003056024455457079316) (lf 132507057627309) (lf 132507057627309)) (lf 878285499884830736)) (node (node (lf 85837127663781805736230924) (lf 6715389545532692463640) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 40136939708425) (lf 5460866824533992112136) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905775554745) (lf 1108015258624950294) (lf 136905775554745) (lf 136905775554745)) (lf 954852741669879836)) (node (node (lf 103365905588364) (lf 8043591150937750011934) (lf 103365905588364) (lf 103365905588364)) (node (lf 64327135158341) (lf 945830694041829384) (lf 64327135158341) (lf 64327135158341)) (node (lf 3375385) (lf 14093533220) (lf 3375385) (lf 3375385)) (lf 954857689941966892)) (node (node (lf 65424767508519) (lf 9371756731943835041836) (lf 65424767508519) (lf 65424767508519)) (node (lf 2089179) (lf 78068681359374) (lf 2089179) (lf 2089179)) (node (lf 3457357) (lf 1062960569982206002) (lf 3457357) (lf 3457357)) (lf 1144016570873266234)))) (node (node (node (node (lf 110512261243017) (lf 1135019267223158860) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825639449) (lf 8043735273822407524396) (lf 3825639449) (lf 3825639449)) (node (lf 1892455) (lf 81367216078868) (lf 1892455) (lf 1892455)) (node (lf 3539297) (lf 7748542346939895201862) (lf 3539297) (lf 3539297))) (node (node (lf 46732801187861) (lf 7822194185559232315408) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292335) (lf 9371900862525073948744) (lf 12819292335) (lf 12819292335)) (node (lf 8255332403) (lf 108856349081622) (lf 8255332403) (lf 8255332403)) (lf 1135014318145765392)) (node (node (lf 270361) (lf 9298122867041077215256) (lf 270361) (lf 270361)) (node (lf 1053962173398212802) (lf 7305577260705321746440) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135045110511911098) (lf 1107970178647736346) (lf 1135045110511911098) (lf 1135045110511911098)) (lf 927831144039825438)) (node (node (lf 3288703017) (lf 9371729708147047514152) (lf 3288703017) (lf 3288703017)) (node (lf 65426780905495) (lf 666609713080860684) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211559) (lf 945863679390810150) (lf 3211559) (lf 3211559)) (lf 1080959579020197934))) (node (node (node (lf 112711552966797) (lf 1117009266760155220) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638576115755) (lf 7822338317239982850094) (lf 34638576115755) (lf 34638576115755)) (node (lf 136905372803303) (lf 882786895388786708) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506545) (lf 9224480056511715786868) (lf 3506545) (lf 3506545))) (node (node (lf 1253401) (lf 9297978747454954586128) (lf 1253401) (lf 1253401)) (node (lf 1614019) (lf 78073983025166) (lf 1614019) (lf 1614019)) (node (lf 138554908508340) (lf 107756703334422) (lf 138554908508340) (lf 138554908508340)) (lf 900827138058944536)) (node (node (lf 57727112241161) (lf 6862999529118679597084) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 9126985736) (lf 1695823) (lf 1695823)) (node (lf 2089087) (lf 129749620146212) (lf 2089087) (lf 2089087)) (lf 878300894658461736)) (node (node (lf 8855234388183685070992) (lf 7896107275837910876200) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 51133398212635) (lf 909804095509184524) (lf 51133398212635) (lf 51133398212635)) (node (lf 3359031) (lf 15838576678) (lf 3359031) (lf 3359031)) (lf 1080962877555081268))) (node (node (node (lf 113261375783055) (lf 1144050655733727352) (lf 113261375783055) (lf 113261375783055)) (node (lf 8389107771) (lf 7600959377255090946100) (lf 8389107771) (lf 8389107771)) (node (lf 15906726091) (lf 9932521492) (lf 15906726091) (lf 15906726091)) (lf 3441021)) (node (node (lf 50031738740763) (lf 6641539518842936737816) (lf 50031738740763) (lf 50031738740763)) (node (lf 1468229558850879559) (lf 311329) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 136905775308983) (lf 13288128534) (lf 136905775308983) (lf 136905775308983)) (lf 783715955829489692)) (node (node (lf 26941055131685) (lf 9298113862040845713436) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448785) (lf 74770146443272) (lf 5436448785) (lf 5436448785)) (node (lf 3449251) (lf 1044942872669356068) (lf 3449251) (lf 3449251)) (lf 1134999476013858856)) (node (node (lf 93089501971846011145191444) (lf 9298239969427482083368) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6241869909) (lf 1107963581577740302) (lf 6241869909) (lf 6241869909)) (node (lf 3342661) (lf 15838576682) (lf 3342661) (lf 3342661)) (lf 1135007172595253302))) (node (node (node (lf 188437) (lf 8855139796094808195088) (lf 188437) (lf 188437)) (node (lf 16980091037) (lf 9371864823832450269238) (lf 16980091037) (lf 16980091037)) (node (lf 1080994218401956012) (lf 84664945688598) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 878294295977984016)) (node (node (lf 103914386137229) (lf 6715398552731947221016) (lf 103914386137229) (lf 103914386137229)) (node (lf 99135754527527676485877768) (lf 639585916427550728) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905708437688) (lf 16778215446) (lf 136905708437688) (lf 136905708437688)) (lf 981874339434151964)) (node (node (lf 1433647) (lf 7600977379558972555294) (lf 1433647) (lf 1433647)) (node (lf 102762089264516544363790356) (lf 1107960283043086344) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3490073) (lf 1062977062656868388) (lf 3490073) (lf 3490073)) (lf 981879287706239020)) (node (node (lf 65425170161703) (lf 8855256905078282829868) (lf 65425170161703) (lf 65425170161703)) (node (lf 1761439) (lf 1107963581577969678) (lf 1761439) (lf 1761439)) (node (lf 3391829) (lf 14093533234) (lf 3391829) (lf 3391829)) (lf 963880282359513160)))) (node (node (node (node (lf 109962438312073) (lf 954876383787122766) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416639157) (lf 9371909854331165917228) (lf 12416639157) (lf 12416639157)) (node (lf 7986798663) (lf 9932292116) (lf 7986798663) (lf 7986798663)) (node (lf 3309923) (lf 9224317901636362715206) (lf 3309923) (lf 3309923))) (node (node (lf 117110136348821) (lf 7527055287578597376016) (lf 117110136348821) (lf 117110136348821)) (node (lf 17114325167) (lf 8043735291414593568844) (lf 17114325167) (lf 17114325167)) (node (lf 68727597867093) (lf 129749620146198) (lf 68727597867093) (lf 68727597867093)) (lf 756694357796782104)) (node (node (lf 160531650773029) (lf 7895918118056491204636) (lf 160531650773029) (lf 160531650773029)) (node (lf 59928551710733) (lf 9002677715489687502856) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727732084797) (lf 9224254827052323602458) (lf 68727732084797) (lf 68727732084797)) (lf 963877533244899358)) (node (node (lf 7583703081) (lf 7822230227550390878248) (lf 7583703081) (lf 7583703081)) (node (lf 16577650887) (lf 1107962482066112524) (lf 16577650887) (lf 16577650887)) (node (lf 3522857) (lf 945864778902454310) (lf 3522857) (lf 3522857)) (lf 819754099167117364))) (node (node (node (lf 112161730035853) (lf 981902377450422358) (lf 112161730035853) (lf 112161730035853)) (node (lf 67623924883483) (lf 9298113871936450363438) (lf 67623924883483) (lf 67623924883483)) (node (lf 136905372803241) (lf 1098959680723795988) (lf 136905372803241) (lf 136905372803241)) (lf 3252619)) (node (node (lf 84628054252200188107210760) (lf 7896107262643771342864) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1613893) (lf 81372517810196) (lf 1613893) (lf 1613893)) (node (lf 66528440148023) (lf 129749620244502) (lf 66528440148023) (lf 66528440148023)) (lf 954870333587488792)) (node (node (lf 89464347826477860678565896) (lf 7822239228152575868956) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1504246261309030414) (lf 8559982879317617229832) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 17114816759) (lf 127550328487972) (lf 17114816759) (lf 17114816759)) (lf 878304193193394216)) (node (node (lf 7717953587) (lf 7896125290236420390952) (lf 7717953587) (lf 7717953587)) (node (lf 67626072629275) (lf 1062926485121548300) (lf 67626072629275) (lf 67626072629275)) (node (lf 3506491) (lf 1108019656671526950) (lf 3506491) (lf 3506491)) (lf 837769597188259894))) (node (node (node (lf 82208726765350394861289480) (lf 6198790635077291409424) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094009373) (lf 7822338320538517733428) (lf 4094009373) (lf 4094009373)) (node (lf 68727060930605) (lf 9224254823753788719124) (lf 68727060930605) (lf 68727060930605)) (lf 3359103)) (node (node (lf 120409073885339) (lf 6641584554839210524696) (lf 120409073885339) (lf 120409073885339)) (node (lf 127007486189767) (lf 127552006717490) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117028512710705334) (lf 1107996566926999574) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 878301993364799516)) (node (node (lf 59926403964965) (lf 7822176178857304195102) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 9127116808) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 1044943972181000228) (lf 3244301) (lf 3244301)) (lf 819749701120606252)) (node (node (lf 134702591025301) (lf 7379481350381815316524) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241820749) (lf 945833992576598030) (lf 6241820749) (lf 6241820749)) (node (lf 3424585) (lf 891820483057057842) (lf 3424585) (lf 3424585)) (lf 918836589504331834))) (node (node (node (lf 221207) (lf 6641584550441164013584) (lf 221207) (lf 221207)) (node (lf 4228341791) (lf 7896161326730020814902) (lf 4228341791) (lf 4228341791)) (node (lf 13577380161132188794928) (lf 1107970178647539734) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 819744752043212816)) (node (node (lf 1302559) (lf 6715425574329711493144) (lf 1302559) (lf 1302559)) (node (lf 128106595131529) (lf 7748272096877392019464) (lf 128106595131529) (lf 128106595131529)) (node (lf 69827377979483) (lf 945840589646364698) (lf 69827377979483) (lf 69827377979483)) (lf 756694358199435294)) (node (node (lf 25841409253391) (lf 9298113863140357341214) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470319301) (lf 8560181037701221892104) (lf 134704470319301) (lf 134704470319301)) (node (lf 3440925) (lf 16375513124) (lf 3440925) (lf 3440925)) (lf 810743601377476654)) (node (node (lf 93696104730989123407757334) (lf 7527172396562072010796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1144034166482518174) (lf 111060204470286) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3359063) (lf 1099005860212703282) (lf 3359063) (lf 3359063)) (lf 1117002669690388552))))) (node (node (node (node (node (lf 22541666230281) (lf 927853684363739212) (lf 22541666230281) (lf 22541666230281)) (node (lf 16510337207) (lf 7822338316140471222316) (lf 16510337207) (lf 16510337207)) (node (lf 194621209395302) (lf 129751902421006) (lf 194621209395302) (lf 194621209395302)) (node (lf 3318163) (lf 108864805060676) (lf 3318163) (lf 3318163))) (node (node (lf 679987) (lf 7895963147455695224848) (lf 679987) (lf 679987)) (node (lf 4228243487) (lf 8855355991966666555450) (lf 4228243487) (lf 4228243487)) (node (lf 16175169712) (lf 115454224138262) (lf 16175169712) (lf 16175169712)) (lf 918841536031588368)) (node (node (lf 10551816850933027094542) (lf 7896026202248525037592) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1663051) (lf 666607513118081032) (lf 1663051) (lf 1663051)) (node (lf 140204713140411) (lf 945840589646381082) (lf 140204713140411) (lf 140204713140411)) (lf 819744752982736926)) (node (node (lf 11812593806) (lf 7822194198753371848744) (lf 11812593806) (lf 11812593806)) (node (lf 117112082825364) (lf 134149546344456) (lf 117112082825364) (lf 117112082825364)) (node (lf 3473695) (lf 3355787302) (lf 3473695) (lf 3473695)) (lf 918829992434565166))) (node (node (node (lf 42334217707533) (lf 1135020366734786638) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622745) (lf 7379517380278345973806) (lf 12416622745) (lf 12416622745)) (node (lf 16577781959) (lf 882786895388770324) (lf 16577781959) (lf 16577781959)) (node (lf 3244397) (lf 129755928952906) (lf 3244397) (lf 3244397))) (node (node (lf 30238650343447) (lf 7379508356586416799760) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564861) (lf 9371909876321398472788) (lf 1564861) (lf 1564861)) (node (lf 139104933028053) (lf 3355787286) (lf 139104933028053) (lf 139104933028053)) (lf 878297595049787416)) (node (node (lf 1324114369164148775) (lf 7822176177757792567324) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 112713566560397) (lf 74769341005832) (lf 112713566560397) (lf 112713566560397)) (node (lf 114852675792886373586534460) (lf 127553684439066) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1135014319085289502)) (node (node (lf 16174686383) (lf 7822239234749645635624) (lf 16174686383) (lf 16174686383)) (node (lf 5973401625) (lf 76969169698828) (lf 5973401625) (lf 5973401625)) (node (lf 3326251) (lf 13556596774) (lf 3326251) (lf 3326251)) (lf 918841538447507508))) (node (node (node (lf 43433863553039) (lf 1144031964036055126) (lf 43433863553039) (lf 43433863553039)) (node (lf 137451705696443) (lf 7527091336166825705524) (lf 137451705696443) (lf 137451705696443)) (node (lf 1117020816129196200) (lf 9932455956) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3506553)) (node (node (lf 12349284488) (lf 9298239956233342550032) (lf 12349284488) (lf 12349284488)) (node (lf 117111747322053) (lf 8657354788) (lf 117111747322053) (lf 117111747322053)) (node (lf 113038991888536552793096246) (lf 945863679390810134) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 1134996726496591896)) (node (node (lf 127555161366664) (lf 9371846795140289593372) (lf 127555161366664) (lf 127555161366664)) (node (lf 113813011087502) (lf 891787497707962376) (lf 113813011087502) (lf 113813011087502)) (node (lf 1056895) (lf 115454224252964) (lf 1056895) (lf 1056895)) (lf 927833893154439208)) (node (node (lf 31339638579237) (lf 9371873823335123632168) (lf 31339638579237) (lf 31339638579237)) (node (lf 16846119115) (lf 9076861010750892507148) (lf 16846119115) (lf 16846119115)) (node (lf 3473729) (lf 135247849472042) (lf 3473729) (lf 3473729)) (lf 927841589735833654))) (node (node (node (lf 97316511015049) (lf 7379382255796850196496) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685107357) (lf 9371900851529957670964) (lf 12685107357) (lf 12685107357)) (node (lf 139104396091627) (lf 9002956945263654748180) (lf 139104396091627) (lf 139104396091627)) (lf 3506559)) (node (node (lf 119859250970779) (lf 7822176175558769311768) (lf 119859250970779) (lf 119859250970779)) (node (lf 1035945575865442498) (lf 13154394180) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 113643749955258445145505848) (lf 1126015363751493654) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 918841536836894748)) (node (node (lf 90673421238059478307602444) (lf 6862999530218191224862) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1744981) (lf 1125974681820938248) (lf 1744981) (lf 1744981)) (node (lf 3457297) (lf 13556596772) (lf 3457297) (lf 3457297)) (lf 918841537910636588)) (node (node (lf 134153036538004) (lf 6862999537914772619308) (lf 134153036538004) (lf 134153036538004)) (node (lf 8389369885) (lf 1044913185855160334) (lf 8389369885) (lf 8389369885)) (node (lf 3244363) (lf 1044943972181000242) (lf 3244363) (lf 3244363)) (lf 981891933633462330)))) (node (node (node (node (lf 92919001391241) (lf 963882483530252364) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825655833) (lf 9371864818334892130348) (lf 3825655833) (lf 3825655833)) (node (lf 1925315) (lf 81366276554772) (lf 1925315) (lf 1925315)) (node (lf 3473761) (lf 115461874925636) (lf 3473761) (lf 3473761))) (node (node (lf 29139004497941) (lf 6715389541134645952528) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325103) (lf 9371864833728054919240) (lf 12819325103) (lf 12819325103)) (node (lf 7986896979) (lf 2818883606) (lf 7986896979) (lf 7986896979)) (lf 963859940119330832)) (node (node (lf 104464276209806) (lf 7896107267041817853976) (lf 104464276209806) (lf 104464276209806)) (node (lf 1486246157188972619) (lf 666607514460258312) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1144052860663447770) (lf 84665751126042) (lf 1144052860663447770) (lf 1144052860663447770)) (lf 900827138461597726)) (node (node (lf 3288719401) (lf 7822203205952626606120) (lf 3288719401) (lf 3288719401)) (node (lf 65426781003847) (lf 639588115719241740) (lf 65426781003847) (lf 65426781003847)) (node (lf 3227941) (lf 409638) (lf 3227941) (lf 3227941)) (lf 954858789453594670))) (node (node (node (lf 95118293082253) (lf 963886881576763476) (lf 95118293082253) (lf 95118293082253)) (node (lf 16711622809) (lf 7822320302841473335342) (lf 16711622809) (lf 16711622809)) (node (lf 62129453998121) (lf 1098959680723779604) (lf 62129453998121) (lf 62129453998121)) (node (lf 3441009) (lf 9076861061328427384936) (lf 3441009) (lf 3441009))) (node (node (lf 5838725143) (lf 7379517363785671557136) (lf 5838725143) (lf 5838725143)) (node (lf 1548465) (lf 9298239994716249522262) (lf 1548465) (lf 1548465)) (node (lf 138555110105300) (lf 129749620178966) (lf 138555110105300) (lf 138555110105300)) (lf 837759151089598488)) (node (node (lf 31338833174565) (lf 7822203199355556839452) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713499443340) (lf 909801896485765128) (lf 112713499443340) (lf 112713499443340)) (node (lf 139105000128700) (lf 108856349081636) (lf 139105000128700) (lf 139105000128700)) (lf 783718705078321192)) (node (node (lf 11879653521) (lf 9371783751342576058408) (lf 11879653521) (lf 11879653521)) (node (lf 5973286937) (lf 9395552268) (lf 5973286937) (lf 5973286937)) (node (lf 3227955) (lf 1108000964973576230) (lf 3227955) (lf 3227955)) (lf 963869287243235380))) (node (node (node (lf 113811198713999) (lf 1135039060579942512) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124085) (lf 7527109350565335220276) (lf 4094124085) (lf 4094124085)) (node (lf 8255266859) (lf 945837291111596052) (lf 8255266859) (lf 8255266859)) (lf 3375485)) (node (node (lf 50029859676187) (lf 7895909108658213191704) (lf 50029859676187) (lf 50029859676187)) (node (lf 116561924366530) (lf 107760797122596) (lf 116561924366530) (lf 116561924366530)) (node (lf 140204444672183) (lf 1107993268392067094) (lf 140204444672183) (lf 140204444672183)) (lf 756694358065217564)) (node (node (lf 1342130966965354539) (lf 7896134290838605381660) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 5436465169) (lf 1098953083654012936) (lf 5436465169) (lf 5436465169)) (node (lf 3318163) (lf 135247849472036) (lf 3318163) (lf 3318163)) (lf 981877088682983464)) (node (node (lf 64324987412501) (lf 8855401018067335692328) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855771) (lf 78068144324622) (lf 138003407855771) (lf 138003407855771)) (node (lf 3178821) (lf 13288128554) (lf 3178821) (lf 3178821)) (lf 981891933365026870))) (node (node (node (lf 96766755192972) (lf 7895891089861657165840) (lf 96766755192972) (lf 96766755192972)) (node (lf 16980091061) (lf 7896107283534492270646) (lf 16980091061) (lf 16980091061)) (node (lf 139104127393965) (lf 134150351650836) (lf 139104127393965) (lf 139104127393965)) (lf 734172510832263184)) (node (node (lf 86322065875085) (lf 7379472332187444281368) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259986953) (lf 8707493781512778776584) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905775456441) (lf 1126029657402867734) (lf 136905775456441) (lf 136905775456441)) (lf 954870333855924252)) (node (node (lf 129754989985965) (lf 7379517371482252951582) (lf 129754989985965) (lf 129754989985965)) (node (lf 46734814781461) (lf 1044909887320375304) (lf 46734814781461) (lf 46734814781461)) (node (lf 3408153) (lf 1098993765584617508) (lf 3408153) (lf 3408153)) (lf 954870334929666092)) (node (node (lf 30239992635415) (lf 7379517379178834346028) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794207) (lf 1062927584633110542) (lf 1794207) (lf 1794207)) (node (lf 3359055) (lf 13556596786) (lf 3359055) (lf 3359055)) (lf 927851485340483656)))) (node (node (node (node (lf 92369178460297) (lf 1135019269370642508) (lf 92369178460297) (lf 92369178460297)) (node (lf 8120639541) (lf 9371900847131911159852) (lf 8120639541) (lf 8120639541)) (node (lf 7986815079) (lf 882786895388655636) (lf 7986815079) (lf 7986815079)) (node (lf 3162467) (lf 9076707920249398837318) (lf 3162467) (lf 3162467))) (node (node (lf 99516339658901) (lf 9371720687753653223440) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819292319) (lf 9298122893429356281928) (lf 12819292319) (lf 12819292319)) (node (lf 7718199347) (lf 111055640772630) (lf 7718199347) (lf 7718199347)) (lf 1144003925214478352)) (node (node (lf 270353) (lf 6641539521041959993372) (lf 270353) (lf 270353)) (node (lf 1679437) (lf 7748299118475156291592) (lf 1679437) (lf 1679437)) (node (lf 1144052309766652090) (lf 1125984577425653786) (lf 1144052309766652090) (lf 1144052309766652090)) (lf 954852741804097566)) (node (node (lf 3288702993) (lf 6715425583125804515368) (lf 3288702993) (lf 3288702993)) (node (lf 12618104419557713690646) (lf 882782497342144524) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3260711) (lf 1044942872669356070) (lf 3260711) (lf 3260711)) (lf 1116988376039227438))) (node (node (node (lf 94568470151309) (lf 1135023665269669972) (lf 94568470151309) (lf 94568470151309)) (node (lf 32439015923739) (lf 9371864819434403758126) (lf 32439015923739) (lf 32439015923739)) (node (lf 136904835915977) (lf 945837291111497748) (lf 136904835915977) (lf 136904835915977)) (lf 3539313)) (node (node (lf 13745439023113) (lf 9371765723749927010320) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630403) (lf 9529729038) (lf 1630403) (lf 1630403)) (node (lf 2023543) (lf 108856349179926) (lf 2023543) (lf 2023543)) (lf 918823944382414872)) (node (node (lf 57727112224777) (lf 7527082315773431414812) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523106831) (lf 1098953083653898248) (lf 44535523106831) (lf 44535523106831)) (node (lf 14093889002893577470014) (lf 311332) (lf 14093889002893577470014) (lf 14093889002893577470014)) (lf 819747502097350696)) (node (node (lf 32439284441139) (lf 8855337967672552390696) (lf 32439284441139) (lf 32439284441139)) (node (lf 67626072694859) (lf 1062926485121482764) (lf 67626072694859) (lf 67626072694859)) (node (lf 3424567) (lf 16375513126) (lf 3424567) (lf 3424567)) (lf 1116991674574110772))) (node (node (node (lf 927837191354318991) (lf 1144052854756982908) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094074925) (lf 7822320306140008218676) (lf 4094074925) (lf 4094074925)) (node (lf 16846250187) (lf 1098959680723894292) (lf 16846250187) (lf 16846250187)) (lf 3473789)) (node (node (lf 6107389979) (lf 7600770210677578252312) (lf 6107389979) (lf 6107389979)) (node (lf 1468229559387750471) (lf 135247849373729) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 140204310192311) (lf 1107994367903711254) (lf 140204310192311) (lf 140204310192311)) (lf 878297595318222876)) (node (node (lf 59926672416811) (lf 9371900838335818137628) (lf 59926672416811) (lf 59926672416811)) (node (lf 7583965257) (lf 882780298319020040) (lf 7583965257) (lf 7583965257)) (node (lf 3482023) (lf 1062957271447273508) (lf 3482023) (lf 3482023)) (lf 1144006675268616232)) (node (node (lf 93091568025198314593337380) (lf 9372026945722454507560) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869901) (lf 84671925010446) (lf 6241869901) (lf 6241869901)) (node (lf 3162439) (lf 1126029657402867754) (lf 3162439) (lf 3162439)) (lf 1144014371850010678))) (node (node (node (lf 221205) (lf 9371648630159615164432) (lf 221205) (lf 221205)) (node (lf 1564735) (lf 7822347328837284118582) (lf 1564735) (lf 1564735)) (node (lf 1135037413930401964) (lf 84665750994966) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 774708755769425936)) (node (node (lf 103364630364308) (lf 7379481339386699038744) (lf 103364630364308) (lf 103364630364308)) (node (lf 128106595147973) (lf 639585916695986184) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905708339384) (lf 1108019656671526934) (lf 136905708339384) (lf 136905708339384)) (lf 1080953531236483100)) (node (node (lf 26941189349415) (lf 9371873817837565493278) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762974726248130400632852) (lf 7748515291257270468616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3522841) (lf 15570108452) (lf 3522841) (lf 3522841)) (lf 1080958479508570156)) (node (node (lf 65424633159703) (lf 9371765739143089799212) (lf 65424633159703) (lf 65424633159703)) (node (lf 2089167) (lf 107761669537806) (lf 2089167) (lf 2089167)) (node (lf 3424597) (lf 1108000964973576242) (lf 3424597) (lf 3424597)) (lf 963880284506996808)))) (node (node (node (node (lf 900812294652559497) (lf 963883580894396494) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416639145) (lf 7379508373079091216430) (lf 12416639145) (lf 12416639145)) (node (lf 7986798631) (lf 1098959680723664916) (lf 7986798631) (lf 7986798631)) (node (lf 3342691) (lf 127556637229126) (lf 3342691) (lf 3342691))) (node (node (lf 98966516727957) (lf 7822203192758487072784) (lf 98966516727957) (lf 98966516727957)) (node (lf 17114325151) (lf 9298113888429124780108) (lf 17114325151) (lf 17114325151)) (node (lf 68727597867061) (lf 311318) (lf 68727597867061) (lf 68727597867061)) (lf 878294296514854936)) (node (node (lf 160532187643941) (lf 9371657643955939688476) (lf 160532187643941) (lf 160532187643941)) (node (lf 44535388872717) (lf 9076464691784659927048) (lf 44535388872717) (lf 44535388872717)) (node (lf 114852675792889672658419804) (lf 7453376403172240179226) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 981874339568369694)) (node (node (lf 7583703057) (lf 7896017203845363302440) (lf 7583703057) (lf 7583703057)) (node (lf 135254360342726) (lf 76968364376076) (lf 135254360342726) (lf 135254360342726)) (node (lf 3162411) (lf 1044943972181000230) (lf 3162411) (lf 3162411)) (lf 837768497676632116))) (node (node (node (lf 918828892453732493) (lf 1080981569252753494) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 94905178124558541550665754) (lf 9371900848231422787630) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904835670185) (lf 1107966880112754708) (lf 136904835670185) (lf 136904835670185)) (lf 3277175)) (node (node (lf 84628054252200188107194376) (lf 9298059812248247402512) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 46734412161093) (lf 1107966880851607572) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826975260727) (lf 409622) (lf 69826975260727) (lf 69826975260727)) (lf 963859940656201752)) (node (node (lf 128104984289417) (lf 7896026204447548293148) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893198023) (lf 74769341120520) (lf 13893198023) (lf 13893198023)) (node (lf 140204578889919) (lf 344100) (lf 140204578889919) (lf 140204578889919)) (lf 900812295390167080)) (node (node (lf 3959873587) (lf 9371864816135868874792) (lf 3959873587) (lf 3959873587)) (node (lf 12765696388745191374874) (lf 1107962482066341900) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3350935) (lf 1126035154961088550) (lf 3350935) (lf 3350935)) (lf 900819991971561526))) (node (node (node (lf 82209907429036952849072140) (lf 6346364587667236257808) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107757) (lf 8043699249423435006004) (lf 8389107757) (lf 8389107757)) (node (lf 62129722466349) (lf 7748524305053594992660) (lf 62129722466349) (lf 62129722466349)) (lf 3383707)) (node (node (lf 120409073901723) (lf 6715371531134182948888) (lf 120409073901723) (lf 120409073901723)) (node (lf 127008023060679) (lf 135247849472033) (lf 127008023060679) (lf 127008023060679)) (node (lf 1144050110474928310) (lf 1062964968028782614) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 837759151358033948)) (node (node (lf 59927477723179) (lf 7895963155152276619294) (lf 59927477723179) (lf 59927477723179)) (node (lf 50033618231379) (lf 1098953083654029320) (lf 50033618231379) (lf 50033618231379)) (node (lf 3326221) (lf 13288128548) (lf 3326221) (lf 3326221)) (lf 837764099630121004)) (node (node (lf 134702859460757) (lf 7527055302971760164908) (lf 134702859460757) (lf 134702859460757)) (node (lf 8389369941) (lf 1062927584633061390) (lf 8389369941) (lf 8389369941)) (node (lf 3490121) (lf 1044942872669356082) (lf 3490121) (lf 3490121)) (lf 927843788759089210))) (node (node (node (lf 417815) (lf 7379454313390888255504) (lf 417815) (lf 417815)) (node (lf 8523341883) (lf 9298113876334496874550) (lf 8523341883) (lf 8523341883)) (node (lf 13577380161131920359472) (lf 2550431766) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 837759150552727568)) (node (node (lf 17044242358287) (lf 7379508360984463310872) (lf 17044242358287) (lf 17044242358287)) (node (lf 127556839325892) (lf 8559928836122088685576) (lf 127556839325892) (lf 127556839325892)) (node (lf 69827377979451) (lf 1107970178647621658) (lf 69827377979451) (lf 69827377979451)) (lf 774708756708950046)) (node (node (lf 91276186993368266130636814) (lf 9372026940224896368670) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 117112149942421) (lf 9224263824355973709832) (lf 117112149942421) (lf 117112149942421)) (node (lf 3473693) (lf 16509747236) (lf 3473693) (lf 3473693)) (lf 819750800632234030)) (node (node (lf 12752191671) (lf 7822320301741961707564) (lf 12752191671) (lf 12752191671)) (node (lf 761945) (lf 9076707889463073259534) (lf 761945) (lf 761945)) (node (lf 3359067) (lf 16375513138) (lf 3359067) (lf 3359067)) (lf 1135017068199903304))))) (node (node (node (node (node (lf 40133852274697) (lf 954875282128011340) (lf 40133852274697) (lf 40133852274697)) (node (lf 1515577) (lf 7896125292435443646508) (lf 1515577) (lf 1515577)) (node (lf 1925351) (lf 134149948997646) (lf 1925351) (lf 1925351)) (node (lf 3375457) (lf 7748542345840383574084) (lf 3375457) (lf 3375457))) (node (node (lf 1220629) (lf 9297915697060171284496) (lf 1220629) (lf 1220629)) (node (lf 8523341871) (lf 9298077849736501100602) (lf 8523341871) (lf 8523341871)) (node (lf 16175136944) (lf 129749620129814) (lf 16175136944) (lf 16175136944)) (lf 927831143100301328)) (node (node (lf 10671579279) (lf 9371765728147973521432) (lf 10671579279) (lf 10671579279)) (node (lf 50033081294923) (lf 5682263782215928414216) (lf 50033081294923) (lf 50033081294923)) (node (lf 139105067032763) (lf 10335076378) (lf 139105067032763) (lf 139105067032763)) (lf 837759151492251678)) (node (node (lf 12752117902) (lf 7895981175048344272936) (lf 12752117902) (lf 12752117902)) (node (lf 134154714497172) (lf 135249057988616) (lf 134154714497172) (lf 134154714497172)) (node (lf 3490079) (lf 107756703334438) (lf 3490079) (lf 3490079)) (lf 918841538044854318))) (node (node (node (lf 42334217805837) (lf 1135020368882270286) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622837) (lf 7527091332868290822190) (lf 16711622837) (lf 16711622837)) (node (lf 1908841) (lf 945837291111481364) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 135253487173706) (lf 3285391) (lf 3285391))) (node (node (lf 47830836387863) (lf 7527082309176361648144) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564857) (lf 9298239993616737894484) (lf 1564857) (lf 1564857)) (node (lf 139104933028021) (lf 108856349114390) (lf 139104933028021) (lf 139104933028021)) (lf 810737553325326360)) (node (node (lf 1324114369164197927) (lf 9297915703657241051164) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 130305886871693) (lf 74769609441288) (lf 130305886871693) (lf 130305886871693)) (node (lf 139105067245805) (lf 2818883620) (lf 139105067245805) (lf 139105067245805)) (lf 1144003926154002462)) (node (node (lf 11879686313) (lf 7896026211044618059816) (lf 11879686313) (lf 11879686313)) (node (lf 5973385289) (lf 882782497342275596) (lf 5973385289) (lf 5973385289)) (node (lf 3391789) (lf 1126010965704917030) (lf 3391789) (lf 3391789)) (lf 927840490224205876))) (node (node (node (lf 43433863667727) (lf 1144034163059310682) (lf 43433863667727) (lf 43433863667727)) (node (lf 137451571470490) (lf 7822239241346715402292) (lf 137451571470490) (lf 137451571470490)) (node (lf 7315742795) (lf 882786895388885012) (lf 7315742795) (lf 7315742795)) (lf 3539321)) (node (node (lf 101165338624136) (lf 5829873772398985314328) (lf 101165338624136) (lf 101165338624136)) (node (lf 954875284611965122) (lf 3355738145) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 113039213249465437307715638) (lf 1062957271447273494) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (lf 1144003925751349272)) (node (node (lf 127555698237576) (lf 7822338307344378200092) (lf 127555698237576) (lf 127555698237576)) (node (lf 5436465229) (lf 945830694041714696) (lf 5436465229) (lf 5436465229)) (node (lf 1056893) (lf 127550328553508) (lf 1056893) (lf 1056893)) (lf 954855490918711336)) (node (node (lf 33538661834789) (lf 7896161319033439420456) (lf 33538661834789) (lf 33538661834789)) (node (lf 14698504347) (lf 9224434963340837355532) (lf 14698504347) (lf 14698504347)) (node (lf 3506497) (lf 1062957271447273514) (lf 3506497) (lf 3506497)) (lf 954863187500105782))) (node (node (node (lf 97316510998665) (lf 7526956208386795044880) (lf 97316510998665) (lf 97316510998665)) (node (lf 16980091067) (lf 9371927873127721943092) (lf 16980091067) (lf 16980091067)) (node (lf 139104396091597) (lf 9224317874148572020756) (lf 139104396091597) (lf 139104396091597)) (lf 3539327)) (node (node (lf 1286173) (lf 7895963151853741735960) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 1107993268392067105) (lf 1646665) (lf 1646665)) (node (lf 113643749955257345633878072) (lf 15570108438) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 927831143905607708)) (node (node (lf 130304007577741) (lf 7527082316872943042590) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972369429) (lf 882780298319118344) (lf 48933972369429) (lf 48933972369429)) (node (lf 3490065) (lf 1126010965704917028) (lf 3490065) (lf 3490065)) (lf 927836092177694764)) (node (node (lf 1499191) (lf 7527082324569524437036) (lf 1499191) (lf 1499191)) (node (lf 1794263) (lf 9529769998) (lf 1794263) (lf 1794263)) (node (lf 3293515) (lf 13288128562) (lf 3293515) (lf 3293515)) (lf 1080966176089964602)))) (node (node (node (node (lf 110511187435657) (lf 981896879892283468) (lf 110511187435657) (lf 110511187435657)) (node (lf 8120639543) (lf 9371873825534146887724) (lf 8120639543) (lf 8120639543)) (node (lf 1925283) (lf 81366410772500) (lf 1925283) (lf 1925283)) (node (lf 3490145) (lf 9224317900536851087428) (lf 3490145) (lf 3490145))) (node (node (lf 46731190542357) (lf 7379472327789397770256) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325087) (lf 9298086864632337252424) (lf 12819325087) (lf 12819325087)) (node (lf 7986896947) (lf 3355754518) (lf 7986896947) (lf 7986896947)) (lf 1080953530431176720)) (node (node (lf 270367) (lf 9371846792941266337816) (lf 270367) (lf 270367)) (node (lf 1053955576194228418) (lf 666607514997129224) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1144052860663447738) (lf 10335174682) (lf 1144052860663447738) (lf 1144052860663447738)) (lf 918823944785068062)) (node (node (lf 3288719377) (lf 7895990182247599030312) (lf 3288719377) (lf 3288719377)) (node (lf 47834326425623) (lf 8707502790911056789516) (lf 47834326425623) (lf 47834326425623)) (node (lf 3309861) (lf 134148203626534) (lf 3309861) (lf 3309861)) (lf 963865988708352046))) (node (node (node (lf 112710479126669) (lf 981901277938794580) (lf 112710479126669) (lf 112710479126669)) (node (lf 9150418326558640242840) (lf 9298059828740921819182) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 66527500509225) (lf 1107966880112738324) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457393) (lf 134155988795496) (lf 3457393) (lf 3457393))) (node (node (lf 5838921751) (lf 7527091316375616405520) (lf 5838921751) (lf 5838921751)) (node (lf 1515697) (lf 666609719321985036) (lf 1515697) (lf 1515697)) (node (lf 138555110105268) (lf 344086) (lf 138555110105268) (lf 138555110105268)) (lf 878304192119652376)) (node (node (lf 22542605918217) (lf 7895990175650529263644) (lf 22542605918217) (lf 22542605918217)) (node (lf 129756131049612) (lf 945830694041600008) (lf 129756131049612) (lf 129756131049612)) (node (lf 139105000063164) (lf 115454224154660) (lf 139105000063164) (lf 139105000063164)) (lf 878297596123529256)) (node (node (lf 16174686377) (lf 7527172394363048755240) (lf 16174686377) (lf 16174686377)) (node (lf 8120901657) (lf 1107962482066243596) (lf 8120901657) (lf 8120901657)) (node (lf 3391797) (lf 1126015363751493670) (lf 3391797) (lf 3391797)) (lf 981883685752750132))) (node (node (node (lf 95668115996815) (lf 1144046257687216240) (lf 95668115996815) (lf 95668115996815)) (node (lf 4094124077) (lf 8043618184630142189620) (lf 4094124077) (lf 4094124077)) (node (lf 7181262891) (lf 1044916484390141972) (lf 7181262891) (lf 7181262891)) (lf 3391869)) (node (node (lf 50031738724379) (lf 6198817661073102192664) (lf 50031738724379) (lf 50031738724379)) (node (lf 1630279) (lf 107756703236129) (lf 1630279) (lf 1630279)) (node (lf 136905775440087) (lf 1044943972181000214) (lf 136905775440087) (lf 136905775440087)) (lf 878294296783290396)) (node (node (lf 1342130966965370923) (lf 7896161312436369653788) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 5436448841) (lf 1107960283042971656) (lf 5436448841) (lf 5436448841)) (node (lf 3350935) (lf 891820483057057828) (lf 3350935) (lf 3350935)) (lf 1080956280485314600)) (node (node (lf 33538661720085) (lf 9298122875837170237480) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003407790235) (lf 78068681195534) (lf 138003407790235) (lf 138003407790235)) (node (lf 3227973) (lf 1062960569982205994) (lf 3227973) (lf 3227973)) (lf 1080963977066709046))) (node (node (node (lf 96766755192968) (lf 6198808649475800924176) (lf 96766755192968) (lf 96766755192968)) (node (lf 12684992669) (lf 9371846809433940754486) (lf 12684992669) (lf 12684992669)) (node (lf 1135039063399416012) (lf 135249863294996) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 734173610343907344)) (node (node (lf 103914386186389) (lf 7895981166252251250712) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729259970569) (lf 639585915353808904) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905641238713) (lf 16375513110) (lf 136905641238713) (lf 136905641238713)) (lf 963859940924637212)) (node (node (lf 129754184654988) (lf 7822239229252087496734) (lf 129754184654988) (lf 129754184654988)) (node (lf 64327135158293) (lf 9127215112) (lf 64327135158293) (lf 64327135158293)) (node (lf 3424537) (lf 1108000964973576228) (lf 3424537) (lf 3424537)) (lf 963864889196724268)) (node (node (lf 65424633258023) (lf 7527091331768779194412) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761487) (lf 9529802766) (lf 1761487) (lf 1761487)) (node (lf 3457359) (lf 1107996566926999602) (lf 3457359) (lf 3457359)) (lf 954873083104755784)))) (node (node (node (node (lf 109961364504713) (lf 1144026466477916236) (lf 109961364504713) (lf 109961364504713)) (node (lf 3825541145) (lf 8855401020266358947884) (lf 3825541145) (lf 3825541145)) (node (lf 7047274567) (lf 909808493555531796) (lf 7047274567) (lf 7047274567)) (node (lf 3195235) (lf 9224281872839343685702) (lf 3195235) (lf 3195235))) (node (node (lf 117108525703317) (lf 6641611572038928285712) (lf 117108525703317) (lf 117108525703317)) (node (lf 17114325175) (lf 9371909869724328706120) (lf 17114325175) (lf 17114325175)) (node (lf 2007157) (lf 115454224154646) (lf 2007157) (lf 2007157)) (lf 734172511369134104)) (node (node (lf 29140078370853) (lf 6715326497336932417564) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928551710789) (lf 8559955857719852957704) (lf 59928551710789) (lf 59928551710789)) (node (lf 2072701) (lf 7453367395972985421850) (lf 2072701) (lf 2072701)) (lf 954870333990141982)) (node (node (lf 7583703085) (lf 7379508369780556333096) (lf 7583703085) (lf 7583703085)) (node (lf 14430134471) (lf 909804095509020684) (lf 14430134471) (lf 14430134471)) (node (lf 3424553) (lf 13153894438) (lf 3424553) (lf 3424553)) (lf 1135002774548742190))) (node (node (node (lf 112160656195725) (lf 1135023667417153620) (lf 112160656195725) (lf 112160656195725)) (node (lf 67623924949035) (lf 9298086850338686091310) (lf 67623924949035) (lf 67623924949035)) (node (lf 136904835915945) (lf 1044916484390043668) (lf 136904835915945) (lf 136904835915945)) (lf 3178869)) (node (node (lf 84626873552489231146975240) (lf 7527172381168909221904) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1663171) (lf 9530515470) (lf 1663171) (lf 1663171)) (node (lf 69827109511255) (lf 111055640870934) (lf 69827109511255) (lf 69827109511255)) (lf 927831143637172248)) (node (node (lf 89462576903014139050622984) (lf 8043591149838238384156) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 43435743043599) (lf 1107960283042856968) (lf 43435743043599) (lf 43435743043599)) (node (lf 1720445434923532350) (lf 135247849373732) (lf 1720445434923532350) (lf 1720445434923532350)) (lf 878301994170105896)) (node (node (lf 3691421747) (lf 9298059825442386935848) (lf 3691421747) (lf 3691421747)) (node (lf 50033349713947) (lf 9395585036) (lf 50033349713947) (lf 50033349713947)) (node (lf 3506487) (lf 16509747238) (lf 3506487) (lf 3506487)) (lf 1135006073083625524))) (node (node (node (lf 113261375897743) (lf 1144052856904466556) (lf 113261375897743) (lf 113261375897743)) (node (lf 4094074909) (lf 7896107282434980642868) (lf 4094074909) (lf 4094074909)) (node (lf 1941613) (lf 7305793440084505690132) (lf 1941613) (lf 1941613)) (lf 3506557)) (node (node (lf 102815008792731) (lf 7895918115857467949080) (lf 102815008792731) (lf 102815008792731)) (node (lf 1468229559387799623) (lf 344097) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1144050661371723990) (lf 1062960569982205974) (lf 1144050661371723990) (lf 1144050661371723990)) (lf 810737553593761820)) (node (node (lf 33538124898341) (lf 9298122869240100470812) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436416017) (lf 891787497707978760) (lf 5436416017) (lf 5436416017)) (node (lf 3514795) (lf 13153894436) (lf 3514795) (lf 3514795)) (lf 783720904101576748)) (node (node (lf 93091568025198314593337364) (lf 9372062974519473537064) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389369947) (lf 78068144439310) (lf 8389369947) (lf 8389369947)) (node (lf 3211591) (lf 16509747242) (lf 3211591) (lf 3211591)) (lf 900822190994817082))) (node (node (node (lf 417813) (lf 6198817656675055681552) (lf 417813) (lf 417813)) (node (lf 4228341815) (lf 9298086854736732602422) (lf 4228341815) (lf 4228341815)) (node (lf 1974385) (lf 945840589646282774) (lf 1974385) (lf 1974385)) (lf 783715955024183312)) (node (node (lf 103364630364300) (lf 7527055291976643887128) (lf 103364630364300) (lf 103364630364300)) (node (lf 110514274869385) (lf 639585917232857096) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905574121656) (lf 1126035154961088534) (lf 136905574121656) (lf 136905574121656)) (lf 1080971123422527516)) (node (node (lf 26941189349391) (lf 7896161313535881281566) (lf 26941189349391) (lf 26941189349391)) (node (lf 102762974726246480931749908) (lf 8560172030501967134728) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3375389) (lf 1108013059601661988) (lf 3375389) (lf 3375389)) (lf 1135001675037114412)) (node (node (lf 93696104730989123407855654) (lf 7527109346167288709164) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1695903) (lf 7748524301755060109326) (lf 1695903) (lf 1695903)) (node (lf 3490133) (lf 1062977062656868402) (lf 3490133) (lf 3490133)) (lf 981894680869027912)))) (node (node (node (node (lf 1155085) (lf 981897979403911246) (lf 1155085) (lf 1155085)) (node (lf 12416639129) (lf 7527082325669036064814) (lf 12416639129) (lf 12416639129)) (node (lf 6912794663) (lf 1107966880112623636) (lf 6912794663) (lf 6912794663)) (node (lf 3211625) (lf 134153707094086) (lf 3211625) (lf 3211625))) (node (node (lf 116558702772373) (lf 9297942718657935556624) (lf 116558702772373) (lf 116558702772373)) (node (lf 9371806279240076607646) (lf 9298239990318203011150) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 66528305913909) (lf 134148203528214) (lf 66528305913909) (lf 66528305913909)) (lf 774708756306296856)) (node (node (lf 160532187676709) (lf 6715371533333206204444) (lf 160532187676709) (lf 160532187676709)) (node (lf 100344827939109294114947084) (lf 9224038644374604775432) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 114852675792889672658419772) (lf 7748524308352129875994) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 1080953531370700830)) (node (node (lf 11879702701) (lf 9371756729744811786280) (lf 11879702701) (lf 11879702701)) (node (lf 5973401685) (lf 1062926485121433612) (lf 5973401685) (lf 5973401685)) (node (lf 3195179) (lf 13288128550) (lf 3195179) (lf 3195179)) (lf 900818892459933748))) (node (node (node (lf 1171471) (lf 1117010366271782998) (lf 1171471) (lf 1171471)) (node (lf 138001394393243) (lf 9298122879135705120814) (lf 138001394393243) (lf 138001394393243)) (node (lf 1117024664621465800) (lf 1125981278890672148) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3408249)) (node (node (lf 101715094446217) (lf 9371846788543219826704) (lf 101715094446217) (lf 101715094446217)) (node (lf 178125984563269) (lf 135247849332758) (lf 178125984563269) (lf 178125984563269)) (node (lf 69826975162455) (lf 134148203626518) (lf 69826975162455) (lf 69826975162455)) (lf 981874339165716504)) (node (node (lf 128105521160329) (lf 9371765730346996776988) (lf 128105521160329) (lf 128105521160329)) (node (lf 113813078204559) (lf 74769609555976) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114816703) (lf 134148203560996) (lf 17114816703) (lf 17114816703)) (lf 900827139132686376)) (node (node (lf 7717969971) (lf 7822347321140702724136) (lf 7717969971) (lf 7717969971)) (node (lf 12765696388745191309338) (lf 107761535320076) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3375425) (lf 115454224252970) (lf 3375425) (lf 3375425)) (lf 900827140072210486))) (node (node (node (lf 82209907429036952849072136) (lf 6420151563962208682000) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107741) (lf 9371864822732938641460) (lf 8389107741) (lf 8389107741)) (node (lf 68726792233005) (lf 108861583835156) (lf 68726792233005) (lf 68726792233005)) (lf 3408255)) (node (node (lf 102265185861787) (lf 7379454317788934766616) (lf 102265185861787) (lf 102265185861787)) (node (lf 963883583378350274) (lf 891820483057057825) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 2039929) (lf 14093533206) (lf 2039929) (lf 2039929)) (lf 900809546141335580)) (node (node (lf 59926403964941) (lf 9297915704756752678942) (lf 59926403964941) (lf 59926403964941)) (node (lf 117661972979906) (lf 1107960283042988040) (lf 117661972979906) (lf 117661972979906)) (node (lf 3375377) (lf 1107994367903711268) (lf 3375377) (lf 3375377)) (lf 900814494413422636)) (node (node (lf 103366442524820) (lf 7822203208151649861676) (lf 103366442524820) (lf 103366442524820)) (node (lf 6241820701) (lf 9529753614) (lf 6241820701) (lf 6241820701)) (node (lf 3539273) (lf 1062957271447273522) (lf 3539273) (lf 3539273)) (lf 954865386523361338))) (node (node (node (lf 679959) (lf 7527028265980833103888) (lf 679959) (lf 679959)) (node (lf 4228309039) (lf 9371900852629469298742) (lf 4228309039) (lf 4228309039)) (node (lf 111225898279994892218925104) (lf 3355738134) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 900809545336029200)) (node (node (lf 86440483642843358226989070) (lf 7896017195049270280216) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 110514207752328) (lf 78074452492296) (lf 110514207752328) (lf 110514207752328)) (node (lf 68727731871803) (lf 1125984577425539098) (lf 68727731871803) (lf 68727731871803)) (lf 878296495940796446)) (node (node (lf 11142112670088899674126) (lf 6715389554328785485864) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 134704470319253) (lf 115457848393736) (lf 134704470319253) (lf 134704470319253)) (node (lf 3490077) (lf 16778215460) (lf 3490077) (lf 3490077)) (lf 837765199141748782)) (node (node (lf 135252682408119) (lf 7896107278036934131756) (lf 135252682408119) (lf 135252682408119)) (node (lf 1056861) (lf 115458251046926) (lf 1056861) (lf 1056861)) (node (lf 3391835) (lf 16509747250) (lf 3391835) (lf 3391835)) (lf 1135017070347386952))))))
set_option maxRecDepth 524288 in
private def p22563 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a2075c11101d514de2a285368a6b151429a405b822a016a271c54909c5147e2a3851e80c30454030405d822a017223cc54b08f111fe2a5847e817b044c05e40b9822602e205bc113016d02ee08980ba8a43151c29045258a8e149228ec5470a3911ee2a5847a8b03172c2c045dd8c2218022dec6110bb9161e30885868abb16f42ae45ef8c6217ba2f5c6310bd516ae31885aa8beb190c2fa45db8c86176a2dac6430b6917fe32885fe8bd319442f445fd8cba17f230ac63b0c49156e31d855a8c1b192c30f460b8c9218da202c61b0809100e30684028c13182c20145c78c12100a151c5c7054517162e282a28203043c0804103821e040a07fc10f01fd017e08a805e820b043c082461386aa3b4a2e4c41f024d170e08a8ebc8b7f152c75242c985660b22187c2b7061d0d7e15c835e8b73113c18545a18a9638d2163c2b3058d0b8e15a82e285bf0ad416f42e1856a0b821b0c2b906c10c4e15b831286230adc188459785663a9a2c9c26f1d0d162e15185c303e7190c2cb41eb8a2e144a0aec2a30806184c2e441559ad205546fb8d490262107420286170c96164c09281f51975055620e81551be23514098815b1db5055620e858b02aa056c6b84155883a2b1c56484050c3218ec2d0814b029e05540ae85bf03e607ac2dc45bf883a395a2c5c41d1dba056c20286170c321854325863b0c92164c2d0858b029a16fc090811a8b7f056c0bc81751dc2049456c8adb025a047c12685b981060a8c11e85b90b7d3b7603f8c7e9c5316fc1514d69883a07bc6b480851dba38a276fc2a30b9617226b4cd69010a3b7a6b4c41d1dc602146b44ee382b6101430c86150c7619242d0858b029a06e408f4ee18262049276fc1ef083a3b76202861700fa192c2c9812502623212727c063009d061e225841b071a0ed47274185830a0aa40c345a98cba16a276dce9d0235178e30a840486c70ae41b145d58bc60c32169c5d505a53b6627084c48c7b04cc09246278c4e18f271fce3f0b493b5e0ad814c9d3b101474e858a9dab04c408d4e579cae049a30ec61d08093b0630b84048aeb02f41798ec10ae93b4e2a5819b085a11fa768c1a900d93b3e0d8806e9d9b09cc297447d8a9611f2765c227094e13ca291c25f0a453b262c1856a9d8f087c0614d15887210ec00c4603857a0d3c19045658806159408244ff81a613fc0da8d1485e30e9c15e82f08b1304041de86030b113b161d280a701713b0e088825b004203aa2b4c5691d83172c2ef4eab811e0f7c7554ebf8c66159e30885669d7b06741ac805c9d7710842084eb987ca181c75a85249d6f0f9412f852501d23ad632b857f8c2215fa730c2f7003515662ac85889257398423f4875925621d401388949257008c012892a9d67044405e857901d1166631885989d57044c7554eb18332158a757c2a30176170c2b7c6430add3a4e2e182a28bef3a4c1514563822602f4030856f0c86158a2abc5570bed16ce32e85b28c8b19142b9c6110ae5181e12f80ea8acb160c30345558aaa1592301c5590c053ab631485838cba160a751cea30be90b3615982cc9d5702f42bc80ea8c73192c31c45b18b62075a302c60505813aa604d84ac9d4f0bec1644e459c8a101273cc1111cf138ee2028e3b061115e62bc86510ad918be2aa862e8b3715642cd45d5858217362e685d49d4b06741ac847e8c9f194432746058b1e174630285d08b6316c4751c6430ca53a862ac85749d3f100c30685550c5e11ea74ec6490c293a6e12280e49d33074408f4e97834e050274ac2a309ca3a4e2a985c285cb0ad417249ab935603aa742c4031d0a0de2748c4030a72196c3034e8f84ca3a3614582b09d170a4c0fe4e89855e38f6153818091a3011402188d091f30b1419648d591aa010447c45c18b820a8a6b8c4051c7a052a165c2b3059530f66b882a287ff08241ff49d783da30f2309c5590c2519062a2854913ad154e2a986409357100c2bc86510c11262e4d582871315169e32885a683a709dc0e94e87806603da742c6090be719442f9460f8aae183c2014d6f9abe0e3c6b74e8384121304740c2a30a7235c62df865b8cba196a6b3cd71076e359a0e9c24d041206d41518e8103a516be32885ae9d0316bc32885c09cff114423a4e7d887a13da73dc1a704d205aa1ffc25707fd39e607581d90af639de32185b09ceb09a40f043ff836a09dc1ff81d29ce709a40d382b09ce30b141814e6f88a21042736c28b048539ae11480c49ca339440a6410d851e0432733c25f1ccd16e632e85b89cd3108c6ba45398a8a14e2733c54707ca0a8c07585c11ccb19442bc4e638a9611f4730c2a30c5e18c42e245fb8cba17ea311c6290bdb19742f645518c92188a1ffc5af0b6215442a985c10af60a8c1ff80ea8bb318142ec45a582f6053a2a7c54f0b49397e227830d1ca2053a729c337088e394c20245e58c76179272ec2b7064a0b3272dc11f1cb339542ce4e57880a164c32586169cab19242c5454d8a9a0c2a71dce3b0bc9394e30d85e7061939462d185e78c0a179a2a6c5e7080a153430d4e4f861a393616b85e38bae178a725c31706160b0c2f085cd8c921732724c06300a5391e207840d0001391630b85d78c96175a721c63b0b41390630c84049c7f101471ec5a11c7718ec30c4e398b3e38de32585929c6b0d540cd842d08f9) (ReplayFast.packedGroup 6 0x78a313c6650a6d1856144815c8c1b246c05288cc8c17245c05388c88bcf196c29b45a38b462a122f2c0db0485178e03180168afb15542be45e192ba270402188848b8703b401d45a388ba116c5434563800e158a2d0c2890a6d122e2458ed88b2b23540a6458f8c9e171a229c5bf1d7e170a193c453064e0c3a2b0c5e90ac11636229830e8ab7088427a45578c2a39022a8c05700a2068c038451184a61484263c64f0b8113161478242898705ec6cb44a39a4a02046fc4461879a0d8a203c1f5179d0c36121851486170ae4000430984d2067c15842f586d630ea16fc31b062e2e9a16ec07d19bd0b0e3138594857f348c0408df2840b0e3416a4201987a14da0f5c08317a9052e28983eb0a1d046e11084f280e7081415382008053052c08d841d1c821794014831706160ec420e84050ba20b0a014c0290296355c08d841d080a17640f580291aba32241c9807305aa30ac173837d0595052e014814a83d700a408d841d03d60c5c71d84051d820ccc2e88e370c720afc17382e105be39a41c58c8903ea1312161c36106ca0b0a0f5c02903d6046a16cc37b059507ae0a5841d1c823b042f28e371aae07ac16c82dd072e0b7a16ec2dd05b70f041b142d986660b6c74341eb883a0b6417082f505ee32246ba81eb16950b661998309061a0ec432882d906c507ae0fa863c82973adc6b5411b805234d206ac3cd06c100a675b84f902b600a40f5841d082a13e40ad83170236163c2c685d10bce390c30a82bf05860c24185814d029611841a483d3032211f431485fd01aa0ef208dc15b062e047c08d84070b4616742e885e70aa20afc161830b08c611841d3808b07a612842d083750aae18ca203c15b029a047c0dc8d8c83d70c5c72084050bc6179430a85d11caa0c2c2318461057e0b0c08f811b07a60964250862a82ab07bc5944029894600a472a85e3025b107473940299d6e128c096815502b612d4261841d1c8210142ad8e430bca18542ec814d029605cc13c817b02ea00a40f58b79177e2fd47028e4906660b5c186838b18d107ae0ad8e83098e0c54185846103d60ec423b840706c20b141bd84e1888610fc11584f2898f165c166837d06f62c6474c8b8489873adc251812d02aa365c0ad8e730c1639042f28361076216e418a82cc82ab38340ad81551c82390c0a6814b04f205cc2f18e550c2a17942ad8da91d0605ec0ba8b7f17fe00a417d8bc10ca219747244155883610746cd412d894605542f0841d0bc6395476a83c1098500ae0b686fc8053056c18d802b0052138408d830908c2044412f834d026204b473144c382b610747208e43029a08c42f18e551d8218e420285d90c2a18c418a846308c2145c288836106fa0dec30683630a6610741c584c3098e0b540f784291bf118c62ec841d06c20df41bd860d06c60e2c16a82e70591183662f8e991c3d17860aa84a302b6178472085e31c86179472a814b02e6367c76a8db115922d6c3058361076216e41868e5306360ccc5f38e491759182e1be837b0c15178620d84151b39128e25185e1080e104c21182dd1c82178c72185e50c2a39540f586511da9178675e815b1d6e183431885e11b2e2de4664841d05f207d47208ec105c2390c2f286390666053418684c704620ec42998e470a29178625a82f505c20ccc32883090bc239542a8846308c2145c23b8443087e04a4115811909e6070c1bd84b28c6338346d482f5083a0b8472083330bca3a1a306ceb90bc639547608e371c82179476a8e9d0c1a056c7418b33170207d43184e9d9b622b245ad860d85ee0b841998e868c1736d474c8c388947056c74e84070826108c7208ec10bc6390c2f286150c1a395430584a303d53a760ad82e31d8a395c74e4ec585ca0ccc75c8e410bca0c341d8836302a93af60ad838b1d7a108c72b82e31d3b0be45bccd9716f2107474e8e829d7b0e2c75c8e411c86179430a8ebd06120ccc172840703d53af60ad838b1d7239042f1860b1caa3b0430685e50947055476282df05ce3b5417b8ed31d7a3a641af836506fa128a76ac15b1b2e3b547084ed386f60d7a762c333061a31a61d883628947128c6344ebd970a2b2471741559d6e115c27c81551b513ae620e84151b613ade0428eab80fe32f2753c2fb05953a960428cb48ba709340ae455d857e00a42ae85d29d0f19441844e83825e046a73cc07f17a1395e2118e569ce7106c6cf41eb82b607aa733c587054539660f78c7e824f05ec0934e5785ea0b8a71dc3171c7518ae2d085210c9e18aa726c0851b0d38d60b687789bef0ba416a44c5898a10bc09241eb83d60ec41854df182f6052a0f5c14d08c608c40f544a3882a128a6b8c3371c9a0c226b4c23f04820ac26a4c27301f118fe31f864f0a412b260ad8ac895b70e341c88c8095b32b2c0ae4ac9826a046a563c1911d2526ae138853091ab396408d48d1810601fc63944e182be0c6c23144a389c2128c22c84308cbb0ccc1844651862a0b22325c33705ad192607680a28c8718bc201463b85063a0a2bac3ad0ae9162608785888c6f04444d5463188323b82312c1111d71187e12b8e7887ff04441ff461b87563aaa30cc1111d6d185e46888d48c23044473342f1869e0bc2303c1131d89180e1ed86028a47151c29146018222181a2e5c2231ce5139e2a484e689cb152427240e98222)) (q (ReplayFast.packedGroup 6 0x2da690c225012a030a68fc209036a075a68ec2c9070917fe04b80c2876f0edc68e8e171c250ede1db8e1b0776347a1dbc3b7076a34821dfc30707aa171c2ff83be85e70b441794e0f896a01ca352c17b15a51a8670486a100021a7c0a486a28d431a840a486a49c131ab435780009c0f0a2c0fe4daf835205aa2eec5dd0a41080e145820284df09bc0d4802d02d536ae15281fc9b4f1c5c38a80009b471c2c38680008e131c1c38480008dff1bf437f80009acf00b47684d61805e03da68dc02f065d346614a81fc9a2f045c67c4d0b850a040a67fc21b1d1933ee1bf8eb891ff108c20848d391a623fa04cc09901850ee667d8cff076e0ee47044cff9c1e0eec7034cfb9a3634641da8d1699f3342c67f8cfb076a33e2685cd6707760ee46b04d059b72341c1dd8da49a07340c6d78d050776368a681cd0b07720ed46814d0b9b4e342a6cccc891afa0e4c6ae42f585ea364c6cc836f18650bd66d582f5186936ae1b8836d1b553cae12682111c513ca604a80f49e4f06c40364f25895a09b40ef4f2390262efc22d88109e430a540ff4f1f87ea0c4a78ec1e5048a0a3c0704f1b81da038278cc3f10a293c0e3cf87a705a21eb2270c40b09c1361606f83ed01c532366c2807d19190c9619282c89b5305ec6d44ec98f261d5c22d87969b8305ec6e04e499d92040a6acc2811ab138961ef8e488c8704543214e058a963812495c54b1255111e2238e248c4b151c3124ee7883e3c0a223c4471dcd3c5e1a58e729d5f108c7574f1580c60062789c17b17bd3c4607680de9e1f08940f04f0d878e0c4a785c26304853c26293850c9dbb102c0004e9587de137219fc33f1d2939fe2938e7e88ab115476e4f07835e1212782c4e909593c0e20e8e209c2f0ee470b4f018a4e11ba77fc44f195d3bf610e81fe9df7006c00b81ad02853be629384b29cbf0ed411b8e5e9b4f0edc6d34ef786322e62776c1f11dd93bd60f681f11b593a5674a82e496a308dc5a84ef3887a13d2778c539020a15662ac86669d2b0cfc74a4eef852e07f2776cc7b03da3422775c2ab01853b6e2238eda8bf32aec15145818b0217e22c8c39b06860b9220cc4190b213ba6154816c9dcf113c6e94029891a00a276dc4491ba1395619e83128c9706c40d780188bab088427b4417866e175432542d5882e0b522c8cedb026204762c88e5502393b960d6806c9dc701b400a45dd8bba195a750cea10cb13b8609c859b0c69046672a81189dbb0f3c189411d8392047276dc1ed1dc13b6603180349daf094430d4d2985d22d222e6cd47026634a216ac36d05d20b042e6838f05a93b5607a80349da703b404f4bf9835606c401c4be583c209ac04f4a4f80fa2f424b5c26103c125960428bfe8c2b043c30a4937926e2f8c20c8bf8926f107c20b8be49267036c4b44915865600ea067c933126e2454067896a926f034c49b49339266293c066896492d3099407a496387de0c4a47fca4912c6029c47d48d391a625a405288fe91a702c405488d29d8b2fc475ec1cb180d39e61c4835e979301f403b8bc882d305a40b382b0882b39e45ff42c3826210740fa81250586105275cc35f1d6f0f9c1b04eaf85f20b8a725c3b50896392a72dc23702b6396c62f4e9587ce0c4a743c1a5030118562a286149ab3044c6ac463b8a8a18ea724c3ab1c91190e2a586429c8f044c723492b822a24aa702c1151c0937760898ddc9b3b04546ce4575822615d22e2c2770b89399e1058e66959304545644029888e00a2312c25f0c4918c60ce8e948917084c3184415882a122a102c41b040918662a386189c1b129c74344e5875e13926f3c3591c1910862108de696f30f945bc414787020b2a0a2c147055e0512543c3af150d148e1f285228c030f943004cc984de33220b8c42302e13a7e11684f69d3b08b40614e9985520abc0fe4e9586b2017475f8e0c9d0f09b42964e83833e060273ec11304261702739c19108f9171612682090b8939a615782ad03bd399e14383a5015213040908e53817607ec2d9856a89cb08642724e51884a0bf2724c08f017a0de42f9856c9c8f0ebc10c8eae9c770f94292492b833a0d644954e1f87ae1472321c3590c8616fa49bc0cb126d38360ce847a9c0b06741ac8e9e9bdb0dec1b0457d8afa01826cec2171b39379e27484409bcb0ed42a64ddd84320ebc74a463f8c7e139a6cec00503322e9c05e4d97803e01826acc0a5041a399c0824c2d9b2e30b41b68d589b2f0dac1b78c249a4b09cc04b80f89a47006c0374cc9806603e2634c1a900e1317e2248ed6987b09a40ef4bcf84e2067c0b54bc188a2149c2894bbf82de1d8a2abc3e90621118e2ab84628b7316e42278e508aef03a408085830aed2e9e2b78e9296ff0a240814b7984be14820b8c2f905c105be0b782ad02e1157618c855c963306741ac847c95930d4c1ed8608950f08642714a85867e0c3a48bcbf11bda0cdc6f348d5893a32fa466c28302b923266f282eb1bb922161f483ef06c50f2e1e583628b17162c09b465d865a11ca328c1a704c60ac231ec621090e0d140d883f7009d18860d284868bb31764310411b89a6046a31cc22b1cf918c604683a5017116360cb847a86470c8c2c6462b84e211b429740c7845a031a079c0f3013915e62bc80b88493102c220424786520b220f2c247054a09220f1c1e50556) (q (ReplayFast.packedGroup 6 0x24462c81ef188d201e34d81210d45186e6958c330392361a2bdc01f092e039c1ef803b02da149c12288070126095c075861b0af61aa47048e771a3d201e3538ed70f391bce00a84970de61e6c3bd86a70e621b5c090802d01ea32343ac81490f3a035c381876b814a3272379c01500061bcc39a869b0e5a1b3408983ab012209fc01680bd0e5215b42b98255031616bc15181d7157607bc55e46f387fe1aa434b86a3024200b434f811718460db469743ff82260eac04880bd0ada15cc2d783ff04aa162c2fc81211862071c61143ff83b2045c2c5818d07fe17e63ad802d0db1162e3ab802d0da50ffe090827f0bf1033e00f80a1002a000c3e387a90e8e1ae4403878d02260634090827f019e1bac016876b022e0954562858a819f095c04683e301d62aec7328e7c80b313bc116822b00360054110822709d60cfc16682fd01423ae42598003092e103c205820705560abc153806d02d603e45428343127a0b9479e804907ce0fc4121851507fe157402c87a90ed61d1c067882e8abb1b4436b86cd0de6033e08b8d5080b3000c1ef89e500b21a9c06783ab011e3aca02cc9e500360b9c00a805900063d146178e2b101e15743ad86ff0d3e029460b4c2f87be1a6c39c86fb0e9a0eac0698eb2901f3d1408b8f4087ff0b3466683b90f961dcc3d7880f0fc620bc3798193022e009c7a283fe867f028400d80151d72000c24b820705560abc71b806d02d603e419f82bb05ee33341ce8c2f10561f1c3d4876b0d721bac054808d022e3032617cc2f1c4a1b6436886d70dde045c7a280a9181930be353869f0d7a3d1408b8c2f15b6309a19fc40f08160bf419f832c9c6f12cc00d80150006125c10382ab054e007c018802f00c63a2471b8e5508ce149c1228e410e8e1a6c39887290d9a095430d4e419db238ac36986d90da21b5c37a86970dba064408b8f451c8138ae1ef89e50c3638aa4f2c25104b6095c4f24ed98f1a1f1c3d4876b10621ae437587df0322023408b8e418a96044c0e94e3781423ae400d800305760bdc666839d1c6e1e343e387a90d7220ac3758121011a390271bce370da61b6436b86ef0d2e04847a28e418152303a71bc3df1c4a38ae353869f1e8a045c30f4ccd8e8e1a6c71286cc96e30aac1158221045a0abc15384f10a6214b429d84dd07360fbc1f982fd0602060c194801500ae01b249ec2e507e6015a2e8c9c707b626ea119c233046a08dc2acc1010ab214d22e7c54b033638a22e4c49f042a138a2cfc09503bd10160428e2a829f053c1f483ef037633041b18f46829f37fc0a781bb0102021463d893d19c506ee03e8dfe829f0df41f383f307e2014402b81a3029e01f40dd81bf851a060a0ddc40f0a2a0394202414f86fa0fcc02b83f107ce103c2e785150462375c0dd805702e6053c2cf8e371c86102c08f8cc105c2335420f85c9037e39022e7c3f307ce07942e78cf683cb07941468b708b9f0fcc1f38dd701ca173a1bec18506f9173e11d8c7a880b375c701823b1a250df6604840b06fa375c0bd8e211bfe0b8408f807303da1df21bec1851bae0df40bd8c0886fb1e2419b8c08824b156429c411d823a0492169c7c905a21ef2160c1a1030106ee2278dd6823f33047a38cc11d72047c666837d00ee307a08fccb1089e3d3475c83651942335420f8cc1191601cc17382bb05fe0b04169811f0ba20cdc0a88159080a2f4c5cd8077037e3b6460f809b03761e6a08fc2c1023e173c72181b902993d367a48ce31e97102c1cb82e507d20d8a7a4c08519813d1e0428ce29c27000c00380050f3e1cc4302c43d0289047e302811e9bc30d8c3d783071bc202147094f458126024434b4f4390a220d424f87b69e4b078c1128f249cab0bf472a832a9e83303403f8c26984b308c6128b0918520bbc099873c9e7f1d3c3a884290e793956207840b067a39541f382e49e7b041c070805701be0f241468f3b84ce09126a8ccf91e3a038a616cc2d1aa235b41b88c269e7305bc1318f389d6b3ad407443bb88ae058c18d8bbe84770eec11d87e29e7300dc0d4816c98ab021462a4dfb834e37ae131816a9bbf08a401d8037034e31ae0068140989f313c0e481d11bf5313e63581cb189d37561388469035605b26bcc1cb18a535060cf8182978f098478e4bb5836212125d1cddf063237aa178c2d105e11f6e3ed881709fa2ed45d1816302be35025dacbb51baa35e231fc1310c7d2ee62bf80e897472e8c0ad8bb8976b2f1c5dd823717693cde37582bd0dc53cd600981409e67008401187629e63103c0b7846f035605aa6e7c12f0e71371e1a383be9ac735540ac8dcf0632371a6aacd550632358a6eac1591ba930ee60e8c3b03da3152797cb59170607bc5b64f2d833a017a5b8c0e104ca09125a6c27301e92c6e58d8b41169a07345844b1b96362dc40e88b0e9637072c0e48b1a93ef0dec75c45a38b4627da76dc26105613a4e2a282831d2531a60188c688aa3041c2a84e39871a35c249ec3c306c51836306893c888f3b6c2234a6d82f61d5a4e1c08d1215264612a861492e715140ae45a59322270c023895e824f049c2d24971808201144b9450b8a1610424b6c97114da029c4b64971815202944b845b9862a16e2093ce39024d21ae005886a9da303841214e8d88aa090a70bc22901852e9e16682fc816f043c052820d174e) (ReplayFast.packedGroup 6 0x3542528512927b091449e879b0e621e743cf800b0aee1b74586813116a307bc5c14b0d991a08dc5b0493d927a1cd439e8739036a2c1e4648b6716d20ba45b648c991920bb41778dda942f2d046a182ed1a8d24f649e875d0f761f5c08b800b168227965a781ef167924f649e8b15001606d43af81170b9924f62bb81170eb620160da86dd96a604c45b64577967e2d445a040f589de016416a87910456089c11082ab01ea15dc36f86d70d9a1b6436e86d1001606d408b8b408aef044c277805905aa1e4411582270442081c4f28577011a023c3cd87310f4e1e743cf87590f52064c13b83ad069212943db854707ca05723c8cf4b060115de16c8c250aee1cc43ce879f00162c1c5868235161d15de2bb855d1d12012440281170e6a1ce43c886fa900b1d6c3ae86fd0f2306d4052857b819631d22bbc577022e1d6c3ae875f024206d40058b528aef1cd43948739036a0524620455d8e5a045c3ab42d580b213ac277840f081608ac1138221045a0aac15782a705aa31a4038806f005e15dc17b82e5060220141f683f90092041c18982430a2a15742bd808d127a1e3c3c487810f220b441db493d927a285c58a812116f62d246094b7b83da07bc60f4b158e6a002c3de4a17960e020c58a457b8f361cc43cf877b001615ea402c059054e0abc30dc0b700dd15de20786a70d361a7c08b835107e60fc41f3831301c21afc12185151aa10d4635b86a908160b9435e83010d620b446af8c8103e2350a16ac05909d613bc24b840b0456089c110822d040e0aac153835105920b8468e84b30aee0fcc16a86a90d4e1ac435a86b90d7a1adc15e82d10c36330c0f68dda85ab102c17082c905aa2014617879e900b305c5a4800b16ae2da45898b4508322dea16ac40b05c20b247818c2f100a285c07c802d157a30cc16a8b498e6a02a43a542d58016045c5a38c2516860b545a44c338ece0b443b74c2f8f7a1cf43f987ef01520cfc0488abb184915de20582e105920e742bb80f9005a170c310896d1e062af439e87ef160b1d7c048811718492af658282d10e8a2af43b34b058e961dbc55ec00b022e2c8a4b6c39d0c42305c4b64621985e1f2405287188b87102c17082c90d521ac435a86b90d7a1adc34c82bd05a202c4661457788160b841ce86210b8615dc28382448b87102c170839d05922c144b68c1711a630bc55e85c2985f029c0548704982f330c66782ef165525b61ce896d0e7a1fcc19f8c81025e2caa582c40b05c20e741648f03142e23c44028c2512da1cf43f9833f157704bc582462181c2090c2bb86211e0623c450b88050f7a1f5c4b681b51825201655e82d10e8a201455d8818957b1d2c415880b1577002c15e8e24942f1b7c37782d10dcd23c6048808d0dd5188620582e1081e0c3c31088f10f4e37843d148f1811a170a310cc5d010a31222e1c2c90dbe3cdc3758f4518ad15de35486a70d6a1ae435e86991c121a5c1ed8f45050202c412880cb0aed0d4602c84ef08160abc153806f06020b9417bc3f3016f060c02b405989d613bc24b822b044e0884116820705560abc00180150036016425282f7016e0bf415d82c506f60e041ce85c30c420d4442086c50ea602a41d2833f017604842b587970b063a24024803f0e461bce140810486a3005415582af04b21bcc1a886b50d6e0f841a389f311e2149419085eb0ca923c622b845908be12240b688f093e7007c0b580f90d3e009c34b46f385560abc40e880b07c20d1c37985250caa17ac190801f02d603e43b780270ddd1bce15582af08ae116422f848902da285a1a8c1130006081c15582af01520e9419f80bb0ada15bc327835107c20f943a086e3024203e43c280631d110d462a386090a4a115c2448351100a0d2c4084351868e0d4441046218d521f043e987c90f8a044c1f083470a8e09641d285c70c9e149422b845908be12240b689f28b87103c15582a707d20fdc1fa850d0622091407280f5150a1884354877d0f821b643e987c90f961c141f0825f011a0a1405385c28c4303943798620950b013474446218d461b4c3cb878f0f221c0412f83e5011a02a414085c3819a15da05bc0150006102c15582af054e3d2c73083ff070a021c04e80e70b861cb43be86a30f2e151c12c862105ca0fdc1a1806d0e02162c1408193016d18863cb840f07de0f9c1f983f10a1a1e4402b87010f32121c27d806d1ace0294764802f08ea33b22e1c0e71e96103c2e183ef07ce0fcc1f8850d0626015c122806d1ace0394407893d0242188249ecc8d1a061dcc0a487e28b87039c7a5840f08160b941f483f707ea0d0c036833d0a1a359c01785c3048a1bcc407c7350bf2345c3e546f3881e14342bd86218ea61d3437d84ff0e7115ee0908d03108e1afc733883a85ef006c001840b040e1e6c35387310f6e0bdc17e83ff0ef604842bd82e50f5a0fd473387b88af71edc20783e707e214343d787b909f636e21ffc2af054e060a17bc5470d4e044c3cd8003058a0bdc1bd87a3073a0f843d680a9074a02ec2b7833f0c1204841a8877b0c421eca19fcc9319420e3464b40cf85fa3d2c1c24059845a08ac00a800309d613bc24b82270442081c15582af054e12cc75c80a1067e0b3402c80631d12033c2bd86f307fe1e6c3bd8731024239346c943ff802a000c40786a907fe1cd2407c61b100e)))) (q (q (ReplayFast.packedGroup 6 0x1adc334834d03a61ad4115869b044e1a9c11086a900b213ac277840b022e08e42598e7105c21ac400489e5142d08e6115822d00ee1a6c11386a7022e054406a866904421aa402c84eb09de081c15582af054e129405086b9047200d476a82d9064207660ec835a86431ae412a811703321adc1a686a90b9a06d47048351048a036c28280d71d720bdc35f86c70d320f4c30a804306ce2f6a16ccb0904ef308c0998c28847303e434b8f4500422e4a0e9c22d0cd208ac34d82270d4e0884354805909de125c10382ab055e0a9c18a81d3094a028435c89f304721a7c01c811701f23d145c9423982da375422b85270d82091470481b504ee09341ad892b026a17320e9c6690332045410382ab055e1b142a3825907c201e434f816d02d6115c00f85250caa19642aa8edf00ba09fc01f8e890d4501e618a840f02a2045c012845f007211d45cf407781aa016427584ef092e08ac1138221045a081c15582af00ee01e439a87310e8a19c41a6823902d61ca412a819505b21d040128321094a1d4c0e9845f17562eec0f78bc486431cc4050874701f20eac04883db0d9a2abc31b42d988160c0c18082c505ca1d1c1f383f307e20eac3a686fb0eaa0f4c30a4239845601e43a280d50ce20d34113873104421cd403b805909de102c15582af054e0b643a0830306020ca4172848902da0bdc1f9874f0e523a2437d854b032e095411c872c85b3007c1158671044e1cc41108735022601642778497040e0aac15782a7062a00e40b681d3094a149c6ea8747048a1d3c1d583db0e72152c0ce837a83a7115c190875280f301e403b80d500b213bc24b82270442081c15582af054e001433d86790d0e074c00f82d90d0600e41a3816d08ae144c2528691064309641f085250606195415d85eb0641144e33c811309661a242938dd507560f6c122868f0cfa152c0cd837b84ee174a16cc6870cf6102c15582af054e0c0c180832905ca12240b682f707e61a3c33a8e890cde152c0cd82550cee08e60238d5883a719e40b58675022e17340da867d0486091422a81d30d0623e477c832e83a719d418a8e7f09121a3c22e8d73026634ca03cc07701aa01642778227045a01e40508381060503d63b187db1025033e3e587af036a1f8a03cc05909d613bc11582270442081c15582a700f2129406787350e621d1c0ec8091161d033e1ad80cf03b203d43e38091162e04c458440cf86b61e6c33c87a703a61ea41a6819916be2c2c1d581f1011e02ec36b857101f215546cb4079896601e41bd80ce80f301e439a873103b2022458741d981ea07bc2ba8b4e81eb2cf40e48b0a80f3103c1c282c5061e0c041ad840f08160b941f383f307e2143412280e5047208ec3dd80a50e0d01de06a805909d613bc1158227044203d4165838105b201e43de873d05aa01dc79781d902622d0203cc0790016001c338407980ee0764587807916d507660e981d90aea072439a8131162d07665848079168d074e3cd87311e5e07bc0988b4e80ef2d4c03b8b0a81eb102c17080d500b213ac277822b044e08840e981d901ea144c39a8671000e0efc7978577039215d4585457796ce0ba45b44575839207bc58e40f58f361cc416a80f5077e15b45a88b588adb04c45aa82e916ad144e16a80f5077e072458b83cd82622c2a1dfcb451a522d0a0ecc05909de08ac11382210f7a1cf43cf82d503b21f5c0da835b8dba2d020ecc2270f3e08ac39e805909de0aac15782a7048609140ec84a50a4e1fbc0b68b0483b313e4064879f092e12cc3fe838504b20d6c1e687f707ae17741de41d388160b8408980d500b213ac27784970456089c110822d040e0aac15782a7010e028404e837f094a15b416a83bf0f7a1e7c3f687fd0cfe151c1a6819903a61f5c12180ed02d60e740ec41d3900a074a1dfc2d5013a021c20582e1081e0eb407a83bf0aea03dc00f85e50a2608e433e87dd069a3ac211ccb0d047215dc0988b3a847308e411a8b648bcb0f9c1f68621165e020c5904575881e03b40b5893d0792144a1dfc09d08160b841218245019203b422a80d701b613e40b5832d12da0efc1ce8621157915b608987350e621d1439e87530ce20eb41a4854704b2001c05e856d0ade16bc3048d1f07ae1ce42f2874c85ab0014005867e84772ce45968b2704762c820ecc40b05c20b540ec879f1e0615d20ecc40b05c207643de875f0fe619fc08b80a9000a2c8a0ecc3ad001602f42b685af0aea30cc08b825503b115d60058b4516ae04c42ba42d588160b845b640d580b213ac277840b0456089c110822d05560abc15380d5014202741c084a506060b843c882d496db1cc439e8b49157a305a3c8c303081e01c4076802d0486052c49e42d5813a1aa4353869b08160b8435880f5036a01c470480ed0485035602c84ef081e102c1158227044208b415582a705aa1e4417082d901aa1ac435486a70d363ae425280f5036a3824121824508c20f0c5b040f5942e232436e40d589de0b5415582af01aa05b40b5803101ea129475c40f5881e121c23740d585aa13bc02c879105b2102c17084eb081e08ac113822105560a9c49e80f5048611841e680d5094a2d861f8850c877f044c3d3879f06920eb43d787b70a8e0efc3d140f5854e0aac1108227045613bc275805905aa1e4420582e105b224f420780f5079a) (q (ReplayFast.packedGroup 6 0x884113822b00b20d1c05b84ed0bca0c9c0378427040e0aac35487c50c2a012430d432789c2109c10382ab055e0a9c17c83268b17066c0c98774864f060c27785910c2a04843c9819b06960c9c09d81f30c5a11fc22b853102da3b22193c1210ef6157408b816d02d600b42c5832700c602740468b7b122d18563cd87cf0efa066c78b86330c6a15fc2cd813b022e1d6c0b58031003e17e43e08257011a0f8c07545e5884e02dc1a380590456089c110822d040e0abc15385e50f361f141d9801b08721f3c0cd813903e618b478b81830ef917961b384ed016e0d1c02c840f0456089c110822d05560abc153830300360bec17c85e50c2a0fc41f382f7073a0c4c0368eb907123c6c12185151a0a033e2078313103e033c48b461583061794646805700da18541f58577078239e4122809d005a1a843108c9c8c2b015c1b1838301420bd440c878d1b4e18260238be68bcb0fcc1fc83ed06c6060c2bbc38301420bd435c88390f1a399c415430396a60c0c59243678aee0d9a2e9c30303ea2dca1b3c221068e3a24116822b002a02dc02c822706cd16463e281210f110d9e2c883670f3516461b385d289df201c35440b7868e08ac110822d016e164435486b70cd215dc744880709dd15de15782a70306014a277ce8909de15da2c8c0b70c12000c1a3805908160884116800505aa19ec2c884ed0c2a0fcc17b866f1d1202942f285768c2b001433d840b05ca1a34054807709821a541f583f906c6014419f8e89024215da2c8c4f106020ffe1cd82e4816f0abc001806f0456088411682ab054e0ffc35480b707f218521ffc2af000601bc1ff82f7068e066c038860900b2103c1158221040e0aac15381130c360fe408383ed0092090c18983630a2a14b42c8867f0d1220ec31d88468d13340c0978cf88cff007c3ea877d0fa6203c143808d0c21186e15782a7016d164612682590fd10ffe157800300de0d1c02c840b045a0ffc2c8861b0016121c3fc461b855e121c36043ff855e000c037822b044208b415582a707fe1aa430d80b70c2b103c1f9810707da0124121831306c61afc40385151a050ffe27682af000601bc304834700b208ac110800b0c2a10e458a83ff015202943f983f30e150ffe20582e107fe015c3c083f307da04843f98363067d186e15782a707f202da30ac40b0f9e0bdc172883d015201dc260884f07d60d8c19f812f1cb118260018347044e088411682af0d4e384c33c806f0d4e1e6c15782a705ee1eb405481830ef617960908c9c8bbb3ab408242f7855e0a9c17b459189e2164418045d38cf21e9c3bd80530242011457945778d46001433b44ff9b6204d469a44ef808a2f9a1d9cb5316ba072c59e43679696174c5b7434784560d1c3a284ef00b213c41b3822d0d36044c113873104421cd42078207055e13fc21c874f0a960d2c2bb874b16920e9403b80bb098215ac2b787550b0618241f583f906261d3437d85dd07660a0408045778d361cd41f986fb014a32f464e81ef00ed13fe34d873500361cf458d8577075a021c1f883f3017a1d5437d85cd0ad60a0c0528d230b0600fc0824347844e08ac3988059044208b41a344ef844e08ac398822d00b208841a3822704561cc4110873500b20aac15384ef0a760fac1fc852d048a1d3437d87530e72039427f44ef845a08ac277801b0e8a13b411387310d36088439a8059081e102c3aa84dd07360fcc1f382fd0df60c4c3a680a50bba0c1c3a08b71058a1d4c28680a10e8e13ec0488c208bbb336464181cb196d13be27784ed06ce089c115873100b2088411682af163615dc050809d00e20e6c1cc802f06020b241c145d383962e12277c22b044e1cc402c82af054e13ba2e6c671002a1d1434d87350df60144052804315dd15de34d8b490aeb2c8c59481cb166913be338874503061cb402980451d8a2f7a1b3c22704561cc4116869b04421cd402c840b068e0d9c27782e50e962d2403b84c10eaa0fac1b1833f0a4b07bc289ccb5071a32e2277c367045608b4110869b0e6a0fcc37d80a519e232f41bdc1ef19390d9e1168221045601641138731068e000c34d82ab055e0a9c276835107360fcc180873d000e186c33843518e8a103c20582e509ba1d2c180853b07d60fe439e824506261d341b182d101ca0eda1a3c40b07ea3a5434d873507ea0fdc1f787550c421d2c0ecc4c100ef330464581cb19e90166207822b044208b415582a709d601dc0ec853300b21cd434d83e907ee0fbc3a683630df618843a584c119623304671823306ba1ce43a38245094a1432190c6710473001c39e405980ee016427584ef0456088411682af04710c0e0f881ed16bd08e61fb83ef04721aa434c86bd0162035211cc3ef07ee188406a81d3000a2c5433d8301068601ba0e9c1d31661035606a8f2f03a72c8c0988b2481ab03540e98c7d026a32620e9c12f03a5076603b805909d613bc1158221045a07641fa83e907ee0fbc36387d506c61884422823906020cfc400800b06b607bc59b423987ee1c9c15782a70686060c03787990d2a0484020800515e507661fa875483a704cc0f78d7681ab173409781351b1501de02c84eb09de08ac1138221045a0aac15780d500ee1aa4353869b0cd21adc1a681d30d6a08e434f816d02d600cc194809d0606076416cc0090d6108e6116807701aa) (ReplayFast.packedGroup 6 0x945194431841627f45498a8b1172295412a85450506009408a835a83f300740fc843110d617642b585d1121517664f88a6b148e045c1df45d18ad62a4c5488e67145915ae1df856d16b204844ef8117144110c62b585d10dba001421883bf0ada2d645bb8121057a277408b8a1e886300141d58431143a276c518809104aa15141418d9c8863085c13f81211ca62d545ac8b57015210c42ec8df68dbb085c08986dd111e226445288bf1176095413f80a91d2616d43d746dd80160efc2b68b5916ee048415e889a8ba3174444688a3115a045c00583be8ba30eac00285d1148627b45128a6f0122095414385451b3917461df856d16ee0af4522811713dd15ae2b588f311f6240c43188eb120a2404483828704220f6c1a7811504aa0e7c4b9456b8ad62174430885f10ca219c08b8121057a34aa2b5c20b022a15ac47e88f5121a243c476890904fe0e7c2a2825507b615c61a9815c8ad700241df856d16b22ddc09082bd11ed07e600e899f03f2236447488dd11b6239c47088df10b609542a2828304120e7c1ed834f022a05720fcc3ab0ad607e44bf89a3132a268401283668ad70eac089887b10fe222443e809107b60d3c15e85451d0907e610683ab022615ac1ab81f9015227444c385d1133a1514141825502b915ae10683ab022626044cb89af137209541ed83530a8a23320fcc357000e1b741df856b0ae215bc2d9855500c207e44c48025137907e610683ab022615141418e93159207e40e38998933f26144e389a5139623944d88883133602a4089820d0dba09542b78e929263120c24382af0a4e13da435c93110d622e2498c009000a242a27fc93109fe2d6a498c12f02622e0243aceab1be50bd66168c4f02620bd230fcc2718ca072c62643d9855a14b201ec245133e00f41ec8a6914e62a044fa8a791456052443a830717650f6601e83d9137a26244d6899310ea06d40a48bb087b300f41ec861f1512283451a81b50292045c69c461f841221d430f8121174a2e7450781b5022e27e230fc9e1126228f408b80930c3d283e5d48b9d060e045c507499f807a267c52f8a671496288c530887502420c1c5d444658822119424145e78a8a09f42f38f2a955f151414184c115ce3a42253c227094e078254dc2890a692a161f889f2942f107c6464a0b85d21cf24f9c4511e11279626d89d787e213624d3c0ed013915f60ca857c87ff10941ff496d854e0aac12249599d761044212830092a30f0c16c4299840a0a6406f494985ea04bc616493d8326095415148ff85960cb2469c20d015202e2467c5211d460dd2423c28d0ca1207e1308cfe901f0ad447f4181854a0ab40c04807834238f40a04805843607fc15281e08fef0bf400d47ef97ca028218bc3171ded1fa615682af03c10b7604282dc8fc70fd417247db829234ea2bcc08f07be15e4074457d9d8600842be45118a8e09ec288410d81ae04323d7c20b024207ea3c8c3570b311d7e1ab8355112206c450547298c2600242168ee08e17011c7784623845205022eecf17008e0a142ee433b86963c5c311833a8dbb001c10683ad017502de5bd80b7181d1afe2378bcf08e51ad613382b08047008c0468aea891b2c6475f848c8d430dfc1af469784be38ea2c7c11107ca163c291467f874e0af4742462d887213d230dc2731ac1185625284f68bf309ec08145e5801e03122e9c4b70a69172625284f28b3301040c7805e87b30f642cc894707a625222ccc3d507b625421ecc3df07c60f6454d43a9875217222bbc22d018915d611684f28ac7130429a44f189e2158c47380b111b9158e05280a7134d13c64ae88cf01522562276c54b158d138626584f28923152c13e84fd040112361ac8f2c86cf02441b343b3814e02ea1b3c3570426158a1adc117068f17041a1c5a702c90c9e27982d987320d8a102c261051a0ac20ecc4911bc9016620d848d1c8a0812024c227044208b402c834700920fa41fb83f507de0d8c16c8327081613740ec86210d3202c435e41d986860d6c00286a70d8e076435e435b8d2a1a340ec86788687000c1578a8500de0d0c1ad812f0242322c3cc84c10f1d0d6e19f8c7d191e327c0e587ac864f000c20584dd055e1aa43e48621000a19ec0378343067e04bc64442d980b2088402483f508160fbc26e84f107d20d8c11683f7068e08ac11382d9002a006c17d8a8507060c9c35487cb0f921f1c310835d19bd0c9e20584dd0aee0484277877b0f321e3c31081d885b30b640aa83b311a62c9216cc6a90f3618842ba42d585aa0b6433440b783e2275a024c0b700920d1c02c8227045a0abc1538183064e1a9c3bd8121193a0294054870307e61eb2193c2f71a6a352c0f68c8885ef04ec0988e2f039637e209dc13b1b6902de02c822704421e6c05b8db51a6a04ee0e58d8c816f08b411086a90f8a089c02480b7068e0164115820705560abc153813b002a13c419381830efa185409882f71e2634f217bc2af054e060c20582f700ae0fe426e4327855e121a09dc049016e0d1c05ec35b00fa074a024c0b7068e01641158227044208b410382af084e13b41b385e5009210e400d807102aa1aa43cd87bd16360eb4043809d017a039c2b885f90b32045c0c9813a80931794116822106ce13b405b834700b208ac1138327009205562e98155166d01261578367045a))) (q (ReplayFast.packedGroup 6 0x2145ba422185660ad409a82ed0e921ccc3a18adf15c207240fc410d810a382a059c03d056e0acc1b382b907b20f540be82b505fa022c74f84f70fee028411080b3021a1eac399894916ed0f66252838287ab05f40d2803d056a0acc17e808b07a20ee41e684870362006410043d1835611a424443cd87720f3408b87ab057a1e921e6c76d057a1d921dcc749057a1d0a174c2b3056a0bb41778d4e821b0f340d2808b007a10241ec82e9077203941fc83f302190ee601e840907d60ee2174c2b9056e0ba41e883d487b3103420483b70a2a0ee61f3810d89ba04321dbc53b02190ba615c82b3056a0adc1dc82e9076d0f563d887e5036a1f321e6c03d034a0ad415982fd035e0c8617a8018835f0acc15a8b06834b00f415a82b305fa022c3d087d9035e1cfc24381ab034a06c43b087830032045c0a487db1a4e04cc59f42f58362121a0d7c1af026d02ce00d82b3056a2c6c17a88c901661aac0da86ae85eb0ae415987f105ea1cfa059c2b3056a2324005873b036a1cda011c01b0dda1fc435d88090f561d24345800b004500f601e808b84da129a01ec08b0092102c01e84f50c2a028c059832107e6346426e4321809213d430a832109ed0d9e233832a86a315140fc43478a8a043c0fc4321814602cc139840b090e120c15484670a4e2fe412280f701ca0f9c18fc1fd09b908ee3bd80cf850a1c2a059c2730a760fac1fc85411d9a0914243846701ca2fe407b403d811600f40598049081613d430a83f5099613341fc82e50906119c74e8ba70b8502ce024835b081e102c05984f50c2a0fd426584cd06be14ec1f583f90a820b942438f1f0c420ab40d281b1048a015c00a80e5019e0d44344823a807b022c1a3840b050e0c7c059828700920d6c20784d309ee185424b83ef07360fcc1f38eb90906258c4f984670a560b345d387f7007a121a047c08d011e1ea20b0c0b30642173201ec467022637541548189034a06c45fc824500ae3524067803d1aa2151427f873102ca1d1c3a0873d042605821a3ce9d01160a1c024835b1baa1a9c34f869b022e121c0d281b106ce134c1a34367802a1a6c20584dd09de2cf416a839b06010d6e0d78142868f102c143831f863e13721a1c4890a560ac218fce99090d0a1e02484f4845b2dec609408b81161192115ceb7073907ce1a4854503e5080610083bf05de0bac6ad42019686354c0998d2a8127045c58480931282024446540938126270a0fdcb17079a2c220fcc34f07b619fa0fbc02507b60d3c1b3860311d217a42a285c683ab151410041cf8226238c47288e111ce0af41688ade82fb06bc243408b81160436086848682bb08b427a41378456050a086c2af09e9022e20984df08ee12d426484cf084a13442438483031206ac0d281b1035e115c23389311c1a0f6424b84a5174e0b340fc808b026e05940868981132e26c44dc89a1136621f4104825507b615141cf81150ae1043609b815d130a271c4d289cb110604344cd415d857a2b8c572815c82cb262c141827f132505761ed834f03a904de43f8999137a268c4dd8983021b045412a863a8117125c0c481370116082c086817d0a8a0a0c0e789fb13ce2244503875f13ba0e9c08a812102ca05741e98a0907da0fa402a897114060b445f1415d8c1e05742db81c703ed073e141854507b6073c44789ff022a0d4c1cf8e90839f0f6c1a782bd039e075633f80871d39073e08a8acf0242222a0b0c34f074e0f6c0b0867e82fb082c50d89e11402283444a89eb073e09fc090834f057a0f6c08a816515a23a140b0c1cf02b904360868161151a28d40be8a5e82c3082c0b082bd03aa045c51188ab04fe048456881fa83ab0af41a78165159a2b2c09081f3004a22820b0c3db041622fc52c8a97146204541a98255022e0e7c13f8121158a0572086c20b0a8a0a0c08681d507b6058444c88a51176048412a8117073e34ac561815d0b820c741a1416187b6082c1d3834f057a0a1c44b812102ca2b3c0f9816102b90a1e12a811715b1075645b88a7113605f608b812102c904361418545041604540fd81d506ae00241438a1f0242059418f825b02c2093c0ab893500c229342af85a902fa00fc020810d12cd0c7e1ab83a7022a0a8c0ae856707a61e4452e83ed12cd0a1e08a82830a8a082c12a8e8083ab082c5288255022e3a4c73b81b703a907ee08a83db06a600940f981fb073e295c12a835a83f700941a981150806183c2aa85eb127a017418f8a1d007e0114182834514a507ce1ed83a703e5022e04588a31496278c5228a49148604542a283db069e00941cf81f3880617ac301408b83e627bc4f689f5111a0f6c1a78545022a022c33f41f38422095408b81fb03e6289c51282bd1aad07ee45a8a6f14e60d5c00480250c06158403041f38a8a0a1c0f988ad115e0e9c1ed834f057a2b620f9c2870a8a04547404137826e29fc4f88a71145222c4523854504aa045c0128287022a08441a34137841610c409b89e914c6296c5328a2111520d3c012828302420024030855f0b6602bc0fd41378862082c09b8a11142a28144ef889307421514141834f0242045400481650c76071c0fb85b70ace183c2cc83d512c20fb4509413784aa045c0b28121147a04dc44e41659a5634c41748d2c826f0a0c2a2820b022a002474985c103e6169c09b81650242) (q (ReplayFast.packedGroup 6 0x13e4782802308d606ac21d8439056205ac14e8291051e207c14689f3187a021c08681f987ce07e2086c087021a1c5c39287110e1a0e9c15e83cc821b04343c1873f10061efc260812101623282086c10f010e043441b885706a22052086c3a1021e021c00f8625069e1e1c37287430f860254016810d024202c400e8b24869f151c1a783e1056f171c327851c83f31c6c4068843105a1fd408781f8853b149c14bc451029507e62a381f882fb04541d0817c8047149c228846f095a0acc15b807b1df2089c1db8527095a11442378ef9044e01ec14e802303ba09042c9842704d2115c24b82a902d6007c018801506da14fc1f483ed0a1e207c1468e9d0802021c3128837109a210c349839f0819008e120807b0a4e11442378593095a109c77c822708ae125c21e85cb034e39ec00f803103ba005c1b6853f07d20a5c1f68e9d0a1e021c14680230802189441b884d0d260e9c206c3df0c85100636586f70daa1ba437886db0162177214ec409053a3a5c221429d85660ad417f42418a4e12b477c822700f609a422882b908de090415982b7076e0aa4148829d02d600cc06f424185660adc22885270a1e09041dbc16906590d0e00c8576857f082c09087288573114429381ab1ad20ac429f850e80f701ec15f820587da27ca03dc527095a114477c822700f6381c0a541dd87ce2a1203dcef90a4e12b411381dd040a0ae403d420588a2149c1a183eb0a1e0fa402b8051034608121a1c9f317820fd4130829100ae01440d182b085730ae415a839d07ce132c4f9407b83ba1024228852708e212b477c8227068612041b683c900f50d0e1db81eb89ba13d203dc1dd05720ad415b84510a4e11c42568ef9044e125c27c843909020d141b683eb0a1e09840ef8087068607ac64e807b1a0d07ae0f583eb0a1e081404282b7056a0d1448b8dc10f150db64f98bc10a7e3b6a0eece7f08a2149c2388315095a3be411381dd057e143c4f9836d1e0a10e421984811cde0fa414b82051ad20b841f683e7078a015c468840d08022f42206c40306fb0df47134403872207d43e444018802021465b44019dce3bfc0a78e391d490ff6310816105aa2ca40408b2087c7185c4348859008e217a1edc60d0c1602c405488c680ff01fc60d43cd87ba0de4751851c8773051c0ef4371810631d203ac07518250db615f89f31df2149c228850f04c211c41e4836c857f149c2568ef907d611442938471044e0afa0eec4510a4e11c42568ef9044e07744f982bf97820a44130837083bb114415f841103ba0e2c1af85271df20fac28782610792090c1f48e6d051a0a3c172805709ba0f1419083b91972020463b43b987263862190cdad06fa388a15fc4510a4e052c29384ad08a211c421981dd07160d7c190815d099227cc1e482be86430ee429384ad08a211c421983210552121a190cef904c2149c256845108e210cc11383cd064227ca1e6c3cd04850ee677c8527095a09841dc43d586920dde2a3858e83bb114429384ad1df2089c0ee837707d6143c1e8c26103bd0ee611381de86ef089c4f98bc10522098473482b08643132427a41dd88a2149c23884ad1df2089c0ee83b906420ff477c81dd010e39fc228852708e212b41138457092e13e41f583ed07ce0ddc5518977154a20ac28e84110c9a10cc32d84f5096a2a6a1bbc3c507ce0fb41e483e908020ff4113849709f20e9c1d583d10a3a194c32a86570bea15542bf837705760cb400f860107aa3ca46b088ef11ae24444368043032a01721eac6ef1286104431684391ca10f461138a9514322104489862d12b23ca4007800312ae15f446143219df207740438320879b036c04f432188a2149c23884ad1df2089c19083b993e614fc1b8c3b709020ac2190c4510a4e11c4256849709f20f241f583e70a1e0c84208843306db121c1548242864320ac42083210edd0d0e1a187f50ee2210c416825d07ba0e9c467434386860e841b682d11c310db6413881b06421da21a1c7f10ffe1d841cf832184ba0f74467429788a2149c14b83c907d6143c1308e6c852f089c4f982970a7607fa17ac4e5075e191405c415f9716057c5ee4099844a0262176c085192d0ba6076803484430884040807d18f1088665e807b1a1d07de293832e839f04bc09a8c36835f35b40e68d44834b069460e8ccb06da33820d2c1a518320dc466241a586de0dac60a417d86ae171a059c93b129e13044aa4093866e397a01ec03d01260f741ef894a812700f44a383e5153900f61ed83e107c6254a011c6e10c4a1ffa002c0b304ce00f415b82b306ce022c1e882b9056a0bf40be83d9126214b424b82f5003200e40498577014235240118005034a06bc2ad41a5834a1ccc33987370d3a1b3c10480071c4906be0598267126214b4275803d01160acc15c83d905ea0ad417e83d10a5e05f400c857701420adc1b380391a92008c00283a70126115c26684d305160d0c0c4863d034a1ccc3a1872b039e07dc33941a585660ad4100810d0ada2dda086c009001619aa049c01905660ae41ec85770072006415982b501423524011800507720f3415e83bf00121a12002c0a100321e843b0873f0d02024c00286b2816705f401e82b505660bf419080b3092e00f415b82b306ce0ae41ec83d502fa069404582b5035e043411082e9077d088615c82b30442) (ReplayFast.packedGroup 6 0x6ac02a84871df201ec1348527095a089c00481ab0562008c14e829113e611ac22b84330876142c0b581650e821d143a3873d0eaa007c0f940558252149c2568ef9044e01ec1348009057211ac02a840b1e620b8400c80370b3e0b54041822b00f6002423582c70a4e3c140e98b810166368c3de80a50d6102ce2b683be810704a400c83fd0b85015603d80090a4e12b40d5802308a2104400ec433090d0026293845102963be429384ad00f6002404381f88013002454283e70013149c2568ef9044e01ec134845108de07ac0118f0505420c24085800903ba10441a78435066a043422b849709f2081414b83eb078a07ec02a8ea7003a0cb400f816902ce09d404180cf05660ad2041c6250a8e02ca02ac07b0a4e1144237829703f6008c0f58f05095a0f141f581dd040a3be4113826905420c2408580090a8e10441a78435066a043422b849709f2020c0a3832d003e05a4312827500aa2e1c059c0b304820f7415a86550c9e0afc317861302fa21ca02ac4970c4a01542bb83db10d62f4415a82b307c6002c15f408380f6149c228846f052e07ec01181eb1e0a12b41e082a11df2089c134830902160814004834f066a043422b8497018e06641ed8c630106186214bc52708a211bc25681eb00463be4113807b03ba104421a89f306da14fc0b388ff05423be403d82691d1906666078abb1819042e0d4803100da0ac4085805680133be429384ad044e01ec184845103d63c1401181dd08220d3c21a82a1066a043422b8009151e29dc51b88c1056e2a7a004c1eb0a4e12b4011845103ba104421a82a11df201ec19a810d084e0a5c54c88c5155a2a9c52083a7069200240cc804505e615a402f42978a4e3be422884ad044e07ac782802303ba10441a78435101e11bc150807b066a04342138457060a0b2c14b4305917a230c459889f05a204846cf429783360ddc31985bd0c5217b41a58297147628fc517839f00120bca14bc34b008a0ce4318830506a10776293845108de12b40f580231e0a0a8477c807b066a04342138269044e115c24b81dd03be021c0a583090676014c1a78297104a1a443e98797008a0e560908be6867700c46d7429789f20cec32a862f052e1a1c2df8820852f13e419d86550c5e194c2b78395052e066c1bb42978dea20f4347883102220d3414b439584d2164c2cf8d6901ae06241bb86c1107a1c7c10b860686ef0d2c23f433b9c3e090434b882f03f61baa19ac4270a4e11442378269044e115c24b84370b9610440ef8e7b010e007c01880330a7e143c184833b0c4a1b4c33686e7066a1bd219dc82510961a443cb8335808a114a150c3e907ea27ca086c1dd03d6109c0118527095a114422b849709f2043421a84110e8a1d2c3a987470e9e0d2c14b824105421954317847e821b0cd4086427785a20cea0b2c10f022a21da086c1eb0886081408683770a4e11442378f051df212b4113834f0846109c03d8457092e13e41f583c90a1e164c184816504ee0cb400f8031187a01540438395138225744c789cd122e01f42ee4395872a189449484c1123d0e564ec84c1135104362938ef908a212b411381eb1e0a0d3c237807b1d4e051c634810c86ef07ac102852708a211bc7828ef9095a089c1a7807b13e62f04148836d02d206a41968ea7028e043606384f102190d3e101814a821b149c228846f00f612b477c822708ae13e41a7850f13e607ec184810d00aa2f42184c28d0611043624b810c86a3007c196434f9df2149c256822700f609a41a7853f05610d3e293807b066a1144237816711fd0cd677c807b04d211541e289f3178214fc121410d87c617841d2810c83d7149c77c84ad044e07ac27a410d821a0cd443e89b7136a0f947024335869e0cd41ab8376869f22041ea8886821b248c490886f124a249c1a4811502190cd64e489d307be381215fc939098225120fdc0db0b2507ae77c8527095a089c03d802308a207ec13482b10a7a143c4f983e71dba07aa159c39f0482193432d85830b6617ec29a82bf0566043c0588105021a0e543d7833514710ace2a3891d12fa0acc4ba42bf8a8e29e449f82b315050ade0ce82be856b09043128655129a24bc438891b12861554023818d06ae0172067c269044e0ac413a8497019e0ad44bb8aa3154229ec4a7810f0a8e1a5c0cd820b04be131a067c0cf04160adc29a8955147a2aac554825f0f5e16d408884ec856f197c330864f0b6a1ebc49685231475033e53f896f1452033c53a42b584d2089c1588275092e3a74043816b003e00c415a893b0c4a29f215ac0b1041621e448c897b12f206743084277856a271c4d2895b016209da15ac2b50a6a197c332864f0b0e09044e789a912be169405886f2856b27444ec89c513aa24a41cf854705670d2c2c742779396256c4c680cf137d07ee03d82a90a4e114429d850f13e60f2478541cf83f6073c13b4297873e043207dc0fb0716188405886a884830f7428e410d8a8e0f7415b40239df201ec1348527095a102415a82b30482008c17e8297021a0e2c0f582a91e1507ae11382b1103e0a440f5410d821a08161fc8204821b149c77c84ad00f604340fcc2271879043601185271df212b403d8241081209a424b82431cda0a444f9810d0b26027c0ee84dd02b9043604381f88047149c77c84ad044e01ec1348457092e))))) (q (q (q (ReplayFast.packedGroup 6 0x436207824d04aa1f843b7850702de00cc18840fd810e125c25284a9012e21043d686ef041209642d88b7880b3211425c883f097a0f2c1448545081e029465c8059094a14341e7837080b3323c1e58cb9194a31fc20d810f105600241d58cbb02b611243b78ec10c3a01640b785d70a9e0b9c19282d71be232cc1a483690ac903de2038be081d703dc0c2805b005603dc3c782cf01d6011c1a2881c81ef00ac02d803f01d7211414484f900e61f240558105019f161c31340c7844625aa041c02b00b6020c66080ab0106016c0678cc10f92031c68984611bea0e3c0be8de8818f016c0158083019e330406387c901f6032407e8bf301d61b6406687cb02ce37a41c783c11be903ae13280f704860a9c1468e4f0189031e3e480fb081e143c28a87bb02ce37a41c78df508c20d7c68980cb0db2025c5a6408381060d7c02d8404815f053c66d40ad816207b43f082351919020e015805b081e13e405780830a1e033c3ea87c91536198433286670cb6154c2c38dd70f7602b407d80990f3609341448545021e08d45bf803f01d6081c1148e891dbe05dc06340eb81321e6c06185c9012e1f4406f83a3042a33f40e584e2815b08cc6584083815e00ac02d84f900e61f240568082817707140e381d4810701cc3ea8a9b0cca161c1448ca11962020c08280c9007e05ec05d877c815f00ac087805b050203ac42280b119422b046588c8b03d2043408880c9026a1de40a9812b02ae01dc71482a30f72160c2b980af02f60412095ccb11916056c0a98ac109f2125c095885504ba131c28f4135996232841318f0b054e0aa4146816b0f3204840bd875517a6393c0a0412b991632c41338527048633ac154815b1c69044663d84611e8d0436658840f0a1e1fac0da823502221ee2075c4f90156020404140bb851a060412140af84c2026412182a7051a077c3c786a3010e181a015c05b09f21c6439380730e0a0a0c26085630cc215bc0b280af00561a6431083a5041a234c05d8ca11916021c09781c90df61c0c11183d08057016c39380eb0e2a0594057871909f201cc38282830ac6199c2608545081e02643818209025607b409a8c8d1a6e2b546d081cb038e059c0868edf0a1a27cc0c4815304ce00aa095c0730e0a082455f8ca11916071c76f8cb102ea054c09587010dfa1bec1148846826b1c640398705098207b41c78d37026a07240e580b706fe0432057c71900e61c1426080af198105f66c8840b05ca053c19e8dee82cb1c6427c872700b601cc38282830ac6199c26080eb0e2a1514207850f0e120594310869901321c0c1268209036a2b746c88dc51a9a3b7c0c4815302561bf437d8dd50c46003438f819d0cdd059e20583e905c9059638480730e0a330465881b5046a1c0c088cc7b0956078c04d80de81d71c9c38c805b06ca0d7c08880eb0e3a0d7403981358e321c142608df51b5a07b467141118e4e1c6402d840f09f2143c39181110092080c38282830982158c32f86610c9e15bc09a8497094225ac381413584061c14391839f06ca0434259826116f2077c3648087012a234c34c41118e460d9438c84ad0e42126c25b810d9c0236ec0398cf503da1c12075c36506be1c641cf87270a8a016c27c85070e1209f40868721096e174c32f86610cca39942f985530ade0ea438180eb0d3201cc3108a870432338c1b780b881d709b41b28f25044a021c04a81e10d92125c293811104a20f7c30780eb06f2007c18e82bb06621c3a086c7270e32016c08684c100e61c12086c08b0e06141c384836506be1c6402d80cf0e0a06d46608df50c420e3c34c8de9021705747578576819f01cc02dc05b0816135c02484dd081e07f414583e90a29016e20584d700921374207805b1c0e1452059c12f17cd016e20584d70166022c26e84b509f2141c0678275054a0aa4149805700b61c2439387130e061c0429a86630c5e042c37d818d0bce2b5c3528ab4821701240a1842708763c5c38f405b8092016c0a081430006109c21e843b02162a6c33086630cca176c3178587021a1e243f6882106aa39ca086c10d0f1e1e041d0834905e504360868f170fcd042e42288290f322004427804704ed016e087808b021621143f588290f721d543cc824d042206340238ab71e563b7c15185830bbe159c2fc81050192032c05386f90d8e2d3407b8577012e007c001883900b61a54007861b10020bc440b410b821e151454d86650cb6161c08580c7008e04345ef8be717e21e7439c81c70256071471440c78ef61cb4063819b03261e4c6ea8756821b011c2fc8bef046a2fc2085c7dd0f4e1d143c4818d1e55033e20584d700920c7a063c77f1e561cb2059c40b09ae012426e840f1c0e143a041c2890ab101ee22e845f109501e63c2872d0ef61d5c33b80790f2d01561d383a1105500f62a585491091008e1008023026a04bc6ca402381662dda00ec40f0aae0d12004c5271df212b4113807b04d200240d582b1053a0a444f983e900f600240d58527095a00740048ef900f606ac29384ad044e008c13482b1053a207c147808300aa0ee414889f308a211ac22b84970822077c0b58087090e007c0168f05007a0f9c06386df0dd61b9c37c86d90dde3cdc1a483a7155d031e0888625106a1ff4412881303e62152041c07b0a4e12b400481ab0872121a02ac07b0012) (q (ReplayFast.packedGroup 6 0x15d474e8497010e02b407e882b09660f7469085210dde195c0658bb8815b1c6403987c9014a1af43f081ed03e206d40568d090f5a348406f405b80e61f243f087191076039402d80cd019d01d603987c9010600ac3f08719001202e403a85031076039402d80cd81a63bb203ac4df00e61f243f08841019a1eb425781b5093a01d2066c8410e3201cc3e480a50d7a137c3f0809901aa20ac25680df0dde126c0658eed1a2102e626f808300561f8438c8009019e140c05c80cd01aa037c2bd86ee819b210426f80cd0f5902e603987c90fc21c640da87ad01aa037c37780cb0171035613581df1d520782067c0730f921f8438c883b01ca016c06980b998e607bc63d40838e3200ac3f0827b021e102c15382af0556081c024883f01061af406787ad0436088c3e4862109b61d2c08880b904a2093c12986ef0ede21040b5802d1baa005422080d4822306340c1878e81730ebc2a482a31dbe391c2b98647000602e406a8087084e078c24b84e6819f020c35e8049107e152415782a70e3200ac3f0827b049a033c039821d096a1d2c0c1878f031a3774213842b090e20f2067c1c301061af4024883f00561f84004840b0f92188426d81b500b6140c42080cd895e2352041c049107e00ac3f080090816087c11287c909b61eb40da805b0a062104257849d197e01d66c781f51c01016e3f08719107603940698d1318ea07d4680402b80121414420802b00b6033431086bd00ea0124112808280eb00ac00485051082016c06686210d7a125c4b587ad093a20fc29d857480b7033c015871900120a44284883b00b6141442083d709f2044441f804903fa1f2431082810d7a04ac3d68259041201d2095c2610b3e3b42088c0cf00561c6400482910a1220ec02d850510820f5c27c81110f921884140820f0d7a04ac03a824b04b2097c3d6859f0ddd01d62a3810f0a42193432c85831dbe040c0c4803f02ee01d2095c547021e089411487ad0e960964290864d0cb2160c76f8103031a064c01f878f1d061dba088c5051082151c148810f00e63a640fe821d096a207c0c18207043e1d2c3d6878f0d7a0964142818d0bee2a1a067c02b0e32002414885091076016c282884107ae13e464680cf022220fc09587c91d3207f410e881f040e087c3a587ad095e1af412c8d3f075e18fa095cc8d0816079c0f681f509b63712088cc8d009207f43e4862103da1af46868dc31d3a0384082cd21012e12ca067cc8d005600242828841019a1f240f681f50a763712066c0731d32133440f8083907e12743d6402b801214241b1802b19560214652405b8192033412182650ddd00ae004871900b61f240158cbc80b7141442080731d32133440f883f0f5a12bc24e8cee80570a040f38509107614141b1829109f200ac02d81e90106033c3d68cef0396021464240cf881625ac0f18049044a088c04384db107e1af43a58c8b02620bd2041c84107ae020c3d682610486032404285888107125c4208547021e070c12c84af0a42012432686590b063b7c082818902ea00fc03ac2b103021e3a02dc50906c60bb2015c50906c607bc1764009881e016c04180090056211403987c903de07c425c883f009201d43d6808b0a1e25ac254835f05d901d603981b70f9100ae02d80730012020c03a8c8d03de00ac02d840f021a03ac024811109e61724254850f0a1a1e6c0b3812b019e118435080c312d203ec35486d9011a3042095c38d0722329a088c35f0f8e033c1c6839106ba329c0b387ca819f32ac1c980fb0216372a03ac009010600ac02d8073021a03ac088812b098204d403a8497019e141c25287cb0f8e0e7c1ae83d302a617c41ba808701223a74354415389f217f404083bc819f01cc08680eb0256130409a81c300ea125c14482310092103c27c850d09661f4c0b380cf02a6030c49980fb0d521b645bc8ea10915054e24b86a104b2130425f828909f20594327815282cb01cc5bc851f0db2112404b80fb067e049c0824153851213e40a9413589820a24118810d01d60124247840f09f21e6c0e0896b011612a413085ad092e14343e987c703be390c0b38087026a054e32f8536826b0e7c1ee864f0be614741ba8c5f15b504ae039810d01d6012420787d503de07c409587b912d6022c254850d06be059c19f412b98fa012420781c30392072c05b8c9f0d420cfc27a810b02ce395c05083d90a190446041805b00e604340758009081e143c04581110faa1fac0da87b88223020c02d8073021a03ac207850f0116002426087bb03721e6a03ac04909e5016630f81af0392187a004c08300b6002402c838d072601cc65c810d08c203ac63a804909e61a8403a40598012020c015805b081e102c039805905ca0434075804902ce13cc085850d06c6149c19e80fb197632dc65280291971043625b84bb0fa903ae42984c10fa101660398cb500b20e4407d87d51bc612dc3e8857519f63a72004c0830056016c0048845081e01cc3e484b900b220fc0b3804909ea14342e48eaf011620ac06287ad0d7a028405280911835016665a81f51b110026015808300b603ac42282890a8a043c20784f900e61f2425c883f009213cc02c86bd018a030c07e80090f5a3b2c1e2850c8013002404384970386082425980a30a5204340eb85af0b8206240b6876f032a064c346800d0e95) (ReplayFast.packedGroup 6 0x342a0d5c5a10ea905de0a58dd504321bec01e801f0012115c0bb872d030a0fbc02841778e9e19c4020863082df09241f78232807b05bc01e846d0297002420783e716c100f6207803d1baa06ac6f5814a807b05bc10c8009081e13e423781f30d7e09c4117816b009e0aa40c481a707de0f9c1f88515048603240708177007a349475c823d882a08e602187130d0e01043c4403d802a00f408d817c82ef19c43a0835302ed05f6027813502fa08d60598bde82fb010c1f18713014a1f1201ec015007a092405e817c8223010c0888c0284671e9c08682f71ae902ce0598afe82ef1bec33887450e5a1d543a0874f0b42011c0bb8662845f09c46d742018cf2114c3d940399baa119c01c402782de2e445db802714da2eb2047c201011e1b5a0bec17d0e8908b604b80c084330fcc00442158e8a19040be407f80fe318a0fdc115022619a20b2c1ed02c9016602c8823093e077202cc91700b207741b781cb1855023e100808f0d4d04ce258822c801304cc004840f08160fdc1f683f9042a0b9418983630a1a08c414782670486035c08381fd09ba07ac07584f301161294293820f01463a7410081bb825a111c61c8c451796314c0f781268267002420580490266087c26d81bb07ee0fe4083845503f303ac0f5c37d1b6d076e16a867104721a6a099c13303770aac10c80088267076c00481330a4e08f2099c13308c2076c0248009081607ac10d84db03f20e0c1fb83f9064603ac0dd80ce83f307ac0f180090466027a0f5c235009200240fd822e83bb31b46fe81c91af504ce00483f90265070629384ae8267012411a840b088a006c0ed82af001204cc26b81eb0a4e01cc11780eb03c6041c69181f9038207720fccdd508ce0ba401281f8846b11840ed8049001208741118235026607ac0758527013a0e1c116c40b09b6090411686c30d4e1ae4354849f040230ea116c22d0fa21e6c3e3849f012231c2116c0a9194208b403b808f0dad090641f87c910561eb424f8f451875079e20582e5005603fc0548cd5191633040f3822c847b0fe409941db83b60aac004823503d6086211ac3f9001108ce1fc81ea844f1b0434f845b0d8908662628215881e0fb41fc851484033d1447886b8834700d43ac86d70e621ecc3db86790042116c0d141db83b6012400481fb88160fe40f4c4d700e5076e0f4804905560abc004840b09b608bc1fc813301d614c40ed8485049238c46ff8db71afa31bc20c8cf083d300241fb82ab055e05b40048223013a07ec100803b043a012420783ed07f20c4c099832b0a6212c416281e8841f1eb43cd820581fe00aa100c049043a088c157807100da004402583f903d3102c17184db01d607a20fdc21d00120fdc15582af02da00d420781fb065e0f1418941fb88160aac157816d006a012426d8009004a0fe407581f9977a01f45cd413385560a9c207850f0a1a037412140bd89fe02f469a81331ae907d61528ee8804f2e845db815b1785009601280270ec507ce2078f0083d7103c06c80d70a290436411842b104103ae08680eb107d07a66ff8d7d1c4231bc0f3c1c91e050776205843f09ae1d4434d8f3f021a2d24674410d821a211425c87c883af0a5477e41d383a6212421687fa83a710ac21787f883830b5405e417d8ea219c434d87410e9a0ebc0e04027804a009c3684025804a00840be40258cda009437141c38cf606d433e41c1822a371a0dec34510421f3c3f387b3036a245a0dcc74f0e6a1ce4398854b0b8906de5cc807d177505f6013868280f701ec0be41a397562e7c0978aec83370c1c3b940279e66009c33a41998cea001c34f418f835a31aa0c6c061033a063c3c9417d8eea11643bb41778aaa17bc317805d06720c6c6f34167825e12320b2cde9071e37d20b0cb7907ca3ad20a9c77d01621c02021c0430e0201143374043808e010c33b4135993a32240978b328257058434d411f809210ec1ad411197ce04c45ef40fb8e6a02c437d40d1996232840bd8bd281973d1c66040ab85d61cf2015c33f01f636841c78dac8013102c06882e30056002420783f50a760fac29f83631e3e02e402b80ab067e032c07dc3910726366a065c0fb064102ae00483f50a7e02e402b840f07d63c7c1b1853b08160344171802b015602bc0a78321071e3852055c00907d60d8c1fa840b01a20b8c055802b01fe1c1406587c481ff07bc0fa8512819700241fa853f0172015c20783eb1e3e0d8c20580d105c602ac015891703de1ef43be80cb05a2011c2018bf681a302ac0158009081e102c16d87e307ea14ec1f5853f1e3e02e402b80d10e0a1f143be804717ce032c07e840307262fda07ec14f17f9034606880b10e26245c0f681f11dea03ee1c78da081a30cfc29280ce81970fd406540cf823e336a066cce303de32e2065c7c50e0a14fc05c877d00ae011c5e840b9830606140d18050815b03ec31086988157002429d807281071c0405386a280eb2fc40bd8d8c80b701d4646402b8e320024041805b0a7a07f43e480ab005501d66e08bea805732f401587e100b6020c004853d03fa06f43e4405b80561f8403987c9037a13e40158075107e002402d8503015a1f84420825302ce1c646608ca5191e32d420e80d1076209ec27c8c75047a0f3c2dd8cb70b0e113c20b80fe815b1f84420825300e61f2438c80a50d7a))) (q (ReplayFast.packedGroup 6 0x242078043078a258a021c21900861c0401887570042002427c83ef07ce0fc43c489f30f320a247838793032e0d2c29b86630aaa18bc23e842700b2163422e878480b305140018059029600840fb801f00c219dc0d6802f02860a9c034415797be30140ad8bee808706840218182821b04347a1849b0f6904fe14682c0821b12847a140c78eb6045c3cd4069843204fc00440598296099c01e40218296043415782a7030600841558009018e046c0188219081e14c4034815708e6121c1f78057061e00f4037806d0486165c0b8803b01da0e2475c8415006601643c68715008e20620abc183043200241f7805700da00bc09fc3e71da200f2034c10d055614c415782a70306008410f821d0012031c08d80310432005409f846704920fbc0278239017a01a45ef8c0703961cc209fc219021a0abc1538183009e008410e821f002a0aac00483f1023613e41f7823907ce00f412180c9046a0852086c0211d32008408682b1051600f2086cdab0041031e004840f0fd2086c402881f03c21354136850e804300241f7802081031c0c3cd87a90d4e02940d2407f9a7a05ec69a405d82c605646e940218432008405c8043851a00f2010c0310432015c11080c9008601fc06387570e021e243be8677021e0a041a68195020616142c1855500ba0084369810d01021dec12a82091c522ae455981cb156104363be87010d462f7c05281591799031e021821902ad02061358f0e80ff00f410c80570442010c064823f00fe081c02480c701023c3c09f810c82af015c09fca4f00b5043610c805717be00c43ab87010efa04343ca86a30a9202946ac81571799031e10c805700862f7c03f80490086088410c80570062031c3ab87010efa04343ca855d04aa15241148d590d45031e75e805a8103086402b80310ef61c0c3cd87590f6a2f7c08782810316152468585850b0616ac714815702fd01fe02182210192086402b803112d635a40d681b100d201fc6038bdf03961e6c1ca873080ff1d5c380877d0ef61cb43c9810f0502082412a85cf0b06040a034cbd900b615743bd40438442086402b80310472028c021805b0e020a040a5803d04ce0434040806912d600cc104807e80d3086402b805b0e020a04103807e8087086405182390442015c0218231036a037c01981e30fd209ac78781e101da088c77180688087086405182390442015c01880430e021dfc140823f021a020403f8207041225ac01940818eae095404080c70065043601887570312064c0cb8d690e5a1e4c767813f090d02063ab823900ae096c12a86d30066078c3f48f0f00de03b4771407f84321c04087800909f207541f887988087086405182210062002427c827f008601fc37e818b021a1bec090820b191a2b4c69a815703aa0202086c03104321bf411c800909f206b46b48207009208a411187210d3200cc2a4811304aa38a432d817701030fc4393407f8432028c11c822100ae00c4023876700fe20840408d6900920434037804910460044006813f0fda1adc21480a519cd04362058745088204840868db0810308e40d687e90e8a00cc09081171a6901fe2058ecf0362121c6b48049027e11143a2800f02421dac35b40438e0e011c3ee403d8012103c1f38f1880671dec3d380470e0500c610c80090716103c01e8033035200c4016808107de0f9c1f8814b0a2a03846ea82711e72090c73681f3054e0a3473a805700de003c008809d00fe015c207830f07120e1c730859705b205bc0f580430146059e0f781f11939028e38287c5008e1df2040c03d006600b401881a9059202040b380a3031a3bec00d82ab044605b40cf809d03820e220cfc081031a006c0b38efb043a00f4019802d00620b24051800908160fbc1f88eb905c213641ce418d807a00cc0168031059202040b380a3043200246ef83e7029603846ea80750945028e004804909ea3bec1cc814b01860f6404580a282cf00f4019808100620b240168009081e102c0b38443087e00341f383f1029614540458f39013a149c1c4807f811e3ae403f416f922e016c3c441679baa052a040c0810012103c6a0828d05360f9c28a4081806606a4040806e822302f4069c745008e1bea040c21900120fbc02b407583a63cfa02dc07500b500ce00483ef0066109c0a582711baa0864028818504722f7c5f38bf1010207d40b689ab055e069c21081ff181207bc33d87cf02ce1cd2040c21900a2061411c814b1baa2fc45ef8033084e00f400f84570a4e11b46038037039602041008bd501da078a019c14b04e20864004840b0066069c0a1821d02da0a9c024852707de0144741823913ae0e2c021cc0317be2f9c6038bd105863022019c14b1baa00240698033054e07d429384f71cea0fbc10c800900a20614088816e8067052c138803d04320024207819f008600cc1f380e10619010e6a0814b1baa034c0ce803d043202f400a819f003e0024207803707ce145478580c901da3b1c05e8003008606342af858303561e2438980411a1506ae02781108087013c33b80430d0d06360c6834d06b22082021c67b0242010c5f3419f87e200220cec3ef001105de2d085350e4212e438240d3829609c46ea803d003e19c4069819f02ee05b2069c74f06b2067410c86fb09f21cb4020805d0abe196c2c181ab0a0a140c39c874d01a6) (q (ReplayFast.packedGroup 6 0x1f2400483e9007a1d2c02a83f7038a07943c78121193a07c46c64055803a0fbc01e874b07d2102c29984dd0f9200240928055038a0fdc0e081e50e3217943c7868d009e04840208be8824b20ec110800901c62f1c78e87ad04c6099c3b78841022e13ec6c1403d87d200741f7840b0a66137401e810101d601540098e6a8203012477940559076102c29984dd0f92002402a87e10a02380c6de81ed19ed01563e482830442032406b81a90e320494080403d84420fdc070401d807a07140a38dfb07ea0fbc20581f309ba0074114818f05c6088400480c307d20fdc44280e103ca348404b804f00aa05e40c3867b0f961c143be87c700820d745ff4187805613040b28cf082f300ac3ea87270f3203fc05880d080ab1fcc34687c9108a20ac3d6883b0ede1c641ab805504120f4c0ca8990828f007401e82290442030c1f483f71e3503363e385ff0db100f60f98147019a00f20a3c01d001234841f48bc7038903361fa83ef0816137400e82e3044215dc74e815d0aea00640438443092e1a840a3864b07d20fdc0e28f1b01c201b46f5809706820cb40668163005603fc3de87d50f8e1f041a3870482c71fcc422882b0e320d1c40540cd815e067403a8c8d175e056469b4075829e389a01ec3f507de102c26e801d01d600f4025c04b018900f62058445003a0884004840f00320fa41fb81c501c2070413280c3048a025c07682a9059612c40368deb0a5a0d04196848703b211cc03a8e2c803b0fd40e281d1007a012c06681ad0282221420583ef05c60ccc1108009081e13741f483f701c206a4132801d0bc60d046fd80f9015e03ac08f84f3028e0cb42398ecd03b233446768cdd030e335a00ec3ef07ee0fa411080e10816033401e82e31dca00bc00e40af815e3282066c04b007a002400b81c70281013600b804d02aa07540cf801702aa07ec0da824d019a06640a48c8d1b7e37142018ca4819b200431d87f2809b07ec3be87bd0d521eec33d87cf06ae084c13c824d1cc5012e0e081c4800f005c3cd879f0d4e19e40038154807f06a4678403d83e60fbc0b181f5009606a4026803f0036102c1718179007a074c442800b0056033407f8f4880171d2c35e800b0fe500f60d48b25007a13ba0bcc40b03c100f65928b27044203240aa87350efa1f24382821702f2392401e41f582c6006c1f781db03ea06a459941f5820e08820f0c3f509b9058e00d81e103b6102c1f782e3001207cc1fb81a916522cac5938b39164a2bbc20f823702c507ce0e881c483c3002403781c785520ab412281c584420fa41fb80e4836f08a40c78009081e11cc76684b31d3e109c09e82b104ea07640db81e11ac62e8c6aa87750eb219d40e381c5125507863e087a3177e2044341820904aa24aa0ecc40f08e601ec79141d58f021a8c003867683a72c54354415582aa0c0a05ac1d3191a00245868237194602d461f41d3991e2d4c05a8c3083a3381c0e0c00912d906be1148f348357015c14980b882c7124c0b141a98c4202b435e419f9c121f5c003867c833b1dbc3ad80b10dfd066e5e68ca7066e32a20cbc00919e608dc657408381061e3a0c9c23912c906360e78b171626282c588418b85a61f12048c7df01221e720c1c7850f1a0af43c0417f805601cc0a780ff0f9505de26b85d509b905d66d48bfe81d31604074402787f2009a030c1d1035d00a60148b8d00c22f5a0b9cca31936392c64a416f98aa31920b6cb95062e2e5a0b1c44d1c7d049e22681ef046e049a0b0c28d0d690006397872d0001057e114818e82a300d401b81510b71056e1fc83eb01c9055e5fa84c31b91053621c8004821f043c288414b85520a62094c2530921048e1a2816e82330eac2bc410d88960762069c3650219011e12f8160807b0e941d940318506158a013c3f309b900860e48bde80230b2c1954009804200c40048e7f004e0674023803f043200f40218bb504710026013819d008e00fc008802104320024207840b07ce258c1f8814b007a27cc1b3848300d23b3c021823880d33a9c17d84a50889009e0ce8047007e009c008802100620864004840f09f20f9c1f8896313e6061439687570e021e243c982390f32162c1a585a10cc618bc23d845d0f0a346c0708220808f00241f78027004200c410c800907ce0fc401e89f3008e017602b828d0171011e0c281570ead010e1468e868053057c0ac815b171d009e10c8173033a015c0138021006200242078bdf07ce0fc40a5803d12c627cc0148bfb180a2fbc0ad876703361d8a014c2310a2e00844f9821902e6015c01884f9062a0cac6f6844717be016c6028bef17ce01a45ff815b024612542314027807e00840188009081e009c0bd83ef07ce0fc44b189f31b4a02ec6d9839b072e07ac0148da8804f0044646807f02e60084018821900120fbc1f383f1007a27cc0698121025e028c5b180270dfa011c3b34027847200fc02e8027022e00cc033881e80230084018821900120e2c207840b09f204a4021817307de0f9c1f8803d00ae258c4f98231088e3c1c0348239035a01bc00882e1017637446e98dcd066e285c410876708ba35c205dc07f02f636cc6d28d9f02b60cdc3b34069888e016c5ef8c0517de2f9c55a815b02f205d40a687790b3a02ec08c405982e60162030c15902c62fb202ccbdf180a2fec1dd80268087) (ReplayFast.packedGroup 6 0x8e45ef806700d203f45f4406981ee07c45e840678eb62e440ac8bee801b102c26b80730019017e11083eb0522039201bc2a9054e0a94110840b006e0a2c07283e703d100de00e82210816279400683e701ca3c6c0b081df00ae004c00f805b02ce009600e80570f36028c010401f8f321e5425c877c8027008c00e81ea801b102c4f28023035203ac057400782120882002c22102120a9c00080c3000e008c00482a50a5a0aa4153801d0442102c04b837f1e7a037c070816105160012003c02300120a9429682a9054e0074110840b09623ae4792809502963cf406f80e1103e001614883e709b603ac1728321000702140914001811602b42528003000215dc05040018006000400480ab0a5e02b4252801d0442102c00283ed07e60424172824505fe038c166832901f1001604580ad094a02ac004852f000200140a68049003a088400382450562037c07c80b902d200b40d940078006001c011801d05520034058818504722f9c5ef81eb17e22f2c20e81ef01660472006c0030002053400480ab0a5e0074110806f00e200b479e40038002012400384f5011602b425280ab001214bc0028023029a088420580690006028400a8013001a0aa4012802d011e00da006c22100120914158800d01bd004e110800907da042412282b101c6003603380f88007012427a82f90006109c00280231d72115c00e82210012003c058800d07e63c840848245056206140de8189024611e40f586330c6a18bc10785670b36070c08a835900be06e4108813903de1644022877c801b02c4213802300920074004840f003e0cb401286bf0552048c11c824503fe06f424681c30cf1001e04580ad094a02ac004852f000200140118eb9029a012400e822107fe13a41808ba705fa0c542368329000e003c058818503660ac40848239126e302c5ff810d17f5001e00e82210012028400a80f91e7a01b415482451b090016024801d044200240808605087a050c1ff801305fa0aa45d380a10652091407c8d8480030024055852f015a129404580490442103c16580010046001c274800500ee050c0d38473001a0cb203bc0230596103c00f832d08e636bc1a1401f844200363248e9c800f000405684a51d720b2c205801d05c20024055852f092e022c024822102ba001c0068019088606c46ea84670562042400f80771e4e3cf40d580f9010e0e740b1802b0046366404980ff00e9024e063873480ef008c75c840b003a0b8411086491e2a06140918bc9009b0074019804d03921574622817b187101360048d6500fe35746bf8d6b012634f200fc04d044100360ae84270046115c024801d0442003408f813d01620ac408481850472048c012801f0c920084100404d8522056a010c02117950096207816b0cb9008e00e8221081e3c32003c5770003102c00e82e1001202ac29780ad094a022c02482210142009407c800100463ae4003802f005a047c0d8801b056201bc08481ab073a06a42e180390016079c0e9403988160074170815503162caa003c4270816007417080090a5e005c01c80b10886201c0a08e970552062412281ff0a860e74026800680470a1c000c08b015a129405080ab004a03e4165840b003a0b84004852f009208842748efb028a001401680b1030a01dc315816900020424088802281630074110810700a101de00e814508160b84110818503660ac408480bd0472008c396402d881e00bc0168472804b022c05684a501420b2c205801d05c20124110808f004a13a477d8145000a073c79e818d0e8a1a6c36687470e621cf43a781db06920eb41ef82570a9601ac00f8636804b022c05684a5011e02840558049044213d4012801b027a0ac4084803781c20f9c03981a918350096110801d011602b4252808f1e7a012427a80a105960024055852f081e00940a081ad023e3a5c154803508e6091419683c701c5009620584431d9e37542338037004a01da055c0ab044102b611080090a5a02ae13982671b0901de0ed8aea80ab1d6c3ae8763036a2e8a027c28b0489008e0ab80bd009e2bfc177873c80030b2c3c080010306008a01fc0d3007e1ea2027c0bd170238440558e1c80970aa41568244808300241308244807f034c7a1849d106500f60048e011c6608dc6ec401d83e60fbc20581e1007e00f400e83ef00120fd407583e907ee22140e2804903ca01041c98391015a054c062800f0216013c0ba8dca80830fd41f7803f01d6012427a888500aa00f409a8cdf1d5e0e34669403f80aa00f41f7803f110a0fa41fb81c519e2002411080e104ca091415480ad1d3a34840858d7d1e3604946f580c6807f0fbc1fb8885007e06a4065403f838a00241fb822107d203841328245055207040f2803f007a030c6908f1b012e12c46f5804102a601dc3bd404180aa00f41f78cf1024202c40ce8d37022e1c0a01fc03d003a0884004804b07d20fdc44281c5007e1f2c07081e50e0a070400780e70efa013c33d80cd00820d74600404b809600fa04fc2210012037406b8bc7013e04ca01fc3ef07ee00fa02ac01d07de015439a810107ea03ac67883f7038a06a40e08013018901561fb8054824b05940154055807a00741f7822100120fa41fa81c501c2099412282a900aa33c407584c102021d5202ac1a9035e03ea01ec3ef007a0fd4422403d87de)))) (q (q (ReplayFast.packedGroup 6 0x14e003803300a2012411080e5004e13d4083810901c610f409e8017056203c4036405180660074003804900aa18140a08e97034206b4029840b003a103c18982e10246088407280091d320fe41f9802703d60d8c0b387d50f961eec3e4818b00a214041c88e1a80ab088401980e5081e0074189800700920004004840b0212041c1fc83f3004e07f417280370c5a3b3c0ed81550faa1f2c3dd818b0a022df201bc01d030a048c0f581670d521f4c3ea87bb0e6a1f3c3be8113042e0644094403387da007401980b900ae001c1f38221009207f40d480df08160b94000802307d60f0c26e84f309ea02bc01b84b304d6077c76980551d4e01ac11c8bd080ab048c0008009081e0cb4798847501ea01440f78c9505be326a028c01d0f8a1df43dd875b0292066a01bc221000e01240fe840b09ba007405c82e500ae048c0d480df00060004004840f06ca12a410780371e2203bc1c0832d05623cc40c4847501ea01440f786a90fa61f5438287bb04260f8427e810e80a3002464b8173192100de01281ef016e072463e40338442001c1f380df003a102c17280490002103c15282a90066014402b826f05260a6c26e81a900460f0c27984f5015e00dc254820f00aa0e0407c802f00c611d4242805b044e01ec2d1880b0f8203fc05a405b9976021466e405580020884004840f070a3c44196847501ea121403d816d190e01540ac8cac806f008c0038049000200741108009081e12cc0ef8ed30aa23a9c196847501ea121403d816d19ae0c64663403387d60f9c00e840b05ca061415482a50442037c001800700920074207829f006e08e46b3806d01da00bc0ef830f0066048c0ee83c300e601342748136806f2fc414f8275044203240048bef181608dc38487eb0206161c3328e0f0a71000e0038049003a08842058497006e0034279802307fe018403489a7004e000c07283e707d6137474c81fd0526015c091806d0325000e24b800900b6001c024803709e6009c006822100d2027400e83ff0046036c0f280570005016e0038049006e125c2798027001a0884034809d01de269c030801d07fe008c004805b00fa03940f2824500ae0aa403b407d800e00dc24b804909e60184006806900b6009c11089a7003a0ffc011840b07ce0fac26e8e9903fa0a4c02b8077824601b40e5823917b5009e110840b004d01a604d896b000901864a8822080b7001c01b8497009213cc110800d013a016c2058061004f04240fe802680c31e7435380010f6e088400480e50e060f9c1f587ad0f72029c27e8ce480b70074110800901ae036c0f282d900ae00cc5ff4037806e125c00380490002088406480090fde3ae40f180690f6e1a9c3d483ab00ee319c61a8c43189a146428d823718c21e74030804f0dae074402d820d03da0462027c1e30442002406b8265009e0202030c1e30f6e1ea41ee822101920aec030837301d21b5a03bceb9092e078c00087b71e821ea424c8049003a0dac03b8519010a31446208c4718620c8c22682cd189613cc18a83b507fe153420f8c4880ef078c024800918b630fc165863909ee1cc4753812f163d01a60038049092e1fbc01b8d79185500de24b8007010e078c00680370d7202243d440618092103c16582cd199213dc21c8470806f001c24b8087001a3ae400081e3006e016c1b78061000e3ae402484f30d4e001c205806907ce0fac26e4069896a00743d380490442002403483f309c2039438187b903ca029411d40698f5a02a466f405b8f361f4c25087c6801b01240068327070d00de24b808703c6001c024801d0442102c08d81d103fa0b9415282950526037c072805701f2003401b835f00d2048c02d8e5d010606943c64069892e021c0f181cd0e061eb435380a7032d003611083c3070d001e006800700e6102c1f983f909ad001e00683ed000d007e3d6849d0079001e00680070442102c08483f913ca01040334007801a001c000840b095e0fe41f989e506c603ac0338387013d00360038001003a0884004840b001a038407281e50382099402b80d5048a12bc148828b09b2004c00e8057003e016c012806903de00cc09d807e806f024435640078442001c01b80d9001b0f9c1f5800c80e3002457a8ae915ee2bc45818af315fa0564098844d046e165201bc071044200dc1fc80e480e3088401b80e5081601c41f984d680e300dc033c07304420394207801d06260fcc075807d015d00de110800701da03bc00e80090816035c06d824503ca0aa4148828b00ae05ac26c806d04722f7c033806917e62fa40f68bd2800f0884004809d000a01045e3829102120f9c00640059b0a0882000c001000a0fe41f58006800301dc000807107e603ac00e840b05ca002426c8005006e028467b8cb11982335411b87e10fba0b443eb8023019d028603b800100e20fcc075840b09b2001401b807d80460fb41b18093029e01f46f74093803a102c1728009191a00ac6c88dbd046e1f82045ccd51b4207b46f4407780e2000420583f303d101c60048221000a00dc06f82730a5a3b34003800108160f9c1e184d7001a01cc0758d21096208b404b8d25070a091c00780b1002500de0048f3a800f088400480e101ca09cc122400580020074110840b054a0a9c1548005000e008c02f803702d600341f380e502c20a2c02b89e500da) (q (ReplayFast.packedGroup 5 0x21043fe87d310a20b4425d808a800700cc01b80070092002c01980150282050c21e8017003a05c40018221081e04fc00683e700da0c4c1f9812301c23c6c132802f1d1e077c2cb802502ce07ac03084e91a3a0774027400d8016001c0248033002a050c21e800d003a102c172803305160132006c033002a001c024800b0282005c036801d08160b9408f840f027e050c11880010442002412280410ca2099407984710076006c06e831306c6048c008800d09d2075c00981670376083c354808d0db1006e00e840b05ca088400480e103a20fac0d484dd19e233cc6578c9d197a2f440968126802b0024025400b802a006c205801d0066001c0248021040613d4221800b00863b3c0ed81550f8a19ec3be804515fd002e0198007009200841018023002a006c205801d05c20884004810700ae07941f383c3035200e4057800b040a074a010c033006e001c024802700c2008c00a801b006608c4001801d0442002401080431d9e076c11c8b0115f22c0c57a8af115e62bec27483b515fa01c4098815101b61d32010c0070092009c0308023002a006c01980010012103c205844309ee00841228041055a099413184b300de027401a8471065e3472010c015003600cc00e82a9051601bc05e812a802b00cc0018007009200740048015005a00dc01084e900c2009c0c2805104ca0914154806f0472301a028c007009200cc4b58003013a05bc006808e806f0074110810700b9008601b800700660124101801505fe13cc4fb839d005a10e40118001003a0024207804d048a010402a818104ca098c259809d006a11c447c8123034601e40ec80210176374a026c033003a0a44147828d00a20fea01bc01500660074110800908160b941ff83f307ce01cc0f280e100ae099412282a900de08e40be8bd10df61cd4052869a805b012400e84f507fe0c0200ac007004600cc0248001003a0884004840b002a00dc27a84f707fe018401382fd00a6015415282a905220a2c146806d0246137424383e701c23c6c137802d03be01346028bdf17de302c0108e5a80ab00241228041055a099413184b300da0b1401d4053800e012401b84f5004e00cc00e8052806f00cc00e822102e20bec01b810700a7015c03281be806f001c21c80230066000c024801d0442002401b824505520a44147828b051a01b409180511e36077c012816703d613a4030800d03ba0202028c02302460074110840b07ce0f0c4b284dd0352028c1bd81ea806f000420782ad04ca098c0368471122900ce003804900020074110840f081600cc18980e500a2042408383f907e6009c0fe82e509ea014c00d8439006d) (ReplayFast.packedGroup 4 0x102c10f800d030a01cc0e881fd1d32135c15282951d3a037c7888095012e008c03684b3047205dc7538014801b0034001400b801e000c205800b0aee004200ac0070002103c1968f3108ea00a402c87568017000c005822d018a0704002400b8006031400080030aee12b4039800f03820894114800b007e03ac5c48d81007a373c6dd400f800608841f983e701ca0704062800f003e0b2c00b822100060fcc1f380e503820384132859f0816005474780230032050c00d89e51c2e345478d8deb065a06da00fc00307ce0fcc11080e501c207042ff401b8816007400782e10455005e001800707ce0fcc11080e5038200540368f1b0185003e001822107e60f9c07281c101c2007400481e5000e17fc2f283610479001e00e82210012001c1f983e700ae07940724007800600741108007020e02c400785510442031406081c11e21001e0018001044200dc0038049000a041c07283eb002e15d40828e9c802f007402b840b1d161372003c0030816001c008c4db09ae003610f8eee800f00dc005807301d6001a005c15b0441001e0008007006e000c00587e1107e003404c84ad1056126c01e400d907e12bc00f400b844200dc00e840b05ca000c0118005020e02c4057826f1a4203940af83c301f604940638d6e800f007420582e5104a))) (q (ReplayFast.packedGroup 3 0x3c17280070442032400480dd07f2009c1b18f1d0246092c00b8575092e0064015801f0002006c27d83d7008e148436c864d0cb600c200dc01d0816003c17283630056008c00687cb02fe07bc0f68cda8003003400380010fa6006c3cb401f801a001c3ea8799003707bc0f680d08033003c0008221019221043778845107613ec02340178046003400e800f000e07e2008c00b000602fc0008221012a03bc04b84b30022035c1fc802707da15d4033401180220056110800900be0fac74d4011800212cc007835f00460034001801d0442102c26e83fb0aea036c075807501250036005800f000e000c000801d0442) (q (ReplayFast.packedGroup 2 0x16007840b001a000c0008e9d09b6001c07580128003001c0c2800d003a102c00782e5000e0884008800101c20fac1e184dd000a00ac40e878f0c121c62002c00d001e102c0088221000203841f584dd003a0f0c01182e5000e048c0f5896503de028a000c00b000600440028023017e021c006801d0816) (ReplayFast.packedGroup 0 0x82dd10ea00061858003000200141fc8eeb0029))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22563 : (runProg 6 (evenMask 217) (s22563,get4 s22563 0) p22563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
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
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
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
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h55 h66 h67 h69 h75 h82 h83 h85 h89 h111 h114 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u111 Z2472 111) 112)
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22563 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z4586,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z5472,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨(R u48 Z2465 48),Z7156,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3739,(R Z7730 u89 89),Z3739,Z3739⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4791,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1578 32),Z5701,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2879,(R (R Z7311 u75 75) u82 82),Z2879,Z2879⟩,Z4012⟩,⟨⟨(R Z747 u47 47),Z4992,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6745,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z3121,(R (R Z7412 u83 83) u89 89),Z3121,Z3121⟩,Z4198⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5317,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2182,(R (R Z6870 u55 55) u119 119),Z2182,Z2182⟩,⟨Z3458,(R Z7564 u82 82),Z3458,Z3458⟩,Z4382⟩⟩,⟨⟨⟨Z261,Z4634,Z261,Z261⟩,⟨(R u96 Z1446 96),Z5514,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u113 Z2603 113),(R Z7187 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3799,(R (R Z7792 u55 55) u119 119),Z3799,Z3799⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4825,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1639 32),Z5839,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2965,(R (R Z7330 u75 75) u83 83),Z2965,Z2965⟩,Z4064⟩,⟨⟨Z941,Z5078,Z941,Z941⟩,⟨Z1950,(R Z6764 u75 75),Z1950,Z1950⟩,⟨Z3181,Z7460,Z3181,Z3181⟩,Z4242⟩,⟨⟨(R u96 Z1232 96),Z5353,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2247 48),(R (R (R Z6955 u55 55) u82 82) u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3521,(R Z7603 u83 83),Z3521,Z3521⟩,Z4432⟩⟩,⟨⟨⟨Z308,Z4686,Z308,Z308⟩,⟨Z1508,Z5582,Z1508,Z1508⟩,⟨(R Z2676 u114 114),(R (R Z7227 u85 85) u89 89),(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3860⟩,⟨⟨(R (R (R Z613 u75 75) u80 80) u108 108),Z4881,(R (R (R Z613 u75 75) u80 80) u108 108),(R (R (R Z613 u75 75) u80 80) u108 108)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6287 u75 75),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z3018,(R (R Z7351 u75 75) u89 89),Z3018,Z3018⟩,Z4106⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z5150,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u111 Z2018 111),(R (R Z6795 u82 82) u89 89),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u111 Z3256 111),(R (R Z7511 u82 82) u85 85),(R u111 Z3256 111),(R u111 Z3256 111)⟩,Z4278⟩,⟨⟨(R Z1276 u17 17),Z5391,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u111 Z2333 111),(R (R Z7018 u55 55) u119 119),(R u111 Z2333 111),(R u111 Z2333 111)⟩,⟨Z3615,(R (R (R (R Z7639 u55 55) u85 85) u89 89) u119 119),Z3615,Z3615⟩,Z4478⟩⟩,⟨⟨⟨Z379,Z4738,Z379,Z379⟩,⟨(R u96 Z1546 96),Z5631,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2757 u50 50),Z7273,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3883⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4943,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R Z1814 u67 67),Z6535,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z3054,(R Z7380 u75 75),Z3054,Z3054⟩,Z4152⟩,⟨⟨Z1112,Z5215,Z1112,Z1112⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6817 u83 83),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3393,(R Z7539 u82 82),Z3393,Z3393⟩,Z4332⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z5430,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2362 48),(R (R Z7096 u83 83) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3661,(R Z7697 u89 89),Z3661,Z3661⟩,Z4530⟩⟩⟩,⟨⟨⟨⟨Z160,Z4596,Z160,Z160⟩,⟨(R u32 Z1414 32),Z5476,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u113 Z2513 113),(R (R Z7168 u55 55) u119 119),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3759,Z7747,Z3759,Z3759⟩⟩,⟨⟨(R u9 Z462 9),Z4798,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨(R u32 Z1582 32),Z5724,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R (R (R Z7316 u55 55) u75 75) u82 82) u119 119),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩,Z4022⟩,⟨⟨(R u111 Z766 111),Z5012,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6750 u82 82),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z3147,(R Z7421 u83 83),Z3147,Z3147⟩,Z4212⟩,⟨⟨Z1201,Z5326,Z1201,Z1201⟩,⟨(R (R Z2188 u108 108) u110 110),Z6881,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3467,(R (R Z7579 u83 83) u89 89),Z3467,Z3467⟩,Z4390⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4646,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1456 96),Z5525,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2645,(R Z7209 u82 82),Z2645,Z2645⟩,⟨Z3826,Z7818,Z3826,Z3826⟩⟩,⟨⟨Z522,Z4831,Z522,Z522⟩,⟨(R u96 Z1645 96),Z5849,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2988,(R (R Z7335 u75 75) u85 85),Z2988,Z2988⟩,Z4074⟩,⟨⟨Z989,Z5087,Z989,Z989⟩,⟨Z1969,(R (R Z6768 u75 75) u89 89),Z1969,Z1969⟩,⟨Z3191,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3191,Z3191⟩,Z4254⟩,⟨⟨(R u96 Z1241 96),Z5361,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2254 48),(R Z6963 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3536,(R (R (R Z7614 u55 55) u83 83) u119 119),Z3536,Z3536⟩,Z4442⟩⟩,⟨⟨⟨Z334,Z4710,Z334,Z334⟩,⟨(R (R Z1518 u85 85) u89 89),Z5592,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u49 Z2688 49),(R Z7239 u89 89),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3866⟩,⟨⟨Z618,Z4909,Z618,Z618⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z6359 u82 82) u89 89),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z3030,(R (R (R Z7358 u55 55) u75 75) u119 119),Z3030,Z3030⟩,Z4122⟩,⟨⟨Z1044,Z5160,Z1044,Z1044⟩,⟨(R u48 Z2035 48),(R Z6800 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7517 u82 82) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4288⟩,⟨⟨Z1315,Z5401,Z1315,Z1315⟩,⟨(R u111 Z2337 111),(R Z7037 u75 75),(R u111 Z2337 111),(R u111 Z2337 111)⟩,⟨Z3619,(R (R (R Z7648 u55 55) u85 85) u119 119),Z3619,Z3619⟩,Z4490⟩⟩,⟨⟨⟨(R Z400 u80 80),Z4743,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u96 Z1556 96),Z5662,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2775,(R (R Z7279 u55 55) u119 119),Z2775,Z2775⟩,Z3974⟩,⟨⟨Z694,Z4951,Z694,Z694⟩,⟨Z1821,Z6713,Z1821,Z1821⟩,⟨Z3080,(R Z7386 u75 75),Z3080,Z3080⟩,Z4160⟩,⟨⟨Z1141,Z5241,Z1141,Z1141⟩,⟨Z2141,(R Z6830 u89 89),Z2141,Z2141⟩,⟨Z3399,(R Z7546 u82 82),Z3399,Z3399⟩,Z4340⟩,⟨⟨Z1362,Z5436,Z1362,Z1362⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z7105 u83 83),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3672,(R Z7703 u89 89),Z3672,Z3672⟩,Z4546⟩⟩⟩,⟨⟨⟨⟨Z186,Z4606,Z186,Z186⟩,⟨(R u32 Z1424 32),Z5488,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u121 121),(R (R Z7176 u75 75) u85 85),(R (R (R u113 Z2521 113) u114 114) u121 121),(R (R (R u113 Z2521 113) u114 114) u121 121)⟩,⟨Z3763,(R (R Z7755 u55 55) u119 119),Z3763,Z3763⟩⟩,⟨⟨Z475,Z4804,Z475,Z475⟩,⟨(R u96 Z1602 96),Z5768,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u49 Z2910 49),(R (R Z7322 u75 75) u83 83),(R u49 Z2910 49),(R u49 Z2910 49)⟩,Z4042⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5030,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1922 u69 69),Z6754,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z3154 u121 121),(R Z7441 u89 89),(R Z3154 u121 121),(R Z3154 u121 121)⟩,Z4220⟩,⟨⟨(R u32 Z1210 32),Z5338,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2205,(R (R Z6897 u55 55) u119 119),Z2205,Z2205⟩,⟨Z3498,(R (R Z7586 u83 83) u89 89),Z3498,Z3498⟩,Z4402⟩⟩,⟨⟨⟨Z289,Z4658,Z289,Z289⟩,⟨Z1466,Z5550,Z1466,Z1466⟩,⟨(R Z2649 u50 50),(R (R Z7216 u83 83) u89 89),(R Z2649 u50 50),(R Z2649 u50 50)⟩,⟨Z3830,(R (R Z7838 u55 55) u119 119),Z3830,Z3830⟩⟩,⟨⟨Z531,Z4842,Z531,Z531⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z6115 u82 82),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7341 u75 75) u85 85),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z4082⟩,⟨⟨Z993,Z5114,Z993,Z993⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6773 u75 75),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z7495 u82 82) u83 83),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩,Z4262⟩,⟨⟨(R u96 Z1247 96),Z5375,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2295,(R (R Z6971 u85 85) u89 89),Z2295,Z2295⟩,⟨Z3566,(R (R (R Z7619 u55 55) u83 83) u119 119),Z3566,Z3566⟩,Z4452⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4722,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1522 32),Z5608,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2712 113),(R Z7243 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3875⟩,⟨⟨(R u9 Z630 9),Z4923,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1770,(R Z6411 u83 83),Z1770,Z1770⟩,⟨Z3034,(R Z7365 u75 75),Z3034,Z3034⟩,Z4130⟩,⟨⟨Z1095,Z5173,Z1095,Z1095⟩,⟨(R u48 Z2044 48),(R Z6805 u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3331,(R Z7524 u82 82),Z3331,Z3331⟩,Z4302⟩,⟨⟨Z1327,Z5407,Z1327,Z1327⟩,⟨(R Z2346 u110 110),(R (R (R Z7064 u55 55) u75 75) u119 119),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3639,(R (R (R Z7663 u55 55) u85 85) u119 119),Z3639,Z3639⟩,Z4502⟩⟩,⟨⟨⟨(R (R Z405 u80 80) u104 104),Z4762,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1560 96),Z5673,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2782 u114 114),Z7290,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3986⟩,⟨⟨Z705,Z4962,Z705,Z705⟩,⟨Z1840,(R Z6734 u82 82),Z1840,Z1840⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R (R Z7393 u55 55) u75 75) u119 119),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩,Z4168⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5271,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2156,(R Z6836 u89 89),Z2156,Z2156⟩,⟨Z3436,(R Z7551 u82 82),Z3436,Z3436⟩,Z4348⟩,⟨⟨Z1376,Z5447,Z1376,Z1376⟩,⟨(R u112 (R u111 Z2433 111) 112),(R (R (R Z7124 u55 55) u89 89) u119 119),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3707,(R Z7712 u89 89),Z3707,Z3707⟩,Z4564⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4622,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1432 32),Z5497,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u49 Z2579 49),(R Z7181 u75 75),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3769,(R (R Z7778 u55 55) u119 119),Z3769,Z3769⟩⟩,⟨⟨Z501,Z4816,Z501,Z501⟩,⟨(R u96 Z1606 96),Z5784,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2952,(R (R Z7326 u75 75) u83 83),Z2952,Z2952⟩,Z4054⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5066,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1931,(R (R Z6760 u55 55) u119 119),Z1931,Z1931⟩,⟨Z3163,Z7446,Z3163,Z3163⟩,Z4230⟩,⟨⟨(R u32 Z1218 32),Z5343,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u111 Z2227 111),(R Z6927 u75 75),(R u111 Z2227 111),(R u111 Z2227 111)⟩,⟨Z3512,(R Z7594 u83 83),Z3512,Z3512⟩,Z4418⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4670,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1485,Z5565,Z1485,Z1485⟩,⟨Z2671,(R (R (R Z7223 u55 55) u83 83) u119 119),Z2671,Z2671⟩,Z3852⟩,⟨⟨Z588,Z4861,Z588,Z588⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6159,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z3006,(R (R Z7346 u75 75) u89 89),Z3006,Z3006⟩,Z4094⟩,⟨⟨Z1014,Z5128,Z1014,Z1014⟩,⟨(R (R Z2001 u47 47) u55 55),(R Z6778 u75 75),(R (R Z2001 u47 47) u55 55),(R (R Z2001 u47 47) u55 55)⟩,⟨(R (R Z3236 u47 47) u55 55),(R (R (R Z7501 u82 82) u85 85) u89 89),(R (R Z3236 u47 47) u55 55),(R (R Z3236 u47 47) u55 55)⟩,Z4270⟩,⟨⟨(R u9 Z1260 9),Z5381,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2314,(R Z6981 u85 85),Z2314,Z2314⟩,⟨Z3589,(R (R (R Z7629 u55 55) u83 83) u119 119),Z3589,Z3589⟩,Z4466⟩⟩,⟨⟨⟨Z353,Z4734,Z353,Z353⟩,⟨(R u32 Z1532 32),Z5616,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2748,Z7255,Z2748,Z2748⟩,Z3879⟩,⟨⟨Z648,Z4937,Z648,Z648⟩,⟨Z1796,(R Z6509 u89 89),Z1796,Z1796⟩,⟨(R Z3047 u121 121),(R Z7374 u75 75),(R Z3047 u121 121),(R Z3047 u121 121)⟩,Z4142⟩,⟨⟨Z1101,Z5196,Z1101,Z1101⟩,⟨(R u48 Z2050 48),(R Z6812 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3339,(R Z7528 u82 82),Z3339,Z3339⟩,Z4318⟩,⟨⟨Z1333,Z5417,Z1333,Z1333⟩,⟨(R u48 Z2352 48),(R (R Z7084 u82 82) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3649,(R Z7685 u85 85),Z3649,Z3649⟩,Z4516⟩⟩,⟨⟨⟨(R u9 (R u1 Z415 1) 9),Z4777,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1574 32),Z5686,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2862 u55 55),(R (R (R Z7303 u55 55) u75 75) u119 119),(R Z2862 u55 55),(R Z2862 u55 55)⟩,Z3998⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4971,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1854,Z6740,Z1854,Z1854⟩,⟨Z3105,(R Z7403 u82 82),Z3105,Z3105⟩,Z4186⟩,⟨⟨Z1159,Z5294,Z1159,Z1159⟩,⟨Z2162,(R (R Z6844 u55 55) u119 119),Z2162,Z2162⟩,⟨Z3452,(R Z7560 u82 82),Z3452,Z3452⟩,Z4366⟩,⟨⟨Z1383,Z5459,Z1383,Z1383⟩,⟨(R u112 (R u111 Z2437 111) 112),Z7139,(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3715,(R (R (R Z7719 u55 55) u89 89) u119 119),Z3715,Z3715⟩,Z4574⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4588,Z141,Z141⟩,⟨(R (R Z1411 u75 75) u83 83),Z5473,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R u48 (R Z2471 u47 47) 48),(R (R Z7159 u55 55) u119 119),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,⟨Z3741,(R Z7732 u89 89),Z3741,Z3741⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4792,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1579 32),Z5704,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R (R Z2887 u104 104) u119 119) u128 128),(R (R Z7312 u75 75) u82 82),(R (R (R Z2887 u104 104) u119 119) u128 128),(R (R (R Z2887 u104 104) u119 119) u128 128)⟩,Z4014⟩,⟨⟨(R Z748 u47 47),Z4993,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6747,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z3134,(R Z7415 u83 83),Z3134,Z3134⟩,Z4202⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5318,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6872,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3460,(R Z7566 u82 82),Z3460,Z3460⟩,Z4384⟩⟩,⟨⟨⟨Z262,Z4638,Z262,Z262⟩,⟨(R u96 Z1450 96),Z5520,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u113 Z2604 113),(R (R Z7202 u82 82) u83 83),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3810,Z7801,Z3810,Z3810⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4826,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1642 32),Z5841,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2967 u50 50),(R (R Z7331 u75 75) u83 83),(R Z2967 u50 50),(R Z2967 u50 50)⟩,Z4066⟩,⟨⟨Z943,Z5080,Z943,Z943⟩,⟨Z1956,(R (R Z6765 u75 75) u82 82),Z1956,Z1956⟩,⟨Z3182,(R (R Z7470 u55 55) u119 119),Z3182,Z3182⟩,Z4246⟩,⟨⟨(R u96 Z1235 96),Z5354,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2248 48),(R Z6958 u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3524,(R Z7605 u83 83),Z3524,Z3524⟩,Z4434⟩⟩,⟨⟨⟨Z309,Z4688,Z309,Z309⟩,⟨(R (R Z1513 u85 85) u89 89),Z5588,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R Z2677 u114 114),(R Z7231 u85 85),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3861⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u108 108),Z4892,(R (R (R Z614 u75 75) u80 80) u108 108),(R (R (R Z614 u75 75) u80 80) u108 108)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6349 u82 82) u83 83),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z3020,(R Z7353 u75 75),Z3020,Z3020⟩,Z4110⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5151,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R u111 Z2021 111),(R Z6796 u82 82),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R (R Z3259 u119 119) u128 128),(R (R Z7513 u82 82) u89 89),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩,Z4280⟩,⟨⟨Z1307,Z5395,Z1307,Z1307⟩,⟨(R u111 Z2334 111),(R (R Z7027 u55 55) u119 119),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3616,(R (R Z7640 u85 85) u89 89),Z3616,Z3616⟩,Z4480⟩⟩,⟨⟨⟨Z380,Z4739,Z380,Z380⟩,⟨(R u96 Z1547 96),Z5632,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2759 u50 50),(R (R Z7274 u55 55) u119 119),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3884⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4944,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R Z1815 u67 67),(R (R Z6553 u55 55) u119 119),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z3075,(R Z7381 u75 75),Z3075,Z3075⟩,Z4154⟩,⟨⟨Z1114,Z5235,Z1114,Z1114⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R (R Z6825 u55 55) u85 85) u119 119),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3394,(R Z7541 u82 82),Z3394,Z3394⟩,Z4334⟩,⟨⟨(R (R Z1357 u82 82) u89 89),Z5431,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u48 Z2363 48),(R Z7098 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3663,(R Z7698 u89 89),Z3663,Z3663⟩,Z4534⟩⟩⟩,⟨⟨⟨⟨Z161,Z4598,Z161,Z161⟩,⟨(R u32 Z1418 32),Z5477,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u113 Z2514 113),(R (R Z7169 u55 55) u119 119),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3760,Z7748,Z3760,Z3760⟩⟩,⟨⟨(R u9 Z469 9),Z4799,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1599 96),Z5754,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u49 Z2895 49),(R (R Z7318 u75 75) u82 82),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4024⟩,⟨⟨(R u111 Z770 111),Z5014,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6751 u83 83),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z3151,(R Z7422 u83 83),Z3151,Z3151⟩,Z4214⟩,⟨⟨(R u32 Z1203 32),Z5328,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2189,(R Z6887 u82 82),Z2189,Z2189⟩,⟨Z3488,(R (R Z7582 u83 83) u89 89),Z3488,Z3488⟩,Z4392⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4650,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1457 96),Z5531,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2646,(R (R (R Z7211 u55 55) u82 82) u119 119),Z2646,Z2646⟩,⟨Z3827,(R (R Z7828 u55 55) u119 119),Z3827,Z3827⟩⟩,⟨⟨(R u9 Z524 9),Z4837,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1648 96),Z5852,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2991,(R (R Z7336 u75 75) u85 85),Z2991,Z2991⟩,Z4076⟩,⟨⟨Z990,Z5101,Z990,Z990⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6770 u75 75),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3202,(R (R Z7491 u82 82) u83 83),Z3202,Z3202⟩,Z4256⟩,⟨⟨(R u96 Z1242 96),Z5362,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2255 48),(R Z6966 u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3540,(R Z7615 u83 83),Z3540,Z3540⟩,Z4444⟩⟩,⟨⟨⟨Z335,Z4714,Z335,Z335⟩,⟨Z1519,Z5597,Z1519,Z1519⟩,⟨(R u49 Z2698 49),(R Z7240 u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3868⟩,⟨⟨Z621,Z4911,Z621,Z621⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z6361 u82 82),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨Z3031,(R Z7359 u75 75),Z3031,Z3031⟩,Z4124⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5163,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u48 Z2038 48),(R (R (R Z6802 u55 55) u82 82) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R (R Z7518 u55 55) u82 82) u89 89) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4290⟩,⟨⟨Z1316,Z5402,Z1316,Z1316⟩,⟨Z2338,(R (R Z7049 u55 55) u119 119),Z2338,Z2338⟩,⟨Z3620,(R Z7653 u85 85),Z3620,Z3620⟩,Z4494⟩⟩,⟨⟨⟨(R (R Z401 u80 80) u104 104),Z4744,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u96 Z1557 96),Z5665,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2776,Z7280,Z2776,Z2776⟩,Z3976⟩,⟨⟨Z697,Z4954,Z697,Z697⟩,⟨Z1822,Z6714,Z1822,Z1822⟩,⟨Z3082,(R Z7390 u75 75),Z3082,Z3082⟩,Z4162⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5242,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2144,(R Z6832 u89 89),Z2144,Z2144⟩,⟨Z3432,(R (R (R Z7548 u55 55) u82 82) u119 119),Z3432,Z3432⟩,Z4342⟩,⟨⟨Z1369,Z5442,Z1369,Z1369⟩,⟨(R u112 (R u111 Z2430 111) 112),(R (R Z7107 u85 85) u89 89),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,⟨Z3675,(R Z7707 u89 89),Z3675,Z3675⟩,Z4550⟩⟩⟩,⟨⟨⟨⟨Z187,Z4614,Z187,Z187⟩,⟨(R u32 Z1425 32),Z5489,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2575,(R (R Z7177 u75 75) u89 89),Z2575,Z2575⟩,⟨Z3764,Z7769,Z3764,Z3764⟩⟩,⟨⟨Z478,Z4806,Z478,Z478⟩,⟨(R u96 Z1603 96),Z5773,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u49 Z2911 49),(R (R Z7323 u75 75) u83 83),(R u49 Z2911 49),(R u49 Z2911 49)⟩,Z4044⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5045,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1923 u69 69),Z6755,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z3156 u121 121),(R Z7442 u89 89),(R Z3156 u121 121),(R Z3156 u121 121)⟩,Z4222⟩,⟨⟨(R u32 Z1212 32),Z5339,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2209,(R Z6903 u82 82),Z2209,Z2209⟩,⟨Z3500,(R Z7590 u83 83),Z3500,Z3500⟩,Z4406⟩⟩,⟨⟨⟨Z293,Z4662,Z293,Z293⟩,⟨Z1477,Z5552,Z1477,Z1477⟩,⟨Z2659,(R Z7217 u83 83),Z2659,Z2659⟩,⟨Z3831,Z7852,Z3831,Z3831⟩⟩,⟨⟨Z565,Z4847,Z565,Z565⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6127 u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7343 u75 75) u89 89),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z4084⟩,⟨⟨Z999,Z5116,Z999,Z999⟩,⟨Z1977,(R (R (R Z6775 u55 55) u75 75) u119 119),Z1977,Z1977⟩,⟨Z3211,(R (R Z7496 u82 82) u83 83),Z3211,Z3211⟩,Z4264⟩,⟨⟨Z1250,Z5376,Z1250,Z1250⟩,⟨Z2304,(R Z6974 u85 85),Z2304,Z2304⟩,⟨Z3572,(R (R (R Z7623 u55 55) u83 83) u119 119),Z3572,Z3572⟩,Z4454⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4726,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1523 32),Z5609,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u113 Z2713 113),(R (R (R Z7244 u55 55) u89 89) u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3876⟩,⟨⟨Z634,Z4924,Z634,Z634⟩,⟨(R (R Z1788 u3 3) u33 33),(R (R (R Z6433 u55 55) u83 83) u119 119),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨Z3035,(R (R (R Z7366 u55 55) u75 75) u119 119),Z3035,Z3035⟩,Z4134⟩,⟨⟨Z1096,Z5176,Z1096,Z1096⟩,⟨(R u48 Z2045 48),(R (R Z6807 u83 83) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3333,(R Z7525 u82 82),Z3333,Z3333⟩,Z4306⟩,⟨⟨Z1328,Z5413,Z1328,Z1328⟩,⟨(R u48 Z2349 48),(R Z7066 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3641,(R (R (R Z7678 u55 55) u85 85) u119 119),Z3641,Z3641⟩,Z4506⟩⟩,⟨⟨⟨(R u9 (R u1 Z408 1) 9),Z4764,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1561 96),Z5679,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2783 u114 114),(R (R Z7294 u75 75) u83 83),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3988⟩,⟨⟨Z714,Z4967,Z714,Z714⟩,⟨Z1843,(R Z6735 u83 83),Z1843,Z1843⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R (R Z7394 u55 55) u75 75) u119 119),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4170⟩,⟨⟨Z1148,Z5277,Z1148,Z1148⟩,⟨Z2158,(R Z6837 u89 89),Z2158,Z2158⟩,⟨Z3437,(R Z7552 u82 82),Z3437,Z3437⟩,Z4350⟩,⟨⟨Z1378,Z5450,Z1378,Z1378⟩,⟨(R u112 (R u111 Z2434 111) 112),(R Z7126 u89 89),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3708,(R (R (R Z7714 u55 55) u89 89) u119 119),Z3708,Z3708⟩,Z4566⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4624,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1440 96),Z5498,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u49 Z2589 49),(R (R (R Z7184 u55 55) u75 75) u119 119),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3773,Z7781,Z3773,Z3773⟩⟩,⟨⟨Z504,Z4817,Z504,Z504⟩,⟨(R u96 Z1607 96),Z5797,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2958,(R (R Z7327 u75 75) u83 83),Z2958,Z2958⟩,Z4058⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5067,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1934,Z6761,Z1934,Z1934⟩,⟨Z3165,Z7452,Z3165,Z3165⟩,Z4232⟩,⟨⟨(R u32 Z1219 32),Z5345,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u111 Z2232 111),(R Z6930 u75 75),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3515,(R Z7598 u83 83),Z3515,Z3515⟩,Z4422⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4674,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1486,Z5570,Z1486,Z1486⟩,⟨Z2672,(R Z7224 u83 83),Z2672,Z2672⟩,Z3854⟩,⟨⟨Z590,Z4862,Z590,Z590⟩,⟨Z1712,(R Z6183 u83 83),Z1712,Z1712⟩,⟨Z3009,(R (R Z7348 u75 75) u89 89),Z3009,Z3009⟩,Z4096⟩,⟨⟨Z1015,Z5131,Z1015,Z1015⟩,⟨(R (R Z2002 u47 47) u55 55),Z6787,(R (R Z2002 u47 47) u55 55),(R (R Z2002 u47 47) u55 55)⟩,⟨(R u111 Z3249 111),(R (R Z7506 u82 82) u85 85),(R u111 Z3249 111),(R u111 Z3249 111)⟩,Z4272⟩,⟨⟨(R u9 Z1264 9),Z5384,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨Z2315,(R Z6987 u89 89),Z2315,Z2315⟩,⟨Z3595,(R Z7630 u83 83),Z3595,Z3595⟩,Z4470⟩⟩,⟨⟨⟨Z374,Z4735,Z374,Z374⟩,⟨(R u32 Z1533 32),Z5618,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2749,Z7256,Z2749,Z2749⟩,Z3880⟩,⟨⟨Z654,Z4939,Z654,Z654⟩,⟨Z1797,(R Z6511 u89 89),Z1797,Z1797⟩,⟨(R Z3049 u121 121),(R Z7375 u75 75),(R Z3049 u121 121),(R Z3049 u121 121)⟩,Z4144⟩,⟨⟨Z1102,Z5201,Z1102,Z1102⟩,⟨Z2083,(R (R (R Z6814 u55 55) u83 83) u119 119),Z2083,Z2083⟩,⟨Z3375,(R Z7533 u82 82),Z3375,Z3375⟩,Z4322⟩,⟨⟨Z1349,Z5421,Z1349,Z1349⟩,⟨(R u48 Z2359 48),(R Z7088 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3654,(R Z7688 u89 89),Z3654,Z3654⟩,Z4518⟩⟩,⟨⟨⟨(R u9 (R u1 Z417 1) 9),Z4786,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1575 32),Z5687,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2864 u55 55),(R Z7305 u75 75),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4002⟩,⟨⟨Z724,Z4979,Z724,Z724⟩,⟨Z1860,Z6741,Z1860,Z1860⟩,⟨Z3108,(R Z7404 u82 82),Z3108,Z3108⟩,Z4190⟩,⟨⟨Z1160,Z5296,Z1160,Z1160⟩,⟨Z2170,Z6850,Z2170,Z2170⟩,⟨Z3454,(R (R (R Z7561 u55 55) u82 82) u119 119),Z3454,Z3454⟩,Z4370⟩,⟨⟨Z1385,Z5464,Z1385,Z1385⟩,⟨(R u111 Z2453 111),(R (R Z7148 u55 55) u119 119),(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3716,(R Z7720 u89 89),Z3716,Z3716⟩,Z4578⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z4590,Z158,Z158⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z5474,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R Z7163 u55 55) u119 119),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,⟨Z3756,(R (R Z7737 u55 55) u119 119),Z3756,Z3756⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4793,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1580 32),Z5721,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R Z7313 u75 75) u82 82),(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R (R Z2890 u104 104) u119 119) u128 128)⟩,Z4016⟩,⟨⟨(R Z749 u47 47),Z4996,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1871,(R Z6748 u75 75),Z1871,Z1871⟩,⟨Z3135,(R Z7416 u83 83),Z3135,Z3135⟩,Z4206⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z5320,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R (R Z2184 u108 108) u110 110),(R (R Z6878 u55 55) u119 119),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨Z3464,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3464,Z3464⟩,Z4386⟩⟩,⟨⟨⟨Z263,Z4642,Z263,Z263⟩,⟨(R u96 Z1451 96),Z5522,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u113 Z2615 113),(R Z7205 u82 82),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3813,(R (R Z7808 u55 55) u119 119),Z3813,Z3813⟩⟩,⟨⟨Z518,Z4828,Z518,Z518⟩,⟨(R u96 Z1643 96),Z5842,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2984,(R (R (R Z7332 u75 75) u85 85) u89 89),Z2984,Z2984⟩,Z4068⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z5081,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1957,(R (R Z6766 u75 75) u83 83),Z1957,Z1957⟩,⟨Z3184,(R (R Z7475 u55 55) u119 119),Z3184,Z3184⟩,Z4248⟩,⟨⟨(R u96 Z1236 96),Z5356,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2249 48),(R (R Z6960 u83 83) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3525,(R (R (R Z7608 u55 55) u83 83) u119 119),Z3525,Z3525⟩,Z4436⟩⟩,⟨⟨⟨Z310,Z4690,Z310,Z310⟩,⟨(R (R Z1514 u85 85) u89 89),Z5589,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R Z2678 u114 114),(R (R (R Z7234 u55 55) u85 85) u119 119),(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3863⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u108 108),Z4899,(R (R (R Z616 u75 75) u80 80) u108 108),(R (R (R Z616 u75 75) u80 80) u108 108)⟩,⟨Z1749,(R (R Z6351 u82 82) u83 83),Z1749,Z1749⟩,⟨Z3023,(R Z7355 u75 75),Z3023,Z3023⟩,Z4114⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z5156,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R (R Z2026 u104 104) u119 119),(R Z6797 u82 82),(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7515 u82 82) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4282⟩,⟨⟨Z1309,Z5396,Z1309,Z1309⟩,⟨(R u111 Z2335 111),Z7029,(R u111 Z2335 111),(R u111 Z2335 111)⟩,⟨Z3617,(R (R Z7641 u85 85) u89 89),Z3617,Z3617⟩,Z4482⟩⟩,⟨⟨⟨Z385,Z4741,Z385,Z385⟩,⟨(R u96 Z1548 96),Z5637,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2762,Z7275,Z2762,Z2762⟩,Z3885⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4945,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R Z1817 u67 67),(R (R Z6555 u55 55) u119 119),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z3077,(R Z7382 u75 75),Z3077,Z3077⟩,Z4156⟩,⟨⟨Z1121,Z5236,Z1121,Z1121⟩,⟨Z2136,(R Z6828 u85 85),Z2136,Z2136⟩,⟨Z3395,(R (R (R Z7542 u55 55) u82 82) u119 119),Z3395,Z3395⟩,Z4336⟩,⟨⟨(R (R Z1358 u82 82) u89 89),Z5432,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u48 Z2364 48),(R Z7101 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3665,(R Z7699 u89 89),Z3665,Z3665⟩,Z4536⟩⟩⟩,⟨⟨⟨⟨Z184,Z4600,Z184,Z184⟩,⟨(R u32 Z1419 32),Z5480,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u113 Z2516 113),(R (R Z7174 u75 75) u82 82),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3761,(R (R Z7750 u55 55) u119 119),Z3761,Z3761⟩⟩,⟨⟨Z471,Z4801,Z471,Z471⟩,⟨(R u96 Z1600 96),Z5760,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u49 Z2907 49),(R (R (R Z7320 u75 75) u83 83) u85 85),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z4026⟩,⟨⟨(R (R Z771 u75 75) u80 80),Z5015,(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6752 u85 85),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z3152 u121 121),(R (R Z7423 u85 85) u89 89),(R Z3152 u121 121),(R Z3152 u121 121)⟩,Z4216⟩,⟨⟨(R u32 Z1206 32),Z5333,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2203,(R Z6889 u85 85),Z2203,Z2203⟩,⟨Z3491,(R (R (R (R Z7584 u55 55) u83 83) u89 89) u119 119),Z3491,Z3491⟩,Z4394⟩⟩,⟨⟨⟨Z287,Z4652,Z287,Z287⟩,⟨(R u96 Z1458 96),Z5544,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2647,(R Z7212 u82 82),Z2647,Z2647⟩,⟨Z3828,Z7835,Z3828,Z3828⟩⟩,⟨⟨(R u9 Z525 9),Z4839,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1649 96),Z5858,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7338 u75 75) u85 85),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z4078⟩,⟨⟨Z991,Z5108,Z991,Z991⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6771 u75 75),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7492 u82 82) u83 83),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,Z4258⟩,⟨⟨(R u96 Z1244 96),Z5372,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2260 48),(R (R (R Z6967 u55 55) u83 83) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3557,(R Z7616 u83 83),Z3557,Z3557⟩,Z4446⟩⟩,⟨⟨⟨Z336,Z4716,Z336,Z336⟩,⟨(R u32 Z1520 32),Z5599,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u49 Z2699 49),(R Z7241 u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3873⟩,⟨⟨Z622,Z4915,Z622,Z622⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z6363 u82 82),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z3032,(R Z7360 u75 75),Z3032,Z3032⟩,Z4126⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5166,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u48 Z2039 48),(R Z6803 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3326,(R (R Z7520 u82 82) u89 89),Z3326,Z3326⟩,Z4294⟩,⟨⟨Z1317,Z5404,Z1317,Z1317⟩,⟨Z2340,(R (R Z7056 u75 75) u85 85),Z2340,Z2340⟩,⟨Z3632,(R (R (R Z7656 u55 55) u85 85) u119 119),Z3632,Z3632⟩,Z4496⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),Z4745,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1558 96),Z5666,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2780,(R (R Z7287 u55 55) u119 119),Z2780,Z2780⟩,Z3978⟩,⟨⟨Z702,Z4956,Z702,Z702⟩,⟨Z1828,Z6726,Z1828,Z1828⟩,⟨Z3087,(R Z7391 u75 75),Z3087,Z3087⟩,Z4164⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5248,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2145,(R Z6833 u89 89),Z2145,Z2145⟩,⟨Z3433,(R Z7549 u82 82),Z3433,Z3433⟩,Z4344⟩,⟨⟨Z1374,Z5444,Z1374,Z1374⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z7113 u85 85),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,⟨Z3680,(R (R (R Z7708 u55 55) u89 89) u119 119),Z3680,Z3680⟩,Z4558⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4616,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1426 32),Z5493,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u49 Z2577 49),(R Z7178 u75 75),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3765,Z7774,Z3765,Z3765⟩⟩,⟨⟨Z497,Z4812,Z497,Z497⟩,⟨(R u96 Z1604 96),Z5777,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u49 Z2913 49),(R (R Z7324 u75 75) u83 83),(R u49 Z2913 49),(R u49 Z2913 49)⟩,Z4046⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5060,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1924,Z6757,Z1924,Z1924⟩,⟨(R Z3157 u121 121),(R Z7443 u89 89),(R Z3157 u121 121),(R Z3157 u121 121)⟩,Z4226⟩,⟨⟨(R u32 Z1215 32),Z5340,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2214 u47 47),(R Z6922 u75 75),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3503,(R Z7591 u83 83),Z3503,Z3503⟩,Z4410⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4666,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1483,Z5558,Z1483,Z1483⟩,⟨Z2662,(R Z7220 u83 83),Z2662,Z2662⟩,Z3832⟩,⟨⟨Z567,Z4848,Z567,Z567⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6153 u55 55) u119 119),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2999,(R (R Z7344 u75 75) u89 89),Z2999,Z2999⟩,Z4086⟩,⟨⟨Z1005,Z5118,Z1005,Z1005⟩,⟨Z1984,(R Z6776 u75 75),Z1984,Z1984⟩,⟨(R Z3233 u55 55),(R (R (R (R Z7497 u55 55) u82 82) u83 83) u119 119),(R Z3233 u55 55),(R Z3233 u55 55)⟩,Z4266⟩,⟨⟨Z1255,Z5378,Z1255,Z1255⟩,⟨Z2312,(R Z6977 u85 85),Z2312,Z2312⟩,⟨Z3575,(R (R (R Z7627 u55 55) u83 83) u119 119),Z3575,Z3575⟩,Z4458⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4730,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1530 32),Z5610,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u113 Z2724 113),(R Z7245 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3877⟩,⟨⟨(R u9 Z637 9),Z4929,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R (R Z1789 u3 3) u33 33),(R Z6441 u83 83),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨Z3044,(R Z7368 u75 75),Z3044,Z3044⟩,Z4136⟩,⟨⟨Z1099,Z5177,Z1099,Z1099⟩,⟨(R u48 Z2047 48),(R Z6808 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3335,(R Z7526 u82 82),Z3335,Z3335⟩,Z4310⟩,⟨⟨Z1329,Z5414,Z1329,Z1329⟩,⟨(R u48 Z2350 48),(R (R Z7078 u55 55) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3642,(R Z7681 u85 85),Z3642,Z3642⟩,Z4510⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),Z4767,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1572,Z5680,Z1572,Z1572⟩,⟨(R Z2785 u114 114),(R (R Z7296 u75 75) u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3990⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4969,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1847,(R Z6736 u85 85),Z1847,Z1847⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z7395 u75 75),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,Z4174⟩,⟨⟨Z1149,Z5291,Z1149,Z1149⟩,⟨Z2159,Z6841,Z2159,Z2159⟩,⟨Z3439,(R (R (R Z7553 u55 55) u82 82) u119 119),Z3439,Z3439⟩,Z4354⟩,⟨⟨Z1380,Z5453,Z1380,Z1380⟩,⟨(R u112 (R u111 Z2435 111) 112),(R (R Z7133 u55 55) u119 119),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3710,(R Z7716 u89 89),Z3710,Z3710⟩,Z4568⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z4626,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1444 96),Z5511,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u49 Z2590 49),(R Z7185 u75 75),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3774,(R (R Z7783 u55 55) u119 119),Z3774,Z3774⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4819,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1608 96),Z5800,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2959,(R (R (R (R Z7328 u55 55) u75 75) u83 83) u119 119),Z2959,Z2959⟩,Z4060⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5072,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1937,Z6762,Z1937,Z1937⟩,⟨Z3179,Z7453,Z3179,Z3179⟩,Z4234⟩,⟨⟨(R u32 Z1221 32),Z5346,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2239 u75 75) u108 108),(R (R Z6946 u82 82) u83 83),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3517,(R Z7599 u83 83),Z3517,Z3517⟩,Z4426⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4678,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1489,Z5571,Z1489,Z1489⟩,⟨Z2674,(R Z7225 u83 83),Z2674,Z2674⟩,Z3855⟩,⟨⟨Z591,Z4866,Z591,Z591⟩,⟨Z1723,Z6227,Z1723,Z1723⟩,⟨Z3012,(R (R (R (R Z7349 u55 55) u75 75) u89 89) u119 119),Z3012,Z3012⟩,Z4098⟩,⟨⟨Z1034,Z5132,Z1034,Z1034⟩,⟨(R u111 Z2014 111),(R (R Z6793 u82 82) u83 83),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z3250,(R (R (R (R Z7508 u55 55) u82 82) u85 85) u119 119),Z3250,Z3250⟩,Z4274⟩,⟨⟨(R u9 Z1266 9),Z5389,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R Z2318 u47 47),(R Z6990 u89 89),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3613,(R Z7632 u83 83),Z3613,Z3613⟩,Z4474⟩⟩,⟨⟨⟨Z377,Z4736,Z377,Z377⟩,⟨(R u32 Z1534 32),Z5620,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2750,Z7258,Z2750,Z2750⟩,Z3881⟩,⟨⟨Z660,Z4940,Z660,Z660⟩,⟨Z1799,(R Z6525 u89 89),Z1799,Z1799⟩,⟨(R Z3051 u121 121),(R Z7378 u75 75),(R Z3051 u121 121),(R Z3051 u121 121)⟩,Z4146⟩,⟨⟨Z1104,Z5202,Z1104,Z1104⟩,⟨Z2084,(R Z6815 u83 83),Z2084,Z2084⟩,⟨Z3380,(R (R (R Z7535 u55 55) u82 82) u119 119),Z3380,Z3380⟩,Z4326⟩,⟨⟨Z1352,Z5422,Z1352,Z1352⟩,⟨(R u48 Z2360 48),(R Z7090 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3658,(R Z7691 u89 89),Z3658,Z3658⟩,Z4522⟩⟩,⟨⟨⟨(R u9 (R u1 Z420 1) 9),Z4789,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨(R u32 Z1576 32),Z5691,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2865 u55 55),(R (R (R Z7307 u75 75) u82 82) u83 83),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z4006⟩,⟨⟨Z735,Z4981,Z735,Z735⟩,⟨(R (R Z1865 u104 104) u108 108),Z6742,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z3109,(R Z7409 u82 82),Z3109,Z3109⟩,Z4194⟩,⟨⟨Z1169,Z5309,Z1169,Z1169⟩,⟨Z2171,Z6855,Z2171,Z2171⟩,⟨Z3455,(R (R (R Z7562 u55 55) u82 82) u119 119),Z3455,Z3455⟩,Z4374⟩,⟨⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z5466,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R u48 Z2461 48),Z7150,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3733,(R (R (R Z7727 u55 55) u89 89) u119 119),Z3733,Z3733⟩,Z4582⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z4594,Z159,Z159⟩,⟨Z1413,Z5475,Z1413,Z1413⟩,⟨(R u113 Z2511 113),(R (R Z7167 u55 55) u119 119),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3758,Z7741,Z3758,Z3758⟩⟩,⟨⟨Z459,Z4797,Z459,Z459⟩,⟨(R u32 Z1581 32),Z5723,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R (R Z2891 u104 104) u119 119) u128 128),(R (R Z7315 u75 75) u82 82),(R (R (R Z2891 u104 104) u119 119) u128 128),(R (R (R Z2891 u104 104) u119 119) u128 128)⟩,Z4018⟩,⟨⟨(R u111 Z765 111),Z5001,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1873,Z6749,Z1873,Z1873⟩,⟨Z3141,(R (R (R Z7419 u55 55) u83 83) u119 119),Z3141,Z3141⟩,Z4210⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z5321,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R Z6879 u55 55) u119 119),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3465,(R (R Z7578 u83 83) u89 89),Z3465,Z3465⟩,Z4388⟩⟩,⟨⟨⟨Z267,Z4644,Z267,Z267⟩,⟨(R u96 Z1452 96),Z5523,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2628,(R Z7208 u82 82),Z2628,Z2628⟩,⟨Z3823,(R (R Z7813 u55 55) u119 119),Z3823,Z3823⟩⟩,⟨⟨Z519,Z4829,Z519,Z519⟩,⟨(R u96 Z1644 96),Z5848,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2985,(R (R Z7334 u75 75) u85 85),Z2985,Z2985⟩,Z4070⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z5086,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1960,(R (R Z6767 u75 75) u85 85),Z1960,Z1960⟩,⟨Z3189,(R (R (R Z7489 u82 82) u83 83) u85 85),Z3189,Z3189⟩,Z4250⟩,⟨⟨(R u96 Z1238 96),Z5357,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2253 48),(R Z6961 u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3528,(R Z7611 u83 83),Z3528,Z3528⟩,Z4438⟩⟩,⟨⟨⟨Z320,Z4706,Z320,Z320⟩,⟨(R (R Z1517 u85 85) u89 89),Z5591,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u49 Z2687 49),(R Z7238 u89 89),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3864⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4904,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1759 u114 114),(R (R Z6357 u82 82) u89 89),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z3025,(R Z7357 u75 75),Z3025,Z3025⟩,Z4118⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z5158,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u48 Z2032 48),(R Z6799 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7516 u82 82) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4286⟩,⟨⟨Z1312,Z5397,Z1312,Z1312⟩,⟨(R u111 Z2336 111),Z7030,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3618,(R Z7647 u85 85),Z3618,Z3618⟩,Z4486⟩⟩,⟨⟨⟨Z391,Z4742,Z391,Z391⟩,⟨(R u96 Z1549 96),Z5646,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2774,Z7277,Z2774,Z2774⟩,Z3886⟩,⟨⟨Z671,Z4946,Z671,Z671⟩,⟨Z1818,Z6561,Z1818,Z1818⟩,⟨Z3078,(R (R (R Z7384 u55 55) u75 75) u119 119),Z3078,Z3078⟩,Z4158⟩,⟨⟨Z1137,Z5238,Z1137,Z1137⟩,⟨Z2140,(R Z6829 u89 89),Z2140,Z2140⟩,⟨Z3397,(R Z7545 u82 82),Z3397,Z3397⟩,Z4338⟩,⟨⟨Z1360,Z5434,Z1360,Z1360⟩,⟨(R u112 (R u111 Z2428 111) 112),(R (R (R Z7103 u55 55) u83 83) u119 119),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨Z3668,(R (R (R Z7701 u55 55) u89 89) u119 119),Z3668,Z3668⟩,Z4538⟩⟩⟩,⟨⟨⟨⟨Z185,Z4602,Z185,Z185⟩,⟨(R u32 Z1420 32),Z5487,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u113 Z2517 113),(R (R Z7175 u75 75) u83 83),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3762,Z7753,Z3762,Z3762⟩⟩,⟨⟨Z472,Z4803,Z472,Z472⟩,⟨(R u96 Z1601 96),Z5766,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u49 Z2908 49),(R (R (R Z7321 u75 75) u83 83) u89 89),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z4034⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5020,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1920 u69 69),(R Z6753 u89 89),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z3153 u121 121),(R (R (R Z7440 u55 55) u89 89) u119 119),(R Z3153 u121 121),(R Z3153 u121 121)⟩,Z4218⟩,⟨⟨(R u32 Z1209 32),Z5334,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2204,Z6896,Z2204,Z2204⟩,⟨Z3495,(R (R Z7585 u83 83) u89 89),Z3495,Z3495⟩,Z4398⟩⟩,⟨⟨⟨Z288,Z4654,Z288,Z288⟩,⟨Z1463,Z5549,Z1463,Z1463⟩,⟨Z2648,(R Z7213 u82 82),Z2648,Z2648⟩,⟨Z3829,(R (R Z7837 u55 55) u119 119),Z3829,Z3829⟩⟩,⟨⟨(R u9 Z528 9),Z4840,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u96 Z1652 96),Z6035,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R (R (R Z7339 u55 55) u75 75) u85 85) u119 119),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z4080⟩,⟨⟨Z992,Z5109,Z992,Z992⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6772 u75 75),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7494 u82 82) u83 83),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩,Z4260⟩,⟨⟨(R u96 Z1245 96),Z5373,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2261 48),(R Z6969 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3564,(R Z7617 u83 83),Z3564,Z3564⟩,Z4450⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4718,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1521 32),Z5603,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u49 Z2700 49),(R Z7242 u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3874⟩,⟨⟨Z628,Z4921,Z628,Z628⟩,⟨Z1765,(R Z6409 u83 83),Z1765,Z1765⟩,⟨Z3033,(R Z7364 u75 75),Z3033,Z3033⟩,Z4128⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5172,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u48 Z2041 48),(R Z6804 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3328,(R Z7522 u82 82),Z3328,Z3328⟩,Z4298⟩,⟨⟨Z1324,Z5406,Z1324,Z1324⟩,⟨Z2341,(R (R Z7057 u75 75) u89 89),Z2341,Z2341⟩,⟨Z3635,(R Z7662 u85 85),Z3635,Z3635⟩,Z4498⟩⟩,⟨⟨⟨(R (R Z404 u80 80) u104 104),Z4752,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1559 96),Z5671,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2781 u114 114),(R (R Z7288 u55 55) u119 119),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3982⟩,⟨⟨Z703,Z4960,Z703,Z703⟩,⟨Z1834,(R Z6732 u75 75),Z1834,Z1834⟩,⟨Z3093,(R (R (R Z7392 u55 55) u75 75) u119 119),Z3093,Z3093⟩,Z4166⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5251,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2146,(R (R (R Z6835 u55 55) u89 89) u119 119),Z2146,Z2146⟩,⟨Z3434,(R Z7550 u82 82),Z3434,Z3434⟩,Z4346⟩,⟨⟨Z1375,Z5445,Z1375,Z1375⟩,⟨(R u112 (R u111 Z2432 111) 112),(R (R (R Z7114 u55 55) u85 85) u119 119),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3684,(R Z7710 u89 89),Z3684,Z3684⟩,Z4562⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4618,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1430 32),Z5495,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u49 Z2578 49),(R Z7180 u75 75),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3767,Z7775,Z3767,Z3767⟩⟩,⟨⟨Z498,Z4813,Z498,Z498⟩,⟨(R u96 Z1605 96),Z5778,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2946,(R (R Z7325 u75 75) u83 83),Z2946,Z2946⟩,Z4050⟩,⟨⟨Z894,Z5061,Z894,Z894⟩,⟨Z1930,Z6758,Z1930,Z1930⟩,⟨Z3158,Z7445,Z3158,Z3158⟩,Z4228⟩,⟨⟨(R u32 Z1216 32),Z5342,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u111 Z2226 111),(R Z6924 u75 75),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3510,(R (R (R Z7593 u55 55) u83 83) u119 119),Z3510,Z3510⟩,Z4414⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4668,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1484,Z5564,Z1484,Z1484⟩,⟨Z2663,(R Z7221 u83 83),Z2663,Z2663⟩,Z3842⟩,⟨⟨Z586,Z4859,Z586,Z586⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6155 u55 55) u119 119),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z3005,(R (R Z7345 u75 75) u89 89),Z3005,Z3005⟩,Z4090⟩,⟨⟨Z1010,Z5122,Z1010,Z1010⟩,⟨Z1990,(R Z6777 u75 75),Z1990,Z1990⟩,⟨(R (R Z3235 u47 47) u55 55),(R (R Z7499 u82 82) u83 83),(R (R Z3235 u47 47) u55 55),(R (R Z3235 u47 47) u55 55)⟩,Z4268⟩,⟨⟨(R u9 Z1257 9),Z5380,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2313,(R (R (R Z6978 u55 55) u85 85) u119 119),Z2313,Z2313⟩,⟨Z3578,(R (R (R Z7628 u55 55) u83 83) u119 119),Z3578,Z3578⟩,Z4462⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4732,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1531 32),Z5611,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2734,Z7248,Z2734,Z2734⟩,Z3878⟩,⟨⟨Z647,Z4931,Z647,Z647⟩,⟨(R (R Z1791 u3 3) u33 33),(R (R (R Z6477 u55 55) u85 85) u119 119),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R Z3046 u121 121),(R Z7372 u75 75),(R Z3046 u121 121),(R Z3046 u121 121)⟩,Z4138⟩,⟨⟨Z1100,Z5181,Z1100,Z1100⟩,⟨(R u48 Z2048 48),(R Z6809 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3337,(R (R (R Z7527 u55 55) u82 82) u119 119),Z3337,Z3337⟩,Z4314⟩,⟨⟨Z1330,Z5416,Z1330,Z1330⟩,⟨(R u48 Z2351 48),(R (R Z7083 u82 82) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3644,(R (R (R Z7683 u55 55) u85 85) u119 119),Z3644,Z3644⟩,Z4514⟩⟩,⟨⟨⟨(R u9 (R u1 Z414 1) 9),Z4768,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u32 Z1573 32),Z5685,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2840,(R Z7300 u75 75),Z2840,Z2840⟩,Z3994⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4970,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1848,(R Z6737 u89 89),Z1848,Z1848⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z7397 u75 75),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩,Z4176⟩,⟨⟨Z1151,Z5292,Z1151,Z1151⟩,⟨Z2161,Z6842,Z2161,Z2161⟩,⟨Z3451,(R Z7555 u82 82),Z3451,Z3451⟩,Z4362⟩,⟨⟨Z1382,Z5455,Z1382,Z1382⟩,⟨(R u112 (R u111 Z2436 111) 112),Z7138,(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨Z3713,(R Z7718 u89 89),Z3713,Z3713⟩,Z4570⟩⟩⟩,⟨⟨⟨⟨Z247,Z4630,Z247,Z247⟩,⟨(R u96 Z1445 96),Z5512,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u49 Z2591 49),(R Z7186 u75 75),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3794,(R (R Z7791 u55 55) u119 119),Z3794,Z3794⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4824,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1624,Z5833,Z1624,Z1624⟩,⟨Z2962,(R (R Z7329 u75 75) u83 83),Z2962,Z2962⟩,Z4062⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5076,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1948,Z6763,Z1948,Z1948⟩,⟨Z3180,Z7454,Z3180,Z3180⟩,Z4238⟩,⟨⟨(R u96 Z1229 96),Z5351,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2243 48),(R Z6954 u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3519,(R (R (R Z7601 u55 55) u83 83) u119 119),Z3519,Z3519⟩,Z4430⟩⟩,⟨⟨⟨Z300,Z4682,Z300,Z300⟩,⟨Z1502,Z5575,Z1502,Z1502⟩,⟨(R Z2675 u114 114),(R Z7226 u83 83),(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3859⟩,⟨⟨Z605,Z4867,Z605,Z605⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6285 u75 75),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z3016,(R (R Z7350 u75 75) u89 89),Z3016,Z3016⟩,Z4102⟩,⟨⟨Z1035,Z5137,Z1035,Z1035⟩,⟨Z2016,(R (R Z6794 u82 82) u85 85),Z2016,Z2016⟩,⟨(R u111 Z3253 111),(R (R Z7509 u82 82) u85 85),(R u111 Z3253 111),(R u111 Z3253 111)⟩,Z4276⟩,⟨⟨(R u9 Z1270 9),Z5390,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R Z2319 u47 47),(R (R Z6997 u55 55) u119 119),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3614,(R (R Z7636 u85 85) u89 89),Z3614,Z3614⟩,Z4476⟩⟩,⟨⟨⟨Z378,Z4737,Z378,Z378⟩,⟨(R u32 Z1535 32),Z5624,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2754,(R (R Z7261 u55 55) u119 119),Z2754,Z2754⟩,Z3882⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4942,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R Z1813 u67 67),Z6533,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z3052,(R (R (R Z7379 u55 55) u75 75) u119 119),Z3052,Z3052⟩,Z4150⟩,⟨⟨Z1105,Z5206,Z1105,Z1105⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6816 u83 83),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3392,(R Z7537 u82 82),Z3392,Z3392⟩,Z4330⟩,⟨⟨(R (R Z1354 u82 82) u89 89),Z5424,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u48 Z2361 48),(R (R (R Z7091 u55 55) u82 82) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3660,(R Z7692 u89 89),Z3660,Z3660⟩,Z4526⟩⟩,⟨⟨⟨(R u9 (R u1 Z421 1) 9),Z4790,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1577 32),Z5692,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2866,(R (R (R Z7309 u75 75) u82 82) u89 89),Z2866,Z2866⟩,Z4010⟩,⟨⟨Z745,Z4985,Z745,Z745⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6744 u55 55) u119 119),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z3115,(R Z7410 u82 82),Z3115,Z3115⟩,Z4196⟩,⟨⟨(R Z1172 u55 55),Z5315,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z2172,(R (R Z6865 u55 55) u119 119),Z2172,Z2172⟩,⟨Z3456,(R (R (R Z7563 u55 55) u82 82) u119 119),Z3456,Z3456⟩,Z4378⟩,⟨⟨(R (R Z1408 u83 83) u89 89),Z5467,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2463 48),(R (R Z7154 u55 55) u119 119),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3735,(R (R (R Z7728 u55 55) u89 89) u119 119),Z3735,Z3735⟩,Z4584⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22563 ok22563)
