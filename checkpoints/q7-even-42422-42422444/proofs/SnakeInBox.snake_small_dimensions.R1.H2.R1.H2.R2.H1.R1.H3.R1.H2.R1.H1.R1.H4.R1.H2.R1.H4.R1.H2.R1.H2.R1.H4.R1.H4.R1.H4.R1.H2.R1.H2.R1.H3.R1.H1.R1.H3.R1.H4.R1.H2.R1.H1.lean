import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s35107 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 163831125229612) (lf 9150548923247225389096) (lf 163831125229612) (lf 163831125229612)) (node (lf 120410416439435) (lf 141300398063636) (lf 120410416439435) (lf 120410416439435)) (node (lf 8855486620552901755048) (lf 127550731649036) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1216014783430656015) (lf 878288799225069596) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 11363716799950966136868) (lf 7896125293534955274286) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027399313) (lf 1157560355171254308) (lf 14027399313) (lf 14027399313)) (node (lf 1135041811574325428) (lf 1107970178647539732) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 2080612379) (lf 7379400274593406222360) (lf 2080612379) (lf 2080612379)) (node (lf 12685058221) (lf 9372026963314640552008) (lf 12685058221) (lf 12685058221)) (node (lf 8120901717) (lf 1157560360539963508) (lf 8120901717) (lf 8120901717)) (node (lf 69826975227967) (lf 7748515301152875118618) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 99517145063557) (lf 9371720695450234617886) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 1157533965012746248) (lf 1630279) (lf 1630279)) (node (lf 14967038159) (lf 738668406630367244) (lf 14967038159) (lf 14967038159)) (node (lf 3309863) (lf 7748542329347709157414) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 11208351879) (lf 11208351879)) (node (lf 12617908397) (lf 9371729710346070769708) (lf 12617908397) (lf 12617908397)) (node (lf 121509793849541) (lf 1157516374034399258) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826438094895) (lf 1107963581577723918) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7600842271574514024582) (lf 6346391609265000529936) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12819292327) (lf 8855419035764380090414) (lf 12819292327) (lf 12819292327)) (node (lf 119860996235458) (lf 1098969579348983846) (lf 119860996235458) (lf 119860996235458)) (node (lf 136905775308983) (lf 1107976775717404692) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 981886983952629915) (lf 7822320290746845429784) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 9372026965513663807564) (lf 12819325087) (lf 12819325087)) (node (lf 51133398212635) (lf 738665108095533064) (lf 51133398212635) (lf 51133398212635)) (node (lf 3187075) (lf 8560235090792355086362) (lf 3187075) (lf 3187075))) (node (node (lf 161631833538599) (lf 8855274911780210950174) (lf 161631833538599) (lf 161631833538599)) (node (lf 7896134315035445444742) (lf 88521021014028) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2105565) (lf 115454224007180) (lf 2105565) (lf 2105565)) (node (lf 3506487) (lf 7748524331441874059332) (lf 3506487) (lf 3506487)))) (node (node (node (lf 92918464454789) (lf 3441009) (lf 92918464454789) (lf 92918464454789)) (node (lf 104465417232550) (lf 7896125292435443646508) (lf 104465417232550) (lf 104465417232550)) (node (lf 52232104501263) (lf 84671053283354) (lf 52232104501263) (lf 52232104501263)) (node (lf 140753663295664) (lf 7453232281387094294542) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 936845490254913672) (lf 7527046280379342618640) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12416639157) (lf 9298239976024551850036) (lf 12416639157) (lf 12416639157)) (node (lf 134705007206611) (lf 1157559257807093828) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955258445950812216) (lf 111058056986644) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52228882915343) (lf 9297870667660967264284) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548449) (lf 9372081013107238862932) (lf 1548449) (lf 1548449)) (node (lf 8191345281055680184474) (lf 693629116787933192) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3211535) (lf 9002758795676143108132) (lf 3211535) (lf 3211535))) (node (node (lf 57727112241189) (lf 7379472340983537303592) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 10805428236) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 882795691481792524) (lf 16443580645) (lf 16443580645)) (node (lf 3195205) (lf 1107993268392411204) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13624270987) (lf 3473785) (lf 13624270987) (lf 13624270987)) (node (lf 16174686383) (lf 9150666019036560490540) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 891802896977936420) (lf 5436465225) (lf 5436465225)) (node (lf 13724936103172250681428) (lf 8560235084195285319694) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14429905055) (lf 7379508356586416799760) (lf 14429905055) (lf 14429905055)) (node (lf 1564859) (lf 9150566947541339553850) (lf 1564859) (lf 1564859)) (node (lf 14564384979) (lf 1157559258209747018) (lf 14564384979) (lf 14564384979)) (node (lf 17114685627) (lf 7453223280784909303834) (lf 17114685627) (lf 17114685627))) (node (node (lf 270365) (lf 9371783744745506291740) (lf 270365) (lf 270365)) (node (lf 178125984563269) (lf 17247879201) (lf 178125984563269) (lf 178125984563269)) (node (lf 14832738461) (lf 9002893888271801679880) (lf 14832738461) (lf 14832738461)) (node (lf 3473693) (lf 8560235096289913225252) (lf 3473693) (lf 3473693))) (node (node (lf 128104984289447) (lf 8043618178033072422952) (lf 128104984289447) (lf 128104984289447)) (node (lf 7969930299079227113608) (lf 1157533965415399438) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642281) (lf 891820483057057804) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162443) (lf 9002956974950468698186) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 1597575) (lf 1597575)) (node (lf 19998916654) (lf 9298275998224501112872) (lf 19998916654) (lf 19998916654)) (node (lf 8634058123378647646346) (lf 141300800765972) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925323) (lf 135247849963532) (lf 1925323) (lf 1925323))) (node (node (lf 113809185431691) (lf 1144052856904466556) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443187381) (lf 8043708253324154880046) (lf 16443187381) (lf 16443187381)) (node (lf 5839167571) (lf 1157533967026012198) (lf 5839167571) (lf 5839167571)) (node (lf 69827109511255) (lf 909817289648668692) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 6107144219) (lf 6420223625954293252120) (lf 6107144219) (lf 6107144219)) (node (lf 4228341815) (lf 8855365009061525962828) (lf 4228341815) (lf 4228341815)) (node (lf 8120901657) (lf 747672307484426248) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711701987074490430) (lf 9076680874462378754074) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 125906229502117) (lf 7379481342685233922078) (lf 125906229502117) (lf 125906229502117)) (node (lf 179225630408775) (lf 1044923633363648520) (lf 179225630408775) (lf 179225630408775)) (node (lf 14966972575) (lf 909805195020582924) (lf 14966972575) (lf 14966972575)) (node (lf 3506473) (lf 9076707902657212792870) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 13356032135) (lf 13356032135)) (node (lf 3288719399) (lf 9371765739143089799212) (lf 3288719399) (lf 3288719399)) (node (lf 120960239378634) (lf 1157532866709061658) (lf 120960239378634) (lf 120960239378634)) (node (lf 13503584177088541343790) (lf 7453178238191565750286) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 44531361898509) (lf 7600770206279531741200) (lf 44531361898509) (lf 44531361898509)) (node (lf 16577388711) (lf 9372026949020989390894) (lf 16577388711) (lf 16577388711)) (node (lf 51132995625029) (lf 891820483057057825) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144050661371723958) (lf 1044942872669356052) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 33537051025429) (lf 9372080980121890029592) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819226783) (lf 8855401038958056620110) (lf 12819226783) (lf 12819226783)) (node (lf 12765570287955625000986) (lf 909801896485748744) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3350935) (lf 1044919783328120858) (lf 3350935) (lf 3350935))) (node (node (lf 127005875314855) (lf 7600977379558972555294) (lf 127005875314855) (lf 127005875314855)) (node (lf 1646665) (lf 141298250317836) (lf 1646665) (lf 1646665)) (node (lf 1777825) (lf 135247849226252) (lf 1777825) (lf 1777825)) (node (lf 3473723) (lf 8560199085085080240196) (lf 3473723) (lf 3473723)))) (node (node (node (lf 110512261111941) (lf 3539313) (lf 110512261111941) (lf 110512261111941)) (node (lf 104465350049934) (lf 9298077842039919706156) (lf 104465350049934) (lf 104465350049934)) (node (lf 114912858300559) (lf 1107974029354909722) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986896979) (lf 9002758783581515202574) (lf 7986896979) (lf 7986896979))) (node (node (lf 150638596145172) (lf 8855211853688846254096) (lf 150638596145172) (lf 150638596145172)) (node (lf 12416622761) (lf 8855337975369133785142) (lf 12416622761) (lf 12416622761)) (node (lf 9003002018649834406084) (lf 945864784204152902) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775456473) (lf 115456103563284) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10551960982613844549658) (lf 6420241642551826022428) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 2105529) (lf 9298276023513268551766) (lf 2105529) (lf 2105529)) (node (lf 8389369941) (lf 7231862342004387381256) (lf 8389369941) (lf 8389369941)) (node (lf 3440913) (lf 8560172045895129923620) (lf 3440913) (lf 3440913))) (node (node (lf 57728185999399) (lf 8855211866882985787432) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035271) (lf 135250735710220) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 1044925280483049484) (lf 16443547813) (lf 16443547813)) (node (lf 3162439) (lf 909835983762571334) (lf 3162439) (lf 3162439)))) (node (node (node (lf 42333143965709) (lf 3375485) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686377) (lf 9372080991117006307372) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 1157536165915082788) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028053) (lf 1044913186258354190) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117659959279768) (lf 7600959357463881646096) (lf 117659959279768) (lf 117659959279768)) (node (lf 4094124077) (lf 7822338331533634011208) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068499) (lf 115459526344786) (lf 135804653068499) (lf 135804653068499)) (node (lf 139654890078394) (lf 9002749782979330211866) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 1319069) (lf 9298140883638609985564) (lf 1319069) (lf 1319069)) (node (lf 125907840344261) (lf 141296371073032) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087631) (lf 7748542312855034740744) (lf 6376087631) (lf 6376087631)) (node (lf 3408159) (lf 7305793449980110340134) (lf 3408159) (lf 3408159))) (node (node (lf 128104984289445) (lf 7896107275837910876200) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443753096) (lf 1157540562485264398) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361844068098088) (lf 107759522054156) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3342667) (lf 1098989367538335818) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 368677) (lf 7527055302971760164908) (lf 368677) (lf 368677)) (node (lf 5167996997) (lf 141301337702420) (lf 5167996997) (lf 5167996997)) (node (lf 8389238829) (lf 747675606019375118) (lf 8389238829) (lf 8389238829))) (node (node (lf 113811198697611) (lf 7379382255796850196496) (lf 113811198697611) (lf 113811198697611)) (node (lf 1098981675520925860) (lf 9371873826633658515502) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 63228026216531) (lf 1157540564095877158) (lf 63228026216531) (lf 63228026216531)) (node (lf 69826975260727) (lf 1107975676205760532) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 50031738740763) (lf 7527046284777389129752) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309039) (lf 9298113888429124780108) (lf 4228309039) (lf 4228309039)) (node (lf 14564384921) (lf 1098953083653816328) (lf 14564384921) (lf 14564384921)) (node (lf 1056895) (lf 891797395997245466) (lf 1056895) (lf 1056895))) (node (node (lf 1026919682362613892) (lf 8855220868584682405918) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127007486189767) (lf 1157559253780561928) (lf 127007486189767) (lf 127007486189767)) (node (lf 106390194915959185433296928) (lf 1098956382188716044) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244331) (lf 9076743931454231822374) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40134926016521) (lf 3342701) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449468967) (lf 8043618180232095678508) (lf 7449468967) (lf 7449468967)) (node (lf 44535523139655) (lf 945840589646340122) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211025) (lf 6125057700878335901710) (lf 7584211025) (lf 7584211025))) (node (node (lf 82209907429036952849072136) (lf 9297870661063897497616) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 8043618184630142189620) (lf 3825655833) (lf 3825655833)) (node (lf 64327403610181) (lf 1157536168062566468) (lf 64327403610181) (lf 64327403610181)) (node (lf 2039929) (lf 909835981346619412) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280076) (lf 6862900449926877265948) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788214909369626001440) (lf 9150666037728258162766) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853147) (lf 1098953083653881864) (lf 14832853147) (lf 14832853147)) (node (lf 3514795) (lf 1107970178648227866) (lf 3514795) (lf 3514795))) (node (node (lf 1035927981531660455) (lf 8855419026968287068190) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729796874311) (lf 141300398063628) (lf 57729796874311) (lf 57729796874311)) (node (lf 2900082) (lf 891797393312530444) (lf 2900082) (lf 2900082)) (node (lf 3375425) (lf 8560235113882099269700) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110512261243017) (lf 3162487) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703017) (lf 8855364991469339918380) (lf 3288703017) (lf 3288703017)) (node (lf 122609439694991) (lf 747687708901818404) (lf 122609439694991) (lf 122609439694991)) (node (lf 66528306159669) (lf 7748515294555805351950) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5704687637) (lf 7379481334988652527632) (lf 5704687637) (lf 5704687637)) (node (lf 16711622825) (lf 9150666024534118629430) (lf 16711622825) (lf 16711622825)) (node (lf 1098999269653364932) (lf 141300532625478) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445854497302006923448) (lf 1099005860212703252) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14966579355) (lf 9297933718055750565916) (lf 14966579355) (lf 14966579355)) (node (lf 9445588753034933305504) (lf 9372026973210245202010) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853205) (lf 738665113061720072) (lf 14832853205) (lf 14832853205)) (node (lf 3391763) (lf 7748524313849688014884) (lf 3391763) (lf 3391763))) (node (node (lf 57728185999369) (lf 7895990182247599030312) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147913) (lf 725164211931660302) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 882796790993436684) (lf 15638257863) (lf 15638257863)) (node (lf 3293511) (lf 945864780781600838) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1207006484530069517) (lf 3506557) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12483739828) (lf 9150404811357684154414) (lf 12483739828) (lf 12483739828)) (node (lf 14027448525) (lf 1044925284308811812) (lf 14027448525) (lf 14027448525)) (node (lf 136905641074869) (lf 747682203089190932) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 48932092846101) (lf 9298077826646756917264) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107765) (lf 8855365006862502707272) (lf 8389107765) (lf 8389107765)) (node (lf 16577650899) (lf 1157560358258262098) (lf 16577650899) (lf 16577650899)) (node (lf 2072701) (lf 7453232287984164061210) (lf 2072701) (lf 2072701))) (node (node (lf 29140078370853) (lf 6346436652957855711262) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 141296371138568) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376054815) (lf 8560235080896750436360) (lf 6376054815) (lf 6376054815)) (node (lf 3227941) (lf 882796793812254758) (lf 3227941) (lf 3227941))) (node (node (lf 128104984289417) (lf 8855355982071061905448) (lf 128104984289417) (lf 128104984289417)) (node (lf 181424653697099) (lf 141296774529038) (lf 181424653697099) (lf 181424653697099)) (node (lf 136904835899593) (lf 1098987168514752524) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293523) (lf 9003056058540317540434) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1122439) (lf 3228003) (lf 1122439) (lf 1122439)) (node (lf 3020201997) (lf 8043564137036567134252) (lf 3020201997) (lf 3020201997)) (node (lf 5436448837) (lf 141303753916436) (lf 5436448837) (lf 5436448837)) (node (lf 200119438377004) (lf 945833992576466958) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 7600770206283894702214) (lf 7379400270195359711248) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1396180759832100919) (lf 8855401021365870575662) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 12470512453668972429395) (lf 91270270533670) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 13798705064518622036022) (lf 945847186716147732) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 120409073901723) (lf 7379481339386699038744) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 8855419052257054507084) (lf 8523341871) (lf 8523341871)) (node (lf 16711885001) (lf 7231763262812585050120) (lf 16711885001) (lf 16711885001)) (node (lf 2105599) (lf 8560199061995336056858) (lf 2105599) (lf 2105599))) (node (node (lf 1324087980348211239) (lf 7379508364282998194206) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 127007083520135) (lf 88520215609356) (lf 127007083520135) (lf 127007083520135)) (node (lf 2105567) (lf 91262015406092) (lf 2105567) (lf 2105567)) (node (lf 3457327) (lf 1098969576329035814) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1188989886728962057) (lf 3285391) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 91277957943850287122137102) (lf 9150485875051465343020) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 43435743043599) (lf 1044923634571608090) (lf 43435743043599) (lf 43435743043599)) (node (lf 111225898279995991730552880) (lf 7748371179367729233934) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 114910844559503) (lf 7600815242275805528080) (lf 114910844559503) (lf 114910844559503)) (node (lf 8120639541) (lf 8855364995867386429492) (lf 8120639541) (lf 8120639541)) (node (lf 102762974726248130400518164) (lf 1044942876494856260) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440295481) (lf 1098987168514752532) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 990895282853224602) (lf 7822131141761518780444) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564833) (lf 9372062995410194464846) (lf 1564833) (lf 1564833)) (node (lf 14698569931) (lf 7305604282303086018568) (lf 14698569931) (lf 14698569931)) (node (lf 3293449) (lf 7453232293481722200100) (lf 3293449) (lf 3293449))) (node (node (lf 1384489) (lf 9372026940224896368670) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877828) (lf 141300800765964) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925351) (lf 84669777526796) (lf 1925351) (lf 1925351)) (node (lf 3506497) (lf 1044942873072304196) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7379454317793297612932) (lf 3375481) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7583703057) (lf 8855392013067104190508) (lf 7583703057) (lf 7583703057)) (node (lf 936862535504150670) (lf 882795697723179044) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 68727597867093) (lf 891790798927478798) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801187861) (lf 7895990169053459496976) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371881811994) (lf 8855355991966666555450) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 65427317907539) (lf 1157540566511796298) (lf 65427317907539) (lf 65427317907539)) (node (lf 16980467931) (lf 1108019656671526932) (lf 16980467931) (lf 16980467931))) (node (node (lf 14966579343) (lf 7600842270470639566876) (lf 14966579343) (lf 14966579343)) (node (lf 1728707) (lf 9372081032898448162936) (lf 1728707) (lf 1728707)) (node (lf 14832804045) (lf 9076545756577952743432) (lf 14832804045) (lf 14832804045)) (node (lf 3490073) (lf 8560199067492894195748) (lf 3490073) (lf 3490073))) (node (node (lf 101716168335525) (lf 9371729708147047514152) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502109321) (lf 747686058359308302) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 1044926379994693644) (lf 15503777959) (lf 15503777959)) (node (lf 3424585) (lf 1098987168515080262) (lf 3424585) (lf 3424585)))) (node (node (node (lf 43432789811215) (lf 3441023) (lf 43432789811215) (lf 43432789811215)) (node (lf 1482805) (lf 8855337970971087274030) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 141298250924068) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982748884) (lf 945840589646282772) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12416393353) (lf 9298275985030361579536) (lf 12416393353) (lf 12416393353)) (node (lf 12685107381) (lf 8855401035659521736776) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061571270) (lf 1157560359734657128) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549821) (lf 9002758790178584969242) (lf 16980549821) (lf 16980549821))) (node (node (lf 160532187643941) (lf 6420241643651337650206) (lf 160532187643941) (lf 160532187643941)) (node (lf 7822338331541218279556) (lf 747686057956655112) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967070935) (lf 9076842994153359736840) (lf 14967070935) (lf 14967070935)) (node (lf 3162407) (lf 8560181054193896308774) (lf 3162407) (lf 3162407))) (node (node (lf 8560118005452542083208) (lf 8855364989270316662824) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 113813212455051) (lf 90162369667092) (lf 113813212455051) (lf 113813212455051)) (node (lf 136905372803241) (lf 1044950569250865164) (lf 136905372803241) (lf 136905372803241)) (node (lf 3539285) (lf 9076897090125446414440) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 1138821) (lf 3539291) (lf 1138821) (lf 1138821)) (node (lf 163831125229612) (lf 9150666016837537234984) (lf 163831125229612) (lf 163831125229612)) (node (lf 8634058124478226456770) (lf 108862456250388) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9150634525732254580904) (lf 1099005860212703244) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1216014783430770703) (lf 878304192522305566) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11363716799950966136852) (lf 8855355985369596788782) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16174948497) (lf 882796797234806822) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 747687700647411732) (lf 2023543) (lf 2023543))) (node (node (lf 32437673631771) (lf 6420178589958019465240) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058205) (lf 9298276015816687157320) (lf 12685058205) (lf 12685058205)) (node (lf 5973385241) (lf 74768132964360) (lf 5973385241) (lf 5973385241)) (node (lf 14093889002893308969054) (lf 8560172040397571784730) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 125906229469349) (lf 6641611579735509680158) (lf 125906229469349) (lf 125906229469349)) (node (lf 47834058006599) (lf 909815644542287880) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587351) (lf 747675606019325964) (lf 17114587351) (lf 17114587351)) (node (lf 3326247) (lf 8560199068592405823526) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (node (lf 12617883812) (lf 7822230229749414133804) (lf 12617883812) (lf 12617883812)) (node (lf 990906280989769924) (lf 882790193923629082) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1648386740367253582) (lf 6051225688587089690638) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 1187857) (lf 6420178585559972954128) (lf 1187857) (lf 1187857)) (node (lf 1564855) (lf 9371927869829187059758) (lf 1564855) (lf 1564855)) (node (lf 119861130453186) (lf 1157559255793827878) (lf 119861130453186) (lf 119861130453186)) (node (lf 140204310192311) (lf 891820483057057812) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 981886983818403978) (lf 8043681219631762702360) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819292335) (lf 9298276018015710412876) (lf 12819292335) (lf 12819292335)) (node (lf 52232909905995) (lf 747672307484491784) (lf 52232909905995) (lf 52232909905995)) (node (lf 3219847) (lf 945840591525789722) (lf 3219847) (lf 3219847))) (node (node (lf 100617059377319) (lf 9297996769550045495326) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486430125394151096454) (lf 141297579147276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1810593) (lf 127550328307724) (lf 1810593) (lf 1810593)) (node (lf 3359035) (lf 8560181070686570725444) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110510650499205) (lf 3457393) (lf 110510650499205) (lf 110510650499205)) (node (lf 96768768655502) (lf 8043699245025388494892) (lf 96768768655502) (lf 96768768655502)) (node (lf 61028197523471) (lf 141297579835418) (lf 61028197523471) (lf 61028197523471)) (node (lf 1153054011328954544) (lf 7748380186566983991310) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 221205) (lf 7600833256674315042832) (lf 221205) (lf 221205)) (node (lf 12416639145) (lf 9372026952319524274228) (lf 12416639145) (lf 12416639145)) (node (lf 134704470319301) (lf 1157560357318737988) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445145505848) (lf 1098989367538040852) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 52231030431771) (lf 9371657643955939688476) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105533) (lf 9150666042126304673878) (lf 2105533) (lf 2105533)) (node (lf 6241869909) (lf 9002704737087451774984) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 9076545771971115532324) (lf 3244303) (lf 3244303))) (node (node (lf 26940786663433) (lf 7527046293573482151976) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502125765) (lf 17247879180) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241477) (lf 891802890870751244) (lf 15638241477) (lf 15638241477)) (node (lf 3227973) (lf 9076897070334237114436) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13624369291) (lf 3506553) (lf 13624369291) (lf 13624369291)) (node (lf 11879686313) (lf 9298239971626505338924) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 891802894830452772) (lf 7583965263) (lf 7583965263)) (node (lf 13724936103172250681396) (lf 945833994456023054) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14429905031) (lf 7379517363785671557136) (lf 14429905031) (lf 14429905031)) (node (lf 1532059) (lf 9298140900131284402234) (lf 1532059) (lf 1532059)) (node (lf 135804250415303) (lf 1157560357721391178) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114554555) (lf 7748371185964799000602) (lf 17114554555) (lf 17114554555))) (node (node (lf 270361) (lf 7527172387765978988572) (lf 270361) (lf 270361)) (node (lf 178126521434181) (lf 141303619682337) (lf 178126521434181) (lf 178126521434181)) (node (lf 9298154428528259072156) (lf 9076680864566774104072) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3490077) (lf 945846089083928612) (lf 3490077) (lf 3490077))) (node (node (lf 101716168335497) (lf 7527172394363048755240) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560226109437932765320) (lf 909815644944941070) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129453998121) (lf 909834881834975244) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195211) (lf 9076743951245441122378) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 9372062974519473537064) (lf 1417261) (lf 1417261)) (node (lf 8634058124478159274122) (lf 115454224113684) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389533773) (lf 1108019656671526924) (lf 8389533773) (lf 8389533773))) (node (node (lf 113811198713999) (lf 6346364587667236257808) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685058213) (lf 8855364992568851546158) (lf 12685058213) (lf 12685058213)) (node (lf 63228026200147) (lf 909818394999078950) (lf 63228026200147) (lf 63228026200147)) (node (lf 69827109511223) (lf 945846087204503572) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50031738724379) (lf 7379454317788934766616) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 9150512914241415659596) (lf 4228341807) (lf 4228341807)) (node (lf 14564384981) (lf 882780298318807048) (lf 14564384981) (lf 14564384981)) (node (lf 17114783935) (lf 7453376403172240179226) (lf 17114783935) (lf 17114783935))) (node (node (lf 810742502202318980) (lf 7600842271570151194654) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 179226167279687) (lf 1157552656710696968) (lf 179226167279687) (lf 179226167279687)) (node (lf 778329) (lf 945833992576417804) (lf 778329) (lf 778329)) (node (lf 3522857) (lf 8560235097389424853030) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 7379535393577343860780) (lf 7449485359) (lf 7449485359)) (node (lf 120960038027460) (lf 891801247240732698) (lf 120960038027460) (lf 120960038027460)) (node (lf 1648386740299874350) (lf 7748326143371455447054) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 26939175854089) (lf 7895918111459421437968) (lf 26939175854089) (lf 26939175854089)) (node (lf 2023607) (lf 9298276001523035996206) (lf 2023607) (lf 2023607)) (node (lf 64327135158341) (lf 891820489163980868) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050661371592886) (lf 107759522054164) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 51129237069845) (lf 6346391615862070296604) (lf 51129237069845) (lf 51129237069845)) (node (lf 516153) (lf 9150548944137946316878) (lf 516153) (lf 516153)) (node (lf 12765570287955624935450) (lf 945830694041583624) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3416479) (lf 9003056027753991962650) (lf 3416479) (lf 3416479))) (node (node (lf 127004935774343) (lf 8855355976573503766558) (lf 127004935774343) (lf 127004935774343)) (node (lf 48933166964805) (lf 91270269943820) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105553) (lf 738675003700232204) (lf 2105553) (lf 2105553)) (node (lf 3506491) (lf 909834884250943556) (lf 3506491) (lf 3506491)))) (node (node (node (lf 92919001391241) (lf 3178869) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288719401) (lf 9371864818334892130348) (lf 3288719401) (lf 3288719401)) (node (lf 114912858267791) (lf 1107970179386490906) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007157) (lf 9076545759876487626766) (lf 2007157) (lf 2007157))) (node (node (lf 1946361877) (lf 9371720687753653223440) (lf 1946361877) (lf 1946361877)) (node (lf 12416622745) (lf 9150485880549023481910) (lf 12416622745) (lf 12416622745)) (node (lf 990910679573217476) (lf 1044943976006484038) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775456441) (lf 1098993765584617492) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86441664369572614550798350) (lf 7379472334386467536924) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1450145) (lf 9372081014206750490710) (lf 1450145) (lf 1450145)) (node (lf 6241820701) (lf 7305649318299359805448) (lf 6241820701) (lf 6241820701)) (node (lf 3457297) (lf 882795694300626980) (lf 3457297) (lf 3457297))) (node (node (lf 57727112241161) (lf 9150359772062875484200) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 141303753916428) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 90167335747596) (lf 15369543845) (lf 15369543845)) (node (lf 3211591) (lf 9002920943954426413126) (lf 3211591) (lf 3211591)))) (node (node (node (lf 42334217707533) (lf 3391869) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686353) (lf 7379517380278345973806) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 945846092506480676) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028021) (lf 1107963581578461198) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117659959230598) (lf 7822320286348798918672) (lf 117659959230598) (lf 117659959230598)) (node (lf 4094124061) (lf 8855355999663247949896) (lf 4094124061) (lf 4094124061)) (node (lf 14967038163) (lf 115457378861138) (lf 14967038163) (lf 14967038163)) (node (lf 139654889947322) (lf 9076536759274302636058) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 1319065) (lf 9371927859933582409756) (lf 1319065) (lf 1319065)) (node (lf 112713432342661) (lf 725157614459142152) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604059) (lf 909801898902110216) (lf 8523604059) (lf 8523604059)) (node (lf 3490079) (lf 7453367402570055188518) (lf 3490079) (lf 3490079))) (node (node (lf 101716168319113) (lf 8855337967672552390696) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 1044923633766301710) (lf 1663051) (lf 1663051)) (node (lf 1621357445551554600) (lf 909835981346619404) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3359055) (lf 1107996566927294538) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (node (lf 499757) (lf 7600842279266732589100) (lf 499757) (lf 499757)) (node (lf 42336231399437) (lf 141302814277652) (lf 42336231399437) (lf 42336231399437)) (node (lf 200119438671948) (lf 882783596853755918) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 113810124955783) (lf 5829873768000938803216) (lf 113810124955783) (lf 113810124955783)) (node (lf 1499191) (lf 8855392014166615818286) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 1044926383820439590) (lf 6107619411) (lf 6107619411)) (node (lf 65428660084791) (lf 882796790993436692) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 6107389979) (lf 7895981166252251250712) (lf 6107389979) (lf 6107389979)) (node (lf 4228309023) (lf 8855401037858544992332) (lf 4228309023) (lf 4228309023)) (node (lf 14564368585) (lf 1107960283042775048) (lf 14564368585) (lf 14564368585)) (node (lf 1056893) (lf 9002902905366661087258) (lf 1056893) (lf 1056893))) (node (node (lf 1026919682631049348) (lf 9150368773764572102686) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 113812943986823) (lf 1107974028146950152) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827037) (lf 1107963581577674764) (lf 1827037) (lf 1827037)) (node (lf 3309867) (lf 1044926380397887526) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40134926082057) (lf 3162479) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449600047) (lf 7527172396562072010796) (lf 7449600047) (lf 7449600047)) (node (lf 61028331806795) (lf 945844442769276954) (lf 61028331806795) (lf 61028331806795)) (node (lf 7584210993) (lf 7231862345302922264590) (lf 7584210993) (lf 7584210993))) (node (node (lf 82209907429036952849055752) (lf 9371657637358869921808) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639543) (lf 7822320306140008218676) (lf 8120639543) (lf 8120639543)) (node (lf 64327672045637) (lf 945863679390810145) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440393833) (lf 945864778902454292) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127663781805736230924) (lf 7379409283991684235292) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564861) (lf 9298239990318203011150) (lf 1564861) (lf 1564861)) (node (lf 122610245066955) (lf 1107960283042840584) (lf 122610245066955) (lf 122610245066955)) (node (lf 3547567) (lf 9076897047244492931098) (lf 3547567) (lf 3547567))) (node (node (lf 1035923583082487942) (lf 9298140884738121613342) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 57730333745223) (lf 108862456250380) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892581) (lf 909811792090447884) (lf 1892581) (lf 1892581)) (node (lf 3408193) (lf 945863681269973060) (lf 3408193) (lf 3408193)))) (node (node (node (lf 6198790635083801870468) (lf 3211639) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288702993) (lf 9150512896649229615148) (lf 3288702993) (lf 3288702993)) (node (lf 122609439662223) (lf 747687706754334756) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727329415253) (lf 882783599672721422) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 29139004497941) (lf 7527055287578597376016) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622809) (lf 9372026953419035902006) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269854716100) (lf 1157559257941311558) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9445854496202495295672) (lf 1108013059601661972) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 105014032031887) (lf 9371720694350722990108) (lf 105014032031887) (lf 105014032031887)) (node (lf 1614019) (lf 9298276037806919712880) (lf 1614019) (lf 1614019)) (node (lf 14832853197) (lf 7231871349203642138632) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 8560181053094384680996) (lf 3408153) (lf 3408153))) (node (node (lf 89464347826477860678582280) (lf 8855220874082240544808) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035269) (lf 1157509776159227918) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 891803990382395404) (lf 15638257831) (lf 15638257831)) (node (lf 3342663) (lf 9002956972751445442630) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1207006484530167821) (lf 3359103) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1491124) (lf 7600896323561772761134) (lf 1491124) (lf 1491124)) (node (lf 14027448521) (lf 1157552658589745188) (lf 14027448521) (lf 14027448521)) (node (lf 139104664461525) (lf 882790193923571732) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330573028833030774804) (lf 7896134284241535614992) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4094009373) (lf 9150512912042392404040) (lf 4094009373) (lf 4094009373)) (node (lf 14967038151) (lf 127554154250344) (lf 14967038151) (lf 14967038151)) (node (lf 8389566557) (lf 7748380193164053757978) (lf 8389566557) (lf 8389566557))) (node (node (lf 1315079681447624741) (lf 6420223629252828135454) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117111747289221) (lf 725164211529007112) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523604047) (lf 945830695921139720) (lf 8523604047) (lf 8523604047)) (node (lf 3260709) (lf 9002893904764476096550) (lf 3260709) (lf 3260709))) (node (node (lf 6789194545579406164104) (lf 9150503887250951602216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 181425459003467) (lf 1157559254183215118) (lf 181425459003467) (lf 181425459003467)) (node (lf 136904835899561) (lf 1107994367903711244) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391829) (lf 9076843034835289964626) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 11208302727) (lf 3260771) (lf 11208302727) (lf 11208302727)) (node (lf 103365905588388) (lf 8855220876281263800364) (lf 103365905588388) (lf 103365905588388)) (node (lf 6241755205) (lf 738678859909857306) (lf 6241755205) (lf 6241755205)) (node (lf 69826572574799) (lf 1044913185855012878) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7600842263877932630150) (lf 7600761199080276983824) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416639143) (lf 9150548926545760272430) (lf 12416639143) (lf 12416639143)) (node (lf 120410953392339) (lf 91268123050022) (lf 120410953392339) (lf 120410953392339)) (node (lf 13798732086116386258998) (lf 1044926379994693652) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 120409073868939) (lf 7600842268271616311320) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341855) (lf 9298140910026889052236) (lf 8523341855) (lf 8523341855)) (node (lf 16711884953) (lf 7748272096877392019464) (lf 16711884953) (lf 16711884953)) (node (lf 2105597) (lf 909811794506760218) (lf 2105597) (lf 2105597))) (node (node (lf 1324087980348211239) (lf 7379517371482252951582) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 127008023109831) (lf 141296773742604) (lf 127008023109831) (lf 127008023109831)) (node (lf 1826977) (lf 107756703088652) (lf 1826977) (lf 1826977)) (node (lf 3391797) (lf 1107976775717994534) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110510650499207) (lf 3309935) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318524477583) (lf 9298059827641410191404) (lf 97318524477583) (lf 97318524477583)) (node (lf 61029271330891) (lf 1157552657918656538) (lf 61029271330891) (lf 61029271330891)) (node (lf 132506789224625) (lf 8560027918612425900046) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 936836693155233928) (lf 6420241635954756255760) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3825541145) (lf 8855392017465150701620) (lf 3825541145) (lf 3825541145)) (node (lf 119311307530437) (lf 1157552660737228868) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528306077785) (lf 1107994367903711252) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 120958896832669) (lf 8043492070646436053020) (lf 120958896832669) (lf 120958896832669)) (node (lf 2105535) (lf 9372081009808703979598) (lf 2105535) (lf 2105535)) (node (lf 120410684874907) (lf 7453178234893030866952) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 7748380198661611896868) (lf 3244301) (lf 3244301))) (node (node (lf 26940786663461) (lf 9372080983420424912926) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135164195684672269221896) (lf 115459526115340) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892547) (lf 1098962979258581004) (lf 1892547) (lf 1892547)) (node (lf 3522881) (lf 9003056050843736145988) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7379454317793767399558) (lf 3408249) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879702701) (lf 8855419034664868462636) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378728590) (lf 882795695575695396) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 68727597867061) (lf 7748542316153569624078) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282224793) (lf 8043564121643404345360) (lf 12282224793) (lf 12282224793)) (node (lf 12685107355) (lf 9298077849736501100602) (lf 12685107355) (lf 12685107355)) (node (lf 65426781003847) (lf 1044946175029739594) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980467899) (lf 6125057707475405668378) (lf 16980467899) (lf 16980467899))) (node (node (lf 8191210140627843104910) (lf 7895990175650529263644) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1613893) (lf 88521021857818) (lf 1613893) (lf 1613893)) (node (lf 16980353237) (lf 7748515291257270468616) (lf 16980353237) (lf 16980353237)) (node (lf 3522841) (lf 909817292064899108) (lf 3522841) (lf 3522841))) (node (node (lf 92919941079177) (lf 7379517376979811090472) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 1157516373229092878) (lf 128106595131529) (lf 128106595131529)) (node (lf 1108013067185733798) (lf 91266847391756) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3457353) (lf 9076897071433748742214) (lf 3457353) (lf 3457353)))) (node (node (node (lf 43433863553039) (lf 3473791) (lf 43433863553039) (lf 43433863553039)) (node (lf 64325524299813) (lf 9150485876150976970798) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948557) (lf 1098968476816801825) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982748852) (lf 1044919782924828692) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14563877001) (lf 9372080975723843518480) (lf 14563877001) (lf 14563877001)) (node (lf 12685107373) (lf 9150548940839411433544) (lf 12685107373) (lf 12685107373)) (node (lf 1777753) (lf 134148204118049) (lf 1777753) (lf 1777753)) (node (lf 1153060609204125884) (lf 9076545766473557393434) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 160532187676709) (lf 7527046288075924013086) (lf 160532187676709) (lf 160532187676709)) (node (lf 8412634141899923931268) (lf 882794046778015752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967070927) (lf 1098953083654619144) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 891803993067012134) (lf 3211559) (lf 3211559))) (node (node (lf 8560118009301034123400) (lf 9150512894450206359592) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 129207314784459) (lf 90170758299668) (lf 129207314784459) (lf 129207314784459)) (node (lf 136904835670185) (lf 115456103563276) (lf 136904835670185) (lf 136904835670185)) (lf 3359067))))) (node (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 19998818348) (lf 9298239969427482083368) (lf 19998818348) (lf 19998818348)) (node (lf 8043708269824413548682) (lf 141300532297748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9150666052579047833768) (lf 1108013059601661964) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 87420906365067) (lf 981891933633462330) (lf 87420906365067) (lf 87420906365067)) (node (lf 93091568025198314593222676) (lf 9298077843139431333934) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 1157532867514368038) (lf 1728595) (lf 1728595)) (node (lf 69827109511283) (lf 882795691481792532) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 50029859676187) (lf 7379409281792660979736) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091061) (lf 9372062992111659581512) (lf 16980091061) (lf 16980091061)) (node (lf 8120901705) (lf 693629111150673928) (lf 8120901705) (lf 8120901705)) (node (lf 14093889002893308837950) (lf 882790196742488090) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 125905424130181) (lf 6715398556030482104350) (lf 125905424130181) (lf 125905424130181)) (node (lf 1468220762757857351) (lf 1157536164036034568) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967038111) (lf 882783596853706764) (lf 14967038111) (lf 14967038111)) (node (lf 3424553) (lf 909818391576526886) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1368199) (lf 3228009) (lf 1368199) (lf 1368199)) (node (lf 103365905588388) (lf 7527091331768779194412) (lf 103365905588388) (lf 103365905588388)) (node (lf 990906280989769924) (lf 882794047985975322) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1648386740367253550) (lf 6125012664882062114830) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 9346855575561) (lf 7379409277394614468624) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577454263) (lf 9150666020136072118318) (lf 16577454263) (lf 16577454263)) (node (lf 1744981) (lf 1107976778603741222) (lf 1744981) (lf 1744981)) (node (lf 135805189939383) (lf 909834881834975252) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 981886983952621706) (lf 9298086838244058185752) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819292319) (lf 9372081008709192351820) (lf 12819292319) (lf 12819292319)) (node (lf 52232909840411) (lf 882780298318872584) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 9002956948562189631514) (lf 3252619) (lf 3252619))) (node (node (lf 96218610196615) (lf 9371783745845017919518) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466154191170060422) (lf 90162369667084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1777873) (lf 7382138892) (lf 1777873) (lf 1777873)) (node (lf 3391803) (lf 891820485741428804) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92919001325701) (lf 3482023) (lf 92919001325701) (lf 92919001325701)) (node (lf 104465417232526) (lf 8855355984270085161004) (lf 104465417232526) (lf 104465417232526)) (node (lf 100949364644900102929432590) (lf 1157559254988521498) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986913395) (lf 8560036925811680657422) (lf 7986913395) (lf 7986913395))) (node (node (lf 679957) (lf 7895981161854204739600) (lf 679957) (lf 679957)) (node (lf 12416639129) (lf 9372080995515052818484) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771141) (lf 909835987185123398) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955257345633878072) (lf 1107996566926999572) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10551816850933027127310) (lf 6346436651858344083484) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1515697) (lf 9298239994716249522262) (lf 1515697) (lf 1515697)) (node (lf 8389369947) (lf 9076491713382424199176) (lf 8389369947) (lf 8389369947)) (node (lf 3293455) (lf 7305793448880598712356) (lf 3293455) (lf 3293455))) (node (node (lf 57727649128487) (lf 7822194198753371848744) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147973) (lf 134151224066060) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 909817289648668684) (lf 15638241445) (lf 15638241445)) (node (lf 3293509) (lf 7748542346939895201862) (lf 3293509) (lf 3293509)))) (node (node (node (lf 111061010333835) (lf 3187075) (lf 111061010333835) (lf 111061010333835)) (node (lf 11879686289) (lf 9372026947921477763116) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 1157533966891794468) (lf 5436465169) (lf 5436465169)) (node (lf 13724918087124272185396) (lf 9002956941965119864846) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 100066162573446) (lf 8043618164838932889616) (lf 100066162573446) (lf 100066162573446)) (node (lf 1548349) (lf 9371927876426256826426) (lf 1548349) (lf 1548349)) (node (lf 14564384967) (lf 1157552661676752978) (lf 14564384967) (lf 14564384967)) (node (lf 15772377275) (lf 8560027925209495666714) (lf 15772377275) (lf 15772377275))) (node (node (lf 270353) (lf 8855355975473992138780) (lf 270353) (lf 270353)) (node (lf 178126521466949) (lf 141303753916449) (lf 178126521466949) (lf 178126521466949)) (node (lf 1826911) (lf 7748524298456525225992) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 1044925280886259748) (lf 3522845) (lf 3522845))) (node (node (lf 128104447402121) (lf 7600959370658021179432) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262138234951729288) (lf 1157536164438687758) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500509225) (lf 945863679390810124) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244363) (lf 9003056054142271029322) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 106661890015364) (lf 3473761) (lf 106661890015364) (lf 106661890015364)) (node (lf 401453) (lf 9372080988917983051816) (lf 401453) (lf 401453)) (node (lf 1679437) (lf 115459526115348) (lf 1679437) (lf 1679437)) (node (lf 8389533741) (lf 693632409685622798) (lf 8389533741) (lf 8389533741))) (node (node (lf 96217938911371) (lf 6420151563962208682000) (lf 96217938911371) (lf 96217938911371)) (node (lf 16443220149) (lf 9150512897748741242926) (lf 16443220149) (lf 16443220149)) (node (lf 6107603027) (lf 1157536166049300518) (lf 6107603027) (lf 6107603027)) (node (lf 66528440148023) (lf 1044925280483049492) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 3959676955) (lf 6420241640352802766872) (lf 3959676955) (lf 3959676955)) (node (lf 4228341791) (lf 9298086866831360507980) (lf 4228341791) (lf 4228341791)) (node (lf 14564384969) (lf 945830694041518088) (lf 14564384969) (lf 14564384969)) (node (lf 1153061708849987774) (lf 7748524308352129875994) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1026919682631073957) (lf 7895990176750040891422) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 179226167328839) (lf 88519813742600) (lf 179226167328839) (lf 179226167328839)) (node (lf 778273) (lf 1044913185854963724) (lf 778273) (lf 778273)) (node (lf 3162411) (lf 945847188595556390) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228243495) (lf 7527109346167288709164) (lf 4228243495) (lf 4228243495)) (node (lf 120960239378628) (lf 909815645750247450) (lf 120960239378628) (lf 120960239378628)) (node (lf 1974385) (lf 693632415322816526) (lf 1974385) (lf 1974385))) (node (node (lf 82209907356971112272592904) (lf 8043492064049366286352) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16577388711) (lf 9372062977818008420398) (lf 16577388711) (lf 16577388711)) (node (lf 46734814781461) (lf 1157533969039278148) (lf 46734814781461) (lf 46734814781461)) (node (lf 1117028512710705334) (lf 1098986069003108372) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 33537051025421) (lf 6420178592157042720796) (lf 33537051025421) (lf 33537051025421)) (node (lf 516145) (lf 9298122896727891165262) (lf 516145) (lf 516145)) (node (lf 121510733439179) (lf 1044909887320129544) (lf 121510733439179) (lf 121510733439179)) (node (lf 3449251) (lf 9076843004048964386842) (lf 3449251) (lf 3449251))) (node (node (lf 127005875364007) (lf 9298077834343338311710) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 141298384551948) (lf 57729259987013) (lf 57729259987013)) (node (lf 1712289) (lf 747682203089190924) (lf 1712289) (lf 1712289)) (node (lf 3522875) (lf 9002920942854914785348) (lf 3522875) (lf 3522875)))) (node (node (node (lf 110511187435657) (lf 3277173) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719377) (lf 7896134299634698403884) (lf 3288719377) (lf 3288719377)) (node (lf 122609439695047) (lf 1157560354500165658) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727597867123) (lf 7305793436785970806798) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5704458261) (lf 6715398548333900709904) (lf 5704458261) (lf 5704458261)) (node (lf 16711622837) (lf 7896134305132256542774) (lf 16711622837) (lf 16711622837)) (node (lf 1098999269854716114) (lf 1157552660871446598) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905641238745) (lf 1108000964973576212) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10551960982613844549646) (lf 7527046286976412385308) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105521) (lf 9150666044325327929434) (lf 2105521) (lf 2105521)) (node (lf 8389369933) (lf 7453223270889304653832) (lf 8389369933) (lf 8389369933)) (node (lf 3490065) (lf 9002893903664964468772) (lf 3490065) (lf 3490065))) (node (node (lf 57727649128485) (lf 7379481348182792060968) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906183) (lf 88520215658510) (lf 128107668906183) (lf 128107668906183)) (node (lf 1099005867796758692) (lf 1098968476816801804) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3227975) (lf 9076707920249398837318) (lf 3227975) (lf 3227975)))) (node (node (node (lf 42334217805837) (lf 3416479) (lf 42334217805837) (lf 42334217805837)) (node (lf 8855234388183685070992) (lf 7600878309163263246382) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436416017) (lf 1157540563961659428) (lf 5436416017) (lf 5436416017)) (node (lf 136905641205973) (lf 9076897040647423164430) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117659959279750) (lf 7600977371862391160848) (lf 117659959279750) (lf 117659959279750)) (node (lf 8389107771) (lf 9150503904843137646664) (lf 8389107771) (lf 8389107771)) (node (lf 135804116164807) (lf 141301337931858) (lf 135804116164807) (lf 135804116164807)) (node (lf 138554170359994) (lf 7231871359099246788634) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 1319057) (lf 9372026939125384740892) (lf 1319057) (lf 1319057)) (node (lf 125908377215173) (lf 1157503178686709768) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376087583) (lf 9002920909869565952008) (lf 6376087583) (lf 6376087583)) (node (lf 3178789) (lf 7748515307749944885286) (lf 3178789) (lf 3178789))) (node (node (lf 128105521160357) (lf 9298059825442386935848) (lf 128105521160357) (lf 128105521160357)) (node (lf 50033081294923) (lf 1157552657113350158) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361843598065704) (lf 945864778902454284) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3457359) (lf 9076897073632771997770) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 107763146489989) (lf 3162467) (lf 107763146489989) (lf 107763146489989)) (node (lf 368653) (lf 7822203208151649861676) (lf 368653) (lf 368653)) (node (lf 6241755211) (lf 17247879188) (lf 6241755211) (lf 6241755211)) (node (lf 200119438671916) (lf 891790796242714638) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 113811198828687) (lf 6346382602065745772560) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424767508519) (lf 9150539919346505515054) (lf 65424767508519) (lf 65424767508519)) (node (lf 7718232147) (lf 1157552658723962918) (lf 7718232147) (lf 7718232147)) (node (lf 69826975031351) (lf 891803990382395412) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 102815008776331) (lf 8043555118842196099096) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341879) (lf 9150548943038434689100) (lf 8523341879) (lf 8523341879)) (node (lf 16711885013) (lf 639585915219591176) (lf 16711885013) (lf 16711885013)) (node (lf 1056889) (lf 9076689881661633511450) (lf 1056889) (lf 1056889))) (node (node (lf 1368103) (lf 9297942726354516951070) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 1157560353292206088) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827033) (lf 84664140333068) (lf 1827033) (lf 1827033)) (node (lf 3326251) (lf 9003056034351061729318) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1188989885655154697) (lf 3211631) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 7449468943) (lf 8043681230626878980140) (lf 7449468943) (lf 7449468943)) (node (lf 52232104534087) (lf 945840592800858138) (lf 52232104534087) (lf 52232104534087)) (node (lf 7584161873) (lf 7305649321597894688782) (lf 7584161873) (lf 7584161873))) (node (node (lf 97316511015049) (lf 6346436645261274316816) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825639465) (lf 8855355988668131672116) (lf 3825639465) (lf 3825639465)) (node (lf 64327135043605) (lf 945863682545041476) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393817) (lf 1044943972181000212) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 103364831715482) (lf 7526983236581629083676) (lf 103364831715482) (lf 103364831715482)) (node (lf 1564857) (lf 9372026966613175435342) (lf 1564857) (lf 1564857)) (node (lf 14967070931) (lf 6051225685288554807304) (lf 14967070931) (lf 14967070931)) (node (lf 3178761) (lf 7231871364596804927524) (lf 3178761) (lf 3178761))) (node (node (lf 1035927981128999046) (lf 9371927861033094037534) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729259986953) (lf 141300532297740) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925349) (lf 945840589646282764) (lf 1925349) (lf 1925349)) (node (lf 3440961) (lf 9002956971651933814852) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7379382255801213173892) (lf 3252619) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288670225) (lf 9298086849239174463532) (lf 3288670225) (lf 3288670225)) (node (lf 999913480378728646) (lf 1157516374705487908) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 68727329415221) (lf 9076680867865308987406) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 46731190542357) (lf 7600842263873569800208) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 9372080996614564446262) (lf 1531963) (lf 1531963)) (node (lf 1761367) (lf 1157560357452955718) (lf 1761367) (lf 1761367)) (node (lf 17114833131) (lf 134148204118036) (lf 17114833131) (lf 17114833131))) (node (node (lf 122606218076303) (lf 7379481341585722294300) (lf 122606218076303) (lf 122606218076303)) (node (lf 1630403) (lf 9372063014101892137072) (lf 1630403) (lf 1630403)) (node (lf 16980353243) (lf 7453232278088559411208) (lf 16980353243) (lf 16980353243)) (node (lf 3424537) (lf 891802893555384356) (lf 3424537) (lf 3424537))) (node (node (lf 89464347826477860678565896) (lf 9150368779262130241576) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912455598217) (lf 738678859104550926) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781959) (lf 909818389160312844) (lf 16577781959) (lf 16577781959)) (node (lf 3375433) (lf 9076743949046417866822) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 1523892) (lf 8043618181331607306286) (lf 1523892) (lf 1523892)) (node (lf 16174948559) (lf 90167335747617) (lf 16174948559) (lf 16174948559)) (node (lf 139104664330421) (lf 891797393312530452) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10330573028833030774792) (lf 8043708236831480463376) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107757) (lf 9298086864632337252424) (lf 8389107757) (lf 8389107757)) (node (lf 16577716439) (lf 141302814326888) (lf 16577716439) (lf 16577716439)) (node (lf 8389566525) (lf 8560036932408750424090) (lf 8389566525) (lf 8389566525))) (node (node (lf 1315079681447624741) (lf 7379454321087469649950) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 125907840311429) (lf 1157509775756574728) (lf 125907840311429) (lf 125907840311429)) (node (lf 6375989279) (lf 9002956938666584981512) (lf 6375989279) (lf 6375989279)) (node (lf 3309861) (lf 9076680881059448520742) (lf 3309861) (lf 3309861))) (node (node (lf 8560118009301034123428) (lf 9298077839840896450600) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 181425459019851) (lf 1157560353694859278) (lf 181425459019851) (lf 181425459019851)) (node (lf 128108474212521) (lf 945866977925742604) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424597) (lf 1098993765584846930) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (node (lf 103365905588388) (lf 9150368781461153497132) (lf 103365905588388) (lf 103365905588388)) (node (lf 5167947789) (lf 1157515274522755098) (lf 5167947789) (lf 5167947789)) (node (lf 69826572574767) (lf 78072707710990) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7600842271574581174410) (lf 7895909104260166680592) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1515703) (lf 9298122879135705120814) (lf 1515703) (lf 1515703)) (node (lf 981902380739748034) (lf 141298385141798) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 140204444672231) (lf 91266847391764) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 837756402579759242) (lf 7379508360984463310872) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325111) (lf 9150666036628746534988) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 639585921259388936) (lf 1794139) (lf 1794139)) (node (lf 2105593) (lf 9002920919765170602010) (lf 2105593) (lf 2105593))) (node (node (lf 161631296618535) (lf 7527109338470707314718) (lf 161631296618535) (lf 161631296618535)) (node (lf 127007486173319) (lf 10804690956) (lf 127007486173319) (lf 127007486173319)) (node (lf 1810649) (lf 108856348934156) (lf 1810649) (lf 1810649)) (node (lf 3424565) (lf 9076897053841562697766) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110512261111943) (lf 3342703) (lf 110512261111943) (lf 110512261111943)) (node (lf 105015105872015) (lf 9371846803936382615596) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556239) (lf 84669777584154) (lf 61028197556239) (lf 61028197556239)) (node (lf 140753663492304) (lf 7231871352502177021966) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 936845490254913678) (lf 6862963493724590800912) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 8120639529) (lf 8855419039062914973748) (lf 8120639529) (lf 8120639529)) (node (lf 134704738771155) (lf 107762944950340) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955258445950943320) (lf 945866977925742612) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1302559) (lf 8855148809891132719132) (lf 1302559) (lf 1302559)) (node (lf 1548473) (lf 9298239993616737894484) (lf 1548473) (lf 1548473)) (node (lf 14698569883) (lf 7748326140072920563720) (lf 14698569883) (lf 14698569883)) (node (lf 3293453) (lf 8560036937906308562980) (lf 3293453) (lf 3293453))) (node (node (lf 31338833174565) (lf 6420241649148895789096) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485877768) (lf 141301337702412) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925315) (lf 1107970178647539724) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 9076843027138708570180) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379454317793767399556) (lf 3424633) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879702697) (lf 9298140892434703007788) (lf 11879702697) (lf 11879702697)) (node (lf 999913480378695822) (lf 1157532867380150308) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 66528305913909) (lf 909805197436993550) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429708441) (lf 8855220860888101011472) (lf 14429708441) (lf 14429708441)) (node (lf 1548475) (lf 8043735281518988918842) (lf 1548475) (lf 1548475)) (node (lf 119311441748167) (lf 1157552661139882058) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980336827) (lf 7231862351899992031258) (lf 16980336827) (lf 16980336827))) (node (node (lf 1318945) (lf 7379508363183486566428) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 141300800765985) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832803997) (lf 8560172030501967134728) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 9002920925262728740900) (lf 3375389) (lf 3375389))) (node (node (lf 128104447402149) (lf 8855256902879259574312) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035209) (lf 882794047180668942) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 1098969576328445964) (lf 1908841) (lf 1908841)) (node (lf 3490121) (lf 8560235117180634153034) (lf 3490121) (lf 3490121)))) (node (node (node (lf 43433863667727) (lf 3506559) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987297813) (lf 9298059828740921819182) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432081) (lf 1098968477689872420) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982617780) (lf 84669777526804) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 972878685320454280) (lf 5829873772398985314328) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107357) (lf 9150666034429723279432) (lf 12685107357) (lf 12685107357)) (node (lf 8120901719) (lf 141303619682414) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 7305793443383040573466) (lf 2089087) (lf 2089087))) (node (node (lf 99517413531813) (lf 8855211861385427648542) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 1157532865501102088) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114587355) (lf 78066667864076) (lf 17114587355) (lf 17114587355)) (node (lf 3227943) (lf 9002902911963730853926) (lf 3227943) (lf 3227943))) (node (node (lf 8560118009301034107016) (lf 8855392010868080934952) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 120410282221707) (lf 141298250317844) (lf 120410282221707) (lf 120410282221707)) (node (lf 9150666052579048063176) (lf 1098993765584617484) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391835))))) (node (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 19998916652) (lf 9372026945722454507560) (lf 19998916652) (lf 19998916652)) (node (lf 8634004080183119200394) (lf 111061479538708) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052578913616040) (lf 134148204118028) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 96216999387275) (lf 1144046259834699888) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416622757) (lf 7896134300734210031662) (lf 12416622757) (lf 12416622757)) (node (lf 50033618231379) (lf 891803996489564198) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440377431) (lf 891802890870751252) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 3959660571) (lf 6346436649659320827928) (lf 3959660571) (lf 3959660571)) (node (lf 16980091053) (lf 9372081006510169096264) (lf 16980091053) (lf 16980091053)) (node (lf 5973286937) (lf 738665108095467528) (lf 5973286937) (lf 5973286937)) (node (lf 14093889002892771967038) (lf 9002893898167406329882) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 99517413499013) (lf 6862972508620426952734) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468220762757857351) (lf 945844441561317384) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587343) (lf 891790796242665484) (lf 17114587343) (lf 17114587343)) (node (lf 3457321) (lf 9002920926362240368678) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1630343) (lf 3309929) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 8855256905078282829868) (lf 1433647) (lf 1433647)) (node (lf 114362968260804) (lf 882790198017556506) (lf 114362968260804) (lf 114362968260804)) (node (lf 1648379043718479918) (lf 7231817309306648477710) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 26939175854093) (lf 7526983229984559317008) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499303) (lf 9298239972726016966702) (lf 1499303) (lf 1499303)) (node (lf 48933972369477) (lf 1157560355305472038) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144050661371723990) (lf 945863679390810132) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 15944730714125) (lf 9372026936926361485336) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325175) (lf 8855392031758801862734) (lf 17114325175) (lf 17114325175)) (node (lf 50033349713947) (lf 891787497707831304) (lf 50033349713947) (lf 50033349713947)) (node (lf 3318163) (lf 9076743924857162055706) (lf 3318163) (lf 3318163))) (node (node (lf 127005338443943) (lf 7600959365160463040542) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466157489704943750) (lf 90170758299660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2105561) (lf 134148203380748) (lf 2105561) (lf 2105561)) (node (lf 3440955) (lf 7748542345840383574084) (lf 3440955) (lf 3440955)))) (node (node (node (lf 110511187370117) (lf 3506545) (lf 110511187370117) (lf 110511187370117)) (node (lf 855780697969049742) (lf 9150503889449974857772) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858300615) (lf 1107970178647597082) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679251) (lf 747675610851360782) (lf 7852679251) (lf 7852679251))) (node (node (lf 679963) (lf 8043555114444149587984) (lf 679963) (lf 679963)) (node (lf 16711622839) (lf 8043618185729653817398) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206597) (lf 1157536168196784198) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554793) (lf 1044950569250865172) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551960966121102983182) (lf 7379454319987958022172) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1515681) (lf 9372026971011221946454) (lf 1515681) (lf 1515681)) (node (lf 6241869853) (lf 6125057697579801018376) (lf 6241869853) (lf 6241869853)) (node (lf 3408145) (lf 7748515306650433257508) (lf 3408145) (lf 3408145))) (node (node (lf 31338833174537) (lf 8043555127638289121320) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 141303619682316) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 945846087204503564) (lf 16443547845) (lf 16443547845)) (node (lf 3342661) (lf 8560199086184591867974) (lf 3342661) (lf 3342661)))) (node (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686381) (lf 9298276000423524368428) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 909817295487451172) (lf 5436448841) (lf 5436448841)) (node (lf 13724936101522781667380) (lf 9076743918260092289038) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 117658348617862) (lf 7527172381168909221904) (lf 117658348617862) (lf 117658348617862)) (node (lf 4094124085) (lf 9372026955618059157562) (lf 4094124085) (lf 4094124085)) (node (lf 122609976631495) (lf 115456103563297) (lf 122609976631495) (lf 122609976631495)) (node (lf 139654890078426) (lf 738675008666370074) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 1319071) (lf 9298077833243826683932) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 88519812939784) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087639) (lf 891787500392595464) (lf 6376087639) (lf 6376087639)) (node (lf 3359007) (lf 9003056033251550101540) (lf 3359007) (lf 3359007))) (node (node (lf 97318121808009) (lf 7822320299542938452008) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769480) (lf 945844441963970574) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621361844068098120) (lf 1044942872669356044) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3293515) (lf 9076843030437243453514) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (node (lf 3020201997) (lf 6862972516317008347180) (lf 3020201997) (lf 3020201997)) (node (lf 5436448843) (lf 115457378631700) (lf 5436448843) (lf 5436448843)) (node (lf 7583932461) (lf 738668406630416398) (lf 7583932461) (lf 7583932461))) (node (node (lf 113810124955787) (lf 6862873421732043227152) (lf 113810124955787) (lf 113810124955787)) (node (lf 16443154597) (lf 9298086850338686091310) (lf 16443154597) (lf 16443154597)) (node (lf 7718215763) (lf 945847192018108454) (lf 7718215763) (lf 7718215763)) (node (lf 69826975260759) (lf 90167335747604) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 6107160603) (lf 6862963498122637312024) (lf 6107160603) (lf 6107160603)) (node (lf 8523341883) (lf 8855392030659290234956) (lf 8523341883) (lf 8523341883)) (node (lf 16711885015) (lf 74774172762120) (lf 16711885015) (lf 16711885015)) (node (lf 2105473) (lf 8560181047596826542106) (lf 2105473) (lf 2105473))) (node (node (lf 1026915284316102788) (lf 8043564129339985739806) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 118211393167559) (lf 141296371875848) (lf 118211393167559) (lf 118211393167559)) (node (lf 729121) (lf 78072707661836) (lf 729121) (lf 729121)) (node (lf 3195179) (lf 9002956955159259398182) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40133852274697) (lf 3309933) (lf 40133852274697) (lf 40133852274697)) (node (lf 3154436111) (lf 7600896322462261133356) (lf 3154436111) (lf 3154436111)) (node (lf 1695823) (lf 1157536165243994138) (lf 1695823) (lf 1695823)) (node (lf 7584211049) (lf 9002704740385986658318) (lf 7584211049) (lf 7584211049))) (node (node (lf 82209907429036952849072140) (lf 8855148803294062952464) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655849) (lf 9372080992216517935150) (lf 3825655849) (lf 3825655849)) (node (lf 64327135158293) (lf 909834887673495620) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144050110474928310) (lf 1107993268392067092) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 85837127663781805736280084) (lf 6641539521041959993372) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 466993) (lf 9371909873022863589454) (lf 466993) (lf 466993)) (node (lf 14832853203) (lf 74774172827656) (lf 14832853203) (lf 14832853203)) (node (lf 3482023) (lf 1098962979259269146) (lf 3482023) (lf 3482023))) (node (node (lf 819750800968704134) (lf 8043708244528061857822) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 40136939708425) (lf 107762944606220) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445732885817342951584) (lf 882790193923571724) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3350935) (lf 9076707919149887209540) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261177481) (lf 3342709) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703087) (lf 8043708252224643252268) (lf 7583703087) (lf 7583703087)) (node (lf 113813078204559) (lf 747687700647411745) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306159701) (lf 7453367389375915655182) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5704491029) (lf 6862972500923845558288) (lf 5704491029) (lf 5704491029)) (node (lf 12416524441) (lf 9150512902146787754038) (lf 12416524441) (lf 12416524441)) (node (lf 1098997070630109380) (lf 108862456578118) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445854497302812229816) (lf 127550731649044) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10671579279) (lf 8855211860285916020764) (lf 10671579279) (lf 10671579279)) (node (lf 2105505) (lf 9298239996915272777818) (lf 2105505) (lf 2105505)) (node (lf 8389369885) (lf 7748371176069194350600) (lf 8389369885) (lf 8389369885)) (node (lf 3522833) (lf 9076680879959936892964) (lf 3522833) (lf 3522833))) (node (node (lf 57727112224777) (lf 7600842277067709333544) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125705) (lf 141296773791758) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577798375) (lf 1107975676205760524) (lf 16577798375) (lf 16577798375)) (node (lf 3260743) (lf 8560235114981610897478) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1206988891270283277) (lf 3441021) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 12550856885) (lf 7896026214343152943150) (lf 12550856885) (lf 12550856885)) (node (lf 7583965201) (lf 1044925280483049505) (lf 7583965201) (lf 7583965201)) (node (lf 136905641205941) (lf 738675003700232212) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1253401) (lf 7896125277042280857616) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 9298077857433082495048) (lf 4094074909) (lf 4094074909)) (node (lf 14430134471) (lf 1157559258746617938) (lf 14430134471) (lf 14430134471)) (node (lf 139653681987770) (lf 7305658335394219212826) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 1351717) (lf 9372080982320913285148) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 88519813005320) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523604055) (lf 9076707886164538376200) (lf 8523604055) (lf 8523604055)) (node (lf 3195173) (lf 8560172046994641551398) (lf 3195173) (lf 3195173))) (node (node (lf 128104447385737) (lf 9371846801737359360040) (lf 128104447385737) (lf 128104447385737)) (node (lf 1486237360290627659) (lf 88520216395790) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 128108608430249) (lf 108859033698316) (lf 128108608430249) (lf 128108608430249)) (node (lf 3277139) (lf 1044950569653698642) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 9597689991) (lf 3195235) (lf 9597689991) (lf 9597689991)) (node (lf 4094009381) (lf 7895990184446622285868) (lf 4094009381) (lf 4094009381)) (node (lf 5167996941) (lf 141303619682324) (lf 5167996941) (lf 5167996941)) (node (lf 200118633070636) (lf 909805195020632078) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 6420178585566483398790) (lf 6420169578360718196752) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65425170161703) (lf 9298113871936450363438) (lf 65425170161703) (lf 65425170161703)) (node (lf 7718264915) (lf 91266847391777) (lf 7718264915) (lf 7718264915)) (node (lf 13798732086666477846614) (lf 909818389160312852) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 120407194820747) (lf 8855211858086892765208) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228243487) (lf 9298122895628379537484) (lf 4228243487) (lf 4228243487)) (node (lf 14564368537) (lf 6124958618387998687240) (lf 14564368537) (lf 14564368537)) (node (lf 1056881) (lf 7748542322750639390746) (lf 1056881) (lf 1056881))) (node (node (lf 30239724216359) (lf 9371729702649489375262) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497927) (lf 78067540279308) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827025) (lf 90162369560588) (lf 1827025) (lf 1827025)) (node (lf 3359023) (lf 9076843010646034153510) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1188989886728896521) (lf 3244399) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 61026049777679) (lf 8855337969871575646252) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556295) (lf 1157540563290570778) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584161841) (lf 7453223274187839537166) (lf 7584161841) (lf 7584161841))) (node (node (lf 114908697059465) (lf 6420223621556246741008) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825639449) (lf 9150503893848021368884) (lf 3825639449) (lf 3825639449)) (node (lf 102762974726248130400632852) (lf 1157540566109143108) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440295513) (lf 108859033698324) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 120957017759898) (lf 7600770212876601507868) (lf 120957017759898) (lf 120957017759898)) (node (lf 1564849) (lf 9298276019115222040654) (lf 1564849) (lf 1564849)) (node (lf 14967070923) (lf 6125012661583527231496) (lf 14967070923) (lf 14967070923)) (node (lf 3211529) (lf 7305658340891777351716) (lf 3211529) (lf 3211529))) (node (node (lf 1035927981531652230) (lf 9298239963929923944478) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259970569) (lf 111061479538700) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876163) (lf 1044919782924828684) (lf 1876163) (lf 1876163)) (node (lf 3473729) (lf 9076743947946906239044) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7379454313395251101828) (lf 3277175) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7583703081) (lf 9371873825534146887724) (lf 7583703081) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 882795691481792545) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 64329148440629) (lf 7748524301755060109326) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 46732801155093) (lf 7822203192758487072784) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124059) (lf 8043681238323460374586) (lf 4094124059) (lf 4094124059)) (node (lf 65426915254355) (lf 945866983227408458) (lf 65426915254355) (lf 65426915254355)) (node (lf 17114833115) (lf 135247849963540) (lf 17114833115) (lf 17114833115))) (node (node (lf 12819095695) (lf 7527055294175667142684) (lf 12819095695) (lf 12819095695)) (node (lf 1663171) (lf 9372081028500401651824) (lf 1663171) (lf 1663171)) (node (lf 14832853149) (lf 7748380183268449107976) (lf 14832853149) (lf 14832853149)) (node (lf 3473689) (lf 7748542328248197529636) (lf 3473689) (lf 3473689))) (node (node (lf 97318121824421) (lf 9297942731852075089960) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906181) (lf 1157515273717448718) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 945847186716147724) (lf 16577781927) (lf 16577781927)) (node (lf 3408201) (lf 1044943972583931974) (lf 3408201) (lf 3408201)))) (node (node (node (lf 25840603766799) (lf 3408255) (lf 25840603766799) (lf 25840603766799)) (node (lf 1523894) (lf 7600959373956556062766) (lf 1523894) (lf 1523894)) (node (lf 14027448465) (lf 90168611422244) (lf 14027448465) (lf 14027448465)) (node (lf 134705544077493) (lf 909811792090447892) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 84628054252200188107194376) (lf 9372026932528314974224) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107741) (lf 9371873840927309676616) (lf 8389107741) (lf 8389107741)) (node (lf 16577650887) (lf 1157559260223012968) (lf 16577650887) (lf 16577650887)) (node (lf 14020102025498824769596) (lf 747682207921127450) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 160531650773029) (lf 7600815249972386922526) (lf 160531650773029) (lf 160531650773029)) (node (lf 8412670172896167502018) (lf 738678858701897736) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523603999) (lf 9076743914961557405704) (lf 8523603999) (lf 8523603999)) (node (lf 3326245) (lf 7748524314949199642662) (lf 3326245) (lf 3326245))) (node (node (lf 8560081976655523119240) (lf 7896134297435675148328) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 120410416455883) (lf 88521021014036) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803273) (lf 111058056986636) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490133) (lf 1108000964973805650) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1171591) (lf 3342691) (lf 1171591) (lf 1171591)) (node (lf 11812577444) (lf 9297942734051098345516) (lf 11812577444) (lf 11812577444)) (node (lf 114912724082885) (lf 747686059164614682) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856700463) (lf 1098956382188765198) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7600842271574581174406) (lf 9371648630159615164432) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16577405111) (lf 9371909855430677545006) (lf 16577405111) (lf 16577405111)) (node (lf 117661972979906) (lf 1098969576328445985) (lf 117661972979906) (lf 117661972979906)) (node (lf 140204444672183) (lf 1098969576328445972) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 981871590655615114) (lf 8043618169236979400728) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819325103) (lf 9298239989218691383372) (lf 12819325103) (lf 12819325103)) (node (lf 51133398278219) (lf 693629111150739464) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105585) (lf 9076707896060143026202) (lf 2105585) (lf 2105585))) (node (node (lf 161631833489447) (lf 8043618172535514284062) (lf 161631833489447) (lf 161631833489447)) (node (lf 8486466157489772093634) (lf 17247141900) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1810641) (lf 111055640625164) (lf 1810641) (lf 1810641)) (node (lf 3522869) (lf 7453376426261984362564) (lf 3522869) (lf 3522869)))) (node (node (node (lf 84122371432581) (lf 3375473) (lf 84122371432581) (lf 84122371432581)) (node (lf 855780697969049742) (lf 7600977387255553949740) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61029271330887) (lf 88521021702170) (lf 61029271330887) (lf 61029271330887)) (node (lf 140753663492272) (lf 7305658328797149446158) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 7674638256168252850312) (lf 7379472327789397770256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639513) (lf 9150666023434607001652) (lf 8120639513) (lf 8120639513)) (node (lf 121510330785989) (lf 141300398407748) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955258445950943288) (lf 1044946171204288532) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 34636696870927) (lf 9150296715071022415900) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548465) (lf 9372026969911710318676) (lf 1548465) (lf 1548465)) (node (lf 14698504347) (lf 8559982879317617229832) (lf 14698504347) (lf 14698504347)) (node (lf 3326221) (lf 747687705479266340) (lf 3326221) (lf 3326221))) (node (node (lf 22542605918217) (lf 6862963506918730334248) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 141302814277644) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128658297356482) (lf 747687700647411724) (lf 128658297356482) (lf 128658297356482)) (node (lf 3178821) (lf 1098986069003452484) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 11879702673) (lf 9371927868729675431980) (lf 11879702673) (lf 11879702673)) (node (lf 999912930287337614) (lf 891802890870751265) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727329169461) (lf 9076707889463073259534) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429905049) (lf 9371729694952907980816) (lf 14429905049) (lf 14429905049)) (node (lf 12819325083) (lf 8855419042361449857082) (lf 12819325083) (lf 12819325083)) (node (lf 135804250415315) (lf 141300801060938) (lf 135804250415315) (lf 135804250415315)) (node (lf 17114685659) (lf 7305649328194964455450) (lf 17114685659) (lf 17114685659))) (node (node (lf 270367) (lf 8043618171436002656284) (lf 270367) (lf 270367)) (node (lf 1459212463857270853) (lf 141302814277665) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353229) (lf 882780301137838088) (lf 16980353229) (lf 16980353229)) (node (lf 3391773) (lf 9076707901557701165092) (lf 3391773) (lf 3391773))) (node (node (lf 97318121824393) (lf 9150404808059149271080) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443769540) (lf 891801246435426318) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642313) (lf 1107976775717404684) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539273) (lf 945866979804856394) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1215997190170869775) (lf 3539327) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 11363464596172608667668) (lf 9371846805035894243374) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16174948553) (lf 1157559255659610148) (lf 16174948553) (lf 16174948553)) (node (lf 1117027413064843444) (lf 1098962979258581012) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 1269787) (lf 6346382606463792283672) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 9298239987019668127816) (lf 16980091067) (lf 16980091067)) (node (lf 5973385289) (lf 141303753916526) (lf 5973385289) (lf 5973385289)) (node (lf 69826975227999) (lf 7453367395972985421850) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 125905692598437) (lf 9297933719155262193694) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 891801246032773128) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14967070879) (lf 693632409685573644) (lf 14967070879) (lf 14967070879)) (node (lf 3260711) (lf 9076689888258703278118) (lf 3260711) (lf 3260711))) (node (node (lf 3959808045) (lf 8855401018067335692328) (lf 3959808045) (lf 3959808045)) (node (lf 129207314800843) (lf 91270269943828) (lf 129207314800843) (lf 129207314800843)) (node (lf 9150666052579048063144) (lf 1108000964973576204) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3473755))))))
set_option maxRecDepth 524288 in
private def p35107 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30748578c3aa163286c30d8a1107ee284a825d0a50b421664327854106ae2a842df501d954216842cc864f0a8240741ab90a50b7d4076550864f0b4216642a08357214a42c438d87190dd20b542e185c7209633dc80e8cf4a0970b542e58343069a08740ca833b0482171c8598cfd0c8e405c82550b38b860d241a681950b9607d438f871d0c5e08c455289d3143e1794541836914f142c60ca871f069a0d241a18ced0b7e172c2e18c6d03ea087467290af8382084431789c8a14b193c8528c3701863042852caa10e361c6437482d50b661c74852867b20b209e40638ba3206e307410a90aba156080a856c211215705ec854d0830f19429e0638c42a14b429432380c71889429616a85b110321c943c880c7206e0822851c0190019428600c81faa13f20143f8509d8b62206c3f7c8390fdd426e1e285fca13308c410250978b6242563bd8867102d424e0e08178a12308dc0d0508f99fe10dc66a508d875a0e22327caa10e361c6437485390c9d422e20b905ca113130c33c508390ca1db282ed07f07e51c9e80987e4807700ec05f464f85aa14743278cdf2062081c3c987270fce41a41f95031842a2f0a4ebc5ab0b4210a2327c64f05aa14744eb501f8d2a2ab2803c2ab0d55400e3468b3893af407c2d989d720b2065419d834d048240c42ea85cf0462401c3c987270fce420c8018ccd20ba334a841cce119ba4176317905ca063065419d834d048216cc1a683430462401c81887930e4e1f9c1f98221143d416638e871b051e19ea822c81d201b41241fa49d78b66065419d834d048208c480387910e4a206480690310b9e42044eb500da00e1e4c39387e704620d0c1a6821d032a0cec12083f3143f1c7c38d9059143d2a5e40c903a8c9f0cec0ca834d04820b541ac851d0b5616842df90450c9e17142e18423201a420c1a1834d043a1c7c38d8a9718d1421e208908587e641b41b05083a00e2a5482fc793209320143f3500d86860d3410e871f0e36317454bc2312019193e0ca833b069a090428e9057152e08c480387910f261c9439388190fce420454a905f0b8e193c824508198d2070466e505f98ba070465d4a978a3a17242e58231200e1e443c987250e4e20643f3864f19c2330454ac41107e5193e38e871b0e3240ec54a8aab0b62417c32786a709362a5a54ac71d0e3242042d8905f0ca61a9c24d8a94a10319342d8505d8e3e1c7438d905ca0ff1f9c2d887271039275e0ca833b069a090438f871b06920d0c10e81f50462274c4eb860d1379412663f81c119ed41161ac85bf19be0b5428e871d0e3241240ca871d069a0d241a18cff208a0fcc2088cbf0b96171c2e1821d18f207d467e8cf504221acc0e089caa08b33fc3f287e70e4a1c9c40c87932076412c2e48cfc95431c6c38c860915424114375507da0c209da83dc43720f30fd483bc38d20eb40f43f15073882241c61f9836520db1f8482dc8650f7d4116822851d032a0cec1a682410b7216d482d906720d20fcc3f187230ef641b2837c71d0e3213b4353506d869a1c7c38e8343033e06e42ff8cf50382072c63c8b8f001e41ae110818ea0d3105c5e15067852609da82dc51d20b609da832c1b90339418e2d585a70b320d3c1a4802709de0e941d380eb01da116c047800d008e03f282dc23120b61c8c3bd90618526068282dc78f0fc608141f990598e3e1c6c3078611154d41162d085990a82065419d834d048216e42da871d0e32337c11890452062412627886a6a06340c4671504590321c943c88205042a2ee2818c71f0e3a1c6c2d585a1069a0d0c81d8ce10cf219ec2618423051e31a410e900d8422284450fca1f0c16286a550c6090b7216d438e871b0e320b54372900d0d522a8466f8ce3200e1e343c887210e4a1db440c903b19c219ec13c828f208631a2550c5b505aa0cec2dc87190e3a40343549045032a0d34120871f20924164118900720ae1e3c3c8879303721c8c39287270bfe20d440c87e7154240c482d905f8e3e1c7438d8d0119f218bc82ec5b1154a1934553505ba07633dc812862f19a610dc31350598186305282bc231200e2a8e3c787230ef60672550c71f0e322a84551861b07e9415600f800ca09316d416a871d201a1c6c33d828f20921c943c8904aa0a70864828c417209f049c039504d802e0032825d007040e084463c50498ee216d438d871d0cf609e433c85b90e321aa482490431901412640c87c30ee216c43249043094a31b42618c5d208f10441b250458e3a1c6c626903704121e343c887210e4a1db440c903b188a19ec13c828f183a410e108817aa07719142d85029a0160822806c5b50e361c74137867b05260b54814900d055640ea820c5b1071a40fe40b903d90ce1f2a81dc23119fe19142d8881917861c9410a90398f22081a81bc231188540d62d89015041140ce42a8790a063149c80d502f9886337c2938ceca01b0a4c16a900d041140b63228725205720642d85029a02233f2813c7230ef60682812c5bd204713bc25150218c1e18445a7501f90321c943c89006a03b401c3239016a03733bc6788ced0c8a406680390178b6240563c8901390aa2062808c231201f401c806c1a120171e3c804c8670ef5401e1188208a00b08c40d05003886e0fd2800cced046232427ffc46b04ae178c31c4ffd8b56169c7fdc38f07bd) (ReplayFast.packedGroup 6 0x2d1a8dac7190e3e221c525837b00d2013447b51b3a2da46942e491b19496181c8bf51af8572058428480d301e5306660c8c16a3271c7438c85d72325422638e871b21111ed63da8330a35b45fc52551ab8b8617f28d4c71f0e320d3419d8075045e08fc55447f782c603dc05987558eaa217c3a447318e621fda8d3c2351939469638f87190b5616841a7834d068610941fe806100c60fe45a880bd0272447459a88f712da26e403c810517a5468e43191a190221d628cfc3ad1986136c65b518b8bc6462a8cecccd19ba10dc67a5193855a1aa2099c2f70265460e15c86c496fb460c5be8cad076a32ea01ec5fd007a17fa8c6c71f0e3246342ef9192a31b1c7c38c918d160145c62f091708e971d5442f880a8e5f1cbc3a5486f90ea1d9a3fac86f0fe9466e044800c90a7219c429519985261a6a8cbc1db2321465638e8719230b13dc353518396fa0edc8c1517f8e3e1c6c38c917f230a2d5a8a2c173228a0d8a8c9c5e5140d46462e48190a31f330c2088ce2a31b17844f7518b80622e2a8c4c71b0e321c745ac871f16ae16ac2d383e9160e177c0178b8aa30f2abc30f8b3aa30b183c534517f8e3e1c648bf5183875e33328c0c71f0e3a181438c8b55124e281c58085e500662e2a8bfc60b0c2229928bec71f0e3a16ac2d3834d069207cc1f085d30bf945ee34385b0a2f30f6c1bd517786ca45d68a28178a2e71c7c38e85d303ca17fa399c7330e9d45c60168b8aa2df40fc2d850398b620b5481c516d8e3a1c6c33d516b803e02fa87dc5ab0b4e0d341a4803d21f545a601481fa9643171438f871d0ba607742ff4a4b86860d3438c871f16421c6c592860d0442292a393c5b10e4e0fc28b3d1390435459602f80210019458e1b09161a28a05da5c0c72f1085181e1a683430439181630385b30c092df65c08b7d075a2e2a8afc6c5077e21843edc8450fb54576009915b802207f2826c34d069207d40fd800f20994566399878aa2af07bc0c74ad38e3a1c6c2e3867894531c6c38c8ad50e3e2b4c3068a2922ab0d341a18220a2a7018c006472d81661d24396875501e945461c5914f86c6453682d87c890d721b4435514ba02e081a8a4c3650f8e1ddc0bd5147a182067a8a2c7750f8b20143e245ef8bde16fa437c85f10dd450e02f9054983330643598c12a2830d843dfc5b10f7e44fe4328814a27b169c1a78349003203f289dc2e304ed44e62e49058a26f017c092513585c60472899c14f023d42162099084a2631de439ac8650e6944be38d87190dce14f432750b38f0642cc1c5512d869a0cec0148023047d44ae1a6833b004a007c11f512989de0e9a893c027074d449602f800ca24709f40bd4c15982a03146764115864204540ad512184c605f40f9511f8e2a13f42b38590874f0d541d3511188f2444288ec33b0b32056a2a1c7110a86446e2c8870521fa201a88cc49f0a81445e12d8220a2230d9c1f0510586a611cc2bd9111220a16bc1fb851306fd44565d78bb106a1444e2cc859b06a1190e38f8642a22315442a9837e97fb2ff45fd8350a21f1ecc19850158b624054102510d8c5e189a882c473220a16ba4d3c3f7085126264d3807b00f226224d3c9a700ee29da885c1f303fa174c0db510986a60df287fd0ff0661441e3b182d90e621eaa882c3c308ad440e3998812a2031cb442e480f8e62203c2c850ff8f6243f643a8872a1f707ec01483e6a1f3317462c8350a1ef170c1be50f585c243ce1508276a1e317ec36950ef84c60c040be90ed97522e9c1a850eb84c60c04874c17d04351e7642f879ca1cf174c2df50e58b96108a871c55f0df5417e1f8905f040d43861508350a1bf10e47d050958b6242540ce50dd8106436e3a187cca1b3020c3be874390aa1d0a3d1c8750f453d962e88f64873f0d541cf47098e221c2286bc86d0ebd1ede38b86390662210c42287b6a1ab1c4c38b86148ff716443fd8875100d434e6cb828f1b4d43462e485be8fd721d43f550cf8f1a20ae432882aa19b417c1f947218f1a1c844158618a1971c844158612a1931c7c38d87191676187459950c7869a0d0c0098224a08b41141c447d1900a1f4281cc8190e4b1c9481c50c5845e0822861c19d02f2430684187789853030c60447958e3e1c7461447298e521e5285fc79506c21ca43e350bd87ea42ee82f8208a17341d41c450b78e521e0a85ac783071a42ce39487d28e83219c3a050af89de009c07650a5801e063a830c4391525412e38f871d0bfa17fc1d481b907120674822c7d1100a1e0281bc3a9075a0ed46618b9500220dea80ec0110019406e1ac83ad076a330c5508b94a0031c7c38e85e30bca2b42614c5e30bca2d0a550c01120992a4e82285b08e4721543f2464f8e361c6455086e715421c6c38c864f214a407482586e90e46310c0638cec8eef1ca43bb472385aa2a4c0ca900106760d34120871f06921c8c2e085c919ca07d4636862f0382274a391c195200208243c787230ef61c7438c901b20c21aa2549c19506760d3412082d50b4216642a0871f0b4e42bc26490370b8a08c40638c45185230ec255862f152542c60638c1ca06f065419d834d048242c432385b1018e206481b8c1d0e4a08443c88202a1630d0c1a6821d0462287c858821118fd42c638f871921622882857c5c10b92031c1a1834d043a0d240ca81f50e3e)) (q (ReplayFast.packedGroup 6 0x304a2b8c5ab0b4210b41ba908888d30d548114145869a0d0c8b3846900c20512234c253069a0cec2348145235a0ff41fc82450b420d0c1a7813901561c6c38c857112de18344a94571869e44742d5834d017a02ac38d87190ae2183447d8aaf1676019c03d8b9a8ae302ac38c8a571442260452f861f020a310a0a2c5ab0b420512234c34d0686459a232c10b020626d21bec5c70b7d0cb6196889f00da232a196c06900d6254a055c71f0e3216841a78343015604ec4b64311878e0152184c34d068643a208bcc2f082e2e8a056c49b099502ae055871f0e320d341a483430676089453280ad042243b2056c7190e3e0d0c1a680ab044a085453240ab822e02b400780ab0e561fcc38d87190e3e2d5c2a7871d16aa16ac2d0834d06860a14216835b06ce172c59f86590a0212e406a892700a241aa142ca4b069a0d0c110917e8503172c1be42538b5616841a6834300c605361108145885246b208bc16f01561cac3cd871b0e321c7c5ab82f70e3a2d5408b814d028a2b0c32d82b905010536056800f0e3e1c64443871d16aa16ac1a7834d231a18145df8019024e015c61d912501790516056800f0e321c7c443817d03b629940a280170299051638c871f0b560d3c1a680bd11ee019c5d691a9173504ce2789006822f02b42d5834d069e1c6438f871b16ae153c0b080ab0e561d7c099871d16aa0bdc3cd816f028a2b0c08b88f7017a455438c871f015a005c0078887029b16ac2d0917f149610a40a3c0610019045e38f87190146019c08b8a64828b196c15c8284822f003c0be8057227a0172056c71f0e3202ac3958117167e16ac1a6834f018223dc3af85a70692051c07e892701a62b0c0a280ad07d20d9c525806922fe2da40be802d140d051638c871f069e0d242d380fd124e034c56185ab069a030447b8b01230205140be806714c9051e38c871f0b560d341a780c111ee1c6c5ab854f02c216840998069149610b41b38b010e321c7c2d5834d069e030447b85a7069203f45b8802f124d045e38c871f0b560d341a780c111ee1fcc3af871b16ae153c0b0871d16aa168432c8501022e04cc25c806906b610b452541178e3e1c642d3834f0692035408b41458e321c7c2d5834d069e030447b85a706922da4017811781fa249a056cb210e321c7c2d5834d069e030447b80ab0e561d7c38d8b5705ee153c0b080ad06ce292c0348131175a03fc32740ad8b4e168489c84d281571c6c38c871f16ae058438e8b550e1e16ac2d385a1069e0d343a9885b01562b0c05689270a120afc07a80f3005603540608b3f11ee00b40178a07160205140be8a65028e0fa408b84d2828f0d9c3088a4a828b1c3c1a6834906860a440fe81178c96177436240ad90b61c6438e871f16aa1c3c2d5834f069a02b45a384fd022e23dc06091b7009601345038605057a2efc60986c3024e051a08bc7190e3a1c7c5aa80ad168e02ac561814d028a0af408b8a06828b1c6438f80ab158602b45a387b302c21c6c38c871f16ae0bdc387885b0e3a2d5427e814d066220242d3834f06920d0c07e8117028a003c8d982910c961b120a2d13d069e0d242d380fd01461c6438f888700ae003438c871d0e3e2d5427e871b16ae153c0b0870f0b5616640a289b90ae20c5c2c88aa908d211945258b35234a02441fc83c708ad051638f87190b320d3c06d8a2906120c445738aa9011a045208bc34f0692169c07e802b227a1c6438e871f16aa13f440487470e362d5c2a78161110e1c3c0288045160211b42c8911f016215c45a880751372447408b800c815b1c6438f87b30e362d5c17b81610e3a2d5438780dd01be26e451482b306260cc438c871f01562b0c3b481610e3a2d542d585a7069e0d341a480fd015a053447b804b017a46dc302807518262efc0938144829b1c7c38c825504a6281c8758a64815b1c7c38c804d00a223dc12a8a0681571ecc3b487530e361c6438f8b5705ee058438e8b550e1e16ac1a7834d057246bc49380ad0b1613f45a380dd01be26e451483130662053403a80bd11ee02ac38f8719065a029c0a680dd137102ae38c871f0e3a2d540568505160213f45a3858b0ea646bc49382b90f661da438d8b5705ee058438780dd01be26e451483130662053412a80ab140e01445b440ad8e321c7c38e8b550ea646bc49382b90e362d5c32d827910b61d1c0b088870e1e169c1a783490d8a1f5c06c80fd227a2cfc01591b3001a46d48db88f7232e2f1c05680b2a32f1c7c38c846908da292c5808367234902b6015871f0e320d341a1833b04aa094c1268a0714ca2aa40288b01043611b48cb80ad00ea08fa8dbc04b009a46328dac34f0e321c7c38e8b550ea646bc49387d705721c6c5ab865b0e1e216c36087b30ed20bdc0b085ab069a049c0a38b4701ba037c4dc8a29062605141988075014e46d20a3c8090ed21c6c38c871f16ae153c0b0871d16aa1c3c2d5834f069a1a3451480db137215c42c8814700ea02a48dac0bd11ed1f5e38c871d0e3e2d5415c871b16ae196c387885b0d821b143a991af124e09e42d3834f06922e7c07e8c170fae46ce023804523191f5e38d871d0cfa0d3c1a485a701fa00ac89e868310121f5c38c871f16ae153c0b0888716aa1c3c2cc800d23660d6c2e384c3182246d41b38b01231a012c47b846d0b220eec26c838109f2) (ReplayFast.packedGroup 6 0x16841a483430522134c562865d1681110638d87190e3a2d6438782bf160e1414015816301ea02ac235875b0f7a1f7c1de88130b5616645f686bf0b221104395c45d16751afe055871b0e322c1c235802b0e3a2d642828163057e03d43ad87bd0fbe0efc1ad870f0eb2204443186c5008e169c2d084b3072500ee00c803a8727134c5a040ef88ba091c1c9403b804e03bc38c871b0b560d341a780bf11f600ec38f871d0b320cec302845d0726069412343938e361c6459d80ab155e187c1c940ef8e321c6c2d5834d069e02fc47d80ab0e3a2d6401d8b070bbe02be5f68b8b014a2efa01dc0af0e321c6c01d88fb167603bc89583938e361c6459d8aaf00f62fc2195c847056720443a6403b869e16ac1a6803a81df1c6c38c80ab069a0cec30f8aaf004a091a057c5ab0b320e4c22e404d84b211bc05740478e361c6438e8b590c96011c89e8929057e0acc2ee870f0a121b1442e885f0e92058c055834f0b4e16841a48343027625bc02688fb04b211bc077832b00ea008c01080af0162019c034802f005a29a45928b07141a4484888867c865702ac38c871b008e013447d82590e1e1c745ac864b227a24a415f82b30bba1424362885d10be210423786390b5616641a6833b004e009422e8247230d0c260b180f481df0064023404d869e16ac1a680c1002e02f2023c2b30bba192c38d87190e3a2d64387834f0b420d0c184802b027625bc0b0804712520afc284896c808f1c6c38c83430b420d3c09d896f02c20acc184804707b600ac2ee872b0e3a2d641a6804d00a223ec50682bd01de019c5349059043503be055846f04b216ac2d0834d068602cc3a688110f1207540b78225085a46b2023c34305660c2438f871d0c0a07bc38d8719069e168409d896f008e24a402588fb22aa1c6c38c8a6900ce08445d4404785660c2438f871d0c0a07bc38d8719160e011c015864b16b22224055870f069e16ac2d0834d01de0afc02a8961017a0d6c0068061084a46c2023c30900560acc2ee864b0e361c6438e8b5901561c7c387834f0b420d0c09d896f02c2011c583860508d614140228041125223ec15f82590d8a217442f87490166019c8aa8a68808f1c6c38c83430b420d3c09d896f02c2003c01582b30bba192c38e8b5901561c3c1a68047008624a447d82bf0a12096423786c510ba217c3a480b300ce089453443098b56169c1958309028a0f82184c71b0e321c745ac834f0692169c07e89290a120afc32582b30bba1c3c362886310221d640b180f5065616ac2d0834d06861afc1b3813b018225bc47d91af005a2b14506830923591afe38d87190e1e192c15985dd069e0d242d380fd12521c745ac87b30b420d0c5a080d5027625ba197c36f15a50cae38e834905661cac38f834d0c0a17f42e9905903e50ace1a785a1068604ec38d87190e3a2d64055834f0b560d34159913d12520cbc1958b07018243ec47d917114190cbe00c82b286571c6438d913d12520cac1ad871d16b20afc32580ab0e1e0d3c2d5834d12c200bc8b588fa86571c6c38c834f0b56169c1a683e923122c1c47d8b7d004602fa159c7190e3616ac2d382b306560fa4583814516f90cae15987190e361c745ac80ab0b56169c19585df065e2c1a195c71b0e321c745ac832b0a120afc01589b912dd1af620e842d16490cae15985ab0b4e0cac197c14507bd0cae38c871b0056216c4b7864b0e3a2d64055870f160e177c282832b141a095c15e86c510c221143c381d522aa29a410c8bbe86571c6438d8929158a012c47d871b0e322efc875806714d10ace38c871b12de0584325871d16b202ac387835b0fae1afc583846b0bbe14146098ce5140e00ac4b083bf06560cbc15982bd057e1f543ee87d915aa283449488751022217c025876710c61d2447d80df01b61af40598b4b1376049c26c8148940f02ac38d87190e3a2d642ef834f0b56169c1a6834901fa2e2c494802f018223ea35fc7190e3625bc2d585a70d7e05141f346bf8e361c6438e8b590d7e25ae15e82bf141a014449446bf878e00ac3eb864b0e361c6438e8b5901561c3c35f89290a12281c2f08a0d009e23ec12c846f14be1b045328b2506ce2d0406a8c1112d63012532c16100d21cb252fc0ab08de096438d87190e3a2d64284816110ba218c42f88110e921d6405980f700d2035459283671681281e38d87190e3a2d6435f89290a1200ac4dcc1610c961c3c4b6c6c510c620443ac80f48d7f0f1c01587d702c21cac325871b0e321c745ac80ab0e1e013402888fb141a096423785e119ca33344b586bf10ba19e442f83670e922c9403480b292d71c6c38c85a70b321a0c26d84f91695258623585df0a0a457a42dc72b0e3a1c6c13c867a8e57171c395885b2359254e2e089278b9e16fa47bc5ab0b32116a3afd18b160d1d4e1088c72828b1d7c0a283550ea646b2465c4ef01cd1d4e42d85c70e3a1c6c3a98678913f02ac38d87190c1a019c4b7488786aa00441e3837a90b716ac3f9c5a108591f5e2e390888f67058c15f850901e6468c362476390e220443b1479b8e3e1c743cd475f8e5605141aa86070ebe00323cdc5d10bfd1d7e0c3916c8ea70dcc00644658bb2174464e862f19290446232896b12c204444a1446588ca26940828ae48e8f310c3178c3a8e570d341a185c90449162e5df8c3b024e))) (q (q (ReplayFast.packedGroup 6 0x1c642d585a107d6455421486e90dce0b5428e80f514960fcc3f388050f26081c10490310c42187458440f5869a0cec83480f5044e090485e85d9086e1f7e20b8bb481eb41a41f587df01ea287c310861121911fce0ed818e8fbf1c7c1038793100a1f9c1fa917f0c36188450d47d9a19a081a3eac6210c3e02aa3d9c8d311da01f4453479b8f3622b403e88da8f3701e403d898e8f1716e408dc71b0e321ba408d86e68f0f2c6c58c860d14851d9e2d8903f07111d7e525871f0e362c243acc61b147e1834586475794ee1d3e57b861d15e11d3620086e68e972624474405d8e3e2a9438d8aab069a0d0c30682251439016e02e800100b51d260b080d5057603da339c6730b7d04ee2d4859d060604ea396c62707e2412441d457d8afa1c32395ca71203e2a6a1f2c2a304ee0c8407243e387c616941f2447988f2154c2d746398e2e18e235fc48101791af60b4813a8b170994110444186a20a1c10d43938022170c8bc43798b26165c21442538a1a160423985ae82fb007c04b414d857e14242c8874b01e502be00b80b503ce015a023ccf50462325201dc34d068600ec11091ac807716ac3f9803b008e02bc03080f58b5616841a683430299011e023871b0e321c745ac834f0b56169c2d0834d06920d0c00880130276030414880fd12de23ec562892901a6305c5b8865d005e2d041b78b06815f00ec38d871911124152028d0b3033d012e214837880771c6c38c871d16b202ac1a68349009600ec02880af01de2fb42ef85e1160e28341e381fc81df1c7c38e85d1017f0f148d540af8076014402386bf17e5014601d804b015e01441e883c5008e1c6c38c834f0b4e16841a48343052203f435f84d3158a24a405f8c1680a302bc01d804b008e1c6c38c871d16b202ac2d385a1069a0d241a1829101de2b142f08a0d03fa07d41e380510d7a134c49480bf81ae2d02057c03b0e361c6438e8b5901562c1c2ef80af017e03be0238cf718e61c6c38c834906861d2205fc0ab0e361c64583846b0e3a2d64282804b0702177c1de87dd1022218c01d80470e3e1c3c1a483430ba217f42e182910d7e460c56240af8e361c64583834f0b560d3401580bf11f60294077403b8e361c641a785ab069a1d5c02580470e361c6438e8b5901560d3c2d385a1068602bc09d896f00760f1c1e884d301ea2d0467b8c17178e03642f08067158a28340be8a6880771c6c38c83430b420d3c057800f027625bc05580a300761c745ac8889160e015c2ef81ef04a6162a07ac71b0e321c745ac80470b4e16842698b4101ea12bc1c98cb719761acc66183bf8baa41ba07acc171802306425585d520de3042077c7190e360d3c1a485a701fa24a4023871d16b202ac01783bf17220e4c5b840af8e321c6c1a783490b4e03f4494816f0096011c05585a1068604ec220896f01aa034c5a08ac509a6172c057806700d229a4592817d06ce28343cd875e815f0d6c38d87190e3a2d64055834906762da41df802d160e28341b390ef2359012e38d8719069e16ac2d3834d0692012c05f88fb01fa24a422080f5015e03bc1f340af8e321c6c2d5834d069e012c05f88fb0e3a2d640558b070bbe02bc38c871b0b560d341a7804b017e23ec077cb2101dd11065cf8b71014a2f3a1dfc50908de09640b285df005e02cc1df874f0f7a1f7a025c71b0e321c745ac80ab0056012c2ef85e1160e28342208051009e24a447d8163057e1424237872d0e321c6c055871d16b2012c2ef8b070bc2283402788fb00a224a402485ab0b4e17741ef803b069e16841a1872b0e9a04ec4b7806701a629a40be8ac48e9b1c6c38c871d16b2011c444874d12de227c0348a69164a05f41b38ac51682197460b474d869e16841a1813904a7094c006472b81561c6438d871d16b2012c2ef8b070bc2283402889290bba0d341a481f501ea1af6023871b0e321c745ac9193183103d6023871b0e320d3c2d08349068604ec148896f01a62b12025c71b0e321c745ac804b12d6012c22080f507b61d6438c871b0eb623ec0b2802b0ece20443a680b101661af442487bd0f16210c42288610e3a2d643878787141a01440f789290a121afc36246bd81561c6c38c870f0b56168431c872b0d7a32b23c3c71b0e3216ac2d0834d068607540b7842d044a2c940358a688ecf1c6438d875b11f6012c07a844100561c745ac878901de06540f28a0d057a074a3adc34f0b560d3405e47598e361c64055834f0b560d343ac40f580961104055871b0e321c3c1a785ab069a2fb4666872b01ea18e43acc46f0eaf02f447d40f58096011c67b844100561c6c38c871d16b20d241a18843109221143de878b01ea24a40288a0d057a07540b7874998260a4413e8ac481eb1d5c5af871b0e321c745ac82bf0a1203d2220c0ab0e361c6412b8259141a013c47d404b8056011c38d87190e3a2d64055870f160e11ac282844112521d2467b8bed199a304c1c983bf0fba2044423872b0c723ffc12c8a0d009623ea395c71b0e3216ac2cc84430e550e4e023871b0e32169c2d0835b096a0e4a3a4c7190e361104494871d0e3e18140f2804b11f603be2d58599069a0cec07744418e361c6438e8b59160e1414055846b00561c7c3878163057e03d43ac875b10221ef443187df0d8a0efc1ad84410c0a07bc35fc0470e361c6438e8b590b4e) (ReplayFast.packedGroup 6 0x281e4ff8a7b19a11fc62dc871b0e321fc465389d5943a1ba23f3c7e7140e27542ef89cc8fe3169c2cc84f9008601d42dc871b0e320d3419d823f15861cac14987f111ba27a4848877b8ef6219c3c790c5150f0b54374489f8e3e1c6c44f47f18e560a4c2cc85ab008601d422e80f50b7616e42d9871f0e3a1c6c38c8a8715322a7c54e8a9b0c361a1464e8cd119da068421c878119be201420587f10a3a126425286590cf233f2561c22f234d27a664484db1921263e07a85bb069a0d240fa898f03f51e5638e879513d12abe1c68aa9a07a1e3a4ffc43d0886331a46eccd109b633b23cac71d13fe1e5446e4a7b8872337a4f4c9ff15f617844f44a7782f61db62d8913f0ed929c63b8817694d3104465d4a6593a61f324fec65913f904564338114941b1c7438c900694031c7c38c875693f741140d049db8f221f324e9c855106d25b680487c091f71efc1b2403f869e16ac1a6803e8fcf1c7c38e89d28fcb007c4fd479190aa20dc315474f96722a3430e8b30834f1c7c38c88fb150d010e38c85b90e361ba402185d705c6193c5ed85cf0bae17540d387190b721c6c37482e30c9e30842eb8a64834f1c642dc871b0dd20b8c3278c9d19123254373851d05aa03d42dd871f0e3a16ac2cc853908aa32348268791086e25844b690bc8087010c2e985d9034e1f920d6cacd0d162caa0d3c5d90b4e16643a784f90042174c38e87910fce283453481ad034e25844ed8695140129a61538a0a93ff1c7c4ff4a0b8b7603d400685b30e3a1c6c2d385a1069a0d241a18273035e06045054a5f899619e2506c7190b721c6c37482e30ba633940638c3a8fcf1c642dc871b0dd20b8c626874f018e33c23a7c7190b721c6c37485d90ba61b9c28e82d50b56166429c84550f221d3c3f38227035a069c40c896113b6216e3489034903333748ce90bc8fcf16ec01080f5001a0d341a4809b054e09cc0d781810082442a3a7c5ab0b321c642dc871b0dce14e422a851d0dd20b5407a871f19c633e48478cff19aa406c3a790bc8fcb1c642dc871b0dd20b8c37385ab0b322fd45f68bf108ba2f845e987e517ca14e40638be88fcb1c642dc871b0dce147438f871d086e0fd43f2862f10aa02ac42d8b3080871c642dc871b0dd20d3419d8a5f048229bc3f382e30c9e30846538a650e3216e438d86e905c6193c2e88c950dce147407a85bb0b661c7429c8c8d209a010c217881907ea09bc3f2867b10aa2a5c65140438b76008c07a800d0ba216ac2d3809b09de127c1d0804306de0fa240cc7190b721c6c373851d0dd20b5438f871d085e0e441cd90bd13b6258430e869514191f9e2dc87190e361ba4373851d14de0b54171864f1842329c64487e714d232323f3c43707ea1f943f38855100a20643c9903b040e328c108913918a929be50e8c9c94d314e4532c0c71921297e38c85b90e361ba45ed8a1d85c6193a444c71f0e3a1c6c4444a138fa20e324ffc9ff0f2a2be24b0c71d0e3202ac8c689610bc62c12500c68b14021e5457d4a0d8d162d0a505d10b0022132c33c829093a31c7c38e89d0940f17842f18a7a8f9733341c687cb10ce1e3c232820293a72a944e985e514f127ee0a780ec93a32a6c4e885e1153127e6155827693bf0a9c13b49dd8c16292a40dc81b0b6100fe01f80c093b71c7c38e89db20022b242f08aca93b71c7c38e89dd13be177c4ed49e581ea16ec2d585a707be0f9c4ddc011214526e684b819e931f003c851496f85aa09da4b6c61d13f22cc42f28af092d727e44fd85df13c9258638e8719231a282a494c62f15151cae38e87190e5523ee597861d16511cae39588fb0d161a2453748fb8e321c743958a290d1a2a7a47bc01f029e0282476c2d5206920d6433883491d342d40d048dd8bbe280246dd097034122b640f85b0902f205c2d8488996a628142f28afe8f2303d42dd85ab0b4e0f7c55083e68f17082c82f4465842a2efa08ac7cb071103d62dc871f0e361c641a785ab0b320d341a1833b01ea01d412286e90dce0454232840107fa02f411091ad11121c6c2dc87190dce119429c878b0c9e1ba416a9031193a33b410385d70f2233fc42a8649205511963c5864f0e3216e438d86e905aa0d3407a807506760914232871f0e3a23dc66f8c8d046a174c2ec820919ba331c3c7844310ce2a2c54687cb0bbe0e22444c23510ba222444fca8b0c1a2a3a444c61b11ba01e44c8485d9436186c5094843842a2eb2232c78b08c91d3638c8a570b560fac2d084290e3e28fc5288a130c3a41a2232c0f500ea0fac03240f581ea11943a6805f00c2210c2d585990bb211523a6c0f508ca16e438d87190e9a2f92232c0030b7616cc38f85ab0b4216641f588f700be11542ec839122aa10a41bd864f190a2eb42328413042a2912423c417042a1f62196cad90c1a2b6a07ac5b90e3e1c7438d871901ea0cb402f80611772211c10a8cdf0c9e1ba464682d50ba6175c1038cdd19c61e4431788550156298442dc8190d0a16c2423c06100be16e42d9871b0e320d341a1820b0436193c3748c8d05aa175c103905919c61e448168ce09087193c646432d81ea16e438f871b0e320d3c2d585a1069a0d0c19d824517e22f9403180bd173604e48aa8215065a1b9c1fe91ad0eb22912196c71f0e320cb450f86210c3a2942420c3ad06c103d62dc871f0e36)) (q (ReplayFast.packedGroup 6 0xc3c2a1404b86a6012a0a6c16302991ef6021904a8e93140c3a446c58e3a43c2361c7150d89058638a86c282630584098412f82c204ba382c7110e091c1e38887068e071c4438146c18e2a1b02059c165016503de0b180f681e7058c07946f78e261bda3d6c7bd0f591e7e3de879e8ecb1ef43b247dd902220023d7c8110fb91dae408876a8e7f1ebc39f473d900a1cf239cc8050e711fb642287ec8f3321143cc40c990da03223fec86d0ff91e9643687a4903b20e4426481390aa20b239dc8550e75203643388228e6f219c39b480b90ca212a404c865104116c640e85b08b23204c2c84807901a16423dcc80b0b211d4640485908663201c2c8415f8f720cc2064c751019105260af81488297057c0a540b182ca02c22bec7190af91afe0b686be8503004c14040af801e02ba026c16500992bde013912895e7010c8ca4ae78a264442572c35321ed2b6e38d90e295b31f5486440c182da030205dc16d01750dee1a9837a817b05b405e413782d204da09ac169026904e60b48138880f0d5c20346418e3e190231fc71f0c7d18f638f863c86ff0d4c1bf449f86b2127a24ec3590939217e38b8ffe86ef0d4c1bb43a586aa0e921d0c35507410e8e1aa83a289430d64250440386ae100a205c357081503f60b580fc880b0d5c202440986ae102237dc71b0df51b4e38e86d28e1b1c6438646d18e3a1b42367c71d0d9d056e0b3815a87270d4c1c9478590be1e1256ac6f10dd91eee198859122061eea43ac19702ed1ec619882d90f461ec2439c6fd0a3a148c377870705aa21cc103887504262b3e3d88330959b0cc43de87ba91ef1d1476f48378382067a22fc05f11ed11662d89013106d092622f859708b1090e121833704912b262088360958b2c84021871f0e3a17fc8b9917c834f16642d5845d19fe2fc450381a68f2f21d43cb4a9fa07a1dba54ec41119592a6e67184db19b1205640a85b0952341fc1fa851d1522128a0d6c6e70a3a2a4a0d3c1a70e3a1c640d64a99940e10dc5f24a9189aa4102526c51d09470d642514a29a29a0e2a50ed07507e927963268655157d24a68a78388903f45341b047cb86ae1f2a07ac0430e3a1c6407a47cb808616fa3a2c14f226d1a9638d8719143916ee25583628ae343640d0434f900a1d120d5c5ab0b4e0db41ef40f585561aa202ec5c50b7d010e02e804301ea16ec1a683490ae2174c0d581a9001a09cc0c081fd008a1f2c03a834f223a03922b8c05d01ea16ec1a683490ae2174435247cb8b721c6c38c82e30dd1069e38e8719034e400c51441a78d121a54567405d80ba17642cc85ab008601d422e85d30b721c6c38c89e50dd21b9c49482d50a3a281c4b58cf5046a206202ec05d034e16e42b885d1225e32522b8c92900862b0c0d385b90e361c6450386e90dce44bc16a851d217a3232099c29312dd017602e834d0676010c03a823f034e03d42dd85b90b4e168409985d5158633fc3f3839907220e54006881f093e0dbc21e8ce3080e15c426941338bba04ca02ec6830bba0d3419d804300ea08fc0d380f50b761c742d585a70b422b0c2ed87e707320e5400687cb093e0dbc1f4800f09a60514344805c941718bc66849e58bb2174c07a85bb0b56169c1ef83e7003640724ecc6b30d3125ae38f896b13b217942f08af093b31c7c38e8b310bc62bca099c1a70e3a1c6409985da93ab072c0cf498f8cf6134a494c1a70b72215e38d87190a721b9a3c1c83910ad1dee0e58050834f1dec0d385d90ba2263a3bdc043034e1764561892900ea0cec1a682470baa174407a85bb0b7230543bd89d90f0633e440f843d13aa338a3c1c1a70ba217642ea804300ea0cec1a6824712522b0c60a877b0f06276638e8719192a329c40f8a0b13b1207e38f871d139e2a342f08a8a8f071dec60a8043034e1764561892909aa01d419d834d048e1c7438c872b052642443c187af103e2794505917b1559282e38f871d0d12186c55249e58e3a1c645488689151927660558aad0bc227623bdc043034e1764561892909aa01d419d834d048e17542e885b90e361c641c887e7192a33e439582930ef60682494c1a70bb20d342e880f50b760d243528043034e1764561807506760d3412387cb072a1f9c49449d58816274629f864e925317442ec8c950b721c6c38c89d48f97010c03a85d906760d3412385d10b721c6c38c89d113aa3252352c1f503f6003c00e800c834f010c03a85a70b320d3419d86a50ba6175c27c8245034e1f2c46e82351252110c66a872b035227943f3492980861a942eb81a711ba08d42e987cb069a0cec03a82450b3216ac22e871f1251069e02186a50b3201d42d385d709f20d3419d8245034e06ac0d48a0a834f03d42dc85bb0b3216ac021807508ba069c50384070ba62a642d3879507ce29344fbc01b0019069e2eb85d30e3e1c7438c8b29165e2cac0d38cff19ea1a2c2f08acd035227da54ccccd088633d20d6c1ad165d237646e8cfe949b16ac2d3836b07bd22ae03d807d11551f9e38e87e692d71c7c38e896a943b14fc3734a0d837242524f4c9e9194d1fc638f871b16522cb43068a4c8f97333467c84db19c91a9602187f10b9e283426a86a504ee263c16a87cb143a29ee644844319391f2e0218ac300ea0cec1a682470b3216ac22e871f0e3a2a2c54689cf0bc21f2a506ca0d0fe1) (q (ReplayFast.packedGroup 6 0x5d60638211205640cc1038205061620548418813102e214c81e8f7b1dee0e3421a913b15f2460414982790c2e186434d869902ea093c17682bd1009469e26d8f7b046a469600f8e3e989f08d410241d1908a3cfc0e88c4f1e6d46660088ae4989f10dc2d89049189d314e238837a83a3211479f919907020d6c2d8904903a23cf42e883c5074610bc627c3f1165f105c6df41d19e7e16c482491a3018e3b6c81588132066205c4298835101a314c627862f100e2cbc2a683bb041a084c1f883f30866147c0e851a38a4610ec1fa4b2f8d6e2cba8ccc38118a6313c1ad84d509ae13648b38f3d102e16c4815880d106a412481988130776457a8b3c5d122cd0eee317854d100e083410983baa2bf0fc41f9842f087a1474293915f1c610eee20a83ba900f08cc38086248a9b18bc10382050c2a185c185822b0a9a0bb41ddc40f03a31eec40386b90fb6179c2f481d10775465e10284db1ef6374c8cac417230546361d48384a31310dc1c65187886e0e128c1c3f10c3e185a8c0c4171bb545fe28f87eb03410cc626d84d709b2009c198517d89b6009c79b517b841245e616a907ca2e310bc22f516b8a3a0fd283cc42f20f132a616c81490ed61eaa43ac22f0341071e20a840f0fd606840cf822d038e1eea3f5c297052a1eea222c8750d350cc67268ca906621fac22283f50a3a149c3a28efc8fdb11143f68806a2cf0f141d2515f96763b6a8a7d16f071544fe2088726a27b18042fe82d1226f143c367512986a6170c2df506da0da0fc2890c01f1c69447e0e59094a23b0ea42529108a2230844411510ba05608bc8198204a2070eb41c550f1818a39ba864c1c1042220dc0ba8207052609e416a8270a09710447ecc365091a0fca6bdc215082e4324620c51d07e521de1088873845e08123d2c6990d2e1c4418a8b410e0d18d626d84871f4906a6803903f0b1a40ac40990330b62427c824881710a6203481e85cb0026031c0d48c3d1e22310426d886d086a2b6c1f986370a3a147c43b8f2f0c6a1acc2dc86990d2e432418a887304160abc3d2819290ef3c4426d902b102640cc43b85b9219208546dc4adb802610341f68b3f094a12620d4d007207e16c406380130b960d4c2c6902b102640cc824873d21e242f41f9851d0a46147c82586350b724324105818f035244ea3d2c6970bda1bf41d486e706f60c1456d46358026172c40b903d0c6a082c109818f03b61e943598fd91af643de1da838a8c6b40ac4099033102e203410386170c3218d417685df0f49412e81588130026172c81988770b72412c864c2070c320b5456a48778026172c86447a5a05640cc40b88530d321a5c14983150e0e06dc43b82270f4a0b6410450f189b6450c6f78e592003085420b9001040943be20890eb87e243662178cfb87460ea4564458d8bb216c48248cfb21b242241f8842f07460ea406387c50b1a08541b08de8a1b313541d3842f07e2422620b84111bd133ee86c90890bb22054405902b102640cc2d89049102e214c40690eb07e60fc4291851f085e0e8c1d48635042a2c043598e068c6b18dc86a8205040e185c30c8227061618d417681b3037217b435986b70d7233ec3dd50eb882e2c6c70350d9a11242f486c50e3818a39f286cc013018e172c2ec90c9a096163681588130c6e40cc40b8853040a081c11381b705261864176858ca17b105c84bc0c51b4942262ec902b206616c48248817101a13541d3842f07e2400c83bc0130b96082c83b81b9031d41de206860f06f60ea42f54b1b8026172c2068b3f06f612941d48b1aa0eb0edc69c506f818e3bf2835c6b30cc9418e21c907707e141661918350a09b0b7413a504b84160a3c0c9503f96b240fa820c42f0e4d21fe2e5887ea07f031c81dc0c51cf540b616a8206a047124c1fa501f814a01c280ec211182d401e80380c716b23b9a80dc0c51d1d404e13c867ea00f40ac819821120072d7c103500180e201ec1f84fff9e5205ec13c8af89f330ebc1c54b018d320a4c0da81b90bda17a41d4860f16020e8a2c6c69b0d321c4418786b905b21e8c3d28acf10ee16343834cb7882212b41b24c198dfa466260bc1cf02ed304614981b6890f10442438364980b06e40bb4c018e7a1e4a5fac3a307520d825f4c3070df52f4e0db81b5044e06e45c54bcf875210bc1d14b8b840a2dc6854817696bf0b544ef4b59854e44ea5abc7c3102618625aac1b9044e06ca583c35300190df61a9837c90cb205c429869890972194583884b16952d460638ef69697031c5a3c0c51ce12ca617d82208c6f18dc10686169097205c42980ff1652212c57c8293051e1a643598f989683203c43e4b3f8b960dfa59dc45f0e8a089c59cc2d504112cd61478af8965f1a64596c29322752cae2e5801306fd2ca68158813206616c482484d509b63dec0138ddb042a105c592820707e60fc437882d50a3a10bc1d385b90dd9121e24383f2964b085420b861896371acc330860b0bcd2c1e4228b05818a3a0a580c42f07e12be6171827490ff004c0c9486d870a219e1f883a9081a0dea432c0c51d3521561e3801d00a9213620b83f0909744ec77b4823840e0b544114845842240ac8198839840e29dc416c2d504f209d2411c27504f205ea410c439071920465c08806900b4354383887f192e2b32400c35920c5110618084408a87) (ReplayFast.packedGroup 6 0x45e61179179218941864229060a35b10448d5d02b0b621c8c3e291a987e6469e28e917ca34b0b54377517f89aa0e2a8bec4a1094a0d92864c845004e418481590330e46204c86485b922bf35ec6e550c995ee10bc1fa851d1c760e3c251506182ea3d8a811c4171b8d401e2e183c506f53f664228f3e9faf44fc2d88bf5885e1f145fa4f678a7a12827a9c3f11e8b10bc57b4e3b89de0e926cbc43920c229341c64d6789aa128a64dc3f5149b13545264c9785a21b3a580c6fd160131f6415881498f70c9c13b4c638b06128a62fc52f0a6a16ba60cc50d093d2fe637686fb06661c325aac55b09412c06833869a959f12fc25048f7a1063ffa3d6c4c3093d121e40187ad05b105d60ba8487107f40ac2d887230f8a3f62402c48d06c909fe1d483a282eb09fc4228174890f211413f841102eb121c5ac81748a4700a42ec838108220a5c815881720661c8c40989d3101a214c8d18b010d6e0eea243c0c71db909fe0ba8025100a09fc24384d9886e1c9a243c8050a4605d4422848709b2174c6e18215055d148e4028175108a09fc24384d909b6148a408c7231026460a402c805090e105c0ba884504fe13642d887d12312370a402c41702ea211424384d909b6370a26cc5d300520f141d1842f09b21c9a3d1c5fd0e6311d432044d9882e03146cb4487908a0d6c13f848709b216c43e880c523123a1a26cc4db09ae13647a98c5f18c631bc291d02b11ee40cc391823507e20fcc71a842f0a3a149c59d8ede890f121c10a852302ea00a42ec827f108a40ac39183f1085e0e8c1d48dc9102e20343178d4b16aa17aa243c4870a4605d401485d9055d148e2438175005217641c0827f06b6211420b902b102e0a5c391880d10a6468c6e48b010e2a1adc5d28c6e895300a42ec86b316010a5e815881720661c8c4098853040a081c11382d5036e0a4c34d86fd0c42187414b83f4890f05d401485d909aa0e9c217902b0e46408a222cf6718f631f463743318fa20e2a157c8170b6240ac42990492066204c1f98205040e186428e822705aa1bc40db8c190dd50a5e28e86eb0de2185214ac62f0bd509fe8038174841b17042df41d18d6217fa0e3c0250365070e0638f1082eb05d40e381d1203608c46a581c3018e205c2d8902b106a214c824903310260fcc1f8820504121474106821305aa12e438b861b0d360a5c14a82d90f462b3c0628bf88387135411885b1205638ec8249033004e0fcc1f882090a3a149c217843d05aa0e9c2e882ae82eb071c0ba81d12036104413f841118ae316c11884d509b6135c26c8f4518de3d2401385d1074a0f440e18d4883a3071c10888170b6240ac40a8853209240cc4099083040a081c16a84a907e6186428e86f10dd61bf422281c70b62412425483f12056204c108861708c60fcc28f8527085e40cc10382d5040a08c411790d50f8a05d426a84db090e0cc47d281d10ba20e9a254c211038e40ac8198205046205d484441c782ea071c79f8f35082216c481590492066457a253c6170c26084c37b41c782ea08440e385b1205641248198813040a460c20880c51d25071e1088c9b1096325c7b885dd082212a42538205038e2052253c4110f261e343e29049210620ac1b28361094e0fc2254c4110422081c82f87930f1a1f14824908310560d941b084a787e605dc30b84a70952118442f8523102111ae39f87c6838f0c2c841905b105605ec0bb83610c2e0b9c15a824b08d61eda0bac175100a20fc39881c71ace38ee11885b120920fc421b88f69acf0d6c13f41c78e6208c426d81c711ef16c4815904920660fc41f98209087a147429382d511ee38d26a5c62f102e16c48158835209240cc409862507e6082430986fd0a3a0b5437886ea838f136c6318c5f09b2135c118835b081a31bc7a983931a96070e40b902b212a402481981c3040a084c0e34c6f902e40ac40688352066204c1dd48078e5208123d3c011078e44223cec3c107451cc6637823106b6205c2d8902b106a41248198813018e082416a827f07e20fcc217843d0a3a12e43178027055e163e2e883c5074512e630986250de21bf437542af9dca1d1471d427f846240ac81982050426083410485b1213e031c40a880b102e20d480484150c1e184431388070c4a0fb43888499018a42540d082d9055e1a2c3d587a70f461cc43ce8acf04fe163c33184b898df135411888170b6240ac8048835209240cc102820d042631bc013916698df136426b8d670e2e18bc318860f18de45fc1f94d678c4a1a540d0483fa036201610888170b6240ac40a903d209240cc4099083040a081c113822f046208b411488051ffe3f5c06381d1018e17746b3838b071a118486486170c3218e4176883f22e31e8c16c50c9881a105c1c98d0e9acf031c72c8d671e220e4c206917107e13f5e108881521063ffc402902b20660814118822f044e16c482484db1cb23f5c6b38393081a0fc41f9842f0a4e117c7884fff837e05da7ebc211205640cc1028231102a420c40b900921923f5a402c027042240ac81982050462205484185b12092031c0e885d10b860f141d1842f07e2103420b888702ee06fc68741d1842240ac8198205046220548418817201243247ff417583a205d479f917d004e3cdc8b7918882eb08440138817205640f48198205234e05d411a91892349))))) (q (q (q (ReplayFast.packedGroup 6 0x136c1c546378026172c290886d0acb031470a452189b6361a172c353002644920a9c227016e0fac0a985d104260b947c6822f1cc614847eb8fb28a4317141aa80130b1e0f14225828106f6156421442e5816e089c0a985d104260b94290822f05ca174481585b120661c8c3e280c721120fc41f9842f0a3a0e8c1d48ac91ca62cec78245218ba23f5c7b842e58b8a0d541f580130b1e0f14140837b0ab20a862388428842707740d9415382a640ac2d890330e46204c3e282131f6644fc2178ac9075214841d1421382a6084c7c6822f2056204c3919033016e004c15083f305ca14862dc8d7b1bf50b96815872307e210bc2b48817101a33ac7f78ce70702316c79183a30a420ea41e38d73039617b42f586b708c61fb2150c4171bf5084e0a98ceb1fde339c11380b70bb206cc0db81b903ae0764109841105423eca109c5d9044e06dc14981b30372205c429880d2056204c39183f307e218dc2b4842f07460e9c1d484d50bda0abc34d86b904260c6487f87068543004c2e588151016205c406902b206633b46758ce719d2103420a840f163641dc59f837b1fea081c28984c707520f0418585af0bda17ac2b286b90d6e093c3dd82e50542444a0a9c155109631742dc81531a0d38d61db8ac89b03064c13a820b2059341e81590330e46204c0638d7b1b71163616481fa82ab02dc2c6903e82a716e41178d812112341c02f82270d0640ac39183f307e2147421780a102aa054c38682e30ddd36062dc8355016e004c8928d07a05640cc39188131af6363a62ecc5d1a0e3f5c0638f049a0f02dc683902b102e1c8c0639009101a0fc4794842f07460ea41e38d410396067c2f682930d663cbc68ec28f04e5341e20b80c71b71317662e8fd718df03147554c5d845e02dc00990bd18b70d5481588170e4640241f8842f07460f1c8a18e691a3a072c596819e98af031474a4ba78fc2416c8234ba5882e10446e84807896a411a3f5c21500e105d62e281ef07a2180205bc0b7108a1fac0ba902b0b62205c819872313a61f448048807239a2e9410287a3087a009c8904ba5846208d45d28e3500423cda5d2c029004638c2403c0251e7612a6118917a83c3201c3f440b78fd640ac4e98723206602dc42284a9040a08540f087a387e2183c31344a98fd640ac4098723016e211425483f1230610dc37fc2151b8512a620b87eb0b621f448158723016e408c42291cd1b85078621b8dc2816f078405b85d920461fac81587231ea640ac819820513a6183c7a2862683c302dc2ec8227036e0a4c3f5902b102e1c8c42987a30fd602dc2ec8227036606e40f09023108a104462d8c5918ba315c22291c51e9111162088817101a40ac4e983810c5e0a542f483a90a0a0e8c637842f0dfe188a0f0c8450fd640ac819872303c2081410a844507e2352c217858f1b9111163f5902b206607841028215102e214c40689d30e460d6c05b85d90702408c422860f0c4e1894217843b0e22163c1d183a707520f0c1e084d51b92179c25486b7088a31bc3eb84c302ba46c20f0c7eb102e214c8158723016e176411381b7052607843d1c3f109f710bc31083a709aa1a6a0f0c683204602dc2ec87eb20561c8c11381b3036e06e440b880d13a60d6c1c08845082e07842ee862f052a17a41d485050d660e8c21783f50c46147437f84a1098611120f0cdc90b860f148b3858f1a0e126c2ec84a1094612ec261838f236a37242e181e10f4502de811902b0e4602dc1f9851d08d102de05b884509f52cbe2e891c489f7104420b8dc0816f1fac40b900920561c8c819884523a6082416a80b707e2352c217858f20fa3cf205bc7eb205640cc8e98205042a274c422860f0c4e1894217843b087a1c445978d810b1e21146e4884520462ea45d28ba706b61fac40b880d07020fac63784fb0d6e47042f483c1016e475e2d983a2a383470c25f91c0965f211459751d38fd640ac4098723108a08c45979183042a36fa811c8450fd605d48e990231ea14756394883ca04710dc815872320460fc28e9c84502ea475c79d85d90b621f148e98f4721b3436489f51d3a05640cc422817523aa1fac40b880d108a05d48eb8f3b0bb2089c0d981b923b213548e98296a3b3459c1d28f6107520a5267dc5d119f5475e42281750fd608c480b91d5840a474e10a8dc6a3a317441d151cf8052008c72151cd886e472e1fa915f8a3a128c830c4d523111fae3f58025108a41842dc915ea3931294823519987b64662830c84520c21fac81587231b96085420b82af149a0fca7ebc4111fad471e2ad86faa38b13bc57b83a508e60e9425183cd18bd470e250849f09ba317a8e0cc5f0b5e139c25151bf8b061c328dec6ed0dd20c9c2be42ff8dde1b9c17f86faa377030c75151b983462f4a8dbc3050df546d616386cea367147425051b198be12828bec3ad159143261d481b922c53f6621c88669d0b1c943b8486790ce0e2263bc7c522f91fae3f5906098eb030c74247eb9fb221148648f5518ea31dc40b88530b621f4481588130e4640cc6e58215082e2c94103820507e20fcc378854505da0b541148431086a147437584a30dfa135434b838b0d3614143f5515fa056204c391903322bd341e25083770a3a10341f940b7974e06e40e58d070022016402b837b2212145c05b855906f216ba8d7c4eb0945) (ReplayFast.packedGroup 6 0x8148c1841721aa0f942d8909f0fa20d6c05b805f08c6362c6c68d83172e0e042ec829688c7105c02f85211b150a5e0a9902b0e46468c40b880d102640cc2a684d7052d0f964e98723206610f411a82af8f4608120a9c0b707ca004c15785dd02a6121481585b10e761c8c3e28f531bd23aac10a8417209e118a34dc4a523650f961f285b9016e054c341902b102e40cc39188530dae422434d46d787ca40ac81985b90e46204c6bd8d0e87cb1b5c05b82af0b8a054c71a8ac9205640cc3918207041608540c9818f1b1e07bc0f681e90c9e343c84483f30a3a06a414784a10946142c07e84d30b460f941a84d0f816e0abc2ee815307d60a846cb8d0e9c6b1b5c15780b7205640cc1038209042a089c1098dda9c033f5c7df46d7a0561c8c36b8e352112380236bce35016e0abc2e285dd02a6121436b902b08c62b246dc8d8f9e8a363a564c22f0fd91b5e56485dd090a1b5c6ed8ef708c614f425087c323912b262e281dd1642084c0da818f1592064271ac0b7055e17740a983eb054240ac39d87231a1e365c10a841707e6042c0394e0182260fca6cbc0c31b49359e0618eb69a1f16c43e8902b090a118c6dc8f451a1d118e40987232066085420b83f108c60fca687cd8f1b2e37ba3ffc4c3167d14a610a914a88c715a410286190c2e151412784630a5218e45c087fe95930c8c180825b058209141a88f45187d1b5e2e28cbf1ee207740c78ac903210a862e283590b1e0f14140837b097e0a82157c0b7055e16e4700902b0b6240cc39188130f8a35ec36b800f0026343c71a8de88daf0abc34180b702a6380481590330b721c8c40b88530b661b5c103820b032609e46b3869b87e614740d48d810d36128c8258e6985c246fa6b3c8151016205c406902b2066104483b86111b02198c7df46d7855e02dc0a9902b206616e440b885305aa1a6e3418d8104ea09dc61b8293237a1bf436b8d670d3538062dc902b20661c8c4098d7b1c012c0613a8277186e1f768de832720a21bea157c2af20561c8c20883f30b621f148d38152855f40ac409872320661cec0a98485016e0abc0098eab1bd2085420b8b2500e6081410383f107e60bb42a78127061615a43ee42afa05640cc5808207041608546f482af102a202c815872302a602dc2e58e6903260fcc13c851d09421294261906b1c0d2c0615788151016205c429902b2066054c05b82d51602360413a82771f7e09e414986b30d32199426a8fb9894a127a580ce6920561c8c1f9851d016e172c16a881710a640cc0a98fb9040a082c0c984a1094612fc26184d5236e2c043754fb9a0561c8c1f883f30ad2204c0a9848503fe0c2c30c854505da044c3eec2d90a521f743d54e69855e20544058817101a054c05b840d082e2c6c59f84c31c0d0abe05b82af0006004c7008fb9042a105c815913f0e7640cc21787eb040a028c03d8227013639a2157c153055e46b47dc50518b261c32157c2af202e02dc2e58cf319ea0814104820b05aa063c0c982c904ee425c3f68f92855f40ac81982af040e085470042afa0561cec0ff82af1e523b3c8288e00a12f075c84b42af82a614f47a284a31cd2380426a822f082e0abc7c950bd8b96082c0c98279081a184459f84a50ccd425e0d490e0a0fb18d46f350658a7a128a82cc0650019412e37391c7094140fe3718276a0473d146c14d818b9236027ebc28f04e93d4e20891a89e8b0d648924e598186368a59dc30104b60d420a9cb3b02a640ac8198205042a37ea65ec5b10f8a43647d84c378dde1ba42aa91b6977b2ef45dd8350986730dc61983509677054c31a909695930c0465e8f71042606d412d82c120b128366f08cb71b39198e359866290f308141059065031d1fb6506818f0416405231ac2152029070e2558e9e83530a2c8264153816e054c0d485c503863f4431a8fb30b621f1456483a9075e35cc00781ef1cb2015a31ac0b70386054c7e8902b0e4618d2383c2670c8118d600983530fda3172172c0050b7d08a681585b10e461f447ec41c3816e089c0d4821302a6070c26d863505ca08b41148f3d0bba02dc1728b3b09b605bc2d888170fa24024429838b071a10d4596819f0d361a6415e870710f21e140ea83af18dd2cee59d8f3d818e438a172c2131c8e0b947b88411107d0b9610982e516a139660c781910602162a31ac22f2302418a0e1cf7b045e18d472c80b700260d4c8a181c28427174c1094d81851e3602683c2dd04ed339e89f83f50a4e3bf2425c3f50a3a0b8c3a241a982a606a44258ce699d744fc6ad83b50711339e2d887c51fde3f448be8fb28ff71fec294484b82a606a44258c5d9e46316e0618ec8987b11f402b4adb8026172c6c0484b816e004c1a9815303523f4481587230fdb450c6fd8e63082e1e9621c83f087671acc6fe41a9835240ac2d883b30e461f143d280c71e5245f478247a59e221fb47d243b38352089c2d887d107662d64425822f0c6a0e2c1c6842f08be39a41d68e528c6b16c43e2902b0e46412c7d243b38b621f1481587230c6a06a605b81a9109608bc59d80130b9640ac2d888170e46204c3e8909f018e214c7888f29187a136c1c583b1076621b456d843507e636e428f82150f4a177c30b4b3b816e004c1a980c5001a017c70e4a95875e34fa3f6c527152918de0628d948a43148456d86368d73)) (q (ReplayFast.packedGroup 6 0x1934815481f8e361c643c990490fd91c4e021871290231c6c38c87ff86c21f0c39187ed87e61e8e28e86e68e2707040e781b9193a1ad45c747118d6e217451046d7869a0d241a1833b177e2ed41d691148d6f1f5438f871914a2187452b46b5803606ca330c7e70faa25aa2b3c71f0e3228043ea8a790c3629fa291c3ad0a4515368a683888a4b1ca41044523903e0e22253cc5518e631e411887e688770b1c36844158b3a165428b85112231103e2ae82fd02710eee009837a857326b40818966852f00a40db422b8456054c0e880b7052e003c1dd8231055e10dc15c907d205640cc10282151bc22ec45d78b2e857308c43178d4b2056205c20b89d320122034685862503960ae21ddc22b02a607446428c83174a374410a82a11ede0eec1578437165e3da21ddc22b02a62e946e88215102240aa150c62f18fa185a14bc22b02a602dc8159033052e081410a82a10b8a1fb46e842a182a640ac81980b704560a5c10482d5040a08541058817101a40244e982a11bce18bc31286fd057206e40c7818b0b6a172461b42b983361a2c2f442a182a608ac14b8f6f174a352a14bd02b10261c8c1188ba5230608546e8422b82a602dc11582af086e0a5c00985cb205640cc10282150fda374a14bc0b7002607441f582a1045602dc00985cb2056205c8199009040a082410582d5031e06e414b906703350a5e1158153205640cc1028215016e074414b8d4b1bb108ae1dd8153046240ac3918813045610dc6e98215232908ae05b815303a20eec21d8815101616c43e8902b13a6204c3919033045608d411982310026172c1f583f507e214742068417082a103c59f837b07261ffc81184a5097612fc1e984a7217a081c86a82d50a4606440c981ed01fa2fa437586fd0c46182c333866105ce0ae435a854d124a058c3dd85670a4a21b4777452384f246dc33386eb0c161bf431144a790ce3df221dd02b10261c8c118829707e2460c21b82151ba50eee1f580b703a2054c00982a10462172c815881720661c8c409880d052e0fc48c183f3087610cc30f820b042a184c0c7854503720eec2538dd909731acc2f444a78c261c4c7ca84a7193e0a542f488710a0a203a1ddc0131b010a5e40a880b102e203481590330026103420b87ff052e081c85e90771f290a5e009840d167e12943ff82d504ea09e46ec906b1bb907460a980b7052e09fc2e283bb0ba60774109822703a2104481585b120661c8c40989d30f8a08241f982d50a3a12e4316836107930ea430041d18426089c1578437079207447d042afa05640cc39189d3055d0f2610982270ba6148c208913f0b622fd41e445238426089c0e883c9a05616c4819872313a61f1410282150f4610dc50641d18ba607740da82930426089c2e2902b102e40cc39189d307ca214c10282150f4610bc1d183a71b0a0f2426a823b0d3219040e8444584ea09cc16a8293201d0eee13f8153205616c481987c50dae0eec89f842f086e11141188205042a33ec6f6444599f63dda1ddc6d702a640ac81982971eda08c410282151bc909fe14b81530a462b6c13f8411227e10dc2228d4b0775111689f84370822205c429902b10261c8c8c182150e2237b213fcadb02a60a5c2918817101a40ac4e98813206602dc7d88cb5196618bc13f8cb3196a16c43e88227088a3e8421b8ceb03b613ee15381ae87773f3c2ec8cbc84ff189c6a5842f086e10ec1dd8fa10d6e176413f85e6888b089c40b885320561c8c2ec81b703660a4c0dc84fb088a0fc256dc153052e148c81588130e4640cc56d84111636352c10282151bf12c6e2088231230608546eb4adb9f623db41188d4b082e3792388c5d909f6089c6084523852e1b5c56d815320561c8c5cb82150a461c441f883f3086e149c6d847118b621f4481587230e22104458d4711900a339a291cb97042a054c81589d30e46176438887a3085e0e9c26a80c70a46352c6db452388223c0c6118c270a451c462ec881710a640ac3918227036606dc0dc829309f60fc430784112056274c39183f50c46149c3888f03184611125cbd02b2066400a58dc43720dd2b6e5ac86d6900b136c8c446d782a6205c804902b20660a5c36b84a90b621f140638eed196e39c236bc153102e402414b86d704622cb40d046d78b621f148158723174a0fcc36b8215100a374236bd02b10261c8c8198205174a460a2c3c43707e115362c3845488c71cfc3f443b38a2203f214bc29702a602dc00985cb06a600341d9854d041608540c781b903ba1b5c2318dd68daf031c2318dac8a9b004c1a9800d076640ac2d887d110261c8c81985cb040a089c11891830426103420b837b07520f146eb9197018e461c77743b3a0560f9440987232066004c2e5805f0766082c10a818f037207746c18463846242521d9c205044e08c48c18213082e360a14bc15320560f9440b880d016e004c2e58353001a0a5c10582150326063c0dc854d08c6031c6fc862f0bd20a3c1d9446388c60a3c31785e90d6636ea2a6c0ff00be118c31785e9166a1acc6c84297816e004c1a9800d02a640ac1f288151016205c40688130e4640cc1029183082e0a5c2a680c71bf22c6c56d828f1bf915362318adb16360a3c6dd429782a640ac819820504620a5a290c6f709af21ac88744639b1a017c6db429782a640ac40987232066) (q (ReplayFast.packedGroup 6 0x87462a821114c11a2e02185ab0b32412c22d80230c5e436481588170e46274c406910d0bd2089c0dc81b304620fc42dec417175914962938b4c894f0ea401f8cdf063233641ae8af319c50d76324822a863300fc1d4831906ba08ac66f802702a508ae02185ab0b3218bc86c904b08b640ac40b802313a6203442983a5221a17a426a822703721a640d98197191a44fc115435d877e0d743178cfe86bb010c1df8319102e203481589d3007e0ea42d585990bd206e467f90d92096443422d82270462008c0d98ca686330efc01f83a9008616ac2cc831919fe412c22d80231c750c661d485dd069a0d2418c8abd07522fd218cc9610d1e13bc3ca42978bba2c644b54165808610bc43683a3004600a4022cac317e101062ee871f0e3a1c6c5558aa50fce182c3068b19085e360201fc04500820d7401f851d0e361c643758af305c6193c65391390d6641f2022c5df008217741a6834903ea179438f8343043a27241d4833b0482084425340418bbe17942ee871f069a0d241a18041008a07f410e8b4f139101161ae83a9008600a41d18045044e10bc01f851d0bbe1c6c38c86eb05aa059466f86270a4a20f20b2c71b007e147438c86eb05aa01141ae83a9008600a41d18227085e177c104878f0f2620d4824862707e210340b1c411077632fa022cb9706b9010602283a90bbe0d741aa8029008616f41d1803f02c606cc0208055069a16ac8cd80bc80830d0c1a6821d015615ac282871f0e361c3c2d080410d7a2d3c4648a631436245c4a7816508da09342a28319057e0bdc3dd41638bbe17942de8343069a087402280ab007e15ac282871f0e361c3c2d585a108522d3c53189c9122e29142a281a302c6119c4078a2710fa0c543458704808b0ea41ae83550052010c1d1872d036a0a5c02286d700192d3e108821517511cb61d4835d0052010c06f83a4827316841a1805f02711b5e2d585990122116a2dec1db001e45540c7435d81ea1c6c01f851d0e32177c05586e70b7a0d7435986850dae334c6639139016d1b5e2de835d076a177c05586850e3600fc28e87190dd60b541d485dd115a1ca44eb83b1016e081c1dd82150dad0ec61d4886722262e121aec5ab0b3211542ef80ab007e15ac282871f0e361c3c5b28ce319aa33fc84783b1206e2ccc20685450e5a203c18c887d0e0900fe2ef80ab0b5616841ae8685007e03d466a83ad19860d4c214903690df0ea424d853d10de193c64283ad19111fbe00787f2807f177c055835d0d0a010c38e8719007e4614671403f86ba177c055868507522bcc3f78b4f1a0233fc84e842f07ea1fa4394871b0e3200fc37582d5040e084489c8c80a13b17740218b190cc30e8c8968660807f33fc1aa80430b5616842cc842f08b60fd401187e3074a20d424d86270a82089c1188ca7054e00fa5a7c0ab0d0a1774021871f0e3616ac2cc864d0c8e22245a78cf11632126c22d802307491fbe05586850e3e1c7438d85ab0b4221bc33c8423231e34043268b1e89330d3419d82410e3e33046518cfd082208c4541435d8bbe0ea42ee834d06920d0c19d84991112206c40a87ef1056184c30a840d21aa08541ae841122292c66021834d06922c621aec5dd0752222420690d50e3e1c6c5a7804310ce32c41db835d170a2cf400e83a509aa126c8ae8cd8893317942ef83a90bba12642068611223235ec6589097883a2ee26bdc411115a16c43949049040a0fd43ea8cbe8933417424c4b1987462af600e91688933177c1d485ab0b422c64211886f212e1294021871d0e321acc32d8ce30d521a9c26a8abd19b2427424c4abd8e3e1c6c38c849b157a1baa58cc5e50bbe0ea42ee80430e3e1c7438d8b1913e2206c86a87ef10ce32c41db8b85003a0e9426a915d19b20efc24d86791af6338a8aec71d0e36126465e915b894a19e4670512180460e8a437c5ab0b4210a41bb475d90de1d7288cc71f06f6431c86a89c8957b09bc55e486f90de0522889c01106f5438601383a2a097010c825874ea1b3010c217904b10d9435685c837aa17b202c40a50bba272338285cc34d0692457284bcce121131f5c66c80c5181132163278c84a0fb193c6515077a1760fc2837c1c10339419e15380e4a0a30ea438e871b1112178c2ef8a08a09744b41d150238026003280ac27d02f1304e8918c12a01f083c89150038c8a191c67c83bf19c93e566718ce11efb19142d84e35885e23a26f4c7bf06bd365e0e0817721820672414d0b710513646149827904e5363e37486e705c615026c0c1e107e135ee3598ce095372a6c6634d0f99ea0eb46684d0b80861c7438c917f0d4d33ee5798cfe93b319144ec4ceb8b4e168424d84c899cf08dc0ce4cbd8c8e12ac24c4cb78462067265ad0330e4608243ea83f496e32dc41034b9780862e5a659c05f029e025a64fc86b0ea100fe0a7805f2286039401f817c984f1efc1b14c23a01a1e4a3a7c86d0e3e1c7438c874e954f186c5534c118b5616841a683490502456c0254bf5808638ea5d8c02903e52e5e1538296965f451c0bb4b1b902e20342f64adb81c2027a556c43714ff42e41f84a57887a10dc5f04a21846a08c45ed47118e3e1c643884a0d84624052500c6a719c5259e16a86ea924b076c35a4871a32633e2436c7d50e3e1c7438c8aa50c362ab2433ccdd198e0eb4658485da066) (ReplayFast.packedGroup 6 0x337c65f84110b5616842118795102233d438f871d0e3631e42e688152106416c8238361094a414433e827914ee05e430685e5163920460e38cdf0b6a1c7c38e871b0b5616841a68343102233f42e385c9197e108c2088a4b10b621743428b23163a183410e8a4690bb071c2da8cff06bb0efc1ae485b997e16ac2d3834d06860f7c687821d0d331a6451948118c8e19146768cff232644bc64e4795838e337c2da871f0e3a170c3028cbf0752104440846a5869a0d2400e8bb0838f1e540e386a5214d215e63e86188fcf2a1c1014795838e1e54676474780761c7c38d8aa7151d12e64098616838f16d438d87190dce1a9407a87950b6a1c6c38c86e913a21f9c0e3901705aa1e541a6834906860cec10382151779071e16a87e710ae071c2e085c9102a40ac8419033018e010c61d8c21183a084480e817704062dd40dc82270d69071e16a804310b6205c815880d2066031c61d87471842311425c81b90412089c0e3485b8b8a40ac8198207042242c23f3c7e70c92215e0638c4c8fcf1c7c38e834d068633c43228cef0b821724672821d18da18bc10880ab0d0a2982352c5b50d491f7e00b8f448f2b16d442b41ab8b96171c14841658c5e16ac2d0859907d611540b181ab086e1f5425390e50b962a740b244a78e3e1c7438d834d06860874632821114c6129c53041ab87d6058c2d5859908aa18bc2ee864b0e3e1c7438d834d06862ccc59886590c9a196c593902b157206ac4e9896b221a060c113821d0b9a1c441b8861116111d3e38e871b0d6e294c10290332056193452a472d8b560d3419d82450b32116c3968235113d1cb62068713846a3602381c61115b11bce1a6834304421d3444f8215046a2f0a36bc34d0686088421e9031118201ec50846bb99fe0efc67644a790ba08120b1c163094e00fc2d585a10b3211542148385870a1f7c0b24385869a0d0c1108385086e1a2c3af4385869a0d0c110871d0e361c3c5e1906916c20e1410a8a4b086210d45248a470de61acc35d8b410e051a2e38f871d0e3618bc21b8b3116661844326902b13a61a2c88641658e3e1c7438d8a0b19a22c7458f8b090c9a05921c2c0430e3a1c6439383f10c8a1f8c67f903d0d4e13541c24163894e058c38f85ab0b42166466986d708aa33f4317843708522c2236bc4a702c6105c5e345258e361c648158d7b206614744b3820682c700fc2ee871f0e3616ac2d385a102c614943eb842307be1a64307861115fd1a6638f871b15d61834577452582c608441a6834906860cec89c8c6d018a2ff20b1c4a702c61a643eb85ab0b3240ac2d887230f8a11542928f53197d1a660b185ab0b32115460a8525a05640cc345820482c71c74253803f0bba010c38c85ab0b4e16640b183df0fae1154292862f01561a2c102878f101a20d42f3910d0d0a423c36b86a68d170d341a182210d6d1496676864901ea33fa0b1c03f0e3e1c7438d81630a4a2c0c3968afe8a4b010c38c871d007e1c6c33d85250d16335435384a70d3218bc396860b0e262bb234cc71f0b56168436b8423195a10445754163807e1c7438d867b0a4a1a2c253871f0b5616641a683430d321cb451b821d02c610dc22a8af082c71c7c389816315d51cb601f871d0e3619ec292834d068618bc2f0872d147643a44f6472d8d161c7438d867b069a0d0c3058713146643a44f147138e3a010c38c85ab0b42108c36b86a719fd1b5e3eb85a70b3203d427c46998e3a0d341a1822114711a2e38f871d0e3616ac2d385a10b321a0c347868515f62bf458184f90c161f5c2118aec8a4b1c641a6834312c243a451e44a7807e177438f871d0e3616ac2d3834d0686129c67185250c92191466c8ce10fae44e433d867919620f7c10e8c6904f212941089145146e178451c4525998e129c6718817207a203466f803f0c5e02ac2f386890715129e663803f1a16010c38e87190fa642dc3548293232632340d083b18462337a13fc6b5191901063088204807f010401f80430e3a1c6c38c85ab0b320d3419d827f08aa0ec48c986a710de0904375874f14dd0ec625385ab008217742d08cc7076a10a41d844a7808216ac2cc8455007e0ea42ee871f0e3a1494598908f0d16334468783b5094d1a2e38e871f166202ac1a6833b0e9e1f5412082a713be2b4416a885a8a4b16ac020859908aa0ea42ee8a0b075a0ed4253896b0c5e16ac2d08cbf08524352253c5ab0b4210dc65f8b8f00220c66214837a84ff010401f871f0e3a1c6c2d3859901ea13e413f8b431692182c18c427f8b56166422a827f15350d7638d87190b4216646c7427f8bba1c7c38e88dd0c5e1d3c0558b312256423c347827e8633166402085a701ea13e401f871f0e3a16ac2d0831908462c7458a919f14150c6601f85ab0b4210a41d485dd0e3e1c7486a8b1d0bc627ca0b2c7d51a95055601483a480830c641ae8ced094e00fc1d485dd0a4a0104014815519f501061a6833b048201040b290690e4d14962ee871d069a0d241a1833b0c92191c67f8cfd232644e4120821d18f207d4108871313950d762538319007e0ea438f871d0c5e02ac345869906ba464c67882a70d222b421aec3a9007e0c64253868b0d3218bc1ae871f0e3a16842cc919316b215042928c4c8d3318bc38f871d069a0cec1208aa504621c7c38e834d068632443238ca32272)))) (q (q (ReplayFast.packedGroup 6 0x31a466e8ce110320bd467186b3140621f411546618b8e05c40c485b50e361c643308c7f0dce1ba428e82d50422308c1034661840605c41af85b50e361c6437482e30e321c6c2da86e90dce071c02185a10b32150432783bf035a191420d8795194d06b638c871b0b6a06b220dc71f0e3a27921b6c7190e3616d437482d50dce147465a902a86bf171c2e181710406071c33185b50e361c64317860b19ba33dc80186e70a3a0d7a0b8c2030cc6010c2178171087a106c2e186c106da18bc4338bed06d244821b6c6c10836171c2e18171085e080c0c480430cc2008c1d1836906da0f1c380870f19ee2efc20b885a8e1f1c7c3038573169e105c52247018e3e27c4308860713911986360841b0b8e170c3318171087a10bc10181890e3e1c745eb8bed17e619841b683c710da2db2360c41b0b86198c0b887d5085e080c0c480430e3e1c6c01d87470c3644b450283a306d20f1c58f8417177e15ce5d481cf16d1106e33181c70e3e1c6c2d585a1084615cc525841b0c362c7a2b9c1710a030d341a483430676129e20884172229106e33185ab038e16842118867031205c43ea842f040616d4021871f0e361c641a6834906860cec541912d07460ea420d87ff21f1106e2d581c70b42108c38f834d0686087420cc2111489085e88087b882e3198c3ea842f040606240e380430e3e1c6c5ae8c69094e00ec3a3861b0ae644b450283a3075221f4658817119ba170467081cd167a12d460441cd838e32c410185a70b4212942648363077e1f147ca41718e3e1c6c2d581c70b42108c58f841908361c745a982bd0bba07342e68217094a19dc1b18ac10f8605c44098614842f192c38d871d0e3e2d4c01d870f167a19f42808279101e164443186c10d0a1c0453b8217159921f60e385c3078e33740e78b84894f071c0c48c69085e080c331871f0e3a129c2e185c719ba3384317866106da0f1c5c2886d839e27f4501466180861982253c663038e16ac2d08423094e219e30d89dc9033191c3228cd9077e338a32fc8ad102a1ddc82d817b0cbe0d8a253c1c7031231a425382191771129e0c4834d068608740e38cb10b561684211871f212e2912101c189038e198c2da871f0e361c642d585a7069a0d0c10e86e70dd2147416a88190faa21bc108886d04061e4c3c690332092420c253902b10fa05ec32a886719c121f638c871b0b6a1ba416a866310321f540e3818910de084410190330dce14743c99049094e40ac1a1834d043a21b438f871d0b86171c8ce8ce10c5e193453044a786860d3410e81c710de084443687d5086e0fcc208860b195a171c2538cd290df31a421b8c64903306241a1834d043a071c2d5859908aa198c38f871b0b42206452a8b330c5e183c58684230b861d4a40cc18906860d3410e81c70b56166422a86630b422064308875f08460da42e1896b0ea5206638c871b0b6a1ba416a86e70a3a06241a1834d043a071c2d5859908aa198c38f85a10d6e2944317860b0ebe108c2e1881890cf17041ef919d10ce18bc51b486d8e3e1c6c01d861b14c51fb624d826f0cf91e56137827f805206d2048c091001909463e28362831316ac0e385a121ca17142e485cb0cc61c7c38e82511962338466e862f0a421784308827f0c9a19545308189157d178666e8ce119621c7c38e871b0b56169c2d08b5311121acc1ef8ce3077e336426484ab167909fe0e385cb196216ac2d090e50b9233842e28cdd0c5e14842da80430e361c6430886e70dd20b542f088152056202481985e704060edc113823104fe2e122f0c1c70b8a33742e48ce10b96010c38f871d0e321acc32d865919c61a9c6758abb03122962290c71f0e3a178458e89f10c9a19642f28de884a316ac0e385a121ca17142e485cb0cc616d438f871d0e361c641288cf719761044525835d20062bcc67c86e708662c7c58e885b0d1233ac58944338e321c6c2da86e70a3a186c1afd07f07dd0d762d581c70b4243942e285c919ee1c7438d859908aa467458683f11616412432685b084a317242e581c70e3e1c7438d862f04a21044660816506ba2d4c35982f5231d0d7620885cb0b9233040e385b50e361c6430886e70a3a0bd48c786451af50bd62da81c706b9094631780ab0b56071c2d090e50b8a17242e580430e3e1c7438c870f0b4e178458e89f1057a179457583df0f2a2d8c1af8b0f0a0215241288d010d821a9c4318ffd161215cc219880e84a30af4380868505420bd4128852086bf33042d385a1094a13241af83bf0f8a340434285b08f2b1c7c38e8b1d0b4e1684359885b0c9a19642648815077e416c1af8cc28cc7071c2da80430e3a1c6c38c85ab0b42337c3ca8cf50cc633fc35387ed0b9617248728cbf19fa10442f086e70dd2147467582d510b618343ec485b8e3e1c7458e8659161d178638f871d0e362c7c4fa85e116451fb63ca8c790e3220442da871b0dd20b54108914a8cc71e5467a871f0e3a0d341a1885b0b96171c67e86b30fda198c308860b10bb0874530466390b61e544088cf50b9631e440a880b0b8e33f4359871d0e36282433181710c0e299a3f6c795102240ac39181c719be16d438d87190fd9216e3ca8cf51022071c66f871f0e3a1c6c2d585a1197e108c208885b0b9233f43598b2313e62c7440a860d0bc6416c523835f0312197c55b485b838e) (ReplayFast.packedGroup 6 0x206440a41cd838e337c2da871b0e3216ac2cc84550d6e1f9a045c03b0372071c2d585a10b320d341a1833b0116170c2e085c50846087411581cd0d4a11545a78711034a0902115c343069a087438e871b19fa31e465f8411042229241158a46839b022c2e28343069a08742d581c70b42170c21185c1007606e402181cd08220a5c1d1842f057a31fc108817705eb0fc48248774857b10442e28343069a08742d581c70b42170c21181710b8a2d3a14bca4b0e3e1c6c2d5859908aa1d7c3ac841910dd073604585c506860d3410e85ab038e16842e184230b8216641a4833b21f233041088171039a115465684370e9d07361a48343069a0cec87c82111982073429242038c9a196c101422b8cb619648bb417194961c7c38e871b1492291c522864d0c361c9a045c08b0b92171c1158c7902e232fa115c2970c5e08aa14bc08b0b92171c6398171197508ae1a68349011617242d581c70b42171c211860706860cec25381b282e3022c2e485ab038e16842e3842308221c7438d81710cfa09e41158a4b007606e42da871902f21dd43b8904910260a5c30d87a307dd0a5e0d9820b0c2d08ae01d81b9102231e4101c76d02f105c601d808b0b9206e4252817118f208448b0904682e3022c2e385c90c0e129420885ab038e1684211817103671c7c5a78a4482e316ac0e385a10116171c21184111496186c04ad06d208d022e01d81c70b56168404585cb21ca060c04a8cf519ee32ec208835d14960ee40b240958076022c0c185ab038e1684872817f0b9602540b88cbf082205940d685df0d3106b638e871b16461834523418988261c9a0b8c0950076022c0c185ab038e168487285cb069a0d241a1833b0c5e129c0b2c71f0e3a1c6c58f8b1d0cb62ad204ac5ab038e168404590e50b9600ec67e80950c5e076c24c40f58c5e1c7c38e871b08362b043288b52812b1c7c6608b910c5e10441db8aea811700ec1a6834903ea022c0b2809501ea31fa0b2ccf70c8a21c207ac03b011620440dc85b50e361c6437386e90a3a0b541088cb514e1025601d834d069207d4045881103fa006c2e681c70b6e16d4021871b0e32191c322919319e2059437383a509363042045c03b011631e463f8c7302ca2c64217834d06920d0c19d8727082e43b2045c211102a420c602803b838e1c7c38e86630312080c0d9862f0116183c01d860518e633742088cbb0b8e33dc80188ad0eee304a01dc1b30116198c07a803b0c3a18bc0b88203012a10440d68cbb0b8e33dc80182ae835b10442e185c1198206b40e6c64505ea330a04ac3a90366022c307866301ea18bc0b882030312071c38e871b18d233742e185c11962338440c81cd0b6222b43e2877706c605ec255865d19b22cdc1c7849e8117198c0d9862f0406071c38f871d011633742e185c10c0a32c467083a906c220643df408b8cc603d401d81b30c3a18bc0b88203038e1c7438d85ab0b32022c0488b0d150a27d4591845b071e025415e8b17135a1a2427e856f0636058442c90fd0e0902460e385ab0b420da4211408b81ea00ec33181b30c3a05c410181c70e3e1c7438d85ab0b4216643028091166e2c8c5048aab1606116c2118375225a022c02b918b11f1024638f871d0c0a03d401d8663036618740b88203038e16dc38d85ab0b4216641158aef15ea29f4211837508b644b4048422b8cc606cc317818901ea00ec30e863102e2080c1c081c70a0a08ac3d78863052e171c67b83b9a00610ca14bc1c70e3616ac2d084230b9a27d432582bd0d8508ae38d85ab0b4216641dc83bd06b6108c5868a8513ea116c045803111e106ce07a817104060e040e380430e3e1c7438d871916a62ccc50282bd03661a0c353838f0c0a2bfc444850519ba058443087db052e08ac58f429788ce10441dc41b38b56071c38d871f01ea05c4599871d16a600ec10181890b420a5c2e385c108462c7c8c78689168a06cc7fe8411111232ea14bc1c70e3e1c6c1a6834304562c7c2648297082e0894634821914c5132638d871d0e3e2d4c01d81c70b9a463c3028689071e2d1214bc71b0e3e281438e8b530076170c14b83c7071e2d145df86891902073c5ca42978b8622245df422b838e275a07ac1710406062433181c70e3e1c742d585a10456108c07a82970b9a181432f80ab0992198458e8b09071e2c4c3448d010c9a0db2330c1c70822463c660864503591326021871f0e3a1c642d385a10d4e0efc1c784c916622c2459384110cb2330232fc60d0c1616ac0e385a10cbd0a5e331829702e203d4306860b0b56071c2d0822b0cbf108c525835f8c3a360214bc5c104060bd438c871b0b6a1b9c28e80ab01ea16ac0e385a10456108c0b881890e3e1c741a68343052e18448c781ad0d0a217214bc0ab0e3e1c7458e89f107de1f84391905b20561a1467c8cc30bca0d8207ac0f50456071c671835f0367198c0e385c119ba18bc05585b50e3e1c7438d87190dce1ba40d986490d221a3c3428cd915a21fb45a141b38cc6071c66e862f031205c410180430b561664815881513a6202488682270cbe0a5c22d8023036608c4646465f838e337402185ab0b4e0ea41f485eb0d6a4204646435f838e0624634822b1962080c38f871d0b9a33847ca860510321f141d4865f0c220d82115c2030312071c331871f0e3a170c2e3835f0cc2)) (q (ReplayFast.packedGroup 6 0x10c01d80ab0bfa0ea45568c9c808f0d0c1a68b21043a00ec38f80430e3a17fc01e8047019a21bc10891b90e2103360238a07015600ec38f80430e3a17f41d4917316420d0c1a6821d0bfe06e401e85ab0b4233445c78c7917e210d4108817717a61dbc3b881a30e6e40cc01b8205040e028c126830b04722b6c21490690f3229045258a4710f61a24384404780761c7c021871d164202ac1a1834d043a17fc0dc871b008e31e41088a5114aa05dc30582f4808f02ac01d8b210e3a1c7c02185ff0372011c3e68771019a05fc63240cd80761c7c021871d0bfa0ea41c440478e361c64819872307e20fd428e896704121c0c103403d804e007c023803d041602ac000803b00861c7c38e85ab0b320d3419d823f08ae0114102878f0f2640f48049049019a17fc0dc81650e8e295c0c1cd810c162a2a066c03b02c602ac6668bed233a3f6453483f0808f0d0c1a6803d043a082c055803b0b56169c014801b00422c840b18ccd07ce2fb421c8047044e36042068411077632ea023c03b02c633340558bed087216ac2d383e70b32115c67a85670e5a0eec5be403d804a033401d80430e3e1c7401e8027007600040c7801f069a0cec11f80cd0b5616641a48457008a00640fd804717c2281c44f4047808e1354021871d0e321a9c01d801f008a011c26a81b313d2237454c87bc808f000401d8183031e06e40234183819a00ec021871f0e3a00f60138163035a00f43a9404594420112023c01f069a0cec11f80cd000202ac01d80430e3e1c742d585a10692063c023801d03f617f4077839708461404818884304622a02023c03b0002063c00f834d067608fc0558163030607bc5f68ccd008e287c8314183803e0d342d5859908ae00ec000818f00861c7438c834903f6071c0e686a700761c7c021871d0bfa0ea405581830526067c028877d17c20f946684183869a0cec11f80ab034e08c40c141cd97b629ec3f841b3819a128c29e81b2838f0334071827705c606ce3278842835b00ec021871f0e3a0d341a4875303e617fa0c2c2151795060e01d872b194e335484787bc82cb067464e40cd803e009c2d5859908ae02ac1a6833b045609145f88a070e9902ae01d834d068602ac0b2816319ba2c84634821d042203340c180210456337a066c71d0e3e010c01d816502c633742ff81b9015645cc5c28b2118d217f41d4821102ee1dbc39b803906860d3410e8ac506920dbc1978c090522338413e80cd1445060e0b2803b0156058c66e9173170a2c84634871f00861c742fe83a90bfe06e410881770ede1cdc01b8ac506a62ee40528be5001a017c6148c2e82cb060c6708165211232c20c1c81919be060c66e862f007600fc05588151012179c359919319c5059666f818319ba18bc01d803f0e3e1c7438d85ab0b4e0d6c0c28ce1103205941f48afd15fe19646134165830a33840b28c690b5616841ad842319be060c66e862f0156076c84b8520830b059489c8c6882cb060c66e803b007e05943bb818519c200ec38e871b0cf609e4821418586b6337c0c18cdd0c5e00ec01f864b103216c440a87c510120d8c14a85e70cb206e42f0418381de32c40558b2118d200ec38f80430e3a17f41d485ff037205943bb817f842205da055c0ab069a0cec12040ab991a0ec4055416580761c7438d87c7115a0d8c40c915a815732340bf80ab08be193a055cc8d19be00ec021871f0e3a16ac2cc834d069211540558cdd0bfe17f41e881b903e6059484a40ab885e00ec021871f0e3a1c6401f862f221a29e40558aa513a60e3c8158685140105fe5f28c8d045e0d3419d823f0b561664327913b0526337c22d90910efa42dc81982050422227c4568c6913fe059640c90ba828b2b8c0818968823706b458e40f5962218345874091820a25ea045c71f0e361e1a027c82b0fc1012610a8d808077012401d85a7011617d42d585cb07d2076c0c181850b9243ec0e38599009e116c048864f20fa323464e8c9501ea0db2048c5b72249013e024803b0b4e022c2fa85ab0b960fa40ed834d0676090402783df030643ec02183a701222b6c1394091811600ec2fa804921f606142db8091001a16d408d4091811600ec2fa804921f606140e385b720b101265a785a70b56022c01d85f500920f7c2e381c70b3211541a1834d043a0d240fa80910752010c38e8719028a1c440d186a9028a16ac2cc845506860d3410e871f0e3a0a5c0b28cdd19c2338c31786b314c1059620b8bbf178e1a2c5da41458b56166422a8cdf19ea0e1467e4049838e00ec0dc808b07520d241a685f503fa0f1c0b285b50e361c6437482d500923374634829504221c944124049969e071c01d81b901160ea41a4834d0bea07f41e381650e321c6c2da86e70a3a1ba416a8cb5104a01242db90fb068600342e6821d009e1c7c115820702721e4c40f814520920fd430d88c9129e17ac0348bbe82cb337c63c8cbf042210448b1408b80760d341a1808b02fe0872045c1c70116337c01d85ab0b4206cc2e585c90b8a43940c18cb119c23374317909702c906ce0e385ab0b4210a40e3808b18d2084466f803b03721c7c38e871b039a337431781b314c629841018bb8845716ac2cc834d0676116c12287108407071c20e8cb10406171c67041cd838e022c6348211007606e42e08ce102ee1dc48419033039a) (q (ReplayFast.packedGroup 6 0xc04b86a087cb0004001834702da059c0b4834b02d6004c0088b6707ca22644998901005a251c07281f3034605f4350c6a512a90f960088b6706720d2c1a38341002643b435081bf07c91a865ce80cb0d411a9603b8b988d4300440098001068e0d2c0b5890b077207ca1f2c00107c91a661db83ad16fd17be16482c10369080e1db86b306c617bc2f6409f8aa215e4101409d813a001c04f468d80be053c3a2868b823a155c35e422387a200741d1421f843e0cfc111433d868a0cf416086898442062a33ec4432119198e12c846f0c710c2615f850906121d54058466186a60d542d685a907bd197e161825d034607ea32ec01901d9196e32d82770642056c32cc4eb0cb1196e19280e102b619662bf84a28ca316e40db81b504e609dc18f825d05920a3401e464f8a26142c1d24607864e160c351870c8bdf1f1441345e780c2113c20345e1882e0fca2efc5d3036916f623a863c8b5f06d419182c1007516ae2e581908b4f1bec2c985550e1a1bba1f4c3e90749168628c85150501166600985cb167e10241dd85130af6154423980aa888315e422045738c5e185a2b7c41306c1159e64f86f68ac3104c04a45258ac21af2290c55d0d7907ae00781eb0321146e1db83608a0b003c0ed84fc8a03156405544fd831e0c040c844c989ee03aa253c1dd0ba6063c00081b4893300a41d3442b8fde076c2d981b4884f10ac2cf842688f31aa4357850f0da5119e1d7836088cb006c0f181ae870b0e142f6445f8af6160425144598a72128a220c50d023510d621e83f4886710841e180aa88370c7420cc2c305f7098c17d803c87df12d41b143b182da05ac00d83b087cb0ee45d543bf983e049c5ff43b1801e0ec21dcc16702d6419a1d8c1db00a50e5e1d685eb07120e163e8882686eb11fc31e436f8a160db62c080aa86d340fc355435f8a7210221a8c41107e10d36804903d07161a340cf434980c20d0e304840886771a848da432d8a1e1b4218cc4f1093d0ae616886c4852f146c16980fc850b0a14034806d117d0a164a5806b1131094e13580c08457072c2f68829033d07f62fa85ee835b08543f58c010409069e28d86d2830b14e425041838aa61564250403b80762cea0bfc03b238905c601d91c2827300ec62f411b807611e208bc03b04a503d601d844081df00ec88240ab807616ba01ec351007700f4304803a81171dac3d0404788b218aa022ce8502f5010e8ba8362807f113c205403b80761f2a01ec0450116275c01f80ab007a06040bf8046807b16ac04580ab001e169c4eb8045007e03bc01e803b00861c7c38e85ff07d238ea055c9d7008a00fc1a68343044202ac077850101ea00ec1df8285169e045c8b681a70c9e13bc0d68a410d12329a08bc04513ae00fc1a68343044202ac07785010e36292438f8a4501ea0efc242828503fa05c443386850e4d03be022808b13ae00fc3eb804789de0c6201fc34d06860884045803f008e085407740f58e3e1c7408d40ef83061c745238285007a02ac38f8369052e33fa023c08b007e0a14055871f008e0da45e1404786760d341a48343177a1c7c38d85a70b422d3c0099115173e132c25680f4807f0114055803b0e3e1c6c1a6834906860cec20b8501177a03bc44390c700260cb40238bbf0ae600fc08b86110c1e281208bc9c106de2712045c9d7008a0d5401e80ab007616842cc834d06920d0c19d800d0456017c1108139082e045c2808887030a15045de852701150616022803d0086169c1a484ef15ee023c07e80e6827300ec0228355008600f4006822b00be16fc1a68343044204e44eb828501561c7c0c28af7204a023c37282b91746310c10a8368830b011401e8355001a08ac02f8af3069a0d0c11089d7050a02ac38f85a10b320d2419d8541011640bc1b48215030a2ef4324835e86d30cbc522435f815600f40e88bca84570d3419d824501560d0c3ad82210456105c50f9069046a2e6a1aec5770636446a197c61b06bd05c6055834d0686340467f8221030a05c2196c0ef21710c66022803d0086169c2d083a5093e0dbc26942f5902e203414a422b869a0d0c11085ab0b320cec22d824505ea2e6c5f8821504550bd62d585a1085202ac36b86f285731c7c38d82f5065a1c7c38d82b90c1a26ac081896485eb28b44a6810312f50246048894c857b085482f42978d0a0742101c49b0a8107f60558045007a1aec67e81cd8c8a054a0e3c07900ee36020d3c03b0e3a1c6c2d385a106920d0c14881a714bd06ce305894e826304c4026872f0ec106b60228043054e20020d3c71b0e3214f417186ea83072bcc022408b8e3e1c6c0458a4314ba182c52d408b84161c7c38d9021011505fe01d916c82cb072c0ce41638026063a023c4a515a62f1c2578b9e808b0114023864f032a16ac2cc834d06761154120845e808b011c05585ab0b32115c0b18195069a0cec11f871f0e3601145458a8f0c1a060a0b1c0ab14ae281c5f840cd86a6408a023c5ab0b32115401d8163008e3254066817f02ca00ec0b180ab0b5616841a68343084632ec2088221147d05960bf80cd0e3e1c6c2d585a1069a0d0c0b2821d14aa29443058429147d05fe01d81632339059601d834d0686004c0b282210fe50596009803b0b56169c2d083e70631033601d816308c9011e02380ab0b7a011c644871d0e3e) (ReplayFast.packedGroup 6 0x2c945d040b3844e05b40b3842f01650106094816702d20484026812b027e1bf407b8227187e050c37886290dda20ec41e860920921ca4616804107e103de0b3814101ee26420a0c167068216b41a58641028226820a1cc3f02ce05b42d6834b0c8222bc37e8623106620ac3098069174104fe095804d02ce05a409086ef0dd61824378813e828307fc110897c827f30b43ac83f121961f82095c129009a059c0b481210b5a168c1a5813f02821bbc3208609025626c20a0c5ad06961904217816d02ce22bc4db86d502822644059c09d016505060b3816d115e26c437e8227187e10bc31288331056184c206806907da100c6d9413f809a059c0b481210b5a168c1a586f10c8226c43768609025730b41f68429135504a60b381690b5a0d2c0948641127904a60b381690b5a168c09489410c1624d43768609085104a60b381690242013461f862f187205b4449846f04b222040b588fd127624c45ad815d0682168c37d875b12861bbc187856b0c3a186c3048c2d055e0444497866b0cea24fc49c85090d0a150a088c2e7056e1ec2059c07b17a101360598113009903ce4a986fb0dd902ce026816702d202cc08489308167043c026c7150b5a0d2c0ea816b0e2a247c0598ae10a120afc2fb816912be05b44728167133e05741a085a306960964237804d028a1bec08880f305de0bcc094812d156228c43fb802d21d22782088c88502d6247c0b688e502ce267c0b4831b027e0c5c1898111061229d4563875b005600b432f89e081e7050423782590f76057c09591a101e5050612c8140809b096428482bf05ee01340a0c1430282057c15991a1042d013617b854f08de096428482bf0f76164409f8733009a049c0a640b38bee1c540b5891f02d2257c0b688e502ce267c2d4834702ba0d042d1875d01660aec15882b713c22b1c55885f90d3e2b7c088846f0aee140c37d86cf057205143418ad70a9e141c1ae450382d6247c0b4895f02ce267c0ae864b0ce219ac56e81450a96140c2b345f78e2a16b41a5871703ab190456f40b38e2a1dac3ae875f02d6247c0b4895f02da23940b3899f0b520d1c0ae83410b460d2c0af910f0f6a4684059886b0f0a2b5c3b089e1005a1d2456e86690df61b4c0a285dd0bee075456f816f0c1a089451847618e2a1dac3ae875f0ec11dae0b3899f02d20c6c18981110d3e2b1a3aec1690e2a257c0b3899f0682168c17782f715621d740a2476182d6247c0b4895f02da23940b3899f0b5205740af910f234221ac0598ad7057219a456e850301aa03ca059d1a10566141c05946698c9619a40a2854f0ded1d7e0b688e504aa09644f085f915bd1d7633586fa8d3f166c19c869f0e1903de2d6834b0c8102ce017846d01ee049c0594715820e1c523adc59b06721b544a9870c8e2b059c0b4810d12751a8e13b86a30945085e026812701e5058638a82bf0a12085c0b045f98b5a0d2c2fc86428eb330b43aac41717411d4e06180c71d151d3e16d827487d31cac1f4474d802e44923a3c3ad229d1cde165872f8a2e03f2396c2350c4d131e16686710da5030613280c0898b131426380aa8e570e9423983a68e4b1024238840a8e3f154c214471d901a1dba38dc00322651c6629d84a2858309d416082768e23182417f4419863a064c20c919086df11c40c184a306de1282387c4bb15c90a061a982808e130b8415282768e07173c894429f853e0a241384701a056274c88646f38ba20f142e186008daf08640bb46d1852603a2362c05b00aa003c0fa46c381ca03a401384f88d830ea40dc86028d7716b42d1912908591ade0b681670d57008c22780988d4b0ea402a46a1a18205da1f2c16702d6232a128c6c70cf506663ae812e81af0bdc37b40d384de0392056c0c316e500561f2834702da059c0b4834106960ce45d786ab002a229449986b712ea2e7406980ad13320604876403981862e8200acb9d0d5605b40b480150196226200acb9d0d560f945d7834706820d2c19c80390d6e1a845d580150d4a09441498b670332003c3bc80d721d91a8635586b7173a0f945d7834702da0d041a5833902d61aec5b383b100b643b405686a103461a9235dcb9d0d56032c12840d7a0b6420c1b180d702f11ade0b6816b037200b402d8b668d5705ac0b48901002a00041dc40ad81aa034c0214015802a2e7201cc001000605b40b386b6802b1aac35d803902da05ac02d83e5002a2ebc000816701ce02b449084b501b22f14147891c815b16a42d180ac8d7705ac0b38905000605a408f8923020a2e82355c03902da05ac02d8b6717560f9400a86ab000216a40b385a301aa034c07384d50d7600b44f38051099613bc5d946bb8b5205b42d188eb11c20a3c26946ab8002059c0b586aa80732eac000816702d62e7401c86ab8526039201cc1b90002000c0b6816702d61aac448890500721ade1138077012e2e6201cc3e5175e0d1c1a0834b067200e45b3800f21da06643c087790f8a420c1b180d902f100e601c913103311aae0dc83e5175e00042d4834702ce0d042d1834b067205ac06a80d3008643b40c08ab30996039c26a84ef00a22eca128c02b07ca2ebc1a3816d02d20d2c0b58899120200b44a386a1044e1a9414981a303e62eac0c08199173a25743c080d704a11a960b5816700020392350c16902ce24cc0b688990002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13dc356475b8c8a07423acd0cf0c2d1d5610882048ea32e9c1a8474988221c5a38ec71d05291276055813909821272399c7650ff1114e229844b01551c8621e8fd08e2f1f1482490ea8e2b14fc204471384321074093846b06c91c3e25c83648d6f121432481d08ccf0704118866689c7138c1e783a48d57105c829846388c60fca163c2c70da51a8621c8a1d10411a7e39e87748d0b17242e38edc8cd70854103446b88d601ca0e9c41d043201ca0a5c14b03a519a610a904e8ccf1a84837465f90be074c8ac88488c731074420435d896a09f41ae46298a7e102a2a6c3af0a99188e25e849c8bdb1ac42f6454d8a9a119a30ec3af0711184e02a90c900a516662cc86168c230ebc1f7460d8eee405225cc4b90f85182e1d789288287189c0a1906e8b4f169c8de45f98a16132a2fbc2cd0da517c63df815e8b43142c269448d891a39922cec17b0c32166640987708b23030c70d456b89aa1ab22b3c2ab227515962d984dd0c9e127a1b6c40b0e4a0db22a2c5930b2a134a2a1c59f0b4a134a295c01b0369142624f84a30aa2134a22fc45f08ad141e29383f28a070a9c13944d18be21ab2267c2a904e5131e118906e894f0b5413a4499875e0d8a246c0c51c3d0cbe2a8855908110c5e19783171cc90d261a482ee87db0fb47214487818a3882197c4ab065d11162b28e5688670d8c8a686b888570ebc8a8436f8a720afe15f836f0815108e28a849e8833154405543ed818a38421f2c01d07a20e921ddc4f7004e0e921b5c4d10b3a133a1afc96d06c50d7640d88ad11f620743bb86670c2205ea1a6c48d20b90d2640e87728687104447d433d8422011219dc44108150cbe25a8e18862f12ac2568e1e862308c4222417f8ba205fa187c5c908310c261e0843285e7166420342ef8c8a41aa0fcc2c3067903ce2e780f281af153c06b41f783f20d140fb42e787ae1c3a169c0610d550afe304835e8573006c21542b78b8a129a158c215040905d62e8817484a71454263424f804e0f92111c0610d6d08762ec8498842f174411141558bb205520d3c2d3034d07561a985a0834b143c19d41a38906094a0ccc5cb077505861a685ec82bf0edc1b1415d88ee02f20a6c27705f20a420a5c7af0f110516221823711d1050e4e9877c82830aac139413f849e18e2095c59b0672173c3864129832a059c0b4834b067201d411b824712590456030845d080504460b3816b0002039a07bc20f14ed03c60b68167135e23d403b8a88815313b425140a785de0662026c4c309410106053804d02ce05a4090816d068216b42d1834b1742088410a804108521d64460404182ce05a4090804d014e0d2c1a08221174208540b688bd118e22541758547008215b418683eb090e14aa053c04d02ce05a4090804102da05ac0538755185a03c4001800700c202a45d08bd116e6085420e807700f20154612820507520c443c78115185503c62068342815301845d080a517a1029e0b381690242013408885ad0b46029c2148341069608841ab80a702ce05a4090804d008216b42d1834b06722e8421681290152050407b8bd100ee029403c8a0f16e628bc078823e81ef081c3c6882b0f1e40240b5890f06ae018407b8a0f02562dcc016819d027e26fa0a0c16b121e00441b58b73005e28aa094cba102d6245409480f7040a1e3c3c6900910560504008836b16e600bc51a414180c228640b5891506ae04ac5b9802d033a271c09fcc1f034a0032095c16d02d6005c02a861707b630fc3178c3882530d5c1a5833917a201dc052807914322dcc527823f002203c61fc89f6815301042b6830d07d6059c0b48121009a02a45e8814b0ed21ff407880f70e42081207bc06102da059c1138097004230fc1188c1e81e3151429540a9808201dc102878d105618643048ad4814f01340b38169024201045ad815d06820d2c0b58ba1044225344888a43145a151c2b6830d05d603dc61683490a562f4440187fd014e02a43b28acd0ea203c409740f7838e052c3b490d7019604ba079c5c10d8e17f2020c04d02ce05a4090804101ee03cc09483570b460d0437d8c3f0c5e04aa094c16702d20484026812882571d6c61c412982221d6409f4111842a2e82079c12901e6010402686ed0c120444095860b027f059c1a085ad0b460d2c214822112f504c621e87128257059c1a0834b044225fa088c2eb02da059c1a583390c1a07fc10a89b3116226542a3813100ea0912079c167110603dc0208169024201342cd85ad0b460ce461f870d0c5e30e407986090daa268c3058429133903ce1a085a301e503de0208129009a059c0b481210dde1bac61f860901ee269430e812b130d03de0b38169024201340208c3f0c5e30e41a086ef0c121bac094816d06960ce417580f70a8e0444459813f048a01d409880670442260209fc16706820d2c4cb8235046207fc5e88c1f13020084109821c8223151c6168c3f0c5e18cc31885a306821bec5ad816702ba05ac187856b0c3a186c157812b120604444c1866b13261a140b0412b987e186c616816d02ce04fc4548ba10eb204aa09fc34b0672090461f862f1872168c1a086fb0b6a16e4316859b0b5a115409f83c50de617f40d1866b04e104fe616816d02ce16b42d18c25084610444538ba10257019c19740f7987e30b43788167136a186c1fa87e11056) (ReplayFast.packedGroup 6 0x93c0258cc51916117c00f80e701ca135414988b300be227a22fc1670772012c645816b17c608bc22f80e5052621d43be903305622eda22fc399049e012c2d6845f06960ce41dc823f19162f8c117871f09361354662851d02da05a40b5801917062edc3ab80a5111a225c06a88d68e3f2f8c0b385ad02d6039c00c8b83176e1c7c449404b91520ee40b6816706960ce402588c9848205f2025c24f009622a402f88cc809723240b3816b1152007c072829301ce126c26a824f0a3a05b4459800311d6012c83c809c809716b42d1822703421e043be87d120660e2c1d4804b05622382459c01f02da059c0be88b3013123261dc88a906960ce412083b902ce007c0b6809700be236c5ff48a9849e059c1cc83b90a3a05b40b485ad06960ce40b5845f047e232447c88fd190e307c21c86a109aa039c00c8b791756029444d8101115123f6127851d045e23f448183f300d62eca481c7e30fd24024480c72922f123f628e843907ea1b443f148f9919222ba473cc87117f22fc86248a582da05ac4524015802a0a160b68169050a258c473806714651d5e3508c0686e70dcc25046c58ba644a2321c34702da0d2c0b580190d89091e2d6834b0c860d1c0fd8339048e1d2c5ec8bef16d62fac3ab81cb13d6186c4f74129990e333c2cd816d02d216b41a5833917be117412382370252225c03c895891eb0f1457248f18dca0832475c16d02d6014c02a81b907520142472cb9309e22e1a0d9c1b312a123764238be2914f059c0b588dc8093105c1178048912705b40b3806b014a1eca035c16d02ce229c035889300da228403e88ba912705b40b38169112e01f4449406b82ce05a4035807900d224aa453c8c300d2229a461c16d02d2230c036889a91c30d1c1a0834b06722d9c5d983af2229232e02f811e8d33232c34c8caa836307742e981b091bb0aac07248db8186307a46ac6b30455233660180c31855232e34c8cb9076a2dea352c34702da0d2c0b581b903f61a9402848c985c614f402048c790e622fe8058874917b2fbc1888bd89167089c71a46d182ce05ac81e9009071a068426a86d0916300cc018888c915f2f440618bcc914f059c0b4895900ee24da452c01900a9227e60380c31859226653688cd00f226121ccc341069608821cac16702d60e541cc80e68f3705b40b5891b11aa00b44e740f182da059c3cd80f09123308c10244a7894e081a447c22f1b2d222660d80c317f52216221838c9107073c0e58c50873b166c2d6839d08b922062cd85ad0ba2117243ecb7906222e3243dcbcd10f303145f3474b82da059c3a5414786ae051a438c22f03391a6634c8b89075e332a3a5c9890e96234403e88a48e9705b40b3874a90df08c421b8d8090db08bc64c461382da05ac00c86128993009c26447738b8a1dca435c26303f5219e0f78602828f005c0a348638ab21332430c3b30ffd2176143827290b7170c3014859906606dc194803c84cb172c00981e704ca016a42ac3ad22a1210e209907090771bec2978b54906706d412e81b68afb1c342be8c628a23144428b849e904f14347fd48258b8a455a40fc50b0ab602aa40ec32501d5206e00c80e490330d5c8a9481189061bda0ffc88d111607fc447460fa3221bea241d17110d109ae241826a861f0a3c187426584ca063a1d8c5d90761048607081208983130425043978382148c30783968eb31d64102480f8ba216fa20dc27304ea064420d81929007170c1e98600900306fc86147ff804a03922d5c5a109410db600985aa865f0cbc1b647fd851e17240c647f9863213c415581410fef19743f9c73701d112be14d80250fe209ca0e1c1c31eda3dcc2578e9283871fcc0e18e988fe712d42568f8e8fe30a7416580e48fdf00840d744fb804a13ea135c26b01791fb6000828f04e60c3e18782748647127c00085c708810986191826100791f9e01384e501fa039215fc5b9057d0db6285836c8883110488447db88260fca220c37f088212823ebc57b01551406884837b0a1614023eac23111b5024e049812484271704109417f804e05fa3b2c3570ec90ec600d83b08447018411143cd8ba20f321b7c60906dd00262e2800884a3170412844e38baa138a3e5c01110a91c5603187148c53018c31443e58ba20f921ddc5d507750ee601283b88f7b0d5c01181468dab170436a413d8106147416a813d02490c1e131830704411eee4b6815e8f0b0704597470788fe1c1a295c5d303ca14aa3b9c1ef001e0642109c5cf042e0f443b94009800a0024109462d80c2113c0118784879318b41e447b9a21a29941c443c9a07a40241c483c903391c5630487148c53182431447b5875a070402845df83ba177a3d7c6030f4709a432042138ba6084a1e4c1b907911e861178e628ec312943b0462d8c5a189a3cac235041119fe209820f0fb117b613c85ed0cfd1e2641e862a8b3316640bb478784621d52366c7c70fd243ba1e6c3cd0d9a17f23c2c3a304460e9a36ac5b90d8e1a9c36a867a8ee71b1c079860304d21cc2358c6b120251416304840a87630ec4282433b8d8e19fa111c223089e0cec2f345af846221e2282c505124a076c3f781b50322096c19185ef0079084e10981dd032216bc0c7476d8abe10b2196c6810cf20b34196476b87520e823b2c6090b7d1d8613c86808ebf09f4177475d8b66)) (q (ReplayFast.packedGroup 6 0x149c664405d873200d4020834702ce05a40b580130b96063c0c9805d03ba209413780e901ca1f9c003801f023e01dc0948c2b1806049c5d940778026172c0258399031e01740ee882502ce05ac0c98035008209bc072801f02d2001c08f88af05aa01dc5c1806b16f101de02583990026172c0c7805d03ba059c0b58193006a0104412826f01ca007c0038169023e166c2d680e9068e1f9c22b82d5113e05b40b4843900d62eac1df80a5113501ae21c822f218a1b443c7405d8732004c2e58193031e00d4020816702d6034c1a3834b004a4282025c05d000e00d430480270b5a012c205859b08b901761dc804b06ae00d4020859b02ce168c19c816b114e0394149826f00d6000c031860900ee100c06a805d01c62204106808a81c7010416a80e317b22f545f58b99041e1e12071c34b0682086c1a381f302da038c5bc8c5119262eac1088883014a22d2071c07900da067c3be9033218900be4e688b7005e242202ec34706820d2c02e81fb0d110176440805c81ab00d403580630c1201dc201842f02ce05ac07280030526039c26a88a707720d5c2d4859b02da16b4452805307520e3c0fe84f907be128426188cd0d4a0e246528c93194202b63e7878313b101de01a816702d6039c45383b90b52166c2d680e300ee190c05684f907be0d9c25040ad82da16b42d1816b0f9610b203cc0ad16dd01de1a383b9069600d4453816b02ce039c02080e500d609bc001833901c607ec06a83a907f21824025823f06ae040c12783a30b6606443ab887b10fa05b40b3806d00ee08bc45b807912e501de0b681670f3622e403b8976820716a42cd84f90bb61a6425083710b7d038e30485a90b36168c35d85d1025613e425087110b5a168c261842c81ab01ac1fc803500820ce4304816702d6039413780e7114e0d2c02583b9047e16a42cd80d50d76174427c88bd09422b9c3a540d58c1203542d4859b0b5a168c19c870d048e10b41f3839506f903562cd85a30672022e386871080db06fc0e58c7080d700d4020816702d2047c304840b02d6039413783b90096166c2d6845d049e1d5c071831119d1012e0b6816706960ce4030817d0772090201ac16d02ce0d2c19c83b9009600d403088c8806b012c29c83b902ce05ac01a84d501d2039c155802700d6323c65284db190d01ae0b58167006a1354073801901d20a4c1dc804b00d614fc0b5816709aa039c01380e90556117c26d80c7185501ae1a58339047e2f9c5c3822f10ea1df4819853f0116082201ac34b06720ee411f804b0b52166c1a3816d02d20d042d1816b006a000408888a709f201b43e5800f0996086c3ab806b17ce2ef46068c6b045e083c50a890d01aa2522036c3b900961d5c0368b87018e14fc5b9406d82ce00d4001834b06720ee411f804b02d201b416a811d01c6022a064c0a5041e22ea045c34702da059c0b4834106960ce45f38bbd186608bc05288970206228a036c16702d60d1c0b6816906820d2c19c806b17ce2ef411780a5111a225c45188cf0dc6237c0658101019215dc18d8769029101ae29f80e2806b0ee43ab816b0b52166c0b3806d05261b0c40d80e901ca001c341803511ca059c0b480c7226a2dca01ac3b9009605ac2d4859b02ce01b414986c3103603a427b80e502820d2c19c823f10f605b41a085ad006a2ecc11780a5011623441f083e70b9e0fec38188d307fe0884035408b82da0d2c19c823f02d622341a383a9073a00cc1fe81fb116d00d61dc804b02d616a42cd816700da0a4c361881b01d213dc072814106960ce411f887b006a0e341c5844307520e741da83fd19e500d6149816b0b52166c0b386c306960ce41dc823f0d0605b43e990b70116029401a822f033a00cc446408b977603145ce40358f9a1d0c3e4873502da05a40528035006e0aec0cb807f0102225c2ba831302020524045829880db0ee4025816702d601b41558141114e132440d887b06960ce411f85a9068216b40d583e107ce173c38183fb07fe08842008067046a2f020d5c34b067208fc24d839d03560dec1fb8401046a21b2200c16d02ce22620d5c347068206aa1fec5cf0b860fec1bd439d86ae0ff434c839d07fe10042df449b82da059c4718a6b00ee266a200c3470682254c2e2829087fb0d041a5874b0d3223842e783fb0442019a1fdc3fb0d7501b61cc806c81c703140638bf680db05ac2d4859b02ce1b0c1a58339077208fc025835702da05a424d8bd917560ff41fb8401001a428c0718b79014a2274462806d11dd0ff61ab83b902da059c03383fd001a428c0718b790a82029445588f2893705ac2d4859b02ce1b0c1a58339077208fc02583570936206400683fd08021ecc5f380c717a11ece0338bbb018e2e82033c16d02ce05a403587b310f22844033895690f301dc03d89a889370d2c19c83b9047e009c00c80e302da126c5ef8b9916d621e410a88c490f305ac10a8913005e00b4028454182da05a44ad88d900ce285a24dc16d02ce05a4117895b131a236450b807900ce23a45d9445f818e3122025c3b90b36059c0b485a30732012c2a091352276017c149845f09361d5e64780c517fd126e1a58339047e126c43c851d10ea1e0482483f307ea10bc035871f818a2eea24dc51d179a2e7443a878120920fcc1fa842f00d5117e66b80c5180d012e1dc816702d6) (ReplayFast.packedGroup 6 0x1e4a025c49f0a3a012a1efc4370822148a1dfc3ad076e3592048c4f101220c62053c4ef014d0ee685e8664813b0274251439d875a28a44204399a0923d4a1cac5b1076a0cc21c8c3ad145218e21c7d0df1ca1029e05384a28293128c0a484a083c7078c32d87f886e3006440c436f85c231ec377425ba22e096c199824486cf097c05e434b8af6116a1a3c403080a16d4001837e85a3170c47a909b0de60004168913722cd0cae28680aa83fb198c19581fc82e305c468e434187ae2b9219cc211042a36aa197c71b228507f623781fc8647084437f431b88e2269a189c4e909450c3e0db88330bde09dc184c2f9063e00f217dc219082e18bc2cc42f3897602aa162c5b50b7244f215fc1cf0e3a407215dc64922de1ae214cc1a12016081209cc4c302710a1623980aa84c33a0c0e58e8c84b30704691424f8a263062123c47b0bf908fe40e815a84371d8c09742039b8210446e241fd84b202c20fdc5d9043a1cac2bd80aa819315ec2a884bb023602ac0648c5280df039c076851700dd07d613787f683c71fe427889f90232128a0e3c4a509aa21520d5c1df03c600f20cec47107a60dea0cbc4c302d5062e1e8801d00ad05fe304862c82d705ac24f417da16a06720b9c1cb0405002e005841a82e3002c187416d80161fb20b5c00b088105a6005850082cf002c40f4163801609820a4c00b065d04e600583228257002c15f412980162162004c00b00110476005849c8237002c229411780160dba088c00b0989040e00586508203002c17d40f580160c22078c00b05e500ee005803a81df002c0bf40e9801605c2071c00b02710356005811a81a7002c08b40cb801603d2064c00b01dd02ae00580aa807b002c01e40b3986e09d2053c027013b002c2d983a70af61cac24f8565083102462d98025055a06d435685f305a219b428a86d280fb107c03e808b8006101a03ec3c1083e101c1bd800723ad01e6073806f858a03f2036c00b00220f1c27783a1074a16cc036910908d2060c23884bb0fad01b62d9839106f501ae2e5816280d300440a340678ba244a202ec00f1049012e252907080930b540224041820201ba01cc40d033100d60df8178802b42cc0d0400b8772002c5d58b9d002a2ecc127871e802b002c0258bb7006a010416a806b1732019c01c400b82da059c1a5833900920ee44648035008201241dc805d02ce05ac00f80e504de229c07380150b52166c1a3816d0b460d2c001800b114a014c0fa83d107b607f42fd85f509f21b6c4c784a080cf059c0b488ca80bb0d2c19c824102ce012c024801f002a0e6401a816d012e017c0b68167013a10bc1a5834703e62224107805d00f205b40b4816b037e0efc44a802d11fd017602082d502da059c0b489c712e2251445a8069020a417c6164049802a0e6401a804105aa0d1c0b3816906960ce40b5806700922dac5ea83b9041e08fc0f98bd9040e06fc3c689c712e2251448389bd210615b40878547045a032c053817280930d2c00a834700ce0ee40f98339047e0174024804b073200d402082d502da05ac03e8c5116ee01ac11780a518c222dc446803300da0f14468407d82da059c0b4820f040e1e4c3c6873d210601f45bc822f117625e44a48069038d01f6107859b02da059c2d6816b014a032480f8c171142222c45a807d045e10344618c930066115c1e2828480cf012400a834702da0d2c0b580190022229402983db077207d202ec049002a012c1cc816d06960ce45f18c670772083c11f8c8b045e03246cb8b8319b600441ed88a4809300540258399006a010416a816d0b5a168c1a58339084a0ee411f804900ba019c21780b30116322c5c1809118cd022e209808a816705b46418b7b18b2024611780c8811705b40458c5116ee08bc05288d28117083c82f405d86960d1c0f985a30b5a10941cc8b6b17aa2f645f18bdd041e06fc20989c280930d2c19c83b9047e168c2d6804b084a00541cc803500820b540b6816702d201245ea8be317ba083c33f84130c262304508809120be000c08f80b2809305ac0b3804b0032039c01a834b06720ee411f85a30b5a109400a83990b3605a4033842f08ae093c1c788a50006047c3ab8049185a301c6578cd718ce12b43894015877201740258035008216a40b681670b5a05ac00a8019001e229402981ef01ce209c33083df001a093c045807505c60192045c16d02ce0d2c19c887b0482027203bd03304110056025805d073200d42d4859b02ce05a42d685a306960ce4045811f00ee0e041f08015003e08fc22b842501a6238403388ae81a70a143a58b98802b01742d685a902ce05a402580350116047c03b838107c2010419c83990b3605b42d1834b02d6039c07288a704de13e41ac800d084a0054470824108aa025c03388bc81170e6401a8041068e059c1a5816b0006001c072826f0326062c2e281fa80ef0e6401a859b068e0d042d1834b067201dc0a0808b03f61ff40c685b50df61c34373408b806a010419c804b04e60a4c0a0805d07320b542cd816d02ce16b42d1834b0b8a064c0018001084a090404b845b0116093c069806717c62f9c46e852717a1034e5dd8bb70d6e2f22045c8e717bd01de01a80410672012c02e85a90b360d1c0b385ad0b460d2c0b5826f051e03a407287e709a6007c22b8cc517be30ac250823f01e2))) (q (q (ReplayFast.packedGroup 6 0x21ee75380c31e0121e669e80c31a5521ce32486451d9521b63238ed890c71924456485d818e03147394859815610b42bc840288d711ac1b0484f818a3a0241dd0bf056120ce0df86bc8bd7072c2f54827840a209610a82111b8107f63c9878d0e7a20ac03881fd0c2d207e0eb81d90079167610884110b3a186413c883104ea1ca4816461988221862253c36522921f0c13c9033094d20763c9878d0e7a1f14841807106c200c40bb43e7903609e413a82d507cd206e0bd91490eea12948248c410941203e37c867a8ff34424431837a8fef19143248fb48feb3e840628ea28fe736d43f6c0c31b411d0600e87408fcf08445b841fb805207ea056c0ad22051bee37d88368dff20544569083216e1bfa0d3c2ab034d1f6637b87d7953e43da219c4ab08650e160e783b5070a43da3e7c0c51b311f1e0618d9a8ebb0a4c59744c98a2214220d3c4c9034e1d72386c4a522a11afe0e083ad0e1a0d8a14dc1c10f8e1c343e983f684bf1a8c14d4087800e000c02c8053010e097c35f46eb84ee181c375430590760c1482647cb80061ae61718af90e2a14fc35c812283bf077c262476f88862abc3ca46a18f5a013426a851d0d411d3611882988b6f16dc3a6474189da0272197c32f0a1101fe10788228083083c0528fff045e1dbc3ba87410e7a010403f47c7a16e1ddc37f47b9804a0a9c3d74557826e155c26047b38f8e3d4a3d7c5b30cc91e8e165803a8e030b2c07e42c985860b241394669842a1d62228c4170cd10a6e8268273053600f217ac451015506de0e58cb6836b06d40db81b9044e1c045e782f48a6314c405546c3906a189a2fec2110d8500be3d785fc805b00bc45888d1005a24623cdc52d0155145633d86810a2a10ea3b4c0270fce03b20b0c3b5039620340b04763837e0fea327cd8b041e38e20fdc5510c9e07ea37bc1cf02f1147e28f827284370bdc10d43d980220f620fdc02903f50cbe00c832e8a03170428044c580421312265c02709950ec600783b08637154c18d419d8b86067219dc5c10675138e00e84e28bf722b43948c4e8a3f006400f849f0cb61fca13dc025054e03aa125c2110eea1e4c0bb817b040e081415a824b04f60c2c3d844d78822084483890470a3e1f0c3e3903310261ddc10382050c3205dc0bd830b04960bb437b82b509ad05a62e8816881e70dec2e785fb01e61b1c2cb87a310b51d6e23e84288eaf36640618dac8e97029439ac41d03591cae1188eaa865308c471f4241865209022a7d01b1ec50c7e0df82b3841e0f3210dc0d70a9e086a12ec25d0481038e07184a2823315fc190811902b5098618f803a84b3096415982608a8315242a0471f8d7a35740e08d5287b30f64140851700a91c763f487290fc2420c88846e3855627e427884cf8dc61c72187c4cf0552175c187471d84e6128c24f83690d5e173c129454786aa0aac4fc85d50a8e16fa351c289051a00f2193c53d1ece2be4171913b0cea1bac19386a30af91c6e304853908051c6627684588e27105c1504599846a166232fc5e30cbd0d0628a83408e1b1f1c3bb87c120121bfe0cf86fb9b2205e2369c22f154621ca1e6ccb720164262168c5d1078a170c2fe83cd0d9214541684169878a05a201cc3a900711b4600181978b8e065a361c235189e475488642b3837e073c74d40b1856602c235ecd491e92072c79a42599a5a0964690423f847e039a35dce33037e34620ffc00701d500ce0178033006207fa35cc3030a491ad601282a70cc9183613e82ef0382183442746ad8c12100a352c7e3207a462234cc44b00460f041d046898156038c8d7467f883e02aa337c3ad07dd19b628a8253087609ca332c30f04e501f6223807c8cc714e42344661883a08645ab836484d30d1489b85b90b6a0b1413486028ca3018408b406f89de009c037849e8c87139c309c4bf0155120632290bd05dd11ce2be86e6813311cc24080988bf74424079847b022117d62d986ad0cde09ca1fbc3ad07ee440a0b4c5c3074a0e8c0ce85c302d101b600e806c8abb03ac39b827286e7171c261837706e64422197c4e101f603aa17ec32f0aba0cbc3a282fd0d7917ce03181168bdf06e41b645ad81d60a5c35645a989fa08822d1c27304ea0b5414988be8b370eb42ccc4430f7115ee72a8e4f0d6e39422bbcf271e4a1d6c78b4367853621720f2c1e506cd00fe030803e8aeb175427685658946127c1d3872b0af6154432780aa8a8f175437086ae8a831bdc3fa84b68a33146436741698b0205a2286c5c300220f948cc8887042e142c2ac8581033a02aa1cfc3c50ba2170c27683a5073e000447a80c909451406363833b0ab619ea004c5c50012439a27cc355101d040618e819303220b0c08044cb89e611341d043678ba61ad400d835307b600441c9805708fa27dc0438366898b08ec0d744ad8c8a02da24ec41d042a186224dc53b083e108403184bb0156047c2c28718823f049408f82fd0a49119e20e846688bf19143598b1a88af083c1024455887a104c1f8426f84de46f213fc5d904fd114e2788458888311041d68a94888341d47874425883a23ea20dcf010b963b8a198c3a90661106620e82190b391006251849f07ff1474252907287f30fe42d843fd88722a421ccc7c507310fee8a3817887f31f443e2838b07ef13547dc836287cf1f64103851d18ee) (ReplayFast.packedGroup 6 0x34ec0dc919907260f6c300885b08f60694201827309d213ca060cf1709e20a4c78b82731a0e170c00a8f1f09e613ac06085b91e360514009816b097e027c17f414584e63b8414882c90596051469d83db002210820a2c27304f208c440040c19e2e170c26a80c1002605ac20183d3048e0662060cf1d013a3c2c14882c91efa0cc442d40979de2025c00a8f1d018205142e78f1b1e3e19143ea41458182171400a8f1d09aa02747858145034a39dc1f487c10c220fbc69d83a910cd0fa681e83e888ef19147be88170fa20fa6804838b0d82067a060c0151e3a0a4c0a285cf1e363c7c32280c0828b005478e8f1704e639dc25a809d1e1613c42e284d509e645441d483af0c0607bc69d40c1852609dc16a9018812f3c5c1d88ee11de2005478e864506ba39da00acf170b823c6c00a8eff0986466404b8ee10143004c0b540979b660c7c69d401587d23b8478d84d5013a3c2c0b6828f02e234743b980030526038469d8145075e38a402880150372089c3fe8097014211dc06043e99e360fa4149866d8d4a36ca1f4cf1b04e609dc13c82d5042208c485543b189e23c7a0f9c6e10d51027678b809d114607ea04ec09d1dfe07cc78c8f171de213bc45085b30baa3c7c73b83b11e3a0fa4770865d8026127c005860d894a09e424043e99f7218321d8cf17013a1a1477f415589da139c26e85c70986222c23880aa813b07cc78b835b0cba19b42ec80291146055404e83b107d2144c24f466d8cba07cc78c8f171de2228c2b285d51e3e19b478e835b06b2127c25281731a760074007800d0a12150c2a2851300aa0e84044845a8cdb15942ea85b30cd919ee3dd89d48cdb127c251828f0cda09d436e867a914713bc78b465d83e63c6478b88a3114216e42ec85d51de23c6c78f86451e3a137c2778469093e14d425284bd015608c40b28d3b0796225408d8e290cb6168c32e867504dd05960af896d02c91a9e35383a291473b840f98f191142176477886ff83821bfa450cf170acb13bc0138564851b0a3482647ff8c7618120f9c0ef1e2d02360f9802b0e6e3c5c1ac802509f60a9c3ff800d011a196a0f9c02b05920a4419f8d07054e07ca44fc2a71a3922762e084f890ab0edc4144741a31210dc4ed46e38946071c25044df8a5e13021eacee50b863b7438c8ee10097104402542c789aa12843718ee684a717741298d35058e3b7c7748ee709c6135426f84e90dc61284252885507aa3b84142874087ab094c69a84d5094a21548c487c920b615b420683d51dba19bc73743d587aa100a42ac0110e83215476e46e38a3a14e483d8ee089c71b8c25142c786b21d042ea84ed0152138c2df86df058d1fbe1d48aac8edb13543d6425384a60da68788ee284a708ac278822b0bba128c24f81410556094c1b445eb886e08c42bf422b9dce15e477586491dc608ac76f86851dba0edc3b684a502be1f04406862f052a17ac0dc8edb054e09fa3b6c4a1030a14748438ee08d0b13bc3d6422b8c923b8c34185790bba0ed411587c920b620ac3b687ef0d0a3b7436884c3022e0cb477086f1164a36aa3f7c15f06c212940c284111dc11db624f87ad094a057c76e422b876a0e0401586491dc61a0c2bc85dd21ee13543498687093e1eb4115866d07c63b6c1538aca8af33bac3228ee8810f077c0d5801113ee00f43f782cb010d102620487250ed90d7e0cf83ad06bd015628b851300a904066ec81011bbd0cae2bc832a913706fc82b46a789ba046a352c20f0e99184e1188fea8aff0ed4822816485530aa42eb80250cc90b1e35382c70d5d111e01384ef074211a41e0857f0c26127a203c20b00d501f61e0844700fa101c2da837a844b0c041488345044911261e9837685eb112417a44078002000c20385b907450ca60308235065113362c98595099914b62968ace8a6712fc29980ab0d4a128a321c64301c501e603c80ec86970d2c23442f38ab20bca44cc0ab0a1e108a44bc0230741225600e83a0905318bc414488d860208821a0d1670f9e00041a0479d80222c1a210c01900b1100e2858612868f137427384210f3a100c2da83468f3b137422386430a6612821a3c4e709ba108420185b9068e0f04446879c868f139c26e84210c8614cc1a3440380fa14cc2014893842a08446e3485984c62ca22cbc5930b2e16542c08858911b00041bd488b8b8e0cb42aa804c9067167c2d28832911308443694883842a0f32414c165105217aa419c4cd08e30f048848377000211c2279c2cd226d11c6238879c85ff0bfc7348bf8844718242f3822309e51f3e2e883c50b8600ba142c421097e1c6c142837a8f671e4c39e904e8cff08c431787588843108433f473389da39a2352c5790b02100a2b8c733025d154e2f38553007d13ce013844f0996107c2b883a082b30f041e18027015613cc0ac80e68ae3139405541019bba04043e78dd6820315c42e5801302d636642528101090115c66df8571094a366413e84808ae3128429e8756820309e413e827304ea36fc009810087ab0f541bd456d8d4a161a186c7e90f65012e276804b01510ba6117829910ea22fc2b882e90f020c3482483f50ada32a20fdc5d9093e07ec251471fa16e2402095c0630a7604aa35ec71f0d7a20cc0e78f6e9077107441d4881883a12e625c83608f3725b428d45338a661e6a43ec0c31d4d)) (q (ReplayFast.packedGroup 6 0x30d4618821110de2cbc14c81bd037608b42ce86f1076212943408279008a0bb43d843b1842210443a891490e1e10c417887b6874b170420882110b3a206c25386f10ec10e160d088e90efa1a3c3c8435f8822161c2b687e109aa416c8e4849e86933b7c1a1cee7086e0d4411890270fc50ade1498015056e0d0c0778ef28687097c791833184221d3212fc41104bd0cbe01186a707490ade0778ee2848f091c1798eea848f091c15b4321968e3bca15bc3090642005415b82f31dca3b7c1d68411155a3b9a15bc2b706430bcc76e42b7802a0bcc15b431d842221ba179c211009309cc13b827900910ade7718edf08220d6413b82b911e23b9c25184d50ad9091e12382b706123bac77d82f31e590ade15b85651e010ade1238015056e0c74779841104e609e4108881a863b159479082f3838225bc3f342b78aca3b8a123c015048e0adc1798f091e660c3e255864706850c26130801485e7005413082b685df008c3a442b7848e005415b8c4718963bac7848f271e660e6412542b7848e005415b84ad1e0d0ade15b8014857315e405b42b7882202dc2bc864504223c9413982791035091e00a864b048e09847988c4718963bac77d8f090422135c2088a0d2132122c86642618c9202da123c015048e085c21782611e0a3b9c156c71d06a1098613080ef1e01098600a8217085e0d443f4872904c20ce484c42618e3a3b6a123c24701de3c8a123c24701de34f212fc21107cd091e2b282771de63b8c16a889a83e343d412f40f9915a20546138777101212942f68178802b03e400a41e585aa27e20c5c7030b9e07cc363818a834f13dc0d3854682bb1694214408f8032172c00883c70f4e1fe427283d90a2e225413280e7011e05720d8c01302e1062e365829082eb003c0f7821702ea062c044826a834b003c0b84103851e050207cc0c51ced02461d78432806b06fc40b88152012420c0cf8d91006901662eb8359055a024425186af0dbe16fa00dc5c5124d005600a8f1709c63c7c07c801b00b23bc404ec367054e140c060827680b3006c78b80f9001e05c478e81031e32005402c85cb0cb9016678b8015003603e40818f19001e05c424f84a30aa2129404e8f0b1dfe0694269824f06be06e402c410380363c5c07c801503de003c0b8849f0032040c1c983db06f230f41794103894606c402c40f99e2e005427180151e2e128c24f801b1e3e03e478c81db1e3a040c77883670e5e09ea081c09d1e1634ec1da810311a9076e2e4828f1a3a09d436e851481f3027c78f8ef1020603e478e86450faa3c6a0a2c7bf0c2103e60818f1b003634741478275063a0a740d4803d03d21d3410587fc80373c5c00a84e30035010e25184cf04ed006e0a28f1f1dc2005400d80431a7609ec153850301f20532021c01b1e3a3c5c00a849f094a39dc13e809f1e320d2437b401b9e2e005424f84bd03b60a9c00d8f17002a1eb477f849f094a0274785852b04e609dc78c827905120eb40218f1b06c606e43e081af207a0c2433e84c51c51076e00a827b0e02140a0a2cee11de2051478e8e7704fa3c7c78e864501ee36ca0d8c24f0a11016600c835900b2105428441a5802a3c5c149832e828b3c5c00a849f094a027478587ad1dfe051435f8f18828b05140d2866d1e35069678b8015093e12f42518551052609cc13b867103ea0c8432c86a3015607c41ee87fe828b34ec0df8103033e1e043bc87c52106005404e8f0b1e2e127c25284991dfe130c78e90151ced040e00a8f170526147c2ae849e810b0e1435887d8802b00541538084812f00942ef4085802a135404e8f0b1e2e09cc13b8279010a0d9c68e8f1d1cee023478c80971dfe172c009816b094a030469d90f70f92202c17783b08183076c00d82b904c206ba04bc09d1e1613541d68a290cdd02360d88261056d021678b827304f2341c00a84d5013a3c2c1ac8ee1010a3bfc04b808d1e321f6469d808785220cd41a28465010e0912046cf1704e607942e985c31a761994000808d02d5025e13b81390b8e130c081830f0d8a025a042cee104e609e400a84d5013a3c2c0428f1d01823c643ec8d3b00360c3c78f86450e8d030600a809f8ba61ad2042c27304f209dc00a84d5013a3c2c0428f190fb234ec00d81030f5e0c3c78b8e69012e027c33a86e6812f128436e832c810b09dc00a84d5013a3c2c2e9852b1a760ebc78b8359013a3c2c8a884a511e2128200ac085002a3c6477884d51e2e025c1d840ad82721b4400640979e2e027478580971dc203040b88f1d015a276477f88510b96202c0b5800b094a09e417740c1801e004c69d8eff076e1dea04bcf17013a3c2c0e087b5106e014477f877f076a1e0c69d89d90022065c78e40859e2e0ec400a8f191e2e3bc414980851a3a3c7404e8f0b09aa09cc04b8eff0b96004c306816a810b3c5c1d884d5002a3c641498f171de202747858273012e3bfc77081c101823c7468383590d660e1469d80112146006414882c905961fc402980850cb5030678b827304f2027478585c7098605ac00881790fae34ea04bc27922061f24841905b21263b8468e8f1d0cde39da00acef1012e3bfc0608015028a173c78e8f1f0c8a3c6c3ea8ef0828b3c5c2788f170b860274785801501820514770801300163c7426a8f1f09e611da0a2c5c31cee3c7413e876307f6) (q (ReplayFast.packedGroup 6 0x3cb43228f2a84570554115425389861e9a115cf031e52130c3d38d3f063e36da0dec01504be012a05bc817201202dc79884c71e59012e0238ee5008600540258edb0bb2175c76f8eeb1dce02dc2bc822b1a6a0f7c1d88edc809700540238ee5008616cc0de8edf05a23b9c02585eb086e0e941d483ad1a6a3b7400884c306f61034129872685a300540238ee51dd602dc2bc822b1a6a0ec40238ee5002a010c0de8edf1dd602dc76e83ad082236ac10f8339084e0e4451986930d0e093c512843b148d0a2625d8688837b3b942d985d51dce0a241158d350c5e06f42068411110e3b7215cc42f07410a261ea8ee6842710dc262418b85120a7413941898fa241248e540478312005402185d10b9e174c0238efb1dee134c77740478086173c0c482d10312062c2248015086e08c41c280468317005402185d10312098478641898312010c00a85d10b9e174c109818b05723bec7988e8104620e942618f3304fa20046a28393081a0c7215cc5d30b9e1744109818b05723bdc20a86451df2124626183a4808f08c421b87d50b62011c3e8869523110ae62e985cf0ba2084c0c582b9016e1914797804d0a3a1c742f08db8857308c420a84d104220a620c5ceef0316122c15c418b8986062c8cc878d042223dc69c42b9816e3c52109cedf1dce3bac1d284c30571062600a80430ba2173c248821303123c247828efd03763c020c4c1890893438c7914189802a11242e785d303123bec269cef3037719248b788048313005422484370b9e134c6238c4b1e4e062432381ba8313173c0c48dbc89a7112421b84d304620e16268838489a710dc2d881890fa220146da44498ba2173c2e98eef1e2a3c34788864908922832268c6930d221d02267c71f115913162b084a5074912c66dd86451b79124602185d3042612447768f051b5e1266352820f07d1124600a825f0427010c2e885d3002a3b741098eda89173c543228f1288ef3cc43228f2e886310c478444719a8a19146a142cd8d9e46d4166827288cb1f448248fd8855f10dc15744618fae305a134c2690e6111261078db080b313c402c44338e520c32218c6451e0d10a621c861c80871ad40214415886e16c454987d122bd0fee1d68351871224a43e684a50e4645ac250404380860d4419043d586722832022c4912019010e022804321e2055481d43b182721b443ce4045808601141d8835107f50f2648183f487772934410418b8f0e3c42021c045008605044fc82ab05f2062a1d8c3491dc50e0e32385b10f8a427c2dd8a93070632f21cbc2ab09ee0eec26885468087011402190f105df0844156c2ab0091069e0d384f7055617d42a3424b846210dc1774043802a010c1a88f011dc60ab47868f2104963c8a156cf210382005410881770da60ab21a8c045069313c4271424b886e08c41cb8d96845b08c40b240ad8422199a025c231086e0e244fd87cd052608b2021c015015a010c7808ee3186230d4792841104961f14824904706c20d441f984b1096611842b487fa8087011400a804b01de010a1a1c4370a99010e00a825f1dfa084400a8f050462426414c878f052640f483080428097177476e804b07aa084e76f8ee708220ce4437404b88223b9c118804b1dbe10dc2c382ef0fc502b60228015015a3c0477182131e1a104420a42139e46084c1188d3d04221d548548ffe815b005402285c101de02b412f8f051dfa08c421b87550f1e0bbe41a83c8815b1b1c76e8ee71dbe10441a182930ad615b2022c0ad064202b41a48045002a3bec77a8edb0aca3bbc1d88d370022065c17743b1876a0afc77b4349815a0c8402280ad1df63b6c00a9129016e19141d88ef885a3213c79342c7839626e205fc6f3017e0b4464b40ad858e0d2405681551e5910863c283e985260122056c01504c202b21bec4a5090102b61a482c7002a02b405b86451e5605560e0821102871d7402440ad86920b1c0228353002a050c00880ad07f5050e0aa837d1a7e34e46a0862f086e08c40a1437d86fa171c0df83e90986128424f86d9065905560aa83fb9e4207041f44349858e011400a83491e62084484c878d21063ffc6a2850d07263c54206886e86930114163801504c200541a483fb1a7a14341c98f0d081a105618e8f2287f706fc1f4cf2307cf08c465b83dda0161d521a4c015016e19141ee82111e5e08c41a4804887bb00541d8912887b742a484c43b18986170c25084df0a3a14d436c871d07e619e4206844911310e96250849f0a3a135483d434d88e203a2163c045002a3bac1a68eeb0aca3b7c05b857909860b1c24f415582aa1eb21a6c2611dc50d2614982988613031473a42b788261c5a123c1c11b6d08b613b9033167101161168eed008a091c76e82b71e0508b60228247045a3bac77d8f2d056f0a4c1088784845b0c2400a8247008a0adc1164331882646aa177c4ad1df10ade00a82b704be3bca15bc2930422097c3c28f20855b38ac1778774845b3b6c7728ee7082218bc0dec23106721d62022c0450612213a0ddc41109ae123c1a64045848e0a4c0228eeb1df60cc47984045848e0a4c0228eed1dba084414c82311e0901161238015056e01147778edb1dee10dc1564045848e0adc1498015069201140dd8f250c8a0d7473c41bb802a091c15b829304be0d22022c5dd052617041d28f0d0822) (ReplayFast.packedGroup 6 0x426208fc3db023e0f5487842ad8c8e133a049c53f0c5201841ab87cb05c6024c892411f855a1c541ee853f00c2053c08f42ad87aa18dc1ea820f018a100c1568e80880719245068e7c87d3110c509820087bb0f6c1ee80c507aa36521eec3db07aa083c06282251c190f6e03186b886d30da471643d5890a0a5206ac3cf01a90e6e2ea87648723191c099c2310faa04cc81a429580821d4a100c7810f2645e209bc7930f0212a2020c041018e04da0f1c1bf041e050a09bc65101f7030c07d40518a720132020c04100a204dc0618d7c826f083c210859080a30104028813682ab08441124137818608bc0aa8da280a304dc020860901ee083c06380510b8e12641008fee80a3010407b8051018e0e043b2829503c6097214ac1950bb504de1178041026e0a546f3906f0efa40cc413429581ee09ae0618ea8841b107c2ac826a808304dc30480c700820a54106870301ea0e446c540f58c1214e402680f48723346c18f8e62841b361435d82b31ca504160618e128083031c0288609052a08bc1c885c30e06010408281bf07ba21c2082c6092252343429c804d030a12fc106404180820bec0824391826e030c6cd80411a490ca62218aaf21310bee08b8459030a12ec00184eb05090a5606380c3052a0e4c8cc8559083e09ac07d4295826e030c6cd80c309323aaa100c539040109ae29c804d08b2100c129c5830e2108fe22c818509aa12942154105820a35ca111c7871ae504de063813703c6224c0618e19045e088a112c3e9118d088e0a089f904f20b548554137818e182406181371c3214e422c818506de0d6c2be86e70ab6168433a83111c3904de30482230a7211640c2836f06b615f4373855b026e1682111c0c3018e03ea082c22f08860c4438f82790fa620f44568369071a18ac3478dfe81f73b2424c8da081eb0c141b7847280af015c135860480a3031c02840dd803a139407d823e80b7182401f85370aa6113c2f38023044603d41d0405180a2041412985d100b6018412e832901b9016e30482950382016c2f382fb01b9016e0e0840d00b637ec36b820f0eea1cf48278ec880b70ca402d82310cce083c68682251001016e304803f0a6e154c2278023032a016c05583cf09ca0e82194c1c105f70bec67380c30ef2420c36b8da085f7193c33342958ba209760618ec682af1de4404829481bb37ec07b8e6280b7007422783cb08fa225c169809b01ba055c12e805a84a7041418e422584f20c4208ec539044a182420587250736113408e422589ba188a106c45909d6173c29c860905fd041629c8469020a014209bc6750b4504166b38539094218240a4836f0ca203fc32d81950486198c19481370b9e15f4377840f043e041209bc1950ca2078c2ed40518eca094c09b8051063a0d5c304820d02fe170c4498a0d044a09e42d18e651ca2362c32b86550cc1094e1ab860904a604da054c18508b214e430480a909ce0bea09bc051026e0e440568fce872305fc1c880ad1cc10e461c882790b450e461b481bd1bf10e166fc8369841e08961ed817a826f15943b28117030a194429c81950652065412180ff0cb60c4433b85cd01fe12fc09b8225020b0c8c4a48a19020a25e2028c05118b50c760618eb280a30d5c304805104a7083429c912908b20614129859701520bee17f855b0dda1ccc3734253830a1294328832304a6361c72682d1883a129a129c3230a721824100c22f060a1bb416a82010f1e1e34804908310ea36440bd415587ba41ba028c15500a106f60e0888881ef083c447405180a202de0618eb480a315947f7404783820ed43ec8d9100a1011621b8a928087012c22480b70096011c02181bd008a031407b85d71ce103de3248e80808b02dc00a8047009603dc0de8253018a10dc73d81c10462131c0be80450f01094e7378047009603140decee3037a3bcc115c2a705e503de05b804301ee192442785d5061103de025804301ee012c7718047037b02b479040f79de6176478640b7837a40ac40a9033210602dc03f8db8816f06f402180b70456175c0a0827901ee36b2115c1bd0086011c025822b0bb60b4442780150086012c11581bd008e176c1688817207a201412942d18a0609e407b8db484a7140c13c8252845702dc02185d900960c8205bc04b008e06f437f80b6837b012c1b440b7a0763c82042c02708d213bc28e849f15261294217876b184d012e1a480b70096011c0218015037a0b44042831d05f608ac1ea84b085f70bec40a902b101640cc1c28391041e20e21c8c5b31a0a00440b584a51b7a36543af8dba870b3bb4281827901ee36ba18ec31d0dfd02161688155010a0e141c883d5841e0a9c02440858b660f5426187ad09aa02121eac3b5057e3c121c8cdaf032e004468243859dda0ec469b42fb902a420c80e42d19e0639ec17d8f2b05a22054841900f1b6d0bee026851d0e3a17846db422b9df6191477c4101841e104c25340b78096011c02180b70bae17540808eee816f012c0238015016e3c3c788825f1dfa39d4115848b1e2609f4129c0f71b6108ae0cb80111a7208ac6d8410182aa3c3a05bc04b008e010c2d980150bb202dc77d8ef51dee097c7768e7104a63be4322827d01ee0402129c2531a6e36b4115c1cf05f502de00a80430096011c2d980b7037a08ac168831d88ee199c10784b085a3))))) (q (q (q (ReplayFast.packedGroup 6 0x1040218349016e0b4472c80c304d63b4c0e08ed10c8a0d3a0e0c04d0a3a105c38e83f2816f097c0088041041902b610b80ad024a02dc0208155008600dc277849f0512097c0bcc0c31d5502de05b81f50082055402180c31b3902de0aa80410086004405b4125806e01040fe81e3002209740fa87ec815b0104056804302aa0104056804303c600441188af9227609e41498125038205e2056c0ad04450a26234852f09de1a641444223842e004411180b700223964234852f0a3a13bc01b8023046200440ca8101041e224421783a1049e1a241e083cb0d7a0aca111c01103c6097210bc0370082085c0fe804101863b0210bc0ad03c601040088fdd041b0554168804a83fb00ac02141f5841e10820f1c03700560d320dfc437022506f626a82930fc9050e21b823111d1044e40b8a93207a124c1c640dd907e123c24b907080bf03147524011806e0044015c2e315f2017c0a7868d060644d2008c113005603740208043042e062406183491dae36941078011028634ba008c011032e12b476a41138056037402083470086030c75b81131b3a0c7c6934113872610340088197068e08c408981bf1be209f40de41bf841e1ecc22b4113868e367475c820f06922834074c6451d750376015834d0082010c06e80c301d207d40898d7303c637ea089c0c3086e04dc82483f50226415c0df8d2a83eb0e4c2068ec9063a161a074cfdf093237d206ec02b069a010402180c301ba143403340dd9a5606fc106402b844603a406e8041008600dc06181f5005608446928143837e050a015c0c30bba01d401581890e3a08446cd841703fa0fcc089820684d31e4c3ba807e844b041c03942238446097c0744189886e062409b42238082010c10bc0c31d8212646cf40fb90e63b32074c04100860d3443e804100860d3406e819d01863b2409b8437082241241f840dd86a203bc1a880e90082010c06e834d10fa00dc1a680410086174401180fb037e030c10640fb844a088a074c0dd069a00dc07d8351042e0f441f2842f06d2112c2e8832f09da03a429784c10ab60e1413482c4870b1b9c73486ec86d33ecc6f2820f0462105c6c0435181f6010402180dd1bc23e9410790990f260966751873d08a103ee12c80ef069a010407d804284b3010402180dd0186019c6ce810182021a6c1a840dd80820d341b480dd09320962096c12d0a810da60208fc9093237aa1a7c8ad0eee0d3a06ec0dd1fbd0d7e1a98aa086a31f6c3f087e921060d3e394807e869b0104130c0c7008509660778df483373ab43238ea682f305e4860819a824b2be413c8384821f0d4c4dd41058d16049201bc10f008200dc021810515f209e40aa826104b2398a130c041006e010c57c827905c609644fc82611cd5096611881bda15a1d52087c041006e010c0878155a0ca14f419382e3060a1baa087c041006e010c0828e5b22760b8c1498e5d0462068485b89f910c6397a082c041006e010c89d829310ea402c43b40f7887a0fc2032c43706a100de07b834900ca00dc08280c31c3e00d47104105837a043c082803701ee030c70e84911c250196082803701ee010408780ff018634540aa80651c2505561af8e1c820b00dc07b810502aa03fc0158328820b00dc08280c31a29041607b8037020a01b40aa4105806e04140dec10f04be03da0aac0c31c29043e01b80410186385a01ac645006903760778fc8806f037407b81bd006e043c061836901fe0ca201bc04101ee03740de834d032a030c69482591d7e05541da8739006e02946cf434d81fe030c75883298cb601ba0dec329021e0ca407b804103790d1e2e885c3073e0d3426184bb017e190c31d847b0e62401c000858e8653010407b832901de0d1a168c0c31d7d01961ac8065137507d60618ea481bb0374087804101ee03740dec0c3045e03fc32d8381032a09241218ec105a2110c18884d51316127c08681f514e503761a783dd008203dc0de80ff003a11a4277851d0a5e14d406e80ab07960e8421783c8837b030c0de8ebe87bb030c1a78369837a3ad21a7c0f700820d3c2868329068f030c1a3434f8186010407b80ef0652097c75143479d6e0ce621e80828653030c0778eb0863b412409b42d187d23b0214ac6471f59091e3238fec82ab07043ba87810df5043e21c8083845e08041a790490106043c1fa40f7818e055407b42258e521b32106c3e71d9106760618ebc81ef030c70c40938c92191c7364067818e0c72020c0670ca2024c03385390082128c08b84d500c6388c07b8edf07d23b9a049c0410126030c707409380ce14e40208093094613541f4811f81863a3a049c09301ef198c03340938082030c74340678082047c14a83db1dc50106033809300ce1944020811f01ee36d20bec23110a903de24c8f2280cf0f6c1128041023e1824033853901ee389c6bf804d1c1a38bc13e836881ef14e4304822f01ee36bc25184a1022e083426a83470a16000c6d8871b0a6610bc0ce824702f903de29c8609041e03dc16884a30942045c26a850b00060ca4782820d0e3614cc0ce8f2885a314e423484a30942045c77e8f0f09c213ac00185c30509019e6da8e2b1e02083c11780f71e42019c3818f0d1e4e3c8c352832908861a5438f8788844b0f6c020811f06720f7429c84a1094a08941688d7e87bb089471543d5842a) (ReplayFast.packedGroup 6 0x34c0b980e680ef02dc06981730096039c0c4831d074a12442818025054e1cdc13b8d0701d60b5414884d50592462427d87cd044e01da0b9c155016d04f68198723027902de06982af016e1d4c02181731e7610dc07fc0ff005644ec0ab8e38816f2d6405b42af82e6034c15782610287031474181430ace3a420a1c4db165a050a157c0d30407031c5ac8042836f0a9c0a787e5095e21820b9c0d302e63d5a040d0db010105ce0698168825708c4157411980c20bd428240f5a01206da069c0d301c70f6c19740d381a61a0c07a40d38702034c1a4820281a70fac03181190a7605cc09584a10946013407184bf093610142c0845d01a611d41a482c48673110c396432f845a031c878431f800e045a095c12b0d69071e22c81c703090b4674380c51ea10ae60618ede8513018482a42039d22030c77540e381c6080c0b44237818e00520b4c0c51d11043e1da876681c705a40718155021d05ce29d84a10946142c03184bf093605ca087cf511eae3d847b182891c72043c7a3867d0e3e1f4a087ce39088608dc2bf8d4f00c6043a144cf6105123d1c1d68dc7046220ea144c0691a9e011e0e583b5008d038e10180e3002908b63a98ee2840701040b4416182c2205a0fdc443046e15fa0b4cf3907b605a20b9c2f5080905a618e8eda82cb000c0038168827b10d421e8235027a1e520afc41d045e085441d87590bc61b4a093c497091e41ca08dc413107d03be0628e96810b083c10340558c5e19a201bc03709de127c14484a503f6198c07780230aea046c042812702be0044101805502e63f9c6b7861302c905ce01b84ef01de198c24f84a502360214011857520ca07ec144812702be0054008820300aa08b41688173063e35aa116cfe51fd208b46b642039eb63d7c7ac831f1eb9057e2778663010a03bc08d8037004615d40fd849f094a0a240938f831f123e1c32285b10f8a057c6aa80551baa0d3c79c41279f5e3eac7b58fad063e3ea2042c11b024e080c02a82b909de127c25284a30a3a03bc01b80230aea210c19780850c8a3814689822d1c110cbe7038e03045a344215cc03709de127c25284a30a3a07ec0118575108602141978ddc8407049c08d82b901de0044277849f094a128c28e8037004615d44218dcb1b9237341188dcf0902191410142b9806e13bc24f81fb094a128c28e80230aea0ae40428843065f19146ef42b99e8204046ee4127823600dc277849f05121294251851d03f603bc0118575024e0ae402a8509049e14441d080eb085e0a4c1fa87e30e4640241978a971f7a27546b1432f9ac23eec0db8fbe857313bc01b80230aea07ec24f82890236128c28e8f751ee619142848a93049e0ae2093c12700223d247a58f4d1e9e0c7e35982310c8a0ee4101c82d2069049e79a8f751ee63dbc240827d1d25015601b84ef093e0a240118355001e003428483cf00a9046e01b84ef094603bc011857503b613bc251852f093e12f434480370046046c1d083cb07520a240fd866301de049c10180111eb63d6418f817d1a99080e7c18d551f0a0afc79c4127806e008c2779065094607ec297849f097a046c34483a107960ea414484a50a3a198c0778575024e004418f90711086080a18fc6bd1e92011c7a54127824e210c18f4127824e3dd2194c15500950c7e18f8dd0863b030c741412787d6012c213821f1ba23a4c18e8825082e049c2ab894c863f097c6df431d9ba23dc47b98f6f104a191438941e78f3627520c9c215141904760dc90a48153079c852406f842a1c4a036c5c509f100de0368719015201b429c8609006e0d542e490d1023a000c22c818509be0e1437c86750c1e0c1c0c9406d806e01b4037803685fb030c00a42e981863a8208cc53b00c6052201bc663006e0464159c15501cf012c071c0c31d1100de27781fb023200dc0088f84806f13bc0fd8119006e055419484ef03f6046407780111f06009c32d80e70a22038c1e583a1085e17f214dcef7050b009c40c426b8a3217fa090c11f1dcd00de72080371c6d029e090827680df01bc05342578f021e4c2d7422384de14520e7c19110d6064a08cc1cf044601be0b8828f001e09d4234811900dd088e0e7806d07d6029e2778027093e14242a1851306960e8203cd0b7036d01b6053802709de004c03684a300f205aa106c2790bdd073e0e78011044613bc1068469093e0ffc7194223839e00440aa865b04d6095c111426b82aa0fac0e783390095095e1f58155009600442778565004e42bc073849f1eca0a4c28884a50cf6038c6a883cb074210bc0414223841a3d2a0e7c167039e13bc1069065042f3bb40618e92839f13bc20040f984f2002a064c1cf076e03e203cc0c90976111c03c420d89de01b4832832882eb0d5400e800f02ea00320dac4bb050900a601481b483fb16941a041f584ae197a044c593011102fe2e880be83c717441cb407d883e01f2008c16f002100ce1d4803281e7170407941c1855616b20b3c5d90d6902262aa81670941015602a80890741055e14982e8824b00ac05bc753008502b61188828808f055c65b40358a7a0bf47b34011808204940aa8043015a004406181f51b3e00dc05b804102aa010c00880c3069236a40e08d03008e00d426a87ad1b4d07061af86d1095a369a05bc04102aa010c00880c30536366a008c01102aa)) (q (ReplayFast.packedGroup 6 0x64c1ce8ed08327069400785c507ce3b520b0c081026e06940618eac826f02040c980c304260e6421881370fa21f141fb8ebf0ca211640b08e1a88633b3c0e38ec08733069402e820b047e3b041c2ca0d0c8a124a11fc3590a72182422c844b003602241c24213847e030c1ce839904263b3a1ccc11f001e17141f38e1d002e0d240e6c1cd1dad08fe11f80c31b4a367c09b865108b21f440b08d7c847f030c6d28399026d064e0c980c31d563a9409b865108b21f440b08e1283271f1c0618eab026e10dc824884c82c313544424081806e05840408d39006e36c401b8efd07fe3c42040c161006e064c11f808108820c44147814109150c466dd8f2b0dc614e41ce8014810306a418883af086202040b8828f0006045c13a801505c2047c09084131c5a29fc217845708e3062c01e445782da07a43fe858b222e026a040c3af1e5e08c40908081002a194471744319b76115c6dc43119a86115c6a0423f82c2064c325823f075e0c4426a8f990f92416c308836306c236542528413030a0052188c4a308b2147400a8065210a36e211fcd41069211c4099419383263c1c22b8f04832736bc32581699e0a0d24218819282c305842348473018600dc6ce83ff1d6d05860b0823f08ea030c18881691d9e3b54371834903b5124676881c71d85122e0ed814282d30ebc061816906230ebc0b781370622115c3e890d31f32048426a84591d8505a60d48ed51b4a05c40b684490316000c08b803d1d8207a408f84130ffa387453f858b222e05a223ac0c31a620a3c1888d2e847f05840618ead051e0c447554161891611d4061849102c2125411f8d9e892b0ebc03b823f0c8a050c28e908509270d24762449186923b5c322807688eb030c697834908ea34ca245c0c31d560d2475784758c8a04ca239c0370186349a234c0372375115e1188d1d051e0a4c13a900505aa40a2226c0c31d710886110858d031d03a60748eb8889716ac251444985c20a8c13b444780723b5221dc00f03de16a402e4435842a105c33f44338cd63004228411189960442215c017196510868a18d8a881f36343ef8db688173b040a38e1c8813065c0dac1b5030910160098288880708c488f40f3878a03ca200c013032d045e001811687ff08c410a883b0e6a00c41e643fd8f7e119a029c18f09fa162c029422f9bee35ac72e822f0e950a5614a8fa6873b104c1d6839d149a42121f4c7c520920fa2131c2630c120d5c2df8221060e2164407869d0dd10bfe30487110b060bfa1fdc43305610fa620991a70fb50f9e12b87d1209247321f2c35507490206221808087bb1c7c72743d78c1222721e8cac91cb50f3e20b8506879708c421b8890879317fc38386028233164c08c43c184621e8208cc59502310eee39490b70b5d00e62e5843704ae1f4482483890072161a1dcce5d03263622125c5cf04950e96011912481a7191c069402f8b9e00ba1cfc35b174907ce2dc81f2872f00dc41940298bb200a2144c357051102262cf8088872700dc8e7438d80963d52194c26b1e75069e061832883130da40c481a681670b8c05943238562433c24e40a586462832040c61d014a02021b4c0370405047e21c811e86bf19141fe417982f23c121a8c7290ea90d3e32386491f850d367f186451fc10d2e6ff86451bf90d1e324884486830aa47ea4309818e0c2215ec41705790cbe22185fc84a70864440413d8e8604f20dac4bf0a72116412981b4822710e4089410d846a110c3b7838d021a4372112c73d04490c7669e83af1e0101c610c841d00e10bd620e823500a90b46107881d189d0b163908e568287128c0a184a084d7059c13542b98f7e146a123c649048d0ace8de8270855f19243238fda84d708ac10142618c8e031c799422d8a2a1b7420442038096020c7aa404f8ae6013c2c341e3886e21320dfc1bf03bf125424b907a823314dc08c41bd81863c8a0d5c0c31e49069e0418f628313020c80d4169885e026a0abc0c71cf905360338f0c824b1b0c40b40ff84d61802071c1df007900be2d286c907ae00ba041c04b010600dc74381550571020e092814d01c6055c79d8e391eae10f404180ff1dc5055e0a6812501c605a45828753018a010c707913b087a055a092c0e3024905ce0f181a6829b059c02582d08243104c55640d389561092025c0d300960554090411f8e3e0f243e983ba80ef0ebc1fc404b823e10dc1f580d300ee05340b981550096062418e4173854e09dc68382d521ea06ac27d8227082241da0a6c0d300ee047c0c4814d02c2351a0a6c6b50ba605320b0c3af00c9053621b821307f6372203bc11f01a601dc1f5815518ea012a08fc0d3023e0aca01ac3590069047e06981610be6196c1a486090a72061422c811f070a0a9c28184af0cea05320b0c65101a5050e26a870c823f0104304853908b20dbc71884d50afa039e8d2876e81a7153c073822d01ce01dc7a3811f16b23cec0698e391b8e240c22a40d3886e034c3e6877d231206f4802411f81ce0f6c7ab40e781ce0fac13080e702860fac10140e782d2031c06283db1cdd034e391884a816f18a438a842f081a153203bc0b700ee034c073811f009503ae322816081cf055405bc0771ec6406c03bc0b701a605cc02580e7031201dc18e408789aa463203bc0b700ee0ec41a98503054e341c04340e7816e) (q (ReplayFast.packedGroup 6 0x378a0cfc29507ba22b2084c17d021200e40cf81bb02ae031c0df81731ce9066e2e5806503361cac31a8d9a837703140be419f801e16d489d80b30b6e0a4c37e80c5032208c40d0877d2012274c40b862b0c8e10f470f41919daa0ab470e417d80ca05f475e856705f905f6032856702fa030c12e417d839636d2084c0390b960194084817d0ace08da0bec5cb0ace057e06280c710ba05761878e7e821304247ee8d691fbe05f47d341098ace21e40b9810882433b240be8ea6807300e40af815d00722be400a812100ca031c7ee8fdf069a100c6b4415d8072057c01c8af903e60654053815c82bf003c005415d85860642090c0390281047617082a504e1029e032801304e6048414980a6800b0014005406f882e013a01cc11d00de057401c8247115a1ca417e8d9f07aa3b0201cc15d00de047401c815f033e007435b419f818a084c0dd815682bf0314130815e82bb01bc08e8039050e0a2c11f803d0152082c0b98237018a057432385b1141a412473e83cf1b49057673f8ed51d72149c1e5406f823a00e42b3806f048e133c01583b880df44ec149800f00ca0574062808902be0b340cf8eb700de3ad20cfc8172012136c3ea82bb033e21942f28ece859b04cc6d2415f9dae3b4c0378da882bb0d5400e815d074a1adc0af84cf0af639b40698d9282bf191c0498e0b1ff2057c7e142618c920982163cf0d02563c8a11fc2e1054a1c2c23c85b9186d047608e8065080e08fc12ecec71d9210d46d0423f80ca080406181ca835703ec11f8645035508fe0618f26823b019408e82219fbe37d410a8a0d0ace0d3208ec039044244ec1498065051604f44dc888d02390886032803904421a0c322834b1fe210d47fa4221a2760a4c143828b00ca04f4446803d214a0a940dc834b11063fda09ec0a90416445c2c5842b0279079e0638d1e807300e40f382370072079c0f9c0c5018e39ec73f8d951cfa191c03741e7807244ec14980c50ace00ac04484cf058d0226324886c807301940448407011200e4032817303ce019401385768397072c79041e7804e07460618ecd01f607420e5c4351e4505860f982768113022401c413d87820a62075cd731a3604f43be9090811344ec1498065032a048404480a71fc23f7475e80eb1f4d029e0e583fd0826079c1ff8fee81130b8c89d83550516004c0b080890ace0e9411083370b4e009c2dc839708b643841d383c30a62029a0e5cfb11bca10d47d941219ad235c468684351ae504260a6825d0bd63172075c4b50cf500e6032828b00720d6c21383e301d604d443c840706b60dac3f9814d08260ebc090908512c62ba408480cf1cf903ae1ad913b0526159c07581930396079c4dc84110699064e7f88ff31d8e191411f40eb9aea34346958d770c8a0b3201cc06501d621ec032840700ca0534009803918b903ae032856703263ed47d88fa11ab603ac7db41938ace00ac207806500260cc40c9834d07a1064e009913b052601942108fcf03263982210c1cb13aa1e043be87d10e7a412481984212002395a210cfd9076a399422f8e668663004c1a9834b0661103e0328d5b1aca35a40c98d1a880f067400a43fd9a1a37e420881e687ef0314754425d84ba3c821f3c85d10f50f6600a8e79100e3c920aec3c7110e1e9c3fc855902b90b0e0e782c304e50e763a68e7c8733369c6cd8d9d1a0602446d44385851222b456483bb1c3907560ea85f6858f34541638e1a86ff01940a384cf1c310de60618147099e38aa132c265059a0ff46ba42659bfa051468640bd803a003c2e5807d078e01a43d387f907b2145c13280bc86632b2421041c18b9e07020f5c28703d50c4625a8c27077e08fc6b842cd896a10920f6c5c5050e07b40c8423f9f9e05147d84213818e39d2100c0c31b69064e00985cb0325073643f885906d9064e232820082c313341bc837e81131484292837e80cb019404482e31ece14f48328521014d047e118862681d30b3489b842281130a2c3a7406580ca004c0448171006e03a403280130b9602240058287051609e40b584bb097e12940b88037023e11241a48689007a3c5416684811e1e0f4c31d81e90c09047e0328013011205c401b80c31b3a3adc10a816081d31134789408980ca004c2e58409011200540b883e7023e38b41a4801f1e6211dc0a9408980ca004c2e5840902e203a404480c3088d060e39f872902d301cc083c1070cd503a603280c301d2004c2e5840902d23b0410a838482d3030c0098039023e38741a4801f039903a600985cb081236941f38d9e8113030c76140818372101a032c081034a003c01b80e900ca022400a81470305022601b8efd034a3c4c73a84b51b62104c42183650a3a1f0c251844b2066022437582d50cd501960748081034a003c0328f0706221714797823f07ce0052032c0e90102069401b816900ca064c00a4065801e01946ca839d1cf617141f38e7c80cb047c00784b504260194209839d11f619141a48f2c80cb103c1d680651b71084e25a81a5001e17141f38db9082623ec1a4847682d306940b48dae826f0c3439f845081d300dc09b8081034a11a406180e91d62064e32881838a72061422585430a8a060c22e86ac81d300dc6ce81a5069200dc074833082c328341a480e8826f02040d2813702c2030c0c98491047e3b0a0c9c1a51b4e) (ReplayFast.packedGroup 6 0x208201cc2cf031900ce2e58408805b00bc1e287f8803303146f64005832635c2001c28703f209ca000c0010c1200142e4802d113a0e6c00c8002805b00043048357000a434414783db032a00b42ed80331a3a09d40d4829305c2062c01e81e90ffa082c06280c7073900ce002828f00020f6c0328d1d04ea0a4c16a901118b900b6081800480330a3c2e4860910fe0db40e6830704c60aca001c28f0b9218240b88d1d04ea000c1164005805a001402f80c5000b0064002802d8002006401683db00660224099815680670314016c02d003200043048065006603ec764901905aa06a4580403380ca00041ed8609006616cc2e2862d078221e40d580c3223e3c82019c0010c1213e4032800107b621e40d580c3115a3c8403c8f22805b0064019802d00020f6c06280c710ba347c73a8e81012239fa019c019005a019400083db0fe621e40a680331d4e0ffc76440338356030c1328f00805b00042e58013003200b40198089070900ce062802d8002004c00c860907b601940d581a9051211241e088ed0171006600083570c12006c0328019005a00cc01c804700bf000401c83db018e0e4473f40479d4e3b1c0b982311d660eb441d8da08073003c0328ec9028e0642019c0c502e6019400083570c12006c00c800f005a00cc11883db02de00e40a380c308363c84786859b1c5500e6032800107b60534007800107b6019410082570f8a030c79086391e0100ce1ed81bc805b0064007800106ae182400d83eb00ca172c05e802d006600e411883bb107a22b43238ed11d72369c31780550672103470f806101e100e60078ed51b4a0854323910b081500ce00083570c12006c34180651d663b2c6078c0b1d8e3b246d083bb042a18bc1188831107a0f343a6811f0c4a18540e281c9062a10fc38286f521fd00b606280010032003c2e58065017a0d5c304801b07b606f411883bb018620f40348f211e1a44342218e2a803300041ab860900360064019802d07b6055c11881e70072031c42a8e7a807300041ed885c80670064062802d80020d5c304801b00ca00b476381211a5500b600083570c12006c0b9806500020f6c43c80c31e423c8c786831d0159006600083570c12006c1ed85cb00260e6c00c802d018e0a2473d8d1f1cea39f40fd8e0c805b031400cc0010b960e6c1ab86090036019400c8ec71a563b240238eb2803301941ed83570c12006c20283c103ca082443c80c30f1e3c8407a8f22800b003c00083db00ca001407d837e800b06ac1bc40018072019400c800102da2cd400280c5018e005435b8e808003006401c85c500021dcc02e81eb0516082c02f80330b7202cc22480b904c240e2000c019000208dc0008019005a004c0af40018072006402f802d00060004009844903521714032913b15f20b8c01580b3020a0a4c14e818101c216e40a8803d01fe18ec22d9127014e091c0cf87d5045d029e89d8293018a022405383990462085414c40a782a63b5a016c05f007200640f68449035200f405385b90ba202cc06280c7005a005205cc5a704ed017e00c8567046e159c00c8173018e0314016ce7d037e39d200cc03900320a3c68e827503520a4c170818b007a07a43fe820b166a019414c823118b9001614785c504a20cec28085cf000a047437c86730db61b5414f85f9007a07a41b6401980ca00e402f802d00ba082c00c834d141a3f7a00cc039005a1dcc145805f0b8a07ac01985b9016605d403281ab058e00640e84033801e1714053843a805b017c03280b9000200b42bb81d1033900b605c81a900260004001803900be1714032913b15f20b8c059810505260a1c0c381810b720c9407f803d0346058c31d802b01c2054406d845b074e08841e081a10f0241243e287d101d600b401983e10276048c28e83f5071e0b141b18429062d02e601c805f00ca02e420381a903da0194224803d014e17440d582c7029a030c0958ec8817306a401c81ed00be02cc2dc80a7089200f2053c5c503d2063c13380fe80bf017c01c805d0b8a02e4032820b02ea101c4fc82d5040e029c3c740b980ca00e402e87730516171489d8709052604f4065405f80ca00e40848567080e019400981a9026a109c1b587090b9e1714172800102820aac4fc817303820a1c0c3818102c20b5436d86e509aa143c27a803d052e158c07280ab02b618ec05c860104da0ea411382090f1e40f402f838b00cd042601c856703da01940d48709007a07a420385c5031e27e410585c500ca0b54103878f02e6029e02f80c300ce092c764405f9e46092c786403980722cd402f8109014e08dc14785c91a3a1454378827505aa05f410587fd0372415c0ae417d840e1e34415861882bb2cd479e40a7807206940328039166a101c01c828f014e05c2084c1030071017e01c8b350212017c42e410980ca00e459a887b00bf06c401cc15d0212019401c85cb02fa017c0e580650072172c084815d018a05f202fc5cb00bd05f67f08ebd069a3e9c25a84251be905760848039035216d4059817d02ba03140cd417d821200e403281bb04ba01942e5817d0b6a06a405985b10f8a030c1ec41bb80ca00e408485b5035206ac059d13b05c61f74059417d9f6e3ecc3fb813282bb0314063815c821300e42e5806502fa04240dd80c503973b0c0698d9e83773eac14a82310c6a)))) (q (q (ReplayFast.packedGroup 6 0x65a058c22b0095005600a800900f237640aa822b0072012a00ac00900f2071c00a825f07be012c0538dda802b055400a80c31b3d029e0aa803880f7045c0b84073845604ea004c009083a029c10a807b021a033c1b2870f0f8618cc318873b20661fac03982b10cd6313c175861f04660b6430580b10f5501ee03c8215014e1074004810d019e0d9438787c30e7640cc3f58073056219ac12682eb06160b643d48799170208e42378c4f00f6148c09f40cf842a107432984b3096a0c8c24e882f10621cf439480730cd60bac067410d842a10740538009115a452c21288570e7e1ca425984b50dea01cc15880cf825e0c2c88340a7883a002410a810d014e01cc39e882f093a15243c982b10cd60c2c1768810814f043420e8009090a033c24e882f10621f1439483610cd60eac17580a6819f033c10d40a7819e152c053410d842a107400483650f861cec819881300e60ac4335849d06160bdc24180d68013085420e800906ca1f0c39d903302d10026004841d090a129424f84d5021a28a41b0410d821a107410a83ab026e20c424e812d0e7a1e4c33582d701861502096d04f025a01ca09bc2150305043620e82150c8a3df4112914a80b3045c0c28171094a129c0c44009821a04dc083841d021a01640cf87930f8a0fa4420819d001235ba0cfcb5f0cd5041e20e821508ce0ebc3e1846b2066041a09bc2a7013a04ae179804a821b01e408680ef069204dc750410d80f2194422c845300ae13540868f9a8073277c16e844906ce00e4095803d033e196a0a7c82d0109038e0d38503054e06dc0a787f11a0e038a0d3c2df21e50576242807902b9068e3228f7e83431914088419f847613ea087c4432056274c0878d5f046a44320cec4671af103b67e380ed1f91066e11d823d0079065e32880ee832b069c7494193806e01e47b44191806e12140ae8f690202374a068c21901a2033c0bd869f03a5023e07b8f8c801b004c1aa8027011e00320c6c0f716a1062e0b98f90830f10746e9418184d601e40c3818101dd061e13580790205060613580790276062410781311f1903ee323811080bf171c02f402f8b8600ba044c08901f504e619a813880131824004417d809a0c120bac00101dd024e02b8092811f0694047411b818a046a0b6c24504b6075c03541678002058e008804a82c316242c2821c82bf149c228841708c5057619480371e6d055e22a8f8c8227044c09d41518c8e044a09cc333064a04a208dc38102e63a8474a80371d32192408d8d98823b000432380c182e20442055c0371d2a01340288110809f105c027409980260b9c2e785cb051605ac01e84bf03d2063c1338803015614d418940518c96014406080ee80a30d2474e8ea10c8a1052026c07900a2130c7b380370132015c02683a905020dcc021826b0a3a03bc3508156809b01440a881390132015c026840d09863d9c01b815d0239013604c805700a2130c7b380370f5a013459584d50a3a010c13580ef02ae10e450e838682bb1e9421c87e3207a1db41c3415181de04e6200826a8133130c36885c70272013424f84df02a20cac1e98319065a1b7404c41579ba63a543558f3682a3171c0cb80130da21944261837709be1d6c09c804d0636026c0a88227081a14741b480ef042207841f94151847607c204cc32b0132038413b414d9a12376c1a18dd0828b0d247bf4143856e09a2088c1111f1e3a7c06181551df103ce1b88ef281df03bc0a18e96805b03cc016414382aa0bf20a0c4111f0104f61558ea082473db47bb83ad1f15024e135809d08920aa41538167088a09ac01285df113e048c0498e671a36398470c8645076a0e540a2845f09aa39440dc827b00d60db43d184fa8127024c24384db018a34541ca8e1a80530a9c014409384d6227c04940bf80fa02fa09dc05707d9048e02b848c81ff0b8409140c18a72114c22c852d05fd013e10a804e80af015c01dc26b02aa196c01cd0f50352207c1b380250f72140c4ef82a709f600ec060803881db18bc10a841d0e1d015e02b80791c2241940618e2480af13c403c80571c92384406183271c49015e07680791c9600dc71f864b0c8a015c72380ff00ef170c08b81b480af01e472586451c7a015c0c4835d1c21015e03c8e3d1c96191401b8e3f01da0fe41d480771a2e192c007877303de391c20a8e41063e1164279805681ff105472040ed806e01e471f8e4b01fe03b472440ff80f2391401b8e3f01fe10043d683b11b06062426a8d170432118207fc0791c8a38f401b80791c7e0eb40a1853d01fd03b603c80ed01ff38940618e1081db191403c85f31c82105472340e5818e03fa01cc0e501da0ecc1658038826b0a9c16d828b04e104ce019826a801300241354033822e00ca041c0831e7d04ae22489df0247140c17c881e81df03bc7c040bf817e1f3c32083450d9e44dc0fe4121818e39c208fcbe9236e21fa08ece9501863bba088c0c51d3d04260628ea0820b004c324864702e23e72081c3db020502de05b81039de603fe0618e9881eb0004078ce93018a3db2075cc571eed036e0618efa8197120488e845e80df086403740bd8752461a05cc0c51a5902b61078b8a814f15c425b409187ee3ec203cc00100220622034c1f704d90106000804080cb18bc25c405f80fa1e9c1e38110808f10e43e987e91936) (ReplayFast.packedGroup 6 0x87c135805b00be01f412180bb00d1007e004804104d6040c020826b0c12227400880c7002d00662de83750c7a107c045837a802f012c1ed82ef068e3bea008c0790012004413580ea802300446ce8009003200460048011002e007c01980371f8a104c04e8d65057200ec7e74037806603140638b591ce9007e004800101d6007c01ad0f50352207c035911709f5004601a86490002004401b8dd3055237ca008c0350c8e00040088b35022100461548011055d00de01a8017000200dc0778eef02be3a5201bc0350c92005c1548fcd1e2a057c75d4035801200047bb801100123f4c32283408067002400080ea802f00cc06280170002227c74a40338012005c0008036802f002400b803307b63c3200bc00118ae03141848063009a01140288ea3002e00d469385f11d6901460628eb90612018c062804d09563a8a026c025019901160008c570077009415385de806b0024019803507b63c343238f12806f227c7bb4035913e00cc0008b351ddd00ce0048066802f01e400b800901d5007e00487f4802f02741354015801e348a008c89f04d5002e32986570831002600a800b04ee09cc02283490066059c005913b0022002477d40118066059c1a482e9001300cc0b380170222007c004801101de191401a84ac803f00cc0b3801702220d2400880ef1f3619141af8153003e015a004c033001604ac008803302ce03bc00b800b04ee0b8416a8d0704e600542e28287007a01bc03f839f001202a421b878a802f00cc005801704e50026008803302ce03bc004807e8023010401b8011002a01dc0374037802201340374017851e04aa008c00b04ee0b54019865108b2015c26a876e8017002c00b803707d6004401d8033032e182429c845900ae01bc26a860701cd00de008800b007600dc0ca803b006e03bc019800b04be012a01bc00b002f058c01940118066002c02580110066002c026803b022200542e182fb02aa010c0618050801700542e28017009a05f400981ed00160a2c151803d013207a4074818f00b20f2200bc03b006e01ec000801501de1714037807f073e00240f7805d001e082c098813b002e014c06f84c880ff00cc0378111174a136432280f880f7000401980ef051e06940378275086e0b5400482bd1ba10026019839f0012053201bc07b006d01be0198f710012376a02cc5b904dd00de29c806f06920a7407480590b7200dc25091af089605242a18559022901be00a81e905920a8c0d4803c80b300542e280370c0617fc1e4824f08fe01741f0404584d60a1c0464033806600ee04f8014806700dc01980791ef500ce019803b00f2013401b8dd31ed208540c38058807700cc1f58037069201e40888dd31efe085432285fb032e04ea019c349006601e401b811101de374c7bf8215082e19142d8881520564124415903323060812019c0330a3a00dc02684a1094a01e40778dd31ed22e9410a83fb012a00e630f870e806700cc03c804d006e03bc6e9884705aa3f5c0c84033869200dc019807903460442019c033000200dc0524033806e03bc8458dd2802b00dc00a8039009a01e401980130b96002c0b58279094a00ec7bc81110902051201dc0a7006701e400a8039009a09ac088815d108a01e400a80328073011401d8045002a00dc0378fa51bde00dc32881551f92040401c838c80df005401b806f1f46378410a865102aa3e7c77e84170ae60964417406f808a005403780870ca201141548015006e3f1c7e680ed042a107425282a10ae6128432288311f961ddc39481db00fe080a043c3e9105e05542098037042a0c342b9873f1e1e114475a406f806e19440aa8deb04be00e46e1404580f2005401b81931ef23dec3178dd3030e0bd410a861700ae20bc1f48196806700dc3228144802b00cc01d8014806b10dc2d8804509b21f4428e840d0946021c0cc4033802a02c400a802101c600e200ac0a100f200cc00a8035032e2e9426c4035806a028400a803300f216c43e88197008a136428e840d0946066426a80bc802b01e400a80cf0c8a03e405581550692036a019c03500f2005406780a1027608d4221806f0c8a03e4121864b006e004c2e5803302d6092425f811f00162a3c0ea864d151901be2218235205604948198c4f042a011e3178dd8806b012c10880a100f204340778437019e011c025864b095a00d4021830500de1c742c383f5021609f419e410b85aa09d41608291067e0c0c180863f021606ca037c0a100f2012c74d806f0692377a086c0a100f2011c1f58196808f012c09d8235008e116410884d5189e2aa44424047827603bc1a88046819f033c025800102220054000804d1d26030c0aa8eec819f028400a8079022201347b7832f00e6033c6e840f986923dd2050c117009a04b405080790221028608b812d021a012c00080130b963e4c07c80a106923e6a050c37d0b960282086c12d021a20548418211224601e474e412d822e09ac2e58013009a0d64154800b02d609e414584a5025e030c09681a722ca05b440f84fa825f3b3c76a84811dad04b67948f3109023cba086c349002a0434096807904d63e6a096c117009a0054086864500f2055408881330086030c76a4117802a05540bc410d821a3f043228e0105c605e2086c04d021a191476a8155018611da086ced702aa030c79840cf80de)) (q (ReplayFast.packedGroup 6 0x6c400240038312005c0088015000a003c000801300061ef40d88111017e001c00680091f16031c1428ef4801b0024000800f0276004c2e585fb041621fc03582790372032c0848f90800f00247c680c70535000e00281b1000a003c00b801100260004088800303322cac80383a9094a00340048001001e3e440038f8a801b2cac25281990752004400990070002003c08880c51d363a84003c481041a117a001c005002e000c00880270199000e2068005001e05d400a90410012001400b801102ca1034000800f022205d400a800309aa001c7c88f8b2056205c39386b32066203442986971f1a188430d8205010217a2003c00f081a031c0008013000e003409d80c507ca39c2006c00f02ea1c9c000843d02a63e6a001c009002e00440028007074e16e4206800f000205d400a8003027640ac3938723087a3e340d480b30319000e00383a107860e9c2dc8165001e003400985cb0006073c07e815903fe157c137400d8012003200bc015000a06240048001001e03941908001001e004c2e58353228604ec1ed822902e900560048005001e005403c83290c923d0a00ac00f00020414004800f00023e440d881a0801f00d41354005801e0a9c00b80150312003c04e8019004a0764002801b0ed1001600c81dd1a3a0274002401b8bb2058409c8129026a056a00cc097013a347413f80058012004415480930032006c1d683af0172001200dc009002216c43e88c2707160e2424484431d920c447fa4019801200440448277018a030c1718005077e166479140178312003c1b382a70042341c13b819b01fe06ba00ac189001e0024154803b113e027400b8019002a0f9c00d8011021e06dc049401b8552227c014801980121fdc1a78fb6802f00246378fb2802b0024048400f801e062400480f4801f062400b801902ea003c06280010c8e04442e486491d4204741cd801507b600446cc81071ce1003e0008175002e16c43e2801b001e03146918d9908ce034c20e80110222146c01b401b802e000400d801d0956030200ec1750002031447d840d0e2a39c200dc0c7002d00660c48017000200641718b350222006c08d801080370e0c0a8851d0e8a04ea00cc0011695005e00b80090002006407781411bae000400d8111003a416c41590470ca62c9200ec0090002085400d878d0fc20ac41f881c300723e3200dc00900020a3c59a82751bae3bcc74c82d50865006600080ef0032006c004800101de375c00485b10f8a40ac3918001082615bc39382b9075210bc7c591d102ae0e4a00dc0090002355c0778019034a04442d887c500360fbc74c401b801200046ab80ef07520504004902b0e4606a400e800f00024174393808f0a3a10bc09d83a3015e16e4001836f0079006600480010022375c20984d91f19005e0048001002e00646ab801b016e004200dc0090002375c00c8d570c1201b47c5841d057100660048001001e03cc004800101c9005e00480010c120d5c00b800f028e04ec6eb8171022219147c8801b1f160bd47c64017801200046ab86091bae0f6c7798215083a041c008806d1f1a3e2c1db80648017002400b800b01e1005e42280170c920844062813d0091005e004801f0022005c08886450315005e004821102de3a6400c8f8d01de005c39e90491bae05bc2288417008603dc0158072803f0024108816f108a008c6eb82ef002e3e4482486450222006400f4023908a05bc07d801901de0bbc0ef8032803f03bc0f18f8c8017002c062801f0242002a00fc00b108a0f6c09380ee801700240058dd6802f1dd43c988228017002410a841d0016005c00f838101de00fc03980230062050c2e88f8b0ae6204c02240318016005c00f80ef083a0372005c009006210740b7821500821cec81988130fd6074c1028085093a0934185882d2292002c06b88690f2e08e403a848f03010106018841d042a1f0c1b2800b008201164188729042a1dc40a7817a80831dc40bd8177056a10743e1836506c2127430b82f110be21243cf80d1050500c610a8041083a16c481588ad14ee450439e88130eee185c0bb82b503ea00c43f54041883a085400b801f0b6240ac07790492066204c8c18754802f2114008841d02de09a43e2904906ca078c077800b002e044200fc211070210740b7803f00e6018422780230082089c04d80a300e21cec3b887c3205605ec1b28657003e0442020c381007e01cc011841d040a015441d87930f1a0ea439e87c5210647440e9836502f6036474d403f883a08d462782f505a202b40d6883b0f261e3412a846d0f8a420c1b2817b09fe0ad40a583bc806f0f5c74d401f8032007c00b86090bce154c216817f0b66008c30485e7089e0184135847b08fa00dc16982410135005e00f8016806f09ac0208083008209ac108821f00320f6c10b8017073600dc1cd860900822114019804904461bc40228119016a113c2f3803f05a603540708896808b04ec12182350646011c50d4017808209ac00c83db042e004400b80c700123e346eb8f8b024618bc12940378012085c02280371f160d1c7cb40458012355c1a38d58806f03241db82bf006700247c686491f35006630485c7003e00dc00c8032806f0a3401b827505c211c201bc4490d4500ce004826b008200cc00883db01ca005e004826b0082005c7794033803e) (q (ReplayFast.packedGroup 2 0x240c48001000a003c6eb8009000a003c0c480011f1a0034001800702ea004c2e581b1005a00bc00887f9082e1fba006c00903120004002800f001a00447c5800702ea375c0278f8c801b05cc0014007801206240008005001e001c00680fb020500360c48001000a003c00183db0eae079429440078312) (ReplayFast.packedGroup 1 0x3c800300160002001c26b02de00060048189000a003c0038175002600040018353018a031c08e8e7102e6450c08980108013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35107 : (runProg 6 (evenMask 217) (s35107,get4 s35107 0) p35107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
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
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h54 h70 h74 h75 h89 h118 h119 h121 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u85 := (R u21 Z1042 21)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s35107 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5405,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1912,(R Z6196 u74 74),Z1912,Z1912⟩,⟨Z2677,(R (R Z7023 u70 70) u119 119),Z2677,Z2677⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4124,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1329 u25 25),Z5553,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2074 112),Z6396,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2997 u121 121),(R Z7200 u74 74),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u9 Z619 9),Z4911,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1556 96),Z5785,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2254 48),Z6704,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3229,Z7446,Z3229,Z3229⟩⟩,⟨⟨Z923,Z5221,Z923,Z923⟩,⟨Z1765,Z5996,Z1765,Z1765⟩,⟨(R u112 Z2432 112),(R Z6887 u70 70),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3505,Z7605,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z5430,(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨Z1955,Z6300,Z1955,Z1955⟩,⟨Z2807,(R Z7051 u74 74),Z2807,Z2807⟩⟩,⟨⟨Z352,Z4769,Z352,Z352⟩,⟨(R u89 Z1397 89),Z5577,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6438,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3035,(R Z7225 u74 74),Z3035,Z3035⟩⟩,⟨⟨(R Z667 u73 73),Z5014,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1601 96),Z5813,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2304,(R Z6750 u74 74),Z2304,Z2304⟩,⟨Z3318,Z7468,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5264,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1813,(R Z6042 u70 70),Z1813,Z1813⟩,⟨(R u112 Z2479 112),(R (R Z6910 u70 70) u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3578,Z7734,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z179,Z3828,Z179,Z179⟩,⟨(R (R Z1196 u85 85) u119 119),Z5475,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1995,(R Z6335 u119 119),Z1995,Z1995⟩,⟨(R (R Z2890 u118 118) u119 119),Z7099,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R Z405 u70 70),Z4804,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u96 Z1440 96),Z5648,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2168,Z6560,Z2168,Z2168⟩,⟨Z3075,(R (R Z7268 u74 74) u119 119),Z3075,Z3075⟩⟩,⟨⟨Z739,Z5071,Z739,Z739⟩,⟨(R u96 Z1650 96),Z5852,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2343,(R Z6789 u119 119),Z2343,Z2343⟩,⟨Z3384,Z7498,Z3384,Z3384⟩⟩,⟨⟨Z993,Z5317,Z993,Z993⟩,⟨Z1845,(R (R Z6086 u70 70) u119 119),Z1845,Z1845⟩,⟨(R u113 Z2550 113),(R Z6949 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3633,(R Z7764 u119 119),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3862,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1236 96),Z5503,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),Z6366,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2967 u50 50),Z7152,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u75 Z557 75),Z4828,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u125 (R u89 Z1505 89) 125),Z5744,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨(R u75 Z2219 75),Z6620,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u125 Z3146 125),Z7403,(R u125 Z3146 125),(R u125 Z3146 125)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5147,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z5938 u119 119),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2389 112),Z6845,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3455,Z7546,Z3455,Z3455⟩⟩,⟨⟨Z1022,Z5368,Z1022,Z1022⟩,⟨Z1866,Z6136,Z1866,Z1866⟩,⟨Z2646,(R Z6992 u70 70),Z2646,Z2646⟩,⟨Z3661,Z7800,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5415,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1922,(R Z6204 u74 74),Z1922,Z1922⟩,⟨(R u125 (R u113 Z2724 113) 125),(R (R Z7032 u70 70) u119 119),(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨Z330,Z4732,Z330,Z330⟩,⟨(R u89 Z1337 89),Z5561,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u9 Z2087 9),Z6416,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z3005,(R Z7207 u74 74),Z3005,Z3005⟩⟩,⟨⟨(R u9 Z625 9),Z4938,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1573 32),Z5792,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2261 48),(R Z6718 u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3236,Z7451,Z3236,Z3236⟩⟩,⟨⟨Z927,Z5225,Z927,Z927⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6006,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2436 112),(R Z6893 u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3514,Z7610,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1149 21),Z5453,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R Z1974 u70 70) u118 118),Z6312,(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,⟨(R Z2811 u53 53),Z7074,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z357,Z4776,Z357,Z357⟩,⟨(R u89 Z1401 89),Z5583,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2141,Z6533,Z2141,Z2141⟩,⟨(R Z3047 u121 121),(R Z7251 u74 74),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z677,Z5056,Z677,Z677⟩,⟨(R u96 Z1606 96),Z5824,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2318 u61 61),(R Z6756 u74 74),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3328,(R Z7475 u119 119),Z3328,Z3328⟩⟩,⟨⟨Z971,Z5277,Z971,Z971⟩,⟨Z1818,(R Z6048 u70 70),Z1818,Z1818⟩,⟨(R u112 Z2483 112),(R (R Z6915 u70 70) u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3594,Z7742,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z183,Z3832,Z183,Z183⟩,⟨(R (R Z1200 u85 85) u119 119),Z5479,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2007,Z6342,Z2007,Z2007⟩,⟨(R u49 Z2907 49),Z7104,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R (R u9 Z429 9) u11 11) u25 25),Z4809,(R (R (R u9 Z429 9) u11 11) u25 25),(R (R (R u9 Z429 9) u11 11) u25 25)⟩,⟨(R u96 Z1450 96),Z5668,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2183,Z6574,Z2183,Z2183⟩,⟨Z3086,(R (R Z7274 u74 74) u119 119),Z3086,Z3086⟩⟩,⟨⟨(R Z747 u11 11),Z5088,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1654 96),Z5860,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2360 48),Z6796,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3394,Z7525,Z3394,Z3394⟩⟩,⟨⟨Z998,Z5323,Z998,Z998⟩,⟨Z1850,(R Z6094 u70 70),Z1850,Z1850⟩,⟨(R u113 Z2557 113),(R Z6953 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3642,(R Z7772 u119 119),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z262,Z3873,Z262,Z262⟩,⟨(R u96 Z1245 96),Z5508,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),Z6372,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2984,(R Z7159 u119 119),Z2984,Z2984⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4860,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1521 32),Z5754,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2227,(R Z6638 u119 119),Z2227,Z2227⟩,⟨(R u125 (R Z3153 u121 121) 125),Z7408,(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5185,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1750,(R Z5956 u70 70),Z1750,Z1750⟩,⟨(R u48 Z2403 48),Z6856,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3462,Z7588,Z3462,Z3462⟩⟩,⟨⟨Z1028,Z5376,Z1028,Z1028⟩,⟨Z1870,Z6144,Z1870,Z1870⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6997 u70 70) u119 119),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3670,(R Z7812 u119 119),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u54 (R u21 Z1102 21) 54),Z5422,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R u54 Z1930 54),(R Z6208 u74 74),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u54 Z2754 54),(R Z7040 u74 74),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z342,Z4741,Z342,Z342⟩,⟨(R Z1359 u74 74),Z5565,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2095,Z6424,Z2095,Z2095⟩,⟨Z3012,(R Z7213 u74 74),Z3012,Z3012⟩⟩,⟨⟨Z634,Z4957,Z634,Z634⟩,⟨(R u32 Z1577 32),Z5800,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2275 112),(R Z6728 u70 70),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7457 u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z933 u81 81),Z5231,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1797,Z6020,Z1797,Z1797⟩,⟨(R u48 Z2471 48),(R Z6898 u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3521,Z7616,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z160,Z3817,Z160,Z160⟩,⟨(R u21 Z1161 21),Z5459,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1978,Z6321,Z1978,Z1978⟩,⟨(R u54 Z2843 54),Z7082,(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨Z378,Z4782,Z378,Z378⟩,⟨(R u32 Z1419 32),Z5603,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2150,Z6540,Z2150,Z2150⟩,⟨Z3052,(R Z7257 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z695,Z5062,Z695,Z695⟩,⟨(R u32 Z1642 32),Z5832,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u125 Z2331 125),(R Z6761 u74 74),(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨Z3337,(R Z7484 u119 119),Z3337,Z3337⟩⟩,⟨⟨(R Z984 u81 81),Z5303,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1824,(R Z6064 u70 70),Z1824,Z1824⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R Z6937 u70 70),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,⟨Z3614,Z7748,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z187,Z3850,Z187,Z187⟩,⟨(R u32 Z1212 32),Z5484,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2018,Z6350,Z2018,Z2018⟩,⟨Z2950,Z7130,Z2950,Z2950⟩⟩,⟨⟨(R u9 Z469 9),Z4816,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1457 96),Z5702,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2187 u74 74),(R Z6588 u119 119),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3103,(R Z7280 u74 74),Z3103,Z3103⟩⟩,⟨⟨(R u75 Z763 75),Z5100,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1658 96),Z5865,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2375 112),(R Z6802 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3403,Z7532,Z3403,Z3403⟩⟩,⟨⟨Z1009,Z5334,Z1009,Z1009⟩,⟨Z1854,Z6110,Z1854,Z1854⟩,⟨(R u113 Z2604 113),(R Z6961 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3649,(R Z7778 u119 119),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3878,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5529,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2058 112),Z6378,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2988,(R Z7189 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z581,Z4874,Z581,Z581⟩,⟨(R u32 Z1532 32),Z5764,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u75 Z2231 75),Z6648,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3158,Z7415,Z3158,Z3158⟩⟩,⟨⟨Z894,Z5193,Z894,Z894⟩,⟨Z1755,(R Z5964 u74 74),Z1755,Z1755⟩,⟨(R u48 Z2408 48),Z6863,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3491,(R Z7593 u119 119),Z3491,Z3491⟩⟩,⟨⟨Z1034,Z5386,Z1034,Z1034⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6156 u119 119),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2668,(R Z7006 u70 70),Z2668,Z2668⟩,⟨Z3704,Z7820,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3769,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u54 Z1114 54),Z5426,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u54 Z1936 54),(R Z6228 u74 74),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),(R Z7046 u74 74),(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨Z348,Z4758,Z348,Z348⟩,⟨(R (R Z1383 u11 11) u25 25),Z5573,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R Z2104 u33 33),(R Z6434 u119 119),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z3023 u51 51),(R Z7220 u74 74),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z660,Z4969,Z660,Z660⟩,⟨(R u32 Z1581 32),Z5807,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2285 112),Z6738,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7462,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5237,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1801,(R Z6030 u70 70),Z1801,Z1801⟩,⟨(R u112 Z2475 112),(R (R Z6904 u70 70) u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3540,(R Z7627 u119 119),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3823,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1173,Z5470,Z1173,Z1173⟩,⟨Z1990,Z6326,Z1990,Z1990⟩,⟨Z2865,Z7088,Z2865,Z2865⟩⟩,⟨⟨Z389,Z4791,Z389,Z389⟩,⟨(R u32 Z1426 32),Z5628,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2162,Z6546,Z2162,Z2162⟩,⟨Z3061,(R Z7262 u74 74),Z3061,Z3061⟩⟩,⟨⟨(R Z721 u70 70),Z5066,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1646 96),Z5836,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u125 Z2338 125),Z6784,(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3357,Z7493,Z3357,Z3357⟩⟩,⟨⟨Z989,Z5309,Z989,Z989⟩,⟨Z1839,(R Z6072 u70 70),Z1839,Z1839⟩,⟨(R u113 Z2511 113),(R (R Z6942 u70 70) u119 119),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3618,(R Z7755 u119 119),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z191,Z3858,Z191,Z191⟩,⟨(R u32 Z1221 32),Z5490,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2026 u119 119),Z6362,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2958,(R Z7141 u119 119),Z2958,Z2958⟩⟩,⟨⟨Z478,Z4820,Z478,Z478⟩,⟨(R (R Z1489 u25 25) u61 61),Z5721,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨Z2201,Z6604,Z2201,Z2201⟩,⟨(R u125 Z3139 125),(R Z7290 u74 74),(R u125 Z3139 125),(R u125 Z3139 125)⟩⟩,⟨⟨(R u75 Z768 75),Z5107,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5872,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2385 112),Z6816,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3437,Z7540,Z3437,Z3437⟩⟩,⟨⟨Z1017,Z5339,Z1017,Z1017⟩,⟨Z1859,Z6118,Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R Z6965 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3654,(R Z7791 u119 119),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z309,Z3883,Z309,Z309⟩,⟨Z1307,Z5547,Z1307,Z1307⟩,⟨(R u112 Z2067 112),(R Z6388 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2993 u121 121),(R Z7195 u74 74),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u75 Z599 75),Z4901,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1546 96),Z5775,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2236,Z6668,Z2236,Z2236⟩,⟨(R u125 Z3191 125),Z7420,(R u125 Z3191 125),(R u125 Z3191 125)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5208,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1760,Z5978,Z1760,Z1760⟩,⟨(R u112 Z2428 112),Z6872,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3498,Z7599,Z3498,Z3498⟩⟩,⟨⟨Z1039,Z5393,Z1039,Z1039⟩,⟨Z1901,(R Z6177 u74 74),Z1901,Z1901⟩,⟨Z2672,(R Z7016 u70 70),Z2672,Z2672⟩,⟨Z3715,Z7840,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5412,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1918,(R Z6198 u74 74),Z1918,Z1918⟩,⟨Z2678,(R Z7024 u70 70),Z2678,Z2678⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4212,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1330 u25 25),Z5555,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2076 112),Z6410,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2999,(R Z7202 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z621,Z4923,Z621,Z621⟩,⟨(R u96 Z1557 96),Z5786,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2255 48),(R (R Z6714 u70 70) u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3232 u61 61),Z7447,(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨Z924,Z5222,Z924,Z924⟩,⟨Z1770,Z5998,Z1770,Z1770⟩,⟨(R u112 Z2433 112),(R Z6888 u70 70),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3506,Z7606,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),Z5436,(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨(R Z1971 u118 118),Z6309,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2808 u51 51) u53 53),Z7068,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z353,Z4770,Z353,Z353⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5580,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6440,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3044,(R Z7248 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R Z669 u73 73),Z5016,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1603 96),Z5814,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2306,(R Z6751 u74 74),Z2306,Z2306⟩,⟨Z3320,(R Z7470 u119 119),Z3320,Z3320⟩⟩,⟨⟨Z967,Z5266,Z967,Z967⟩,⟨Z1814,(R Z6044 u70 70),Z1814,Z1814⟩,⟨(R u112 Z2480 112),(R (R Z6911 u70 70) u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3589,Z7735,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z180,Z3829,Z180,Z180⟩,⟨(R (R Z1197 u85 85) u119 119),Z5476,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1996,(R Z6336 u119 119),Z1996,Z1996⟩,⟨(R Z2892 u118 118),Z7100,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4805,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1444 96),Z5649,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2170,Z6564,Z2170,Z2170⟩,⟨Z3077,(R Z7269 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z740,Z5072,Z740,Z740⟩,⟨(R u96 Z1651 96),Z5857,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2349 48),Z6790,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3385,Z7499,Z3385,Z3385⟩⟩,⟨⟨Z995,Z5318,Z995,Z995⟩,⟨Z1846,(R (R Z6088 u70 70) u119 119),Z1846,Z1846⟩,⟨(R u113 Z2551 113),(R Z6950 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3635,Z7766,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3863,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1238 96),Z5504,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),Z6367,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2968 u50 50),(R Z7154 u119 119),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u75 Z558 75),Z4839,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u125 (R u89 Z1511 89) 125),Z5745,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨Z2223,Z6624,Z2223,Z2223⟩,⟨(R u125 Z3147 125),Z7404,(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5148,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5942,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2399,Z6846,Z2399,Z2399⟩,⟨Z3456,(R Z7548 u119 119),Z3456,Z3456⟩⟩,⟨⟨Z1023,Z5373,Z1023,Z1023⟩,⟨Z1867,Z6138,Z1867,Z1867⟩,⟨Z2647,(R Z6993 u70 70),Z2647,Z2647⟩,⟨Z3663,Z7801,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1095,Z5416,Z1095,Z1095⟩,⟨Z1923,(R Z6205 u74 74),Z1923,Z1923⟩,⟨(R u54 Z2748 54),(R Z7034 u70 70),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z336,Z4736,Z336,Z336⟩,⟨(R u89 Z1338 89),Z5562,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2089,Z6418,Z2089,Z2089⟩,⟨Z3006,(R Z7208 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z628,Z4942,Z628,Z628⟩,⟨(R u32 Z1574 32),Z5793,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2269 112),(R Z6721 u70 70),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u125 Z3250 125),Z7453,(R u125 Z3250 125),(R u125 Z3250 125)⟩⟩,⟨⟨(R Z930 u81 81),Z5227,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6008,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2457 48),(R Z6894 u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3515,Z7612,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,⟨(R u21 Z1152 21),Z5454,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R Z1975 u70 70) u118 118),Z6314,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7075,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z359,Z4778,Z359,Z359⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5584,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2144,Z6534,Z2144,Z2144⟩,⟨(R Z3048 u121 121),(R (R Z7253 u74 74) u119 119),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z678,Z5058,Z678,Z678⟩,⟨(R u32 Z1628 32),Z5825,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2319 u61 61),(R Z6757 u74 74),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3331,Z7476,Z3331,Z3331⟩⟩,⟨⟨Z972,Z5281,Z972,Z972⟩,⟨Z1820,(R Z6050 u70 70),Z1820,Z1820⟩,⟨(R u112 Z2484 112),(R Z6932 u70 70),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3595,(R Z7744 u119 119),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z184,Z3842,Z184,Z184⟩,⟨(R u32 Z1206 32),Z5480,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2010,Z6343,Z2010,Z2010⟩,⟨Z2946,Z7105,Z2946,Z2946⟩⟩,⟨⟨(R u9 Z460 9),Z4812,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1451 96),Z5669,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2184 u74 74),Z6578,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3087,(R Z7275 u74 74),Z3087,Z3087⟩⟩,⟨⟨Z748,Z5092,Z748,Z748⟩,⟨(R u96 Z1655 96),Z5862,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2361 48),Z6797,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3395,(R Z7527 u119 119),Z3395,Z3395⟩⟩,⟨⟨Z999,Z5324,Z999,Z999⟩,⟨Z1851,(R Z6096 u70 70),Z1851,Z1851⟩,⟨(R u113 Z2558 113),(R (R Z6955 u70 70) u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3644,Z7773,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z263,Z3874,Z263,Z263⟩,⟨(R u96 Z1247 96),Z5522,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),Z6374,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2985,(R Z7168 u119 119),Z2985,Z2985⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4861,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1522 32),Z5757,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u75 Z2228 75),(R Z6639 u119 119),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u125 (R Z3154 u121 121) 125),Z7409,(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5186,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1751,Z5958,Z1751,Z1751⟩,⟨(R u48 Z2404 48),(R Z6859 u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3465,Z7589,Z3465,Z3465⟩⟩,⟨⟨Z1029,Z5378,Z1029,Z1029⟩,⟨Z1871,Z6146,Z1871,Z1871⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7001 u70 70),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3680,(R Z7813 u119 119),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u54 (R u21 Z1104 21) 54),Z5423,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1931,(R Z6212 u74 74),Z1931,Z1931⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),(R Z7043 u74 74),(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨Z344,Z4751,Z344,Z344⟩,⟨Z1360,Z5568,Z1360,Z1360⟩,⟨(R u9 Z2096 9),Z6426,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3015,(R Z7217 u74 74),Z3015,Z3015⟩⟩,⟨⟨(R u9 Z637 9),Z4960,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1578 32),Z5803,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2279 112),(R Z6729 u70 70),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7458,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z934 u81 81),Z5232,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1798,Z6022,Z1798,Z1798⟩,⟨(R u112 Z2472 112),(R Z6899 u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3524,(R Z7619 u119 119),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z161,Z3818,Z161,Z161⟩,⟨(R u21 Z1163 21),Z5464,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1980,Z6322,Z1980,Z1980⟩,⟨(R u54 Z2844 54),Z7085,(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨Z379,Z4783,Z379,Z379⟩,⟨(R u32 Z1420 32),Z5610,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2153,Z6541,Z2153,Z2153⟩,⟨Z3054,(R Z7258 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z697,Z5063,Z697,Z697⟩,⟨(R u96 Z1643 96),Z5833,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2332,(R Z6762 u74 74),Z2332,Z2332⟩,⟨Z3339,Z7486,Z3339,Z3339⟩⟩,⟨⟨(R Z985 u81 81),Z5305,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1826,(R Z6066 u70 70),Z1826,Z1826⟩,⟨(R u113 Z2506 113),(R Z6938 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3615,(R Z7750 u119 119),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z188,Z3852,Z188,Z188⟩,⟨(R u32 Z1215 32),Z5485,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2021,Z6351,Z2021,Z2021⟩,⟨Z2952,(R Z7133 u119 119),Z2952,Z2952⟩⟩,⟨⟨Z471,Z4817,Z471,Z471⟩,⟨(R u96 Z1458 96),Z5704,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2188 u74 74),Z6592,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3104,(R Z7281 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z764,Z5101,Z764,Z764⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5869,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2376 112),Z6808,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3433,Z7533,Z3433,Z3433⟩⟩,⟨⟨Z1014,Z5336,Z1014,Z1014⟩,⟨Z1856,Z6112,Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R Z6962 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3651,Z7779,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3880,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5534,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2061 112),Z6380,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2989,(R Z7192 u74 74),Z2989,Z2989⟩⟩,⟨⟨(R Z588 u11 11),Z4877,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1533 32),Z5765,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u75 Z2233 75),(R Z6658 u119 119),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u54 Z3175 54),Z7416,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5194,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1756,Z5970,Z1756,Z1756⟩,⟨(R u48 Z2409 48),(R Z6865 u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3493,Z7594,Z3493,Z3493⟩⟩,⟨⟨Z1036,Z5387,Z1036,Z1036⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6160,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2669,(R Z7007 u70 70),Z2669,Z2669⟩,⟨Z3708,Z7821,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3771,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z5427,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u54 Z1941 54),Z6294,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2795,(R Z7047 u74 74),Z2795,Z2795⟩⟩,⟨⟨Z349,Z4760,Z349,Z349⟩,⟨(R u89 Z1388 89),Z5574,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2110,(R Z6435 u119 119),Z2110,Z2110⟩,⟨(R Z3025 u51 51),(R Z7221 u74 74),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z664,Z4971,Z664,Z664⟩,⟨(R u32 Z1582 32),Z5809,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2287 112),Z6741,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7464 u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5248,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1808,(R Z6032 u70 70),Z1808,Z1808⟩,⟨(R u112 Z2476 112),(R (R Z6907 u70 70) u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3564,(R Z7628 u119 119),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z174,Z3824,Z174,Z174⟩,⟨Z1180,Z5471,Z1180,Z1180⟩,⟨Z1991,Z6328,Z1991,Z1991⟩,⟨Z2885,Z7089,Z2885,Z2885⟩⟩,⟨⟨(R Z401 u70 70),Z4799,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u32 Z1430 32),Z5634,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2164,Z6548,Z2164,Z2164⟩,⟨Z3066,(R Z7263 u74 74),Z3066,Z3066⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5068,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u96 Z1647 96),Z5837,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2339,Z6785,Z2339,Z2339⟩,⟨Z3375,Z7494,Z3375,Z3375⟩⟩,⟨⟨Z990,Z5312,Z990,Z990⟩,⟨Z1840,(R Z6074 u70 70),Z1840,Z1840⟩,⟨(R u113 Z2513 113),(R Z6943 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3619,Z7756,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z192,Z3859,Z192,Z192⟩,⟨(R u96 Z1229 96),Z5499,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2027 u119 119),Z6363,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2959,Z7145,Z2959,Z2959⟩⟩,⟨⟨(R u75 Z544 75),Z4821,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u89 Z1498 89),Z5723,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2203,Z6606,Z2203,Z2203⟩,⟨(R u125 Z3140 125),Z7398,(R u125 Z3140 125),(R u125 Z3140 125)⟩⟩,⟨⟨Z774,Z5109,Z774,Z774⟩,⟨Z1712,Z5895,Z1712,Z1712⟩,⟨(R u112 Z2386 112),Z6841,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3439,(R Z7542 u119 119),Z3439,Z3439⟩⟩,⟨⟨Z1018,Z5353,Z1018,Z1018⟩,⟨Z1860,Z6120,Z1860,Z1860⟩,⟨(R Z2626 u119 119),(R (R Z6967 u70 70) u119 119),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3656,Z7794,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z310,Z3884,Z310,Z310⟩,⟨Z1325,Z5548,Z1325,Z1325⟩,⟨(R u112 Z2070 112),Z6389,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2994 u121 121),(R Z7196 u74 74),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u75 Z600 75),Z4903,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1547 96),Z5776,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2242,(R Z6689 u119 119),Z2242,Z2242⟩,⟨(R Z3210 u118 118),Z7421,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5213,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1761,Z5990,Z1761,Z1761⟩,⟨(R u112 Z2429 112),(R Z6878 u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3500,(R Z7601 u119 119),Z3500,Z3500⟩⟩,⟨⟨Z1040,Z5394,Z1040,Z1040⟩,⟨Z1905,(R Z6178 u74 74),Z1905,Z1905⟩,⟨Z2674,(R (R Z7018 u70 70) u119 119),Z2674,Z2674⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5413,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1919,(R Z6200 u74 74),Z1919,Z1919⟩,⟨Z2679,(R Z7025 u70 70),Z2679,Z2679⟩⟩,⟨⟨Z328,Z4536,Z328,Z328⟩,⟨Z1333,Z5557,Z1333,Z1333⟩,⟨Z2083,Z6412,Z2083,Z2083⟩,⟨Z3000,(R Z7205 u74 74),Z3000,Z3000⟩⟩,⟨⟨Z622,Z4927,Z622,Z622⟩,⟨(R u96 Z1558 96),Z5787,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2259 48),(R Z6716 u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3234 u61 61),(R Z7449 u119 119),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z925,Z5223,Z925,Z925⟩,⟨(R (R Z1786 u33 33) u51 51),Z6000,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2434 112),(R Z6891 u70 70),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3510,(R Z7608 u119 119),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3795,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R (R Z1147 u70 70) u118 118),Z5445,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R Z1972 u70 70),Z6310,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R (R Z2809 u51 51) u53 53),Z7069,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z354,Z4774,Z354,Z354⟩,⟨(R u89 Z1399 89),Z5581,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2136,Z6442,Z2136,Z2136⟩,⟨Z3045,(R Z7249 u74 74),Z3045,Z3045⟩⟩,⟨⟨(R Z670 u73 73),Z5034,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1604 96),Z5816,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2310,(R Z6754 u74 74),Z2310,Z2310⟩,⟨Z3322,Z7471,Z3322,Z3322⟩⟩,⟨⟨Z968,Z5267,Z968,Z968⟩,⟨Z1815,(R Z6045 u70 70),Z1815,Z1815⟩,⟨(R u112 Z2481 112),(R (R (R Z6913 u70 70) u74 74) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3591,(R Z7737 u119 119),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z181,Z3830,Z181,Z181⟩,⟨(R (R Z1198 u85 85) u119 119),Z5477,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2002,Z6340,Z2002,Z2002⟩,⟨(R u49 Z2895 49),Z7101,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4807,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1445 96),Z5652,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2176,Z6570,Z2176,Z2176⟩,⟨Z3078,(R Z7270 u74 74),Z3078,Z3078⟩⟩,⟨⟨(R Z745 u11 11),Z5073,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1652 96),Z5858,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2351 48),Z6791,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3388,Z7522,Z3388,Z3388⟩⟩,⟨⟨Z996,Z5320,Z996,Z996⟩,⟨Z1847,(R Z6090 u70 70),Z1847,Z1847⟩,⟨(R u113 Z2552 113),(R Z6951 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3639,Z7769,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z3866,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u96 Z1241 96),Z5505,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),Z6368,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2970 u50 50),Z7155,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4854,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨Z1519,Z5746,Z1519,Z1519⟩,⟨(R u75 Z2224 75),Z6632,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u125 Z3151 125),Z7405,(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5161,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5946,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2401,Z6849,Z2401,Z2401⟩,⟨Z3458,(R Z7553 u119 119),Z3458,Z3458⟩⟩,⟨⟨Z1025,Z5374,Z1025,Z1025⟩,⟨Z1868,Z6140,Z1868,Z1868⟩,⟨Z2648,(R Z6994 u70 70),Z2648,Z2648⟩,⟨Z3665,Z7805,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3761,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u54 (R u21 Z1099 21) 54),Z5417,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1924,(R Z6206 u74 74),Z1924,Z1924⟩,⟨(R u54 Z2749 54),(R Z7038 u74 74),(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z340,Z4737,Z340,Z340⟩,⟨(R u89 Z1340 89),Z5563,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u9 Z2090 9),Z6420,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3009,(R Z7209 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R u9 Z630 9),Z4952,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1575 32),Z5794,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2273 112),(R Z6724 u70 70),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3262 u119 119),Z7454,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z931 u81 81),Z5229,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6014 u119 119),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2460 48),(R Z6895 u70 70),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3517,(R Z7614 u119 119),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z158,Z3813,Z158,Z158⟩,⟨(R u21 Z1159 21),Z5455,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R (R Z1976 u70 70) u118 118),Z6318,(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,⟨Z2840,(R Z7078 u119 119),Z2840,Z2840⟩⟩,⟨⟨Z375,Z4779,Z375,Z375⟩,⟨(R u75 Z1406 75),Z5585,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2145,Z6536,Z2145,Z2145⟩,⟨(R Z3049 u121 121),(R Z7254 u74 74),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z679,Z5059,Z679,Z679⟩,⟨(R u32 Z1629 32),Z5826,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2326,(R Z6758 u74 74),Z2326,Z2326⟩,⟨Z3333,Z7477,Z3333,Z3333⟩⟩,⟨⟨Z980,Z5283,Z980,Z980⟩,⟨Z1821,(R Z6052 u70 70),Z1821,Z1821⟩,⟨(R u112 Z2485 112),(R Z6933 u70 70),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3596,Z7745,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z185,Z3847,Z185,Z185⟩,⟨(R u32 Z1209 32),Z5482,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2014,Z6344,Z2014,Z2014⟩,⟨Z2947,Z7128,Z2947,Z2947⟩⟩,⟨⟨(R u9 Z463 9),Z4814,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u96 Z1452 96),Z5681,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2185 u74 74),Z6580,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3092,(R Z7276 u74 74),Z3092,Z3092⟩⟩,⟨⟨(R Z749 u11 11),Z5093,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1656 96),Z5863,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2362 48),Z6798,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3397,Z7528,Z3397,Z3397⟩⟩,⟨⟨Z1002,Z5330,Z1002,Z1002⟩,⟨Z1852,(R Z6102 u74 74),Z1852,Z1852⟩,⟨(R Z2574 u118 118),(R Z6956 u70 70),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3645,Z7774,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z267,Z3875,Z267,Z267⟩,⟨Z1250,Z5524,Z1250,Z1250⟩,⟨(R u48 Z2048 48),Z6376,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2986,Z7170,Z2986,Z2986⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4868,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1523 32),Z5758,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2229,(R Z6640 u119 119),Z2229,Z2229⟩,⟨(R u125 (R Z3156 u121 121) 125),Z7413,(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5189,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1752,Z5960,Z1752,Z1752⟩,⟨(R u48 Z2405 48),Z6860,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3488,Z7590,Z3488,Z3488⟩⟩,⟨⟨Z1030,Z5380,Z1030,Z1030⟩,⟨Z1873,Z6148,Z1873,Z1873⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7002 u70 70),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3684,Z7815,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u70 70) u74 74),Z3765,(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨(R u54 (R u21 Z1105 21) 54),Z5424,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R u54 Z1932 54),(R (R Z6220 u74 74) u119 119),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),(R Z7044 u74 74),(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨Z346,Z4753,Z346,Z346⟩,⟨Z1369,Z5569,Z1369,Z1369⟩,⟨(R u9 Z2099 9),Z6428,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3018,(R Z7218 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z658,Z4961,Z658,Z658⟩,⟨(R u32 Z1579 32),Z5804,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2280 112),(R Z6731 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7459,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z936,Z5233,Z936,Z936⟩,⟨Z1799,Z6024,Z1799,Z1799⟩,⟨(R u112 Z2473 112),(R (R Z6902 u70 70) u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3525,Z7620,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3820,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u21 Z1164 21),Z5468,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1988,Z6323,Z1988,Z1988⟩,⟨(R u54 Z2852 54),Z7086,(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨Z385,Z4784,Z385,Z385⟩,⟨(R u32 Z1424 32),Z5621,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2156,Z6543,Z2156,Z2156⟩,⟨Z3055,(R Z7259 u74 74),Z3055,Z3055⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z5064,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R u96 Z1644 96),Z5834,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u125 Z2333 125),Z6779,(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨Z3351,Z7491,Z3351,Z3351⟩⟩,⟨⟨(R Z986 u81 81),Z5306,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1828,(R Z6068 u70 70),Z1828,Z1828⟩,⟨(R u113 Z2507 113),(R Z6939 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3616,Z7751,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z189,Z3854,Z189,Z189⟩,⟨(R u32 Z1218 32),Z5486,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2024 u119 119),Z6352,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2953,Z7135,Z2953,Z2953⟩⟩,⟨⟨Z472,Z4818,Z472,Z472⟩,⟨Z1466,Z5707,Z1466,Z1466⟩,⟨Z2189,Z6596,Z2189,Z2189⟩,⟨(R u125 Z3133 125),(R (R Z7287 u74 74) u119 119),(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨Z765,Z5105,Z765,Z765⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5870,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2377 112),Z6810,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3434,(R Z7535 u119 119),Z3434,Z3434⟩⟩,⟨⟨Z1015,Z5337,Z1015,Z1015⟩,⟨Z1857,Z6114,Z1857,Z1857⟩,⟨(R u113 Z2615 113),(R Z6963 u70 70),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3652,Z7780,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z300,Z3881,Z300,Z300⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5537,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2064 112),(R Z6385 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2991,(R Z7193 u74 74),Z2991,Z2991⟩⟩,⟨⟨(R Z590 u11 11),Z4878,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1534 32),Z5766,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u75 Z2234 75),(R Z6660 u119 119),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u54 Z3176 54),Z7417,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5198,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1757,Z5972,Z1757,Z1757⟩,⟨(R u48 Z2410 48),Z6866,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3495,Z7595,Z3495,Z3495⟩⟩,⟨⟨Z1037,Z5388,Z1037,Z1037⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6164,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2670,(R Z7009 u70 70),Z2670,Z2670⟩,⟨Z3710,(R Z7827 u119 119),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5428,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u54 Z1943 54),Z6296,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2796,(R (R Z7049 u74 74) u119 119),Z2796,Z2796⟩⟩,⟨⟨Z350,Z4762,Z350,Z350⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5575,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R Z2130 u121 121),(R Z6436 u119 119),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3030,(R (R Z7223 u74 74) u119 119),Z3030,Z3030⟩⟩,⟨⟨(R Z665 u73 73),Z4981,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1599 96),Z5811,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2295,(R Z6744 u119 119),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7465,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5259,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1810,(R (R Z6034 u70 70) u74 74),Z1810,Z1810⟩,⟨(R u112 Z2477 112),(R (R Z6908 u70 70) u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3566,Z7630,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z177,Z3825,Z177,Z177⟩,⟨Z1191,Z5472,Z1191,Z1191⟩,⟨Z1993,(R Z6333 u119 119),Z1993,Z1993⟩,⟨(R (R Z2887 u118 118) u119 119),Z7097,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨(R Z403 u70 70),Z4802,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u32 Z1431 32),Z5643,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2165,(R Z6554 u119 119),Z2165,Z2165⟩,⟨Z3073,(R Z7265 u74 74),Z3073,Z3073⟩⟩,⟨⟨Z724,Z5069,Z724,Z724⟩,⟨(R u96 Z1648 96),Z5848,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u125 Z2340 125),Z6786,(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3378,Z7495,Z3378,Z3378⟩⟩,⟨⟨Z991,Z5313,Z991,Z991⟩,⟨Z1843,(R Z6076 u70 70),Z1843,Z1843⟩,⟨(R u113 Z2516 113),(R Z6944 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3620,Z7757,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z193,Z3860,Z193,Z193⟩,⟨(R u96 Z1232 96),Z5501,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2028 u119 119),Z6364,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2962,(R Z7148 u119 119),Z2962,Z2962⟩⟩,⟨⟨(R u75 Z545 75),Z4822,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u125 (R u89 Z1499 89) 125),Z5733,(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨Z2217,Z6608,Z2217,Z2217⟩,⟨(R u125 Z3141 125),Z7401,(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z777,Z5117,Z777,Z777⟩,⟨Z1723,Z5922,Z1723,Z1723⟩,⟨(R u112 Z2387 112),Z6842,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3451,Z7543,Z3451,Z3451⟩⟩,⟨⟨Z1019,Z5359,Z1019,Z1019⟩,⟨Z1863,Z6130,Z1863,Z1863⟩,⟨Z2628,(R Z6968 u70 70),Z2628,Z2628⟩,⟨Z3658,Z7797,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z320,Z3885,Z320,Z320⟩,⟨Z1327,Z5549,Z1327,Z1327⟩,⟨(R u112 Z2071 112),Z6391,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2995 u121 121),(R (R Z7198 u74 74) u119 119),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R Z617 u74 74),Z4904,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1548 96),Z5783,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2248 48),(R Z6692 u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3211,Z7444,Z3211,Z3211⟩⟩,⟨⟨Z920,Z5218,Z920,Z920⟩,⟨Z1762,Z5992,Z1762,Z1762⟩,⟨(R u112 Z2430 112),(R (R Z6884 u70 70) u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3501,Z7602,Z3501,Z3501⟩⟩,⟨⟨Z1041,Z5399,Z1041,Z1041⟩,⟨Z1906,(R Z6180 u74 74),Z1906,Z1906⟩,⟨Z2675,(R Z7019 u70 70),Z2675,Z2675⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5414,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1920,(R Z6202 u74 74),Z1920,Z1920⟩,⟨Z2680,(R (R Z7031 u70 70) u119 119),Z2680,Z2680⟩⟩,⟨⟨Z329,Z4720,Z329,Z329⟩,⟨(R u89 Z1335 89),Z5560,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2084,Z6414,Z2084,Z2084⟩,⟨Z3002,(R Z7206 u74 74),Z3002,Z3002⟩⟩,⟨⟨(R u9 Z624 9),Z4937,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1560 96),Z5788,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2260 48),(R Z6717 u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3235 u61 61),Z7450,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z926,Z5224,Z926,Z926⟩,⟨(R (R Z1787 u3 3) u33 33),Z6002,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2435 112),(R Z6892 u70 70),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3512,Z7609,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3799,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1148,Z5450,Z1148,Z1148⟩,⟨(R (R Z1973 u70 70) u118 118),Z6311,(R (R Z1973 u70 70) u118 118),(R (R Z1973 u70 70) u118 118)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7072,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z356,Z4775,Z356,Z356⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5582,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2138,Z6444,Z2138,Z2138⟩,⟨(R Z3046 u121 121),(R Z7250 u74 74),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z676,Z5053,Z676,Z676⟩,⟨(R u96 Z1605 96),Z5819,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2313,(R Z6755 u74 74),Z2313,Z2313⟩,⟨Z3326,Z7472,Z3326,Z3326⟩⟩,⟨⟨Z969,Z5269,Z969,Z969⟩,⟨Z1817,(R Z6046 u70 70),Z1817,Z1817⟩,⟨(R u112 Z2482 112),(R (R Z6914 u70 70) u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3593,Z7741,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z182,Z3831,Z182,Z182⟩,⟨(R Z1199 u119 119),Z5478,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2004,Z6341,Z2004,Z2004⟩,⟨(R u49 Z2901 49),(R Z7103 u119 119),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4808,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1446 96),Z5658,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2179,Z6572,Z2179,Z2179⟩,⟨Z3080,(R Z7272 u74 74),Z3080,Z3080⟩⟩,⟨⟨(R Z746 u11 11),Z5078,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1653 96),Z5859,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2352 48),Z6793,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3393,Z7524,Z3393,Z3393⟩⟩,⟨⟨Z997,Z5322,Z997,Z997⟩,⟨Z1848,(R Z6092 u70 70),Z1848,Z1848⟩,⟨(R u113 Z2556 113),(R Z6952 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3641,Z7770,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z261,Z3868,Z261,Z261⟩,⟨(R u96 Z1242 96),Z5506,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),Z6370,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2971 u50 50),Z7156,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4859,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1520 32),Z5749,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2226,(R Z6637 u119 119),Z2226,Z2226⟩,⟨(R u125 (R Z3152 u121 121) 125),(R Z7407 u119 119),(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5163,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,(R Z5954 u70 70),Z1749,Z1749⟩,⟨(R u48 Z2402 48),(R Z6852 u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3460,Z7554,Z3460,Z3460⟩⟩,⟨⟨Z1027,Z5375,Z1027,Z1027⟩,⟨Z1869,Z6142,Z1869,Z1869⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6995 u70 70),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3668,Z7806,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1101 21),Z5420,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u54 Z1927 54),(R Z6207 u74 74),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u54 Z2750 54),(R Z7039 u74 74),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z341,Z4740,Z341,Z341⟩,⟨(R u89 Z1342 89),Z5564,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u9 Z2093 9),Z6422,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3011,(R (R Z7211 u74 74) u119 119),Z3011,Z3011⟩⟩,⟨⟨(R u9 Z631 9),Z4955,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1576 32),Z5798,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2274 112),(R (R Z6727 u70 70) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3264,Z7455,Z3264,Z3264⟩⟩,⟨⟨(R Z932 u81 81),Z5230,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1796,(R Z6016 u119 119),Z1796,Z1796⟩,⟨(R u48 Z2467 48),(R (R Z6897 u70 70) u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3519,Z7615,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z159,Z3816,Z159,Z159⟩,⟨(R u21 Z1160 21),Z5456,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1977,Z6320,Z1977,Z1977⟩,⟨(R u54 Z2841 54),Z7079,(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z377,Z4780,Z377,Z377⟩,⟨(R u32 Z1418 32),Z5586,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2146,Z6538,Z2146,Z2146⟩,⟨(R Z3051 u121 121),(R Z7255 u74 74),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z694,Z5060,Z694,Z694⟩,⟨(R u32 Z1636 32),Z5827,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u125 Z2327 125),(R (R Z6760 u74 74) u119 119),(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨Z3335,(R Z7483 u119 119),Z3335,Z3335⟩⟩,⟨⟨(R Z983 u81 81),Z5287,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1822,(R Z6062 u70 70),Z1822,Z1822⟩,⟨(R u112 Z2487 112),(R Z6936 u70 70),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3613,Z7746,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z186,Z3849,Z186,Z186⟩,⟨(R u32 Z1210 32),Z5483,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2016,Z6349,Z2016,Z2016⟩,⟨Z2949,Z7129,Z2949,Z2949⟩⟩,⟨⟨(R u9 Z466 9),Z4815,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1456 96),Z5684,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2186 u74 74),(R Z6586 u119 119),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3101,(R (R Z7279 u74 74) u119 119),Z3101,Z3101⟩⟩,⟨⟨(R u75 Z761 75),Z5098,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1657 96),Z5864,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2364 48),Z6799,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3399,Z7529,Z3399,Z3399⟩⟩,⟨⟨Z1005,Z5332,Z1005,Z1005⟩,⟨Z1853,(R Z6104 u74 74),Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R Z6957 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3647,Z7776,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3876,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u89 Z1281 89),Z5526,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2050 48),Z6377,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2987,(R Z7188 u74 74),Z2987,Z2987⟩⟩,⟨⟨Z565,Z4870,Z565,Z565⟩,⟨(R u32 Z1531 32),Z5759,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u75 Z2230 75),Z6644,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u125 (R Z3157 u121 121) 125),Z7414,(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨Z883,Z5192,Z883,Z883⟩,⟨Z1753,(R Z5962 u74 74),Z1753,Z1753⟩,⟨(R u48 Z2407 48),Z6861,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3489,Z7591,Z3489,Z3489⟩⟩,⟨⟨Z1031,Z5381,Z1031,Z1031⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6154 u119 119),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2664,(R (R Z7005 u70 70) u119 119),Z2664,Z2664⟩,⟨Z3703,(R Z7819 u119 119),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3767,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u54 Z1113 54),Z5425,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u54 Z1934 54),(R Z6224 u74 74),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),(R Z7045 u74 74),(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨Z347,Z4754,Z347,Z347⟩,⟨Z1378,Z5570,Z1378,Z1378⟩,⟨(R u9 Z2102 9),(R Z6433 u119 119),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R Z3020 u51 51),(R Z7219 u74 74),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z659,Z4962,Z659,Z659⟩,⟨(R u32 Z1580 32),Z5805,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2281 112),Z6735,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7461,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z941,Z5234,Z941,Z941⟩,⟨Z1800,(R Z6029 u70 70),Z1800,Z1800⟩,⟨(R u112 Z2474 112),(R (R Z6903 u70 70) u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3536,Z7621,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3821,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1167,Z5469,Z1167,Z1167⟩,⟨Z1989,Z6324,Z1989,Z1989⟩,⟨(R u54 Z2853 54),Z7087,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z386,Z4785,Z386,Z386⟩,⟨(R u32 Z1425 32),Z5622,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2159,Z6544,Z2159,Z2159⟩,⟨Z3060,(R (R Z7261 u74 74) u119 119),Z3060,Z3060⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z5065,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u96 Z1645 96),Z5835,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u125 Z2335 125),Z6780,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3352,Z7492,Z3352,Z3352⟩⟩,⟨⟨(R Z988 u81 81),Z5308,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1834,(R Z6070 u70 70),Z1834,Z1834⟩,⟨(R u113 Z2509 113),(R Z6940 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3617,Z7752,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z190,Z3855,Z190,Z190⟩,⟨(R u32 Z1219 32),Z5487,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2025,Z6361,Z2025,Z2025⟩,⟨Z2956,Z7138,Z2956,Z2956⟩⟩,⟨⟨Z475,Z4819,Z475,Z475⟩,⟨(R u21 Z1474 21),Z5712,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2192,Z6602,Z2192,Z2192⟩,⟨(R u125 Z3134 125),(R (R Z7288 u74 74) u119 119),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨(R u75 Z767 75),Z5106,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5871,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2378 112),Z6811,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3436,Z7539,Z3436,Z3436⟩⟩,⟨⟨Z1016,Z5338,Z1016,Z1016⟩,⟨Z1858,Z6116,Z1858,Z1858⟩,⟨(R u113 Z2616 113),(R Z6964 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3653,(R Z7783 u119 119),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z308,Z3882,Z308,Z308⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5543,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2065 112),(R Z6387 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2992,(R Z7194 u74 74),Z2992,Z2992⟩⟩,⟨⟨Z591,Z4900,Z591,Z591⟩,⟨(R u32 Z1535 32),Z5767,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u75 Z2235 75),Z6664,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3181 u61 61),(R Z7419 u119 119),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5200,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1759,Z5974,Z1759,Z1759⟩,⟨(R u48 Z2411 48),Z6867,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3496,Z7598,Z3496,Z3496⟩⟩,⟨⟨Z1038,Z5391,Z1038,Z1038⟩,⟨Z1899,(R Z6174 u74 74),Z1899,Z1899⟩,⟨Z2671,(R (R Z7012 u70 70) u119 119),Z2671,Z2671⟩,⟨Z3713,(R Z7828 u119 119),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3774,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),Z5429,(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨Z1951,Z6298,Z1951,Z1951⟩,⟨Z2797,(R Z7050 u74 74),Z2797,Z2797⟩⟩,⟨⟨Z351,Z4767,Z351,Z351⟩,⟨(R u89 Z1390 89),Z5576,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6437,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3032,(R Z7224 u74 74),Z3032,Z3032⟩⟩,⟨⟨(R Z666 u73 73),Z5007,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1600 96),Z5812,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2300,(R Z6749 u74 74),Z2300,Z2300⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7466,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5263,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1812,(R (R Z6036 u70 70) u74 74),Z1812,Z1812⟩,⟨(R u112 Z2478 112),(R (R Z6909 u70 70) u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3570,Z7733,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z178,Z3826,Z178,Z178⟩,⟨(R Z1195 u85 85),Z5473,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1994,(R Z6334 u119 119),Z1994,Z1994⟩,⟨(R (R Z2888 u118 118) u119 119),Z7098,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z404,Z4803,Z404,Z404⟩,⟨(R u32 Z1432 32),Z5647,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2167,(R Z6556 u119 119),Z2167,Z2167⟩,⟨Z3074,(R Z7266 u74 74),Z3074,Z3074⟩⟩,⟨⟨Z738,Z5070,Z738,Z738⟩,⟨(R u96 Z1649 96),Z5849,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u125 Z2341 125),Z6787,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3380,(R Z7497 u119 119),Z3380,Z3380⟩⟩,⟨⟨Z992,Z5316,Z992,Z992⟩,⟨Z1844,(R Z6080 u70 70),Z1844,Z1844⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z6946 u70 70),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z3632,(R Z7763 u119 119),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3861,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1235 96),Z5502,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2029 u119 119),Z6365,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2965,Z7150,Z2965,Z2965⟩⟩,⟨⟨(R u75 Z548 75),Z4825,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u89 Z1504 89),Z5743,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2218,(R Z6616 u119 119),Z2218,Z2218⟩,⟨(R u125 Z3145 125),Z7402,(R u125 Z3145 125),(R u125 Z3145 125)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5143,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5930,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2388 112),(R Z6844 u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3452,Z7544,Z3452,Z3452⟩⟩,⟨⟨Z1021,Z5360,Z1021,Z1021⟩,⟨Z1865,Z6134,Z1865,Z1865⟩,⟨Z2645,(R Z6969 u70 70),Z2645,Z2645⟩,⟨Z3660,(R Z7799 u119 119),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3886,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1328 u25 25),Z5550,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u112 Z2073 112),Z6392,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2996 u121 121),(R Z7199 u74 74),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z618,Z4906,Z618,Z618⟩,⟨(R u96 Z1549 96),Z5784,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2253 48),(R Z6696 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3228,Z7445,Z3228,Z3228⟩⟩,⟨⟨Z922,Z5220,Z922,Z922⟩,⟨Z1763,Z5994,Z1763,Z1763⟩,⟨(R u112 Z2431 112),(R Z6886 u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3503,Z7603,Z3503,Z3503⟩⟩,⟨⟨(R u21 Z1044 21),Z5404,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1911,(R Z6182 u74 74),Z1911,Z1911⟩,⟨Z2676,(R Z7020 u70 70),Z2676,Z2676⟩,Z3738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35107 ok35107)
