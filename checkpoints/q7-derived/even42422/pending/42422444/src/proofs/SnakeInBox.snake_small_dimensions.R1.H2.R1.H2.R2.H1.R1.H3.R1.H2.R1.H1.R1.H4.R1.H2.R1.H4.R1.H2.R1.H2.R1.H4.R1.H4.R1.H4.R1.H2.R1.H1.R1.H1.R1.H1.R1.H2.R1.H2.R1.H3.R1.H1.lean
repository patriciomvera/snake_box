import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s35507 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 3490121) (lf 1107976775717404692) (lf 2113570)) (node (lf 133053122248883) (lf 7600842270470639566876) (lf 9076897060438632464434) (lf 133053122248883)) (node (lf 130855844044998) (lf 10804690956) (lf 130855844044998) (lf 130855844044998)) (node (lf 1153054011731607728) (lf 1098953083653881864) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 118209782210711) (lf 3506553) (lf 9224119716864478986262) (lf 118209782210711)) (node (lf 3825655833) (lf 7600977379558972555294) (lf 135255903092846) (lf 3825655833)) (node (lf 52232641470535) (lf 108856349040660) (lf 52232641470535) (lf 52232641470535)) (node (lf 113643749955258445950943288) (lf 738672804676943884) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1319065) (lf 927836086473162787) (lf 1044942872669356058) (lf 1319065)) (node (lf 4228243487) (lf 9372080992216517935150) (lf 4228243487) (lf 4228243487)) (node (lf 1126021967399051474) (lf 1044925284308811812) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1056895) (lf 90162369560590) (lf 1056895) (lf 1056895))) (node (node (lf 8560081976655523119240) (lf 7822230214356251344912) (lf 135250937036836) (lf 8560081976655523119240)) (node (lf 14362984647) (lf 9298276018015710412876) (lf 14362984647) (lf 14362984647)) (node (lf 876579) (lf 1071965573770756166) (lf 876579) (lf 876579)) (node (lf 3260709) (lf 945864778902454286) (lf 3260709) (lf 3260709)))) (node (node (node (lf 109962438312073) (lf 3391829) (lf 945864778902454292) (lf 109962438312073)) (node (lf 103915996995749) (lf 9150422815860589019164) (lf 130855037943876) (lf 103915996995749)) (node (lf 14027448465) (lf 2105356) (lf 14027448465) (lf 14027448465)) (node (lf 66528305913909) (lf 7748380183268449107976) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 828750302635278472) (lf 3473791) (lf 108861718052886) (lf 828750302635278472)) (node (lf 16711622825) (lf 8855247895680004816936) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415255) (lf 88520752578582) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727731871803) (lf 11006148620) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 125355869667493) (lf 927853678659469347) (lf 15570108442) (lf 125355869667493)) (node (lf 1056831) (lf 7896134305132256542774) (lf 1056831) (lf 1056831)) (node (lf 14832853149) (lf 1157540564095877158) (lf 14832853149) (lf 14832853149)) (node (lf 3293443) (lf 1071939182068416526) (lf 3293443) (lf 3293443))) (node (node (lf 1433647) (lf 7526974227183351070744) (lf 9002893904764476096550) (lf 1433647)) (node (lf 110514274869385) (lf 9372081009808703979598) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621361844068098088) (lf 1126015366369067090) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3391789) (lf 15972810766) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1187857) (lf 3309923) (lf 1126027458379579412) (lf 1187857)) (node (lf 30239992635415) (lf 6715371534432717832222) (lf 130855172161606) (lf 30239992635415)) (node (lf 133055269994707) (lf 107756703195150) (lf 133055269994707) (lf 133055269994707)) (node (lf 139104664330421) (lf 8560181037701221892104) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 51129237069837) (lf 1116971880478433296) (lf 9003083047152732979222) (lf 51129237069837)) (node (lf 16845889723) (lf 7896134297435675148328) (lf 16845889723) (lf 16845889723)) (node (lf 5973401673) (lf 1157562553255018518) (lf 5973401673) (lf 5973401673)) (node (lf 1135045111048782010) (lf 1071954575231434764) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 26940786663461) (lf 1135026961187029027) (lf 9224119724561060380708) (lf 26940786663461)) (node (lf 2105529) (lf 9372062982216054931510) (lf 2105529) (lf 2105529)) (node (lf 8523603999) (lf 11946696754) (lf 8523603999) (lf 8523603999)) (node (lf 3211535) (lf 882795691481792526) (lf 3211535) (lf 3211535))) (node (node (lf 1450033) (lf 7896017195049270280216) (lf 9076897053841562697766) (lf 1450033)) (node (lf 8560262142083443769480) (lf 9298276037806919712880) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117020815994978472) (lf 16778535034) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3424565) (lf 10066509844) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1243022086335823893) (lf 3506545) (lf 7231862349700968775702) (lf 1243022086335823893)) (node (lf 105015642841239) (lf 8043591150937750011934) (lf 137453047332946) (lf 105015642841239)) (node (lf 119311307530437) (lf 135248588226574) (lf 119311307530437) (lf 119311307530437)) (node (lf 1684415537855774774) (lf 9224479997138087886856) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 34636696838159) (lf 783713199668355102) (lf 1044926379994693658) (lf 34636696838159)) (node (lf 12685107357) (lf 9372080991117006307372) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 141302814277658) (lf 16711885001) (lf 16711885001)) (node (lf 69827243729007) (lf 14093533196) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 92919941079177) (lf 7600761199080276983824) (lf 8781541981979301953572) (lf 92919941079177)) (node (lf 116561924391109) (lf 9372080998813587701818) (lf 116561924391109) (lf 116561924391109)) (node (lf 106390194915959185433296928) (lf 13154394180) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424537) (lf 882803388063301646) (lf 3424537) (lf 3424537))) (node (node (lf 16174686381) (lf 7822131141761518780444) (lf 8781596032871411892274) (lf 16174686381)) (node (lf 120960239378628) (lf 801729253485199368) (lf 120960239378628) (lf 120960239378628)) (node (lf 140203907735727) (lf 74768132980744) (lf 140203907735727) (lf 140203907735727)) (node (lf 3522881) (lf 891802890870751252) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 40134926016521) (lf 3244363) (lf 945853783786012692) (lf 40134926016521)) (node (lf 31339638579237) (lf 7600869292068403839004) (lf 8781541999571487998020) (lf 31339638579237)) (node (lf 1712209) (lf 90170758299660) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 6567716504954852261896) (lf 16846332147) (lf 16846332147))) (node (node (lf 117659959230615) (lf 3244411) (lf 97866601611286) (lf 117659959230615)) (node (lf 8120639541) (lf 8855364983772758523934) (lf 137455463252086) (lf 8120639541)) (node (lf 47834326425623) (lf 115459526115348) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775554793) (lf 1098960780235292684) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 417827) (lf 927837185984806947) (lf 1107993268392067098) (lf 417827)) (node (lf 12819325103) (lf 8043618184630142189620) (lf 12819325103) (lf 12819325103)) (node (lf 6241869909) (lf 1157555957124677668) (lf 6241869909) (lf 6241869909)) (node (lf 2105599) (lf 127550328307726) (lf 2105599) (lf 2105599))) (node (node (lf 12550791341) (lf 8043618164838932889616) (lf 9224443983734231646244) (lf 12550791341)) (node (lf 57729796874311) (lf 8043744299713359953998) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 1157560357452955718) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 1098987168514752526) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42334217707533) (lf 3318163) (lf 1098987168514752532) (lf 42334217707533)) (node (lf 846777897163571364) (lf 8043699236229295472668) (lf 9224444001326417690692) (lf 846777897163571364)) (node (lf 16174948553) (lf 137449758998540) (lf 16174948553) (lf 16174948553)) (node (lf 1675405039931916340) (lf 7231925392399170682888) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 972878685320454280) (lf 702640709056036880) (lf 8560235088593331830806) (lf 972878685320454280)) (node (lf 67624059232283) (lf 7896026211044618059816) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804116164807) (lf 747686058896179222) (lf 135804116164807) (lf 135804116164807)) (node (lf 67627146502203) (lf 801731996492808204) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 30239724216359) (lf 954876376337989667) (lf 15972810778) (lf 30239724216359)) (node (lf 96718788214909369626001440) (lf 9298086854736732602422) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353229) (lf 1157555957258895398) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 90162369609742) (lf 3416479) (lf 3416479))) (node (node (lf 11142112670088899641358) (lf 9371648634557661675544) (lf 8781596026274342125606) (lf 11142112670088899641358)) (node (lf 119310502125705) (lf 9372081013107238862932) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789388489) (lf 1157555961688080488) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359023) (lf 1099009158747635726) (lf 3359023) (lf 3359023)))) (node (node (node (lf 82209907429036952849072136) (lf 3309929) (lf 16778215444) (lf 82209907429036952849072136)) (node (lf 93694038668630720082395158) (lf 8043537107742221467678) (lf 9003083073541012045894) (lf 93694038668630720082395158)) (node (lf 48933972369477) (lf 141300532297742) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298276040563618382004) (lf 115457848393736) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12617777309) (lf 981868287690563608) (lf 882795691481792538) (lf 12617777309)) (node (lf 4094124085) (lf 9371900844932887904296) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 141298384551962) (lf 8120901717) (lf 8120901717)) (node (lf 68727732084797) (lf 891820483057057804) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 26940786663433) (lf 5756068777307456864272) (lf 97867541135396) (lf 26940786663433)) (node (lf 9445588753034933305504) (lf 7896134307331279798330) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070879) (lf 1157559256599134258) (lf 14967070879) (lf 14967070879)) (node (lf 3490065) (lf 1071946878649925646) (lf 3490065) (lf 3490065))) (node (node (lf 3288703017) (lf 9371864807339775852568) (lf 7748515314347014651954) (lf 3288703017)) (node (lf 7181393997) (lf 141302814277665) (lf 7181393997) (lf 7181393997)) (node (lf 909419) (lf 1157562559160598638) (lf 909419) (lf 909419)) (node (lf 3424567) (lf 1125982378402168852) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1237015) (lf 3309941) (lf 90170020102166) (lf 1237015)) (node (lf 135801968418967) (lf 8043600158137004769310) (lf 9224471030620763357266) (lf 135801968418967)) (node (lf 134704470319301) (lf 88520752545812) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775308983) (lf 114700) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 104464343359638) (lf 927828389891694622) (lf 1125991174495322138) (lf 104464343359638)) (node (lf 16980091061) (lf 9297996778346138517550) (lf 16980091061) (lf 16980091061)) (node (lf 6241869851) (lf 134151224066074) (lf 6241869851) (lf 6241869851)) (node (lf 115457138711704186097745982) (lf 15570108428) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 101716168335497) (lf 6346391609265000529936) (lf 8560235096289913225252) (lf 101716168335497)) (node (lf 1630279) (lf 9371873840927309676616) (lf 1630279) (lf 1630279)) (node (lf 2105567) (lf 1098986069003108385) (lf 2105567) (lf 2105567)) (node (lf 3162395) (lf 1071954575231434766) (lf 3162395) (lf 3162395))) (node (node (lf 8855234388183685070992) (lf 9150296715071022415900) (lf 127555295051826) (lf 8855234388183685070992)) (node (lf 14765629636) (lf 1157533965012746248) (lf 14765629636) (lf 14765629636)) (node (lf 139654084812974) (lf 1071931485486956552) (lf 139654084812974) (lf 139654084812974)) (node (lf 3260741) (lf 1071946878649925652) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1188989886728962057) (lf 3359055) (lf 1107983372787269652) (lf 1188989886728962057)) (node (lf 64324987412517) (lf 8043600157037493141532) (lf 8560235113882099269700) (lf 64324987412517)) (node (lf 5436448841) (lf 108862456250380) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 801715503818293256) (lf 16577880275) (lf 16577880275))) (node (node (lf 13745439023113) (lf 3391869) (lf 9224173760060007530518) (lf 13745439023113)) (node (lf 12416639157) (lf 8043744273325080887326) (lf 9224480056511715786868) (lf 12416639157)) (node (lf 65427317907479) (lf 1318932) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854497302006923448) (lf 108856348983308) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1315079681179164706) (lf 1144009971319816227) (lf 1098987168514752538) (lf 1315079681179164706)) (node (lf 12819292319) (lf 7822347327737772490804) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 1125990075454144548) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 137447140917262) (lf 3162371) (lf 3162371))) (node (node (lf 12483674284) (lf 9372026932528314974224) (lf 7231925408891845099558) (lf 12483674284)) (node (lf 57729796874309) (lf 9371909873022863589454) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 14093533217) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 14093533198) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1207006484530069517) (lf 3473761) (lf 1071972167417741332) (lf 1207006484530069517)) (node (lf 1098981675319574692) (lf 8043744272225569259548) (lf 115462009143366) (lf 1098981675319574692)) (node (lf 50033618231379) (lf 10804740110) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576213) (lf 97865662087176) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 50031738740763) (lf 783705503086960656) (lf 127553416003606) (lf 50031738740763)) (node (lf 11584834534455804051482) (lf 7600959370658021179432) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 135804116066455) (lf 1157533965952270358) (lf 135804116066455) (lf 135804116066455)) (node (lf 13946306040904549089338) (lf 11140382732) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1324087980348203042) (lf 1144027563506122787) (lf 1108019656671526938) (lf 1324087980348203042)) (node (lf 1564833) (lf 9298122883533751631926) (lf 1564833) (lf 1564833)) (node (lf 6376087639) (lf 1125991177113255974) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 108856348983310) (lf 3547567) (lf 3547567))) (node (node (lf 11879702695) (lf 7526983234382605828120) (lf 127554489745446) (lf 11879702695)) (node (lf 119310502109321) (lf 9298239994716249522262) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108474212521) (lf 15972810785) (lf 128108474212521) (lf 128108474212521)) (node (lf 3506479) (lf 1126034055449444366) (lf 3506479) (lf 3506479)))) (node (node (node (lf 114359947894920) (lf 3285391) (lf 1126035154961088532) (lf 114359947894920)) (node (lf 93696104730988573316399126) (lf 6862972508620426952734) (lf 9224471024023693590598) (lf 93696104730988573316399126)) (node (lf 51132995624981) (lf 270350) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 9076842994153359736840) (lf 2023543) (lf 2023543))) (node (node (lf 120958896832669) (lf 927827290380066844) (lf 11006148634) (lf 120958896832669)) (node (lf 4094074925) (lf 9372026945722454507560) (lf 4094074925) (lf 4094074925)) (node (lf 8120901657) (lf 107762944606234) (lf 8120901657) (lf 8120901657)) (node (lf 14020102025498824769596) (lf 1107993268392067084) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 57727112241161) (lf 8043465042451602014224) (lf 7748515306650433257508) (lf 57727112241161)) (node (lf 178125984563269) (lf 8043735281518988918842) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587343) (lf 1157533969039278148) (lf 17114587343) (lf 17114587343)) (node (lf 3293461) (lf 801731996492808206) (lf 3293461) (lf 3293461))) (node (node (lf 7583703081) (lf 6198817663272125448220) (lf 9002893911361545863218) (lf 7583703081)) (node (lf 181426532761676) (lf 88519812956168) (lf 181426532761676) (lf 181426532761676)) (node (lf 62129856929871) (lf 1126035157578367094) (lf 62129856929871) (lf 62129856929871)) (node (lf 3473723) (lf 108856348983316) (lf 3473723) (lf 3473723)))) (node (node (node (lf 47832447049751) (lf 3252619) (lf 9224110709665224228886) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 7822257243650597011486) (lf 135255500439656) (lf 7010591510958326464662)) (node (lf 990910679573217476) (lf 141298250317844) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1144050661371822262) (lf 91262015406092) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 999903581619609750) (lf 1080950779503992862) (lf 1044932977064558618) (lf 999903581619609750)) (node (lf 9298010295745849426076) (lf 8043708253324154880046) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8255135827) (lf 137449758998554) (lf 8255135827) (lf 8255135827)) (node (lf 140204578824415) (lf 1126027458379579404) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 128104984289445) (lf 7822131135164449013776) (lf 9076743930354720194596) (lf 128104984289445)) (node (lf 179225630408775) (lf 9372026963314640552008) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105565) (lf 945864784204152902) (lf 2105565) (lf 2105565)) (node (lf 3293467) (lf 891820483057057806) (lf 3293467) (lf 3293467))) (node (node (lf 1378133375302656034) (lf 6862945485923151052828) (lf 9224416969833048768562) (lf 1378133375302656034)) (node (lf 5302181903) (lf 10805641224) (lf 5302181903) (lf 5302181903)) (node (lf 1974385) (lf 738665108095533064) (lf 1974385) (lf 1974385)) (node (lf 3211591) (lf 801731996492808212) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 110512261243017) (lf 3227987) (lf 13153894420) (lf 110512261243017)) (node (lf 93091568025198314593337380) (lf 7822257242551085383708) (lf 9076743947946906239044) (lf 93091568025198314593337380)) (node (lf 7583965201) (lf 141302814277644) (lf 7583965201) (lf 7583965201)) (node (lf 16309182643) (lf 90169080578056) (lf 16309182643) (lf 16309182643))) (node (node (lf 84628054252200188107210760) (lf 3539325) (lf 8781532967083465801750) (lf 84628054252200188107210760)) (node (lf 12416622761) (lf 9371927861033094037534) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748167) (lf 141303619682324) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979483) (lf 747687700647411724) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 125906229469349) (lf 963872580610506787) (lf 14093533210) (lf 125906229469349)) (node (lf 17114325151) (lf 8043618185729653817398) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 882796797234806822) (lf 8389369885) (lf 8389369885)) (node (lf 3227907) (lf 882787994900283406) (lf 3227907) (lf 3227907))) (node (node (lf 1351112876781576204) (lf 6198808653873847435288) (lf 9224173768856100552742) (lf 1351112876781576204)) (node (lf 99135754527527676485861384) (lf 9371927887421373104206) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 1098993768604794962) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457321) (lf 1071984262045827086) (lf 3457321) (lf 3457321)))) (node (node (node (lf 43433863667727) (lf 3162467) (lf 15570108436) (lf 43433863667727)) (node (lf 65424767508531) (lf 9371927859933582409756) (lf 127556637229126) (lf 65424767508531)) (node (lf 185823505596499) (lf 91268122460174) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905641205973) (lf 9224173752363426136072) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1270064576834289691) (lf 927820693310300176) (lf 130851950936086) (lf 1270064576834289691)) (node (lf 138001394393267) (lf 7896125290236420390952) (lf 138001394393267) (lf 138001394393267)) (node (lf 9076770979996205891734) (lf 17248206870) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204578660539) (lf 891810587452260364) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 11678318759) (lf 1135024762163740707) (lf 7748380198661611896868) (lf 11678318759)) (node (lf 1548449) (lf 9371927874227233570870) (lf 1548449) (lf 1548449)) (node (lf 8523604055) (lf 1157533967831318578) (lf 8523604055) (lf 8523604055)) (node (lf 3326217) (lf 134148203429902) (lf 3326217) (lf 3326217))) (node (node (lf 16040452263) (lf 6715371531134182948888) (lf 130853024677926) (lf 16040452263)) (node (lf 8560262142083443769540) (lf 9150666044325327929434) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835670185) (lf 16375881844) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309875) (lf 801723200399654932) (lf 3309875) (lf 3309875)))) (node (node (node (lf 29139004497941) (lf 3408241) (lf 1044917583901573142) (lf 29139004497941)) (node (lf 101717107859607) (lf 6862999530218191224862) (lf 9076843034835289964626) (lf 101717107859607)) (node (lf 64327672045637) (lf 141303216979982) (lf 64327672045637) (lf 64327672045637)) (node (lf 69826975031351) (lf 135249057988616) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52228882915351) (lf 1116978477548199964) (lf 1125990074983677978) (lf 52228882915351)) (node (lf 8389107757) (lf 9371765739143089799212) (lf 8389107757) (lf 8389107757)) (node (lf 14564384921) (lf 115459526115354) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345000124) (lf 1071965570347876364) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 89464347826477860678582280) (lf 6420169578360718196752) (lf 9076680879959936892964) (lf 89464347826477860678582280)) (node (lf 125907840344261) (lf 8855419042361449857082) (lf 125907840344261) (lf 125907840344261)) (node (lf 778321) (lf 1044942876494856260) (lf 778321) (lf 778321)) (node (lf 3277079) (lf 1044926379994693646) (lf 3277079) (lf 3277079))) (node (node (lf 11879702673) (lf 6862900449926877265948) (lf 8781541989675883348018) (lf 11879702673)) (node (lf 5436448837) (lf 88519813054472) (lf 5436448837) (lf 5436448837)) (node (lf 69826438094895) (lf 882780298318807048) (lf 69826438094895) (lf 69826438094895)) (node (lf 3408193) (lf 137447140966420) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1252047979033116695) (lf 3375481) (lf 91269531746326) (lf 1252047979033116695)) (node (lf 9076653869361651826838) (lf 9150422816960100646942) (lf 9224444021117626990696) (lf 9076653869361651826838)) (node (lf 1098999269854716100) (lf 141299189956628) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2039929) (lf 127550328307724) (lf 2039929) (lf 2039929))) (node (node (lf 270361) (lf 918826688060915747) (lf 1107983372787269658) (lf 270361)) (node (lf 8523341883) (lf 9150548926545760272430) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139091) (lf 1157522971775352868) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881521099733975230) (lf 16778215436) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128104984289417) (lf 6420241635954756255760) (lf 9076843009546522525732) (lf 128104984289417)) (node (lf 117661570236615) (lf 9371900864724097204300) (lf 117661570236615) (lf 117661570236615)) (node (lf 1777825) (lf 13288128545) (lf 1777825) (lf 1777825)) (node (lf 3359007) (lf 1071964470836232206) (lf 3359007) (lf 3359007))) (node (node (lf 133603213615283) (lf 9371720694350722990108) (lf 137450899849266) (lf 133603213615283)) (node (lf 131405666967751) (lf 1107974028146950152) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380161131920359472) (lf 891787497707831304) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3342663) (lf 1044926379994693652) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 1122313) (lf 3539273) (lf 1125991174495322132) (lf 1122313)) (node (lf 133053390684339) (lf 8043564128240474112028) (lf 9224471013028577312818) (lf 133053390684339)) (node (lf 130856783577295) (lf 17247141900) (lf 130856783577295) (lf 130856783577295)) (node (lf 9445818464106941382832) (lf 1107960283042840584) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 100066162573463) (lf 3539321) (lf 7231925400095752077334) (lf 100066162573463)) (node (lf 8120639543) (lf 8043699237328807100446) (lf 137454926381166) (lf 8120639543)) (node (lf 65427317907539) (lf 108862456250388) (lf 65427317907539) (lf 65427317907539)) (node (lf 113643749955258445950812216) (lf 801723200399654924) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319057) (lf 954857684640038947) (lf 13153894426) (lf 1319057)) (node (lf 8523341871) (lf 7896026217641687826484) (lf 8523341871) (lf 8523341871)) (node (lf 137453853442267) (lf 1157552658589745188) (lf 137453853442267) (lf 137453853442267)) (node (lf 1056893) (lf 97859890479118) (lf 1056893) (lf 1056893))) (node (node (lf 8560118005452542083208) (lf 7379517363785671557136) (lf 137449960325156) (lf 8560118005452542083208)) (node (lf 1646665) (lf 9372062994310682837068) (lf 1646665) (lf 1646665)) (node (lf 23757406242) (lf 1157555959406379078) (lf 23757406242) (lf 23757406242)) (node (lf 3309861) (lf 1044943972181000206) (lf 3309861) (lf 3309861)))) (node (node (node (lf 900812294652559497) (lf 3539285) (lf 1044943972181000212) (lf 900812294652559497)) (node (lf 134702859460787) (lf 9297996768450533867548) (lf 134153572876356) (lf 134702859460787)) (node (lf 14027432137) (lf 134151224066060) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 91268592222216) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 972865490711134344) (lf 3506559) (lf 8781541974282720559126) (lf 972865490711134344)) (node (lf 16711622809) (lf 9150395800859894513704) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 738678859641421846) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243630683) (lf 1098968476816801804) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 125356406538405) (lf 954875276826345507) (lf 1099005860212703258) (lf 125356406538405)) (node (lf 499769) (lf 8043708257722201391158) (lf 499769) (lf 499769)) (node (lf 14832804045) (lf 1044926383820439590) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 1098960780235292686) (lf 3318163) (lf 3318163))) (node (node (lf 26941189316623) (lf 7600761203478323494936) (lf 9076680881059448520742) (lf 26941189316623)) (node (lf 128107132035271) (lf 9371927890719907987540) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621357445551554600) (lf 1157562557281550418) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3457325) (lf 16375513102) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9346855575561) (lf 3342691) (lf 15972810772) (lf 9346855575561)) (node (lf 65424633258023) (lf 6862945487022662680606) (lf 134153707094086) (lf 65424633258023)) (node (lf 133055538430163) (lf 107762944606222) (lf 133055538430163) (lf 133055538430163)) (node (lf 134705544077493) (lf 108860778528776) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 51131384569877) (lf 1143993478645309456) (lf 9224443976037650251798) (lf 51131384569877)) (node (lf 16845856947) (lf 8855364989270316662824) (lf 16845856947) (lf 16845856947)) (node (lf 8120901719) (lf 90170758299674) (lf 8120901719) (lf 8120901719)) (node (lf 1144052310303523002) (lf 1098976173398310924) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 31338833174565) (lf 1144034160575987747) (lf 7231925407792333471780) (lf 31338833174565)) (node (lf 1450145) (lf 9372080996614564446262) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 11946434610) (lf 14967070935) (lf 14967070935)) (node (lf 3244303) (lf 891802890870751246) (lf 3244303) (lf 3244303))) (node (node (lf 3288719405) (lf 7379517368183718068248) (lf 9224471006431507546150) (lf 3288719405)) (node (lf 8560262142083443753096) (lf 9372081032898448162936) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117024664621220008) (lf 17249026170) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3506485) (lf 1071939182068416532) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1243039678521868309) (lf 3539313) (lf 7305649325995941199894) (lf 1243039678521868309)) (node (lf 135802505322675) (lf 6863008537417445982238) (lf 9003083080138081812562) (lf 135802505322675)) (node (lf 134704738771155) (lf 141303753916430) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204444672243) (lf 90162369511436) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 52228882882575) (lf 810734797835231262) (lf 11140382746) (lf 52228882882575)) (node (lf 16980091067) (lf 7896026214343152943150) (lf 16980091067) (lf 16980091067)) (node (lf 14564270233) (lf 1318938) (lf 14564270233) (lf 14564270233)) (node (lf 69827243663423) (lf 1071972167417741324) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 128104447402149) (lf 8043483056850111528976) (lf 9002902910864219226148) (lf 128104447402149)) (node (lf 125358017413317) (lf 9371864833728054919240) (lf 125358017413317) (lf 125358017413317)) (node (lf 1827037) (lf 17248583748) (lf 1827037) (lf 1827037)) (node (lf 3473689) (lf 945853783786012686) (lf 3473689) (lf 3473689))) (node (node (lf 11879653521) (lf 7895918118056491204636) (lf 9002956961756329164850) (lf 11879653521)) (node (lf 120960239378628) (lf 882794046778015752) (lf 120960239378628) (lf 120960239378628)) (node (lf 132507191861423) (lf 675614712372772872) (lf 132507191861423) (lf 132507191861423)) (node (lf 3547567) (lf 945846087204503572) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 40134926082057) (lf 3260747) (lf 1044932977064558612) (lf 40134926082057)) (node (lf 64325255864371) (lf 7822230220953321111580) (lf 9002902928456405270596) (lf 64325255864371)) (node (lf 5436465229) (lf 141298250317836) (lf 5436465229) (lf 5436465229)) (node (lf 16443662547) (lf 8559964864919107715080) (lf 16443662547) (lf 16443662547))) (node (node (lf 963870386419859607) (lf 3277179) (lf 8781451902290172985366) (lf 963870386419859607)) (node (lf 3825541145) (lf 9150512888952648220702) (lf 9076897093423981297774) (lf 3825541145)) (node (lf 65426781003799) (lf 141301337702420) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775456441) (lf 1125982378402168844) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1351717) (lf 963865983540641827) (lf 1126007667169984538) (lf 1351717)) (node (lf 12819325087) (lf 7822338320538517733428) (lf 12819325087) (lf 12819325087)) (node (lf 6241869901) (lf 1157559255659610148) (lf 6241869901) (lf 6241869901)) (node (lf 2105597) (lf 163854) (lf 2105597) (lf 2105597))) (node (node (lf 1433773) (lf 7600977371862391160848) (lf 9076897052742051069988) (lf 1433773)) (node (lf 44535120453641) (lf 8855401038958056620110) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241477) (lf 1157562556476244038) (lf 15638241477) (lf 15638241477)) (node (lf 3227943) (lf 1107994367903711246) (lf 3227943) (lf 3227943)))) (node (node (node (lf 42334217805837) (lf 3375457) (lf 1107994367903711252) (lf 42334217805837)) (node (lf 9002857885867424759972) (lf 9371864809538799108124) (lf 9076897070334237114436) (lf 9002857885867424759972)) (node (lf 14027399313) (lf 10804690958) (lf 14027399313) (lf 14027399313)) (node (lf 1675407238955171892) (lf 7305712368694143107080) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 32437673631771) (lf 711647908310794256) (lf 115458787917846) (lf 32437673631771)) (node (lf 34638576115739) (lf 9371765736944066543656) (lf 34638576115739) (lf 34638576115739)) (node (lf 118211661586583) (lf 1157516373765963798) (lf 118211661586583) (lf 118211661586583)) (node (lf 13946306041455445885018) (lf 882796790993436684) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 10846928735012546469922) (lf 963883575726948387) (lf 16375513114) (lf 10846928735012546469922)) (node (lf 1564861) (lf 9150539923744552026166) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 1098969579348983846) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 91262015455246) (lf 3449251) (lf 3449251))) (node (node (lf 11142328850567662002214) (lf 6198817661073102192664) (lf 9002956955159259398182) (lf 11142328850567662002214)) (node (lf 128106595147913) (lf 9150566962934502342742) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388457) (lf 1157559260223012968) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408175) (lf 1108016358136594446) (lf 3408175) (lf 3408175)))) (node (node (node (lf 82209907429036952849055752) (lf 3342697) (lf 1126030756914511892) (lf 82209907429036952849055752)) (node (lf 93696104730989123407855654) (lf 6862963501421172195358) (lf 9076870049835984470086) (lf 93696104730989123407855654)) (node (lf 64327403610195) (lf 115459526115342) (lf 64327403610195) (lf 64327403610195)) (node (lf 9150688575524852891828) (lf 9224317867551502254088) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14765260957) (lf 711654505380560924) (lf 891802890870751258) (lf 14765260957)) (node (lf 4094124077) (lf 9371909852132142661672) (lf 4094124077) (lf 4094124077)) (node (lf 5973385241) (lf 97867339808794) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025499227619388) (lf 1044942872669356044) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 57727649128487) (lf 5829855753602429288464) (lf 8781451909986754379812) (lf 57727649128487)) (node (lf 1613893) (lf 8043708259921224646714) (lf 1613893) (lf 1613893)) (node (lf 14967038159) (lf 1157560356110778418) (lf 14967038159) (lf 14967038159)) (node (lf 3522833) (lf 1098968476816801806) (lf 3522833) (lf 3522833))) (node (node (lf 3288702993) (lf 9150539907251877609496) (lf 8560172053591711318066) (lf 3288702993)) (node (lf 7181393999) (lf 137449759055994) (lf 7181393999) (lf 7181393999)) (node (lf 1007723) (lf 1157560360539963508) (lf 1007723) (lf 1007723)) (node (lf 3473719) (lf 90162369609748) (lf 3473719) (lf 3473719)))) (node (node (node (lf 30238650343447) (lf 3342709) (lf 8781388851895389683734) (lf 30238650343447)) (node (lf 105015642742935) (lf 7379535385880762466334) (lf 9224480037820018114642) (lf 105015642742935)) (node (lf 134704738771141) (lf 141297310679060) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204310421687) (lf 134148203331596) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 122056529404054) (lf 954849988058570782) (lf 882803388063301658) (lf 122056529404054)) (node (lf 12684992669) (lf 9371783754641110941742) (lf 12684992669) (lf 12684992669)) (node (lf 67626206978075) (lf 141303619682330) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138711701987074490430) (lf 1071984262045827084) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 128105521160359) (lf 6641539514444890226704) (lf 115459727441956) (lf 128105521160359)) (node (lf 47834058006599) (lf 8855392028460266979400) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826977) (lf 1107993268392067105) (lf 1826977) (lf 1826977)) (node (lf 3195163) (lf 1098976173398310926) (lf 3195163) (lf 3195163))) (node (node (lf 1466419) (lf 9297870667660967264284) (lf 8781695112063214223410) (lf 1466419)) (node (lf 120960239378628) (lf 945844441561317384) (lf 120960239378628) (lf 120960239378628)) (node (lf 131957436039342) (lf 1107960283042791432) (lf 131957436039342) (lf 131957436039342)) (node (lf 3293509) (lf 1098968476816801812) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 92919001391241) (lf 3490127) (lf 1125997771565187092) (lf 92919001391241)) (node (lf 64324987412501) (lf 9371765730346996776988) (lf 115461874925636) (lf 64324987412501)) (node (lf 7583965261) (lf 115459526115340) (lf 7583965261) (lf 7583965261)) (node (lf 16577880243) (lf 9127018504) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759285257) (lf 3416479) (lf 7305793441184017317910) (lf 31337759285257)) (node (lf 12416639145) (lf 8855419026968287068190) (lf 12416639145) (lf 12416639145)) (node (lf 65426780905495) (lf 2105364) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854496202495295672) (lf 115454224056332) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1315079681447600162) (lf 981883680853491747) (lf 1107994367903711258) (lf 1315079681447600162)) (node (lf 17114325175) (lf 8043708256622689763380) (lf 17114325175) (lf 17114325175)) (node (lf 8389369941) (lf 801732003941990438) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 738672804676943886) (lf 3187075) (lf 3187075))) (node (node (lf 1417261) (lf 9372062961325334003728) (lf 7748434242956652068902) (lf 1417261)) (node (lf 57730333745221) (lf 8855419053356566134862) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369543845) (lf 17248698450) (lf 15369543845) (lf 15369543845)) (node (lf 3375401) (lf 1071972167417741326) (lf 3375401) (lf 3375401)))) (node (node (node (lf 25840603766799) (lf 3490145) (lf 1098993765584617492) (lf 25840603766799)) (node (lf 1098981675520925860) (lf 8855419025868775440412) (lf 8781596043866528170054) (lf 1098981675520925860)) (node (lf 1522266157846528083) (lf 90170758299662) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104933028069) (lf 8781451894593591590920) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1270046982769180699) (lf 819734300642795536) (lf 8781695096670051434518) (lf 1270046982769180699)) (node (lf 11585104751533025091634) (lf 7822320299542938452008) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9076798002144061571270) (lf 1157540563022135318) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067229403) (lf 1098969576328445964) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 100617059377319) (lf 963886874261880867) (lf 1126035154961088538) (lf 100617059377319)) (node (lf 2105535) (lf 9371909859828724056118) (lf 2105535) (lf 2105535)) (node (lf 6376087631) (lf 1157562554328760358) (lf 6376087631) (lf 6376087631)) (node (lf 3178761) (lf 115454224056334) (lf 3178761) (lf 3178761))) (node (node (lf 16040468655) (lf 7600770210677578252312) (lf 8781695105466144456742) (lf 16040468655)) (node (lf 128106595131529) (lf 9298276023513268551766) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 15973228654) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162419) (lf 1126035154961088526) (lf 3162419) (lf 3162419)))) (node (node (node (lf 114361021759633) (lf 3309935) (lf 738672804676976662) (lf 114361021759633)) (node (lf 101717107957927) (lf 7600842271570151194654) (lf 9224480031222948347974) (lf 101717107957927)) (node (lf 64327135158341) (lf 1318926) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827109511255) (lf 9224416946743304585224) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1302559) (lf 954848888546943004) (lf 1071946878649925658) (lf 1302559)) (node (lf 4094074909) (lf 9372062974519473537064) (lf 4094074909) (lf 4094074909)) (node (lf 14564384981) (lf 108856349040666) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245789) (lf 945864778902454284) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 57727112224777) (lf 9371630615761105649680) (lf 8560172045895129923620) (lf 57727112224777)) (node (lf 178126521434181) (lf 8043744288718243676218) (lf 178126521434181) (lf 178126521434181)) (node (lf 14966972575) (lf 945863679390810145) (lf 14966972575) (lf 14966972575)) (node (lf 3326229) (lf 882796790993436686) (lf 3326229) (lf 3326229))) (node (node (lf 7583703057) (lf 6346391615862070296604) (lf 9076680887656518287410) (lf 7583703057)) (node (lf 181426532859980) (lf 88519813005320) (lf 181426532859980) (lf 181426532859980)) (node (lf 69826572574799) (lf 1157562559697469558) (lf 69826572574799) (lf 69826572574799)) (node (lf 3522875) (lf 127550328356884) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1252030385236410391) (lf 3277175) (lf 7231871356900223533078) (lf 1252030385236410391)) (node (lf 9076653869361651925158) (lf 7896044219945569435678) (lf 137454523727976) (lf 9076653869361651925158)) (node (lf 1098999269854716114) (lf 91270269943828) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1117028513516011702) (lf 97859890479116) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1318945) (lf 1116979577059827742) (lf 11945787418) (lf 1318945)) (node (lf 4228341815) (lf 8855364992568851546158) (lf 4228341815) (lf 4228341815)) (node (lf 6107586587) (lf 141304022384666) (lf 6107586587) (lf 6107586587)) (node (lf 140204578824383) (lf 15972810764) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 101716168319113) (lf 8043492064049366286352) (lf 9224317882944665042980) (lf 101716168319113)) (node (lf 179226167279687) (lf 9372062992111659581512) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810593) (lf 1157540566243360838) (lf 1810593) (lf 1810593)) (node (lf 3326235) (lf 945863679390810126) (lf 3326235) (lf 3326235))) (node (node (lf 1378133375436873762) (lf 7379454319987958022172) (lf 130853829984306) (lf 1378133375436873762)) (node (lf 7449731087) (lf 17248092168) (lf 7449731087) (lf 7449731087)) (node (lf 13577380161132323209296) (lf 747672307484491784) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3227975) (lf 882796790993436692) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 92369178460297) (lf 3277139) (lf 1098986069003108372) (lf 92369178460297)) (node (lf 93091568025198314593222676) (lf 7896044218846057807900) (lf 9224317900536851087428) (lf 93091568025198314593222676)) (node (lf 14027448525) (lf 270348) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 8781388844198808289288) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107194376) (lf 3359103) (lf 9002893895968383074326) (lf 84628054252200188107194376)) (node (lf 12416622745) (lf 9372080983420424912926) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748119) (lf 135250735710228) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827377979451) (lf 801730896981164044) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 125906229502117) (lf 981886979388424227) (lf 1098993765584617498) (lf 125906229502117)) (node (lf 9371806279240076607646) (lf 9297996782744185028662) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832853205) (lf 891803996489564198) (lf 14832853205) (lf 14832853205)) (node (lf 3252619) (lf 891795194289242126) (lf 3252619) (lf 3252619))) (node (node (lf 11879686309) (lf 6641530511643681980440) (lf 7748515307749944885286) (lf 11879686309)) (node (lf 114912455614661) (lf 9150666037728258162766) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642281) (lf 1098993766457311314) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506473) (lf 1099005860212703246) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1216014782356914191) (lf 3195235) (lf 1071984262045827092) (lf 1216014782356914191)) (node (lf 65424767508519) (lf 9372026939125384740892) (lf 8781695123058330501190) (lf 65424767508519)) (node (lf 120410953392339) (lf 141298384551950) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641074869) (lf 107761266884616) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15944730714125) (lf 954842291477176336) (lf 134150485868566) (lf 15944730714125)) (node (lf 16845873339) (lf 8855355982071061905448) (lf 16845873339) (lf 16845873339)) (node (lf 9076798002144061472918) (lf 1157555956185153558) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144052860663513306) (lf 945853783786012684) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 12215189671) (lf 1144031961552699427) (lf 91270471270436) (lf 12215189671)) (node (lf 2105533) (lf 9150666024534118629430) (lf 2105533) (lf 2105533)) (node (lf 6376054815) (lf 1157540564901183538) (lf 6376054815) (lf 6376054815)) (node (lf 3178765) (lf 137447140966414) (lf 3178765) (lf 3178765))) (node (node (lf 16040583343) (lf 7379454317788934766616) (lf 134151559610406) (lf 16040583343)) (node (lf 7969930299079227113608) (lf 9298239996915272777818) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117024664621449416) (lf 17248977012) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3326259) (lf 882787994900283412) (lf 3326259) (lf 3326259)))) (node (node (node (lf 46731190542357) (lf 3441009) (lf 10066542614) (lf 46731190542357)) (node (lf 135802102669479) (lf 7600869293167915466782) (lf 130855977467986) (lf 135802102669479)) (node (lf 64327672045589) (lf 134151224066062) (lf 64327672045589) (lf 64327672045589)) (node (lf 1684415537923154006) (lf 137448081276936) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 34636696870927) (lf 1134992876326117404) (lf 801731996492808218) (lf 34636696870927)) (node (lf 8389107741) (lf 8043618180232095678508) (lf 8389107741) (lf 8389107741)) (node (lf 14564368585) (lf 141301337702426) (lf 14564368585) (lf 14564368585)) (node (lf 1153060609606779068) (lf 1098987168514752524) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 89464347826477860678565896) (lf 6641530507245635469328) (lf 9224254832549881741348) (lf 89464347826477860678565896)) (node (lf 125908377215173) (lf 9150566947541339553850) (lf 125908377215173) (lf 125908377215173)) (node (lf 761945) (lf 1157552660737228868) (lf 761945) (lf 761945)) (node (lf 3293463) (lf 11140382734) (lf 3293463) (lf 3293463))) (node (node (lf 16174686383) (lf 7379409283991684235292) (lf 9002902918560800620594) (lf 16174686383)) (node (lf 6241755205) (lf 738678858701897736) (lf 6241755205) (lf 6241755205)) (node (lf 13503521126143666798638) (lf 1044909887320064008) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3440961) (lf 747687700647411732) (lf 3440961) (lf 3440961)))) (node (node (node (lf 100615985504407) (lf 3424633) (lf 8781397859094644441110) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 9297996769550045495326) (lf 9224471042715391262824) (lf 9076653868811560468630)) (node (lf 1761367) (lf 107756703195156) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 163852) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 270353) (lf 954855485616750627) (lf 1125997771565187098) (lf 270353)) (node (lf 4228309039) (lf 9371909855430677545006) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356819) (lf 882795691481792545) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881521099197104318) (lf 1126030756914511884) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 128105521160329) (lf 7600833256674315042832) (lf 9224416962136467374116) (lf 128105521160329)) (node (lf 117661570236615) (lf 9150666036628746534988) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105553) (lf 13288874054) (lf 2105553) (lf 2105553)) (node (lf 3490079) (lf 1098986069003108366) (lf 3490079) (lf 3490079))) (node (node (lf 133603213631667) (lf 6715398554930970476572) (lf 9003083062545895768114) (lf 133603213631667)) (node (lf 131406606491847) (lf 1125988426656464904) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507192074449) (lf 1044909887320129544) (lf 132507192074449) (lf 132507192074449)) (node (lf 3375433) (lf 11140382740) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 22541666230281) (lf 3162443) (lf 882803388063301652) (lf 22541666230281)) (node (lf 133053390700723) (lf 9371729701549977747484) (lf 7748524331441874059332) (lf 133053390700723)) (node (lf 1071978771065200838) (lf 88520752545804) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1153054011328954544) (lf 1125974681820758024) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 117658348617879) (lf 3187075) (lf 7748434234160559046678) (lf 117658348617879)) (node (lf 3825639465) (lf 7896134291938117009438) (lf 135256305746036) (lf 3825639465)) (node (lf 52232641470487) (lf 141300532297748) (lf 52232641470487) (lf 52232641470487)) (node (lf 113643749955258445145505848) (lf 945838390622994444) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 303139) (lf 981879282806915107) (lf 1071964470836232218) (lf 303139)) (node (lf 8523341855) (lf 9150404814656219037748) (lf 8523341855) (lf 8523341855)) (node (lf 137453719216338) (lf 11007172644) (lf 137453719216338) (lf 137453719216338)) (node (lf 1056889) (lf 107756703088654) (lf 1056889) (lf 1056889))) (node (node (lf 8560118009301034123400) (lf 7896026197850478526480) (lf 9003083054849314373668) (lf 8560118009301034123400)) (node (lf 57729259987013) (lf 9372081008709192351820) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990885) (lf 1157559257941311558) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 13288128526) (lf 3326245) (lf 3326245)))) (node (node (node (lf 24740957921293) (lf 3424599) (lf 13288128532) (lf 24740957921293)) (node (lf 134702322573477) (lf 9371783744745506291740) (lf 135253084520516) (lf 134702322573477)) (node (lf 16174948557) (lf 141303619682316) (lf 16174948557) (lf 16174948557)) (node (lf 1675407239156768852) (lf 9076545756577952743432) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 972878685320454294) (lf 3539327) (lf 9076689879462610255894) (lf 972878685320454294)) (node (lf 1531963) (lf 7379517376979811090472) (lf 1531963) (lf 1531963)) (node (lf 135804653068499) (lf 738672810918182934) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827243630651) (lf 1107975676205760524) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 125356406571173) (lf 981896874993221667) (lf 1108013059601661978) (lf 125356406571173)) (node (lf 466993) (lf 8855364996966898057270) (lf 466993) (lf 466993)) (node (lf 16980353237) (lf 1157552658723962918) (lf 16980353237) (lf 16980353237)) (node (lf 3326211) (lf 1107967979624251406) (lf 3326211) (lf 3326211))) (node (node (lf 34637770711055) (lf 8043483061248158040088) (lf 108862791794726) (lf 34637770711055)) (node (lf 114912455614601) (lf 9150666041026793046100) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621361843598065704) (lf 15570575464) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3506477) (lf 16509747214) (lf 3506477) (lf 3506477)))) (node (node (node (lf 82209907356971112272592904) (lf 3178857) (lf 16375513108) (lf 82209907356971112272592904)) (node (lf 65424633258007) (lf 7379454321087469649950) (lf 135253218738246) (lf 65424633258007)) (node (lf 133055538446547) (lf 108856349040654) (lf 133055538446547) (lf 133055538446547)) (node (lf 9298276040563618513108) (lf 8781541966586139164680) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 85837127663781805736280076) (lf 702645107102547992) (lf 9224480004834669281302) (lf 85837127663781805736280076)) (node (lf 1126004373065261234) (lf 9150512894450206359592) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973401625) (lf 90168610816026) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 1107983372787269644) (lf 2072701) (lf 2072701))) (node (node (lf 22542605918217) (lf 1144046255204073507) (lf 7305712384087305895972) (lf 22542605918217)) (node (lf 2105521) (lf 8043681238323460374586) (lf 2105521) (lf 2105521)) (node (lf 14967070927) (lf 17248436274) (lf 14967070927) (lf 14967070927)) (node (lf 3440913) (lf 945846087204503566) (lf 3440913) (lf 3440913))) (node (node (lf 3288719377) (lf 9371765728147973521432) (lf 9224480013630762303526) (lf 3288719377)) (node (lf 6107553869) (lf 10805583886) (lf 6107553869) (lf 6107553869)) (node (lf 9150666052578913616040) (lf 1157559260625666158) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3359031) (lf 1098960780235292692) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1243039680132481045) (lf 3178869) (lf 7748371183765775745046) (lf 1243039680132481045)) (node (lf 100617327796375) (lf 7527091324072197799966) (lf 9224444009022999085138) (lf 100617327796375)) (node (lf 121510330785989) (lf 137449758998542) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204444672215) (lf 97859890429964) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 86441664369572614550798358) (lf 819741997224189982) (lf 1098969576328445978) (lf 86441664369572614550798358)) (node (lf 12685058221) (lf 9150404811357684154414) (lf 12685058221) (lf 12685058221)) (node (lf 16711884953) (lf 2105370) (lf 16711884953) (lf 16711884953)) (node (lf 69826975227999) (lf 1098993765584617484) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 97318121824393) (lf 9371648630159615164432) (lf 9076689887159191650340) (lf 97318121824393)) (node (lf 125358554284229) (lf 8855365006862502707272) (lf 125358554284229) (lf 125358554284229)) (node (lf 1827033) (lf 1071964470836232225) (lf 1827033) (lf 1827033)) (node (lf 3490073) (lf 1044932977064558606) (lf 3490073) (lf 3490073))) (node (node (lf 16174686377) (lf 8043492070646436053020) (lf 9076743938051301589042) (lf 16174686377)) (node (lf 13960323268) (lf 1157532865501102088) (lf 13960323268) (lf 13960323268)) (node (lf 140203773255855) (lf 801715503818194952) (lf 140203773255855) (lf 140203773255855)) (node (lf 3178821) (lf 1044925280483049492) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1188972293469110281) (lf 3293515) (lf 11945787412) (lf 1188972293469110281)) (node (lf 33538661834789) (lf 8043591149838238384156) (lf 9076689904751377694788) (lf 33538661834789)) (node (lf 7583965263) (lf 91270269943820) (lf 7583965263) (lf 7583965263)) (node (lf 16443662515) (lf 82472499068936) (lf 16443662515) (lf 16443662515))) (node (node (lf 117659959279767) (lf 3309947) (lf 9002812831175090257942) (lf 117659959279767)) (node (lf 8120639529) (lf 9371873817837565493278) (lf 9224471046013926146158) (lf 8120639529)) (node (lf 65427317907527) (lf 127554154201108) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445854497302812360888) (lf 90162369609740) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 29140078370853) (lf 981880382318559267) (lf 945864778902454298) (lf 29140078370853)) (node (lf 17114325179) (lf 8855355988668131672116) (lf 17114325179) (lf 17114325179)) (node (lf 8389369947) (lf 1157560355171254308) (lf 8389369947) (lf 8389369947)) (node (lf 2105593) (lf 134148203380750) (lf 2105593) (lf 2105593))) (node (node (lf 1532077) (lf 9371864802941729341456) (lf 9224471005331995918372) (lf 1532077)) (node (lf 48933166964745) (lf 9150548944137946316878) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241445) (lf 1044950573076250706) (lf 15638241445) (lf 15638241445)) (node (lf 3260711) (lf 1126008766681628686) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1206988891270283277) (lf 3408225) (lf 1126008766681628692) (lf 1206988891270283277)) (node (lf 1098981675520925874) (lf 8043708243428550230044) (lf 9224471022924181962820) (lf 1098981675520925874)) (node (lf 16174948497) (lf 17247141902) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028083) (lf 7748434226463977652232) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 50029859676187) (lf 756683904920084496) (lf 9002956946363166375958) (lf 50029859676187)) (node (lf 67624193450011) (lf 8043618178033072422952) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804116164759) (lf 1157522970835828758) (lf 135804116164759) (lf 135804116164759)) (node (lf 13946306041455445884986) (lf 945847186716147724) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1324083581899038754) (lf 981897974504865827) (lf 16509747226) (lf 1324083581899038754)) (node (lf 1564857) (lf 9371900852629469298742) (lf 1564857) (lf 1564857)) (node (lf 16980353181) (lf 1157559255793827878) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 97859890528270) (lf 3482023) (lf 3482023))) (node (node (lf 11142328850567662002190) (lf 6641539518842936737816) (lf 9076743931454231822374) (lf 11142328850567662002190)) (node (lf 128107132035269) (lf 9298140915524447191126) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899593) (lf 1157560359734657128) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440943) (lf 1126030756914511886) (lf 3440943) (lf 3440943)))) (node (node (node (lf 114910844559497) (lf 3211631) (lf 1108019656671526932) (lf 114910844559497)) (node (lf 93696104730989123407855638) (lf 7527046288075924013086) (lf 9224444002425929318470) (lf 93696104730989123407855638)) (node (lf 51132995625029) (lf 127554154201102) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298262528114529304756) (lf 127552476479496) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 120958896832669) (lf 774704900767768604) (lf 945846087204503578) (lf 120958896832669)) (node (lf 4094124061) (lf 9371927866530652176424) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 141299189956634) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672658288700) (lf 13153894412) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 31338833174537) (lf 6862873421732043227152) (lf 9076599815166644076580) (lf 31338833174537)) (node (lf 46734412161093) (lf 9298086856935755857978) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587351) (lf 1157562555134066738) (lf 17114587351) (lf 17114587351)) (node (lf 3178773) (lf 1107975676205760526) (lf 3178773) (lf 3178773))) (node (node (lf 7583703085) (lf 8043744270026546003992) (lf 107764085456946) (lf 7583703085)) (node (lf 1486246157188972620) (lf 74769005379592) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 1957999) (lf 1126034055449444385) (lf 1957999) (lf 1957999)) (node (lf 3506487) (lf 97859890528276) (lf 3506487) (lf 3506487)))) (node (node (node (lf 47830836387863) (lf 3162487) (lf 9002749780780306956310) (lf 47830836387863)) (node (lf 135802505322663) (lf 7527109338470707314718) (lf 130857453863016) (lf 135802505322663)) (node (lf 134705007206597) (lf 10804740116) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310192311) (lf 135247849177100) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 999903581619609750) (lf 963857187447529502) (lf 891810587452260378) (lf 999903581619609750)) (node (lf 16980091053) (lf 7600959373956556062766) (lf 16980091053) (lf 16980091053)) (node (lf 6376087579) (lf 135250735710234) (lf 6376087579) (lf 6376087579)) (node (lf 140204578889967) (lf 1099005860212703244) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 128104447402121) (lf 6862900443329807499280) (lf 8781596025174830497828) (lf 128104447402121)) (node (lf 1468220762757857351) (lf 9150539933640156676168) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810649) (lf 1157560357318737988) (lf 1810649) (lf 1810649)) (node (lf 3244315) (lf 1107983372787269646) (lf 3244315) (lf 3244315))) (node (node (lf 32439284441139) (lf 9371657643955939688476) (lf 9003056040948131495986) (lf 32439284441139)) (node (lf 1695823) (lf 1044923633363648520) (lf 1695823) (lf 1695823)) (node (lf 1144046262788145326) (lf 1125974681820708872) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3342661) (lf 1107975676205760532) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 110511187435657) (lf 3162451) (lf 891820483057057812) (lf 110511187435657)) (node (lf 64324987297813) (lf 7379535384781250838556) (lf 8781596042767016542276) (lf 64324987297813)) (node (lf 7583965257) (lf 141301337702412) (lf 7583965257) (lf 7583965257)) (node (lf 16846315731) (lf 6125057697579801018376) (lf 16846315731) (lf 16846315731))) (node (node (lf 48929945329673) (lf 3473789) (lf 7748515298953851863062) (lf 48929945329673)) (node (lf 12416639129) (lf 9150566932148176764958) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038939215151126) (lf 134148203487252) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 213004) (lf 2056315) (lf 2056315))) (node (node (lf 99517413531813) (lf 981884780365135907) (lf 1126008766681628698) (lf 99517413531813)) (node (lf 12819226783) (lf 8043744285419708792884) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 1157522971909570598) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 747680004065902606) (lf 3195139) (lf 3195139))) (node (node (lf 11068316686594672459788) (lf 9372080975723843518480) (lf 97867675353126) (lf 11068316686594672459788)) (node (lf 57729259970569) (lf 9150566958536455831630) (lf 57729259970569) (lf 57729259970569)) (node (lf 1099005867796758692) (lf 1157555960211685458) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3408169) (lf 1126015363751493646) (lf 3408169) (lf 3408169)))) (node (node (node (lf 43432789811215) (lf 3514795) (lf 1108000964973576212) (lf 43432789811215)) (node (lf 1499191) (lf 9150566931048665137180) (lf 9002956972751445442630) (lf 1499191)) (node (lf 185823237144659) (lf 141298250317838) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104933028053) (lf 9002812823478508863496) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1270064574955225115) (lf 837748699420712976) (lf 9076843001849941131286) (lf 1270064574955225115)) (node (lf 11585104751533025091610) (lf 9371846801737359360040) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8191327264458147414166) (lf 1157552657650221078) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067032763) (lf 1125991174495322124) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 100067236446375) (lf 1117009263874179107) (lf 7231871364596804927524) (lf 100067236446375)) (node (lf 1548473) (lf 9150566945342316298294) (lf 1548473) (lf 1548473)) (node (lf 8523604059) (lf 882803388063301665) (lf 8523604059) (lf 8523604059)) (node (lf 3211529) (lf 127550328356878) (lf 3211529) (lf 3211529))) (node (node (lf 131403519221927) (lf 8043492068447412797464) (lf 9003056034351061729318) (lf 131403519221927)) (node (lf 128107132035209) (lf 9372062999808240975958) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803241) (lf 15972966510) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195187) (lf 738672804676943892) (lf 3195187) (lf 3195187)))) (node (node (node (lf 936845490254913672) (lf 3342703) (lf 801723200399687702) (lf 936845490254913672)) (node (lf 101717107957911) (lf 8043564129339985739806) (lf 127557442535506) (lf 101717107957911)) (node (lf 46734814781461) (lf 2105358) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827109511223) (lf 130851011411976) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 17044242358287) (lf 981870486713819164) (lf 1098968476816801818) (lf 17044242358287)) (node (lf 8389107765) (lf 9372080988917983051816) (lf 8389107765) (lf 8389107765)) (node (lf 14564384969) (lf 108862456250394) (lf 14564384969) (lf 14564384969)) (node (lf 139105067245757) (lf 1044943972181000204) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 89462576903014139050622984) (lf 5829873768000938803216) (lf 107763145932836) (lf 89462576903014139050622984)) (node (lf 178126521466949) (lf 9298122885732774887482) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587295) (lf 945863684692525124) (lf 17114587295) (lf 17114587295)) (node (lf 3211543) (lf 891803990382395406) (lf 3211543) (lf 3211543))) (node (node (lf 11879702701) (lf 6420178592157042720796) (lf 9224254840246463135794) (lf 11879702701)) (node (lf 181426532859982) (lf 141296371138568) (lf 181426532859982) (lf 181426532859982)) (node (lf 69826572574767) (lf 74768132964360) (lf 69826572574767) (lf 69826572574767)) (node (lf 3350935) (lf 213012) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1252047977422454807) (lf 3309943) (lf 7748380190965030502422) (lf 1252047977422454807)) (node (lf 9076653869361651925142) (lf 8043618172535514284062) (lf 9003083092232709718120) (lf 9076653869361651925142)) (node (lf 1098997070630109380) (lf 141298384551956) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1144050661371592886) (lf 107756703088652) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 270367) (lf 1134993975837745182) (lf 1071954575231434778) (lf 270367)) (node (lf 4228341807) (lf 9150512897748741242926) (lf 4228341807) (lf 4228341807)) (node (lf 67626072694811) (lf 747687708901818404) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445881521099734106334) (lf 16375513100) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 128105521160357) (lf 9297870661063897497616) (lf 127554355527716) (lf 128105521160357)) (node (lf 179226167328839) (lf 9372081006510169096264) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777873) (lf 1044943976006484038) (lf 1777873) (lf 1777873)) (node (lf 3391773) (lf 1044942872669356046) (lf 3391773) (lf 3391773))) (node (node (lf 102816619602099) (lf 8043537106642709839900) (lf 134152364916786) (lf 102816619602099)) (node (lf 61028197523471) (lf 1071945231127920648) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577380161132323012656) (lf 801715503818244104) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3260743) (lf 891803990382395412) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 109961364504713) (lf 3293523) (lf 1107993268392067092) (lf 109961364504713)) (node (lf 101716973740197) (lf 8043618171436002656284) (lf 127556503011396) (lf 101716973740197)) (node (lf 14027448521) (lf 1318924) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867093) (lf 9224110701968642834440) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 101715094462601) (lf 3383707) (lf 9076680872263355498518) (lf 101715094462601)) (node (lf 16711622837) (lf 7379508369780556333096) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415303) (lf 141303753916436) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732002907) (lf 891802890870751244) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 98967590600869) (lf 1135009369000722467) (lf 1108000964973576218) (lf 98967590600869)) (node (lf 516153) (lf 9371846809433940754486) (lf 516153) (lf 516153)) (node (lf 14832853197) (lf 1157533967026012198) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 1044917583901540366) (lf 3260675) (lf 3260675))) (node (node (lf 12684992677) (lf 6862891440528599253016) (lf 8560172046994641551398) (lf 12684992677)) (node (lf 119310502125765) (lf 9298239990318203011150) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129453998121) (lf 1108000967859552338) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522857) (lf 1108013059601661966) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1216014783430656015) (lf 3228003) (lf 1099005860212703252) (lf 1216014783430656015)) (node (lf 34638307680295) (lf 9372080982320913285148) (lf 9003056051943247773766) (lf 34638307680295)) (node (lf 1089990970954121427) (lf 97867339808782) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104664461525) (lf 9076680864566774104072) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 33537051025429) (lf 981863889644052496) (lf 135249997512726) (lf 33537051025429)) (node (lf 12819325107) (lf 9298077839840896450600) (lf 12819325107) (lf 12819325107)) (node (lf 9076798001593970114710) (lf 1157560354231730198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144052860663513274) (lf 1044932977064558604) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 12215238823) (lf 1080983764853276707) (lf 8781397866791225835556) (lf 12215238823)) (node (lf 1515697) (lf 9298239977124063477814) (lf 1515697) (lf 1515697)) (node (lf 8523604047) (lf 1044932980890206258) (lf 8523604047) (lf 8523604047)) (node (lf 3195149) (lf 747687700647411726) (lf 3195149) (lf 3195149))) (node (node (lf 131404458746023) (lf 7895963151853741735960) (lf 135251071254566) (lf 131404458746023)) (node (lf 8560226109437932765320) (lf 9372063002007264231514) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621449384) (lf 16510099574) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3375413) (lf 891795194289242132) (lf 3375413) (lf 3375413)))) (node (node (node (lf 46732801155093) (lf 3457393) (lf 6125057705276382412822) (lf 46732801155093)) (node (lf 135802102669463) (lf 7822230222052832739358) (lf 134154512400466) (lf 135802102669463)) (node (lf 64327135043605) (lf 141303619682318) (lf 64327135043605) (lf 64327135043605)) (node (lf 1684415537923153974) (lf 9076870015751124008968) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 52228882915343) (lf 1144000075715076124) (lf 891803990382395418) (lf 52228882915343)) (node (lf 12685107381) (lf 9371864818334892130348) (lf 12685107381) (lf 12685107381)) (node (lf 16711885013) (lf 127550328414234) (lf 16711885013) (lf 16711885013)) (node (lf 1153060609204125884) (lf 1107994367903711244) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 97318121824421) (lf 6862891436130552741904) (lf 7748524313849688014884) (lf 97318121824421)) (node (lf 125908377247941) (lf 9298140900131284402234) (lf 125908377247941) (lf 125908377247941)) (node (lf 1056857) (lf 13153894433) (lf 1056857) (lf 1056857)) (node (lf 3326231) (lf 1071947978161569806) (lf 3326231) (lf 3326231))) (node (node (lf 11879686313) (lf 7526983236581629083676) (lf 8560235103986494619698) (lf 11879686313)) (node (lf 5167947789) (lf 747686057956655112) (lf 5167947789) (lf 5167947789)) (node (lf 13503584176538449985582) (lf 9126903816) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3473729) (lf 801730896981164052) (lf 3473729) (lf 3473729)))) (node (node (node (lf 118208171548823) (lf 3449251) (lf 9002758787979561713686) (lf 118208171548823)) (node (lf 1515577) (lf 9371783745845017919518) (lf 9224480049914646020200) (lf 1515577)) (node (lf 48934106587207) (lf 107762944606228) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077753) (lf 134148203380748) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319071) (lf 981877083783626787) (lf 891820483057057818) (lf 1319071)) (node (lf 4228309023) (lf 9371927869829187059758) (lf 4228309023) (lf 4228309023)) (node (lf 1126021967399051474) (lf 1157533966891794468) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445881518900173848766) (lf 1126035154961088524) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 6789194545579406164104) (lf 7527055287578597376016) (lf 130852890460196) (lf 6789194545579406164104)) (node (lf 13826064583) (lf 9298239989218691383372) (lf 13826064583) (lf 13826064583)) (node (lf 1712289) (lf 17248600134) (lf 1712289) (lf 1712289)) (node (lf 3178789) (lf 1107993268392067086) (lf 3178789) (lf 3178789))) (node (node (lf 102266796671155) (lf 6862972507520915324956) (lf 9076870038840868192306) (lf 102266796671155)) (node (lf 1071978771065200838) (lf 10804641804) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 132507192074417) (lf 9126969352) (lf 132507192074417) (lf 132507192074417)) (node (lf 3424585) (lf 1071947978161569812) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 40133852274697) (lf 3195211) (lf 891810587452260372) (lf 40133852274697)) (node (lf 1482805) (lf 7527082315773431414812) (lf 108864805060676) (lf 1482805)) (node (lf 130856783569094) (lf 10804740108) (lf 130856783569094) (lf 130856783569094)) (node (lf 16577896691) (lf 6124994647185017716744) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870386419859607) (lf 3219847) (lf 8560090973405255712790) (lf 963870386419859607)) (node (lf 3825639449) (lf 8043708244528061857822) (lf 137455329034356) (lf 3825639449)) (node (lf 65426781003847) (lf 115454224113684) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955257345633878072) (lf 10066509836) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 319523) (lf 1144008871808172067) (lf 1098986069003108378) (lf 319523)) (node (lf 12819325111) (lf 9371765743541136310324) (lf 12819325111) (lf 12819325111)) (node (lf 137453853434066) (lf 17248321572) (lf 137453853434066) (lf 137453853434066)) (node (lf 1056881) (lf 108856348934158) (lf 1056881) (lf 1056881))) (node (node (lf 8560118009301034107016) (lf 9371765723749927010320) (lf 9076870031144286797860) (lf 8560118009301034107016)) (node (lf 40136939708425) (lf 9150539936938691559502) (lf 40136939708425) (lf 40136939708425)) (node (lf 1982692) (lf 1107994370789785670) (lf 1982692) (lf 1982692)) (node (lf 3162407) (lf 1071965570347876366) (lf 3162407) (lf 3162407)))) (node (node (node (lf 42333143965709) (lf 3539287) (lf 1071965570347876372) (lf 42333143965709)) (node (lf 134702591025317) (lf 8043681221830785957916) (lf 137452107808836) (lf 134702591025317)) (node (lf 14027432081) (lf 135250735710220) (lf 14027432081) (lf 14027432081)) (node (lf 1675407239156768820) (lf 9224119709167897591816) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 7969822190145161576584) (lf 684626310546522128) (lf 9224263832052555104278) (lf 7969822190145161576584)) (node (lf 33539064487963) (lf 7600878305864728363048) (lf 33539064487963) (lf 33539064487963)) (node (lf 122609976631447) (lf 1157515274254319638) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827243499579) (lf 1125990074983677964) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1368103) (lf 1080976068271767587) (lf 1126027458379579418) (lf 1368103)) (node (lf 466977) (lf 9150512902146787754038) (lf 466977) (lf 466977)) (node (lf 14832803997) (lf 17248337958) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 1125982378402168846) (lf 3350935) (lf 3350935))) (node (node (lf 61026049777679) (lf 8855139800492854706200) (lf 115459861659686) (lf 61026049777679)) (node (lf 128107668906183) (lf 9372062998708729348180) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803301) (lf 17248878696) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522861) (lf 16778215438) (lf 3522861) (lf 3522861)))) (node (node (node (lf 82209907429036952849072140) (lf 3211625) (lf 16509747220) (lf 82209907429036952849072140)) (node (lf 65424633159703) (lf 7895963155152276619294) (lf 137452242026566) (lf 65424633159703)) (node (lf 1744981) (lf 108862456250382) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513076) (lf 8560235080896750436360) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 85837127663781805736230924) (lf 711652306357305368) (lf 747687700647411738) (lf 85837127663781805736230924)) (node (lf 1548349) (lf 9150539916047970631720) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 91270269943834) (lf 5973385289) (lf 5973385289)) (node (lf 68727732084829) (lf 1125997771565187084) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 57727112241189) (lf 1144052852273938467) (lf 7748434241857140441124) (lf 57727112241189)) (node (lf 2105505) (lf 8043699252721969889338) (lf 2105505) (lf 2105505)) (node (lf 17114587355) (lf 1157555958064201778) (lf 17114587355) (lf 17114587355)) (node (lf 3457297) (lf 11006148622) (lf 3457297) (lf 3457297))) (node (node (lf 7583703087) (lf 8043618169236979400728) (lf 7305793456577180106802) (lf 7583703087)) (node (lf 7181295693) (lf 10805583892) (lf 7181295693) (lf 7181295693)) (node (lf 8255299691) (lf 1157560360137310318) (lf 8255299691) (lf 8255299691)) (node (lf 3408183) (lf 1107967979624251412) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1243039680132513813) (lf 3277173) (lf 8560027923010472411158) (lf 1243039680132513813)) (node (lf 135801968418983) (lf 7896026205547059920926) (lf 9076897078030818508882) (lf 135801968418983)) (node (lf 134705007206611) (lf 141304022384654) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672183) (lf 108856348885004) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86441664369572614550765582) (lf 837756396002107422) (lf 1107976775717404698) (lf 86441664369572614550765582)) (node (lf 12685058205) (lf 8043618181331607306286) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 141303216979994) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186634616894) (lf 1126015363751493644) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 128104984289447) (lf 6198817656675055681552) (lf 9224263839749136498724) (lf 128104984289447)) (node (lf 125358554316997) (lf 9150512912042392404040) (lf 125358554316997) (lf 125358554316997)) (node (lf 1827025) (lf 1157555959272161348) (lf 1827025) (lf 1827025)) (node (lf 3522841) (lf 11945787406) (lf 3522841) (lf 3522841))) (node (node (lf 16174686353) (lf 8855148809891132719132) (lf 9224317890641246437426) (lf 16174686353)) (node (lf 14765654221) (lf 891801246032773128) (lf 14765654221) (lf 14765654221)) (node (lf 139654084813006) (lf 882780298318823432) (lf 139654084813006) (lf 139654084813006)) (node (lf 3195205) (lf 11006148628) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1188989886728896521) (lf 3342667) (lf 1071954575231434772) (lf 1188989886728896521)) (node (lf 29140480991253) (lf 6863008536317934354460) (lf 9224263857341322543172) (lf 29140480991253)) (node (lf 5436465169) (lf 97867339808780) (lf 5436465169) (lf 5436465169)) (node (lf 16846348531) (lf 9076473698983914684424) (lf 16846348531) (lf 16846348531))) (node (node (lf 1253401) (lf 3342715) (lf 9076599807470062682134) (lf 1253401)) (node (lf 8120639513) (lf 8043735266125826129950) (lf 9224480053213180903534) (lf 8120639513)) (node (lf 52232641372183) (lf 141302814277652) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445854497302812229816) (lf 91262015455244) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1315075283132653602) (lf 1080959575597105187) (lf 13288128538) (lf 1315075283132653602)) (node (lf 12819292335) (lf 9371864822732938641460) (lf 12819292335) (lf 12819292335)) (node (lf 6241869853) (lf 1125990074983677985) (lf 6241869853) (lf 6241869853)) (node (lf 2105585) (lf 135247849226254) (lf 2105585) (lf 2105585))) (node (node (lf 1532079) (lf 8043708236831480463376) (lf 9224480012531250675748) (lf 1532079)) (node (lf 57729259986953) (lf 9298122896727891165262) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 1157552661676752978) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 1044950569250865166) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1207006483456327693) (lf 3440993) (lf 14093533204) (lf 1207006483456327693)) (node (lf 1098979476296319140) (lf 8043735265026314502172) (lf 9224480030123436720196) (lf 1098979476296319140)) (node (lf 1728595) (lf 88520752545806) (lf 1728595) (lf 1728595)) (node (lf 136905641320629) (lf 8560090965708674318344) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 50031738724379) (lf 774698303698001936) (lf 9224317875248083648534) (lf 50031738724379)) (node (lf 67623924949019) (lf 7527172394363048755240) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804653068487) (lf 882794047717539862) (lf 135804653068487) (lf 135804653068487)) (node (lf 13946297033705294348346) (lf 1044926379994693644) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1324087979945549858) (lf 1080977167783411747) (lf 16778215450) (lf 1324087979945549858)) (node (lf 1564849) (lf 8043744286519220420662) (lf 1564849) (lf 1564849)) (node (lf 1826911) (lf 1157560355305472038) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 107756703137806) (lf 3514795) (lf 3514795))) (node (node (lf 91277957943850287122137102) (lf 6862900447727854010392) (lf 9224317884044176670758) (lf 91277957943850287122137102)) (node (lf 114912455598217) (lf 9371927891819419615318) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899561) (lf 1157562558757945448) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457327) (lf 1108019656671526926) (lf 3457327) (lf 3457327)))) (node (node (node (lf 96767761850504) (lf 3244399) (lf 1126034055449444372) (lf 96767761850504)) (node (lf 93696104730989123407757334) (lf 8043555122140730982430) (lf 9076897071433748742214) (lf 93696104730989123407757334)) (node (lf 64327672045651) (lf 141302814277646) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298276040562678857908) (lf 8781695088973470040072) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120958896832669) (lf 837755296490479644) (lf 1044925280483049498) (lf 120958896832669)) (node (lf 8389107771) (lf 9298239969427482083368) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 107756703195162) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025499227422780) (lf 1071964470836232204) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 57728185999399) (lf 7822104113566684741648) (lf 9224173767756588924964) (lf 57728185999399)) (node (lf 1459212463857270853) (lf 9371873833230728282170) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038111) (lf 891820489163980868) (lf 14967038111) (lf 14967038111)) (node (lf 3277077) (lf 1125990074983677966) (lf 3277077) (lf 3277077))) (node (node (lf 3288670225) (lf 9372080980121890029592) (lf 8781532982476628590642) (lf 3288670225)) (node (lf 181425459019852) (lf 88519812939784) (lf 181425459019852) (lf 181425459019852)) (node (lf 69826572574827) (lf 1157562559563251828) (lf 69826572574827) (lf 69826572574827)) (node (lf 3391803) (lf 107756703137812) (lf 3391803) (lf 3391803)))) (node (node (node (lf 47832447000599) (lf 3211639) (lf 9076536757075279380502) (lf 47832447000599)) (node (lf 135801968320663) (lf 7600896314765679738910) (lf 134155988795496) (lf 135801968320663)) (node (lf 9003002018649834406084) (lf 90170758299668) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050661371822294) (lf 90162369560588) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 122058542678175) (lf 981871586225446942) (lf 945853783786012698) (lf 122058542678175)) (node (lf 16980091037) (lf 7896134300734210031662) (lf 16980091037) (lf 16980091037)) (node (lf 67626341195803) (lf 141303753916442) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578889919) (lf 1108013059601661964) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 97318121808009) (lf 7526983229984559317008) (lf 9002956954059747770404) (lf 97318121808009)) (node (lf 1468220762757857351) (lf 9298239987019668127816) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810641) (lf 1126007669787672644) (lf 1810641) (lf 1810641)) (node (lf 3277083) (lf 1125997771565187086) (lf 3277083) (lf 3277083))) (node (node (lf 1378131176279400482) (lf 6641584557038233780252) (lf 9076843017243103920178) (lf 1378131176279400482)) (node (lf 7449731143) (lf 1157552656710696968) (lf 7449731143) (lf 7449731143)) (node (lf 139654017433774) (lf 675614712372822024) (lf 139654017433774) (lf 139654017433774)) (node (lf 3162439) (lf 1125990074983677972) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 110512261177481) (lf 3195219) (lf 1044942872669356052) (lf 110512261177481)) (node (lf 93089501971846011145191444) (lf 7600896313666168111132) (lf 9002956971651933814852) (lf 93089501971846011145191444)) (node (lf 5436416017) (lf 127554154201100) (lf 5436416017) (lf 5436416017)) (node (lf 16846315699) (lf 7748371176069194350600) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054252200188107210772) (lf 3506557) (lf 107762206408726) (lf 84628054252200188107210772)) (node (lf 16711622839) (lf 9298140884738121613342) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215052822) (lf 134151224066068) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827377979499) (lf 135247849275404) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 125905692598437) (lf 1144014369366392867) (lf 1044950569250865178) (lf 125905692598437)) (node (lf 17114325167) (lf 9372080995515052818484) (lf 17114325167) (lf 17114325167)) (node (lf 6241755165) (lf 882796790993436705) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 801723200399654926) (lf 3219847) (lf 3219847))) (node (node (lf 1351112876781576228) (lf 5829873772398985314328) (lf 9002812839971183280166) (lf 1351112876781576228)) (node (lf 99135754527527676485877768) (lf 9298140911126400680014) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 1098993765584617505) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 15570108430) (lf 3424553) (lf 3424553)))) (node (node (node (lf 43433863553039) (lf 3539297) (lf 1126015363751493652) (lf 43433863553039)) (node (lf 31339772796967) (lf 9298140883638609985564) (lf 9224317901636362715206) (lf 31339772796967)) (node (lf 185823505580115) (lf 91270269943822) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028021) (lf 9076599799773481287688) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1270064576834273307) (lf 918813493921341456) (lf 9224416954439885979670) (lf 1270064576834273307)) (node (lf 12685107379) (lf 7600977385056530694184) (lf 12685107379) (lf 12685107379)) (node (lf 9076798002144061571222) (lf 10805755926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204578857147) (lf 882803388063301644) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 100067236446375) (lf 981902372551442467) (lf 7305658340891777351716) (lf 100067236446375)) (node (lf 1548465) (lf 9298140897932261146678) (lf 1548465) (lf 1548465)) (node (lf 6376087583) (lf 882803392157089842) (lf 6376087583) (lf 6376087583)) (node (lf 3293449) (lf 213006) (lf 3293449) (lf 3293449))) (node (node (lf 12819226791) (lf 6641584554839210524696) (lf 9224416963235979001894) (lf 12819226791)) (node (lf 128107668906121) (lf 9372081014206750490710) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789159081) (lf 17248927854) (lf 132506789159081) (lf 132506789159081)) (node (lf 3277107) (lf 747680004065902612) (lf 3277107) (lf 3277107)))) (node (node (node (lf 936845490254913672) (lf 3375473) (lf 882787994900316182) (lf 936845490254913672)) (node (lf 135802102669491) (lf 6715425577628246376478) (lf 8781695129655400267858) (lf 135802102669491)) (node (lf 64327135158293) (lf 130849265950734) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440148023) (lf 134149546344456) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 34636696870935) (lf 1080949679992365084) (lf 1107975676205760538) (lf 34636696870935)) (node (lf 4094009373) (lf 7527055302971760164908) (lf 4094009373) (lf 4094009373)) (node (lf 16711885015) (lf 141300532297754) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606975676) (lf 13288128524) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 89464347826477860678582308) (lf 6198808649475800924176) (lf 9002893903664964468772) (lf 89464347826477860678582308)) (node (lf 117111747322053) (lf 9371909862027747311674) (lf 117111747322053) (lf 117111747322053)) (node (lf 778329) (lf 1157540566109143108) (lf 778329) (lf 778329)) (node (lf 3227927) (lf 945847186716147726) (lf 3227927) (lf 3227927))) (node (node (lf 11879702697) (lf 6641539521041959993372) (lf 108863597101106) (lf 11879702697)) (node (lf 1679437) (lf 725162012505718792) (lf 1679437) (lf 1679437)) (node (lf 62129856700463) (lf 801715503818178568) (lf 62129856700463) (lf 62129856700463)) (node (lf 3375425) (lf 134148203429908) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1252047979033067543) (lf 3342711) (lf 8560036930209727168534) (lf 1252047979033067543)) (node (lf 9076626847213796245654) (lf 8855274911780210950174) (lf 9076870068527682142312) (lf 9076626847213796245654)) (node (lf 1098999269653364932) (lf 97867339808788) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1144050111280234678) (lf 108856348934156) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 270365) (lf 1144001175226703902) (lf 1098976173398310938) (lf 270365)) (node (lf 4228341791) (lf 9298086850338686091310) (lf 4228341791) (lf 4228341791)) (node (lf 8255135771) (lf 801730904430362660) (lf 8255135771) (lf 8255135771)) (node (lf 9445881521099734106302) (lf 16509747212) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 128104447385737) (lf 6715371526736136437776) (lf 9003056033251550101540) (lf 128104447385737)) (node (lf 118211393167559) (lf 8043735291414593568844) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105561) (lf 1157552660871446598) (lf 2105561) (lf 2105561)) (node (lf 3490077) (lf 13153894414) (lf 3490077) (lf 3490077))) (node (node (lf 133602945179827) (lf 8043555121041219354652) (lf 135251876560946) (lf 133602945179827)) (node (lf 100949364644900102929432590) (lf 1157559253780561928) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991730552880) (lf 882780298318872584) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3293511) (lf 945847186716147732) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 109962438246537) (lf 3342675) (lf 1126007667169984532) (lf 109962438246537)) (node (lf 134702591025331) (lf 8855274910680699322396) (lf 9224416979728653418564) (lf 134702591025331)) (node (lf 16174948559) (lf 1056780) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867061) (lf 7231871349203642138632) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 119307280507017) (lf 3408255) (lf 8560181045397803286550) (lf 119307280507017)) (node (lf 12416524441) (lf 7822230227550390878248) (lf 12416524441) (lf 12416524441)) (node (lf 119311441649815) (lf 137449758998548) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732002875) (lf 945846087204503564) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1026919682631073957) (lf 1144016568389681187) (lf 1126015363751493658) (lf 1026919682631073957)) (node (lf 516145) (lf 9371864823832450269238) (lf 516145) (lf 516145)) (node (lf 16980353243) (lf 945847192018108454) (lf 16980353243) (lf 16980353243)) (node (lf 3285391) (lf 10066509838) (lf 3285391) (lf 3285391))) (node (node (lf 103365905588388) (lf 7379400274593406222360) (lf 107763280150566) (lf 103365905588388)) (node (lf 128106595147973) (lf 9372062995410194464846) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 1157560358258262098) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375405) (lf 1126027458379579406) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1216014783430770703) (lf 3260771) (lf 1108013059601661972) (lf 1216014783430770703)) (node (lf 65425170161715) (lf 6641584558137745408030) (lf 9076843028238220197958) (lf 65425170161715)) (node (lf 119861130461395) (lf 141299189956622) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104664461493) (lf 9224254817156718952456) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 51129237069845) (lf 1080943082922598416) (lf 137449020801046) (lf 51129237069845)) (node (lf 138001528610995) (lf 9371864816135868874792) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973401685) (lf 1125988427595989014) (lf 5973401685) (lf 5973401685)) (node (lf 1144052860663316666) (lf 11945787404) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1384489) (lf 1117012562409111587) (lf 9076545771971115532324) (lf 1384489)) (node (lf 1515681) (lf 9372026953419035902006) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 1157552659529269298) (lf 6375989279) (lf 6375989279)) (node (lf 3244301) (lf 801730896981164046) (lf 3244301) (lf 3244301))) (node (node (lf 1071961176731410598) (lf 6715425574329711493144) (lf 137450094542886) (lf 1071961176731410598)) (node (lf 8560262138234951729288) (lf 9372081016405773746266) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992018976014504) (lf 17248993398) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3391797) (lf 945838390622994452) (lf 3391797) (lf 3391797)))) (node (node (node (lf 46732801187861) (lf 3482023) (lf 6567779563046216957974) (lf 46732801187861)) (node (lf 105015642841255) (lf 7896017198347805163550) (lf 135254024044626) (lf 105015642841255)) (node (lf 102762974726248130400518164) (lf 135250735710222) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1684412239320891446) (lf 9224443968341068857352) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 52231030431771) (lf 774706000279396382) (lf 945847186716147738) (lf 52231030431771)) (node (lf 12685107373) (lf 9298140892434703007788) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 127554154201114) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 1126008766681628684) (lf 2089087) (lf 2089087))) (node (node (lf 101716168335525) (lf 7379400270195359711248) (lf 108862657576996) (lf 101716168335525)) (node (lf 1026937276964864197) (lf 9371927876426256826426) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 729121) (lf 13154656324) (lf 729121) (lf 729121)) (node (lf 3408153) (lf 1125991174495322126) (lf 3408153) (lf 3408153))) (node (node (lf 11879686289) (lf 7600770212876601507868) (lf 115460666966066) (lf 11879686289)) (node (lf 6241755149) (lf 747672313591545864) (lf 6241755149) (lf 6241755149)) (node (lf 140203907735759) (lf 1125974681820692488) (lf 140203907735759) (lf 140203907735759)) (node (lf 3506497) (lf 882795691481792532) (lf 3506497) (lf 3506497)))) (node (node (node (lf 118209782161559) (lf 3473785) (lf 9076545764274534137878) (lf 118209782161559)) (node (lf 3825655849) (lf 8043681222930297585694) (lf 134156391448686) (lf 3825655849)) (node (lf 48934106587159) (lf 141300398063636) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445950943320) (lf 137447140917260) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1319069) (lf 1144006672784883747) (lf 945863679390810138) (lf 1319069)) (node (lf 8523341879) (lf 9372062977818008420398) (lf 8523341879) (lf 8523341879)) (node (lf 122060556427474) (lf 945846092506480676) (lf 122060556427474) (lf 122060556427474)) (node (lf 2105473) (lf 82464848642062) (lf 2105473) (lf 2105473))) (node (node (lf 8560118009301034123428) (lf 8043564121643404345360) (lf 134151425392676) (lf 8560118009301034123428)) (node (lf 14362935495) (lf 9372026965513663807564) (lf 14362935495) (lf 14362935495)) (node (lf 9445732885817342951584) (lf 1071965570347876385) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3195173) (lf 1126007667169984526) (lf 3195173) (lf 3195173))) (node (node (lf 1089973376620331187) (lf 7527055294175667142684) (lf 9224443991430813040690) (lf 1089973376620331187)) (node (lf 122059751022790) (lf 17247092748) (lf 122059751022790) (lf 122059751022790)) (node (lf 1153054011731804336) (lf 1071931485487005704) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 3457353) (lf 1098969576328445972) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p35507 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8129c5cd8b07de372296ec5910c1a4b7240dc4390e3b000440d88510e394e263c38733910a1cca3c8d30d02611c7e3c8871f06e54e1e2558380a70b085408953838e1215442bf53818a42033a9bfc30b01dd4df60ee811502f94dbe211936ea6f70ccc2b480eea6f303fc06653778ac21b9c44d882aa6eb4db427f53738c12161a9b7c35707754da62a2936f26d1181638784290c094dc63878604a6df146c28e83668fb31f641945369883a4da42bf536d887e110430a8502a6ab4d54194536b8c0e19c29b4c39d07fd40061209000a6cf184c10153658c1e19ba9b1c731106d4d860998270a6bf1cac43d535d8ac21dd4449882ca6b7224c3d0483381fe14ac067482191262082397c72f106615829acc56507fd4d5e3d1885f11294d563eb889b913a226a9a9c76b0eab221c3aa535189e645ca3dfc8930f7d1db6438876ca69f162c1b2534d857e097c9a5c61704094d262dc86929817302c60483488f8321f43e053478c1e161a9a2c2e503ba0d229a1c59307c1028608080a081d303f40744c7598e631d41a453418a521b7299fc0fd020226aa99ec6170b0d4cee07e830b01d11d063a08887100d2cc65988788a673202440c5337905222323f9c4850fe51e2e01f878b090b21c43a1447f890a11fc2b053358dda19da375c7010a7a1baa999c7010dd54cc638185190652031c3ec932f91261dd2996c7070bee0ca442e885f0fb921664498858a65720644388888a65316442c353278c26161a408c89d10214c96986812c977f20ec2c1475990a21d625cec70f0e161c245d085d517392d862bd8347068a014a354c70b0e122d8434f86a50d522efa97ec61125f92d863858709264a2d7c34e8b60a64b1a8c34b8b5c8e2f1c2c384931f0e2d4c8e41487f6a5f71c643b652f587da4b6a393c7270f21372e3c88ccd86ea1c7e39387f88e2f049c38587090ae215a438b860f0d764bf427f47178e2e049c387870b0e1215c42b4834706820ccc1398dcb0b0a179c2f486bb0d7a0fb40d084e7054a03bc38f92f5199a30fc27f9321195a4bbe06a80b9007e1dac686c8870e811c7e1998dcb024e0d041398d4b0ad20ccc1a380ef0e2e1c2c38485850d7a0a9435d84e70e1e17a40d085e7020e4bec97793211b3e1c7c68653218af615a41ff930b8956023297dc10725f604c26e5cd450e2e1c3c38587091b961afc15285e9034236fc97ac10704864bd459552ed820e1c3c38685bb0b7a0e0c09f8371025a1fdc414878e8f6f1edc38fc71f258b1c740004dcb8ae215a427f8d678c2a161a6a4c5710ad213fa59ec48716770dd421c8b358fe22cc64438816901321c440447178e161c2496286bf0d761614304860f0c2a185c38b481d86aa1c8e3f287130e231c4400047179b260a9438b881d0e461ee46df8d451657041c97647178e2e2cac6a482431b952cae595824319de13cc9854b2b8e1a1c246a58b3b0872195c32c8bbc8e2f0a945958333024e0d041398107166a2cc421c843516761c5c2798cea967713cc66647178e1e1c2c0f987b50e2e21bc330865f0c3a4b942e78b3c966b1c343858d4b1b9633bc2798b35262e2cda59cc47316592cc63848b311676194c59c84f319c92cc62bd856908052cae0938333068209cc083870d1a8e36546e28dc7048607cc3da87b90e2e1c8c437881d16562cc423d84871b060dfc1cf92ad1b5219ec59a4b319b2a371c387870d0e1615dc2b4865f086a19ec30e8da9166216ec1cf84b2965736546e2870d0e1215dc2b8846f1ace114c21a8b2b0ca62cb23c2c7270f094c7e30b82c30d794c769648814a577000495d8112a6371da43a6c8850e994b162b88569258a13fa98cc0bb016d2c962ec85d516494b5608392d4a62f187c30e81f1262b4c1c21b53139052207241fc83f0b054c462c18437107f20fc987c85110352cee387870d0e122d0459d85d3164d4c362c18789110e20ea985c43708ae3272686c70d0e161edc40d81f1086e081c22386491b964ba42298d0d0b2635b2984c43903e64c1e40e88290f714b560d38130a58b139c09381070e161c2430a86bd054a0b0c97e8d4525aa4b14977930325c94bbe12192eea60b051c09752d5a5aa4c0e2e48db6a5ab4b541ea93011b8e0fbc6c45301820e090c972c58325ca07ca97fc3ed07014bf6386870906820ccc3378671095a09c297dc7890e2e1ed40f952f9831a049297bc0bb00cd4bd609892f3a5421ed2978c18d02414bbe1208cbca5db090c0f952eb907e160a3bec8850ef94ba610881f08e77221439d52e7a5462022972c83f25c721443db471990e21c6257fc65915fd4b8632c92df8cae2e7a96ec70d0e16089432352dba5a60f5296cc82910191c6e1e988090e364b5e38c8000a5ab041c969d2ab10114b461ea92cf86ea4b369578806a5972014964c8850fc94b1e3868709095219ba962c57b0ad212ac961c40307014b0609892b5a56a1e2295fc58310821c86391872100014af600092bb8efa221438852b986ea4ade3f892b58e2e1c5638a8000a567160c1ba92b190764abe44387f0a55b339c2798d94a5571c6c41ec83d0b054aa65cc85d517254a9e337826909694a962558444a54721c441e52a1910e1e2294fc70f0e1206e42f4529d87de0f5294dc10702614a6608481eea52f10540e8859d0bed4a56099817ea52715ec2bb83770771) (ReplayFast.packedGroup 6 0xfbc6d44add85b6031a568c2890d0d245e56e89171aa20e3c6ad4ab58e1e1c2455a859915a12ad63878709156a2dc29c8d2bd10554b9e3b0887d105d1cb63968746a57b22743bc477581361dd406352b18f6a21be443886e99f304140848cf883df0424386870b0e12181c33786710c8e11ec11a8207086a4c1c0f74d0b997235141a0833304ea36fc12284c899d71c343848341066609c41398607096219ba56ec917072a2b725f4c105257a044259ccd451b7e0d041998b3895a3167c5684b838b22048a55ac59b15692dfe0048bee96c712d43374b3f8e1a1c2c3848bc30cae2eda587c70b0e1215ec1a383450676015c0cf899515c200a46104add870e35da56cc3b306c52afe1aa939f02212636387870d02da16f2394c7290e120cec1a2819f15ba2d844c647318e621d2a515c60d0b0d26364c68ad9272628aa1b6c36d13934ac42c148598c2e08b23d0c70d0e1615dc2b886470c92182c238479590b21e82394c10b0e1a1c245c1870b170a1c3c5bf85770ae20d1c1a0833b0e5216642cd8b63157e2c744c68b3f01f61e5408a8b0f05aa03445158be90152272402c8c9297d30a2400180191392134402c809b16f3086c3df875e8f2b1c243868b830e1e2dfc394859916c6166c55f8b1d131a15c41a3833b0f292cfe384870d17061c3c5bf87290b322d8c2cd8abf163a26343858b850ae20d1c19d861f161e04543cacadd15b21e5258ec57b068e0d1400b80568e531c242b8834706761ca459f879581a228aa394c7951b4e1c243868b830e162e14387857b0aee15c41a3834506822afc2e187290c3a2de423c83b300ae02a44c689c9000a2fca448c2430e2e374a394cda70e1e1c343848b83157e0a342e1810b0e511e566d3870902161c345c1870f0ae20d1c19d861b01a228ac59f8abf0b860a34394c7090e162e1419d8571068e034451582db0a3215dc1a08be9131a1ca40018b1c8e531c3c3848b7f03a21c2c5c286ff02b61e5439488910da12fa6387870916fe07443868b830dfe15ec1a3834500ae000c00a815b13921e64268872d17cb21fc3434b3f8e122cfc5878da70af60d1c1a2811502ee2b7402b8ad913192d062c6870f0e1a058c2de4b3f9b4e1634386870917061c2c5c2870f06820ccc103861f1b764b743238d450c0e16f46df81631673349c1398b338486132241cc8390b052cb62c192e707a12c760028b1c8eeb1dd4449875e963f1cb442e4b1d81522722583c3450676067a56cc0251841284e387870d0b7a00642dd49878e1e1c346d58d0b02ee170a48bcbe917ca0e145f7472b8d0e0e6443f864f90be1ffa324c64f0b0a19222e2c7fd10fa216a264c70f0e1a1c2437f85770ae22cfc5a084c9163a10542668599122e284c2e28ad9039a17e442d872b0ffa261c58f8398938b042c11945c58e12284c3878b3f0e1a2d042648b1d0b321c2c5a183410676271430f8b071b4e08cc387870d023604542e24b1f869611e24e2ca131b75261e3848b1f138a132458e8003000e4e844c34b1f942633ac58f8a130e121c345a0870b16860d0419d861f160e2ce4116861927492c7e50989170e121c3c59f870d1682132458e85990e162d0c2bb8571068e0d0419d8da71b76187c5838479046602a42c58aab82ee0482509ca130b121c3438784c90b75284e384870f167e1c345a084c9163a16646d349178e121c3c59f870d1682132458e85990e162d0c596861d122e0d949a7858f1b55245e3848b2d09922c742bd8571275a0d346b147e588aa324a389c58f06cd13263848713163e1324001857b068e0d1402b8a13130d1c4e3848713155613240018577068e0d049d147138992000c384857b0aee15c41a3834106761c4c2cb83c306ae2cb49c88c928e274e6c6dd83d71b4e16c49d883830e12245c386870b0aee15a43278645040e181c305860d1b7e364c6a281ef0f661c4c3f283511ac60e7c6be84b3090e2cca9d8cda70b624e6c6dd85770ae20d5c23893af8c16161a9cdc7090e1a2d043858b430aee15c430d861d165a0d5c23c53918152271402d939089932fcc384870f167e1c345a084c90b362aac00b898727362c7c509c7091842009c509539b8e121c3c59f870d168213242cd8aab002e261c2bd857107d60d5c1ac8c2127362b640128a13a726284a9cdc7090e1e2cfc3868b410b362aac38583450676067c9cd81150c9d4eae08a819e89931c243868b410e1e2cfc3858b430dfe2fcc6d383b327564ebc42d872b10f64ecc9d88b2d0c3a132434353b18e121c345a08bf32766369c1d583b31ac635f41c184472762130c9dcc373276f0d4c9dad2c90fdd4ece146828f155600644e253b197e6369c1d987090e1e2cfc9d593af10b61cac43d870d16821bfc2bb85710d0e186c23c53af8e121c3c59f86ff0af615c42fc8413275b0fac58f53ab83a2074c5558017130d4ea60e984190bf12ce6384870d16821c2c5a185770ae2186c30e8b38a74f224c44853a5831a08129d1d3a1130e001405489c4a74315ec1a3834500ad4e7e3c187eb90521faa9cec4e708f611129cdc70b0e122d0c3868b41165a187467553998e621d9a64ecc9d0cf6323a9cbc0af0d4233ca9cac5830fca221441c53938ae20d1c19d80d0a72303445094ceb99d63094384857106760d1c0678a13017632629c7c33b06661c5c162538d8b0a)) (q (ReplayFast.packedGroup 6 0x8cc4ca8b1703a60a243b385cd0bee16ec42e858b10be216c5f247678af615a41a283330ef1116e22d80690e161c243868bc316ea13344c8841500061c3c37f80f9051e02643b28767106a1f8c44088030d0e0e641a587ff0b8605dc42dc0570e161c243868bc30aee15c41a0833b046611e458b862117511ffe38587090e1a2f0c37f828f16ea1334001845b00d203e404c8991082a1d9c3f18837068e15a419987ff0ac2216c0778a9a90b7313c06e8ce08fff2644385870916ea1054001870d1786133403480f9051e02643b387e310060e641a586ff0eca20d4440868700ae15dc2b884590ff5116e385870916ea000c02b83470ad20ccc0788a9b26ba273c3ff8dab189e116c65a47ff8e121c2c9ae89cf16ea000c387870d0b8605dc42d870b0e121c345e1828f00ae264437f85770ae20d0419d8233162e1ffc3958c99069601743fd485b8e121c2c9ae89cf0ad20ccc1a380f115362dd40018057130e329c22d8c348fff1c2c384856906660d1c0788a9b042a31ac616845b81c603d438587090e1a2f0c26689910b32105402b86ff0aee15c42b4828f00da2edc25d86510d0a21ec43f888110fa217c41a882f0ffe1d942b083990136116c1a587fb88f22ea23bcc405037e1c2c3848ba113222c042eb870b0e122e843878b010bda00dc62c448390c211fe41a8748819b074c20c804680af11fc2cb8ceb0c361c2c384870d17861c3c37f83470ae20cec02b848301a228f43bc89cf051e1344343887b10fa1d140668b1d0b79033607b800313221c2c38483450676265400d81d3083205dc066804a8ef311fc02b8ceb142519fe25d8bb6819b00940cf8ae080af15ec2bb848300ae1e841dd40578e161c241a384830af615c41a2833b019a0d5c5c280d100ae28f44ca8413804e3082066c70b0e121bfc30d847f0b2e0d1c1a085770152273c3868bc3082601a49e3857106762ea402d80cd1479104e3d084830e161c243868bc30c360d1c1a085770152273c147847f0b2e1bfc268868710f621f442d8ceb13221c3c2bd856906660eec59f84b50cfe18343228357170a104c3408a3b168609e42de81331aa22c02340c70d0e1219ba33fc5770ad212d438687090cfe181c337467f8e161c241a083332735120e386847f19d61c3c2dd447f868e15c419d80cd08fe15ec2bb93cf0e121c2c51e870d178626445ba8599153111fe384870b147a03dc30d870d1786264437f83470aee0d041a58b3f08fe2dd420a8599099a323c6c7868100061cac1cc831d064a0a0c146828f0ff620043fe8b4315aa273c44e883510fa004c052877911021d144ca806900fe01ec33f804b176e2a6c05d848301c91a064c8870b0e121c345e18599068e15ec2bb8345068202a45f789cf000e015c4ca447f8e121c2c51e857b0aee11fc3d083c088ff1c2c384870d178611fc248c28d051e2b5400c89ce88ff0e840018b3f0c361c2c384870d1786264437f85770ad21a044e784d108fe166c56a8017132a074c20c93d10d0619442598bb709222e141ab8ba900b6322c9e68c84892303dc28b802700961d2c3a387e310be20dc3b18561092202629e8c9910832074c38587090e1a2f0c26880f710f6220443e88350e8a1d94025809b004e016c5c28357175111fe38587090e1a2f0c34089cf09a20e840018b3f01ee186c4c886ff0aee15a46478d8f0d0e016c43d8881175221f441a8357105e1d945c280990826145c034847f096a2eda340c3a100062cfc07b8ceb0c361c2c384870d1786264437f80150032265456a81d30832166c6c78d77279a36b4340860710f6191443e83570e8a2e14013804aa79b1c2c38485770ad2194424384b3176d1cae20a8599099a1caa9cdc275279933ae2c7870b0e120d1c2b8833b19d64e6c0688ae1170a30840158a3ca79f1e841dc53cd94762d0a9e5c607278b16242c34b7f96fe2dd256ec51915ba4f1436853c9895602129d9c3a106c52cfe2c793b294771c2c3848b3f14762eda9e3c0f9051e134404b93930d0d4f1644b8777906a1dda9cbc70f0e1a16f253ec6070b0d28ee0378cbc9473163c2c34a25947628e451280b113d928ee51d8a7d015a2d7a675c345067616440cf4a999832338405d8c8e940b0d5c1f549f98c164a923d0c7a10af60d141a380530ae20cec067870907ce1ca45028c2113f22592502cce5184202ec64947a1868a0cec3d08a05033d28ee05780ab1531281696e8ceb26d62ce23d0c5690af6062c9d28403031a15c419d8347019e04f41c08139046a11ec3d0858f2766161c27f86090c1a281451d8ce71b92351c9568d9502122bf615793089477264438485d719ca370c27b8b988f432c1c08b81150f4128163848a050e161c245808afd272e2baa4fcc027005227e24c8c70f0e1215c41a3833b1322034451d53c3874200729e0c43b08e126462bd857107ce1ca4610870f0e1215ec1a38345004e26429dfc59306cd4ef62c983649323014c4c84c9d993a32629ddc70d0e12099c30986708f33217c3cc477581f21dd29b5c70d0e124daa9d9c70d0e1611a430586448ec321f43b053b18fb60ca29d6c58b0b754e9638787090bd14e8e07c809b00964e863b0887d0e891f1644e87c4a6bb0d1c1a08577014903169ae80c4a73715ec2b883e2a72722046d4c8350ec935460e385f896ff16745bf4b719aee) (q (ReplayFast.packedGroup 6 0x1c243fd4adf8e1e1c3457a8af30b322bb256dc5690aee12ec38787091b92374c6c5938b1982124c56ccb910baa2e2a3fdc7fb15b219543298ae295b31c2438687fb0992195c57d4ad5900e1774426c88710992b465d6869b175d210e4218582959f11ec1ba4a9b97822b3c2cf8b6e9533349c6df82431a892a2638584c916321a6458d4a538d4e1a8400b4a3d94262e6434d8b96947736dc1f78d7c94271c2c3848b4b169e1a645a649cf95b61a6c56f49958bb2175c4c8498b99ce13dc6e4497d92fa262c01c896e930f041c992497f922e25cc01c897e922f00d401b8a5490f71c3c3848a8d15121754529485d89ee339242dc70b0d4e1a645ce8b4d031e2bda429c70f0e161c245c98b971732175434d8af1031e2d2a3a1caed16d217545b2471981aa00fc00087190e8518f607b805b0516026a318c6310c7a161a401c1df00a520062e485db07a24b6442947ff8a8e1bf23fdcae515fe2be21dfc42d03ce01521dec3bd0aea0efa3cec2ef0db51de620d83fe8847108c28e857e8bef1c1c2fb47678856014a36cc6410a4a1b623b2c70b053a18dc347474b8c2611123a4c2db0d9d1d1e2c58ad88e3f01fc14a83568dff158c2b383e68d0313542a5841d0afd19fe2b0939101cd124607d80270a2e031a22dc211042a401a209c00125f602ca1f5c28f09a21584973809686af136405240c38c1e1af202fc71f025d015e1f38360802f1c2c384870d178626441a28341002e017c0618057051a313c2cc859b16ea2b541d08186851b1c3c38680e3873e4eb202bc0570186317402f885a8187017c00b80c3051a0eac1cf80e2851b030c02f801700ae1c2c384870d178626442bb8571068a0d0419d8233051a2c5c2cd8ad5030e05fc1d080190cfe11e44e7805d1751056e07780828187017c38587090e1a2f0c4c88b750b32030c0ad828d80ae36ac681870b0e120d0419d877882b72644385870916ea10543868bc3099a005c1b48599072e200441a888100be015c38786ff06820cec2dd858b0466216c5688b1681871c2c3848b75068e15ec1a2800300aa265402180c281c3184434040d1851a056a02fc70b0e120d1c2bd834510f6005c02b870b0e121c345e18991068e15dc2b8833b01c2034451e83eb07420eac23c8357175236ac64c8c2500be166c0128b1715aa045457043eb8e161c2419d8571068e03840688a3d132201043868bc316ea007c2cc817715310d5e38587090e1a2f0c02b85770ae211e45d4835706820cec22b87fb0c42355c6ad8b170cf608b46b68619258d0d5e64c8c7f193a114c64581d18c224b1a061c7090e160d1c1a085770152273c02b870d1786264400380c317ee1fec5ea40e18e121c2c1a383410aee02a44e78057132215c419d80d101c228f402d805917522c5c23c8593184200940138ae1170a04541ab8ad5272e2dfa00bc70b0e120d1c2bd85770ae20d141a0833b002e01544ca80a901a2273c51e80e100b612445d481d126de104c5c241d18e121c2c2bd8345068e005c02a89950e1a2f0c4c88b750b3207446278bef008630620e8c1d10b261c3c38685ba83a31c24385857b002e1c3c38685770776038c5ba89170b1a16ea071c57b0e161c242b883eb161e2e12070cc0317aa010c61640c389a210640e980fb0b32001c02583990e961f8c40140178e161c243868bc31322000c22d85990b362dd456a81d10032005c4e7899501f20a3c26884190eca012c9d187490e961d1c41a87e310be1f7c41b876301321c2c384856906660d1c03480f115361bfc2b8833b17fe034407080e3147a0ca406185608ecb1c2438589910e1a2f0c22d859916ea166c56a8017132a00644e781d100060d1c2b8833b0f3a05843b385cd0eca034451e802500b22b8408a8b168ecb264420c870b0e121c345e189cf09a20a3c07c86ff01361d9441a88610be91e764c887090e161c345e1845b0b322dd42cd8ad50032273c2cb8345068205fc248867f80ae1c2c384870d17860d0419d8c9d193208cc63893bb162e084463c449180ae1c2c38483470ae20d0419d80d1046628f402c8b1688b71c2c384870d1786116c248845b03a219fc1d987ff0e121c2c5b0899501f6000c4c388350e92012c51d88630fc61e7442e885f10fe1c345e186ff14262b5400c8177139e134442d86869477264437f85f894271c2c384857b0ae20d1419d815b02160fac0cf8b8500522b824c3c7090e162d844ca845b0cfe1ffc0e880030e1a2f0c4c886ff0f3621842fb85cd0ece049c0b68ad5051a05623ffc70b0e1226441a3857b068a261a33fc45b03a2264438587090dfe0d1c2bd8345189e35dc3ff867f0bee261e20c887b80a6265233fc45b00ae36ac0e880030e161c243868bc306820cec42e886310be1f8c3ce867f139e006456a828d02b6042c3bccc8f0466085458b467f8ec621fc5e48d770e161c243868bc30dfe15dc2b4828f09a21a1404c8651092601a433f41d193221c2c38481d103a62b5400b899488b7000c02b870b0e121c345e189910dfe2dd420a84cd08b6273c3bc8dab189e35dc64787fb0732200441a88610ffe17dc94b81d315aa004c4ca47ff8e161c242bd85690b9a0fd42028ba08ff7015c38587090aee15c41a5845d0ff51de6384870b08b6273c3868bc316ea13344c8841500ae1c3c37f83410676170c0b681770026) (ReplayFast.packedGroup 6 0x28f62b885690d2a13f42bb84b3170a28f2354c6a50aee15a42598c251a8e371c5e181091b2a1a5438687090ae215a427e8ad109e20a945d58af3175d1a9635286a9159715dc2b484b3184a0d1c2bd83fd15962b84132937b01192b2e2b885690d2a13f451ec3ef16991aa62bb85690966033c1a283411a4a34bc5c286e10d522b2c33d817f25ba34b2352c5770ad212cc61286a51b8d1aa634a870d0e161c242b8856917662ed434c850117551a9661286950ae215a427e813196ea3162067c6a9147a1a9408380cf0d521c5c38685850e1219c411a866f08f630946e48131110e20ec6128b571b911a963548127184a0d0419986a504e61c5c448cdd3112213246e4870f0e1a15ec2b483fd164a4e2c5cd48898e2e2c72352c8890d522f246128dc9020e4e2c2e486a5019e2f242b485850ae22656281844491131aa43c4cbc9184a2c72098c1070fe21e241ba899502611fde950929a8f23171c37088888d5335f434a80cf0b0a049c0838c250e1a1c2435486710cde08d423d879125fa4e3c5098d951a8e262c57e8ce68f2315dc06785850e1a1c24354866f0ad219c413484b508f608d461285cb0af60ff434a81070ae2140c2218be50fee2ea462c89950f211aa634a85710ad22b94281938f0d512b962bd8c250ad20ff434a80cf0b0a15c42818ae5088611145f2847b0fee2ea41f78c588fef1614093810706ea1fc43fb88871052201c3c78b17156204fc5f7812f16e308d41004ae5824e15c434a85690a062cdc57283ef16ab30945e18b5495cb15dc2b484b30af630941fe86950e161c245d08b99172e2f0c5d68697172528f638b8d8a819f2b942bd8c250ad20ff40678127147a4bf42b88b710186368c27e8dc90b9236bc67984f327162e4e387870d0e122e645ca8b930b3617544c340c38e161c240614b71947a4e3a572cd7d147a033c09392fd15ca2d9e5448a138ae215a434a84fd0af630941fe83ef0ff7284c52987fa95cb033c51e812725fa30946ca84f10ae215a434a84fd0af60ff454487fb17523162544c69506760ccc1624a3da64e033a3fdc70b0e1228f2354c12706660d041398a991511033e5b880cf0b0e182c0938c250e2e2b94199834104e615ec2b483fd0d5235346e98daf1b9e4e2c121867b164e2e42354c5710e2e15a42818c25024e4e3c1998107068a1aa42c1883b110e1fc40df8c25024e0ccc1a08273271e15c438b85690a062a245db857b07fa2b9457687fb17522d9a5dbcd470486371a5b8c0cf160318642c347fb8ae21c5c2b485030af60ff46778c631752069c27b8af0819f1fec5808127066630941a28717019e2b92580c587184a1c3438485710ad22f24306850116e22f243fd8c25024e0d1419980cf837e15a42b885010aee12cc6128709068e15ec19d840526f62c740678b0115a22f0c24386e1144a336a3fdd38f0b0e309438687090ae215a45e4860d0a021fec5b8cd831b1235dc6c58cd71ae63614370867b09ea2ef23fdcbc90b0e07ec3068c25024e0d1419981bf0ad215c4280857709663094386857b07fa2c7459b8b010ff62edc5b8899516de371433d8baa984b1c3c384857b0ad20ffc2f34c1995ee07ca601d2af0f692d3e9768585169d2ffe95b8370969f1c3438486710cde08d423d8b4e97ef124c1ba4bef868a0d0408c817e97cb15ec2bb835b07712f5630992a70ce12f263858709263d2c9e3868709164e4b7c2644b278ca619645934b9b97922d3a5b3c70d0e124b841ba4b658cf6197a558c70f15622d9c2cf859b16c92d9e387870d173616745b34bc98ca62c9a5c8c3750cbe1fd4439c85110e5044e0828112911721444454b8f89fe1aea5a4c70f0e1a1c2c3848b4917162e445c68b8f1582166c34d8dae95f72bec5c84bc396de371a5dbc5690ae214042bb84b30e1e1c3438481a1176e2dfc59b8b9517262e6432985d51b8d2ede56c8ba11b912ac6387870d15612dfe6c58b7f1ba52e165c28d2e912322446a64bad9aee36b42438d8e97530fcc1f88d82974315c42b4850116992e760548084970b34742438d2094cf166c6d34985930a00cc5334b7f890e368a5bac5690af610146e48d8316de2dce1f88b4c96df360c2438d9496c304240f94abf820a2afa5abc5c90b052cde27884f719b52b36386870913222ef42cd8acc95db2bb46334a899512294c38584c915121a6c59b4b559a523654956810710352d3e6e5929a969b1c2c3848b8f17221a645c44ad18e161c245688a5316ae1a645aa4b439b2a122465d4b3389e62e22590c23304012c0638787091b8e367c1f784f116012c769c58dd31b4633cc58dc4f316792c5e6708b0f8b9613dc1ea4b01a5522bc2568c70b0e122b445a948898d624aac4444af982124b9257bcccd0f752b96199834104e6360c6c58d891a3a2b9469c4ae195c22be46c44ae195ee2b8257fc5d517352b66387870915b22bba57dcb210caa2e3257ccd73091632c257bc487092632ca57ac26501192bce32a930895371c3c386870b15352b866cf848919792ad6386870913222ad4570859d16e52bb6199834104e6316461d8c63187e2b963708b3295971c343848991176a166c5654ae3a5ca352a562c65525c91a9623d92b28d3f1a7c3528016907f20fc21c4ac3a61a04ba558cac3158a16645584ae18e1a1c2455a8ad28bbb1b842ee47fb8e1a)))) (q (q (ReplayFast.packedGroup 6 0x33e0678c491ae604c43c48d390212362c61280c30e1a1c2c2bd85710ad20ff427e84f117521fec5ca8b97054a4c5c9e58d848263033c34e405f820e017a067c0cf02621e240618b4119f2309438687090d4a09bc33a847b101a372443dc3ef2571203638680c30e1e033c38481310d4a09bc33885850b760e0c5a0867508f64dac2b8856909fa15ec61284050f1233e42e5880d07de0db2406c33b068208ac6a38d9518b2371468484f107e2084458946a58ae215a427e857b184a033c202878901861c3c38687090aee0d0419984b50cde19d42c285bb0b7a0e0c9b086a51b92368c66083ef09122b62352c70d0e1215dc2b484b50cea15ec20287890d4a0fbc56c87fb06e20a943f888870f6a07cc69d848919591a9662c8b4316e504c606780c3184a04c46e48d3318ce0fbc3524131984a0ccc067878901860cec50981308d4b069c5a741f3821208d40f941318b9634a46ca810709e204c423d883e8263041c387870d0e1219bc33a8585046a16f409f8ac2819f033c35280c3168233e4612813107de20345bf92b8901b309409883ef0ae215a427e857b080a1dae19d83330d530b143fd46a5819e30940988acb15b504c62b8856909fa15dc25981311b8d033e6128333068a06fc2b4857b080a15dc25980cf1b922dfc1f78ad8819f033c5aa46a3912234ca067c5690af630941fe8a3d0b8e041c2c18841105220342e38b372539030e61280c31b061a8c35287090e1618542e48bc91a721af41528109019e347497282350d511a9661280c31b161a8c0678d1d0e1a1c2462486a52776184469c8671046a04246c185c710f51a960618c490ad215ec61284051b06362c3518d890dc22ea46bb870d0e1215ec2bb8b9f131619ec1dc8b3f1b091a8e06780c31a3a1c3438485770ad21dac351860f0d4a19c2351c76b018631242b4857b184a10143518d390aee3624259883b8212360c3858709175217245448583046a21049728829054a203435f84e707a91dae0618c49184a35cc3518d390212360c6c585c70b062104414880d1b06171c5d484f107a91a766128d831b1631242b4857b080a3624370869c8d4b09bc5b146a3818630946c180cf1a3a15ec2b48bc92776362c6c486e1080a312434ecd8b1ae61c242b8856909fa2ea42788b9881871a74352870d0e12184433784ad08f6309438586a301861aec15284e70ed60fbc56f476b9976339c62c8ba901aa0dd405c87f1110e1daa351c69d0d4a18443518a530e1a1c2441d866e94a71a9434e86a30c221c343848671046a30946e48d4718b204242e5887b97524b949698a5307a91a8e34e86a50e1a1c24308866f095a033c61283470af615a41a28333277634a46558405037e30ec07883f510f60354664469d8d4a033c386870b0e1215dc2b487890d3a183c06186bb0ce219bc15284e7046a11ec25a826f1a2a348408493088d3b1a943c4869d0d4620ee23d8dc30b8e0fbc5798d448d471a9441d869d184a1c24386867504de15a42bd84050f1215c427e83ef0d460a943fd8da3198212245938ad88d3b20ec61286a50f1237246ca8c590d3a11ec5d4869f89e22cea34ecd471b2a04246e4870d0e1219d411a826f0d3a2d0c529869f107d20ee61286a50f12033c19d83331a52284c69946a3846a1a8c6d18d4d198204242448c188d4708d42e38af90e161c2469d8cad09122cec1ba87f1110e20ec2c189390d3224ea34ecdc91a8e36545a1810926124b94351869d002d1e2638687090aee15a45ea46a58d4a033c612870b0e1215ec2b483fd15fa2c743c48a6707de370c30a85870d761af427382a515ca2b0423d84e715bf17249684ac18ae215a4544823526da2f9456f8ac11a7d2b7e544870f0e1a2ac44c5813315b22b7c3298afe95cb352c08485c925b5299e58e878907de299c6a58d9f19de04242e484f325b5299e352857b184a15a41fe80cf15fa2c743c483ef15ca1c24385857109fe1afc152857709662a2411a8a67090e34ec560c1090b924b92533c70f0e1a2e3456c8b8b0266299c5604ae18ad215c427f857709660d04199827515c22a245c48d9f09e633ba572c5770ad212cc387870d1ba636bc5bf8a89171a2b645c5859b02662b0256dc57b0ad20ff49c58b248f13033c3528afd0af630942b483fd0aee2f246e9878927161864572820504ca12ec6608adb09262bbc593c13316911e263528788964b15a42b884ff0aee12cc6d18b7f166633ca58ecc251b6d2c5e6128dc716de365462c8ba9255a2cea57ec57b184a15a41fe870b0e1215dc1a083331a5234bc69985c907de2f241398d1502122a2425986150d762bee27392da95132c9c386870915f5262e386870913222e7c2cc8b688d4b262c34a8c250af615c42b483fd0d4a0fbc28187fa8d4b1a945444af382124aca562c6b1266e20324cac5c715f91a9606786a5131615ec612856907fa2b1434a85770ae218644ca4ac58e1a1c242bd85771a4a34bc37083ef13222e7c33d85991a5a2da459f83b893172bcc6128d470212371c34a870d0e1215c42b4833b0666172c28182c519ce262c1578b5f158a2d6a57ecb4d06ea139c5684af38d4a186461280cf1a521a542bb85710ad22656572820504ca12ec4ca4ae58c3215dc2b885690a06111425d82650d53063c09e46a58d521a945b34a13858a284a568d2cd07a9) (ReplayFast.packedGroup 6 0x4d3a5cbc3a106c92e561cd837c97270e7c1be4b8d828a043a5c5c41b06c52e261f78374970b091c94d4b7f8ef60ca25bac85f10e92dce30b8b6296df0e7c1bf49c993920dca5b4c3d7088e0d9a5b3c4d70d1d2d8e2c5858696bf084494c4b578706111c1b24b55870a0dca5a7c8670dd12d361c78372969308d45a1c13f02752cfe0b0811c967719ec3144b3590be160a599cb3508692ca60488b2780ee1d649624b258e422c8e3dc929896430ae41014b1d8c121b0c36086f30daa0d2258bc05d08692c4e109929895ff16140924afd8b26049257dc15f04e91bc637885e695f306d40ae813895e7010c0184aef87e24ae2576c38306e52b961c3837295c7121c245906295bb107c56e486590ca0df2570c45308ae3f7a56fd15708aa3faa56ec1e526e12b6e0a9810e95b304fc0874acb88f64bfa560c4f306fa0dfc1f6847b15130f5499c883a94cf071c9d84a5ba6261e0a529c457042628f621a93072531284e30486d30d8117c60d085f10bd5211e22a8846932b010c96b873f0061263630b82650409262e1e8889da5960d42449c13f1123068409c48898c1228e2443cbbf110b21bc32f487da77e467a438c4530869219e39788a290cb0fb41e8485fa62610d2428c3d107060f5c1b1484f8e2a4abc1b94847886a211698e835490831824994483b89e610e241bc3f106e920d658f87fa9063198421c86df09ce1b0a097c105025d0fae07c83ea905f03dc56e482d81ee4cc2414c109262d177634a85dc8e571c14395463d899618f23a4c7030e91204e14c93448fc71c349a446878e0a1a1a342c7050d09031e07b80c68dcf1c0437346e98e021ba2022c0fb00891a0e38286828d971c0c365410f820a043a088c1050221012e07d804a808f03ec02345f38e0e17ca2fcc7070bf1026e07c809a812f03e404b409981f20262366c7030d991b4638186d08d9f1c0c36745f58e0e17d23e9c7e30fa51e9e3f187a68fab20d4409477b906a1dea000c7d500011eee3ea87ba8ee71f543b9475d8faa1d723a9c7d50ea51ce63ea87388ee320a43b8475b90521d6a3a8c8290ea11cde41487368f5f217c3d747a390be1e8a412c87d10491ff643e87fc8f9321f43e447cf91261f3a415c85110cd1dbe428876e8e9f21443a7473f90e21cfa406c887108d1cd644387349007221443247ff910a21122c1c8410b05158641b85608ff720c42b047f1905e15823efc82d0ac11f76415856086531f7c19447258fba0ca2000c7250001039607a80e4809303ec02447e182124ba20f8c10903e11f6e083812e8257041c095412d820e04b2073c0f501cd1de62a287788faf1c243ff46d98e161b623cec70b0f391ea608188028ecf040c3b3435782020d5a066c0fb01991e5e38393a88f1304149c2476b81fe4e0238fc0fd26fd1bf614c937c8df71c2c9a0405182060142027c103009d0156081805480a7040c02940cb81fe032a064c0ff019103b607e80ec8c071c3c30146018e1e18022ffc70f0bfd02a608080a88147040405140a58202029236ec70b0db91a4e38686928df31c2437e46918e1a1a42347c70d0d1d1a36386868c81d703f407540ef81fa03ba37bc7090df51bd638486f88db71c2437b46d78e121bd2354c70b0db51a9638586d6877f040c1df46a382021c7a34fc3290fb6132643e8796880f0ca42b093630fc110063eb8328868f0ca43f187e082b7041c98240e1890e1a7a061c5832546213a053c4070ace1002045c3470af615a41a0833b06663094061808b014e184407084ad02b62f249e585870b1a03b41fe822b099232c469c8d8519ae33f462480d504222ea452d44c98116056c05386110186161c58e85c9179203842c68cf908f613222eec5710ad20cec19985030d5113261f792b282b7022c053861101864f2c2c3858b0aee15c42b48479019f140c22140a79afa029c5e480c3011618542c3858d19f230946db83ef0b922efc44387f1159e022c30a80c30b0e16242c585770ae21a92053cd7d0186033c5a086a319f20d0419980a704ea2c741f7815b08f613246e1415b8116030c2bb857102b616142c585890d49056e06183470aee15a41a08333131a03bc5ce40a78ad2030c06783470aee0d0419980a7027605b4054815a8993171c95940f18b8e1772053c0c3019e2d043518cf90ad215ec612840501160d1c2bb8333097603c43b583ef1512374c65e85c7132a2bec1a3857706821114264858500de01c44c680a713651dae2b4857b080a371c62c8ba915111a8e04586190ad2033c06185770ae2161c2c585890d46099425d86a588f21102351c0c3011618642c38589019e2d041a0833b1641033e6be8c250af615a41fe80cf15da2ea4351876b0ae2140a264c70b09922ca434c8b228d470ccc1a082730d45033e2b885690a06030c04586190b0e162c2c485770ae2033a34ec89d0f51033e23c844281171c2c38485710ad2033c045860f171d022e067808b184a36245e48d390aee15a4259857b07fa20ec624408b8ad215c427f808a82634abc3bf408b984a04c40678bc9162e0fbc2bd856907fa030c5a08cf90aee12cc387870d0e161c241a383330d7e1aec152858501de2b842de898d011608d40998ad90b921a749728d3a8d3b33e42438ae281170d1c2bb83410152022a098c0cf02621c5c68e4131819e1a54612888915f9)) (q (ReplayFast.packedGroup 6 0x4e3468545cf820a17242c2870d0e1219bc33881d108f608d46c985cf25be370a3f2c45306a5173e6c985850e161c2435d86bd1536139c15293091a890ff61a78d07020a36dc2e485850e1a1c2c38485cf0b16369c975883d25c64c3c3f283fd1b7e19bc0e8847b1b2610e427384f10d76370a1fec8fb07f91f96386870915a62ad40a983a117e5173e1a78d07020a36dc2e4870d0e12173c2c48da70fca36fc975883d25c621cc47d8dc30dc219745698235028e04ec69348fb901217242c2870b0e1215c42b486bb0d7a139c1528bc91a8a13fc6c18cb91aee0f523f2c5890b92161438687090cde074423d8d931756369c6b187e511f52ace9758ab1a5c64a6247dc70f0e1a1c245d28ba7158e174c2ce8b8725262aca2e7c34f1a0e358c0828db70e1e1c342ca8dbb0b860e0c2e488392592173c1a9434f8b2616446b18dbb069e173e22e8c92869f164c2c885770ae211e41a743fd8dc2370a1a7cdb70b2616442c68da707fa0d3c47d8d630e1a1c245d38935158e173c2ce8a3b8fd60d4a47dcdbb1ac6161438687090aee15c42cd867b1b7e19bc0e8847b08de364c22988fb261a2b221a7c5931ac636dc2e4857b0ae24d0c2c88dbb0b1a369c1a7892787ba30821fecda70af615dc2b483fd077228ec558434f8e1e1c3455e8b7b1576249c30e859f272a0d3a55ec70f0e1a1c2c5be8abd0b362e02428c85106a54b2e06a80b926a601e26bec1091792351241fc48b107d2f065398a6300de26ba5ddd2c906a92e3e223835286db194c1b648299052022a54dc6170e161c242b88569171d20a64148dc307062a6c5d84887848a221a5dcc34106660744255827497631c5c6934a9b8cfa0df24c8c1610041031607b82d700560312414d2d107061c3c38585cb10522a6c09f8bb1177613c46c9934913221b849ae8db697631c2c386870f25a220a45e089910d2a15c42b484fd177236fc33d86531b762ec430593410c892ee62b8856909fa0e0c386870903a218446be866f070a4d049658d629053172c96889910d2a1c3c38687090ae215a434c808b1772167c9ae8db70dc236fc0e88d9309fa24f442192eb0f764c3c4148d450c2619bc9b0c47b087120a634c869b0e1a1c2c41481f11b76081c303864697731a54387870d0ae215a42818bb8a5a30e0c2ce92d0a5a74b4c04552d18116172c2bd856925a24d769d2929f03424d564c38d26a69336fc0e8808aa68b051c0964b6d82c204825b5c21502212ace387870d16da2acc2cd8b6a9a93022c0e88d48a68315c42b4843b09f94c5698a81f0a66f1c9c4255331846a081c1004d33827e34ca974c10525d133ce5998374998308d45af465b8cf6196a633ccc119e61c646335325a73e044a98fd32306e14c5e13a813aa61b217c2e7530588f621c297fc88b0d614bf60d3812ca5f7114c21952ed87ba211a974d39506a54b9e9d387de83df191422381eea5cb32f42d252e189e210e296fc4f1107d4b4e2bd856925a3100c1be52cb8af615c402b52c38af615a496145cf8b9e160a414c69b10514b1e08792b38efe4a843ed52ad901a1692955d2b50fb534a610092a11a514aa60b0813897870e14371c37117861fba33ec57b0ad24a7c20145f983a6106416d851901ee225c43086cf0da217d42fc867d0dc60ca2953c5e50df14a8e14b8690864b03ec3fd87f10e5a1d84024832501350146029805103c6008294ec56d0aca137c26c9374a52f146c2814feb83b618027efc31501dd374e00c829f0151373e26d84d306f1372e33d85a09b930fbc1e84dc798064a626e2c08f004136be26c80a89b5b1b349d387d89b57122c21a4da3888e139c2214d9f846a04ea6cac2430fb5363e12387da9b1711ec6c4c4470881318e6ec8ec902a20e3c63187da9b0b0fb42f74d83848a2d826bbc3ed270d35ce17281d5069135b636286269ab71b0c35e851f18e1305660a8c130691336e66d8cd90691355e33d85a49aa3182432086c09a9b114c3154d4b84864a62313c67b0c4d351e2c98ce703ca0d8c21293709a7f114c7ff4b218c2e08845904d3b89be029269cc1e10c0134ce10381229767090c3ed813f176534be439878c97672ecc0914d2d9ec20e1c6f24d29846a1f6a692c48706e5348620f837c9a3b058c09c4d15a6aa1ba2684c2990309340e1f68cfd88f60dea677c225040133ae565883a99cf164c30281e503c20482113c2271705338621387a899af16340bb83ab0b7d333621a8cbd870632ee23d837e996b0f5c1b34cb388f61982653c4ab270e0dfc20e8ca69963111c2214cad85261bcc13a4ca786fe2f541d38bee993b4b5c5de880910c9326630a8443088212645f74c8f87f22e52645c6c10d7a0c4c3eb4c858d861aec17186dc98ff04cc2e14c798a4a31c617486dc98d70a5c34743a387f20e8c1be4851a73e043a13dc3f110a109de13d832d04ed2146428837098c70dcc32b85a498bb1b143124c5983424a6a627c59f0cbd31262238354987f05443ed4c358b160e7c1b1486587062192616c4e708f62f52612c2a10d1d3066321859497df13e427d857e97cb11a42204bd58c2a11125e1d2c906a12ef63918350976f0fc49918374976b05ac12c813a9767081c94c4baf884a18025d6c41f0c012eae2238b3497531b7c3304ba188ae10d25cfc60927892a262798a88973b09145af4b9b8766) (q (ReplayFast.packedGroup 6 0x2dde2c083f30e830f543a0803e968f067c0c84b4183722d04574831101dd2d062a985550bdd2cde35383d484331efc10c42df83ba0b7c1184b0588ba0d4a462c1630b8122a621b8753103d229e08488a7020e344c5828b3917c203fc0818c0f18ee30f44628cca914f22a455a8105020e229c5a08c2f166e2d1a453c33f01fa03fc19c8343066204144538b3918de330c6198c0b01aa02ec46548a98ad6040c07e80ff0afa04040838c73186e331c60680bb1152232c02180d5006a2f7465488d1003a02145a4c37707fd2d1e6518bd71673040c0808b389683303455a8c04966f040c07f8107008622a44638ab518d202ec65048c7998e02ec63948c58176010c45448a7820604044628c6d17b230c460380910086229a462c0ff0202231c5fe8bd1185602ec04888c4918f03f407f80d51196231c5e780bb17a5231e07e810101aa231c59b809118012ad607e810115692ce60b0801a966f040c07e8b1d81aa010c4554b07960e0d52586c2c30a012c1e98e8436960b04240828cf695d718642204ae9837204f256ec5810e292b4e2a780ea959b134c2a5834895931bb43374ac78bd217bc56e81389587185c10141ff844a07fa55ec61704012aee083824125552a7e3348c6a9537135c3484a9985ca0b7c19a832b040609d2541c55b0aba157c34d82f91b59294e256861108811f8e15087e2949f01ec0524a4b8a9a0c4c33686f4945305442d293370fb527be26a84e30111264e27280a48b6316c42c34927a6e223ee354885b973e1b72429c4b1070120f62728692905326dc54f805b13dd204e28e852308851fde84284532105005e00b8d728f43005c6534729802e2c72389c01719311c3e00b8bee8847005c2114681802e1a02386c01726d115fe00b88128693005c2bf4231802e0d22117c231066a08ba384c119152d19f60568a228b9f2ba4575869915cd15ee1aa87eb10d115c698988688ad30d4c9cf811087c3058409d43cd827e048a1a2c541060a4dda1a0c3050dd10cee3ac8072866715041828406851b1c241aa41d194522a0c0558b468117274c52780af1495015621d84fe802f005c02a8dc30116359c6c9408b80aa370c6be808b03a24c0c2c19313107633920e8d29f011610bc0e880551b86005c2c38a9b0c12351454c83451b75022e02a8dc3002e4dcc1468d07085e074402a8dc306820cec6dd808b153635141158211253e36fc3868341066609cc54c8b390ca62c12045c08b08f64b0a146c0551b862f2402a8dc3002e0a349b98dba851b022c146847b070219f402a8bb11b850a366a281d1051a2a641a2ca5319250a360e88dbf00aa370c6be80171682369c414867b03de2efc94f930283df203443785a51692197a0e8c0550b9e370a02ac08b0af615c42e58055051a0f841a285690e521b846df81d103de364c68384f1020a0f322b4c08b00aa0a3442941ef811607446c9856925ba07bc6a24709820a4e522bbc107158515a66c984f10ae21a542b484fd011601541468d630af60f842bb8dbb08de114c4298b76868b36dc02a80170e1e1c342de813f0b964d7202ac5cb0116005c38981d100aa36dc94f93a51a4e06842c381070c322efc54c87f680ab022c38981d11b7e369c00b870d0e1215ec2b883450dc20f9c3d08c210e5236ec429867b276601545f9899300863152385c15102590f3641e880925d64c3c42d83cc83df005c386870b0c0e07ba389c5710d2a15a427e85cb0e122cdc6c988fb1b6e1c4c08381091286349c6a286e1277636fa389c57b0ae20f9c38d931110a6111c3898dbb08ae324a47dc70f0e124a7c69385e7020e4bd242dc3ed26c20e0238bca41155201b44dc45dd84824a622e7c017268d0d66258827282332d740558a36802f04642b887090e16161435d856909fe1c5c35e82a509ce1c3c00b85e90342179c1f6834106664a7c5e48d49199230ec077827325de4c8465541198af615c41f385690a0604646728dc30b9613dc492871a8233370c42985cb0b26162c6838da70e1e1c2400b85e903424a7c6938147130d005e9698359002e17742bb85b10af6164c1e18db70b92058408c8591027e36ec2e78853924e358a2e7c7290b9e17549aa45dda5a6005c1a083450b62061c2bd85710ad2022c1d085950f42100c2ee8bc90a0636dc62a83f31b86216c42945dd811623ec2bd856925a6005c2d88345068205fc201938707021614385870919f22ee409e81a1031e1af46db8c5507e6177463348fba5a60d0400b83450b62061c00c817f11f64eec045857b0aee15a4199840301de0e0425b8ab584ca020a47dd2d30682005c1a285b1030e022c583801902fe1614386870b0e1215ec2bb85710ad20cec199840309fe03bc1c086bb058a06440998671010612da42ec77d0221173e387870d0e162df45bd861f16190ff6279843686b315ec2b8835907c10d3e9af87f0802f005c04540c3818603c200bc34f1a0e04146db85cf1b7e005c6e185c925d620f497188fa802f36dc1a78d070b9e36fc1fe87090aee15c42b486950dc2005c55a885d157613f45668da70b1616242378dbb0c3a2e8a55dcd070b9e36fc082858510ba1e4415286e106820cec2208abb0406190c1194abb9a162ce433e9386956b0d3c68381051b6e173c42e8dbf0b924bac43986e108f6198411a930f0f220a9421c8d930956) (ReplayFast.packedGroup 6 0x11b4328866916a24ccc5a984bf10cd4e362cb85b90bee2d1443084cf0e5d4e2e2be83430b6a4dc29c2c57306721a5435480fd01fe289435386990ad615f41a185cd0c022d642e9840316952dfe024872d0e491c26035828116fe039a353c0fd01fe1a9c34d87088d3303f407f86990cfb19f453d53818c2608127dac29104f12b162e482af09ee2c3c3708ac49b874d8c3fc837095c3370c7da4adf95c22b7a38ec71d086d4dfe15b820287874d841e1537d81ee03ec07a8955002a276a9bdc54309694dde3b680b493930e144e4536f85364dae26f80a8a6d32e7c37a446d853a18ec349446b88d611b41a45363820e000299cc5c926711d061f981a70e814d861bf841d07014d7606a8072a6ab1ea4210842d0bd94d4e406877ea6934b143a792e32687019c05781f0a6830e841bf533987e64b6a99bc5550de94cae2298b3aa6430894306864c97030c1c0928b8117052e261f78b89259a2c3a566c41b0c2a204c30a8bd5159a110a98ec351078e0dc2986c455086d1abe21b932b0d5d4c261cf858b0b7d0d6619f80fd06620404041835901094c0e37685e6a5cf06e42f552df8206040400d52dd888218e433752d399aa0e1c5ec52d1841e07c2961c0fd02024f2294fc6110b0d4a4e3b093b0954b0b6c3664a458c1a08023dbc7b716c126ee07e8101148a01ac4dd49c38af215cc9e049838206040455289c3000a260a842c395070a2f9a15cc61705721af2780c4211a4d374e14c82910275262e22e83950cf60d4c4c585a480ab146c2a180549b9313d421c462f87560df22dec5bd0b7e138414e862f0d1e184c1164dc39e0203547e54dbf811a020c26c84b30c3236ee10082dd040936de2e48dc89b5b074c20c85f6897b0a3c26880992742012225cc4bd0aca12e26d3c4d50965364e019830101cd35f61ec83db0fe135de14981d7026606126b9c28f0d05358e2aa80ec81031864040820506174cec18580ef094e358a040c619062202040778d638a921112690c4db09a60dfa664c5050a06151425183809953158c2b78402953312dc30c8a98970f10d498e8352963b0c4c2a6866d0df11b6617486d893171fac424492186ee33241b18523277918163028d2126e12406399800e91f309ac09e48c1891210d245fc7530fd922b629693789003164c09145ff93220f8614a813a83d30f8448081e9036e06c45c388a7100223e40ce82310bfe324c14d89908bff0f845c3810911f23afc48081e91ece06e46b191e9036217fc45381b7033a08c40278e31008622fc456859b11820a5c09d48f987c22e1c0908801970e04242c991cd120207a40dc892123e6358c8f483e103423afc1f283dd1002262c2ce88f89323006c3b3899092131a9436e85630a3e1be436143c387860dfa1f0c90103d206dc0d88b87114e057c09983e1046122e618c855501dd07a64808b87114e4aa40f4819d033604e409e815f04620c441358b870336013c0848ebf021238c47b390f3163a422245bc51f0d5107a60c8818f03d11b8e1c386e283d32e1c48081e902be04e20f4c901170e07a409c815d02c2013a0f4cd631202229c0f488b717ae08c42ff830d158d22de6b1890102120cdc9b885ff083e2d044588f6683d306344808b87114e042445c830703d208c416e8ebf167e0494718859307ca47341ee8f67008622da0f4c15d03d122e609e8900916322c44748ca9115522c648488b1007222e2484c033195224226b1c901170e34760b1858d0242062c68e4d498b1a4d1a6a2c59114f9349e0ec8052928b114c583492f8d361a9c4a0490f928a349c48785d9125d349e2ea85d31211344e2a386b90de9251649889450bae2442685c93111ee00d44614d078d7e33e636186090db933de2a88ce586261bd2665c5ef03b64dc2664c6810a964ef426983488847150c2114cb987ba0d42655c54f1fbd32a601b803511c1329e97386cc994713c421b4ca18082007a4c5c581131532660928299024115c621b85711675324e0b9812298ef0e541a84c6989a612ea5d6c043001d22ce0b088b2966f138434943e187c204244808ae9124347cc1f98f66920304240839194916b148c1a448b382420b9409148af896202221f0c109020e0f84574919487c32e1c0ce833702120f845d68601120210942168921117200a475f43e18212041c1f0813d23290f865c3819d058e0cdc195818f037e2cdc34a83e1009e04140848f671d7e38c402188b3115e22fc45a82f3039a0acc633c1970f461f4259bc337065606fc0c781a1170e04242c08b3707a2201c6868f671d7e00f402183e11c612cde1eb8b87066e04247b38ebf07ba47342c983630ece2cda1f4c41b08050f961f4856f07c92cde0848b87033a041c8ca8b6d1c6247e41958b3700863afa59bc581117200f445a8c551a1a230c4038b3698ab154437b4c3b8e721fb2610c551254d303e14f8082981702440084ba589e22e92602c4e31ba52fce2dc81869513121c5444bef91ba02ac48f4be188824a5c2224bd78362079409c469f820a041c002828b0d3e05525e4c16d02712ee62168bb183ce014a242c0d500f200fc2428756884713542114bab8b022e9e1f983d4974b0f545d1d33908712e1e0828109229123d647a869b11ed2e0614982de81030c44040854f01d92df62a480ee96f70c442a980a7080603b420e808106fd))))) (q (q (q (ReplayFast.packedGroup 6 0x15f42b9834303a207140e98a55152618043a585cd0bc6178453f8a87144a341c20b853d0d521ba425f886689231b3454b41d1849a02ac07e81d114c20db4081897301e6198c16693b10ec20ca423f87090eee0d1c4118899114e0ce42b987c10dba186c3208a8f0a2a117e02d8491177a117a3e0c24d0156011407e84bf0e922a5a3a5c57d068616dc9b84709800e105c365c09b0d9302ec025466381fa1c1c3828a9327162a520e8c0fd049a02ac19c857d0ae60d0c0e887070e062a4c4938a9683a3093407e80ab06da040c4b98059059a03cc07f83290eee12440e8857d0ae60f9a126c36d067e040c07e80f301fe0ce42b9834313ca258c17b824d146e1b7430d86630c6e18d45068a2f05920a1c02e84cb178e1a9c4fa938b1466074c9d887610f82026c10d8003000e042c5f98a268d4f00140e792930135198e2b9833901fe093451b86a90dba03f44f282f706da15f41a18a350cc64dc451986a70d920b2c16482a713ee283436589f50b3634f4112819e8d970ce41a193aa8d9303fc08189630832074c268828f0e0a186c07e89e50ad603cc198834708020ca4441869d08fe1a1c6b985990b36194451389f50df21b2c3648033006a280c6108a2c8d93173407e80ff13ca03cc38481ad14221b2450146cb81fe040c4b180fd13ca15e42be853f0a7603745168a3100920ddc00183c08d930cfc1a181330d8f21040bf46a781fe093451b857306721a6667c86a88cc715cc19c86a90dba182436184eb8ad60cc49e59368849b03f407f89e505ee040c4b1836d0afa1b14167824d146a13ac35f86630b2e1a640e581c503a627dc5018a330bc234e234cc6c509a20a3c38180ff067e03cc19c834711061a1c30d861f141a216436046638d8a0a3c26884eb0d7e1c0c07f810312c615ac079857d06860cc49b88a3303a610641a388830cc61a1499686510b9a1be2331c8990d8a0114365867b1b7a13be30786c089d701146e044958c260814336874a849b1b14022824d064b1afc6e042a98206040400e424d8d8a15e42b5833f0662093437a868f0c121b02126c6c501fa03fc4f2836d008a040433186670cca2844043806b0d8232fa022c56b01fa03fc19881010d2a011437a824d0cce199404382a9092a0db427580ab14620c9450844eb81fa04040438a69152201bc65b449581fa04040438a7516a62c64192c071196d0aa634a856b06621bd432886f70ae60ce435480fd01e6040427584f509de0aa419085cf0e061a640568325178229cc26287f1104a125234cc0fd0202021c07f89d9141e0d3e0358cb6855303f407f834e849b01142b983390d2a1aa407e80ff049a0aa41a7c0b1015e1a844f542a98d2a15ac19886f50ca21bdc08180ff0cfa0aa41a78325015a257420c840f143e177c50b434f86421344147857306721a5435485cf0e0613bc275810301e603fc2be8343069e1cbc2cb888126e21a0c36484070b6a02b44ae81d3143d16d608180fd12da074c53b42a98d2a0c842b583310dee173437a86510b6a0aa233ec0fd01fe29e40568a208b9f03f407f867c8b6b040c07f8325015a0c044ae89fd0832178450f4325820603f44b68419081e29dc2ef8a6e864303f407f8101133a02b44d742a9863e0c8427784eb01fa03cc07f857d068613441a7872f0b2e21849b885f514ee02b450f424d8d2a15ac19880450dee17342b983390d52040c07e80f30afa0d0c080824d26e2173c1548a7513122d744e38b5b16b21c0c16d828f09a2074c20c83250e624e641a380db01ae0ab606680bb012d0aa608180fd01e60aa4156836d01562a5454b89730b6a2a4a2e7c10301e603fc0808a1d146e28d44b189a514660aa415685b58e060a3c0e98419068e0c9643185f4849b1a542b58331008a1bd432886f70ae60ce435480fd01fe165c19282af05520ab42da824d146a02ac54a424d86da194408180f301fe1c1414784d10d0a21e443f88830f8a2c7c1a385cf069e1a64055853f0a7603644b18a2d146209340e285e50cda27ea34cc5cd020603f44b98dad038a2a4c2f08a548b9f173408180fd0b9e02ac4b98dad081e2a4c2ef8a868b9f173408180ff12c636b42078a330bbe28b22dac57306721a5435480fd01fe12fc51b86c7279636e225fc0ab0a322a5a1b6c0fd01fe04044da80ab13490d3e382828f09a20d3c34243258b9a040c07e80f301fe040453a898916ba28744e38b5b0e06146414784d10d0a21fc4408b1f1b5a2d642ef8b4b0a7e103c39740458ae60ce434a86a9020603f407980ff0afa0d0c0808a250e021a9c34c8a7513122d7450e89c70a8214649c2836d0396074c0e781c5139e2d6455685cf1a724dc42da85b70bc62d6c5a28b4b09a2001c20b80350ff60c9439680bb00890db607f8a1d0ae60ce434a86a916ba146416d80fd14ea15041828101138e040c4c4870101e615f41a184bf06520d1c45293330ca24e345ac937106da2d6c2d98b45082e133c203436d81fe28742b983390d2a1aa45ae85190d2e03f453a85410202271c08189890e02229c079865309a22d4c3978417081e2d141b68b4b06ee35ea9c6c0f3068e218c08089c7020626242bc833f083236b4203859709a21a445ad44bf81fa29d42a083050202271c08189890e0215e419f80f305160a041478287155a2c645ad8b0927162d6420c938d0d22) (ReplayFast.packedGroup 6 0x12c3a2847f099221840ac85f7024e17342ea81bf14a10ab607e810312da03fc4ec857d0ae6009c5028a6c83a315f41a181d0849b03f4081896d0afa0d0c20c841714ee29ac0e8c5b326e1046602d80fd01fe022c4ec850f020625b419080f30afa0d0c39787df0ac2225c99788210e624e6408c8a7726e24e2c2d98a4314d6073c14587088233016c07e80ff01162764287810312da0c8402283390ae6074c08c81af8c361b743a485ce823303f4081896d01fe276445383390ae62a9453d86dd0c6a18dc5388a59050e0b4c384845e8117022c2b983390d32022c022832481830ce42b98d068117040c07f805b015a25740458a1f0c8227f40198c528117022c07f805b015a0c8402285790ad60cfc07e8331020203040e881190cfa1d8418e8a0f010e01ac65f86ed05e904662e6810301fe02b44ae89fd006610640e987070a6e0c8445380f309a2046439787dd0f62218495e81af0bee364c2cd806b2555074602d80ad0ad60cc40e840c18116016c056856b066203040e8c6f90dee194430781d10cfa046402d832109a20a3c08180ff015a257420c87070a6e03cc19c85730e5e2204341861b0dba1b020e8c0ff015a0c8407e81010ec20c745078087069d030608180ff015a257420c87070a6e0c8407985cd0bca285c01a8119018219f43b0831d141e286c03584c50cfd030626880c0823303fc19c85730a1a14245118a1901af18c436e40c1820603fc4ae841903a61c1c2bc80f30afa1cbc3ee856110c2204439885f707ee01242cb859906d2000c1e08a148117040c07f805b015a25741908045114e03f418f830501b6035c18082fd144a27f450786410ec2287c33e8419097a001439089f10f1e1b1c099812b09de34c437687c080b703f407f808b14ea03045ac805b060a0c04512864115cd016e07f808b143a03f453a857d068603045ac860126e2036408c82db0a32173408089c700b62d6c268828f03a2040c4c4804501e6093451285410dd2228c452872f068e103c0e28b4b0bc62b9a126c57d06861804081898901fa29d407986410bbe2b9c5a581c50a7e103c20340dd8a820d0206cc3390ae623ea060c1010116271c02d8b5b09a20a3c0e880ff143a040c4c480fd14ea03cc19c857303a6106406e81190d521b7430480d901820b4c58480df8c7e161a06cc101138e040c4c480fd14ea03fc18280db01ae0c0417e8a25097a2b9c58c84eb000600146bb8aac8183036420c81d3080e0ca405f80c108fe36a406680d5012d03660e980d881bb074c268828f05b6093406cc0df01ba0364194847f1b520ab2126c2db0a3210640e984d1051e101c2b080db01ae1cc406680bb07d5016e0e8808b0202271c07f8a1d0206262407e8a75008a15e419f80f3067215cc1b6805b05160a041438aad16322c249c5876116b2289420c8541049a1b7434787e3023219445a28519099e0d12126c101138e03fc50e80fd14ea03cc30d863b0c6e2d4408c85150996329a0e8c08b01fa29d402280ff067215f42b983430e0e1c0c5e58b590232216c9b8405b811612441b681d10202271c07f8a1d0206262407e8a75008a03cc19c857306521f646d493a700b62ab4002863d16a2093436e8119097f14643a4405b811612441b681d102062624022938b00b610645ac449181fa29d407f830505fa28943b08b1886db03fc0458a1d01fa29d419c857305a60b6c58488230231016e08089c701fe2874081898901fa29d42bc80f306521f646d493a706da2d143f1824d16a21454265805b080e036404b436d9b5211fc2678708849b186c31a81190a321b320e8c1031312073c0e98aad27162d62045c045020603f407980ff06da093405582cd12e6022c2ab855d0ab6132c26284cf09a22a3c5488a7f152a074418e8a25092212fc1a381cf03a629243a58a92897f15e407e828b050e2924530863b0fc512462bc833f01fa229444c86e70ca21a3c30d863509210c762bc856b067e0cc433282f58d224da434741d181fa03fc17982f914d21d84512408b81fa0934055810312e60b341b68045067e03cc07f833903a2292400281cf05160c7451282f515261c1c20c84bf05e629a43b08a950b36022c9d1804b00b21d14530935f09921a1c068861b1389022e14581cf000a03f407f83390686009405d808b0136067c3b1810b0f32034225fc28b039e001419486a708fe1b2217ac10301fa25cc079857d068618042ef8641150e2954207891705ea2f145bf431d86da0a2c08180fd015625cc0e78005059a03cc2be83430e020be43538347065202ec452847f0096156420c86e91526173430041d181fa0934055810312e60db402280f301fe0ce42b9866303a20c74140828f050e29a454a8a6127162a4c20c8761144a1b943288669152214e437388a30e5e12fc411c6370db91b9607e80ff01561d84512810312e610641668579067e03cc3b2869118d612fc54b86bf0b2e186c6e886cd112a225c58f872f0dca36b23b0c5790ad60cfc19886670d224da463541d1849a02ac07e804501fe074417a82f305f229545348a2502661b1c27787610f8315ac19f83310dea09cc30b86c08ec31bb46e044ef8ad60cc427746c782660cfc19c857306861aa436e84eb0d8d13be37c84ef0ded19062be83430bc218020e8c24d0156198c08180fd12e6011407980ff0672)) (q (ReplayFast.packedGroup 6 0x204610882151e051ff610887dc8fe31df4964880302220d4c2cf86288fc71e0c3dc87dd822204fc6cf92988fa72d0c08845af84ce0802250c1b906d90a862c2826f0dda158409d8671094216bc15086928f830994100479d83b206fa3cdc105257d1e5e0a280108ec70a942844761870e0d4a3a5c1db037d1d260a387408e8b000440f883a8e83091c3ed8d2f16c901de047875b00ed1cc61088d4a8e530e141a993b51a491c2616185088dd30b0c10146e787da18ba372c51b06911a6634c92988d9b0eac1bf45dd89e61c6a23bc2110bb911d623b856d08e91b2e10881108d9336141ba46c7856e08c235fc3c90e391ae62e58fa68d4f13c42e593108d3f051c1c285688d3308d43394687870e05142b4467f8a020112199c701066519f60b089908ccb042455946638212221a169c70705a51906084881a8c7b17243a0463781f61a7a062c51701890c760e5831c8c6b042400045ff82c217fa318c591170117e62c989208bef041439045df808a1ca216dc2db105d131620d84c48907182c5f241d383a6120a18fc4d1063d036620c80d88b9f164499041838c3211120c0c183067a06022dac295149d16ce2c688c48ac3183c99a455d8c1e2b220ffc60d03fd156e0dc85ee8ab30c5c9534325861a0c922abc319266d14fe18c8d628a6f0a8c41e453589ae2a7a299c2a3132514661868d128a2b1864102450f8b260d8a284c6190405141e296879c8a0b114c6928487166513be1ca835289d7108402944cb9ba60802262c56f0aea10741b183610b1e11ca25ec32f067a09c2241c419008e120c06c44918a0e158c282446d88ae4c4222fc1b502790fae249837286db09bc09e434f8c2609a41004345866a0cdc94a434181f20a1c3ec43299f060fbc7cc43258d720c862a386f6863f0a3c342431d8052066217cc4b106fd0bd6306823285a7106441a8796855b4bcc3ed424da5ee1d3438841ef8cf607ba0e8c47b010906be3e9889882b30fc496d4119820603f4543898f00662bc206fc6110952111206cc1d30be9035e370866081a3089423940c18b121a242dd408b837204e202dcba307a501166718579067e040c07e80f301fe0ce42b98101008a016c04580b1015e265c4aa80d113ce1c1c0e98419049a03642e680d7144a030417c86a90dd227ac44f88a11136143416793a7163e1f7436685f709a2186c2cb869313d1035e02d808b016202bc06c824d01fe03f406889e701fe03f419c857301be143428489eb01ae278206fc0df0b9a03fc08180fd12aa10640e9870701e61fec58f85f481b3011419c857301b21b74192857306721b7427740df81fe03f40808997098a13444f1831d13d1036612680ff00b6022c058810301fa02bc4aa80d113ce10640e987070202265c02280f30c3603644f5850d059e1b3444b872f0996131426889e113c627a431d831d13ae28941438a8281b30ce42b986a90c12037c02d808b016202bc07f80fd13ae04044cb863113c2017464840d180b6022c05780b101fa03fc2be83430c02034429a8533144a177c4ef40d180b6022c05880af02b2046407e80ff0afa0d0c300937101b227ac167850d0e06165c08189550202265c0228579067e03cc39787f1112e1e6c3fe86cd0c3603444ed800707320d2c0d789e927161a3c0118bfb0dda1afa0d7c61b01fa03fc2bc85730c3a11e44f040d18c3603f407f857d06864dc406c89eb0b2e040c4aa8101132e0cfc19c81d10e9627a44e8861f000a073c06889c513ad056607e810101fe265c26784d113b607444f44119811603f402d80b1015e03fc2be83430c024dc406c89eb059e1c0c2e6810312aa04044cb804501e61564207841713be276c0ac85e303a228944ea89e905f207141478d148117016c022810301fa03cc07f83390afa15cc1a18321011627644b682d3023219f414781af0ab210642078a7714de18040ac85e3124e17345128a510b9e0c0c0e282db1a2906be02d8321023219f4268828f05a603f407f808b13b2143c081896d008a03cc2be8343035e289429a872f0ac2228c3989399055a18042e686e9063e1c2417a8a6b000a1d2c52142ad81fa040c045896d00b60c8407f89d9023219f426882d30a1e03cc0d78a250a6a29dc39783390ae61a6407e80ff144a17e42e741af80b60c8408c867d09a20a3c16980fd01fe022c4ec850f008a15ac07983390ae60cc4126872f1102225c15686f90ca206bc34142ad85a6016c19081190cfa134407e80ff0116276428780f3049a15849cc87310e5e2204147810312da15f41a1834114de0ca49b886410b2e036452886870b9e071401b861d0e12011c53882ad14d50ca607e808b0b9a0b4c02d8321023219f426880ff13b2143c079824d0e5e218419443418b9a0b4c02d8321023219f426880fd01fe022c4ec850f01e60934397886102b20ca653b85b50be90bd69cc87310d950936276805a82b315f41a185df0c01046616980fd0116016c07f824d02b20464298853514e60c7451242d381fa022c07f83390afa15cc1a187070e021c0c53b8a2514f64dc427586dc82b303f404580ff13b2016c1908579067e132c26284cf14e229cc535831d144a07442da82ad02b21a44349846d0cd218d452c8a630b9e0b5402c828705fe20b20acc1d10b6a03f453b824d020625b41a183310b2e16e452180050516) (q (ReplayFast.packedGroup 6 0x1fe49718727176523ee24388fa8797122408492b907961902493c207124d4a4e958865e91f723ec21a8817103e4a843dd92931a952de65bc809aa79f0e140a3805ea79b03dc9e65293840e07b494953cd81f2018a47dc48711f62caa2f9c4d30ce5171620a83970b8a17ca356c7010e061ab29e4c48708694f1e2e48faca78302ec7f753bb89e619029dad2bd01cd21e69b18878a7630fbc07053ad820e041489d53ab820e041486353a989e60f529d2c54d0dad33ae279881f101e33ac1ea488f911e1ac29d1cdbd16254e869b9926086330c6437c412f828e1c9c097539f8b964bd29cdc48b048a042496286410eb24b8c03c80b11b054c862e39320a72f172497a539584864b5295ad2b525a94e4e22a9042a7230f7475852f58b064c4c97a538b89fe011297ac83b09e64bd2524d38b14914e3e10792990f764bca539ca7300c94e362e59172a7170424390538581aa02e29b4c4532693042438e53378b96172494153358f762d723dbc1090f6d2dfe08492d7258a19043b692e316fd26be22989aea5eb11ec97a8380a6670e0c560467f866215cc19c82c50cfd430e2e585c921852cc60a3843516621f6a997c54d0ded20be4178a34a15f12a425890aea64b035499292c4a65b13d41578b7581aa2dd496253258eb201e2990d2eb10e6035a459cb3911654c5e3039302a60f0abc5b053038d12192a979c45516b9217e245885ea5831a2433752b78c6a2d72959c4f707a522ce45992a902c22db409d812303aa0c3c953cdd304614a4e1e687daa20f374c00b50d5861a1be2786c64d0c8a3c0e14e8a9a9cfb041c95f4dd184824b026e0c21322c536f63d9880316751c8e22a8722981f04140a38c0e9b5b42c42c690689b3f161425886729b2742ec2c8906890ff154c201425984b221fa6c2d17d0b2249fa6bbcf470b223e8a6b9c2a516c12c961208b249ac7091c80847b784821eda69ec6010b292e3e1c18b8e9a63084c3324d1387ba3b82683c21519f3117445fc3dd117d33362e48842999702440324c0b872a302a65fcf970b123e8a653c153146932162548560984348e42c49242981f4ad497e48658f060d463f592d910ca0d425f9c51f09fd293e5278b6097cb12bc5e5c3fb07012f1e2e485828187171c06147f184221fc25e2c25304612f0631f86bc97470bb435e4b81820e041489b46018c021b325bfc0b900e22d825bac76f017112762458b7516c90ea624e83a906fd2d7640f87ed135d2d6e3f59313135d219e12092d481bb219c06e4b59a206163c8954b5388aa28625a8c457086d2d2e14b86928a7f161429f4ad187e22b4441b4b4588f620da5a1c1890bd1298e2c28c84942b28542c68a62941f04245074b33a032162c81c4b19879610e2513ca270b1e162c9374b0987e21c6229fc85b267614fc3614af181ee03e4030431f863e4e4c04c42b595e20ad2581d1b10b1246ea578c58d0b2249ba15ad17f0b1245d20d7c1af05692a1e54392549433286482249c7a56e271a1fec45307f92b9e4078db6917f22fc97b4acf8176281a564cea10b263b32559c5910b1e4322558d1550b1e45fa556c0bb08ba234a51bc0d5146d2a9692e859122d52a7e22e87f0952f163c7664a95a426163c92e4a9387da2b3a547ca1d028e1e1c3be8a34950f162492e4a838dda1b0a53fcfe70b26406253dd0d50b26441a53cc52b019529de10a91f494eb114c460424d820a08541264a738e9a1eca538c1e309d529be00d8767004129b622a8453208929ae2c88ea094d307849b84a63942a164c90e4a61841e39f252fc6ed03722b1a52cc23515d1295609f808a94a311dc9798a1c8077343401d4a4f81721dc43dc4a498f7207c2521d2b3146928de2498078946b083c0884a33828a28be9598110945b051c0884a27a446162490e4a1d828e2872512c13d052604e2511ca232036162c81e4a238b12163c80b4a218dda17a250fc13f1b29287612087da9437081c0884a198b1240e250bc139027a0a4c0c34a15a2aa162c8ba4a1184de04ea447c7bb111d283e0009349103e10da502c15317d1280e3c28b6a8e8b12243a249d987ae27624fec38706e127ee22e925c93ef114c38ec4f30e3922fe45f835493eb076411849f188aa054c4f2c091072a13bc61d801093b71bb4665930293b30e0c1b049cf88a6115481447238e4613ba219c4f30002207c21949c789120dca4e2c0a1014a138c00f49c18ac615b425a49bf8a8a4a5a300c62f02da04e409d85350c0126be6668352935b12ac1bf499d83a6168a4c9c2690111264614e8692931f0e540a9856893130b7428a495d84ce04da493c13f022104c60988372866703d419949218522145248bcd4b11f74c1c21a48c5a64a0d52452c245173a228e9588b64913f0cbc19e8167262d226e183823091330c1c44c48978b0a225a331c67b0cc52266184813c912f12646908440912b124c7a6488784b2303c09d48838ac6159423c48818dda1aea43fc169027521e63f6835290c32c0c52b806d137d216e2a480ea907b20f452f806b1381216614a80a4907b01c403789ac905b110441e84448c030ddc416860090232044786820f1ed518061bb85c3083e178c300483d8a3611e21d3c499074e0dfa41ac111105f2ac43c0482d83b6170a412d29d0149208e1ff85450a96060a410c82b0c51206e3c287bb0fb9) (ReplayFast.packedGroup 6 0x95420c427f81ca011c0f488a70212041c15b82bd267608c4077806904fa09542a98915125a092401b87cb0f5e06a2072c3030602250c45c88ee819b0334486810701ca06aa0eac0471b51033602380cd1219065e0f488a70c2e0b0c36181910d82080c10282ed05220c4c11840e5921a011c34e885709d6014c4968409085a24f42eb85f4819b03946d4893c809702ac16682b0808f041c0e083370096243402388bd03be065c0ea88ef1172250c18180cc83ab24340838301019b03340d541cf8a0e23520cbc047117a079c49e804b121a03962e685d50bae250c49684210aa2100a066c905020a1eac9ad80cd11aa0b5c0cb40cd920a04149bc852d12820b640cb40478096243419b81c1020e039447e81dd03ca241449e804711de00cc18081a90f6211fc066802500522354419892481cb0cbc07280e9027e012c4868105020e23bc01981cf02723cf20e7c04b121a041c0e088ef00660c040d4869d027e03ec19b819b120a2ffc61c81cf122a09fc7fa8400839f2414025890d020e07044778033060206a434e80e5027e03ec02081e91872073c0fa891305a20a1420041cf920a012c48688ef0602246c16581ce81cb04fc025890d066e07040f48105020e039c0ea8f3d0336241402388ef187203920eac04b121a00cc02388ee81cf099409a40e59fea0392023c04b121a0cbc0f48081117203bc4a1852f0aa6153c1fb892d126e011c46a40e580d203ec0838033060206a414587b10d3a23243bd840101ce09fc29d891500fe24da025c32f03d206cc0ed81d903ae075449e89050e0e012c07788ef01ca250c37c86f70c260b0c48d82f70596081413481ce81cb0cbc02581b303aa076445e81d711fa076c49e870701de23bc48281b103d204140838305031e246c16581cf00d203941a78ac3023a408e89f91410dc244f2072c337038203943cfc0c911a9073e45e88fd039e232419e89c481cb150418280fb03d2041401281950f3e4d6c95e87d901ca09fc055891503ea246a7fac2d905ae1f564a08793915a2352145c1e9020a042408380050516073c0aa82d105961e4c489891b0f8a07d420cc2491229012e0ec88bd03b624f420c81d703aa15942b1890511fa0cf419b81c1020a4de446a802505ae06543d2847f0096000c00280a911910fde2b1833726f1011e20781c1020a041c01b83030bb206ac3d887af08fe1f54450804707ee1bac0128487120a066c7a24f55820a041c0d881b31e7a0fcc89e4dd19ba222e42f74dd1820a041c5e28dd11e792f160f482bd056e229c5eb8bc515d137465dc88b09b5310b40294cad857a0b0c37a4bff836204e2318c63104052fce30584428de30fec3784b7f893e02a40414b798aba4d1c2b082970b161a4a559c38f17fd108e211836494f70f741e946ab89e2172c355442386ce108c2214a2b8a8a0d2245ac13f10691f0e1b2836309a622d2391c385263918de08392b48bff1624515405f870e051402f45bd820e1c8a169c0fb05a516be2c285bc839f073c31b42db956629ea15ac33d0bfd0a9e38182da843718442d7409ba606026a0d6c1b30461026e5bc82a701360ad403481eb0212086c0d6939727364a023dec1b915d204e4149827506262b1a38ecbf30d7918f60f28604854f026c15a810904364e5c52f863525e6410a10dd39f0c6a4bcc82441ad83722ba409c8cad158d053e5258ac68137026c084939b0e3a1154823409b96fe0abc15284f3056a042404d8f5b267246fc7aa91b881372dfc15382ab056a04241208b2500021c7438a845508a611243aa92a10c7a333450e8abb1ba230fc0a7814b04361ef43e1869d1b5206b404d935c8c7b2dfc15782a509e649cc30785871eaa32fc06a863d24d93d56307842f0dda1b0c35e851f09fe159c1fd89da96f32de49cd924496f30ad47aa932d16f213cc0849339248e297c9204f8397ae4dc25bcc1091eaa1c5495087550c6a207c06a82b509e62dfc38e83fd261a0a9c2248f8320463fd41208b2500e630fc55d828b16f13e0e08482b50e2a4a8491c8a1d23493d567aa82b516fe0abc7c68a5f09e604247c385c90e360f747334f55a6d23d547c188411e8537460848dd09f072dfc1578f8c9eab3d547c14b7f89e62dfa7c1c2b51f053d567aa814715752eb61ca815317591dde0a392c6818f1ddc0634429885234e215ac2b5260704243a246ef8dde162430042b5a7360ad2377c62f0d9a0eac0b6854b0b82135c25b42b5856a1bbc981858926e64d2431a932d25e641429a4d39f1f654cb6084932ca6070ad4377863516ba4bcc229904c977705b409d4b038eaa205c21c49f78f764c1a377d39b056a491234cc58d0b0d16c61ee8bba856b0ad49a4860f0d1216240848698856b0ad49a4860f02124da49dd871d000211ec2298ceb06fe17242d8808b24fd0ad69a48069056a1a242c4860f03d604249dd871d08f6111c9b2867326061bbc1488270856b4d240849369160627dc2cb82b5268d2c0e08489f70b2e4eec23d86cd1cae4f5c5819346a6d304244e7871ca6934f549cf936927964f649a4539f82124e7a9ecc455209d1a669a484472606081c390869927754f5e0a28abaa7ab13cc9b493cb27a91a6623d87b90d314f5692882af16fd2c960848b24a7a705dc091481b88a6084440d8b5ca56f114c95b53d181aa090452752b18fea)))) (q (q (ReplayFast.packedGroup 6 0x71c023815704fa0414083905d05ee07a430b88a7036606ec1028ac3052209e411886ed05d20ae217bc04702ae09f40828107038e0bce79e81a1227a0fdc9d541c783d2055c0db81b1114e071c11882531ba607f20e3c04703d206a419a8157037206dc02381e9114e099413381330fae0c5c00b81e905d20b9c163804702ae092413e81a1020a0ae40e3840915c20ac417988da85630414084841911ba23fc483891f0156072417b8c6705611066082869b119e0bb405d8e8101760354731440991ea239a0e3c105038e3d3a1fbc0d516ed0c5e0f483170683185c9bf431783d2142424880468603122c581807885e7251c48e80ab05db435c37090d2851f04148aa427d83d2229c14781b70362075413e823083ab07a410e825303a90a3e0f4821903d20a3c0d442cd859a466c8d084571fe50b361668d3f1fed0b3622e845523550a3e0f48225043a088410388a7061e08c400b81d7020e04842c990e323763ac47fd8cf9233d0a2e12a829b01050a060828107204509260ab80470a923f7a0abc04702ae07a445382490322073c2bf8139275909fe0f48105020e22c47a48f3d121e099c37c424b820a15142a385ed1162243c7a4424983d206a4188832b02ae07a408281070ed606a412f82611e7a4eac74c905d01aa06ae0d588ca82af07a40d482490622055a124c1e9039e087411088a7046207fe0cd8190839f1424561849082af07a40d48157032106a628a82050c2e12420abc32f03d2041c189825f02ae06a428185670a8a014c45885ef1eba34e448741a98c2e2b0c1128d5a82af07a42b1856f02ae17bc1ff85e90c0a16342c3933d0c3212420abc1070ade32a40298d39116205564878f5c81cb08c4066c15d17fd012e30c8200808f07a40aa8157039e055c48a815501ca033402381e9114e042408381a9123607fc179827f043a08c418a831711de250c07a870104962324140806b00960922125c70101ea245448d82f303d20424083828b127e0a0c32a824b00971f1c3e287cf0802012c16787d4851713949c0868e84ff055c0ea81a982aa033402381e9114e0af40c48231043a04740af829f1192011c45381e9057a08c40aa80cd0312087408e817312262414083804f117a032446a802500b239c20abc155019a011c0f488a7061e09f4118821d0526055c48d81890239055e02380cd061e229c0f4815504fa08c414b893f0e0a09540d488ef043a0a54464891301ca042416482f70682055c3e782b084fb088410cc18f0316085e57f820283ab07f40f441cf856e08840fe415791de03d4066830f02aa039402381e9114e08c413e821d052e0a4c489893f02ae25040e782c30312047c2c886a4839f23bc48d80ab0f2506a618780e882af041408482d50c3e08643ec415582aa04147a34155835203340d0804703d2229c08293ad03720554129826504ce08c415b891b02ae07dc17486c10db6250c49781c7a31241c45bb80d521b1055e0f480470352229c9d6815504a608c4066813311fa099c13281b901ca244c14280e903d20adc48d82c7020a042447780f505ee055c3ec87cf00960acc46a869505de1b6c497894282af331406a8ca482ab4eb40d480e5019a011c0f488a7020a042448a81c711de03d417e81cf056e0624118890504fa09fc3e587c70f8a1e643d187bf02aa244c1688401032a085c66280bb0f3d055613e82fd020a041c14d829d0532232449f88fd00d61c140aa81570516000c2cd88bd077e24f20e7d3ad038e23bc06681b90352011c48d81e9114e041410281fd0c26185c36d89431ba608c417382e911aa24bc05590d8838f06a402381e9114e04140e3891b040a07f430986170aae250c6e9823105ce0ba446a892f1d4e4f0486c41c783d206a448a80cd0372011c4538105056e4cec6558fdf117208c45da89370ace154c4a180890c0624b432c82a3127a19d42e99186835702ec7ed41a9819a07a4082810706560af418a830f036e0c5c48d88ef2756250c05588d5269622b4497914081cb039445e81cb120a062c06640e5819a075449e81cd03162412066c90d019a071c0e2893d03aa22f2066c90d01ca011c0f488a7020a041c06688bd035623bc01981a90f5a13243e481cf056e0af4118827d04fe2454149829511fa2324002815484ff09f40f48109020e0924125807100d6194449b88c9054624fc32a89430a9a32b20e7c90d020e039406688bd035623bc01981a90f561f3c34e80fb008e229c084891b0096235412888ad12821c0c167840104fa073c118425185d606420e7c109121a03940d588ef020e033445e803303521eac3e7891b009623543d687c90d3a03ec19581cf122a094448d88ad12821c0c167840105060a0449f85331191073e48d890d01ca033445e81ab11de00cc0f48047032e041c189825f12863cac7af80ab039e24ba0d5c90d01ca033445e80fb008e09fc08388b912860a3c0d585cd0baa176449e892d083e21fa147c8b912861c0448d81e9114e04243d687ab0d3a1f243e782cd05da0c4407480ef046201ec1348565058e232420082b3051e0a1c497893f0eca244a176c7ad0f920b343d788a11172250c48a825101d62b4c2a98937125a19642ec86ea84a324540f48109020e01a41248251040a0a0c14086510c1a24fc46484e50d1d0b360f48109020e0cb413e80e900d2) (ReplayFast.packedGroup 6 0x2bc46582498a4e032a099c1e90212099411a8105002e03c410c861909ce111423d81a1037206fc09984f720e23d3c1f98484826704240f4825f04a6229c0d88231056e041400b80f104321424173910709ce011c36c82c704ce06e436d813304ca076c86c8fcb05da102415889468433085c86c84f12199085e27b935083b704240f481db04be099407441db83d204240ed854f0aca159c2b1808101e2229c0828217036e06c407480890432183409d829f04620adc0fe82e7180a11cc02b828f22fe3a848688aad1fcd08660f488a70f82081414d86c6842f04f408441db81de3f7c47c80ea83ab2dec2a98fdf027906fe8c484f721a50456571848922c903c6078810903d208740ea815f037d03c60f488a7022a076c15b82bd04620334354801709ce07a4083852501e1076e0f481db033a088410b41e78b0a080a0edc11503b61a92078c04701e1076e0f4822502ab18341014115914e05540cd819d0462062c0f482bd002e041c0ed811b022a079c58080f083cf097c09a41db8a1207f412f80f082ab07a40aa82b704420bc410c825082ab04240f488a7019a08c415e81b70321042600b8107237e041c27b90e281e303c48d784f721bd03c627884f321d1011e30c8442802f041c0ed81552376079c07881e9002e04241618047252e173a0f3c1e9002e042416181ab008d076e07881e9002e0b0c15e82b7008e229c0668231043a094c0ed415582aa041c75841cf883e178c7f5415581e2011c0f48017058604240aa8107039e4a5c43e41cf83d2005c15b80470ed6041c161810921c64a5c0e741db809612420e7caad1ff5071e05d8ffa837f063408e41ab8a3e140a0aac51d0a0503c608481e9002e0b0c15e8047020a041c0aa93ab1e7a03bc0df849103560c9489e81c7050206a482e80d511d203c42ec874b11c1071e47b89311a1600e43ce8910835707a40238017058604240df84910c320af40778155020a041c79e914127560adc15288a7035614640e381cf036608c412a828b0401073e6e885ec838f041c082913f20ba035447b81c7046a09e414b81ce838f07a410088e50cb2195447688f3053a135c54d85ff0d1d06ae0f48619114e041408385810352417406a80b90ee2223435886df0bce17bc0ed823104ae06ac10041bf83d2005c084815505860a940df8046835312b40d441bf87da04140838f3d275607a42c092970922140c575856f07aa0ffc40584ab0ede4e1482e41ab853a19c20aac10903d2005c15e80ef02aa07a400b8047064a14640abc1b904ce04f20aac017031e005c0aa8bc50bd1055608481e9002e0b0c15e82b7008e229c09e82530a0604e41188ca903ca078c13f411f8ada140a084c1e9002e0b0c15e82b7008e229c08285630a8a151c2a48543037e047c0aa804b021233242ad8af50356094c11881b102ae071c4878bb911623d0c44a8f12838f41ac8c3849322c1042600b80470a8a151c2a48543037e047c2b381e905860af415b82a5114e4eac0e381e7046206cc08441e7802e011c2a285470a92150c0df811f03d24eac0aa804b046a0a94082810704aa095c14b905d227e3cf40e7d2cb01aa23dc32988f2838f041408381c71e7a2ec4458415583d206fc0238543002e07d42a285470a92047c082810702aa0a640e781352275073e0c7801682ab005c02385450a8e15242a181bf023e07a416182bd056e0a94453823102aa073c0d981b102124eaa0e7c105020e04d40e381e711623cf20e3c105020e17b4487913c82ab15240eb81e303ca092a08fc1e90c32159415e82b7114e041c08f821d044a08c4416819b019a164c09081d703c6079445885ed02a9047e0f486190aca0af415b88a7020e012c0c6811f052608c40eb81e303ca22c42f6890f02ba3d7208fc11f0b22164c41641bf808e07a400b82c3092106ae30982670ced055e08288ed125624ec48585d900723d22084c105020e3cf489e81e9034206fc0ed81d902124174078815712620a040d4c2690119055e0828107227a0fd401a91371186214c14040f191ee03c4474410981aa4bbc47b80f18ba623c200bc04703d2229c0ab824904fa071c00b80f1036606ec08481ab046206a49d5826905ea073c2a38565020e041489f81e905ce0ba4111840905e63f6c3478e9917de194c05d88d885eb011c0ab824904fa071c0838105002e03c408481e90d2a3cf42c082f5227218645f0847b09562b445c042f58d2a10bc24841ab83d2011c0ab8249038e03c408482550351042613e8105020e3cf482e810903550bce2a38543127224ec34d8918835706ec0d981e9114e041408393ab039e06a474c829104620b9c0d542b38a2a3ed428440f1838e011c0ab827d020a041c07882f320b9042606a90c681e3011c0ab827d020a041c0e3913d03d203c40df832b065a0c3c10282f503f903c60f48017008e055c13e8105020e071c79e81a103523d541348bab227e036e403884d01e1005e0238157049209f40828107038e3cf40d081e922820bdc9a5826915860c3c148820727563a6400b913d037e0fcc5d581d903ae201c4028d0d0e9a00f40218e150036023c7ed80bb00c1005e082810703d2450445380171d324eac30b81090b9a06cc11882c705ce0ba435e8fdb0a8e15642f080bb1196233446788d711a2036c0e6840d056617d458f87d085ef)) (q (ReplayFast.packedGroup 6 0x2fc46bd8db3070e0fd43a142f589ce0a9402242f38b1a4f4a178c61304010bbe0ee818485db183467742eb8a4611ca173c15f02750b862c585c085b3152c25b42558b2605bc12a8022859b0e149dc42c783be0292158c2671312086a14cc54703050a3e35286dd09f21494023428b8d222a6c26e8440850304ec0eb813c84ff06d409c81e50bd509462f483fb0de9092e37c87d70a9a060a114c29b0095077e26c84df088106fe26b8990821b163455540f989a614941a440ed8622022407540e581ca48dc27b910c81cb13cc278911481930c3c4fa407b8b260482009c0f901f603d4009807b0192252c072810d09d5039607a80f91366039462883f106fa35e2072c0f501f203ec4a58767066e1dac9bc89b50a560f144d840c980f60c440778563019501ee00980f901ee03ec07a899712920c4445c80ef177226a42b185670a92154c4d3805300a226944d185d303b217b462b83f1078a35fc4d083a107c5005627980b48027004c18885b500f6159407640138d46005c07b80f50006032422384df01ca004c00a824913c64df44e881df037e0a940c78bb913ce167412582510452158c2b7836b07fe277a125c0f701ea1b34125425181ea03dc079822906d6277c21093830bd2029a125c41319b908a607b80f51902334c059824b0ed1077e07b80f513c6157c0c581df0f522754275842d13be279c1b585d70b3a17120dfc0f701ea278c2af819103b23c04029837b13be10b41b589e7188a16741f985c481cb03dc07d80f504922552064c0f701f603d407280c912e2278400a8251037d032606480e504fe08a407d80f501ee09444aa80c904fe0a0407286a307ca110421f8611253a4dd4635854705310a0600986a315d60a542b6856f014a014c529832f03b204e413942518d46032c290843e8193039435180fb01ea161422081bf070600549be89710192032c17382e105de14844b5896d0d8225d44b986230d4237320dfc0f701f603d40df856f019625544f0842706c208a20dfc32701ee03d400181bf04520d2c5cd836100ae14dc145852b0a522ec49be89e913d6279c30e872a845308a46a98c8708ba365a114c22918f6115c6b4422988a6115464a41bf81ee03ec07a897113c2014c086c33701910396351828101ca16142c48591037e03ec07a844104a20324065833705ce0b842b78521142606440298345021906fe2c2844107ca08a410381be81cb0a0414780e501ee03d44f089dd26fa0d346ae40e581ca0cdc195829501f603d417582e705de049432686490c1a182c303860909ca4a8c139816d0922032c2b78053021b25ac4b3897312d2043410c40e5851e0a0407280c9045303dc07d80f512aa4df44f089dd13ae004c1a68b8313a231ec67d820f021a34d44e9818d02a9039614782810d46081c0728aeb019206fe07c80f701ea4df44f089dd069a31ec6678d5309e6018498d80b481cb03cc1478281052a03dc07d80f5045206fc072826b04620c3c18980c912aa4df44f089dd13aa004c1a6812126aa310468b81a71ac90a6607b80f513c64df44f089e913ba27b41a686531ad509ae0cd816f0241039613580e4837f0a5411486a3014a14cc2b685750aca06fc0b08b6d0f5227120dfc277097a09c430381bf0626110432286a909fe1b0a147c28107c90a2e07b80fb01ea29e44aa42818b1e09fe1b28367070629e49be427d8c1a0894318425583be0482128c2eb0191092e3a693cc83d3119c5f941e3870a370a0edc1cd0f4606620e0c7a7033106fe148889a8377115c1098a73162506b622b88a925ed065e22b8b6b0f124bdc033862b03920b640cc9357097d05e60de88f8826730fc0a893891815042641e8860820f146c2a38348820b01340bc83b5004503c60dd81ac815f02bc062c4f309ee486a057d10b09e243fa00bc0af002e07a407880c5020e1c240824107818a03c40f480af0c2e005c27382c30d8204140238d5118f10316057801709ce07a416186170d8604cc08486c1114e2b0c1028225062608c40cd8191036624246388495195202bc0f482c3026603c40848617002e139c36086c3114e041c45c80c91586081411283130462066c0c881d90366075c090859312121bec16684750cda199c48188bb126a24cc47588d3124624a42078705098614c405680c4826703c4057801703d20b0c0998105043a2b0a082c105020e4eac2799138826707a405782c312421c22078c10903d202bc30b82c3114e03c40db81b10462094c102410983d202bc30b801709ce0b0c36082e926fd03c60f4801709ce02bc16181970322077409c40af821202bc09e81e9015e041400b80f10432145415e82b70096042445381b1254d02be0f48105002e03c410c861909ce1114525810904ce099412f8253008e134c4538133015e156c0ca854b04620adc54c8190815f041407880af1e52436409981e9002e086430c84e7088a292c084826703b606fc17683f311ee244449880330a96100c21088c2832b2f5c2f440af802e13dc09981e9020a005c07882190c32139c2228a4b0212099c132825f04a608d423d81db114e343c688918f20e23d3c06a807911ee23843ab875b06061db443a865f027202bc15282b703ea0b7c059823111c6237c16b81c103c60a243ec88ab26b600940ca40af83d2005c273810501e2086402381db11ce) (q (ReplayFast.packedGroup 6 0x7cc04392c301fa0404170808304de021423d82351b0e0bdc2b5857d054a011427383ff0d8e18d42ad887717510bde3888b6085c3021c0f5833f01fa0cc408082f7010907ce2be857905c2021c96181f307720aa418881d084e70c9459141f383e609cc2d9c56b0ae6140a139c0870c2a07ac19f92c30afa1bec529833101fa04040418273046a15cc2b5936d06720d0c1ff85871a3a2e7c0cf86dd0e4204e40c885ab054a4b9c2d9867e8e43063c0dc8c8a8df707cc17080fd0202270c04241f385c207ac19c8331008a0b140f980870c2a110c2bc85730df32e7c23c41f3810e0b8496185790afa0ee4154808725860b841888331067207ac02282c517aa11ec15283730fea4b8c07e810103e6020a2d9c087258616ca336c211192d0d6e022833906620b1430a858706b6110a322c20f105d16ce32286f885c30b841c181d181fa040400087f903a20dca170c08703d60cfc08180fd066204040428083003a11ec256823504e61bec62f832500021ee443a87f92532197c1b982e10cf216cc33646fb81fa04040418085046a11ec1f886f9054a0114273805506c20f5c1ac46f988f62bdc5b046eb8e222c4a359c47b0a5919fe61986b318b50d661f88837259a0f3a17bc083095a09ca170cc2b041e30ca058c57d0ae60f9c2874087816219fc0f5835905ee347c1708d990af20cfc07e80ff067215cc1a18331020211cc1168c8904261bac66c8c15064a02ec9b187b914161fe4589845d046a355404393bd08f62bb2375c67f03d60d6417b8d1f0ae60b842bc847306720cfc1168c891b32084c3758cff0dee04fc96f46f78c462daa375ccff17d60cfc07f83430202049c0a2817d10511b660a28be88d671c443f0467f81fa04040418085046a11ec320832509ce1ee46b9804485ef03f4080826f01050b8617082f68cdb2f441c78c4c86b302c41b4816285ef02c41b481630afa15e4058836906b20ee42b5833f020603f42b983430202020c042826f0cda19fc2c8817f26e2008c27f8045031e0ffc2f582f71abd19fe0f586f686b307ac5cf867e82c715e42b580fd020212cc04240b181620b846af816301fa0404041808508f608d46488455086a207c3dd8b61054a01142b5857309fd0b860f586f88163058c0f58579067e03f419c8573020211cc11680b11906325c63682e106b2021436c847b19361acc95b8c7c8d672ce45e993bf277a164c29a83d707060494646819303de30ac600873d15e50b8664b81eb06720cfc1168c6f04221acc22982e118f914d61cf934e85c3040408193c317a6325c10880fd0106021411a8535106a04fc0a98c8d073e0b82058c1eb06720cfc11685730af211cc0b180b119d2084c22b8103130203fc505857d0ae6301c01383e7161502c60b180b104261bac37d871b89e61c6621b87158002207a37dc5730ad603fc080805d09e613fc4d240b183d60ce419f822d0ae615e423980fd01fe1acc22b86eb13ae1bec0588a488df715ac07f857309fe2832375c0bb18451ace07e80ff1416297405680ab2629058e07e81011ae2058c27ec235010511be08180ff008602ec4ad416399121bec37586d908de1c4494c82070ae615e4238856b067e4a645b0820f054a33fc02285910246058c34886490c961acc27e446f9aaa07ac2bc833f020603fc19c85731b3211bc644822d1626084c22e87b9141626043f58355004e304a37dcc8902021bac36c81eb01fa021423d86f90df51c4619287b88df736742bc833f1b321a3c58987b50f6621bc3be8b651b1a0e7c2c585b30b8233fc09f8b6a8df3163c37bd3730cff15ac33f46eb83d60d6236dc3dd0c051ac607e81010d611a6e08180fd0d361b6c375802b12d200e44bc46eb820603f407f89590072255236dc0fd01fe00a401a802713a51a6e36d80270d351b6e08180ff12f600ac4b046d981fa040425880848d5312242498d9c86231aa41888d4e8d7f30bc35f8bd08d8f311c2958d808d7f12f461546b184d2020a002c579067e040c07f857d068604040c283c117ce257c4cf800513e51aa61888d59071e2f8a353cb650d3b21cc209464587e219146c0469b81fa03fc500803313bd199e1b8865380021fe208cc10301fa25fc08c464587de0fcc623463187e20dc2311c3250f05187e2b58573031a4e2a30ec1fb0b0d180e22e83168bdb040c0808327090a0e0c3be8ad9004517862e3852e802f005c95545dd802e2aca2ecc01710f5175600b93208ba7005c97a45cf802e1a9a2e2c017199916d600b883e8b3b005c992459b802e2f1a0acc01702b1160e00b92ba8b03005c584455f802e271a2acc0170bb910ce00b84328aaf005c3a2454f802e213a29dc017139111b600b846c8a67005c35f452f802e4afa296c01715dd14ae00b93388a53005c9884527802e4b6a292c0171669030e00b80c28a33005c38d4507802e1e42264c0171939130e00b8b2c897f005c59344bd802e2ca224ac0170e29121600b871088ff005c96b442d802e4b1220cc0171085104e00b92ea881f005c41c440d802e160a204c017177d000600b8000880b005c38c43f7802e4ae21e2c01716e90ed64088c3286d7183c440434582a6054467a4335802e2652193c01717790c9600b8720862f005c40e42f7868615f49b882f6862342145f683871ae90bde2be856b080a0d2c2bc83bb18a6) (ReplayFast.packedGroup 6 0x15f4023818306ba11ec0c786bf10461a6a138c27104560404081801b027e350401485931a0a188c014858f146a19b4088422b868600a42c583390b1e0cfc2c9822b030e0bd46a08d0504220e346d2815317e10e360e880fd020226dc41a806b147d0bd6014858f1b7109c62b583390ae60cc49a38270855312a41c040b3870a0c9a014c5730afa0f8c0148d5e80db0744216876f0165009e24483f6804b0094013402999c601b460e83dd00520aa461586031082316a154c3dd03a203f407f80d513ba02ec64840b381aa02cc17a838a8053314c0e880fd01fe035401289dd066a02ec5e985ed18dd009608180fd01fe00a44ee802512dd00a608180fd01fe00ac014895480db0e3403683c1055111be27b8c648783074461484f7078a2ff2154cc0700db01b41c682a907ba0cfc19c834306620f042378cf119b6172c278851888df11bc27ec1d109fa102c6d044fd83a213cc1e2446f98ca312c2e58558878315ac2b985030781102e27b83c48783011c223831680db0e346688d6f09ee01b21ddc48b0621009e08180fd01fe29344e9802712d10e3615285b300890e2e06a937708fd0d66022856b0ae61402199c5cb17490c161f6852685b7122418842a98ad60ce42b9833104e30b142818044845b081c37441d1800a32da0a6c785083105261ee8316823300043f640f3a5ee1d3c21640d787064ef205fc60f0ce502b60028c37185e313461e8c5b14a230ca036c00519a2310c1e28cae806b00142bc856b0159001e05f8345000a0cfc1988271000e26ec6a08005067e0cc413883450af20ce42be8343006a348c67a83951a3222243498d2b04564dc41088aa10b322a8a003c1030202001a01ac10301fa09040368a4112ee00d45534007930625dc00389b881a3164411640bf867e040c1a18101003a061205ec0050af215ac2c58b6f015b4d1c6b384b6810f4a84204406d800a0cfc08180fd066204040f5824104e226e4520897700da001c55483771305018e2bc857d07760f0202ac61705860812004c2c30a29001604386b1010e018c1618045015a139c0048005070615ac07e857d0ae6040404284ff00aa2f3c5e8847b2586015c5f38be307ba0d62031c0fd0202021423d8009000a0e0c03182a917f102b600283830551018e07e8101010608d405e80ad0ad60cc437a800507060aa4031800917b22fec192849500021e3c957881f253637240d08beb25861b245f340bd81fa04040418235001200141c180bd0f1a21cc06b82a917f502f607e8101010608d40318009000a0e0c08187db25aa04fc0118bd0815b0024002838305522fd2031c009000a0e0c0438ab505522f72004c005010e2ad408180ff020202b4031800900161d0c4a44063800a0d0c0438ab5067e000c031817d017e02b43a14063810e2ad40568003000a0e0c6068c73118e02fc05e8d1b070e121468c873b0e9a143c9de83d7088e00bc0038062815b00142bc81030ae60404056811919b203cc09f8009001605146618c6d01a233442388455129d03460438005070615e42b9880101a24ef208cc003000a021c30c92c319aa4b4c1c78cd116c6337a079c0ad010e336407e8101010a020c23d82350fb61e3c98980f309ce011416184f119e103ce21c8cd8817f040c07f810112ae001c4cc40bd81fa0404043808325862ad42b5833f0ae60d0c0be81850b1a4cf4280861d008902b605e92c302320014043856b020603f407f8573020200240058949129602b40558951161a253205ec005010e15ac08180fd01fe15cc0808119001205340058151029225244a580ad015625444a682c30a0206a465689530a820c143958701000a03cc1c3838d071602f43b48c7c817b02fc05e840682c7111c9de41198df603f408084fd0fb5024e3998484800b021c55a80fd02020014961808508f6024c6258c31186e4d8c40f83111b92139c632809585860112049c0fd0202021c0028083046a021423d86b12586046455a8093198e33646768c6d26c60c4440f8877002e139c21a865f028a0114223845508ae19e40fd81f519d20b6c3254093810e040407e8005010a11ec961809319120c4427384f5008a0b0c64f409381fa0404002808508f64b0c3a5811901fa04040438083010a1ac4961856b020603fc2b98043017625544a4895f090a024c04a83770e661cec4b0800f005a00bc20581c909fe01144b18cad03ea142c4b2846f05a20cca002c1d11822320c3b28163010e074466a80bb0c32311c0438ab50232000c0e880050af2040c07f857d00860eec4af411983a2021c55a810301fa040408c8d1b17ce020c11a801b027e005a3b6c4f506211d0e4638c0c8c3f11545c34119820203f4043808508f64b0c2b581030afa15cc27f861f008a0b0c0c7876d05524f0c1bb83e302321d0c5fe4119867e0ce41a183310d36046460a84f118511db608080fd010a11ec9618bd90e8a2faa3b5c44715d51da6043861916c632321ddcb6307751d9635880868eb705140884087810e35023abc3f30b924ea23a5cc0718261d1627983108e8730ac62192ed18951cf666a872b990602ec60843458e560d14691472b828a054468046fb864a1e3a34dc10301fa03fc34d897d0df62b5c01289fe8df700cc01b8a808d8f4c3c209467fa55e1022188c71508710b8698c876d08fd07ce10792f6810f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdb4386cfdf011910ae1c38e128773008400d842b07711b962c284ad0ce51b2623d8d8906a51b0e1f88bc28d7f0fbc98f859a8d6330fc514878f0c4228ea354c4ab00dd1a6e401840e829f06e40a78ae88d03172c29d467f806e003a037c58500de111207ec38126c203f2336c58503ea2f020d4c0810351192e2f783810dbe32ca19dc33b085907960f28293016100ce20b80328c3b0afc3618313040917e61d0837c8bdb151420145b387e6149a285c4b70a163eda2d5c4f70b96149a2ccc243148515fe1218272815b02b43bf4005800a0bb2160c2c1016107162d39370809316ac2c340338066071402444e5815202f414a854b01190a8e27282a30d1d15f63838a668af3106c1f3430985ba0c240584573827204ec400807b04630c3c118456b8cfe3492287d2ff0825142e1229000887710ec32645019fb605447f244ff841e090c70144fd828e37ca25bc24104863f1a259c3f9017903b607680ee88e32b7c8a8916f08ba3f8a237c2151ce511ae7eb820f21ed0f0623583c114da27ea235d2132446115c80c443388ba39ea211c423041e08548f64423a07a084480543c1a03229b481743b5876a083c53b43b5a01a0844822438da0260844827435d87ba47321adc0d50f1503fe2a2851b08c202f407f8b8a8053021404684df00510d669c384ab02fa0ce206dc5c707e6036c1ea416982ca05a40584349869238d410a8df4869308441078e00868b183c541434388360eb41b1433f8a960d8c20d822a867311044df84448663182c234827085eb0eac00f42df89a612ca162c4f10a4d09f61f8833284e309c42204279840a080444c82dd01610016002827c84e300142114231800a441a064c005019103c600280f0845700143e140f9800a03e2083c005020d0746002846a833f00142fc418d800a2b320c4c00505bd05f600287a0821300143894103800a1c3a080c0050d0103fe002870c81fb00149c140cf800a15fa05ec005069102c6002823080df00141c0854526c2110444b86e480db18e426e85370d260974044406b846a11ec5b2405b8b9613c402d406384d24e0202cc3552592103a022c0050a3611c4254936114560e0201ac08500530a540544025874226b2003c58f14f900160e880050af215ac19c85730662018c00384bb004a140c02282c5030600a46c380e5077635c2014c1d10ad615cc012850300c615e4002800709760cc419c8045058a060c354802919e233642788310805315ac2b980250a06018c2bc8005000e12ec1988339008a0b140c181d10d520a9427e8029000e15ac2b980250a06018c2bc800509760cc419c8045058a060c15284fd08dd00a61988339004a15ac2b98503008a0b140318579000a001c25d81d101fa03fc08089cd152228c40358b2f03ea2c5402c8c2a804b001c03181d1004a33b466a849307ee0fc461840258052018c0e88025092a4abc01a8c2718be326c05d806c806b0fac1c180b1004a07442498007000a00a40378495255e00d423480630af215ac25d833f01fa0ce4198810104661c2413a8109106e0ed2037c035088e001c03181d100de361c6b88cd5091610ca037c06303a21aa424a842d255e4c3c21a8837189500d60e880630af200142b58007097601bc0388045058600943548495006a02b6957883680e3185421e406f800e018c2bc80050ad612ec2b99374804b001c66a873d00da311a003c0cf00520ce4198817d008a0b1405e80cf066205f402281010052040c9e182a5000a018c19f82750686001c2c98025030a04f40c48125040e1c440f88d40806b018c0e88c3d18be30c49cd8c4a804b00a42c992f0800f0404014810327860cfc1a181870672033c1988045058a0014031827503a215e42b5857d0ae6222409d8271015a01bc25b8035031a0d6c0cf83e7000e009406a8bd880df01bc038417d8ad615cc28184ff0c2a033c080802902064f0c1158586819f00a406785930b0e033c01485930c2e18641ac81f925f1033e080802902064f0c03180050af215ac19f8343019e12dc1a2817d04f20bd4037c06f03a10d162b580050af2018c06784b7020200a408193c30afa0d0c1c08b6f142e06e420142798ad600142bc84b7020200a408193c3067e0d0c198827902fa01c417acb6f04e30d145f68bdb028e2f72038c1d101fa040438b406f84e201c4037933e84e3074407e8101137a01ac52340cf84e21864014856b067e0ce42b982f5046611a406742f5805218645b1810102064f0c0318005067e0d0c1988509009609e40c78a1684e300a419f8339111208cc38440958586356c384406384e2018c014833f0672025417a82330b264c9a17ac8890051025613880630e12018c138856b0ae613fc04a406384e24c9c014858b067e164c1a182710c26163c19c82330402099c0bf833103a2040c07f810100c64f0c0cf835d05ea33d46958c7517ba231c10a809113350bd6014859305ea34121aec0290b16369217ac0290b260cfc2c7833904660744080814717e232446dc8091042a26da0cfc0290b160cfc2c9834302fe163c19c823303a204041c640638052164c19c8343033e162c19f82710c26163c119820104ce05fc11a85b303a2040496f806306ba0bd41c6cc01182e30346048c23179e08540a38091136d0d762b980290b1e15e4239857d00ad0bd60228029000a) (ReplayFast.packedGroup 6 0x2d607a80f701690a2619182890d9e18aa16ac6290c4a0b5436747038e061c14312466991ee19a247ec3870ccd23de51383dd0b0a23dc6108327062e00041c18447101e0df41f683cf09ce110c5a98a8691ef289c1ee88f691f3172c2e4927891ef32fc51383f10a5a0c5c00088f5101e2a1c218c431079d23d62c2852d1b160c5a479ca350f0a4bca478c7270f0a161408893310fb519a677a85891dd114861328278852f032c29081e885171864220804b0c920a5c334828a91df081c6b681f48f531ea4100406b84f201ac03746b18b0a081c5b886b0896b135425a48ed82d204e2475c585052a0a6c10048e98b224eba473c58504ce32b4472c191019e080a471d065219a0f147a248e18b1e162c4ed857516f11a761338278899719ec34e865c84f30a042c284cb04f1237e1a08abd04a602c246ec3ef17ed236e30b82050d82080c17482910161236622b8a0e91af0e7424c837e80eb035404880748127024c00848d588ae1c6a469c5cb0a5d23465b58a5b17410f8614f83e0919f13cc27b91e6919b04f45128a17065e09d2465c67b091609149498b9c919317dc2cd48b5846a22d2156c24305590c0606a8300918f051c45e8a3491872ac42c89222829b053451a48bd8bee1e0a45dc3250b3522de2798b50915b115c456471d8b0a1c72458c243028e0ab61568b5e915b10b43a78cca8e3b2f94376871d06891b1e27886c69157054497e46899b2a090c09f865d0cf2170a190c6890aaa19cc18983209137084434b46478c8e193426e92a2907f19ec9728b648f530c24102479196fe0232380c3e507ce4dc42918b9a8d43152c5a441af8d4206bc36746b58406062417840fd81fa19da349c5910b0a09a417c82f1096219cc4f7821d0d251a5e0a9811081bb1c0406e465b87e61ea230ec4570ec9045603481148af3185c30e45558c0e4b0228ec51d0af106560d881948a7b162498b451385c61ad220ac51d0f210c662aa831885ff2d9459d867b1b96189c32d85a5082a144c17f84c706ea103c2e8853d0d2e2d3a2a0c18703020a4c09e40dd81ea150406e4315862a0c3c041454d8a9615342f746c78d8e10e23c9c213107d1d2610a87928a17142c808900b1fba3ee43a48ff0863f0904121831e88b7229c8ed845b228920fe107918488df226c41f846f1d3522a67bb83dd1cd118ce3198fb88a4b111c29248a7914e083c1089028914f37047f0481182062f522b6c209041a15b238fc8111ead15262a4871e907b153486a45018d82151c35e44fd89fa20f428048119e563d4478a809b1ea519d685283f11e490ec61d893bd09be00722dcc21b04ce204225dc6190ced047e2a1811f097509b6279852a817f0be442984b104de0db4508808d0b720c5433a85e5017d096e136825b0161228610f82230161223e4478d82913707ac41f8213042239ba44ac7eb262626ba446c02311030a6c69d487f870e1afa43ec16f023921ee1ee89448f7f1fb43c287e725421f6c08882350f7d21861ee84c28267090409940bf90a612c405f8c550ce9215e30b86e8909f0e7c2c585bb09ba14d21a1c39f068521362c7833085430a849a3483d828a054c7fc46a58d4a3f1484d845521591a963528fbf08ba4252352c45708a63eea319c20f042a4232316c4b71f7113f66fd84fd1be115b63808d1486071c041818539080d07160e28337067a18b4349856d0db918b6352862d0c664d1a0e2c6a50c5a07149a346a58c5a20f430386a490873f8c8198211201120fe7518a611d8520f641e86a5a6e20cdc352483d8c66161a316c83d107e1a343168586907f0cf49b8483d8c66071419e868c8d6b1ad445b48398c32099440882009067159c2ba84b4905f16346b34829a59e0f3a411c2151676051c501886a8c3f0e1430f47cb828e28ba07fc8530962184452986a9254a03fc3e5481d809620461848514901711a45f94807a646166a338c6730ce20c349974309850204f46e983088faf0fdc18b83c70a5d1f56255802915d51196251846501791a6e34d8b3a8877182c35a843a8fa34edc5aa41d1841e4d0a060c365018210940e847cf8b0a1e361c286c916a90d0e2c5837f06fa0d0c2c5878c85b30dfc16c837c8f9734841ac83c28f93163c234836486df0e1c98e836f07aa11ec2738353088e10fa3e3c49b013e022200ac0f701ea00523e2c5cb058912ce09f880087f70fec25947c38b960fc416247bf840e291203ac4950eaa01d23d8c4530b9d1ebe2438b9106ea33cc3108dc68f5b091406a823196ca01e43ae88768243161409d8123027208c409047ab837a2b1c189813c85cf094c17347a98b922b543d147a78aea4d623a5c16d0e951e8e2e48ba686030914180403b808600ec24a47a189521e7e222879d88820e049b085450a36348405e47998c2212a44164793841e478c22a91d087c7138c26f85750ada015c1f147918a8a106c05e478d8a9608aa269c58b0d9a2e6c9d9862f09a6148c2a5834301791e2e1cf84a906fd1dee32b862883130c1c0928123052606222f9c4dd0be51dc626e855c8ed3083c3ee44358e2a10d23b2c2131b7a352a3a5c13907661d1c00f84271a4d035e22380d68e872fdc6018d828e7b19ec956840887a30fcc2e483dd07a107d60fa81f719151cae2e584f70a311c5e13082bd03f919fe33f812c8e27090c61f470f84de)) (q (ReplayFast.packedGroup 6 0xb542c28145050e111c2208a5308f63bdc572805f0ff2090c1164287870e01dc16a814500223bd4343835304221fb4116c8f11d7d04663758e7a80ef01dc08bced7070a004407bcef51cf60464582407780223bd403b838301ee3b84116811681ef03dc77b801106d23bd40ec806f048e11ec0e9cb6503970c9443a407781ee3bdc0648ddd06d2004477a837f08f6072c77081d9048e1d045b2813f10ea01dc01041cb80223bd433d858508a621c440b881510de200c32f8b3b046a090c10381ca81ef004477a86251dc2074c1c1871501ed074e0088ef503a608b640a92c9160a39ea0e9c0111dea1894770811787fa3a5207bd30506fd03260088ef50b0a05441ca80c90f1e1e1c99187eb0ffe13bc3f285a5088e3b8433d84410f9e3bdc2548ed681930e540a880110696165c2ca8ef50e16032475f8e7b08ba262c58289e51dee1f9c7438693255e1cd44068ed713fa003c2d185d70cfe074a064c0110696165c2ca81170236032461f82350e1605440018ef51b2a090477b8e8703b603dc76b4117987e08d40a88597002216141008ebf1b2a090477b8e87022e076e45785371b3d045e0088ef5187e08d42c282011d7e0324385839502a2000c1a585970b2a3b5c1de8a9d022e03de0ed93230fd61f3c07b41db83421ee40f88131854a0642064c39500223bd43588ebf042639ea008c61b14d619a460d8c1f019237743b381311d6208b400841cb84023afa008c39502a6261c20c84090e721e14393880d001e00445c68c3f0b46072c14382d103b60bec392422d86960f941458369045a186c0648ddd02623ac42c4859103021d9c1038a6b0cd2054c2c285cb0b923be41ab83c907721ba475f43b98c822aec0ec8ee086af0e5463b8ab9155e1f9c1bb87352542203455b800f0cfe2672145c22d0c3603246ee81311d6216242c881810cd20e54535815306963b5c1de81e30a760f941e38aae845b186c33481311d6203242c48591030237741ca8a6b02a60d2c1168ed7077a078c1f28aaf078e39f2116c47b00de3b8430d866902623ac40648ddd0b7a39ea098c0c91bba1d9c53581311d0e148430f41318c3619a40648ddd14d6054c098844713ca39ea098c61b019237743b382070cd229ac1dc8ebf05163b844f88e7a819339ec11680c91d7e04c476b861b0cd229ac10783f906ae3ac40a38a8f048615a47438ef707060be21abc3f9046a032475f81311dae29ac1ab813b03b204fc4798ee087f3032475f8a6b041e08b40988ed70c3619a441a938f25323b843da87b900de21bc3f5847b09520d4c6278ef686af032475f8a6b041e08b40988ed7046a091409d8ef7027e28d42b4878307062d6c1bf84a91dc108b60648ebf02623b5c535861b0cd216242238e7b08aa083c77081d900de2a3c2548eb11dee0fe412281090cca053c99b40c982620324758822d088e15f43418ee0845b39ec535813101923ac41ab857d1dc2186c33481470b0a173c77c822d02222afc3c1877d2626103c1e4930c8afb186c3348ed714d60764037828b0952081c4828ef686af16142c4834b0b22306410082350c3619a40648eb114d60b660a380168193148474381311dae1a7477b8e7b07f20d5c16c80c90afa1e0c42f8ee086af04c476b83f9088e11542be8ee08193186c3348a6b02623b5c2908e8707f21a7477b827904a6097c11a85890b0a0b642be8ee1091636ac5c38817070621bc1bf865f06ae2a6c2cf8111040e080c32482e311da05a406480228afb09e4129825f046a1a7477b806f02120a2c23d8ef9044617541288ef285b33a1c77b81311dae348416c838306a61fa49878dab1dc215f403742d99a420dfc16c857d8946119c05e43f9874a0df41fc88bb1de504c6535861b0cd216141c2857d1dc204c423d8441088e39ec1a987e70fda4abc3c287bb12163ac43b48ebf107216e474384931ded04c630d8669070a04c422387d0826315f47708a6b0262081c145861f9d7e0ee61078e7a8517161422185890406144c14541318c3615f4770861f1d621614098866914d6044409f813b027208d41dc8b550fea4b8c94c8ebf0937094c163801a877304ec2be8ee10b0a11041b485890696126c03f83b88263186c33483850261187e30d866914d6241c9e78ebf0482090c7438a531ded15f630d86690c3e2434758847d090e15f4341c4551cf515f630d866914d6051c1c28c1b0d3e0d4c42887e70f7e0b44950880d1d7e4d143ed85a50b46082417d857d26be1a0a486c61b0cd229ac4868e87070a148475f890f090e3bdc508813f1cf611541078568921f186c334861f8c3e39ea486c3850abd242e535861b0cd2241c75f81470f9e1fb43c28a351cf5241e0a388f10f7e1fe43e74905828e091c51749039142237a3b3ca6b0c361d9c73d48ff952e3bd23b3c6690d2e1dfc39a92af02a616144c78c0b088e1154770844108f62d340ecce870d523b5a00dc021003607643b34895841e22542bf8eb0912b28d409f820f0fba04e40dc87bb0b8a3bca147c28f05d20d02382ca4b0e090946058827f036a04e40f282508fbf06e434e8279029e2b1c382ccf7070103861f880e086b7069c1ad88668e07035424480788d0b22542064625895201ba191c21104e50b5677482898b1a3a8207bcddd1dc20e1c3f240f58e060f646be87df26be4e9c16a82890d09) (q (ReplayFast.packedGroup 6 0x2b2408b82d4813314842c2816101ba04ec0ef885880fb08d441f40798b96103c20c877d0e4e04443ed8207046a012a02fc5cb083100de2c28203040a0acc148832b046500467348e95013a3afc097805f002201e401b8ef30a5609b420784e709ee3b8440180df1df2002438488ef1ded00de03c8e951cd2017c2cb810b025e186c2ca809d1d7e004403e8ef90fbe13dc7588147130e149c0d08039006e0fb42f585f90bde0efc0c088b912cd01f6097861b013a3afc2c282c3040608146ad82350dbe1bb42658ef680f3017c2cb810b025e186c2ca809d1d7e00442c285c90b963bcc77c82c3040608146ad8207046a1b7c3768ef70cf61974436877d10061a5c59d86271bba111c36283a106c21b0428e837c80bf04641a586690c36042c2ca801100be01f477086251dee026403c85c90b96111c7798ef90746042202fc09d1d7e017c7438119069619a430d810b00223ac469e869d04f2377477b8235020a3b84037847b097a39ea082c453091610d202fc119013a3afc034852100be3ac2008c013020a00447708ed70cd2046404e8ebf0a423a1c38a8a748023004c00881070332099c77b419984f2041a008ced7020a004c00888ff1dc2041c33d848704f208d45b286a7172221d49898b1880230414009809d00220e140cc85051d761484742867b070a124c1f587f510e6070432f4199870a3b0c77285210abe3a22082c10503323bda168c48d080d074e2c293230fd61b241b941cd86a611ec3b541c1846a09e20ccc1990026027475f8ed70a423a1c24981c11bba194c57241c1813a3afc290834b0022042c2ca858517762f240b6849a8333041400988ff020e14847438ed71d9a3bdc2c584931dd209e411a81d2820f027475f4105802602742dc8ebe80273ac476b8107020a056c3c793230fd6004c3e78107020a056c3c3877d028e23fc5b58e7a8027041408382dd1dc2041c08287cb040e056c3c79313013a004c4608e871662121c75f834f1ded004e083810502b64a8420488ff0f961ddc16887870ffe1e3c99181470c4216942d08389039a004c1ba85d10bea07044314013820a041c3bb815b0f0e1ffc0a387cb11fe18842d081cd0e0e16941c783890896113c168848105ae06643d2872f00262f3216ec15b0e4e09a61348418820f04140838eb0850f0e1c6ed4107820e3ba42c58ecd00fa3b8404e8ebf15d6111c03c41079dd2162c766847b00be3a542ce8e68820b08d41ab8eb11dae3ba42c58ecd00be091c77b8ee90b163b3433484331dd2162c766807d1dc2027475f810508f6162c3eb8ecc820b162c766805f00d21614100820505ba2bac22286730976111c44085f30d160c341438107016204146ee4357846a0d5c2c2809d1d5208141618eb5076f172c3cd4357846a0b5e0a3809d0b0a3afc100820717d109a63f687f90e4508b61f8866681ef08445f440c988a600045ae409d813a377407b8eb1045a0b540648ac8845b02746ee80f71d6204bc0ecc2110db106ee1088143864a1f8a07bc09d1bba050c16a80f71591050e0978211028608d409d813f17d1050e191812e82333ba42c58ecc813b04bc0dd809d1d622eec11a8118813b06ec2cb809d164a050a0ddce7b02863ba40ec8eb1025e06ec09f822c83b304bc5288077159106ee0a18069025e16140ec8ea102c2037409d808f07c20b1c11a81bb1dc1076637b812e8287050c73d81d906962b24134813f025e084c5f44269825e08b609d82350dd5076673d81431d0e04bc30d858503b216540b080dd0276023c04f807f046a06ec4168ee083b304bc73d81431d0e0a240b68bbb142208d477b8b130f661df444a41439d62017c5648ecd0b163ba44638e7a825f23fc0088ef481ef0e5453580f681bb4aa40b0801a813b0b54108866881330da40ec824701322b24766858b083204bc774409986d207642c2807705aa3ba403c8419088e1c9c2218d8f09ce051429386e71bb901e602f8325000221dc24a8755062e0f641ed87ed06a6027403c8ef700fa3b843eb809880f3091c20686610cbe01e42e585c9099a037204ec05f00ee0b5424a92a11dd211ec04e84931b1e3b5c0a286cd1bb9027600087ed06a613044358317013a03d62e58e7c813b3bdc03b807d1dc20f6c02f80111dea306c07a848f0133189476b407d80be01dc0088ef51836114c0008317103e1fb443583db1b5610dc4388ca30fca14c426080f480bf004477a805f1dc2114c74380771dd20b542c28099013a37743668e7b1dae085403e84871dee0c943dc88690c5219e4339823504d22d7c75f409d80223bd402f8ee108a601dc16a8585028a0a1c76b837f070615a41a9820704221f9c6948ebe8133004477a805f1dc201dc16a847b1cf601f62298215108e23445c388710286051440a874d0efa200c03380650f12353428b82d7099e02643af93a70b9e1b3a02fce8700ee0b540858ee900223bd41a5858503b2017c6ee8e7b08ba08b475f807d046a1f1c28a8201105a0b7423d823311d605ec9dc8383004101f60088ef500be37741168ebf1cf6117403b82d5042a1aa40858ee906961614517813f06ae0edc416847b094e4ee41c18021013a1a8c03e82011b7e08ca1dbc58503be0edc01043578b0a12b44c9828b83be20b2116c0111dea0464008834b0b0a08d412187c71dee12b4416405f80ee) (ReplayFast.packedGroup 6 0xab68958661028e0ab4879468da25a004c86886b10da61b9c3678b9b088e2dcc895910f21e6121c34646cf8d9e1b9e2c593728da7162c26993730d9f2dcc8958e13028a17441568fcc8d8f051428946b18d3e446220dc41b09051a7e2c58d668c9b172c326469d88aa16f234bc6fb0e251a1e89785cb09e2103496c8a7b1d2919ae23d92e08c9b121c363457b85b21e6a009c01306a9154679983f110c23a4a29bc2a5087f064c0c843558a5e0b662e5912e84ef4ba4223843e83a712ac29b4013a20644b40e980130aa243442bd82d921ca4384229827721b619ac39490dc84ef114c30b82c30406081c13b8e8e85b343442bd8355046a0b622ccc2350c2e0b0c10182070f950d5689184530d0e08d430b82c3267a080c103806b07ba0d5446287e703264a8462c81908af715a42cc90e28ad31a7499e4277a6560f742bd41d38026154411a81d321ae439c88e91250c2a051c6b387cb0fb6081c3c7870926461fac13b87cf0382444a0e9c0130aa243440e985690d2e437a2b4c551002643440e985950ad10a361ee85191b460a322b4cd6722364cf4326856883a7438c304861b26e61a7413b91190382074c887469d8c120b0c1018207052218fc0fa866d04461b0418980f10162139c0c881e1032617ac08983ed0f064b6408c4699840e1d8a34bc5951acd1a4e8658e8d08e70f7405940138026440c5cf912b0647114c2de4013a206438c88c85510d2608d48688b9f002644ac19190f28027359c30a8235051e0b0c38486c1040e139c8878f3700260fc41ee8a33145e20a4709813f08f611ca349c69304ee05f488c4693a23205f415f467384ee0afe6b382c3057e0aca2a8c551225916f62978533062d15462a890e30ce6434402a9103221e121c87982430b7a3f52346c211122d19ce881867321a21a342ca80551ace15a2346d0d10c3601549b9910f2232074e3348147070a074c3c78d9503c60fc47964569a21a445c88d90ef028e0e1410885688d0f448c330c66121e11a0e0e987828ce7434402a8b9f21e644ac330c243064515462a8912d0cc2438a335c45304224cac5ad88688cc3434402a8599a24243cc0a385991fa9195e0a385768c9b19341218211106a051c88b8d670d522c9482c464da1e243bc6b386a920aa241410a8fcc8aa32e7c2a8864d221244c4229865382923a5a326d103173e154486890e300aa44ac22990f3266a1cc22d0c5c90b4115465cf90d121c64464895817d0012416c2a890f28c8f05142bb464388ae084c9d1427984f24cf231ec1950a8118b60418cab0111188642984b10896154c387456b871e15aa30fd2a90bf3062c59f45f5a69a240a2f8c61304ce1ea2275c8a102a90086010809f05ad137e2c59326876315d41f342558b260e845cb82d7093e0ec426f837b04aa13aa17fc1110efe1e043be92af101a21bc41582fe81af164c95880d6830b200457e81dd030a0a4c97c81fc81af164c47d80d71a49174622b821516d6234451787810cae20822e1c24304e60c94103878f143e2e0a17ac17719ae2ee417a45bd841e115451e45a196b61032289c6fb1b290bb630c8591044a0bb428485130c8d167e04780888afb2ee42e14473830618642be861908e620b22bec021253a20b22b4cd5726a604422a8c2111649150e2c493ae883712a425184990b1e11a420d839b017914ee59080b08a6f182c3ce89f88a6318640e045218c321a6221dc883252d06ae2c784691016120c3268543087606aa0c4c04b0312142228ec6110f41145e22384e7087d141627c81e889bb02f41fd83a506f90dd61f6837489b71bb42ae84dd0975135e38486430b0d0c26184820089ab2c6420644cf95960c4221fc4ab087d0ca619483f307e248ea25bc4b71ac618b2076c0ed01090ee62a883b8899b0e049b08433880617b421944bb8cde2d2c33b44a7895600d214ac0a901460a54985449d9c42391c0a38e16889712c404641018b1e11a4241810106bd108615781f0873b0e749d985f90742007c2c2842108960d8224dc6190f3d123e0378d6688e7136c26a8aea889f158c2b2847288971194408833906f10e76230839d06c100d601a808c886f1b844474433888a10fc30588828837163c3058f0d0a3e202a02bc3a107d62e5c1b080570b0a204a203c56f0aea11cc1cd43f98d8220f435d439b87360d9214ec29d16cd0fae1cd836108362e52114c39f0f91029642c822901490f664518b12878b091413943bf8b920fbc29343bd9d5637640a88eca877319ac67243898b6e18f21bac70b0be20baa1abc455062d0d3e1238b851a5e198202cc45d00b10c36229884525f50bae0a885a282bb05740af80b085cf1cf465e86a685bb1a3c15184d701110b5e1b282eb06c50b560eb92948513185c1448514857f185c15f85150a120c4c144c66d1ab5070635484ab270e359c19c4199890e20da097c5ad166d046603583dd079d045e369859481bb0adc06e41078aa21bd206ec2e5032102860cd887c813b16142ce939d078902662c282b711c901de0d882b7016101ae04e801105aa2b240978ebf1d4201dc75885211d0e1a7413c8ef7046a01ac04c8ee108a61272035c01115920b546ee8395025e027475f80771d62037434e8ef70cf60a245358ea105ce1a342908e87069639ec050845d01222c144e587e708ea21bc03540dd8022)))) (q (q (ReplayFast.packedGroup 6 0x43f42579057091209f479744afa1fa128425791048ca7194c885463984b6041431c83ea8713050c1088b5884b7041406183eb0712096c33581b906da10b4987912f0d9e416a134c00104d1096e1c48369020a0fac307866b0dda06e42ad81951442107c1ff854b0a8a158435d834505c6096a335c75f0a5d16861f6855a871316841f5810521a217c41c446538b96133a2d0d0d1018604141f58707221e43cc40d85a1173e44aa2d0ca5f0ebe1682082c0c3020a44b4243852d1e6d176624385d88c030aec4764105a1a2443c0829102899f133c29345bf8b96076a1c4c2d90ca5076e3e2840d07da4c4c3358380820b030c08283eb05b2076c0dc8ae901161c142ad85e907da0e241bf847b174a44ba0edc1db2251073e0b68bc90c020eac3178589039e16fa345c3dd099118863e28acb25c10ac6278852a820b030c1f581050c42194c3af90f315d20ac40454653a1e61686390820f1fa9076e0ed85a08c43015499e85690b2904165cf81052256206c8794105973e0c24895845320b60414329446b88d61c821d1c26f0c41030e88c83a30186234c88540c387461b9c0614551864a083c3f142b1827e08d42a8416784ce0ac40ab85150ce20af434580b100ee059c4ae470b841e1c821d1c3eb01860e8c31cc7070c7243aa1fbc3f7185a149a31cd0c90c72050c86443a3874614743854763870a1e6c33383c7064d0e8e1f5851d07451c1e13380548187030c88c457b91a6447a184c61704ca0c244c640c3818615ec86846b1829e022c57481b906fe0e24349c7050bd1026612f82530372022c04c825080fb04fc03e40c381860fac349870b22051a4e6b385950206434428286150382225c03784a309a21d7c3cd44d18372137446641039ace1854161870900124d3438385f50c7e092c0d8810284ef0fec13f40f9811622d457440cf819e0642061c0f904ee030c26890fe8187440c13b80f921a20fac06188d32265030e16c912f0d261ac42069323018644a40dc8bc91e6e1c5470940c387de030c4fe81a11792384a358c05f0f0a1eec87686b10fb91a4e16c86190d251d5610883c48e530844390c40f08261df497187dc8e2b0fc44fe4277a23209dc89646cb846a09ca13bc277220518e61078fce8c4717dc3dc427787d603e486882d90a8618e413b912b21e644a4108808b027e3a5408883dd10c909de2a182d908264b8c2e6863904ee188a31cc619103a126c11a870508f618e489486578372012604580490bd118e62ea912e84ef12ac9c389ad26c217b41c182768857221420440f981f2440c1f583a38a5e1d7c8878f37037208b45e4842a851f359c30a828f058600249a68525012a1c84081c5010cad03e686883eb173e44648968639074e05f430a8d6700de128c32d9129074606e457481090206289413a80f911321b0232dcd670c2a0a3c004934d0a4a0254390865791ce022a31cc5cd02fa14942e4841325c6188e895905b173a43ca292c28f0e1207d400444af87de1f12190c61106410fae00990e285e3110412ec6390ab9004e32d871505e2195c009825d21a2051c1f585cb21f6188c51a8fd887d709740a3840f0efa43cc0a686cb1fad097689191270b9613c42368fd280270bc4009825d07d643440a384af221e43cc096877f146a3f52096d2a1255e1bb43ed812d046a06842b08a930bdd12be3af84092542051c89492fd1e6d0fae38a912084bb004c17886570e2a4484868825d268e04bc3b1425d8026097438a865b05e2195c89090d10ebe1ca49a083a108f612bc1be84030a4a0faa394c40f0efa102495087292256226c7094729a1ea38444558f2c8caf0974003801285e31c5400987290cae0b64204840f25421df489090d1028e0bc43ed46578c260b0c02a9367046a356c376875f2242195c868472984ba1ca4009472f846a0152372c41b09521cbc25d465ba2320d543aa80130cb61c5486891210dca1d8e879912b14a2416a372c1470c22294c25684db0ebe161c03687410dc91d7e2e491288eab004c3088a3904b912ee20d84a90c22037c220846109764a5a3a6c4a911ae4d8408180de8cb7097400987292232196c1aa4741846a15da25dc5470975196e32d80128e5f184c26d8aea8e53163c993471584ba004c38a83548e470ecc01046718c2619c410247158b164d1a178c23514360bc212ec25d05b239f2373c6e721a11c3e9b18ae68dcf0b643088693851a3a522a8c6451fa9134688f910d0b961542190c4a90642037a12ed10309a216f40edc4551fa904be25882f903b6157412e812e89a3446426880130d261b9c880859921d6231c7e746e789a21b9c385d121221e0e141168f368e0f1c2433680548b33166402a4693a192433c30785870c4a1a4a268c4d1223116b625882f90b5a1572268c4d10b2e004c8688d670cd2196c87982111cfa17248948b2504e6416c11a86e9895a1582341c3870d061d6a32dc60f051e0b0c04a86c10dbe1bb479b84e72252069c32d46e780261b4e3128d6689a3004c2c493468027004c871431f89a20c7a367c48925c11ac61078fd08027004c1aa429b853629ba346c24302a215da330ccbb0c81038e98480e3109e3092156c4870621004e896868d21a2004c44482ad1112185c02a82c3046a080c1038d5b0dbe44840a3912b0cf6197442e886c867f4d041d0833f06f9) (ReplayFast.packedGroup 6 0x51c39e4257a68e001c5bc87a711c1069e376860f068a1af428f86dc81ef0a949e84015a4121d1c7224011802a3e4412b835f002200541b484950a5a4a8423d80f7034e1bb42b0855d046a4a6c0d08a210bde107c0e283ff0a8a0daa0d3c22d0a5a130424a8d0d26c6215440783f10682069c60786ce834f495c0d385c90f46176c01e84ed09d20b4a1a0d1e1181e477207bc52d08f6125495080f70ac2157411a929b034228842d3934681ef183c5b18597068203dc1cc8241215503de296847b0802183c07b8676868308b429684c1092a34349b18855101e0fc48e491e1034e172438787a30bb600f41ed84ed05a5095e1af8011002a10b424a8599045a1d64950838304ae0b0c02a8063046a42a43ed80d500e604fc6e2849c84af14b423d849525420da423e86ed0ac2155411a825704c64a6c0d08a210bde17ec2fe83ff0162158c1a08c71057111f602a8401846a0e6631b925a84f709ec206435f8f02005424a92a106be0e648ef8d95028e49521ccd25923ca231c81a435f885a4b8c92f91df04862d7c5cf925c81ef22e40464015802203dc24a8399002a39f42e48fa106be3e5a00ac42d0ede0054192878f0f064d8c40f84f3055a3e7463081470b32056c9a28be9021e3db411b823d038608340f685571076100405c848127690e669b1881f073239f430785c910762d8c7d0847b1eee1bb41fe85551f450e6627982ad1f4903de0088001092a1fe4407878101ee0fc40cc822d09e600e41c183cf07ae14cc223834d07321f2c096814706c2487221cd1cf06be472a1ccc36124490d7e0a3812c81ef0044216876f0002203c3fc84950b2e14b41f88199045a13cc3ab80150072120423e8383079e0f5c2998411088e0d3428880f706be358491087fb025a193c0a2839886bf489407bc58b06bd00e62798158802300e4008923101ee10e48ef9255028e2fa4108888924b910e607b86170ca6495207bc58b09a64cf48ef8e49028a0c943c793471b2a497a01cc01100723e143e480f7064a1e3c7b38f97028e2fa46ca82111f4a001c7d140f78f920c943c787c71f2d00e600886410f9210e401c88891dd23afc07b8ef480730004407842d0ede0c943dc878f0f0613cc3e588890f9e051c9a2810f0342064c0c882a5016e02e40158039079d1f3e8f4926f0e6211dc93890b1025e4d1a3e5c001101e1d5c192878323e649b40a38a35208510e63e48617085a4c3c2798599058610e4101847b040e4d0436c8e4c8c8300443e787cb0002203c192878f09e61d5c92091d7247219040a3847b002e365411a856124891f2e3e787ca8fa3356c10147cb8c2e0b0c02a8203046a081c3e592388f9f0c943dc858b267a2e7c9a391d7248a1cc4921449d824e051424e47c98e36111c29a47c7828e1cbc3ed4781864a1e3c30b82c300aa080c21fc235040e4a6c2c181a1087d00460089213085a4c3c90384f30f8e47343c0921d118e40623c0cb9f0f02084491147c7885a4c3c30b82c300aa080c11a82070f021f2c90e4781887211ec36687808f8b22ec90a40f7828e03da3d9c0f103211d265d68c3b18ed194e16180550ca6080a2b4c4f300020c9c4078383079e340c18844d5813642e220bc43f0b050e5e10a81ac80231ecc26a80111dc20f7419383830002203c1cb83cf07da0df21cbc3dd062e0c9c242873b064a1e0c27684e9205e02ec683802f01f6105c1cb91df118e2e7c92a4397898e366c3a487fb0c9e0e5a008c5690c2e00442c345698f6613541ee83170002203c7c883d10782496c1618055267a1c742b447bf8e5e005a26ac42d261e1ecc27984d5261a39ea26ac001101e10b4987832509a90e5e36c8a2d072d1ece3d984f3246113561ee8327079e0e0c1f68cfd09a90d5e1ee83568f6710b49879025261a48c23d7c2410b391e96021838f02a21e8648084848f3b090c3d7478992021fba175c38f05d51e1e9e5921881df0cb407747818db238ea3bfc12709fa40fc096903a8eef37ec373903a8ed74f245ab8d24849b111c126476989261b2a2bec57d003d127e24f809f01d912960c984a48ecf427c6078f1a894b081c2c1443d894a220c21e46e7828a1bec97e46cf918e40c2365c2470b391afe21f810e81cf1f0449380e680a3109c028466b871e1afa329c207046a1f2a1ecc3d91b161d9217fc215028e208c6c582fe894f17241f783f6829f053c9a0446b84221aea09bc187026d041e0dc8179142e2f5c0ca810725cd0cae46b9387004a129c5a081d4860f06e444f8ae9144a09d41958307168d0fae1f081868187030c1aa4389892614b2061c0c307d60e2423590d08c730e3c11643898c72434406183eb0712194c44481bb0cd51aee3658ae884f74c8c96c827a8cd744c488d91110b4a3ce21c4c3eb0186434431c865306960e246b346538ca619ac87690f921de121c2968f2c8cd719ac2974639a1a2030c1f5863908d717c43078b6314be1d7c44486bb037611aa35dc8c921e918e61f580c3068618e4297866b0f7a1d7a335c2c300aa097c3af8ac30372033c045465391120a3c8794639a1a2030c1f586390ca619ac10880f90ebd19ae444912a8ca71e6c868463987d60c2487945a5890e14b2150c889054112be5db840c84fb19ec0a985a484b7323c2328108820b18540e040c387d6030c217810504b618e4057910b0ca6)) (q (ReplayFast.packedGroup 6 0x4406140b58c1e1bb45d181a680db13cc1df4045870e00042a787ed08f636243b04011808a0d0405a8011008a01b434f8f7680db0d2c03640b59f2e3c2c0a380b481bf06a429240298c2a4a9425584fb088203b4014936b065a2df205ac3250f0628d47b3407591763e1a036c0450022150c7858fa31152180a02bc6d3057d011602b8045002218540938001092a0c943fc92a10f0601d403683f102b620dc31883f708f617242208447025213f43bf87db02220e3c11a84ff0ac237fa036c495254218540368145016a2874463902503823f0205ac3250f0618542c38a350222084450c406d82821254950806d143a231c6fc8def01fe380a036c6151c82394407f84a90b0e01b42208e4f04ba136a03ac4952542015c022801100ea0fc405a81450bba1b643ed8207046a2af48f44075892a4a84022812700ae0604008861501be05140f181f3047630fc11a81ab190a18540e08495254230fc25b879f08f601d484441ab864a1e0c56d8193092a4a849a281a1140a081c39a845b032206ac8e38bad1d7108ee192878320162dac17d41f3828a1efa0f1c6e7028a0c943c184950e6a078c8f5900f16d647ec42691cf175a3b020f1c6e7028a1854040859924761ddc3ea90b301aa02444d581df0529037e24a92a100ae0114008861501be078c0f98e2b1c5e051c6b381c10fb6382412386251c6d07ce02b8045002202042cc8e41267a1f540f9933d0c2a1b9425482f105a107ce7058615024e394412386cb013a11ec152844109ae00da0f1ce330b32393a06fcc0f0c6e1cbc7174057808a004430a859700ae037c0f583f10a5a11ec220844702522e7c6b383b51bfa1a0c59940df80ae011400883f10b2e18549b183250ff2203c3f687831ace2d8c33480b5028a0dbc5b59018816b0d7c71840578b2e011400880b5064a1e0c0f9869f00ae2e7c6b382ff03c5015e34f861506b2037c24a92a1049a08ec02b9280849b4e546ca81451ca907ce5cf88a70db2390a06fcb9f01bd02d600881f3016a1a7c19287830022165c022824d05562e7c6b381e385a2078c33442d18c2a12a43cc87710881078e82381e31cb10aae30a8d670b12037c94086e71cb1037e25480df0f3211042ba85ed1b9d09360088b9f1ace14fc3288127057e19cc1179089076a03541238a568477383437390b8816b02d400841f3802218541ac80b58d3e02d20f1c14516d502d60088345204901b61ef82aa80af0fcc1ad404580ae004430a8495254202d4022836907e214b41fb847b0b921104223815b047601b4094903903c628747dd82571f8504a61928783092a343421692e30e9e083c51a806704e607c40558129007d01b630a80450a5a11ec220844707e20fdc2e4842d0e9e01b40f988c7208507ce81d81f31dd508ee30a80450a5a11ec2208447085a1d3c11d88c7208d08ee81f81f31ddd056e30a852d08f6111427383f1092a4a840f5824302b609cc1078423109a39e41269016808b12549508615028208ec16883df008a100450e88c71f79011602284a92681100621692e30c2a427c91d87af08ee1bb49a3847b25ba48f21efc495254218d440788670f461d9c27380de85a3125495082d1143a231c7e342d1a47e42d421f87ae855712549508c0f10ce42d211dc635028210b43a7880f0c2a08ec2568a5300da111422384e70f460aac81381f31db10aae0128044847708ec4638105205508ee082923e8283125495082431b2a09cc0a3820f207102d621692e30ede18d440786150d2a165c11d83f10a5a08b41fb847b07061724220844509ce02d41e783d70e8e0aac0a082d127964d1c4168669198217ca168c42d25c642f45cf8477164a083c82642ab8c2a11ec22284fb09f2110407681df0df1050624a92a1085a4b8c31a887704862cac6ca848d04e60aac09f81410ada007c5dc86888477165c21692e30c2a08ec1ef82d1268e428423b866887bf10b497182ff217a1ebc23b847b0d9a2e7c92743998cd2161a11dc61506b20e642568a5327962d8c11d4399a48a0bfe2cb842d25c6090c5af82fb8cd2359a168c4d3008901b69a384ad14a601b42ae423b905a220c0ef80ec80af004402b834107320fc41b4861526c610b424a832507ee14b4116880f0ede1e0c2e4847b0982111427383cf016a104420091f30476095c24191f7201a47a48fa8d4305fd08ee95091cb200a10e475b8d37028e056c9a2931923a60f7c08782fb0476068c16582d088030e141ee8ebc87330fc430a93630a5a203c23d844509ce0f3c1eb8747239a04646b3434186be0042126c3dd10520f3c23d880508824b2462441e387e2078a0f4c493048e08c202bc01106820e642008105064a1e0c24a92a10c2a015c0a38c0f0fb62fa40f4874d008907a630a84b716d609342c3889700de128c26e84f903d218cc6c79200849b422c6c791fc80af402c843847d109a3af402b824d23d911f602291ef0d9610fe23d879e8803004430a81270e120b0c02a8291080210fc159832f058e05fa21fc625264d05fe0bf8a6e88031aa499e43998022475c1afc70900aa0b0c24a92a1087d011606f84a9075201142204341802218545b180110c2a049c1a0834506b21b3423d84a9057e422436591f6868b481c2cb8ed71a0e23dc6b34289851214221a0c0110c2a049c81283590d9a12a415f900c85a7) (q (ReplayFast.packedGroup 6 0xe76082825b00e211ec1ce8f210b920f6a1cec39d0b923ea47a488a51f550e7630a84190f0a1eec1ce87fd0cc63d321cecf4b1ef60a34735428f820a359c061825b00de11ec147839d0b9211dc835439d873a1ca445d906a851f0c942ce8235048a04f40d0840507e60a3a12dcd67112e01bc12d8594873f0e2c1cf861b0cd24dca219c2450b390e7e01a91e9006a01cc1cf838a80e30e049b084030bda220c038439f820a0e7a1c5c51d0715105637084ca87b73c4c3948f22878b1594201439da0da1c2c7e2439b80020e6a1c5c073006a0e2a1cdc05f23f10e2e00083250b36017c1c5407d811601f4574439394aa20fa1c5c6b125050a3e8c38437251501ce28e82fb00e6465442083250f7204148dd9079237a09141474353881a1fac4d6938707060fb41a985170a4d01ce17d86d300e50636012802880e744ec039818d006a106c8cf418d806a0bec03991b1232a0e2c8e091a30422281471283a117d204fc1be839d11ae10540c6438b8c2a0c943dc8869237608443f08b5f173a189c15286c50d7a41e411a88b9261501ce7ad913b232a0e6c21982fb0f3617248de807308f612ac23e907880e7030c08280010fda18542828441088a111c23184e709f60c5c277835307b60f741c9848d085a1d6412283c501aa0e2c039820f041a08243ba439b886610f48cb848507363fc221ec43305f600d421e847b0956120419284850f720e6c2858b5e891b41ec26e8e068903470483e847d848a11962ce80c2887b18542428441088e0c5c1ee87f11d6510ce01a91b08863172c8df42fb91a646fa01ac0351a3a00d42c68d6708620bec290803485f70bec1a1919088630bec01a858d160246642e5868b1d510bee01a8d1d006a16346b38001101e0bec83c91bf21c64e1c1f68b0e877f172c34542fba37e3d6c1df90e2851f2c4c7fd40358b2e00d42188433051e05f47a3906922920c1c061428f88660bec30d851d02fa232414743078936207423d82350b390a3e147830723e50bee2cb82fa886705f421990690b2e10f46b344338866030c7a3851d2302359c122806f08c311ec2ce44338a3a10ca21ec1bb0cd110ce2cb8b9f08660f140dd92848867084417d44318b2e00d40be843100ae4652218d13b0b2e00d40be90791ace2e7c218862523790fee1fd85e68863091413982112375025630a8094884b109438041af8a1a06ba20ec565093d04be2d6812e880315e446d439b842a2a7a1afc6130d6901de0db807686571184232431fa69a237a16ac29305a90aa620e86a08507172c95940db821603fa051c4e5014503062c580c0817f0a0c18f4049809200d406d80bf06560d7c1cd841b055245ec0dd927a8553106c06185ab07da0aa41cfc39f20ce45e48bb8fe5048a1baa1cfc4230285036e06d839f0956133206dc39f006a012405f80db073747c42f091ea81b710cc23d84a90802030c27b8431046a04f40d0839b1e3a42cc06d90b487370abc2058f9d07363e6221bc2110fc510ce1c083ed018616ac200d17b119249e21d3cbcb06fe022c083801901d90e7e01a80bf06bf1474358422995d21c142ad40bfa36200d605f8229006a04063c5810086b7162c1af4229817e0c843c5822901c50c861cf858b0bf62dbc251822a817f02fc255803587020fb40248035018616ac8df40bf817e012401a8f5a817f012401a80bf233242048a0842d0a864b8c8e18b9d0a3a471205fc049006a02fc06182af081641e205fc5cb009200d48c880c309ee00044078a7b1d5100d601a878b06b62dbc255847c806b0e9c061832109560e041bf80bf0d9a00d40eac1b901162ba42db8692806b075401a432188fa10cc19084011e7e3c4c7a78f4d1e920abc2e584f7086d0c8625486110641100623e8433080222ec8c4440189ee100421e82af081614ac835447d8a3a0c1a23bc1bb218110f627b85cb0a5613241ee8ec0887306ec916432185524d841904433a66e1e6a200c4f708020abc205852b2131100629591ce86430c842f6843d08050efe157840a809318640248401018610cc8ce81c10976106c2c383bf054a00da219d1b70b9618640d58eae8803186428e881d0802026604c85868803207411a849b0a3a20e423d80c3080210c6218859d1f3a17547cc4431a166175485a40498c322d8c024416b89ee14aa024c16b009218648df85cb03563ac20b5d19f0093147440e8705086220741d3851d093618642a1816b009110c606184311f4e207411a849b08f614747d085d51f4910c624d847b103a08d42ce851d0c320d64208d0bf2172175485e4401a16e16747cf404988020ddc02485e318fd10061be85e70b52161a1fbcded097a3c421f4cdeb097a3c3a1efcf191e0a12f46f343cb89564d849c38b6f08650efe83b8f59081646da0b5c68f18d605ac09d439b848a17521afcb6f172611a4251839b08050d6e5b781019726128c65483e90806107c08080e2868b0f7474f434181fe45aa17fc2c30c2e1f42178c5c90a522da428c42d18e36030a15fc20f08aa263a155c55916d21c6a12ec4f3018509362e48e5484770f2c29741f39dc6498c683903083c7172492041ab8002203c1ee8a7b1b460c5a0d4c5c90ba5069e243848921390606229871a82b71224296414183421bec94d4129a12612b4906411187e216f4000822d0a5a203c1a6843081ff) (ReplayFast.packedGroup 6 0xde01886b900663c7c018803586a63dda019c033006a00dc0114033806a00cc0098d67004600c40858d77164a084c7854035806200d2019cf670063028c36980a30026008c02b8031006605f4040861509560634952808515d613e417681df08f100ce093828f0a4900c602b80a30046004c093852f0b9247cc6da8db12502090c192847f0afe1e3c3dc873f040e0acc94d8d95165648840d181a5027e0a1416483e51de6048c08e872507ba1aa429f81930e5a0cd4193867314ca00cc018406f82460bbc09240578146008c093810500ae004c05181051082008c03790bd23ee4a145928213208d01be082884100de422485d857f04263f02037cd67048e0c943c7887502662e146c781a1027e01bc325847b06ee371425f4133848e359c2c9858d10821e3c3dc816502662c4c81c87131bf904ce822926f244604cc72b4165a3d230fc718405187424ecc02893c28147147400981650c32028c29785cb0b0e164c91340a382ca14c430c80230a5e02f408182d900021b2c3f6847b03dd009601284ab26c24e1c07788d71952154c051808482cb14740b242d387ba3a0a0b2c165073508062e5922682cb008c009816504010ace2bf8d95040e12ca100c3250f1e14bc05e81030afe36543548d3282cb004c011816507360004100859300be489a100cb25040e048c09f8aba82cb14741cd8023002608043d7847b00de2c9410387b7055e0c943c781652511080601180130402161403582d9035508065928207064a1e3c0b29133077e3a5a0b2c3cd1b1d00de034812700ad004e011801301b63d1c00981050046049c02b80130046041406d90690046004c06d848f08f6030c3d791488027147401a81650046004c01b8531217a08048c04165804605940094037802600dc30c93c483df0ce40f742958a5e0a2e2e485cb251d01e6040861909560a2c0424037806e004c011807904ef0274297407982ca14c403c41658a620a540b24079840242d4862814700f1080630c80c304ee08d41008205040e0a945f4840b028e49f214ac24704ef1864061843f0b3902762e59182806f004c011861906b214bc30c8127017a040c2c38247018600dc152809c8027004c1cd41d386b6106a01ac6b90a5d004e009802304ee074c2cb803502c909de009860b0c360e62129c243082909462e485cb231107d629780a58b964f1a009c0990a3a0294009802302ca12ac4d68bcb070603bc0fa807123ee0d4c8a191cb05a647420fac52f0b9602f493992871162460a077c4ab004a235c076829501de02a20b2c52f0207172c85f41019a623bfa052c0a50026008c0388101046a422425589ad01121b345b78383011e10341a9873722861e5c71441018202417c255835316de450a080d08909561b345b7864706a638a2052c51d0046029412180e38a5e02f62e59288814b004c011852f0b9642fc9439183095608443668a331cb5004e28e80a50046004c120824723ed0296011839b006b14bc19285cb0f1e460c50e9272802700d401184d30026029490091d31d8a1b6c80840a584e60ed48c040138d9a11ec1d580130d7210ac2bb8679027e15f2009c127002501c62e591f880271674009404d82022dba01ac02311a600d2024c32101c500d68c191f9250e076472d4023809223a415980710a3a14c401a80490206126c24c80a5004607d485e86190f5208d423d82508047126c25184990bea14140b280bd074a013401141f5856600d4038851d093618643d4823508f6030c1838fa51f4217547d3410385660124038851d0206030c15980710a3a00d430c87a9046a126c23d853103ea1042128d0bf0baa42e20fac2b300e2147401a86190f5208d424d847b060e0fa47d085d507ed0426129825f063e02c417481f48093012403882b30936128c28e865a809301c415986190f52097c1298049019a02c411082b70a11012601a9337056601c402482e70185026699b852e806b01c4159849b093200d404c81090bea141413b41098a3a18643d4849b09324a8c129825f0e0a042419b82230c0a1424171864908ce0fea084c51d04a1026615980710c321ea4129825f006a026499e81090b2a2be429d4099856601c430c87a90a3a02620dac0b1036a23b2173c6190f5208d424d847b0a6214741738307217a1a9c85d42e79f4a1a9c7d142b385f60414038805705f50a3e38480550586089411182b3065e0c3c5a341ef95d62e3c1bc40738c3206aa038c38b0da601cc1c5803503de0a3c7b3828f020a3e5c78f8fa5048a01c420d857302123e8c09f832b05cd01c64208f97020a3c7c7d282451f4619ec1ce832b00e211ec215428f873e041445d828f23e50e7e1ce839f07f3164c6b3439f90820414038847b073e22ec85c439f8a5e22ec3af843325010e76082828f8f562ba457d808a83df01cc1c58035073e0a3c0f783da851f0a3c0f7825a851f07bc29781050c2a17242c39281217201bc1228461018507be0f781051ace01bc44b8505094613420f7c28f1ece0a3c0f7810904b722ec8f941ef851e041430a825b00e211ec1ce908d211e420c845867b0b9214ac2cd840f08120d44273880303de0d3462e83f8873b01c423d8325092a21d48fa91f703de2d941c1823506fa04f41f681a1080a030a147c28f073a04241edc52f065717247d041099ace323c037832b0211))))) (q (q (q (ReplayFast.packedGroup 6 0x26c279807f0b960abc5608ceb0ee61eec05c8b6101a608d409d801901062ba40be407fa0e23d3c03f852b2311031e04d84f3024e206c0e0865107460a642e582af158233ac1c187730f76028c05b80b908422d84106820f04120bf4153824f0d5e1f3422680c6853313cc745810304a74ccc05141c18352026c27985d30b92070403f8efb07ba2c1c22a904a8383430c57481b9011608a47458235027e0fb41ee81c1006903f600980fd0267234c7ca40fd8026094c10c9173055e03f41d188e281fb004c8b9917101fa04cc832807f22d9094e1db801304a61724932828f95d206e40458235027e0c9401a425380261a2c7734245860a214a011c2410045069600881a5046300041008cea80ff073c57481b904621c142f48bb9074e01fc00e423184520aa41d341a98b96174a0d2c0130347234c90d413387e62b1207ec245004500460088013026603f40d181a5268e1c740d485970b5a36b404d914883530a949a383a917ca137408b836b0a92452404d9069089608d45b087bb25e63f9a0d2c0fd026613cc7a3852b22f9068e07e915482fb13cc147809b20d609b478940fd826613cc008860f01b605f40d180fd0b2e1b3423d839927220c3207ec17d01b646540d1813302fa036c00883a90026026c07e934717ca137438e811706d6152483c81a9089503f604d80db0752183c0d284b110a632a407e81a9846a4e3c7fd41a5835241ea0d1c17d01b6467a0bec1330022004c0d281a302fa06a48f9417d874606a40be41a5802204cc00981f303474d1c0b2871c826707bc008801301b604cc9a3871d234e059644c81b90c0104ce06d8013026606940d14133802604cc45d91e0826704cc00983a302c906361ee806a82cb22ec0b2413380261f1203ecae901164b9c03f8a7105520072008c07d0d9a18bc23d83ed026613cc41d881910120f3c0e7818d07ba4e440088ea08267004c8b5801100fa004c0e791a680fb04cc03e82311d4205e61ee856880fb04cc03e823109e605e20dad1bb10f63ac20bcc0db27222c1c22a8ffa80fb094c03e8133046213cc0bc81b504b347d443d8ebe836b0ed407c417984b205e40da8337083a1a4436a86050de213740dc82bb0322177c172851b0c91094e099825304610a3e8a5852b1e7d094e27985d30b923bcc1ee9393160d08c68e6915503e6036c8cf8ae9011608d409f8645203107ce08285d28267004c8ef813303df004c8b541df868a130a099c07d030204cc06d81df01b6004c0f791ab1d5a341c7fb41ef88d6004c92e41df83be069600981a483bf077c00987290b9207ca0efc01324c617243458ee48267004c8b5813301b6004c8d3825902f206d419b860525ce2ba40dc808b05763b841f68235027e177c1ee803509ce070696c83ce834b46a47ab85c907e6218475641338026496c2e481330b350606009921280fb004c03e86ef0d9a11ec0c68b9f034a20ec0c0881f01361eec85d9069217a1cc483c41a5a2d6004483a91ad0e3e10cc8c9418da2aa00448cf407d831a07040d2807d03be06062798181211a0b4c4a2418189e606041dd920083bf026c27981df20da114c1fe88150b623a020efc0db03be114c40d821120ee15c483f41df81b641f457481b9011608d4512813f1d1209d401a83dd0de64b642d083ce80fb06940e0801303be478c8a391dd23ca036c0009193109621dc03e41df8026077c83290ad01b6084407c907483bf004c0ef916f22e23d148b4824501aa08c423d837f07060d1419341df8026036c0ef91ad0376499a0efc2450eaa077c8d541a58382004c0d291c92286420c8e991cb1ec2474406d848b01aa464452c8230834b07bc1299061034a11ac84d425389e6094c147915922a63d0424587ac851f036c108828f119606ec8d1428f82864672129cf7b060248aa0f7c01322a2486490890950346485c5ce82450f6a20344378392838318242c381c10c12186c0f7828509e6094c1dd91f6850b004c8ef41ef83de026c129c5871b2603fc3de907883df004c12990ab048a07ba129c01324bd07be2c38013154a0d048d381df864a06e404581d3827e00d20e0d1cd0c3607042798f77212e0c0491241c180262a520d2d07301b641820d1d19b01b645420c6c52f0b9204148f9817d8026059626a925a8267004c9098d1306a104762e491b8820b1724910410182a2261a077c1511575028e1ee889d14f501e6103866480af0f74395403180620e02026d3a505321b5a024cd6705860a2201bc711165500d63c187b9021e14dc5b04033830610ec5754031a6c20f141e1402995a6216c5ea40258b960abc980402381aa0abc27b8a4e802700c40198057006e008c00980a3004a001403c4023806e00c40118615014612ac952832b09ce13ec07681df102200a41d2837b07da0f5496c8031006e0cac2064023804600dc0e980a30062029401a4023806200dc0528023006601340188037014a008c01980ef00910136012804d1e2e3c847928f271e46094c78e40ef86a63de47bf8f7d1ec23dec370824309960f2c7ba40a3806200cc78f4037806600c401b85311e3d00de0198031006e015e30881c11e3d012678b8f251e4e3c8c12185cb020100de0198031006e041478f4037802623a401886b90066004c01180370b26012419f805709562f2c07740579e2e3c9478e868d1bc5) (ReplayFast.packedGroup 6 0x6a627982ac82f30abc0bc41a589ea0b6a0c0c67b039619720bec81f0ed505361c7814c82f313d4170414f81aa07a20a6c37506e1052e1c7854e825712142a792c90399041e9a3927281fb09b40614035806a0d0c02f80db0a5e172c07e927d118e414207ec5cb0d8e036c0f580111ca6051c28940fb994613c42238cb507a5017e01a834300be46f402f852f006a03ec358828a81f706ec444928480bf00d41a1810701fa03ec00c805f041e28142df91b680bf000408380fd00be400a083c55101fa14bc2e585c90d62412a07ec10701fa0064107811388ae0c94139843510d21dea07ec10701fa03ec01a8113173e46ea089c20f140a22248da4107820e03f401a8343042203ec5028ff8820f03f401a88891ffd03f62a88035068606ec07e80350696288c9b9903c81fb03ec01a81eb11120ed450240fb806a07ac00880fb01fa172c2e48e271cbe0d0c35840fd81f600640f58011081a104c207875126264b8c445877d01fa083c0a68af10cca07c4089813f046a08e411f81c9059604ec5ef8e270fb213c42e792e1274e11b422886590da21aaa07ec01903d6004420693130c42381207dc0350a5e03ec0f580111c46083c0f5801101f2093207dc1eb002237cc0f58011111209342358e56812f06e40458a1703ba065435b8190806b00d406d801906d203f4083812b0d3a41442de84490d3a05142e584f1081e191c2068413130e1ccc3be823d048208dc989888b0eb62e34970820d03da070c28786ad0a72125c4139399068e025c07d800c825707ac008869d1c05041e36380db03d600443cd85cb1cb503f601a80db01fa48bc2e581eb002238f40a2814d203903f601a86c7006a07ac00880db01ef234c71f403581fa020c00c803501ee172c34e9002806b03f4041803500322e7c2de8453237503f68cf8083806a006404180fd01ee172c2e480c30c6a4eec3f6847b06fe0e0c0ea8cb91df503f600c881b01862e7c31a93bb0fda11ec1bf838319723bd205cc4f30b9216d201ac03501fa041c09585cd017246c2095c019025622ec8d9412b857e22ec7fe4107806a467a07ec1eb002200d400c8e1f0d3a37ca01ac0190106206c0f5801101fa036401a85c9017217241cc88f90c1249d207ec019010607ac00880f7049a00d60dc808b15d2030c2a088cd027e08d427981dd032a09fc083803503220fb496c86b70232161a041c01901b2020c52a810481070c94041810481ef006406cc5d3018502e62fb8a05000212143c18849041a1fb4399800f82a60e5456d8c77001e168c18e879501b10066009801922d501fe9c6852e803301fc00c80db024e165c00983250f061e3c07e814503b236543ad812b03da02e42e5839924d6181c93440b9802602e42c380f70c0e4972095c78f0256068401a40fd824e07ac0088013076e03f205cc5970cd101fe00c83430171006603f8013003214ba03fc1eb002201fc0dc808b15d2285c11a81dd03220a943118b6081ff0f743a440b983d602e207ece2101b6392a07bd1a72602497a05cc181018602e400881ef01ee004c7c840f781ee06ec31a8495101e1cd40098ee124ba0f745d682830cd24e8207bc0131c91020e57481b9006f08d401a4011802203f407b4011806e020c0088687002600442bd4037810603dc00880370b7a114c22a88411fad03de00880c2814711547f340838022440a03ec4550b9d016e27883dd014632f402d403780264462008c0110742020c07b8037191e0df41bf819f158201c48a4807d01fe465207bc08309e600441d086608107004c8ef8011006e0cfc2c783a106fa323c1bf819f07da004c03e91a7068200640a580130a4e020c27b80f682970d040a540198b9600620a5c527010613dc121926a80fb0e84647837f09a6053c574808b0f563e0c52f829300fa09d207ec593067d00de01b801081ef090485740c7a5b2166a01bc3a1002600da041c4130a4e4b8c27b821716be49a201bc37f06fa152c26284028033469c1a09260802300dc00c8011010613cc2e9807110820962041c019239900de1428019806e00640088083018e174c2e581791df201ac9a340c79eee13cc8cf81f30ba6004c1008d45268e04bc38e80f7212d020e01b80190022020c06385d30b9605e477c88411dee0bd47748ef50c3a39ea063c4f30ba6172c8df88410369020e11882f51082467c90e92252446187480c40378022060400c80370106004c05c852f0b9635149309347025e1c7485582a50f6d020e00980831f2100de00881810032004c17a852f0b9602e46c8925524be498412188411dc249741ee8001064a19ec1398037002e0c5c19388770f1e197c32e82c90416052c263845907220c0c94d40b98026469a041c0130046103496c80831cfa46a2041c3d11dc101fe00980798a5e008e2e4925a8033004400c8023255206e49548161027608d4459810b00f24a6410385f880f31ee43dd931319d60ff42e48d848047006400892a9037207ca00cc01100264aa400c85c90372496a00cc161027608d403c861e8023004400c81a5004606a48fc40238026479c2e5868b1d7500660d280110032008c0d480258d3a4122011c01300fe086489c8f4522e64e340119065004a09148b8407f876e004c9304019834a004407e84f30136031c00c83a320e2172c1298e80803300440d280fd018e)) (q (ReplayFast.packedGroup 6 0x2ac1f880010fda203c3fc836f239902ae7148e391ace23d41ee8dd6811f01d4007800d064a38c41f885dd011e1854038840c811f2d8c8f44083871e09f203ac00f001a01d4000881f0fda020c04791c9070e32e475d408f8002207c03691f51076121c244808f015612843fb871a81570ff48e7408f87fa474a041ce351c5a0ff47144075801e477c006800f0002203c1b4806d23ea01d404184a1019613cc16d80372121020e407800d06d207a401b81c123fd01d600087f9103e066445b9010807f0fc4000880f0e3613cc22383cf13b208b2007c8d3001d00de1f88b0e801f003c8248075001e003401f8ded1e763eb421680010e9e4b8c40793c707de36dc43f86670a4e0f5c7bf8383006e0d8201fc00f001a030c107832504e608d43c18a35081a04fc09a81a10b0200fc861400f851e003a03ac20f01f1017e6f48de311ba37aa007c3db051e003a01fc4951a1a10b43a783250f7209cc0f88235026a0684316808f00c202ac1f8803e808b0da485a8e0f0cea1772007c551001a003c19287b90f061f74108840d208a18244448023049a011480c400f801a003c061803900be0a9419287b90f06000443b881f0ff215443ee821103da017413780750c12085c11940758332413202fc3250f722d8411a805d827a18b41f080a90aca1364386400f801a003c061842d0eb20c943dc878300021fe42a887dd042207b43818fc51bde3f0c44483f513fa3eea007c00d001e030c01c800c801f0c9411d85c90f724b447e1400d801a003c03a9167219613dc8a282af1fc20b8474e400d801e004c006914700ea16fc8a7400d8022003c45d80750032017c00685cb00322ba411a81f30185003603a800f1176006402f8f4f1d4e3fbc70e8043064a12543dc87350032022c574813f046a030c006929900ba1c6a02fc25103b64622007c00f00ea0edc9234037888e0742007c037001e01d47b785cb0026076c7b14037806e003c14240378b7e003c03a80370686475476383dd00e2132201bc075001e47c40088e391d8e404c02181530026479c2168097140a125498783830e6a0dfc006847b162d003e03a8127001e00dc45d801900be0c8c2fb80010f061ee45ae87dd088e081c29e85bf251a06e4574808b046a074a01bc00f01fe004c03a82370b7e020c9e58438801f006407f8075117600dc40d811311a6049c02f8325000212143c187b910921fb439987dd041a003c33481068227004407bc8d31cb500de00880f711a648a490f81b915d2054c192803681ff01d4093805f0a5e172c2a881bb000e413a065c6ed0c1e2d8c15082570b0e27044198a6313b61e9c9bd409780861e82042c3dd1d4101d603a91d700ea025c7b3801323be02140618b9f00260f0438d40858022004c04291c903de477471680ff1d7502160088143018600440898b4103722334065837f010a0f0a0a1c241006211ec3a280c28227004401880cb88f61d1204bc0752292004c8ef8889018613cc104407580ea457c04b801303de00440e181b915d2022c061823505ee0a940c881dd142e2e7c063c4710e35025e7f3801303de004404b88bb111209040e091850f26386c456906a812f222404b821322fd025e063801303de22241a18097022645da063c8bb0d76461a04bc011002607bc44483430696031c5748097046a161c3218ab0818f22ec089918480eb01d4008824500ea0044063812700be14bc120832a818f01d409381430422031c2cb805f0cd24d1a063c20f0422004406383490846406c07f846e818f083c10682110c12031c2fb8001092a1e0c42487ed0e6a14bc2e48399001e4062063c12700be14bc120824c80eb031c06180750196083c0e78f811cce13cc11780f91f123e1c2c782f0839f030c065820f039e3b4c13680f91db1073e06180cb041e073c444923504da03e492441cf8186083c30d80f9039e08be2798396839f48cc2e481ce81973c1c81084f30a56409c07c8889114d01d6061884d08b608bc06580f900e9032e0658615047203e476c85c50a561d4c3dd84e71962074211cc0cb0176185407c80a7248208fc1f984e71412092422140cb81f222ec81340c79dae031c90380c3204a083c45f84552461031e06392070196081c30a80f903c608e2065c0c30196083c81240cb87ba0a5c81283e5159d031e0618615018e116c117902924163e2445f80bb07ba111c22184f90196281c3bc8a0901f20fcc92440c78c3608bc0638f071ee2399c68380c2818f084412780f90c3611d406380a71da639dc7648ed908aa0fcc58840c7849e084407c80c304a6031c129875707a24812127c24f00d6359a127c0c3042203e41278253a04e341c904424f8c2a17241469206848b2224093805f0a5e09042e481bb24fd090630786ed0372022c32b863c847f3e1429592408473004c903828d1dad08de00c91c8846717249404231917a043a10bc4871061082e45d9160841347d475f8397201907ce4fb8cea8107049c04191d483df00648a341e9a3b2422c2ab90f48123024419d41d98c1a1ea20eac87f2391073e38588430e41045e30b82c30b0e09e42f881cf1916045c101863f18e107362458332810b138c04241cb8c321f0413285151b760c2c443884d04650726296939d0a4d070e45d917c8383183c5b1826f06da284414083eb0c5906d60238c690305) (q (ReplayFast.packedGroup 6 0x72486285cb007103f614580398072030a072c00d019e0362018c0d3001a00c40ab80cf251216fc92240dd8b66428a069c5a501a50366006861700aa0b0c1018109040e06c420b40d3804e003401880cf0392030c06280790173234c85340798392033c0dc8651069604e409e8705144a04fc12f819501620adc0c884eb0326043c3c286a516b900c603c8031001a009c2f880b90be20d2c08b85bf05161a2c77e40b981fa492a018c07902ca00c400681c10be20a2c3cd4031804e00342f8834b006202e42f88294818b13cc1dd407980f2009c00681650696045c04c407980f2031400680d301b2017485182b1214d036618490a081a700340e0805d21860362062c1650ca2009c1a5800d0062026405cc6170b0e003c02a82c3163a02be3368ac280f30264245800d00aa08d423240758be23eca020cf2700823ec202fc1c91e4d010613281d8804f003405c802700823dcc02f815700ea072484a40758712486202fc0b9004e01047b98369001a4854053805f04ce43fc29580550189017e90a85c9243201d403c805f212901e61f892152432486c37090ff015e12445c48b9908f60c6457a4075a4320e2418490948083009c05c800d008201d42f88f7c80eb01d44698f7e80eb01d40dd8f7880eb17241f78a891e5d01060e680b9004e010405780c300020ab44078037245d010600682c3131a069c2964027804e02e403a800d019e030c09981c9019e055c85580010ff2203c0204075804e01e202fc493095d01061f8803717ee49aa013c00d004e0104022c74b15d2022c2f881b9019e097c0b482b701ba080c5638ce50772159c7c192e6808300342f881070131009e00685f10172003401381c90186017c02085571e4901060e480cf03720c943c1804116c62ba404581fb027e1afa020c001103e1fe40208045169a372493e405f8392033c2d2852f0aae03fa013c027001a041c14a40418f863982013c0b9004e162c07c40278172009c020805f1bd63e743358faa80bf0034072852d08f6011457a80d30c723bbc93b83f3007501162448044808302e42d280a500ea15ac6f493b11bd9009e00682c3131a01041b480450912009c2af852d06520e3c6f54041890e14b402f814b0081017e02f88071bd1039672e82b11cc102e600680e502a602e40ab800d1f0202e40678f8d1f16072478d8f3109161db205cc0b9039b17c400640b99f0e02e47c685c71f163e0400684f1081e16d4283877d1e360a9413281fd040e1f4a05ccf8b001a3e04161898d1e6202e478d4153801a054c0ab80e502a6073c7b9800d019e3dfc7be822903920fb40e68f18839f00342f883430d6206ee067800c82a703940fa800d0be2054c7b9800d06123c647be848b001a0c2408b8055046a0f7a083c889001d03960dd810701ca0716469923681cb07140068157020e07140dd800d01ca483490781cf0392424a0e7c48b0eda43f2072c00d01ca07261328ae881cb003404580e5018604fc0e490a10b96102c5f482ab054a081c0f341c9a4a60eec8534107838a06ec00681570372022c574813f04be1c142f481e5056e041a0e2c1bb01310176132805c837700340dd80cfa69a06e4161808b019e215a0e0c5f10bfe003a0ddc153020a14ba0b6c857094a06420b2c1e30a5d054e444800d0be2003e30b82c300aa322c12f890905d22b0a006c00f2292003c7a3800d02a5032e3e1915a801b00340078165019602166b3808511e9032e00781650196165c50a8d668197032c0b2800d001e05b430a863522ea05f63f687f90f1905b6007915482cb05b40b281110019059600791550197003400780cb02ca04d604e813482cb003c0e1888915d208d419287b922fe2c4c7f34153801e0c943dc81532305020e8c7808320dd032e065816502db003c8b54165801a0fc40079183013a0b12065c00f22d6003424a92af0332003400781c311120da406580c32316050c7f64153801e070c57480c3046a4c1a0a1c21311b104d613d858500d9041e0c88193046103fe2e58f26808322ec7cc400f820e01048e6800d01fe003a089c0010fda19a41c286c90a9d041e14785511192410a07fc8bb0ec647cc8f4816d011503e6000808e808314bc00780f90082022c09f81b9064a1e0c08781930322059403840f984b6010614783db051e003407c800f01fe22ec020927e81ff163c2348365070608b2020c3f104222fa409f84951a1a18d43fc804081f30a3c1ed828f001a01e4055c03f018501061b88383003e0104448803c811f1fe40be408389120cca03acf9f1f1e4ec47cc406d87e20722007c0c3001e003403a808300da3d8c426808e810700340078083011f34b47b0832707ba3992041c00f001a37940368f631ed6125440688bb1ed2020c4698f6e810718545b18f6514be020c7b6406d80da13cc2ab8f69055a3c5c2508f6c80eb003c0068075011e03e400087f9101e0fc401b80ab0bba27f48ea8b9f239502ae000880f006e02aa07cc36900021fe440783f1006e03e407f81070226128409a909123ce233c16d4135837218243768a210ab6107c1ff85450a9a0dac2aa81c50cdd044e1f889fd239206648e9410791fa473a07fc06d03a903e61f88001101e38b471484f30cce0f3c1a685bc811f2134000880f006e22248f38071007101d6006800f00ea023c000880f006e) (ReplayFast.packedGroup 6 0xe1c6ef4027804e30fa03fc6ed0c1e356c05a812480fb125495082b280f33e9406b8f9080ef44b406b911880eb03c42f740738b96491a036c3f10b5501a60d0813080bf010c3c4863080bb0e0c04b405b8b2605dc391404d8e8207f2025c013025101260098406808f0b3c0d740458cfa003201ac10b0069010615a800c806f08540cb40319e8e0034018803722720d0401b803100fd00de006913b006e457c0e1804104ee2224304861b008a004400087ed0732455470c80a309dd01169b982c3008a030c0aa86f309e6088c10f88a1000203c4407819103c217ac1f681190099010601b804122c6432c46a8fe08083010401880c70185010629785c9008e3fa40209184808f0d2c023804d00220d0c024804a809b4cf40618fe711aa2ac2025d1752292386434b9180809300449a3812f22ea452470c80ef20d1011e469918d1fde010622b82d0806f00c4006804122720d0401b4045a67a012402a404180820fc412e8b3d230101060188045008e0102024c2c3015d011e00386090c360e6413491548083011c02083f104322cf2023c111000e032a022c031001a01140258047001a01340889134808f011c022805b0092070c37682ff2291016e1f8805b009a04448ab879d22b1016e022804d04ba4d1c03585950b2e19a443d8a14809b01140558031001a012e1a09138808f121c0238198809301148a6918b1d4a0b0c06184f31586081c0d68fec808f1fd4987883b01850116018804507e2011c08880ca808f45449c681de808b02ac0188037a71a00da020c7c3231d00de10c8158806300c4009915e806300dc0e180310026003402082770d66095a020c2770c2a2d8c4269181227645fc7f3917504860f6201bc1c3006200dc02080070dda02548a440418c2a00c45b1834b230245248ba8009058608d499e828915621b7c0c04039994200f201bc1350063004c8af9155010a09da014c00102f9009e393817c802b172c036400d802a070c00680270062055c0144031802a070c0068157006d009e00a800d0062073401380411e89009e01c81cd00620054006804522ba009c0078229219a45cc1f685aa808b00e40e68015001a004c01b820a807307340188015001a070c01c803722a100e600a81c3039a00c40068039008207248324041806e070a01cc015038607340068037002a07340189171092643342a7859d070e0e1411a8e17177645a2018c00d0be2003401380cf002a00c47a680271e5200e4789848b0eda3d3a01cc1c9001900c60138015001a00c401c90d7039241bc06781a5231d00e68b280cf0b7e463a018c42f0072009c00a800d00620724838804120c2172c02d8e808063005401c8219077500a60138015005206ec4698f4e8053009c00a800d006200a48ae9171019e4e340e490650432124c5684029802a00c40149165004e00341f880cf0392020a014c045001a00a42c5933d0e9600c400a805d15c6414c3b69070808b009c00680290b164cf4018801500d2045425c80c30432124406a8b41152100a60138029008a0032014c00d002a009c0188029019e0104132845f027604f40c3829f0c59010683180e120e100a6013800d008a00e401880690972005408a8027001a030c10c849101aa2a44074832d065e097c0144031839e009e0e18015839a009c00a800d006200dc0fa4031819e00c201bc0cf006d00a60de8136802b003400a8157001a009c00a8029006f20e430c80130372010408f803715d5010600981830a9a06d201bc339009100a600680cf002b00342f8800d004e020401480150c3200c401b8af508f602b40204037a18601b2014c027001a16e40138029002a003406180310a5a11ec0c184e70002203c01b852b251d00a600a80270026003424983f1106e029c3fa87590052013424980690026003404080c301aa28dc5468a85046a195408f804b1516011c31d829c8053004c053849300d200349a680290186092c06a8a37151a2a1411a865500962a2c7818b9f053900560068027002a017c41c8013019e02e202fc027001a005406780c3002600044079247161e102c1f682a50a2a08d42ce847b15d6060c024c51b0a06151c2ad40418c32099444380e700ee145200ac079002a00340138013117649342e5801300e63b6200ac015001a009c00980412412072c85140418b9201e401380130186010490784f70b65010601380c30b9201e400680150026072c85384f701b90056013800d00f2005400980c3008216e49254041802605ac295920f24a6139c10d82670ce2059c0c1880b037d00560138079001a030c00988bb249a172c009920901aa102c00082a5101e14542848283046a081c1eb859d08f62bac24184472492409c34d8091002a48ea018d34d04960122013c039004e14bc2e59260804f009c006803100820314052805f00ea17c403e8f0e80bf193402f864d0bb23eb2062c0410aae030a052c00d019e01e6006870701b101060188041004e00e47c6807d1e0d0106013800d0be200c4062803900823c947d982650f5218343d88fae80830034062804100f2009a020c03100720294013800d018a076c3428040818b00342f88031004e00e435c80c51f163ecc02d8e6c818b03140614039801a003e2f8861700aa0b0c067933d1586322c31f800e806300342f8803102b6034c00680e501fa)))) (q (q (ReplayFast.packedGroup 6 0x4c13986db046a483402585612411002e0098ec9001601ac22e93470eca3b7200ac213002a2c942bf8273046a1b6c91092250dd2425a00ac21300d615fc109801508ba21e49b1842d04e609a41c3886b0e9e00a4314405587f200ec2c980518426012694f8048809f39f42e5820108ba052477c404d8b964a1a024c57f01c500ee00980050076012476191db23a20f7487b872b0166480c41791ec8093001401d8ebf06ba180c8e6403b8b26359c019c00500e239f2014c0bf00c9009e9a392848037273c0a44015a68e3b42005c013105e3b52002c0050586185c99e8055040608d408d801a8013185c00482c3267a080c10e811b0f650026110937e800b00140058009002a14bc16c8a6d0e350056770911900ae4982005c00b0b26080473e400b804e00cc004801500120134005805904d600a47ef80490316063c57e8063044200ec058830f011901260048049009b0e849d98b9705ae148c1d8404980124c9c02440298012002c0148059009a095401d80ed013e0b5c1d78ce707fe17ac04c404d80922e5c69d8050809301242978103017a1ae4039808f048e1d7438182d8809314bc88c8103017a1ae4039925d029e4952014c05904d6184c1af8221012e02c2013c029004e00ce100852e804f164c013807b15fa326409f8221006605c40588067057a0642019c02715fa049c02640278336067402480330162002401385930102002c02788010e2e04fc030805b00cf06840789337130d016e0588717013202c4051831307fe01d2027c19d009200cc0488593009200cc043819b033a02c40048027001602240308b6303ee028a024c0090b26049c024880100de351c19682930016016c04c4049833a08740488593043a021c0cd819d01620024005804904c201b404440498b2601240fb8586809302640538593033a066c10e80b1057a4c9c033804f00920c6c53486df0bd614bc0cf8103017a1ae4123848b0129029e0048593001606740cd821d01620184051c2bd264e03ac027831b0dbe14bc0398103017a1ae42448247012b26141a7409181e20262044c19b033a02c415e859300c6098401d8088810f4dbc05483e306cd00ee6d382df06c900a600481a3005200ec0048027038900ee2c98127030a049c01d804d80f634240eb8593009900ee004822100760874014819b01620984918806d8f220264033c0f10c0a22e42f4403b81320874110859301e200ec026c19103f2161a01dc009043a08840788029033639240e286050bd60fb429786b902063b8488c80d5007500a6014806d0066019c4008afd02e2067405882bd027e4cdc02640818aea0eb416b4067844200242c9800b00da00a4019812700ce020403d817101620af413081911fbe0c546d7808c81030884019859303361bf405882bd04c2021c10240678102002403340878b5e2ebc21483628103137c014406d805200cc2c9800916c64c9c005806d10022bf40b8819d01621c5c033406d86d20024093822103ee07e407881910dfa16bc2fd83ff00ea22e403382dd011a369c2e040679cfa02f435c81030ed2446202dd3270dea2d0c0fe4029801200a499b805a80c320cc25a822a80b7392492a8409255e103c3ff84190e4e1ce41c7815102020bac1b8867f0bae3e4a014c0091c923b8492a838f02a200a402f86b88053106420784090e4e1ffc0144059843a324a019c58d043a05d409140278b26012429a8c350a460f9a00ac05b0121002e22786ff06cd00260048593267a0d540048593267a002446990490c32164c13884470312081c0798ef88013004c00580091d2243f47e880150e1208941ee8603222100560048013001644542e590fd1d220f747e88059000a4442004c00b002a2c8416180090e1208d4112821d05fe0c4c058819b03220684078929b0ebe021a00ac00b000a1484881801502560e1489140158c32009c1c29127002a3cd2014d2af0299009e30d803308f60dcc3f792c9160a3f52005c0270026002c30c8005005201849288edb0b9606aa030c01300c21b6c02b902c80c3234c76f402991a6483a005c00b004f2c8416180090e1208d4112821d05fe0c4c058819b003705040c8400b801618642908005004e006c01386190052029c000838500661fe45a28f9a805300a477640279ef601b4916401b805240f2005c6190c36002c0138b2105860024384821d05fe0c4c058819b02de064400d80f101be0b1a013c0270a42186c019847b00ce018404a83dd07e21cac5e1904080cf117407a8149059a3bc2013c61b006611ec29680ac80171484005861900ce00243848235040e020405183dd0156009c37183f11e1102ae1ee8dfb0d863782051cdd5004e39e2040c61908ba000409588bf02fa0a1a033c61b0c320204019847b00c20f7439580aa80c339e43408e7e8017148405780090e1208d4103800b1bee39d480b87a51e09002e00984a726c60c9424a842d0ff2212c3c7874f01461f6c03380bb014e11ec030852d0016379a057c61b006611ec07a8e3f0296487a040c45d01ea04ac0a48080815b03d47bf40ab80524102053c42d0a9e02963a7847b00cf02ec5758183088e139c033869905c1028e0938ecf1d960ef4631812d1da1025e13182bd0409025678886811e1102460bb810d05e60ecc3a38b9b19c22232042d34700ed020e27b8a7a8103) (ReplayFast.packedGroup 6 0x83c10a823500e229140264007a66e06e400680cd1a3a2ba451287ab046a02c40ce8191054a0adc17b8070800b002400585cb237e000435c8031003a0054019852d08f6001c93086190882060c002929724e615942ff8b631059001e00e800b0b9600248df80010062030c216874f064a21a43c181a90d3a00dc05e8201000e4a1a00ac00b001201c42e58015237d00762e5800900e6004c00591bf24c2009c0128200802310b4052852c80170034004933703724aa468e808b0f562ba40ae8235033a064415282b705ee38c2004c009003e00740008029001646ec75880390022467a01cc173067a0a6c400401180021b6c7fd4009803e007400080390076388c02280f1007e1bcc004800121c63d6c00891a507e201046a4858d1ace46f458d91a6808300047ad801121c6011c1038040808f000400891a51d6246c4239919f1002351c2f4404580023d6c0ce810d21c601145908afd0022467c75891a508e646c2022c20704420044020c0011d623fec8d291b1045a11cc1c180f302c6467a01fc0b101e207fa01dc01d003e000408e4039803a0aec01082c3005209ac06880a08053007400f80011c45007e00e801f0052057c045824c8053007468e801f019a00840148191033a09343d580b0805306e4126402185760b0200fc0cd02c204840458041008a4aa409d81b70316063c0588b3f05d2322c3608a111049007600e803b001a047200ec03b00420074006913b003e00448ca8ffb234a083c7ad83f1045a160c524849517d20e0c0c982a51a1a04fc0c881a10071007e161800d1eb64d2c30b82030522081c061802903660b54078840102fe0ba415c86a30a0217941c08eb1007e007c029856f26ea111c0798ffa807f0e0c01f4029858605b40184021801a388a00ec00d003a00ec711401d801a007401d811c803b011c5b1858b17361d1c1d988890c1e148c010802903660f9c21284270b760a8c00e4029832233841f3801d0bf60a8c2dd4021808e2d8c3a386b7004217a42fe84248043011c5b182bb054a183c30a8b7311120ecc269858b001a03c4018817b01b600847ad802920f1011e0068b9f007644ec8cf91bb1d62438c6838ffa807f08b48d24029a34a46548de83f10e850066000803a802b000401d85cb00320054039802902223e9a014c5cb24c2000404e826924e6150c026821100921ae40c688f4802b006403980290066080405e80010062001c2e5820f118e1b6472d9273009a162c02880148067172c8244029800200c49b187f90afe172c10782111e22066481b901f109a413a00cc0010032172c0138013006600d4328803f040249cc34e8028804f0d0c0198047000e412493980270099011e01980350686004c82480bd00e249cc93081470ba20014306804c80534f2c0238453042200a2023c0db209d00fe463803f0a5e07ac00885cb006a051c06d8e05002e08d40238abb1f91011e25882f90706167c049403f8a5e231c2e5803f028e036c0f59051203e001c1c68be8807f172c06d8f11205a044481b403b81b600c2019c0010061009e0a386f6803712c41e14005828e001200ac58b0e8e2e6c1d986ff0a46030404083e6800b005c9988be8800300cc000801b004e411a000c015000a1a749b18001002616449b9880f1dc249842e580832231001600a8005006600041a1859126e608042e1803b2796133c278922e8077004c3c34033800216449b98032800b00ec0028001008e351401f4047864a1e3c00a801300021c4c6a28ef724be44b40bc8841251100fe0139270800b005400280110002210407b403b802a004c00291df002a0004002884100e2076c8fc40278b86000200dcd4500010056013869d0036005401d4027803600042c883250f1e1ee401f8027000216445d9403f8002182c994800080770c943dc878f0002164453e8bb32449006e00a8005003647341ab8ebe803700140008591275e477a00ac015000a475c000859114fa170c9224015802a006c000859101ae10bc53e803b017a021401f8078807710bc0008591055601da00dc0010b22001407c8a7d23ed005600a80010b22170c00d802794fa497a00dc0010b220cc200ac005000221348ef400b82e6089a000c001002a004c005801b078216f480c401b8002004c01d4015801600542c9807d0a5e411c2e5934720910006000800b208900060058001204a1634005810b14fe006c03540018002009c01dc00b205d009e005852f0b96359c824401b88e640e2000c00b004e39dc000881f101e00ec00d901480770014803807d20564d1c81685cb01f5009e013800b06464062013c01501ae002c07a9049268e411a00ac00b000a4032005c015004e002c92e83c10b7a488a013c047002a002c01d82130db6009a01dc0050075011e00a800b000a3afc10983c100523b82013c3c10052484a00ac0150b26011c29780270099011e00291f4802b011c109800b002a115c014c71b04e600045248719047a21ac01440158426000403e852f1492171492f85cb054a0052023c005001600ee216930f23be22dc8794029808e18aa00ac59324b601fc930400b801600ec0099243002a00a430a810b1ace044c4614029a6c6013420c40158b260054013c07d004d00562c98e7d00fa172c94f9290801700ec1098055009e14bc2e48015001615fc1098b250426)) (q (ReplayFast.packedGroup 3 0xac01e8069016d00260028eb1090a1cec02181c70059000e061800d0012001c8d3800b232a000400188892376050c7fd4003801a002400391a70016465489d8f5b000e467c04d907909e6001408e8001000604441888323234a11ec8dd803506fe2e7c376936509c2006a005c00d0012001c8d380052276000499e8857040e28148d8866916e60c8c8cf40098012030c009800d000e46948ca8f5b1d6200447fd4009800218540098005001a001c89d91a5064a12543c192af001246ec44d91b11eb62d8c38a919e801300140038001173e46c46538ffa800f0064000c0050066001c2188001013a05145f48017040e) (q (ReplayFast.packedGroup 2 0x4fc02e837e801700142e48ef3008649b40f1838f0016224c02f400d8002004c2b9884100460414064927e801700141f8838f007a1fcc31840098372033468e8a250f560084058819d0321001e0038f5b000a001c8718eb10086121439d80090016071c017400b83260014216876f15ba343402183c70792) (ReplayFast.packedGroup 1 0x2978003000200142e48007001234741958ef30ebe002c009800f004647cc9dd800d08f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35507 : (runProg 6 (evenMask 217) (s35507,get4 s35507 0) p35507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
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
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h54 h57 h69 h74 h85 h115 h117 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s35507 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z3658,(R Z7225 u74 74),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5107,Z7730,(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R Z2026 u71 71) u101 101),(R (R Z6034 u70 70) u74 74),(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨(R Z2890 u118 118),(R Z6761 u74 74),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z557,Z3863,Z7331,Z557⟩,⟨(R u32 Z1419 32),Z5277,(R (R Z7844 u54 54) u118 118),(R u32 Z1419 32)⟩,⟨Z2200,(R Z6197 u74 74),Z2200,Z2200⟩,⟨Z3074,(R Z6918 u70 70),Z3074,Z3074⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4337,(R Z7447 u77 77),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1580 32),Z5586,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2344 u77 77),Z6378,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7039 u71 71) u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1038,Z4831,(R (R Z7559 u54 54) u118 118),Z1038⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5814,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u49 Z2501 49),Z6586,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3493,(R Z7138 u71 71),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3708,(R Z7258 u74 74),(R (R Z191 u66 66) u67 67)⟩,⟨Z1338,Z5145,(R (R Z7759 u54 54) u118 118),Z1338⟩,⟨(R u112 Z2065 112),(R (R (R Z6084 u54 54) u70 70) u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2962,Z6811,Z2962,Z2962⟩⟩,⟨⟨(R Z612 u74 74),Z3884,(R (R Z7365 u54 54) u118 118),(R Z612 u74 74)⟩,⟨(R u96 Z1457 96),Z5348,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2225,(R Z6234 u77 77),Z2225,Z2225⟩,⟨Z3115,(R (R (R Z6954 u54 54) u70 70) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4589,(R (R (R Z7474 u54 54) u77 77) u118 118),(R (R Z932 u66 66) u81 81)⟩,⟨(R u32 Z1631 32),Z5681,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2378 112),Z6424,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3325,(R Z7064 u71 71),Z3325,Z3325⟩⟩,⟨⟨Z1148,Z4912,Z7594,Z1148⟩,⟨Z1848,Z5837,Z1848,Z1848⟩,⟨(R (R Z2650 u50 50) u51 51),Z6650,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3528,(R (R (R Z7163 u54 54) u71 71) u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z353,Z3773,(R Z7282 u74 74),Z353⟩,⟨Z1374,Z5196,(R (R Z7787 u54 54) u118 118),Z1374⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6129 u71 71),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2991,Z6850,Z2991,Z2991⟩⟩,⟨⟨Z680,Z4037,Z7392,Z680⟩,⟨(R u85 Z1507 85),Z5391,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2247 48),Z6292,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3156 u117 117),(R Z6988 u70 70),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z990,Z4701,Z7500,Z990⟩,⟨(R u96 Z1654 96),Z5706,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2411 48),(R (R Z6514 u54 54) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3384,(R Z7085 u71 71),Z3384,Z3384⟩⟩,⟨⟨Z1201,Z4985,Z7630,Z1201⟩,⟨Z1869,Z5869,Z1869,Z1869⟩,⟨(R Z2678 u115 115),(R (R Z6686 u54 54) u118 118),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3566,(R (R (R Z7183 u54 54) u74 74) u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z3831,Z7310,(R (R Z480 u2 2) u9 9)⟩,⟨Z1398,Z5242,(R (R Z7826 u54 54) u118 118),Z1398⟩,⟨Z2164,(R Z6163 u71 71),Z2164,Z2164⟩,⟨(R (R Z3025 u51 51) u57 57),Z6883,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z741,Z4197,(R Z7417 u77 77),Z741⟩,⟨(R u96 Z1548 96),Z5508,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2285 112),(R Z6328 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3222,(R (R (R Z7017 u54 54) u70 70) u118 118),Z3222,Z3222⟩⟩,⟨⟨Z1018,Z4760,Z7535,Z1018⟩,⟨(R (R Z1760 u66 66) u97 97),Z5752,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2471 48),(R (R Z6551 u54 54) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3434,(R Z7118 u71 71),Z3434,Z3434⟩⟩,⟨⟨(R u96 Z1242 96),Z5066,Z7714,(R u96 Z1242 96)⟩,⟨(R (R Z1971 u101 101) u118 118),Z5986,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨Z2822,(R (R Z6731 u71 71) u74 74),Z2822,Z2822⟩,⟨Z3619,(R Z7206 u74 74),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3665,(R Z7241 u74 74),Z160⟩,⟨Z1309,Z5119,Z7737,Z1309⟩,⟨Z2030,(R Z6046 u70 70),Z2030,Z2030⟩,⟨(R u113 Z2924 113),Z6768,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3869,(R (R Z7348 u54 54) u118 118),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1426 32),Z5288,(R (R Z7848 u54 54) u118 118),(R u32 Z1426 32)⟩,⟨Z2204,(R Z6206 u74 74),Z2204,Z2204⟩,⟨Z3080,(R Z6929 u70 70),Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4389,(R Z7451 u77 77),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1600 96),Z5603,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2349 48),Z6388,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7047 u71 71) u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u85 Z1070 85),Z4854,Z7563,(R u85 Z1070 85)⟩,⟨Z1824,Z5823,Z1824,Z1824⟩,⟨(R u113 Z2550 113),Z6596,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3500,(R Z7142 u71 71),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z263,Z3756,(R Z7262 u74 74),Z263⟩,⟨(R Z1354 u74 74),Z5160,Z7765,(R Z1354 u74 74)⟩,⟨(R u112 Z2073 112),(R Z6098 u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6829,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z3977,Z7377,(R Z617 u74 74)⟩,⟨Z1476,Z5357,Z1476,Z1476⟩,⟨Z2229,Z6242,Z2229,Z2229⟩,⟨Z3125,(R Z6960 u70 70),Z3125,Z3125⟩⟩,⟨⟨Z941,Z4621,(R (R (R Z7479 u54 54) u77 77) u118 118),Z941⟩,⟨(R u32 Z1642 32),Z5685,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2388 112),Z6436,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3331,(R (R Z7068 u71 71) u77 77),Z3331,Z3331⟩⟩,⟨⟨(R Z1169 u21 21),Z4920,Z7614,(R Z1169 u21 21)⟩,⟨Z1853,Z5852,Z1853,Z1853⟩,⟨Z2666,Z6660,Z2666,Z2666⟩,⟨Z3536,(R Z7167 u71 71),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z378,Z3799,(R (R (R Z7286 u54 54) u74 74) u118 118),Z378⟩,⟨Z1381,Z5203,Z7791,Z1381⟩,⟨Z2138,(R Z6136 u71 71),Z2138,Z2138⟩,⟨Z2995,(R (R Z6864 u54 54) u118 118),Z2995,Z2995⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u77 77),Z4101,(R Z7401 u77 77),(R (R (R Z718 u70 70) u74 74) u77 77)⟩,⟨(R u32 Z1520 32),Z5402,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2254 48),(R Z6300 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3165,(R Z6992 u70 70),Z3165,Z3165⟩⟩,⟨⟨Z995,Z4733,(R (R Z7517 u54 54) u118 118),Z995⟩,⟨(R u96 Z1658 96),Z5726,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2431 112),Z6524,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3397,(R Z7091 u71 71),Z3397,Z3397⟩⟩,⟨⟨(R u32 Z1212 32),Z5028,Z7690,(R u32 Z1212 32)⟩,⟨(R u37 Z1879 37),Z5930,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u49 (R u37 Z2693 37) 49),Z6700,(R u49 (R u37 Z2693 37) 49),(R u49 (R u37 Z2693 37) 49)⟩,⟨Z3575,(R Z7187 u74 74),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z512,Z3848,(R (R Z7315 u54 54) u118 118),Z512⟩,⟨Z1402,Z5253,Z7831,Z1402⟩,⟨Z2170,(R Z6170 u74 74),Z2170,Z2170⟩,⟨Z3035,(R (R (R (R Z6896 u54 54) u70 70) u71 71) u118 118),Z3035,Z3035⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z4221,(R Z7422 u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u96 Z1558 96),Z5540,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u37 Z2304 37),(R Z6338 u77 77),(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨Z3235,(R (R (R Z7022 u54 54) u70 70) u118 118),Z3235,Z3235⟩⟩,⟨⟨Z1023,Z4769,Z7546,Z1023⟩,⟨Z1765,Z5767,Z1765,Z1765⟩,⟨(R u112 Z2475 112),Z6557,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3441,(R Z7124 u71 71),Z3441,Z3441⟩⟩,⟨⟨Z1250,Z5070,(R (R Z7718 u54 54) u118 118),Z1250⟩,⟨(R (R (R Z1975 u70 70) u101 101) u118 118),Z5996,(R (R (R Z1975 u70 70) u101 101) u118 118),(R (R (R Z1975 u70 70) u101 101) u118 118)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z6744 u71 71),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3637,(R Z7211 u74 74),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3680,(R Z7246 u74 74),(R (R Z165 u2 2) u3 3)⟩,⟨Z1316,Z5133,Z7748,Z1316⟩,⟨(R u48 Z2041 48),(R Z6066 u70 70),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2933 113),(R Z6782 u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z567,Z3874,Z7352,Z567⟩,⟨(R u96 Z1440 96),Z5298,Z7852,(R u96 Z1440 96)⟩,⟨Z2208,(R (R (R Z6214 u54 54) u74 74) u118 118),Z2208,Z2208⟩,⟨Z3103,(R (R Z6937 u70 70) u77 77),Z3103,Z3103⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4417,(R Z7458 u77 77),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1604 96),Z5625,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2359 48),Z6399,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3317,(R (R Z7052 u71 71) u74 74),Z3317,Z3317⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4900,Z7578,(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1830,Z5827,Z1830,Z1830⟩,⟨(R u113 Z2557 113),(R (R Z6633 u54 54) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,(R (R (R Z7153 u54 54) u71 71) u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3761,(R Z7274 u74 74),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1358 u74 74),Z5178,(R (R Z7777 u54 54) u118 118),(R Z1358 u74 74)⟩,⟨Z2084,(R (R Z6110 u71 71) u77 77),Z2084,Z2084⟩,⟨Z2978,(R (R Z6834 u54 54) u118 118),Z2978,Z2978⟩⟩,⟨⟨Z634,Z3993,(R (R Z7383 u54 54) u118 118),Z634⟩,⟨(R Z1487 u21 21),Z5374,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2235,Z6260,Z2235,Z2235⟩,⟨(R Z3131 u57 57),(R (R (R Z6966 u54 54) u70 70) u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4645,(R Z7486 u77 77),(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1646 96),Z5696,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2402 48),Z6446,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3339,(R (R Z7073 u71 71) u77 77),Z3339,Z3339⟩⟩,⟨⟨(R u85 Z1175 85),Z4928,(R (R Z7618 u54 54) u118 118),(R u85 Z1175 85)⟩,⟨Z1859,Z5858,Z1859,Z1859⟩,⟨Z2670,(R (R Z6673 u54 54) u118 118),Z2670,Z2670⟩,⟨Z3542,(R Z7171 u71 71),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z3823,(R Z7292 u74 74),(R (R Z401 u70 70) u71 71)⟩,⟨Z1386,Z5224,Z7795,Z1386⟩,⟨Z2143,(R (R (R Z6149 u54 54) u71 71) u118 118),Z2143,Z2143⟩,⟨Z2999,Z6872,Z2999,Z2999⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4157,(R (R (R Z7406 u54 54) u77 77) u118 118),(R (R Z723 u70 70) u74 74)⟩,⟨(R u32 Z1530 32),Z5414,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2261 48),(R Z6310 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3184 u54 54),(R Z6999 u70 70),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z999,Z4746,Z7524,Z999⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5733,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2435 112),Z6536,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3418,(R Z7096 u71 71),Z3418,Z3418⟩⟩,⟨⟨(R u32 Z1219 32),Z5057,Z7694,(R u32 Z1219 32)⟩,⟨(R u37 (R (R Z1894 u5 5) u33 33) 37),(R Z5958 u71 71),(R u37 (R (R Z1894 u5 5) u33 33) 37),(R u37 (R (R Z1894 u5 5) u33 33) 37)⟩,⟨Z2790,Z6710,Z2790,Z2790⟩,⟨Z3594,(R (R Z7193 u74 74) u77 77),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z531,Z3854,Z7319,Z531⟩,⟨Z1407,Z5261,(R (R Z7835 u54 54) u118 118),Z1407⟩,⟨(R Z2184 u74 74),(R Z6180 u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3047 u115 115),(R (R Z6904 u70 70) u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z775 u71 71),Z4237,(R Z7438 u77 77),(R Z775 u71 71)⟩,⟨Z1570,Z5561,Z1570,Z1570⟩,⟨(R u37 Z2312 37),(R Z6346 u77 77),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3251,(R Z7026 u70 70),Z3251,Z3251⟩⟩,⟨⟨Z1028,Z4777,Z7550,Z1028⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5785,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),Z6574,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3447,(R Z7128 u71 71),Z3447,Z3447⟩⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5077,Z7722,(R (R Z1279 u9 9) u57 57)⟩,⟨(R u37 Z1990 37),(R (R Z6010 u54 54) u118 118),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2840,(R Z6750 u74 74),Z2840,Z2840⟩,⟨Z3644,(R Z7216 u74 74),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3701,(R (R (R Z7252 u54 54) u74 74) u118 118),Z187⟩,⟨Z1329,Z5141,Z7752,Z1329⟩,⟨(R u48 Z2050 48),(R Z6080 u70 70),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2939 113),(R (R Z6801 u54 54) u118 118),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z590,Z3879,Z7358,Z590⟩,⟨(R u96 Z1450 96),Z5306,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2217,(R Z6224 u74 74),Z2217,Z2217⟩,⟨Z3108,(R Z6946 u70 70),Z3108,Z3108⟩⟩,⟨⟨Z924,Z4529,(R (R (R Z7469 u54 54) u77 77) u118 118),Z924⟩,⟨(R u96 Z1608 96),Z5658,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2364 48),Z6410,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3321,(R Z7058 u71 71),Z3321,Z3321⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z4905,Z7587,(R (R Z1119 u21 21) u54 54)⟩,⟨Z1844,Z5831,Z1844,Z1844⟩,⟨Z2645,Z6642,Z2645,Z2645⟩,⟨Z3512,(R Z7159 u71 71),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z320,Z3765,(R (R (R Z7278 u54 54) u74 74) u118 118),Z320⟩,⟨Z1364,Z5186,(R (R Z7782 u54 54) u118 118),Z1364⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6119 u71 71),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2986,Z6838,Z2986,Z2986⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4017,(R (R Z7388 u54 54) u118 118),(R (R Z644 u5 5) u9 9)⟩,⟨Z1499,Z5384,Z1499,Z1499⟩,⟨Z2239,(R (R Z6276 u54 54) u118 118),Z2239,Z2239⟩,⟨Z3147,(R Z6983 u70 70),Z3147,Z3147⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4685,Z7494,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1650 96),Z5701,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2407 48),Z6500,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3359,(R (R Z7079 u71 71) u77 77),Z3359,Z3359⟩⟩,⟨⟨(R u85 Z1187 85),Z4940,(R (R Z7623 u54 54) u118 118),(R u85 Z1187 85)⟩,⟨Z1865,Z5863,Z1865,Z1865⟩,⟨Z2674,(R (R Z6678 u54 54) u118 118),Z2674,Z2674⟩,⟨Z3560,(R Z7177 u74 74),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z471,Z3827,(R Z7301 u77 77),Z471⟩,⟨Z1394,Z5236,Z7821,Z1394⟩,⟨Z2153,(R Z6156 u71 71),Z2153,Z2153⟩,⟨Z3018,(R (R Z6876 u54 54) u118 118),Z3018,Z3018⟩⟩,⟨⟨Z737,Z4177,(R Z7410 u77 77),Z737⟩,⟨(R u32 Z1534 32),Z5453,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2275 112),(R Z6322 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3207,(R Z7005 u70 70),Z3207,Z3207⟩⟩,⟨⟨Z1014,Z4754,Z7529,Z1014⟩,⟨Z1750,Z5743,Z1750,Z1750⟩,⟨(R u48 Z2458 48),Z6546,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3427,(R Z7101 u71 71),Z3427,Z3427⟩⟩,⟨⟨(R u96 Z1235 96),Z5062,Z7701,(R u96 Z1235 96)⟩,⟨(R u37 Z1925 37),(R Z5970 u77 77),(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2807,(R Z6721 u70 70),Z2807,Z2807⟩,⟨Z3615,(R (R Z7201 u74 74) u77 77),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),Z3858,(R (R Z7327 u54 54) u118 118),(R (R Z538 u3 3) u9 9)⟩,⟨Z1411,Z5265,Z7839,Z1411⟩,⟨(R Z2188 u74 74),(R Z6192 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3052,(R (R Z6911 u70 70) u74 74),Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4277,(R Z7442 u77 77),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1576 32),Z5574,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2327,Z6360,Z2327,Z2327⟩,⟨Z3260,(R (R (R Z7030 u54 54) u70 70) u118 118),Z3260,Z3260⟩⟩,⟨⟨Z1034,Z4799,Z7555,Z1034⟩,⟨(R (R Z1812 u97 97) u115 115),Z5801,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2483 112),(R (R Z6581 u54 54) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3460,(R Z7133 u71 71),Z3460,Z3460⟩⟩,⟨⟨Z1287,Z5101,(R (R Z7726 u54 54) u118 118),Z1287⟩,⟨Z2009,Z6022,Z2009,Z2009⟩,⟨(R Z2866 u54 54),(R Z6755 u74 74),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3651,(R Z7221 u74 74),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3660,(R Z7226 u74 74),Z141⟩,⟨(R (R Z1305 u73 73) u81 81),Z5110,Z7731,(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R Z2027 u71 71) u101 101),(R (R Z6036 u70 70) u74 74),(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨Z2891,(R Z6762 u74 74),Z2891,Z2891⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3864,Z7343,(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1420 32),Z5280,(R (R Z7845 u54 54) u118 118),(R u32 Z1420 32)⟩,⟨Z2201,(R Z6198 u74 74),Z2201,Z2201⟩,⟨Z3075,(R Z6921 u70 70),Z3075,Z3075⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4341,(R (R (R Z7448 u54 54) u77 77) u118 118),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1581 32),Z5592,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2345 u77 77) u101 101),Z6380,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7042 u71 71) u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1039,Z4839,(R (R Z7560 u54 54) u118 118),Z1039⟩,⟨Z1818,Z5815,Z1818,Z1818⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6588,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3495,(R Z7139 u71 71),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3715,(R Z7259 u74 74),(R Z193 u66 66)⟩,⟨Z1340,Z5146,(R (R Z7760 u54 54) u118 118),Z1340⟩,⟨(R u112 Z2067 112),(R Z6090 u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2965,(R (R Z6813 u54 54) u118 118),Z2965,Z2965⟩⟩,⟨⟨(R Z613 u74 74),Z3885,Z7366,(R Z613 u74 74)⟩,⟨(R u96 Z1458 96),Z5349,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2226,Z6238,Z2226,Z2226⟩,⟨Z3119,(R Z6956 u70 70),Z3119,Z3119⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4593,(R Z7476 u77 77),(R (R Z933 u66 66) u81 81)⟩,⟨(R u32 Z1632 32),Z5682,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2385 112),Z6426,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3326,(R Z7065 u71 71),Z3326,Z3326⟩⟩,⟨⟨Z1154,Z4913,Z7595,Z1154⟩,⟨Z1850,Z5846,Z1850,Z1850⟩,⟨(R (R Z2651 u50 50) u51 51),Z6652,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3531,(R (R (R Z7164 u54 54) u71 71) u118 118),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z354,Z3774,(R (R (R Z7283 u54 54) u74 74) u118 118),Z354⟩,⟨Z1375,Z5197,(R (R Z7788 u54 54) u118 118),Z1375⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6130 u71 71),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2992,(R (R Z6851 u54 54) u118 118),Z2992,Z2992⟩⟩,⟨⟨Z690,Z4045,Z7394,Z690⟩,⟨(R u85 Z1510 85),Z5393,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2248 48),(R Z6294 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3157 u117 117),(R Z6989 u70 70),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z991,Z4705,Z7512,Z991⟩,⟨(R u96 Z1655 96),Z5707,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),(R (R Z6515 u54 54) u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3385,(R Z7086 u71 71),Z3385,Z3385⟩⟩,⟨⟨(R u32 Z1203 32),Z4992,Z7631,(R u32 Z1203 32)⟩,⟨Z1870,Z5872,Z1870,Z1870⟩,⟨(R Z2679 u115 115),(R (R Z6688 u54 54) u118 118),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3569,(R Z7184 u74 74),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z3832,Z7311,(R (R Z481 u2 2) u9 9)⟩,⟨Z1399,Z5247,Z7827,Z1399⟩,⟨Z2165,(R Z6164 u71 71),Z2165,Z2165⟩,⟨Z3026,(R (R Z6887 u70 70) u71 71),Z3026,Z3026⟩⟩,⟨⟨Z742,Z4201,(R (R (R Z7418 u54 54) u77 77) u118 118),Z742⟩,⟨(R u96 Z1549 96),Z5526,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2286 112),(R (R (R Z6330 u54 54) u77 77) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3226,(R Z7018 u70 70),Z3226,Z3226⟩⟩,⟨⟨Z1019,Z4763,Z7536,Z1019⟩,⟨(R (R Z1761 u66 66) u97 97),Z5760,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2472 112),(R (R Z6552 u54 54) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3436,(R Z7121 u71 71),Z3436,Z3436⟩⟩,⟨⟨(R u96 Z1244 96),Z5067,Z7715,(R u96 Z1244 96)⟩,⟨(R (R Z1972 u70 70) u101 101),Z5990,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2823,(R Z6732 u71 71),Z2823,Z2823⟩,⟨Z3620,(R Z7208 u74 74),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3666,(R Z7242 u74 74),Z161⟩,⟨Z1311,Z5120,Z7738,Z1311⟩,⟨(R u48 Z2032 48),(R Z6048 u70 70),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2927 113),Z6773,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z563 u67 67),Z3870,Z7349,(R Z563 u67 67)⟩,⟨(R u32 Z1430 32),Z5289,Z7849,(R u32 Z1430 32)⟩,⟨Z2205,(R Z6208 u74 74),Z2205,Z2205⟩,⟨Z3087,(R Z6931 u70 70),Z3087,Z3087⟩⟩,⟨⟨Z883,Z4397,(R Z7452 u77 77),Z883⟩,⟨(R u96 Z1601 96),Z5618,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2350 48),Z6392,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R (R Z7048 u54 54) u71 71) u74 74) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z4868,Z7564,(R u85 (R u69 Z1071 69) 85)⟩,⟨Z1825,Z5824,Z1825,Z1825⟩,⟨(R u113 Z2551 113),Z6600,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3501,(R Z7143 u71 71),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z267,Z3758,(R Z7263 u74 74),Z267⟩,⟨Z1355,Z5164,Z7766,Z1355⟩,⟨(R u112 Z2074 112),(R (R Z6102 u71 71) u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6830,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z621,Z3981,(R (R Z7378 u54 54) u118 118),Z621⟩,⟨Z1478,Z5362,Z1478,Z1478⟩,⟨Z2230,Z6244,Z2230,Z2230⟩,⟨(R Z3126 u57 57),(R Z6961 u70 70),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z958 u51 51),Z4625,(R (R (R Z7480 u54 54) u77 77) u118 118),(R Z958 u51 51)⟩,⟨(R u96 Z1643 96),Z5690,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2389 112),Z6438,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3333,(R (R Z7069 u71 71) u77 77),Z3333,Z3333⟩⟩,⟨⟨(R Z1170 u21 21),Z4921,Z7615,(R Z1170 u21 21)⟩,⟨Z1854,Z5854,Z1854,Z1854⟩,⟨Z2667,Z6664,Z2667,Z2667⟩,⟨Z3538,(R Z7168 u71 71),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z379,Z3800,(R Z7289 u74 74),Z379⟩,⟨Z1382,Z5211,Z7792,Z1382⟩,⟨Z2139,(R Z6142 u71 71),Z2139,Z2139⟩,⟨Z2996,Z6868,Z2996,Z2996⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u77 77),Z4121,(R Z7402 u77 77),(R (R (R Z719 u70 70) u74 74) u77 77)⟩,⟨(R u32 Z1521 32),Z5407,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2255 48),(R Z6306 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3180 u54 54),(R Z6995 u70 70),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z996,Z4734,Z7518,Z996⟩,⟨Z1712,Z5727,Z1712,Z1712⟩,⟨(R u112 Z2432 112),Z6528,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3399,(R Z7092 u71 71),Z3399,Z3399⟩⟩,⟨⟨(R u32 Z1215 32),Z5039,Z7691,(R u32 Z1215 32)⟩,⟨(R u37 Z1885 37),Z5951,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u49 (R u37 Z2698 37) 49),Z6704,(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,⟨Z3577,(R (R Z7188 u74 74) u77 77),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z518,Z3849,Z7316,Z518⟩,⟨Z1403,Z5258,Z7832,Z1403⟩,⟨Z2176,(R Z6172 u74 74),Z2176,Z2176⟩,⟨Z3038,(R (R Z6898 u70 70) u71 71),Z3038,Z3038⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z4225,(R Z7434 u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u96 Z1559 96),Z5541,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2305,(R Z6340 u77 77),Z2305,Z2305⟩,⟨Z3236,(R Z7023 u70 70),Z3236,Z3236⟩⟩,⟨⟨Z1024,Z4771,(R (R Z7547 u54 54) u118 118),Z1024⟩,⟨Z1770,Z5770,Z1770,Z1770⟩,⟨(R u112 Z2476 112),Z6561,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3443,(R Z7125 u71 71),Z3443,Z3443⟩⟩,⟨⟨Z1254,Z5071,Z7719,Z1254⟩,⟨(R (R Z1976 u70 70) u118 118),Z6002,(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z6746 u71 71),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3639,(R Z7212 u74 74),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3686,(R Z7247 u74 74),Z184⟩,⟨Z1317,Z5137,(R (R Z7749 u54 54) u118 118),Z1317⟩,⟨(R u48 Z2044 48),(R Z6074 u70 70),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2934 113),(R (R (R Z6788 u54 54) u77 77) u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z579,Z3875,Z7353,Z579⟩,⟨(R u96 Z1444 96),Z5303,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2209,(R (R (R Z6216 u54 54) u74 74) u118 118),Z2209,Z2209⟩,⟨Z3104,(R (R Z6939 u70 70) u77 77),Z3104,Z3104⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4449,(R Z7459 u77 77),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1605 96),Z5627,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2360 48),Z6406,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3318,(R Z7054 u71 71),Z3318,Z3318⟩⟩,⟨⟨Z1095,Z4902,Z7581,Z1095⟩,⟨Z1832,Z5828,Z1832,Z1832⟩,⟨(R u113 Z2558 113),(R (R Z6636 u54 54) u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3508,(R Z7154 u71 71),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z308,Z3762,(R Z7275 u74 74),Z308⟩,⟨(R Z1359 u74 74),Z5183,Z7778,(R Z1359 u74 74)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6114 u71 71),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2983,Z6835,Z2983,Z2983⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4001,Z7384,(R (R Z639 u5 5) u9 9)⟩,⟨(R Z1488 u21 21),Z5375,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2236,Z6268,Z2236,Z2236⟩,⟨Z3137,(R Z6968 u70 70),Z3137,Z3137⟩⟩,⟨⟨Z967,Z4649,(R Z7488 u77 77),Z967⟩,⟨(R u96 Z1647 96),Z5697,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2403 48),Z6448,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3351,(R (R Z7075 u71 71) u77 77),Z3351,Z3351⟩⟩,⟨⟨(R u85 Z1178 85),Z4929,Z7619,(R u85 Z1178 85)⟩,⟨Z1860,Z5860,Z1860,Z1860⟩,⟨Z2671,(R (R Z6674 u54 54) u118 118),Z2671,Z2671⟩,⟨Z3553,(R Z7172 u71 71),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z3824,(R Z7293 u77 77),(R (R Z403 u70 70) u71 71)⟩,⟨Z1388,Z5227,Z7796,Z1388⟩,⟨Z2144,(R (R (R Z6150 u54 54) u71 71) u118 118),Z2144,Z2144⟩,⟨Z3005,Z6873,Z3005,Z3005⟩⟩,⟨⟨Z724,Z4161,(R Z7407 u77 77),Z724⟩,⟨(R u32 Z1531 32),Z5416,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2269 112),(R Z6313 u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3190,(R Z7002 u70 70),Z3190,Z3190⟩⟩,⟨⟨Z1005,Z4750,Z7525,Z1005⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5738,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2436 112),Z6541,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3420,(R Z7097 u71 71),Z3420,Z3420⟩⟩,⟨⟨(R u32 Z1221 32),Z5058,Z7695,(R u32 Z1221 32)⟩,⟨(R u37 (R (R Z1896 u5 5) u33 33) 37),(R Z5962 u74 74),(R u37 (R (R Z1896 u5 5) u33 33) 37),(R u37 (R (R Z1896 u5 5) u33 33) 37)⟩,⟨Z2795,Z6712,Z2795,Z2795⟩,⟨Z3596,(R (R Z7196 u74 74) u77 77),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z533 u3 3) u9 9),Z3855,Z7322,(R (R Z533 u3 3) u9 9)⟩,⟨Z1408,Z5262,(R (R Z7836 u54 54) u118 118),Z1408⟩,⟨(R Z2185 u74 74),(R Z6182 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3049 u115 115),(R (R Z6906 u70 70) u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z777,Z4241,(R (R (R Z7439 u54 54) u77 77) u118 118),Z777⟩,⟨(R u32 Z1573 32),Z5562,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u37 Z2313 37),(R Z6348 u77 77),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3252,(R (R (R Z7027 u54 54) u70 70) u118 118),Z3252,Z3252⟩⟩,⟨⟨Z1029,Z4779,Z7551,Z1029⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5787,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),Z6576,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3449,(R Z7130 u71 71),Z3449,Z3449⟩⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5078,(R (R Z7723 u54 54) u118 118),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u37 Z1993 37),(R (R Z6012 u54 54) u118 118),(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨(R Z2861 u54 54),(R Z6751 u74 74),(R Z2861 u54 54),(R Z2861 u54 54)⟩,⟨Z3645,(R Z7217 u74 74),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3703,(R Z7254 u74 74),(R (R Z188 u66 66) u67 67)⟩,⟨Z1333,Z5142,Z7753,Z1333⟩,⟨(R u112 Z2058 112),(R (R (R Z6081 u54 54) u70 70) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2946,Z6802,Z2946,Z2946⟩⟩,⟨⟨Z591,Z3880,Z7359,Z591⟩,⟨(R u96 Z1451 96),Z5312,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2219,(R Z6226 u74 74),Z2219,Z2219⟩,⟨Z3109,(R Z6948 u70 70),Z3109,Z3109⟩⟩,⟨⟨Z927,Z4533,(R Z7471 u77 77),Z927⟩,⟨Z1624,Z5661,Z1624,Z1624⟩,⟨(R u112 Z2375 112),Z6414,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3322,(R Z7059 u71 71),Z3322,Z3322⟩⟩,⟨⟨(R u85 Z1122 85),Z4908,Z7590,(R u85 Z1122 85)⟩,⟨Z1845,Z5832,Z1845,Z1845⟩,⟨Z2646,Z6643,Z2646,Z2646⟩,⟨Z3514,(R Z7160 u71 71),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3767,(R Z7279 u74 74),(R (R Z322 u3 3) u5 5)⟩,⟨Z1369,Z5189,Z7783,Z1369⟩,⟨Z2110,(R Z6120 u71 71),Z2110,Z2110⟩,⟨Z2988,(R (R Z6843 u54 54) u118 118),Z2988,Z2988⟩⟩,⟨⟨Z676,Z4021,(R (R Z7389 u54 54) u118 118),Z676⟩,⟨(R u85 Z1501 85),Z5386,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2240,Z6280,Z2240,Z2240⟩,⟨(R Z3152 u117 117),(R Z6985 u70 70),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4689,(R (R Z7496 u54 54) u118 118),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1651 96),Z5702,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2408 48),Z6508,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3372,(R (R Z7081 u71 71) u77 77),Z3372,Z3372⟩⟩,⟨⟨(R u85 Z1189 85),Z4942,(R (R Z7624 u54 54) u118 118),(R u85 Z1189 85)⟩,⟨Z1866,Z5864,Z1866,Z1866⟩,⟨(R Z2675 u115 115),(R (R Z6680 u54 54) u118 118),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3561,(R Z7178 u74 74),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z472,Z3828,(R (R (R Z7302 u54 54) u77 77) u118 118),Z472⟩,⟨Z1395,Z5239,(R (R Z7823 u54 54) u118 118),Z1395⟩,⟨Z2155,(R Z6158 u71 71),Z2155,Z2155⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6877 u54 54) u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z738,Z4181,(R Z7412 u77 77),Z738⟩,⟨(R u32 Z1535 32),Z5459,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2279 112),(R Z6324 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3208 u118 118),(R Z7006 u70 70),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z1015,Z4755,Z7530,Z1015⟩,⟨Z1752,Z5744,Z1752,Z1752⟩,⟨(R u48 Z2461 48),Z6548,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3428,(R (R (R Z7102 u54 54) u71 71) u118 118),Z3428,Z3428⟩⟩,⟨⟨(R u96 Z1236 96),Z5063,Z7702,(R u96 Z1236 96)⟩,⟨(R u37 Z1929 37),Z5974,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨(R Z2810 u51 51),(R Z6725 u70 70),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3616,(R Z7202 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z544,Z3860,Z7328,Z544⟩,⟨Z1412,Z5266,Z7841,Z1412⟩,⟨Z2189,(R Z6193 u74 74),Z2189,Z2189⟩,⟨Z3054,(R (R (R (R Z6912 u54 54) u70 70) u74 74) u118 118),Z3054,Z3054⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4285,(R Z7443 u77 77),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1577 32),Z5576,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2333,Z6361,Z2333,Z2333⟩,⟨Z3261,(R Z7033 u70 70),Z3261,Z3261⟩⟩,⟨⟨Z1035,Z4805,Z7556,Z1035⟩,⟨(R (R Z1813 u67 67) u97 97),Z5811,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2484 112),(R (R Z6582 u54 54) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3465,(R Z7134 u71 71),Z3465,Z3465⟩⟩,⟨⟨Z1293,Z5103,Z7727,Z1293⟩,⟨Z2020,Z6026,Z2020,Z2020⟩,⟨Z2872,(R Z6758 u74 74),Z2872,Z2872⟩,⟨Z3652,(R (R (R Z7222 u54 54) u74 74) u118 118),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3661,(R Z7238 u74 74),Z158⟩,⟨(R (R Z1306 u73 73) u81 81),Z5114,Z7734,(R (R Z1306 u73 73) u81 81)⟩,⟨(R Z2028 u71 71),(R Z6038 u70 70),(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨(R Z2892 u118 118),(R Z6763 u74 74),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3866,Z7346,(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1424 32),Z5286,(R (R Z7846 u54 54) u118 118),(R u32 Z1424 32)⟩,⟨Z2202,(R Z6200 u74 74),Z2202,Z2202⟩,⟨Z3077,(R Z6925 u70 70),Z3077,Z3077⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4349,(R Z7449 u77 77),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1582 32),Z5595,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R Z6382 u54 54) u118 118),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7043 u71 71) u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1040,Z4843,Z7561,Z1040⟩,⟨Z1821,Z5816,Z1821,Z1821⟩,⟨(R u113 Z2508 113),Z6592,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3496,(R (R (R Z7140 u54 54) u71 71) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z261,Z3719,(R (R (R Z7260 u54 54) u74 74) u118 118),Z261⟩,⟨Z1342,Z5147,(R (R Z7761 u54 54) u118 118),Z1342⟩,⟨(R u112 Z2070 112),(R Z6092 u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6816,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z3886,Z7368,(R Z614 u74 74)⟩,⟨Z1466,Z5353,Z1466,Z1466⟩,⟨Z2227,Z6239,Z2227,Z2227⟩,⟨Z3120,(R Z6957 u70 70),Z3120,Z3120⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4601,(R Z7477 u77 77),(R (R Z934 u66 66) u81 81)⟩,⟨(R u32 Z1636 32),Z5683,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2386 112),Z6428,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3327,(R Z7066 u71 71),Z3327,Z3327⟩⟩,⟨⟨Z1165,Z4916,(R (R Z7600 u54 54) u118 118),Z1165⟩,⟨Z1851,Z5847,Z1851,Z1851⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6654 u54 54) u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3533,(R (R (R Z7165 u54 54) u71 71) u118 118),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z375,Z3793,(R (R (R Z7284 u54 54) u74 74) u118 118),Z375⟩,⟨Z1376,Z5198,(R (R Z7789 u54 54) u118 118),Z1376⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6133 u71 71),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2993,Z6852,Z2993,Z2993⟩⟩,⟨⟨Z695,Z4049,Z7397,Z695⟩,⟨(R Z1515 u77 77),Z5394,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u48 Z2249 48),(R Z6295 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3158,(R Z6990 u70 70),Z3158,Z3158⟩⟩,⟨⟨Z992,Z4717,Z7513,Z992⟩,⟨(R u96 Z1656 96),Z5712,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2429 112),(R (R Z6516 u54 54) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3394,(R Z7088 u71 71),Z3394,Z3394⟩⟩,⟨⟨(R u32 Z1209 32),Z5001,Z7632,(R u32 Z1209 32)⟩,⟨(R u37 Z1873 37),(R Z5883 u71 71),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2680,Z6692,Z2680,Z2680⟩,⟨Z3572,(R Z7185 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z3842,Z7313,(R (R Z483 u2 2) u9 9)⟩,⟨Z1400,Z5249,Z7829,Z1400⟩,⟨Z2167,(R Z6166 u71 71),Z2167,Z2167⟩,⟨Z3031,(R (R Z6890 u70 70) u71 71),Z3031,Z3031⟩⟩,⟨⟨Z747,Z4205,(R Z7420 u77 77),Z747⟩,⟨(R u96 Z1556 96),Z5529,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2287 112),(R (R (R Z6332 u54 54) u77 77) u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3228,(R Z7019 u70 70),Z3228,Z3228⟩⟩,⟨⟨Z1021,Z4767,Z7537,Z1021⟩,⟨(R (R Z1762 u66 66) u97 97),Z5764,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2473 112),Z6553,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3437,(R Z7122 u71 71),Z3437,Z3437⟩⟩,⟨⟨(R u96 Z1245 96),Z5068,Z7716,(R u96 Z1245 96)⟩,⟨(R (R (R Z1973 u70 70) u101 101) u118 118),Z5992,(R (R (R Z1973 u70 70) u101 101) u118 118),(R (R (R Z1973 u70 70) u101 101) u118 118)⟩,⟨Z2833,(R Z6737 u71 71),Z2833,Z2833⟩,⟨Z3632,(R Z7209 u74 74),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3668,(R (R (R Z7243 u54 54) u74 74) u118 118),(R (R Z162 u2 2) u3 3)⟩,⟨Z1312,Z5122,Z7739,Z1312⟩,⟨(R u48 Z2038 48),(R Z6050 u70 70),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2928 113),(R (R Z6774 u54 54) u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3871,Z7350,(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1431 32),Z5291,Z7850,(R u32 Z1431 32)⟩,⟨Z2206,(R Z6210 u74 74),Z2206,Z2206⟩,⟨Z3100,(R (R Z6932 u70 70) u77 77),Z3100,Z3100⟩⟩,⟨⟨Z894,Z4401,(R Z7454 u77 77),Z894⟩,⟨(R u96 Z1602 96),Z5621,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2351 48),Z6396,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7050 u71 71) u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z4875,Z7565,(R u85 (R u69 Z1076 69) 85)⟩,⟨Z1827,Z5825,Z1827,Z1827⟩,⟨(R u113 Z2552 113),Z6630,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3503,(R Z7144 u71 71),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3759,(R Z7264 u74 74),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1356 u74 74),Z5167,Z7767,(R Z1356 u74 74)⟩,⟨(R u112 Z2076 112),(R (R Z6104 u71 71) u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2973,Z6832,Z2973,Z2973⟩⟩,⟨⟨Z622,Z3985,Z7380,Z622⟩,⟨Z1482,Z5368,Z1482,Z1482⟩,⟨Z2231,Z6252,Z2231,Z2231⟩,⟨(R Z3127 u57 57),(R Z6964 u70 70),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4629,(R (R (R Z7481 u54 54) u77 77) u118 118),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1644 96),Z5692,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2390 112),Z6440,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3335,(R (R Z7071 u71 71) u77 77),Z3335,Z3335⟩⟩,⟨⟨(R Z1172 u21 21),Z4924,Z7616,(R Z1172 u21 21)⟩,⟨Z1856,Z5855,Z1856,Z1856⟩,⟨Z2668,Z6668,Z2668,Z2668⟩,⟨Z3539,(R Z7169 u71 71),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z398,Z3820,(R Z7290 u74 74),Z398⟩,⟨Z1383,Z5213,Z7793,Z1383⟩,⟨Z2141,(R Z6146 u71 71),Z2141,Z2141⟩,⟨Z2997,(R (R Z6869 u54 54) u118 118),Z2997,Z2997⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4129,(R Z7404 u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1522 32),Z5411,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),(R Z6308 u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3181,(R (R (R Z6996 u54 54) u70 70) u118 118),Z3181,Z3181⟩⟩,⟨⟨Z997,Z4740,Z7520,Z997⟩,⟨Z1723,Z5730,Z1723,Z1723⟩,⟨(R u112 Z2433 112),Z6532,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3412,(R Z7093 u71 71),Z3412,Z3412⟩⟩,⟨⟨(R u32 Z1216 32),Z5042,(R (R Z7692 u54 54) u118 118),(R u32 Z1216 32)⟩,⟨(R u37 (R Z1892 u33 33) 37),(R Z5953 u70 70),(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨Z2787,Z6705,Z2787,Z2787⟩,⟨Z3578,(R (R Z7191 u74 74) u77 77),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z519,Z3850,Z7317,Z519⟩,⟨Z1404,Z5259,(R (R Z7833 u54 54) u118 118),Z1404⟩,⟨Z2179,(R (R Z6174 u74 74) u77 77),Z2179,Z2179⟩,⟨Z3044,(R (R Z6899 u70 70) u71 71),Z3044,Z3044⟩⟩,⟨⟨(R Z773 u77 77),Z4229,(R Z7435 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1560 96),Z5543,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u37 Z2310 37),(R Z6342 u77 77),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3248,(R Z7024 u70 70),Z3248,Z3248⟩⟩,⟨⟨Z1025,Z4773,Z7548,Z1025⟩,⟨(R (R Z1786 u33 33) u51 51),Z5771,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2477 112),Z6564,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3445,(R Z7126 u71 71),Z3445,Z3445⟩⟩,⟨⟨Z1255,Z5072,Z7720,Z1255⟩,⟨Z1977,Z6006,Z1977,Z1977⟩,⟨(R Z2837 u117 117),(R Z6747 u71 71),(R Z2837 u117 117),(R Z2837 u117 117)⟩,⟨Z3641,(R Z7213 u74 74),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3697,(R Z7248 u74 74),Z185⟩,⟨Z1327,Z5138,Z7750,Z1327⟩,⟨(R u48 Z2047 48),(R Z6076 u70 70),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2936 113),Z6793,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z580,Z3877,Z7355,Z580⟩,⟨(R u96 Z1445 96),Z5304,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2212,(R Z6221 u74 74),Z2212,Z2212⟩,⟨Z3105,(R (R (R (R Z6941 u54 54) u70 70) u77 77) u118 118),Z3105,Z3105⟩⟩,⟨⟨Z920,Z4493,(R Z7460 u77 77),Z920⟩,⟨(R u96 Z1606 96),Z5638,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2361 48),Z6408,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3319,(R Z7055 u71 71),Z3319,Z3319⟩⟩,⟨⟨(R Z1116 u21 21),Z4903,(R (R Z7583 u54 54) u118 118),(R Z1116 u21 21)⟩,⟨Z1834,Z5829,Z1834,Z1834⟩,⟨(R Z2574 u118 118),Z6640,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3509,(R Z7157 u71 71),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z309,Z3763,(R Z7276 u74 74),Z309⟩,⟨Z1360,Z5184,Z7779,Z1360⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6116 u71 71),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2984,Z6836,Z2984,Z2984⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4005,Z7386,(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1490 u21 21),Z5381,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2237,Z6272,Z2237,Z2237⟩,⟨Z3141,(R Z6970 u70 70),Z3141,Z3141⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4661,Z7491,(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1648 96),Z5699,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2404 48),Z6493,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3352,(R (R Z7076 u71 71) u77 77),Z3352,Z3352⟩⟩,⟨⟨Z1181,Z4932,Z7620,Z1181⟩,⟨Z1863,Z5861,Z1863,Z1863⟩,⟨Z2672,(R (R Z6675 u54 54) u118 118),Z2672,Z2672⟩,⟨Z3555,(R Z7174 u74 74),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3825,(R Z7296 u77 77),(R Z404 u71 71)⟩,⟨Z1389,Z5230,(R (R Z7818 u54 54) u118 118),Z1389⟩,⟨Z2145,(R (R (R Z6152 u54 54) u71 71) u118 118),Z2145,Z2145⟩,⟨Z3006,(R (R Z6874 u54 54) u118 118),Z3006,Z3006⟩⟩,⟨⟨Z735,Z4169,(R Z7408 u77 77),Z735⟩,⟨(R u32 Z1532 32),Z5417,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2273 112),(R Z6314 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3191,(R Z7003 u70 70),Z3191,Z3191⟩⟩,⟨⟨Z1010,Z4751,(R (R Z7526 u54 54) u118 118),Z1010⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5741,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2437 112),Z6542,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3424,(R Z7098 u71 71),Z3424,Z3424⟩⟩,⟨⟨(R u96 Z1229 96),Z5059,Z7696,(R u96 Z1229 96)⟩,⟨(R u37 (R (R Z1897 u5 5) u33 33) 37),(R Z5964 u74 74),(R u37 (R (R Z1897 u5 5) u33 33) 37),(R u37 (R (R Z1897 u5 5) u33 33) 37)⟩,⟨Z2796,(R (R Z6714 u70 70) u74 74),Z2796,Z2796⟩,⟨Z3613,(R (R (R (R Z7197 u54 54) u74 74) u77 77) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),Z3856,Z7325,(R (R Z534 u3 3) u9 9)⟩,⟨Z1409,Z5263,Z7837,Z1409⟩,⟨(R Z2186 u74 74),(R Z6184 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3050 u115 115),(R (R Z6907 u70 70) u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4245,(R Z7440 u77 77),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1574 32),Z5563,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2314,Z6350,Z2314,Z2314⟩,⟨Z3258,(R (R (R Z7028 u54 54) u70 70) u118 118),Z3258,Z3258⟩⟩,⟨⟨Z1030,Z4782,(R (R Z7552 u54 54) u118 118),Z1030⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5788,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),Z6578,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3452,(R Z7131 u71 71),Z3452,Z3452⟩⟩,⟨⟨Z1281,Z5083,(R (R Z7724 u54 54) u118 118),Z1281⟩,⟨Z1996,Z6014,Z1996,Z1996⟩,⟨(R Z2864 u54 54),(R Z6753 u74 74),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3647,(R Z7218 u74 74),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3704,(R Z7255 u74 74),(R (R Z189 u66 66) u67 67)⟩,⟨Z1335,Z5143,(R (R Z7754 u54 54) u118 118),Z1335⟩,⟨(R u112 Z2061 112),(R (R (R Z6082 u54 54) u70 70) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2958,Z6805,Z2958,Z2958⟩⟩,⟨⟨Z599,Z3881,Z7360,Z599⟩,⟨(R u96 Z1452 96),Z5342,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2223,(R Z6228 u74 74),Z2223,Z2223⟩,⟨Z3113,(R Z6950 u70 70),Z3113,Z3113⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4545,(R Z7472 u77 77),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1628 32),Z5671,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2376 112),Z6416,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3323,(R Z7062 u71 71),Z3323,Z3323⟩⟩,⟨⟨(R u85 Z1126 85),Z4910,Z7591,(R u85 Z1126 85)⟩,⟨Z1846,Z5833,Z1846,Z1846⟩,⟨Z2647,Z6646,Z2647,Z2647⟩,⟨Z3515,(R Z7161 u71 71),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3769,(R Z7280 u74 74),(R (R Z323 u3 3) u5 5)⟩,⟨Z1371,Z5192,Z7784,Z1371⟩,⟨(R Z2130 u97 97),(R Z6126 u71 71),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2989,Z6846,Z2989,Z2989⟩⟩,⟨⟨Z677,Z4029,(R (R Z7390 u54 54) u118 118),Z677⟩,⟨(R u85 Z1503 85),Z5388,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2241,Z6288,Z2241,Z2241⟩,⟨(R Z3153 u117 117),(R Z6986 u70 70),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4693,Z7497,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1652 96),Z5703,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2409 48),Z6510,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3373,(R Z7082 u71 71),Z3373,Z3373⟩⟩,⟨⟨Z1192,Z4946,(R (R Z7625 u54 54) u118 118),Z1192⟩,⟨Z1867,Z5867,Z1867,Z1867⟩,⟨(R Z2676 u115 115),(R (R Z6682 u54 54) u118 118),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3563,(R Z7179 u74 74),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z475,Z3829,Z7307,Z475⟩,⟨Z1396,Z5240,(R (R Z7824 u54 54) u118 118),Z1396⟩,⟨Z2156,(R Z6160 u71 71),Z2156,Z2156⟩,⟨(R (R Z3021 u51 51) u57 57),Z6879,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z739,Z4185,(R Z7414 u77 77),Z739⟩,⟨(R u96 Z1546 96),Z5480,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2280 112),(R Z6325 u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3210 u118 118),(R Z7007 u70 70),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z1016,Z4757,Z7532,Z1016⟩,⟨Z1755,Z5745,Z1755,Z1755⟩,⟨(R u48 Z2466 48),(R (R Z6549 u54 54) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3430,(R Z7103 u71 71),Z3430,Z3430⟩⟩,⟨⟨(R u96 Z1238 96),Z5064,Z7712,(R u96 Z1238 96)⟩,⟨(R u37 Z1931 37),Z5978,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R Z2813 u51 51),(R (R (R Z6726 u54 54) u70 70) u118 118),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3617,(R Z7204 u74 74),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z545,Z3861,Z7329,Z545⟩,⟨Z1413,Z5267,Z7842,Z1413⟩,⟨Z2191,(R Z6194 u74 74),Z2191,Z2191⟩,⟨Z3067,(R (R Z6914 u70 70) u74 74),Z3067,Z3067⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4293,(R Z7444 u77 77),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1578 32),Z5580,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2342 u101 101),Z6368,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3262,(R Z7036 u70 70),Z3262,Z3262⟩⟩,⟨⟨Z1036,Z4817,(R (R Z7557 u54 54) u118 118),Z1036⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5812,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2485 112),(R (R Z6584 u54 54) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3488,(R Z7135 u71 71),Z3488,Z3488⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5104,Z7728,(R (R Z1301 u73 73) u81 81)⟩,⟨(R Z2024 u101 101),(R (R Z6030 u70 70) u71 71),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2873,(R (R (R Z6759 u54 54) u74 74) u118 118),Z2873,Z2873⟩,⟨Z3654,(R Z7223 u74 74),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3663,(R Z7239 u74 74),Z159⟩,⟨Z1307,Z5118,(R (R Z7736 u54 54) u118 118),Z1307⟩,⟨(R (R Z2029 u71 71) u101 101),(R (R Z6042 u70 70) u77 77),(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨(R u113 Z2921 113),Z6766,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z561 u73 73),Z3868,Z7347,(R Z561 u73 73)⟩,⟨(R u32 Z1425 32),Z5287,(R (R Z7847 u54 54) u118 118),(R u32 Z1425 32)⟩,⟨Z2203,(R Z6205 u74 74),Z2203,Z2203⟩,⟨Z3078,(R (R (R Z6927 u54 54) u70 70) u118 118),Z3078,Z3078⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4365,(R Z7450 u77 77),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1599 96),Z5597,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2347 u77 77) u101 101),(R (R Z6384 u54 54) u118 118),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7044 u71 71) u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1041,Z4848,Z7562,Z1041⟩,⟨Z1822,Z5820,Z1822,Z1822⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z6594,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3498,(R Z7141 u71 71),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z262,Z3724,(R Z7261 u74 74),Z262⟩,⟨Z1348,Z5152,(R (R Z7762 u54 54) u118 118),Z1348⟩,⟨(R u112 Z2071 112),(R Z6094 u70 70),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6817,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z616,Z3973,Z7369,Z616⟩,⟨Z1472,Z5355,Z1472,Z1472⟩,⟨Z2228,Z6240,Z2228,Z2228⟩,⟨Z3121,(R Z6958 u70 70),Z3121,Z3121⟩⟩,⟨⟨Z936,Z4605,(R Z7478 u77 77),Z936⟩,⟨(R u32 Z1637 32),Z5684,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2387 112),(R (R Z6432 u54 54) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3328,(R Z7067 u71 71),Z3328,Z3328⟩⟩,⟨⟨Z1167,Z4917,(R (R Z7613 u54 54) u118 118),Z1167⟩,⟨Z1852,Z5851,Z1852,Z1852⟩,⟨Z2665,(R (R Z6656 u54 54) u118 118),Z2665,Z2665⟩,⟨Z3534,(R (R (R Z7166 u54 54) u71 71) u118 118),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z377,Z3794,(R (R (R Z7285 u54 54) u74 74) u118 118),Z377⟩,⟨Z1380,Z5202,(R (R Z7790 u54 54) u118 118),Z1380⟩,⟨Z2136,(R Z6134 u71 71),Z2136,Z2136⟩,⟨Z2994,Z6863,Z2994,Z2994⟩⟩,⟨⟨Z697,Z4053,(R Z7398 u77 77),Z697⟩,⟨Z1519,Z5400,Z1519,Z1519⟩,⟨(R u48 Z2253 48),(R Z6298 u77 77),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3164,(R Z6991 u70 70),Z3164,Z3164⟩⟩,⟨⟨Z993,Z4729,Z7515,Z993⟩,⟨(R u96 Z1657 96),Z5720,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2430 112),Z6520,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3395,(R (R (R Z7090 u54 54) u71 71) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u32 Z1210 32),Z5007,Z7688,(R u32 Z1210 32)⟩,⟨(R u37 Z1874 37),(R Z5887 u74 74),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u49 Z2692 49),Z6696,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3574,(R Z7186 u74 74),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z3847,Z7314,(R (R Z484 u2 2) u9 9)⟩,⟨Z1401,Z5252,Z7830,Z1401⟩,⟨Z2168,(R Z6168 u71 71),Z2168,Z2168⟩,⟨Z3032,(R (R Z6892 u70 70) u71 71),Z3032,Z3032⟩⟩,⟨⟨Z749,Z4209,(R Z7421 u77 77),Z749⟩,⟨(R u96 Z1557 96),Z5537,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,(R Z6336 u77 77),Z2295,Z2295⟩,⟨Z3234,(R Z7021 u70 70),Z3234,Z3234⟩⟩,⟨⟨Z1022,Z4768,Z7538,Z1022⟩,⟨(R (R Z1763 u66 66) u97 97),Z5765,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2474 112),Z6556,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3439,(R (R (R Z7123 u54 54) u71 71) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R u96 Z1247 96),Z5069,Z7717,(R u96 Z1247 96)⟩,⟨(R (R (R Z1974 u70 70) u101 101) u118 118),Z5994,(R (R (R Z1974 u70 70) u101 101) u118 118),(R (R (R Z1974 u70 70) u101 101) u118 118)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z6738 u71 71),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3633,(R (R (R Z7210 u54 54) u74 74) u118 118),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3670,(R Z7244 u74 74),(R (R Z164 u2 2) u3 3)⟩,⟨Z1315,Z5127,Z7740,Z1315⟩,⟨(R u48 Z2039 48),(R Z6058 u70 70),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2930 113),Z6777,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z565,Z3872,Z7351,Z565⟩,⟨(R u32 Z1432 32),Z5293,Z7851,(R u32 Z1432 32)⟩,⟨Z2207,(R Z6212 u74 74),Z2207,Z2207⟩,⟨Z3101,(R (R Z6933 u70 70) u77 77),Z3101,Z3101⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4405,(R (R (R Z7456 u54 54) u77 77) u118 118),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1603 96),Z5624,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2352 48),Z6397,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7051 u71 71) u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z4878,Z7566,(R u85 (R u69 Z1082 69) 85)⟩,⟨Z1828,Z5826,Z1828,Z1828⟩,⟨(R u113 Z2556 113),Z6632,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3505,(R Z7152 u71 71),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3760,(R (R (R Z7273 u54 54) u74 74) u118 118),(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1357 u74 74),Z5173,Z7768,(R Z1357 u74 74)⟩,⟨Z2083,(R Z6106 u71 71),Z2083,Z2083⟩,⟨Z2976,Z6833,Z2976,Z2976⟩⟩,⟨⟨Z628,Z3989,Z7382,Z628⟩,⟨Z1485,Z5373,Z1485,Z1485⟩,⟨Z2232,Z6254,Z2232,Z2232⟩,⟨(R Z3130 u57 57),(R Z6965 u70 70),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4633,(R (R (R Z7482 u54 54) u77 77) u118 118),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1645 96),Z5693,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2401,Z6444,Z2401,Z2401⟩,⟨Z3337,(R (R Z7072 u71 71) u77 77),Z3337,Z3337⟩⟩,⟨⟨Z1173,Z4926,Z7617,Z1173⟩,⟨Z1857,Z5856,Z1857,Z1857⟩,⟨Z2669,Z6672,Z2669,Z2669⟩,⟨Z3540,(R Z7170 u71 71),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3821,(R Z7291 u74 74),(R (R Z400 u70 70) u71 71)⟩,⟨Z1385,Z5217,Z7794,Z1385⟩,⟨Z2142,(R Z6148 u71 71),Z2142,Z2142⟩,⟨Z2998,Z6870,Z2998,Z2998⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z4145,(R Z7405 u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u32 Z1523 32),Z5413,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),(R Z6309 u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3182 u54 54),(R Z6997 u70 70),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z998,Z4744,Z7521,Z998⟩,⟨(R (R Z1734 u2 2) u33 33),Z5731,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2434 112),Z6534,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3417,(R Z7094 u71 71),Z3417,Z3417⟩⟩,⟨⟨(R u32 Z1218 32),Z5056,Z7693,(R u32 Z1218 32)⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),(R Z5954 u70 70),(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨Z2789,Z6708,Z2789,Z2789⟩,⟨Z3591,(R (R Z7192 u74 74) u77 77),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z522,Z3852,Z7318,Z522⟩,⟨Z1406,Z5260,(R (R Z7834 u54 54) u118 118),Z1406⟩,⟨Z2183,(R Z6178 u74 74),Z2183,Z2183⟩,⟨(R Z3046 u115 115),(R (R Z6903 u70 70) u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z4233,(R Z7437 u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u96 Z1561 96),Z5560,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2311,(R Z6344 u77 77),Z2311,Z2311⟩,⟨Z3250,(R Z7025 u70 70),Z3250,Z3250⟩⟩,⟨⟨Z1027,Z4775,Z7549,Z1027⟩,⟨(R (R Z1787 u3 3) u33 33),Z5784,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2478 112),Z6566,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3446,(R Z7127 u71 71),Z3446,Z3446⟩⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5075,Z7721,(R (R Z1278 u9 9) u57 57)⟩,⟨(R u37 Z1989 37),Z6008,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6748 u74 74),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3642,(R Z7214 u74 74),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3699,(R Z7251 u74 74),Z186⟩,⟨Z1328,Z5140,Z7751,Z1328⟩,⟨(R u48 Z2048 48),(R Z6078 u70 70),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2937 113),Z6799,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z588,Z3878,(R (R Z7357 u54 54) u118 118),Z588⟩,⟨(R u96 Z1446 96),Z5305,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2214,(R Z6222 u74 74),Z2214,Z2214⟩,⟨Z3107,(R (R Z6944 u70 70) u77 77),Z3107,Z3107⟩⟩,⟨⟨Z922,Z4509,(R Z7468 u77 77),Z922⟩,⟨(R u96 Z1607 96),Z5652,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2363 48),Z6409,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3320,(R Z7057 u71 71),Z3320,Z3320⟩⟩,⟨⟨(R (R Z1117 u21 21) u54 54),Z4904,Z7585,(R (R Z1117 u21 21) u54 54)⟩,⟨Z1843,Z5830,Z1843,Z1843⟩,⟨Z2628,Z6641,Z2628,Z2628⟩,⟨Z3510,(R (R (R Z7158 u54 54) u71 71) u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z310,Z3764,(R Z7277 u74 74),Z310⟩,⟨Z1362,Z5185,Z7781,Z1362⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6118 u71 71),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2985,Z6837,Z2985,Z2985⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4013,Z7387,(R (R Z643 u5 5) u9 9)⟩,⟨(R u85 Z1497 85),Z5382,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2238,(R (R Z6274 u54 54) u118 118),Z2238,Z2238⟩,⟨Z3144,(R Z6982 u70 70),Z3144,Z3144⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4673,Z7492,(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1649 96),Z5700,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2405 48),Z6495,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3357,(R (R (R (R Z7077 u54 54) u71 71) u77 77) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u85 Z1185 85),Z4939,Z7622,(R u85 Z1185 85)⟩,⟨Z1864,Z5862,Z1864,Z1864⟩,⟨Z2673,(R (R Z6676 u54 54) u118 118),Z2673,Z2673⟩,⟨Z3559,(R Z7175 u74 74),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z405 u70 70),Z3826,(R Z7297 u77 77),(R Z405 u70 70)⟩,⟨Z1390,Z5235,Z7819,Z1390⟩,⟨Z2146,(R Z6153 u71 71),Z2146,Z2146⟩,⟨Z3009,(R (R Z6875 u54 54) u118 118),Z3009,Z3009⟩⟩,⟨⟨Z736,Z4173,(R Z7409 u77 77),Z736⟩,⟨(R u32 Z1533 32),Z5422,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2274 112),(R Z6316 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3206 u118 118),(R (R (R Z7004 u54 54) u70 70) u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z1011,Z4752,Z7528,Z1011⟩,⟨Z1749,Z5742,Z1749,Z1749⟩,⟨(R u48 Z2457 48),Z6544,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3425,(R Z7100 u71 71),Z3425,Z3425⟩⟩,⟨⟨(R u96 Z1232 96),Z5060,(R (R Z7700 u54 54) u118 118),(R u96 Z1232 96)⟩,⟨Z1924,Z5966,Z1924,Z1924⟩,⟨Z2797,(R Z6720 u70 70),Z2797,Z2797⟩,⟨Z3614,(R (R Z7199 u74 74) u77 77),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),Z3857,Z7326,(R (R Z536 u3 3) u9 9)⟩,⟨Z1410,Z5264,Z7838,Z1410⟩,⟨(R Z2187 u74 74),(R Z6190 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3051 u115 115),(R (R Z6908 u70 70) u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4249,(R Z7441 u77 77),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1575 32),Z5564,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u37 Z2315 37),Z6358,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3259,(R (R (R Z7029 u54 54) u70 70) u118 118),Z3259,Z3259⟩⟩,⟨⟨Z1031,Z4787,Z7554,Z1031⟩,⟨Z1796,Z5797,Z1796,Z1796⟩,⟨(R u112 Z2482 112),Z6580,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3456,(R (R (R Z7132 u54 54) u71 71) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z1284,Z5097,(R (R Z7725 u54 54) u118 118),Z1284⟩,⟨Z2002,Z6020,Z2002,Z2002⟩,⟨Z2865,(R Z6754 u74 74),Z2865,Z2865⟩,⟨Z3649,(R Z7220 u74 74),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3706,(R Z7256 u74 74),(R (R Z190 u66 66) u67 67)⟩,⟨Z1337,Z5144,Z7758,Z1337⟩,⟨(R u112 Z2064 112),(R (R (R Z6083 u54 54) u70 70) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2959,Z6808,Z2959,Z2959⟩⟩,⟨⟨Z600,Z3882,Z7364,Z600⟩,⟨(R u96 Z1456 96),Z5345,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2224,(R Z6230 u74 74),Z2224,Z2224⟩,⟨Z3114,(R Z6952 u70 70),Z3114,Z3114⟩⟩,⟨⟨(R Z931 u81 81),Z4549,(R Z7473 u77 77),(R Z931 u81 81)⟩,⟨(R u32 Z1629 32),Z5679,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2377 112),Z6422,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3324,(R (R (R Z7063 u54 54) u71 71) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R (R Z1147 u70 70) u118 118),Z4911,(R (R Z7592 u54 54) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨Z1847,Z5836,Z1847,Z1847⟩,⟨Z2648,Z6648,Z2648,Z2648⟩,⟨Z3527,(R Z7162 u71 71),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3771,(R Z7281 u74 74),(R (R Z326 u3 3) u5 5)⟩,⟨Z1373,Z5195,Z7785,Z1373⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6128 u71 71),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2990,Z6847,Z2990,Z2990⟩⟩,⟨⟨Z678,Z4033,(R (R Z7391 u54 54) u118 118),Z678⟩,⟨Z1505,Z5389,Z1505,Z1505⟩,⟨(R u48 Z2243 48),Z6290,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3155 u117 117),(R (R (R Z6987 u54 54) u70 70) u118 118),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z989,Z4697,Z7499,Z989⟩,⟨(R u96 Z1653 96),Z5704,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),Z6512,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3375,(R Z7084 u71 71),Z3375,Z3375⟩⟩,⟨⟨(R Z1199 u71 71),Z4979,(R (R Z7626 u54 54) u118 118),(R Z1199 u71 71)⟩,⟨Z1868,Z5868,Z1868,Z1868⟩,⟨(R Z2677 u115 115),(R (R Z6684 u54 54) u118 118),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3564,(R Z7181 u74 74),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z478,Z3830,Z7309,Z478⟩,⟨Z1397,Z5241,(R (R Z7825 u54 54) u118 118),Z1397⟩,⟨Z2162,(R Z6162 u71 71),Z2162,Z2162⟩,⟨(R (R Z3023 u51 51) u57 57),Z6880,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z740,Z4193,(R Z7416 u77 77),Z740⟩,⟨(R u96 Z1547 96),Z5501,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2281 112),(R Z6326 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3211,(R Z7008 u70 70),Z3211,Z3211⟩⟩,⟨⟨Z1017,Z4758,(R (R Z7534 u54 54) u118 118),Z1017⟩,⟨(R Z1759 u97 97),Z5746,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2467 48),(R (R Z6550 u54 54) u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3433,(R Z7106 u71 71),Z3433,Z3433⟩⟩,⟨⟨(R u96 Z1241 96),Z5065,(R (R Z7713 u54 54) u118 118),(R u96 Z1241 96)⟩,⟨(R u37 Z1933 37),Z5979,(R u37 Z1933 37),(R u37 Z1933 37)⟩,⟨Z2821,(R Z6730 u70 70),Z2821,Z2821⟩,⟨Z3618,(R Z7205 u74 74),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z548,Z3862,Z7330,Z548⟩,⟨(R u32 Z1418 32),Z5272,(R (R Z7843 u54 54) u118 118),(R u32 Z1418 32)⟩,⟨Z2193,(R Z6196 u74 74),Z2193,Z2193⟩,⟨Z3073,(R (R Z6916 u70 70) u74 74),Z3073,Z3073⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4309,(R Z7446 u77 77),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1579 32),Z5585,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2343 u77 77) u101 101),Z6374,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3264,(R (R Z7037 u71 71) u74 74),Z3264,Z3264⟩⟩,⟨⟨Z1037,Z4821,(R (R Z7558 u54 54) u118 118),Z1037⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5813,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2487 112),Z6585,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3489,(R Z7136 u71 71),Z3489,Z3489⟩⟩,⟨⟨(R Z1302 u81 81),Z5106,Z7729,(R Z1302 u81 81)⟩,⟨(R (R Z2025 u71 71) u101 101),(R (R Z6032 u70 70) u71 71),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨(R Z2888 u118 118),(R Z6760 u74 74),(R Z2888 u118 118),(R Z2888 u118 118)⟩,⟨Z3656,(R Z7224 u74 74),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35507 ok35507)
