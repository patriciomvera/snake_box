import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s19142 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 17247879188) (lf 1204359) (lf 1204359)) (node (lf 135801968418983) (lf 84669777526804) (lf 135801968418983) (lf 135801968418983)) (lf 1810649) (lf 6863008536317934354460)) (node (node (lf 44531361898509) (lf 1157559260223012968) (lf 44531361898509) (lf 44531361898509)) (node (lf 499761) (lf 9002758790178584969242) (lf 499761) (lf 499761)) (lf 138555110105300) (lf 9371864816135868874792)) (node (node (lf 990895282853224588) (lf 747672309900558344) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 114912858267791) (lf 91267652993062) (lf 114912858267791) (lf 114912858267791)) (lf 1056881) (lf 8043681238323460374586)) (node (node (lf 12684992677) (lf 7748524300655548481548) (lf 12684992677) (lf 12684992677)) (lf 16711885015) (lf 3506545) (lf 9372081028500401651824))) (node (node (node (lf 13356032135) (lf 801730904430362660) (lf 13356032135) (lf 13356032135)) (node (lf 12416622761) (lf 945853783786012692) (lf 12416622761) (lf 12416622761)) (lf 61579698176040) (lf 8855419025868775440412)) (node (node (lf 29139004497941) (lf 630578715964833800) (lf 29139004497941) (lf 29139004497941)) (node (lf 2105505) (lf 1098962979258974234) (lf 2105505) (lf 2105505)) (lf 1144050661371592886) (lf 9298077842039919706156)) (node (node (lf 1319069) (lf 1098953083654324232) (lf 1319069) (lf 1319069)) (node (lf 14027448521) (lf 97864722759730) (lf 14027448521) (lf 14027448521)) (lf 3408153) (lf 9372026955618059157562)) (node (node (lf 3288702993) (lf 1044912087552032780) (lf 3288702993) (lf 3288702993)) (lf 999920078253867162) (lf 3383707) (lf 141296371859464))) (node (node (node (lf 900812294115631238) (lf 1157540564901183538) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 855787295844221082) (lf 7248363540) (lf 855787295844221082) (lf 855787295844221082)) (lf 68177238007852) (lf 7379535385880762466334)) (node (node (lf 14429905055) (lf 6567680476157833232392) (lf 14429905055) (lf 14429905055)) (node (lf 113263121064070) (lf 7305658340891777351716) (lf 113263121064070) (lf 113263121064070)) (lf 9445854496202495295672) (lf 9371873826633658515502)) (node (node (lf 96218610196615) (lf 639588120282644492) (lf 96218610196615) (lf 96218610196615)) (node (lf 119860996235410) (lf 135248118464586) (lf 119860996235410) (lf 119860996235410)) (lf 3391789) (lf 9372081008709192351820)) (node (node (lf 3892756531) (lf 6051225688587089690638) (lf 3892756531) (lf 3892756531)) (lf 14832804045) (lf 9372026932528314974224) (lf 1157552656979132428))) (node (node (node (lf 918828892453732493) (lf 141300532723782) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8523341883) (lf 8188182548) (lf 8523341883) (lf 8523341883)) (lf 140753663492272) (lf 8043735266125826129950)) (node (node (lf 49481915793435) (lf 7748326140072920563720) (lf 49481915793435) (lf 49481915793435)) (node (lf 49483258363979) (lf 945846089083928612) (lf 49483258363979) (lf 49483258363979)) (lf 140754468700348) (lf 9150485880549023481910)) (node (node (lf 128104984289445) (lf 6567734521552385032204) (lf 128104984289445) (lf 128104984289445)) (lf 135804116164807) (lf 3490121) (lf 9372081013107238862932)) (node (node (lf 101716973740197) (lf 747675611656667150) (lf 101716973740197) (lf 101716973740197)) (lf 14967038159) (lf 6862900449926877265948) (lf 141296774529038)))) (node (node (node (node (lf 303113) (lf 738678859909857306) (lf 303113) (lf 303113)) (node (lf 9076653869361651925158) (lf 891802890870751252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1777873) (lf 8043618171436002656284)) (node (node (lf 82209907429036952849072136) (lf 17247879276) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1564849) (lf 7748434236359582302234) (lf 1564849) (lf 1564849)) (lf 1135043461982617780) (lf 8855401018067335692328)) (node (node (lf 10551960966121102983182) (lf 7305712368694143107080) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 114363102445710) (lf 1098969576329035814) (lf 114363102445710) (lf 114363102445710)) (lf 2105585) (lf 8855364999165921312826)) (node (node (lf 103915460010125) (lf 945832893065281548) (lf 103915460010125) (lf 103915460010125)) (lf 16711884953) (lf 3424633) (lf 10805583994))) (node (node (node (lf 40133852274697) (lf 1157560355171254308) (lf 40133852274697) (lf 40133852274697)) (node (lf 16711622825) (lf 1107983372787269652) (lf 16711622825) (lf 16711622825)) (lf 132506789159081) (lf 9372026939125384740892)) (node (node (lf 10671562899) (lf 7305541231908302716936) (lf 10671562899) (lf 10671562899)) (node (lf 1671368) (lf 945840591391571994) (lf 1671368) (lf 1671368)) (lf 66528440393833) (lf 9371873825534146887724)) (node (node (lf 99517413531813) (lf 9002956938666584981512) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027432081) (lf 945864778902487110) (lf 14027432081) (lf 14027432081)) (lf 3522841) (lf 9150548940839411433544)) (node (node (lf 7583703057) (lf 693632409685622798) (lf 7583703057) (lf 7583703057)) (lf 6241869901) (lf 5829873768000938803216) (lf 88519813840904))) (node (node (node (lf 24740957921293) (lf 1157559256599134258) (lf 24740957921293) (lf 24740957921293)) (node (lf 8389107765) (lf 8187887636) (lf 8389107765) (lf 8389107765)) (lf 69826572574767) (lf 7896044219945569435678)) (node (node (lf 963870386419859602) (lf 891787497707831304) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 57729259986953) (lf 801730898591891492) (lf 57729259986953) (lf 57729259986953)) (lf 69827243499579) (lf 9371927869829187059758)) (node (node (lf 1384489) (lf 693631310173995020) (lf 1384489) (lf 1384489)) (lf 12544308438262711230484) (lf 3424565) (lf 9298122896727891165262)) (node (node (lf 102816619585683) (lf 7748326143371455447054) (lf 102816619585683) (lf 102816619585683)) (lf 14832738461) (lf 8043483061248158040088) (lf 141296640409612))) (node (node (node (lf 96216999387271) (lf 10805428298) (lf 96216999387271) (lf 96216999387271)) (node (lf 8523341855) (lf 7305649328194964455450) (lf 8523341855) (lf 8523341855)) (lf 68727597867093) (lf 9298140884738121613342)) (node (node (lf 102815008776339) (lf 9002704737087451774984) (lf 102815008776339) (lf 102815008776339)) (node (lf 1679437) (lf 801731998103519270) (lf 1679437) (lf 1679437)) (lf 69826975227999) (lf 8855364996966898057270)) (node (node (lf 6789194545579406164104) (lf 693631315811188748) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 16577650887) (lf 3490125) (lf 9371927891819419615318)) (node (node (lf 134702859460773) (lf 8560090969007209201678) (lf 134702859460773) (lf 134702859460773)) (lf 17114587295) (lf 7895918118056491204636) (lf 90170758299668)))) (node (node (node (node (lf 1122439) (lf 1157540563290570778) (lf 1122439) (lf 1122439)) (node (lf 8120639541) (lf 90168141053972) (lf 8120639541) (lf 8120639541)) (lf 1712289) (lf 9371783744745506291740)) (node (node (lf 7674638256168252850312) (lf 17247977580) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1548465) (lf 8560181047596826542106) (lf 1548465) (lf 1548465)) (lf 66528440148023) (lf 9150566937645734903848)) (node (node (lf 12819095695) (lf 801715507710803976) (lf 12819095695) (lf 12819095695)) (node (lf 7583965263) (lf 891810590136778802) (lf 7583965263) (lf 7583965263)) (lf 3514795) (lf 8043744288718243676218)) (node (node (lf 11879702671) (lf 1098955282677579788) (lf 11879702671) (lf 11879702671)) (lf 52232909905947) (lf 3539321) (lf 1157503178686709768))) (node (node (node (lf 110510650499207) (lf 1157552658723962918) (lf 110510650499207) (lf 110510650499207)) (node (lf 11585104751533025091634) (lf 1044943972181000212) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 131957033337000) (lf 8043537107742221467678)) (node (node (lf 14429708441) (lf 630578722004631560) (lf 14429708441) (lf 14429708441)) (node (lf 47284235075655) (lf 1044919783193903130) (lf 47284235075655) (lf 47284235075655)) (lf 113643749955258445145505848) (lf 9372080991117006307372)) (node (node (lf 12081004709) (lf 74774978854920) (lf 12081004709) (lf 12081004709)) (node (lf 5772050515) (lf 9002956972751445442630) (lf 5772050515) (lf 5772050515)) (lf 3359007) (lf 9372081006510169096264)) (node (node (lf 11879686289) (lf 891790796242714638) (lf 11879686289) (lf 11879686289)) (lf 6241820701) (lf 6862900443329807499280) (lf 141296639574028))) (node (node (node (lf 42334217805837) (lf 141300532330566) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685107373) (lf 1098993765584617492) (lf 12685107373) (lf 12685107373)) (lf 69276749652014) (lf 9297996769550045495326)) (node (node (lf 10330573028833030774792) (lf 74774038609928) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 14564270279) (lf 891802894360690724) (lf 14564270279) (lf 14564270279)) (lf 69277487677498) (lf 9371765743541136310324)) (node (node (lf 57727649128457) (lf 76970780164108) (lf 57727649128457) (lf 57727649128457)) (lf 16443449557) (lf 3375425) (lf 9298140911126400680014)) (node (node (lf 102266796662930) (lf 7748371179367729233934) (lf 102266796662930) (lf 102266796662930)) (lf 8523604055) (lf 9371765728147973521432) (lf 747686058359308302))) (node (node (node (lf 113811198828687) (lf 1157552661676752978) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819292335) (lf 738675008532152346) (lf 12819292335) (lf 12819292335)) (lf 68177774944340) (lf 7379517376979811090472)) (node (node (lf 981886983818403986) (lf 7305649318299359805448) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14027432077) (lf 891803993067012134) (lf 14027432077) (lf 14027432077)) (lf 115457138711701987074490430) (lf 9298122883533751631926)) (node (node (lf 1433773) (lf 7748380185467472363532) (lf 1433773) (lf 1433773)) (lf 5973401625) (lf 3440993) (lf 9372062999808240975958)) (node (node (lf 1098981675520925860) (lf 738675003700232212) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1056857) (lf 9297870667660967264284) (lf 141299189956628)))) (node (node (node (node (lf 11208351879) (lf 141297579835418) (lf 11208351879) (lf 11208351879)) (node (lf 12416639157) (lf 1098969576328445972) (lf 12416639157) (lf 12416639157)) (lf 66528037642281) (lf 9298077833243826683932)) (node (node (lf 1728659) (lf 17247977582) (lf 1728659) (lf 1728659)) (node (lf 1515681) (lf 945840589646675994) (lf 1515681) (lf 1515681)) (lf 140204444672183) (lf 9371765739143089799212)) (node (node (lf 270365) (lf 7748524298456525225992) (lf 270365) (lf 270365)) (node (lf 7583965257) (lf 97863783235634) (lf 7583965257) (lf 7583965257)) (lf 3440913) (lf 8855419042361449857082)) (node (node (lf 105015105872015) (lf 945832894944395276) (lf 105015105872015) (lf 105015105872015)) (lf 67626072694811) (lf 3473789) (lf 747686057956655112))) (node (node (node (lf 110512261177481) (lf 1157560355305472038) (lf 110512261177481) (lf 110512261177481)) (node (lf 12685107355) (lf 1107994367903711252) (lf 12685107355) (lf 12685107355)) (lf 68727060930605) (lf 8043591150937750011934)) (node (node (lf 12282224787) (lf 639585915219591176) (lf 12282224787) (lf 12282224787)) (node (lf 118211393167559) (lf 84669778198554) (lf 118211393167559) (lf 118211393167559)) (lf 136905775456441) (lf 9371864819434403758126)) (node (node (lf 3087335463) (lf 639588117866725388) (lf 3087335463) (lf 3087335463)) (node (lf 118211795902611) (lf 8188166218) (lf 118211795902611) (lf 118211795902611)) (lf 3457321) (lf 8855419052257054507084)) (node (node (lf 16174686353) (lf 78072573493262) (lf 16174686353) (lf 16174686353)) (lf 14832853205) (lf 8043618164838932889616) (lf 1157515273583230988))) (node (node (node (lf 94568470151309) (lf 141300532609094) (lf 94568470151309) (lf 94568470151309)) (node (lf 16980091061) (lf 7382859796) (lf 16980091061) (lf 16980091061)) (lf 62129856946281) (lf 8043699237328807100446)) (node (node (lf 32437673631771) (lf 6051225685288554807304) (lf 32437673631771) (lf 32437673631771)) (node (lf 15638077641) (lf 90167336058916) (lf 15638077641) (lf 15638077641)) (lf 68727329366077) (lf 9372080995515052818484)) (node (node (lf 92919941079177) (lf 76973196083212) (lf 92919941079177) (lf 92919941079177)) (lf 48934106587207) (lf 3522881) (lf 9372026966613175435342)) (node (node (lf 64324987412501) (lf 747675608435441678) (lf 64324987412501) (lf 64324987412501)) (lf 14967070935) (lf 9372080980121890029592) (lf 1157533965415399438))) (node (node (node (lf 927837191354310790) (lf 1157560358258262098) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 17114325167) (lf 738675009471676442) (lf 17114325167) (lf 17114325167)) (lf 139104933028053) (lf 8043618178033072422952)) (node (node (lf 85837127663781805736280076) (lf 738665112927502344) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 61028197556295) (lf 1044926379994988582) (lf 61028197556295) (lf 61028197556295)) (lf 2105473) (lf 9150666024534118629430)) (node (node (lf 1417261) (lf 801717706734059532) (lf 1417261) (lf 1417261)) (lf 5973286937) (lf 3408241) (lf 9372026973210245202010)) (node (node (lf 11437512784544570728486) (lf 84667361607700) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 1827033) (lf 9371702679952213475356) (lf 141301337702420))))) (node (node (node (node (node (lf 1196166) (lf 141303619682324) (lf 1196166) (lf 1196166)) (node (lf 16577388723) (lf 1098962979258581012) (lf 16577388723) (lf 16577388723)) (lf 1810641) (lf 9371765730346996776988)) (node (node (lf 26939175854089) (lf 1157560359734657128) (lf 26939175854089) (lf 26939175854089)) (node (lf 96718788214909369626001440) (lf 747682208726433818) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 138555110105268) (lf 7896134297435675148328)) (node (node (lf 34636696870927) (lf 7748380183268449107976) (lf 34636696870927) (lf 34636696870927)) (node (lf 122609439662223) (lf 8560235097389424853030) (lf 122609439662223) (lf 122609439662223)) (lf 2105599) (lf 8043699252721969889338)) (node (node (lf 11611185293) (lf 891789699281633292) (lf 11611185293) (lf 11611185293)) (lf 14564368585) (lf 3539313) (lf 9372081032898448162936))) (node (node (node (lf 1122313) (lf 1157552658589745188) (lf 1122313) (lf 1122313)) (node (lf 12416622745) (lf 1044932977064558612) (lf 12416622745) (lf 12416622745)) (lf 65977744687144) (lf 9150566931048665137180)) (node (node (lf 46731190542357) (lf 5682227753418909384712) (lf 46731190542357) (lf 46731190542357)) (node (lf 9445588753034933305504) (lf 1107970178647932954) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 136356019486902) (lf 9371864818334892130348)) (node (node (lf 1319065) (lf 74774978576392) (lf 1319065) (lf 1319065)) (node (lf 14027448465) (lf 945853785665323058) (lf 14027448465) (lf 14027448465)) (lf 3424537) (lf 9372080998813587701818)) (node (node (lf 7583703085) (lf 76973196804108) (lf 7583703085) (lf 7583703085)) (lf 122060556427418) (lf 3408255) (lf 88519813742600))) (node (node (node (lf 900812294652502150) (lf 1157552659529269298) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4094124061) (lf 7382581268) (lf 4094124061) (lf 4094124061)) (lf 61579966644268) (lf 7527109338470707314718)) (node (node (lf 14429905031) (lf 693629111150739464) (lf 14429905031) (lf 14429905031)) (node (lf 117661167575174) (lf 747687703063347236) (lf 117661167575174) (lf 117661167575174)) (lf 69827377979483) (lf 8043744282121173909550)) (node (node (lf 95668787273862) (lf 9002650696090946486284) (lf 95668787273862) (lf 95668787273862)) (lf 119861130453138) (lf 3457325) (lf 8043744299713359953998)) (node (node (lf 102816619602099) (lf 6125012664882062114830) (lf 102816619602099) (lf 102816619602099)) (lf 16980353237) (lf 9372080975723843518480) (lf 141296640294924))) (node (node (node (lf 1171471) (lf 141301337702474) (lf 1171471) (lf 1171471)) (node (lf 4228309023) (lf 134148606820372) (lf 4228309023) (lf 4228309023)) (lf 140753663295664) (lf 8043744273325080887326)) (node (node (lf 102815008792731) (lf 8559982879317617229832) (lf 102815008792731) (lf 102815008792731)) (node (lf 5235114059) (lf 945846089889234980) (lf 5235114059) (lf 5235114059)) (lf 1153060609204125884) (lf 9371846809433940754486)) (node (node (lf 101716168319113) (lf 7305604284502109274124) (lf 101716168319113) (lf 101716168319113)) (lf 14430134471) (lf 3539273) (lf 8855419057754612645974)) (node (node (lf 103915996995749) (lf 7305712371992677990414) (lf 103915996995749) (lf 103915996995749)) (lf 17114587351) (lf 7379409283991684235292) (lf 1157560353694859278)))) (node (node (node (node (lf 172045) (lf 1157516374034399258) (lf 172045) (lf 172045)) (node (lf 3825655833) (lf 90164919828500) (lf 3825655833) (lf 3825655833)) (lf 2105561) (lf 8855274910680699322396)) (node (node (lf 82209907429036952849055752) (lf 141303619682412) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1564833) (lf 801725403315453978) (lf 1564833) (lf 1564833)) (lf 2023543) (lf 9150548923247225389096)) (node (node (lf 10551960982613844549658) (lf 801715505429102600) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 122059751022734) (lf 1098969576731738150) (lf 122059751022734) (lf 122059751022734)) (lf 3416479) (lf 9298086856935755857978)) (node (node (lf 846773498580074636) (lf 1044912086343827468) (lf 846773498580074636) (lf 846773498580074636)) (lf 1794139) (lf 3449251) (lf 725156514947497992))) (node (node (node (lf 40134926016521) (lf 1157533967026012198) (lf 40134926016521) (lf 40134926016521)) (node (lf 16711622809) (lf 97864722563092) (lf 16711622809) (lf 16711622809)) (lf 136904835670185) (lf 9372062967922403770396)) (node (node (lf 12282175635) (lf 630578719588712456) (lf 12282175635) (lf 12282175635)) (node (lf 1736904) (lf 945840591525789722) (lf 1736904) (lf 1736904)) (lf 113643749955258445950943320) (lf 8043744281021662281772)) (node (node (lf 98967590600869) (lf 945830696726446088) (lf 98967590600869) (lf 98967590600869)) (node (lf 16174948553) (lf 1098987168514785350) (lf 16174948553) (lf 16174948553)) (lf 3391773) (lf 8855419050058031251528)) (node (node (lf 11879702701) (lf 738668406630416398) (lf 11879702701) (lf 11879702701)) (lf 8389369947) (lf 6862891436130552741904) (lf 141296371974152))) (node (node (node (lf 42333143965709) (lf 1157560356110778418) (lf 42333143965709) (lf 42333143965709)) (node (lf 8389107757) (lf 1044950569250865172) (lf 8389107757) (lf 8389107757)) (lf 62129856700463) (lf 8043618172535514284062)) (node (node (lf 963870386419859590) (lf 74771756908552) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 99135754527527676485877768) (lf 7748434241857140441124) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 69277555056730) (lf 9372026949020989390894)) (node (node (lf 22542605918217) (lf 747674506507747340) (lf 22542605918217) (lf 22542605918217)) (lf 14564368595) (lf 3359031) (lf 9371909873022863589454)) (node (node (lf 102266796671155) (lf 9002704740385986658318) (lf 102266796671155) (lf 102266796671155)) (lf 6376087639) (lf 9371648634557661675544) (lf 88520215658510))) (node (node (node (lf 113809185431687) (lf 17247879242) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819325111) (lf 738675006250450970) (lf 12819325111) (lf 12819325111)) (lf 68727597867061) (lf 9371927861033094037534)) (node (node (lf 837756402579759250) (lf 9076491713382424199176) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 59928551710733) (lf 7748524314949199642662) (lf 59928551710733) (lf 59928551710733)) (lf 115457138711704186634747966) (lf 9150512902146787754038)) (node (node (lf 8560118009301034123428) (lf 9002704739286475030540) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9076798002144061571270) (lf 3391829) (lf 9150666042126304673878)) (node (node (lf 846777897163571364) (lf 801718806245687310) (lf 846777897163571364) (lf 846777897163571364)) (lf 778333) (lf 8043492070646436053020) (lf 141298250317844)))) (node (node (node (node (lf 11208302727) (lf 1157552657918656538) (lf 11208302727) (lf 11208302727)) (node (lf 3825541145) (lf 891803990382395412) (lf 3825541145) (lf 3825541145)) (lf 9445732885817342951584) (lf 8043681221830785957916)) (node (node (lf 7674638256168252833928) (lf 141303619682414) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1548449) (lf 891797395863027738) (lf 1548449) (lf 1548449)) (lf 69826975031351) (lf 9372026945722454507560)) (node (node (lf 8191210140627843104910) (lf 801715507845021704) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5436465169) (lf 891810590942085170) (lf 5436465169) (lf 5436465169)) (lf 3547567) (lf 9150548933142830039098)) (node (node (lf 12819226791) (lf 1107962482066538508) (lf 12819226791) (lf 12819226791)) (lf 52232909840411) (lf 3375485) (lf 88519813005320))) (node (node (node (lf 110512261111943) (lf 141298385125414) (lf 110512261111943) (lf 110512261111943)) (node (lf 11585104751533025091610) (lf 108858899480596) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 136355079848104) (lf 6862963501421172195358)) (node (node (lf 12282175623) (lf 9002641686692668473352) (lf 12282175623) (lf 12282175623)) (node (lf 5235081287) (lf 1044919783328120858) (lf 5235081287) (lf 5235081287)) (lf 113643749955257345633878072) (lf 7896026214343152943150)) (node (node (lf 1368103) (lf 1107960283043577864) (lf 1368103) (lf 1368103)) (node (lf 6040485971) (lf 945864781586907206) (lf 6040485971) (lf 6040485971)) (lf 3408159) (lf 8043708269816829296716)) (node (node (lf 16174686381) (lf 78070291791886) (lf 16174686381) (lf 16174686381)) (lf 8389369933) (lf 8043492064049366286352) (lf 725164211797442572))) (node (node (node (lf 95118293082253) (lf 1157540566243360838) (lf 95118293082253) (lf 95118293082253)) (node (lf 16980091067) (lf 115456908869652) (lf 16980091067) (lf 16980091067)) (lf 61580100878382) (lf 9371783745845017919518)) (node (node (lf 84628054252200188107194376) (lf 74774172827656) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 15638012103) (lf 945846087204814884) (lf 15638012103) (lf 15638012103)) (lf 2072701) (lf 8043618184630142189620)) (node (node (lf 89464347826477860678565896) (lf 945832893064839180) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 16443482325) (lf 3408193) (lf 9371927887421373104206)) (node (node (lf 1482805) (lf 738668411596603406) (lf 1482805) (lf 1482805)) (lf 6376054815) (lf 8043618169236979400728) (lf 1157516373229092878))) (node (node (node (lf 783713206245908614) (lf 141301337915474) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12819292319) (lf 738675008666370074) (lf 12819292319) (lf 12819292319)) (lf 68177774944308) (lf 8855256902879259574312)) (node (node (lf 981886983952621714) (lf 738665110645800968) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 14832738445) (lf 9002902911963730853926) (lf 14832738445) (lf 14832738445)) (lf 140204310257855) (lf 9150566945342316298294)) (node (node (lf 1532077) (lf 7305712370893166362636) (lf 1532077) (lf 1532077)) (lf 8120901717) (lf 3490145) (lf 9372081014206750490710)) (node (node (lf 1499191) (lf 747682203089190932) (lf 1499191) (lf 1499191)) (lf 729121) (lf 9371657643955939688476) (lf 108862456250388)))) (node (node (node (node (lf 13355835527) (lf 1157560354500165658) (lf 13355835527) (lf 13355835527)) (node (lf 12416639145) (lf 91267652698132) (lf 12416639145) (lf 12416639145)) (lf 62129453998121) (lf 9371864809538799108124)) (node (node (lf 12013756563) (lf 141303619731572) (lf 12013756563) (lf 12013756563)) (node (lf 2105529) (lf 1044919782925221914) (lf 2105529) (lf 2105529)) (lf 136905775308983) (lf 7527109346167288709164)) (node (node (lf 270361) (lf 891787501197901832) (lf 270361) (lf 270361)) (node (lf 5436416017) (lf 97863917453362) (lf 5436416017) (lf 5436416017)) (lf 3457297) (lf 9150566947541339553850)) (node (node (lf 855780697969049742) (lf 9002956940865608237068) (lf 855780697969049742) (lf 855780697969049742)) (lf 67626072629275) (lf 3506557) (lf 891801246032773128))) (node (node (node (lf 110512261243017) (lf 141298385240102) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819325107) (lf 108859839004692) (lf 12819325107) (lf 12819325107)) (lf 62129722466349) (lf 6863008537417445982238)) (node (node (lf 14429708435) (lf 5682236760618164142088) (lf 14429708435) (lf 14429708435)) (node (lf 113812943986823) (lf 1098962979259252762) (lf 113812943986823) (lf 113812943986823)) (lf 136905641238713) (lf 7896134300734210031662)) (node (node (lf 3624206375) (lf 7748272099076415275020) (lf 3624206375) (lf 3624206375)) (node (lf 120410819158163) (lf 134148204118090) (lf 120410819158163) (lf 120410819158163)) (lf 3506473) (lf 9298140910026889052236)) (node (node (lf 1466419) (lf 78072707710990) (lf 1466419) (lf 1466419)) (lf 14832853197) (lf 8043699229632225706000) (lf 801729253753634828))) (node (node (node (lf 112160656195725) (lf 108862456578118) (lf 112160656195725) (lf 112160656195725)) (node (lf 16980091053) (lf 134148204101652) (lf 16980091053) (lf 16980091053)) (lf 111225898279995991730552880) (lf 9371864810638310735902)) (node (node (lf 50029859676187) (lf 6567734519353361776648) (lf 50029859676187) (lf 50029859676187)) (node (lf 15638143177) (lf 1098968476817113124) (lf 15638143177) (lf 15638143177)) (lf 114852675792889672658288700) (lf 8043618185729653817398)) (node (node (lf 128104447402149) (lf 1098955282677137420) (lf 128104447402149) (lf 128104447402149)) (lf 52232641470535) (lf 3547567) (lf 9372062995410194464846)) (node (node (lf 64324987297813) (lf 7748380186566983991310) (lf 64324987297813) (lf 64324987297813)) (lf 14967070927) (lf 6346391615862070296604) (lf 141296774234126))) (node (node (node (lf 1187857) (lf 141301338030162) (lf 1187857) (lf 1187857)) (node (lf 17114325151) (lf 7305658335394219212826) (lf 17114325151) (lf 17114325151)) (lf 139104933028021) (lf 7896107275837910876200)) (node (node (lf 85837127663781805736230924) (lf 738665113061720072) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 43435743043599) (lf 91266713468966) (lf 43435743043599) (lf 43435743043599)) (lf 1056895) (lf 9372026953419035902006)) (node (node (lf 11068316686594672459788) (lf 801717706868277260) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 8120901657) (lf 3441009) (lf 9372063002007264231514)) (node (node (lf 12416639143) (lf 945840589646282772) (lf 12416639143) (lf 12416639143)) (lf 1827025) (lf 8043555121041219354652) (lf 141302814277652))))) (node (node (node (node (node (lf 106505) (lf 141303753916436) (lf 106505) (lf 106505)) (node (lf 12819292327) (lf 1107970178647539732) (lf 12819292327) (lf 12819292327)) (lf 2105565) (lf 7379535384781250838556)) (node (node (lf 82208726765350394861289480) (lf 127554154348648) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1564861) (lf 7305712378589747757082) (lf 1564861) (lf 1564861)) (lf 136355885252788) (lf 8043708250025619996712)) (node (node (lf 52228882915343) (lf 9002758780282980319240) (lf 52228882915343) (lf 52228882915343)) (node (lf 122059751022790) (lf 945847188595556390) (lf 122059751022790) (lf 122059751022790)) (lf 2105597) (lf 7896134307331279798330)) (node (node (lf 12684992653) (lf 9002902897670079692812) (lf 12684992653) (lf 12684992653)) (lf 16711885013) (lf 3375481) (lf 141302814277665))) (node (node (node (lf 1677860873) (lf 141298250907684) (lf 1677860873) (lf 1677860873)) (node (lf 16711622837) (lf 97863783038996) (lf 16711622837) (lf 16711622837)) (lf 136905372803273) (lf 9298140883638609985564)) (node (node (lf 46732801155093) (lf 6124949611188743929864) (lf 46732801155093) (lf 46732801155093)) (node (lf 14295867593) (lf 84670583226394) (lf 14295867593) (lf 14295867593)) (lf 139654554370230) (lf 7896134299634698403884)) (node (node (lf 1319057) (lf 945830695786921992) (lf 1319057) (lf 1319057)) (node (lf 14027432137) (lf 945853786470629426) (lf 14027432137) (lf 14027432137)) (lf 3473689) (lf 9371864833728054919240)) (node (node (lf 3288670225) (lf 76974002110476) (lf 3288670225) (lf 3288670225)) (lf 120960977617050) (lf 3506559) (lf 141296371875848))) (node (node (node (lf 900812294652559497) (lf 141299190431794) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8389107771) (lf 134148203823124) (lf 8389107771) (lf 8389107771)) (lf 68177036410924) (lf 7600896314765679738910)) (node (node (lf 819742003801768070) (lf 747672307484491784) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 117661570228358) (lf 7748380198661611896868) (lf 117661570228358) (lf 117661570228358)) (lf 69827377979451) (lf 9150548926545760272430)) (node (node (lf 100066833784966) (lf 9076437672385918910476) (lf 100066833784966) (lf 100066833784966)) (lf 1744981) (lf 3506477) (lf 8855401038958056620110)) (node (node (lf 100617462112403) (lf 6567734522651896659982) (lf 100617462112403) (lf 100617462112403)) (lf 14832803997) (lf 5829873772398985314328) (lf 141296640311308))) (node (node (node (lf 43433863553039) (lf 141302814277706) (lf 43433863553039) (lf 43433863553039)) (node (lf 8523341879) (lf 6125057707475405668378) (lf 8523341879) (lf 8523341879)) (lf 1153054011328954544) (lf 8855419026968287068190)) (node (node (lf 102814874558611) (lf 693629116653715464) (lf 102814874558611) (lf 102814874558611)) (node (lf 6040420427) (lf 1044925281691566116) (lf 6040420427) (lf 6040420427)) (lf 2089087) (lf 9371864823832450269238)) (node (node (lf 128105521160357) (lf 8559982881516640485388) (lf 128105521160357) (lf 128105521160357)) (lf 16577650899) (lf 3391821) (lf 9150566962934502342742)) (node (node (lf 134702322573477) (lf 801718803963985934) (lf 134702322573477) (lf 134702322573477)) (lf 17114587343) (lf 7526983236581629083676) (lf 141296774627342)))) (node (node (node (node (lf 303125) (lf 88521021407258) (lf 303125) (lf 303125)) (node (lf 8120639543) (lf 945846087204503572) (lf 8120639543) (lf 8120639543)) (lf 1777825) (lf 9150422815860589019164)) (node (node (lf 79724190736521) (lf 141303753916524) (lf 79724190736521) (lf 79724190736521)) (node (lf 2105535) (lf 891797393581326362) (lf 2105535) (lf 2105535)) (lf 69827109511255) (lf 9371909852132142661672)) (node (node (lf 10551960982613844549646) (lf 7748434226463977652232) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 999913480378695822) (lf 891810587720859698) (lf 999913480378695822) (lf 999913480378695822)) (lf 3449251) (lf 9371873833230728282170)) (node (node (lf 1433647) (lf 76973062307852) (lf 1433647) (lf 1433647)) (lf 51133398278219) (lf 3473785) (lf 1157502079175065608))) (node (node (node (lf 40134926082057) (lf 141298384846886) (lf 40134926082057) (lf 40134926082057)) (node (lf 1531963) (lf 108856617779220) (lf 1531963) (lf 1531963)) (lf 136355549880520) (lf 9372080982320913285148)) (node (node (lf 14429659283) (lf 7748263089678137262088) (lf 14429659283) (lf 14429659283)) (node (lf 1736908) (lf 9002956948562189631514) (lf 1736908) (lf 1736908)) (lf 113643749955258445950943288) (lf 9298140892434703007788)) (node (node (lf 11544101029) (lf 1044909888528777224) (lf 11544101029) (lf 11544101029)) (node (lf 14027399313) (lf 108859839037510) (lf 14027399313) (lf 14027399313)) (lf 3440925) (lf 9372026963314640552008)) (node (node (lf 11879702697) (lf 747675606019375118) (lf 11879702697) (lf 11879702697)) (lf 6241869853) (lf 8043483056850111528976) (lf 1157503178955145228))) (node (node (node (lf 3020136461) (lf 141299190546482) (lf 3020136461) (lf 3020136461)) (node (lf 8389107741) (lf 115455969345556) (lf 8389107741) (lf 8389107741)) (lf 69826438094895) (lf 8855274911780210950174)) (node (node (lf 963870386419810438) (lf 945830694041583624) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 12101532535098593320968) (lf 891802891139465252) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 69277555056698) (lf 9372062977818008420398)) (node (node (lf 57727112241189) (lf 801717702841499660) (lf 57727112241189) (lf 57727112241189)) (lf 14832804051) (lf 3359035) (lf 8855419053356566134862)) (node (node (lf 100067639189650) (lf 6125057700878335901710) (lf 100067639189650) (lf 100067639189650)) (lf 8523604059) (lf 6862900447727854010392) (lf 141296773791758))) (node (node (node (lf 96217938927759) (lf 141303753916490) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819325087) (lf 7748371185964799000602) (lf 12819325087) (lf 12819325087)) (lf 66528305913909) (lf 9372026940224896368670)) (node (node (lf 981871590655615122) (lf 693629117593239560) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12249052440094493458444) (lf 8560181054193896308774) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 115457138711704186634616894) (lf 9371873831031705026614)) (node (node (lf 8560118009301034123400) (lf 9076491715581447454732) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5973401685) (lf 3375457) (lf 9372026971011221946454)) (node (node (lf 9002857885867424759972) (lf 801718806379905038) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 778329) (lf 8855148809891132719132) (lf 91270269943828)))) (node (node (node (node (lf 13355786375) (lf 88521021685786) (lf 13355786375) (lf 13355786375)) (node (lf 8120639529) (lf 91264431472660) (lf 8120639529) (lf 8120639529)) (lf 1908841) (lf 7600977378459460927516)) (node (node (lf 1269907) (lf 141303753916526) (lf 1269907) (lf 1269907)) (node (lf 2105533) (lf 9002902905366661087258) (lf 2105533) (lf 2105533)) (lf 65978684325942) (lf 9372062974519473537064)) (node (node (lf 1318945) (lf 801715508650328072) (lf 1318945) (lf 1318945)) (node (lf 7583965261) (lf 945853783786209330) (lf 7583965261) (lf 7583965261)) (lf 3383707) (lf 9298122885732774887482)) (node (node (lf 11745419407) (lf 76974001831948) (lf 11745419407) (lf 11745419407)) (lf 67626072694859) (lf 3391869) (lf 141296371138568))) (node (node (node (lf 92919001391241) (lf 141298385141798) (lf 92919001391241) (lf 92919001391241)) (node (lf 12685107379) (lf 108859033698324) (lf 12685107379) (lf 12685107379)) (lf 1117024664621220008) (lf 8043555122140730982430)) (node (node (lf 14429659271) (lf 9076428662987640897544) (lf 14429659271) (lf 14429659271)) (node (lf 5771952199) (lf 9003056027753991962650) (lf 5771952199) (lf 5771952199)) (lf 136905775554793) (lf 9150404811357684154414)) (node (node (lf 30239724216359) (lf 639588114242846732) (lf 30239724216359) (lf 30239724216359)) (node (lf 6040502355) (lf 115456908869706) (lf 6040502355) (lf 6040502355)) (lf 3522847) (lf 9371873843126332932172)) (node (node (lf 11879653521) (lf 945833992576466958) (lf 11879653521) (lf 11879653521)) (lf 6241755165) (lf 9371765723749927010320) (lf 1157509776025010188))) (node (node (node (lf 112711552868493) (lf 1157552660871446598) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685058221) (lf 127550731649044) (lf 12685058221) (lf 12685058221)) (lf 69276682272814) (lf 8043681222930297585694)) (node (node (lf 972878685320454280) (lf 1107960283042840584) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 13490512009) (lf 1044925280483360804) (lf 13490512009) (lf 13490512009)) (lf 68727732084845) (lf 9371864822732938641460)) (node (node (lf 97318121824421) (lf 1044912086343385100) (lf 97318121824421) (lf 97318121824421)) (lf 1098999269854716114) (lf 3440961) (lf 9150666037728258162766)) (node (node (lf 29140480991253) (lf 738668412401909774) (lf 29140480991253) (lf 29140480991253)) (lf 6375989279) (lf 9371864807339775852568) (lf 1157522970298957838))) (node (node (node (lf 927837190414786694) (lf 141301337931858) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 17114325175) (lf 9002749782979330211866) (lf 17114325175) (lf 17114325175)) (lf 65978550091828) (lf 9150404808059149271080)) (node (node (lf 1286173) (lf 7748371176069194350600) (lf 1286173) (lf 1286173)) (node (lf 120960239378572) (lf 891803993872318502) (lf 120960239378572) (lf 120960239378572)) (lf 1153061708849987774) (lf 9298140897932261146678)) (node (node (lf 1532079) (lf 801717704452358156) (lf 1532079) (lf 1532079)) (lf 5973385241) (lf 3514795) (lf 9150666044325327929434)) (node (node (lf 34638307680295) (lf 801725399422943252) (lf 34638307680295) (lf 34638307680295)) (lf 106390194915959185433296928) (lf 6862945485923151052828) (lf 141300532297748)))) (node (node (node (node (lf 1368199) (lf 88521021800474) (lf 1368199) (lf 1368199)) (node (lf 12416639129) (lf 891810587452260372) (lf 12416639129) (lf 12416639129)) (lf 66527500509225) (lf 9371873816738053865500)) (node (node (lf 14161240211) (lf 135250735743094) (lf 14161240211) (lf 14161240211)) (node (lf 1450145) (lf 84669643702298) (lf 1450145) (lf 1450145)) (lf 139654621749462) (lf 8043618180232095678508)) (node (node (lf 270353) (lf 945830694042025992) (lf 270353) (lf 270353)) (node (lf 7583965201) (lf 1098976173398507570) (lf 7583965201) (lf 7583965201)) (lf 3490065) (lf 9298140900131284402234)) (node (node (lf 3288719405) (lf 9076743917160580661260) (lf 3288719405) (lf 3288719405)) (lf 122060556427474) (lf 3539325) (lf 1157533965012746248))) (node (node (node (lf 756688309946753158) (lf 1157533967831318578) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 12819325083) (lf 115454224449556) (lf 12819325083) (lf 12819325083)) (lf 68726792233005) (lf 8043600158137004769310)) (node (node (lf 14429905043) (lf 6051171642093026263048) (lf 14429905043) (lf 14429905043)) (node (lf 117661570236615) (lf 1107970178648211482) (lf 117661570236615) (lf 117661570236615)) (lf 9445854497302812229816) (lf 8043708253324154880046)) (node (node (lf 3624255527) (lf 8559928838321111941132) (lf 3624255527) (lf 3624255527)) (node (lf 119861130461395) (lf 8188182602) (lf 119861130461395) (lf 119861130461395)) (lf 3522857) (lf 9372026965513663807564)) (node (node (lf 3624304691) (lf 1098956382188765198) (lf 3624304691) (lf 3624304691)) (lf 16980353243) (lf 9298077826646756917264) (lf 1157522970164740108))) (node (node (node (lf 112161729937549) (lf 141300532625478) (lf 112161729937549) (lf 112161729937549)) (node (lf 4228341815) (lf 8188166164) (lf 4228341815) (lf 4228341815)) (lf 111225898279994892218925104) (lf 8043708244528061857822)) (node (node (lf 50031738724379) (lf 7305604282303086018568) (lf 50031738724379) (lf 50031738724379)) (node (lf 15638012041) (lf 90168141365284) (lf 15638012041) (lf 15638012041)) (lf 114852675792889672121417788) (lf 9297996782744185028662)) (node (node (lf 128104447402121) (lf 1107962482066096140) (lf 128104447402121) (lf 128104447402121)) (lf 65426781003847) (lf 3424585) (lf 9372081009808703979598)) (node (node (lf 93091568025198314593337364) (lf 8560036925811680657422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 17114587355) (lf 6641539521041959993372) (lf 1157552657113350158))) (node (node (node (lf 9346855575561) (lf 141302814310504) (lf 9346855575561) (lf 9346855575561)) (node (lf 516153) (lf 747682205505208346) (lf 516153) (lf 516153)) (lf 136905641074869) (lf 8043681228427855724584)) (node (node (lf 990895282853224602) (lf 738665113867026440) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 61028197556239) (lf 91266847686694) (lf 61028197556239) (lf 61028197556239)) (lf 1056893) (lf 9372062982216054931510)) (node (node (lf 90673421238059478307602444) (lf 801717707673583628) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14564384981) (lf 3457393) (lf 9372081016405773746266)) (node (node (lf 135802505322675) (lf 1044919782924828692) (lf 135802505322675) (lf 135802505322675)) (lf 2105567) (lf 8043591149838238384156) (lf 17247862804))))) (node (node (node (node (node (lf 172041) (lf 17247977492) (lf 172041) (lf 172041)) (node (lf 16577388711) (lf 84670582833172) (lf 16577388711) (lf 16577388711)) (lf 1810593) (lf 7527109337371195686940)) (node (node (lf 82209907429036952849072140) (lf 141302814425192) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564857) (lf 801725401033752602) (lf 1564857) (lf 1564857)) (lf 138554908508340) (lf 9371873823335123632168)) (node (node (lf 52231030431771) (lf 747672313121783816) (lf 52231030431771) (lf 52231030431771)) (node (lf 999913480378695822) (lf 945847189400862758) (lf 999913480378695822) (lf 999913480378695822)) (lf 2105593) (lf 8043708259921224646714)) (node (node (lf 97318390243469) (lf 891789700221157388) (lf 97318390243469) (lf 97318390243469)) (lf 14564270233) (lf 3408249) (lf 17247862817))) (node (node (node (lf 22541666230281) (lf 1157559255659610148) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416524441) (lf 97863917256724) (lf 12416524441) (lf 12416524441)) (lf 136905372803241) (lf 9371927859933582409756)) (node (node (lf 378330957880688661) (lf 6567671468958578475016) (lf 378330957880688661) (lf 378330957880688661)) (node (lf 14228750536) (lf 8560235090792355086362) (lf 14228750536) (lf 14228750536)) (lf 2039929) (lf 8855364991469339918380)) (node (node (lf 1351717) (lf 945830695921139720) (lf 1351717) (lf 1351717)) (node (lf 16174948557) (lf 97864723054642) (lf 16174948557) (lf 16174948557)) (lf 3490073) (lf 8855401035659521736776)) (node (node (lf 7583703081) (lf 1098955283080577036) (lf 7583703081) (lf 7583703081)) (lf 122060489244826) (lf 3539327) (lf 1157559253780561928))) (node (node (node (lf 1155085) (lf 141299190448178) (lf 1155085) (lf 1155085)) (node (lf 4094074909) (lf 135247849668628) (lf 4094074909) (lf 4094074909)) (lf 69826572574799) (lf 7822257243650597011486)) (node (node (lf 963857191877623942) (lf 801715503818244104) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 1646665) (lf 747687706284572708) (lf 1646665) (lf 1646665)) (lf 68727731871803) (lf 9371909855430677545006)) (node (node (lf 100067236438150) (lf 639588121087950860) (lf 100067236438150) (lf 100067236438150)) (lf 64327135158293) (lf 3391797) (lf 9150548944137946316878)) (node (node (lf 102816485367955) (lf 693632412906897422) (lf 102816485367955) (lf 102816485367955)) (lf 16980353229) (lf 6862891440528599253016) (lf 1157559254048997388))) (node (node (node (lf 42884040622095) (lf 17247862858) (lf 42884040622095) (lf 42884040622095)) (node (lf 4228243487) (lf 6567779565245240213530) (lf 4228243487) (lf 4228243487)) (lf 2007157) (lf 9150566932148176764958)) (node (node (lf 120407060603027) (lf 693629116787933192) (lf 120407060603027) (lf 120407060603027)) (node (lf 6040436811) (lf 7305712385186817523750) (lf 6040436811) (lf 6040436811)) (lf 69827243729007) (lf 7896134305132256542774)) (node (node (lf 128104447385737) (lf 693631315676971020) (lf 128104447385737) (lf 128104447385737)) (lf 135804653068487) (lf 3457357) (lf 9298140915524447191126)) (node (node (lf 134702591025317) (lf 7748434229762512535566) (lf 134702591025317) (lf 134702591025317)) (lf 14966972575) (lf 7822131141761518780444) (lf 88521021014036)))) (node (node (node (node (lf 9597689991) (lf 141297579540506) (lf 9597689991) (lf 9597689991)) (node (lf 3825639449) (lf 90167335747604) (lf 3825639449) (lf 3825639449)) (lf 2105553) (lf 9297996768450533867548)) (node (node (lf 7674638256168252850316) (lf 10805526636) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1548473) (lf 7748524308352129875994) (lf 1548473) (lf 1548473)) (lf 69827109511223) (lf 8855419032465845207080)) (node (node (lf 10671579279) (lf 8560090965708674318344) (lf 10671579279) (lf 10671579279)) (node (lf 122059683840142) (lf 7748524321546269409330) (lf 122059683840142) (lf 122059683840142)) (lf 3482023) (lf 8043735281518988918842)) (node (node (lf 61026049777679) (lf 76973196525580) (lf 61026049777679) (lf 61026049777679)) (lf 52232909905995) (lf 3506553) (lf 725157614459142152))) (node (node (node (lf 92918464454791) (lf 1157540564095877158) (lf 92918464454791) (lf 92918464454791)) (node (lf 67623924949019) (lf 945864778902454292) (lf 67623924949019) (lf 67623924949019)) (lf 136355549880488) (lf 6862945487022662680606)) (node (node (lf 12282224793) (lf 630578721870413832) (lf 12282224793) (lf 12282224793)) (node (lf 1630279) (lf 945840592331096090) (lf 1630279) (lf 1630279)) (lf 113643749955258445950812216) (lf 9372026947921477763116)) (node (node (lf 12080971941) (lf 74774173548552) (lf 12080971941) (lf 12080971941)) (node (lf 1728595) (lf 945864780647383110) (lf 1728595) (lf 1728595)) (lf 3490077) (lf 9372062992111659581512)) (node (node (lf 11879686313) (lf 801718802353127438) (lf 11879686313) (lf 11879686313)) (lf 8389369941) (lf 9371648630159615164432) (lf 88520081440780))) (node (node (node (lf 5167620109) (lf 108862456283206) (lf 5167620109) (lf 5167620109)) (node (lf 12685107381) (lf 115456103563284) (lf 12685107381) (lf 12685107381)) (lf 69276749652046) (lf 9150422816960100646942)) (node (node (lf 10330573028833030774804) (lf 1044909887320129544) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 14027399367) (lf 7748524313849688014884) (lf 14027399367) (lf 14027399367)) (lf 68177976049722) (lf 9372080992216517935150)) (node (node (lf 57727112241161) (lf 891789696731086860) (lf 57727112241161) (lf 57727112241161)) (lf 16443416787) (lf 3506491) (lf 9150566958536455831630)) (node (node (lf 102266662445202) (lf 738668409180684302) (lf 102266662445202) (lf 102266662445202)) (lf 6376087583) (lf 8043492068447412797464) (lf 1157509776159227918))) (node (node (node (lf 113811198713999) (lf 17247977546) (lf 113811198713999) (lf 113811198713999)) (node (lf 17114325179) (lf 8560027925209495666714) (lf 17114325179) (lf 17114325179)) (lf 68727329169461) (lf 9372080983420424912926)) (node (node (lf 981886983952629915) (lf 6125057697579801018376) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12249124504285802504204) (lf 891803992932794406) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 115457138711704186097745982) (lf 9371900852629469298742)) (node (node (lf 8560118009301034107016) (lf 7305658327697637818380) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8120901719) (lf 3408225) (lf 9298276023513268551766)) (node (node (lf 1098981675520925874) (lf 1044913187063660558) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 761945) (lf 9150296715071022415900) (lf 97867339808788)))) (node (node (node (node (lf 1171591) (lf 141297579819034) (lf 1171591) (lf 1171591)) (node (lf 8120639513) (lf 945847186716147732) (lf 8120639513) (lf 8120639513)) (lf 66528037642313) (lf 8043699236229295472668)) (node (node (lf 1466515) (lf 10805526638) (lf 1466515) (lf 1466515)) (node (lf 1515697) (lf 891797396802551834) (lf 1515697) (lf 1515697)) (lf 140204444672215) (lf 9372080988917983051816)) (node (node (lf 270367) (lf 891787497976676360) (lf 270367) (lf 270367)) (node (lf 5436448785) (lf 1044932977064755250) (lf 5436448785) (lf 5436448785)) (lf 3408145) (lf 9371909862027747311674)) (node (node (lf 12819226767) (lf 945832894810177548) (lf 12819226767) (lf 12819226767)) (lf 50033349713947) (lf 3416479) (lf 738678858701897736))) (node (node (node (lf 110511187435657) (lf 1157559255793827878) (lf 110511187435657) (lf 110511187435657)) (node (lf 103916399648923) (lf 1098987168514752532) (lf 103916399648923) (lf 103916399648923)) (lf 68727060930637) (lf 6862999530218191224862)) (node (node (lf 14429905049) (lf 630578722809937928) (lf 14429905049) (lf 14429905049)) (node (lf 5772001351) (lf 1044919784133427226) (lf 5772001351) (lf 5772001351)) (lf 136905775456473) (lf 9371783754641110941742)) (node (node (lf 29689901285415) (lf 6124958620587021942796) (lf 29689901285415) (lf 29689901285415)) (node (lf 120410953392339) (lf 127551536955466) (lf 120410953392339) (lf 120410953392339)) (lf 3424553) (lf 9371900864724097204300)) (node (node (lf 16174686377) (lf 1044913185855012878) (lf 16174686377) (lf 16174686377)) (lf 8389369885) (lf 7527109330774125920272) (lf 738678858970333196))) (node (node (node (lf 112711552966797) (lf 108862456561734) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685058205) (lf 127551536955412) (lf 12685058205) (lf 12685058205)) (lf 1974385) (lf 7600977379558972555294)) (node (node (lf 1269787) (lf 74774978134024) (lf 1269787) (lf 1269787)) (node (lf 128106595147913) (lf 90167201841188) (lf 128106595147913) (lf 128106595147913)) (lf 68727329366109) (lf 9372026952319524274228)) (node (node (lf 101716168335525) (lf 76973061865484) (lf 101716168335525) (lf 101716168335525)) (lf 1761367) (lf 3506497) (lf 9298239990318203011150)) (node (node (lf 64324987412517) (lf 7305658328797149446158) (lf 64324987412517) (lf 64324987412517)) (lf 8523603999) (lf 9372026936926361485336) (lf 891801246435426318))) (node (node (node (lf 927837191354318991) (lf 1157559258746617938) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819226783) (lf 9076536759274302636058) (lf 12819226783) (lf 12819226783)) (lf 68177573347380) (lf 9371765736944066543656)) (node (node (lf 15944730714125) (lf 8560027915313891016712) (lf 15944730714125) (lf 15944730714125)) (node (lf 1695823) (lf 945847186716442662) (lf 1695823) (lf 1695823)) (lf 140754602934462) (lf 9371927874227233570870)) (node (node (lf 12483674284) (lf 7748434228663000907788) (lf 12483674284) (lf 12483674284)) (lf 8120901705) (lf 3539297) (lf 9298239996915272777818)) (node (node (lf 65424633258023) (lf 891797393312530452) (lf 65424633258023) (lf 65424633258023)) (lf 1827037) (lf 8043537106642709839900) (lf 17247584276)))) (node (node (node (node (lf 1630343) (lf 141297579933722) (lf 1630343) (lf 1630343)) (node (lf 16711622839) (lf 97861501337620) (lf 16711622839) (lf 16711622839)) (lf 65978214719528) (lf 8043735265026314502172)) (node (node (lf 14161436819) (lf 141303753949302) (lf 14161436819) (lf 14161436819)) (node (lf 2105521) (lf 84669777920026) (lf 2105521) (lf 2105521)) (lf 139654621749430) (lf 8043699245025388494892)) (node (node (lf 1319071) (lf 1044909887320571912) (lf 1319071) (lf 1319071)) (node (lf 14027448525) (lf 1107983372787466290) (lf 14027448525) (lf 14027448525)) (lf 3522833) (lf 9371927876426256826426)) (node (node (lf 7583703087) (lf 1044912086746726412) (lf 7583703087) (lf 7583703087)) (lf 999920078253867162) (lf 3359103) (lf 1157552656710696968))) (node (node (node (lf 900803498022609030) (lf 141299190153266) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12550824091) (lf 127550328750100) (lf 12550824091) (lf 12550824091)) (lf 68177238007884) (lf 9371765731446508404766)) (node (node (lf 12282224775) (lf 6124958618387998687240) (lf 12282224775) (lf 12282224775)) (node (lf 963883583378350214) (lf 84670583521306) (lf 963883583378350214) (lf 963883583378350214)) (lf 9445854497302006923448) (lf 9150512897748741242926)) (node (node (lf 100617059377319) (lf 639588120148426764) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661972979858) (lf 1108019656671526986) (lf 117661972979858) (lf 117661972979858)) (lf 3375405) (lf 9372062994310682837068)) (node (node (lf 3892740147) (lf 78073513017358) (lf 3892740147) (lf 3892740147)) (lf 14832853149) (lf 9371864802941729341456) (lf 1157540562351046668))) (node (node (node (lf 112161730035853) (lf 1157560357452955718) (lf 112161730035853) (lf 112161730035853)) (node (lf 4228341791) (lf 135247849963540) (lf 4228341791) (lf 4228341791)) (lf 140753663492304) (lf 8855364983772758523934)) (node (node (lf 50031738740763) (lf 693629114372014088) (lf 50031738740763) (lf 50031738740763)) (node (lf 8560262142083443769480) (lf 8560235096289913225252) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 114852675792886373586534460) (lf 8855337975369133785142)) (node (node (lf 97318121808009) (lf 76974001389580) (lf 97318121808009) (lf 97318121808009)) (lf 14967038163) (lf 3457353) (lf 9372026969911710318676)) (node (node (lf 93091568025198314593222676) (lf 747675610851360782) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 14967070879) (lf 6715326497336932417564) (lf 141296774512654))) (node (node (node (lf 26939175854093) (lf 141302814326888) (lf 26939175854093) (lf 26939175854093)) (node (lf 516145) (lf 7748380193164053757978) (lf 516145) (lf 516145)) (lf 139104664330421) (lf 9371846801737359360040)) (node (node (lf 8117414157133615939724) (lf 7305658325498614562824) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 61028197523471) (lf 1098969576328740902) (lf 61028197523471) (lf 61028197523471)) (lf 1056889) (lf 9372080996614564446262)) (node (node (lf 11879686309) (lf 891789696999931916) (lf 11879686309) (lf 11879686309)) (lf 14564384969) (lf 3482023) (lf 9372063014101892137072)) (node (node (lf 12282388647) (lf 84669643309076) (lf 12282388647) (lf 12282388647)) (lf 1826977) (lf 9371756723147742019612) (lf 10805428244))))))
set_option maxRecDepth 524288 in
private def p19142 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9421b887d03e21bbe2848507025210d233bc5030a0e1bf403685d1042e046c02b86e306ee142437d86ef0cee01542da81a917d22f7233bc6ef0a06141c37e85050dfe1e8423586d100da174410b85090df6015c371841706ee0c6414f82950316049c09482cd0cee158c0d381530a2614f23d0c5030a0e1bf403685d1042e145c28486fb00ae1b8c20b83770632141437f84f9111612cc21b858d0dca143c2af82cd0ddf140c03685d100ae1b8c011802917a616d2036c51700da102c2028355179e2dfa376c1670259145e284850700ae10b428b4603979e159e04b80028a2f140c28486fb0a0e1bf402b86e3082e01b41a786ec87ab025c5b84281812a2dc2036c2ab00af103c28b8023081601b416f84150a06142437d80570dca0c5428286ff086e0ecc28386fd09f20a6c14a8603008e0bbc2b285670a16143c2bc859908ba0a040d181a709be1a6433b846708d62012036c5030a121bec28286ff00ae1b9421b8787062a0ecc28b80230a0e1bf427c829f05360b4c00f887d083219dc0b7816d028e180c02382ef0f421594285856f07ea01b4037c18300b901b6281840f05420a7c048806f00da0f52301c50300ae1b9428b8023081e0a8414f80930c0616d202bc2a50a06142437d80570cee145c01185050dfe102c150829b0dde10e45eb86988ddf141428186ff0a0e1bf4377846917aa222a5f1c0fd17a30254001405780ae2f444458bdf854a2f56283850509012f4628185070dfa141437f8469054a1bba3d0c5170046140c28386fd08160a8414d837b17a9015e28185090df6141437f84390d322f9c28b80230a0e1bf427c840b080a0a8414d8295054a1bbc2348373075e1e8420a84b30b0e142c2b5834901aa174405180568f43141428186ff054a1bbc28386fd08d2142437d8517004610e434c829f053605bc09484891102116444945178a06141c37e85090df6141437f829f05362f7c20a84190cee145c3d0816f087210dc34c86e502520a94368848908d61e9a28bc5030a121bec28386fd17be106433b85050dfe2f8c01d80390ba216d408d831d17a21b941d984370c06011c04585170a16159417746038a06142437d85050dfe10dc3e1804b0c052f4628185090df6141c37e8bdf083219dc01c85b5007617445f28be317da0a945f88bd10d320124301cbcd0c052f4628185090df6141c37e84190cee141414f829503162f44094848897e3141428186ff0a0e1bf437784690a121bec14f82950f861f1c21c84890d322fbe094818a97db140c28486fb063a141c37e837b0236011c5f5c08b17d314642868be18a4603425efcbe717c22f7a5f3c5030a0e1bf420582a10536085c5f28bd497bf140c28386fd0dde141437f846917be12043d34bdf8a06141c37e86ef06e6141437f846909f212cc2c6850f0a72162428685190a121bec5ef84370dca10e434c829f052a2f8c5ee818b05ba049c4408153091204a433b4bdd808e01542da811d17b92f9610a82170cee00ec2e84be3834e06a433b80390b692f8628185090df6141437f82a50dca10dc5efc7a105ba21f25eec31d01152f6e1cd886280af180c02b810097b3165c2ca4bd797a616d40138bd581aa17425e9c40f05420a7c02a8092900b20143684bc987160d5c1a14849854a1202413c46b10922f244134bd18a0a140c37f85070dfa1bbc2348bd0900b04a40f846f78a2614a2376c865110e140c20283fd073a21c41ca86f68c7f201425487fa87ab1bb41ea863e97a3200c00587c6979f102c150829b002203525e6c40505420a540804bcb852a0a341204bc983aa200a5e3c86105f222625e2c09d00052ebe0d78129175d2f0e0d7812902d12f0627f836f07960fd25dfc3fd061903960728002977b048407e4bbb863e0aa25dcc3f509da2e842b6459f8b3e16842c94bb787060d52232c50908c90b461ed82d1176b0ee41dd82ac9767154c1414bb188b2114a168c32105a2104a5d7c14702d12e8e5d18282975b05040cd4bab825205ba168c2d1060d2ea615d8002974f06b40bb4ba58a2615da2b9c50d0b1115a6141817b0aa6165c2a045118a2215cc1fa4545876610f40be82ef0a8a15d42b44ba38aa22e862d0859e973f2b8c1cb8adc973b165c2a34b9b82da008416f47b9885613023dbc1af04aa04a43dc87b70545152621584808a5b03ec0ef852d0b1615225ccc12904aa07b25cbc02100052e560038a0a97270014003894c8a9b16842a644f189f613c25c8c4fd076e0a0c07d8553171f165c2954b8d830601625c5c5090a0a140c3ae84490ead2e2604f8002970f000c007816c8ed71424283876a905305240a6812d10512e1617d82e697071424283842d058e0aca5c0c2c705511be628485070836107437c476b883610743b54b7f8132000a5bec35d056d2dee09c814902592de607b80e096ef113422486e896eb0d5c19a4b7386ba0cd25b8c01100052dbe1aa82aa96db0b4c2164b6b831e04f25b4c89505f2217a5b3c5070a062d961b2849c96c70cec0014b61814a200a5afc2eb05c92d760eb81be96b707640df4b598062024203ac08d001e01d25abc2e905c91b3624986cc96ab12443ad4b538a0e14140f2848296a30be41734b4f8036000a5a6c5070a060d8424e4b4b802e000a5a4c00f00052d1e3a984490e992d1617c82b696870c640d3841b08b5) (ReplayFast.packedGroup 6 0x1b4428685190116021418980630eb22ea433f46d1804e140c28385090efe085c1bd811b17c11a8e152875e8d33046c069808b0d03148c2c585188cff140c284840f053e0a8404885c107fa0c4c18387588cef2f3c001866f8a12140c283877f015219bc05680ab012e025433686290eda015c2508491103603645e587208cdf10141508295012a03f232dc58f0c3715d4293402b883600aa2eac85510ca0be443f41ed84c60a0a07dc24d01f50776284850303ba105c0f641dd8a12140c0ee872c8b7f0a7c14d8baa8a1f106428745b58a46162c2b845a18b4214c22bcc5090a0a140c33784370cd914b628385030a59157e2838503093d150e283850305360a34104852d86d2127221dc05b0315071628485070a0607120a0c85910e60d74446406f8a121414281806f02821e02106c845111a0a6c14686d083db107434941dd883219fa015c02b0f3d07160e284370efe12443b641c58a0e1414281878309221dca0a0c43b0d6102ce367844b0eb901be284850300dd00b62848507086a140c3bf85d70d261cb420e802d0f3d01be21b843d0d5d014e05981dd08ce03d4023806f082a014c28385030e7e142439e84f9081e0ff414f829b038a2f3c2ea811b06f612cc2c4850d0a3207b42a185bf03520c7404580870046018c0b4802102820c342da41ed8df601ba0e2c06f0a12141c21780530a06142439e85050e8214b421c86a3000601bc0ee8295053e03d4283840f080a0a8414d81ed0136120c07e81c500b60aa416e809102d206545d741ed83ba014c28282950a0e0a6c0f584828167014c28185070e7e0a6c14a8211041a1b5402b80b3000607140f541dd83ba07b402985030a0a1d04283873f0816101414d829503e2180c1aa86d50baa1cdc2358b6083bb07b40dd80530a0614143a0829500de1054283873f09f21014150829b013e000c5e781f10baa1b540e7837b042e08fc0ee80fd0142186a2a1c40f05420a7c14d802f0abe05a20eec46b0492077425985470b2e161a059c5070a061cfc10b820d0baa02cc02b41ed8a0614143a080530a0e1cfc14d829503da209c36a453f803a000a296c053104a00343fe41a385ba0aa207ac0530a12140c39e85050e820a5414f818b0d46068c2df80f5179a186a0d1c29f081e0a84049808f001e000c2818bcd0c36142439e85050e820a5414f805303161a8c21c87c3104a0a6c3fe80f7102e026c0d1884487d7144c28f406f8a0e140c39f85090e7a01bc340841907d6014c4118003002200743cf814b10610fae04b83ea8a1f009c3cf43eb8a0e140c39f85090e7a01bc34084191086014c411829b052a1fec0d1c1eb07d501be029806f053e140c283873f0a121cf414d816f02d6004c00181a30e4a105c28780971085143e029829b052a06ec0f58053053e01bc14d816f0a0e140c39f85090e7a068c392841710461b540ea87fa87d7075436a41a3852a0a7c029818b0a06011c01185070e7e142439e8039007616fc2ea811d03520c74045837b042e2fa2037c0530a06141c39f85050e82142439e829f05361a8c21c887d082e1064392868102de00e42df80f50c3601745e6405380a604b40c1867680a70aa42818053007201bc2df40538cee140c283873f0a0a1d04207840b080a0a8414f829b052a014c233846b08d21b5439b812906aa07bc04f805d000605f600b809080a719dc02381270a0e140c39f85050e82102c150829b00de16fc029861b00be0edc12681290daa08440be80a10af105f608c852c80a7103c14f82a10122018c33b8047024e140c28287410a121cf427c8405052a014c35181a30872092c3c3817d0a7e150c28a850f0a62166407e84df01ae0fac084810f0cb501be03d806f0cef049c28385030e7e14143a085090e7a102c20282a105360a5433b841708321c9434086990b7e1bfc08e86fd02521b5412481010c361e8406a85d50142200422c87fc8f430844011803b0baa0dec05080d303be2e742904735881e102c14f829b00662e6a37ec5030a0e1cfc284873d0cee105c39284190d021a642df85050e82101415082950d4610e43e180490df91bfe28185070e7e142439e8677082e1c9420c86810d3216fc2828741080a0a8414a846b0daa04a435180f50df91a6620782a1053e00e404946778a06101415082950cee1a6437ec1010c3519de33b86fb8a0e142421746998a061a6436a86770a0a1d04284873d081e0a8414f812902ce1a8c04980f50b7d1b8e284850702b610ba368c6d110651a66283850503a6120c34c46d184121ae60fb80568d33141c281873f0a0a1d0423587c70cee14242178167000a1e9a33bc7c100161fea2ffc09d06a9174629585970a4116d635c80650e691636287857c8af303542ea455f8032024207ac0f502f210e402480610f85157625982cd0b1a15fc2af4517814a028c2ff445d8032000a036c29f05362e1a02bc5090a0e141428184f90dfe1bec37e80570dc60c641bb84170cee1a640d1843908ba15ec286855d059a145c023850300da174402b86e3081e0a8414f80230052024c2da45178a06142437d80570dc60c6428386fd082e141437f86770d3210e427c81a308ba15e428585410a2e222c23586d104960a6c14a817d0dcb049c0f846778a06145c28486fb0a0e1bf402b86e3082e141437f829b052a1e8423586d10cee)) (q (ReplayFast.packedGroup 6 0x25440740ad8a0a140c28487810a0e1dfc3af846906e602b42b583b7069102b62848503014602ba040c0810555020e03780528103140c2848081015a020c36b80a1015f19dc2eb40ad805a021428485030a0e1dfc0ee84350f82004407b8bd11025020e016812700fe142c2ca85410a0a140c2848781049a0edc04284f9081e1014094815902ce1abc05680af08ce020c26f40af8816101414d829503de0d5404f806c815b141428185090f020934042840f05420a7c04785c1009206840bd4081805a049c03f850b0a8e141428185090f020934283877f01021b5c0568467015e059c28385030816101414d829503de0d54133836504061282057c5090a0e077421a87fa815b140c28485050f0201fc28585070efe09342a3812701021b5c05686ef025207743fd40ad8a0a140c2848781049a01fc2858595076e13e426f8085081e1014041c06f05ea03d2040c46b0422077a016c07f0a16141428185090f02141c3bf80af08d61b5c01680ad010a140c284840f053e0a8404985c10a0a1e041db811900fe142c29580af0a0e1dfc23586d7005a03ec02580f501021a8a016c5090a0602043af840f053e0a8404280930b8215942828781076e102c14d802d01aa175c152805300960c5c04182ee815f1424281807f0a1602043af840f053e0a8404280930b82165429585050f0209341db84f908160a6c26f80af01aa175c05086d7005a0a94029804b010701bc3c68129004e1a4a016c5030a120a8414d840b01aa175c05086d7081e0a7c04280930b821cb401680830252012435740af8a061424207829f0542021404985c10a0a1e041db811901f6012c07a82a5015b1cb42818509081e0a7c150808501261704205829b01aa1e5401485d68103140c284856b0a0a1e041db85070efe11a41b983490a12140c20582a10536028c04040838a061424207829f0542021404985c108160a6c3c68029010303542eb407f8a0a140c2848781049a046404285070efe103c150829f0a42161c03f86d70102175c1bd821701a2033c01180a301261d7c2e0802700521a4c3968083024e04a4357804903420a9402983170a89020e27c829f05360a540f8816f08ce105425940818b0e021428185070a121dfc27c840f05420a7c041876d06de02b42e08093015e00d401b8693086a08543e087fb096203dc04040ad8a06141c284877f01061db40588215015a1a4a058c5030a1201fc36b80830eda161c5e7829b0a06141c284877f06de13e414a80030c06042c0f78467095d02b6150829b081603545e785030a0e14243bf836f0ade14143c083b7023213e401d872d06360fd41e9866d0152000a041c0ad016a000a03fc5530a66148428285030a121e041268119010a141c3bf84f9081e0a8414f821101ce175c0a883ed06de1db405880b70cda015c1318283021a018c04785c101061424281827f00fe0434058866c8107140c28485070efe05441bb872d06de1db41f6852101ce175c10885530a6614143c0824d0232021427c80b1016e19b402b8263050604340d280830d2600ec3c641518a061424283877f0a42039c2eb82110a0a1e04235858709f212bc5e7810b000502be01a803703b902062b785330a0a140c2848781076e046404285070efe13e420782a1053e124402b80af0cda0f4c1fa810900c6020404785c08217140c28385090efe02b4055876d0922015a073c21102320dec05080ce810b141428185090f02141c3bf80470cee175c08d837b042e054436b854b0a0614240fc866d010a19dc2eb811b080a0a8414a80fd01ae039429c80030e42164c073825f0a2a1de429883cf021514e628285030a121e04283877f02a21b5c2358249010a13e407280030e42039c3bc83ab098e136a0a8c151010a159a133c63f1005080628385030402127a0f5c57f0a7105460a8829b052a07ac0cec18302590546281850903f205440428677081e1014150829f05360a540f5812702b204a4357819d028e031404a80fd00b20654048424b8a0e14141a78480833b141428185090f02092c0fc866d02a2141c3bf86770bae085c08d804709f204fc3658267033a15a205ec0bd0005148e2c5852283f302142b3808503f202e400141f980ae02140fc80028a9718a41db80a101f6174406745178aaa0a0a0fcc5030a0e14243bf81f9092202ec3b641f9812a054409985030a0e14243bf86770bae085c1bd84f9052a0a3428b8467095e161428a854b03f20974120872082a3021428485030a0e1dfc0018097012a054433680b90176015c3b684a10922206c4258bcb113e07b6117872082a3141428185090f020a540428003012a101415080fd0c52093433b85d70a2e119c04b85070efe085c1bd811b09f20a7c14d828d0daa142c29085530b0e034425984af00461054245816d04121a4c02b815103d91b5628285030a121e0414a80850006025420282a101fa18a412683b70cee175c04c811b008e0ff429580f901b60e843bc45178a0a140c28487810a0e1dfc205840505420a6c14a8097013202540f7835501fa1b5c3af851708d6200a368c09f03dd02160428017081e0a8414f80110121021600b801f081e2efc04285030a1217043ac850d0d9601943f087d90cff0be43ed450d853e0a345d640858a0614242e080010cee175c08d80470d26009c0d28011005a) (ReplayFast.packedGroup 6 0x85c06885290ab6158c1664037802200da032c30d0eb9016e186819b00b500de00f802d0a0a140c2838783006e1cc420b840f07fa01943ee885510ca0c1c17d875c80cb140c282840f053e0a8404885c3006e142428383fd051a10d41868bad00b71414281875d005a1b3c2258064806f02a4281850500b6170c14f828d0eba00dc00e819b00cb1414281875d0d9e01943f0406b8aea147202dc2a1081e0a7c5ac40378a0a140c016829f051a112c367801d033500c628285030a0e1e0c01684f908ce00dc20a805b179e176408d821706f612cc2c4858b0a3215ec037804700d600c42e181a9063a116c0458029004e1cc434b80a90eba143407a40a9881e0ff415d830c8063142428382a1081e0a7c0488031005e10d2035c06f008e141428185070f06119c02d8bcf0bb2085c01b841509f20dec25985890b1615ec28c811b005a018c04385c300d201ac367875d033e0c44225845a810f06a418e808680df141428185070f06119c02d8bcf0bb2085c01b841509f20dec25985890b16146408d802d0542101414d8295020218b403785c303520c7405480b300c6006404380890092012c01480270d621d04398869717860a9424440b3805a140c282805b00de170c0d484f90a0e1e0c2338bcf0bb2085c01b841506f612cc2c4858b0af60c7422d840f07fa0a7c146801f003a0c340cd80b281eb112c36740e782360342054c01100b501be150840f053e024c007808e80b700dc03782dd00b502062848507085901be28285030a0e1e0c150829b081603542ec837b042e119c01b841509f212cc2c785750a4e046c068805b0b12162c2b885870b2e15942078405053e0a54125806f054a1d040548101012618b42e180e7004e012c36c8697010202b2054c02d062a141428184f9054210141fe8295008e2f4407e862d076a0fd4176839f0efa0e3c1c9881080df141428184f908ce00dc20a82a10536102c06a85d90a0e1e0c0548405052a1d840518be30c59016e28380370a1210b201bc05b052a10141508be3006d016e00885030a0a2f3c2ec85070f0600b4150840f08160a7c07a87310e6a0b7c34b801b0a1e02442e140378a0a140c2838783005a0a84207829f00de2f3c2ec803701ea016c39880930e6a170c0a8c50f0d2d00de28285030a0e1e0c0378bcf0bb2085c3168467005a13e4011803702a21cc202dc5030a0a01bc150840f08160a7c07a873105be2f7c00d809100b503d62818505179e17642838783042e119c01684f90542103c14f8151005205f42e1406f8a061414125806f0e6200b428285030a0e1e0c20b8871080a0ff4001809510ca0e7c40983970ef901be12585030a0a03d436c862d0232119c2838783005a13e4150840f081610141fe829b006e035416f85d900de085c1bd8bdf0e82017c18a83b50b7e1a5c20c8871096616242c580030ae202541fa881307220e7c3be40378a0a140c2838783006e085410b86970076176201bc2d50046092c23385050a06141c3c1802d09f200dc2ec837b02f6106434b80390b8606a418e81c5095e07b43a082a50ec2028c3fc81710fe907b608c804b17d50716016831d0352141428185070f060dec08c85890b1e162c2ba85190a4e022c069804b01461d04152876082f7141428185070f0600dc2ec837b0046046423384f90966163c2ba852701a100de16a80230496046423385050a06141c3c1802d09f200dc01d85c30d2e06a418e841910e221540b884ad0b1212042c582a50a321d04025808a82e31414281840b07fa122c1ae836b0ee5054618c841706ee157207ac5070a0a074c241402b80561cc2037cbd100dd02ee1b180c6815b02b402940b785aa0aa205ac23f03a102a608d821706f6033c32d84b2810b15d4297406f8a0e141414a828d00de090424181c7000501fe03f86270c22037c2f9407f816e194c06d871e80df05ec2028295054203fc281840f05ea014c03f806f102e03d444888670736189a03fc405081e0bd402985070a0a120c0bd8295054203fc01685090a060a7c0b8818b16a604a4001842f0286092c05a85430152015c2af82a90176083416a81c5086e01fc0498085113e05443be417b880a0ff41d085070a0a05ea0efc7c1102603dc3fd417b96c612020a8c3990f7e03dc3fc410b8a2614d207ac8170f8603dc3fe40b781ba036433540b5881e10145a9854305ea014c05a855f041902d62028295054203fc01685050a0610dc03f85790c5a036439140b1805a140c22c844b102e2244433839b0ea502be418888303ee210a042c02d0a0e140c31585f90b5e143c2e5402d8a12140c20282a1052a021401681010c5102b603787c281030a7c14a8bee80ff203c17587b4805b0214202840f05ea00b404285090a060a7c14a805303161abc03780510f8500b6040802d00fe142c2b585050a0614243c083b70a0e1dfc05682a50ebe11a41b983490146175c3378b70815b01fc285802d015a142428185050f02141c3bf840b080a0a6c14a80af08ce11ac36b835503de027c5b840af80fe142c02985950a56141428185090f0209341db84f909b6137c05882eb015e1fda058c5050a0614243c0824d076e04640428295051a03e43e380d716a609040f687bc815f141428185090f02014c126807f0a1616541db84f909be020401680f700960bac2e080310006))) (q (q (ReplayFast.packedGroup 6 0x1d4c26287508597222417c885884cf077c2818b8b098a1d4a10ac5050a061c1c38684c30e150846281802b0d92131c35b420185d20b8a0fcc7c505d622220f6c69d098a1ab20efc44d089600b20e2c819073622620d8c86111220bec17587330c2a036c32b41a7881e101417a83fd0746142428287ad0fb61f3c3f287df07360bac0b8419f805a112c364417d8736139c3a9417b87360b920b8c73b0e7210e434f41518232028c10980d2811f06c404741018d6a1b3436240f5864a0eec20940d18a02116a059c505044a11ec25e40a982420402052c09f0685020612684dc80df0fdc1fd82f480cb0dfc1f083210825016e00b80728067085c1bd83f50b6a033a018c01717a100ae0158b4b006600c428285030a0e1e0c14d82951006016c3b0846d0db2025c0f74033800200cc28285030542102c14d806505ba03542ec805b0ec2028c07a862c80b700c4205840500b50196018840b080a0aac02dc09906a900ce01580630062141428185070f0600b4150840f0816101414d829500ca016c3b083730102105c20c87310d2e0b7c01980390076008c03780030b86176408e831d0112085c28d857f0a4a034c05280a30db218b40f7809b01f902063fd85030a0a016c3b085070f0600c4440846d0db20194015840f08160a6c14a834703de21c4155809f00f7000c00782de80b700ac03d8b4b0ff600c444085050a06102c202829b052a0d5404f805a80f7019401580630062141428185070f0600b4207840b080a105c20c87310d2e0b7c15280330072008c03787410006170c18a811d0112147c2ad857706aa0ce419d87730efa0ea45e040658056006c001807b00ca00c42058405013e2dba03dc0650056006c018840b080a0aac00185ff005a141428185070f061cc420b8bcb1026210c28285030e4608bc44340658056006c28285030a0e1e0c01682d500f6106434b80810006025401885050a060a84205840505360a5406a80b301fa07bc03285d88103140c28285070f0600b403d84190d2e0b5401882a10816101414a8081013e026c3018355016603f42ec8761014618b2040cb4f005501ee015801b00622204282850305360a543fd856700b707bc42181d90db100d6284850716d900ae01a807b05a601ec01580350a0a140c2838783005a0a7c14d805b08321a5c16a816e80f700ac28285030a0e1e0c0168731082e020402dc0311102208c282850305360a540684037842a054a015c035006e00c428285030542103c2058405053e0a6c14a802b0b86024404782d505560aa41aa805500061b44098402b806a00ac16a85050a060a5420282a10056016c080862d005a01ec01b85070f061cc4020841702ce2f440ef405b804600b418e81a9023a00d415785050a06141c3c180470116147c2ad856300b61cc420b83770595016e16a8034805700d428285030542102c14d80d50bb200ac023805b0e6202a43ca80270d2e0b4c059c0311006141428185070f06102c202829f05360a54133816d040207bc36c846d0ec22d341aa40a98a0a140c023805b0e620a8414d840b01aa176403d8035006e141c3c1802d01ea0b4c0b8815080b7140c28282a10536102c06a85d90a0e1e0c0cf802c8057140c28282a10536102c06a85d9024e00b42028295020205ec31680a301421d8436c805b0092012c358874102520a9434b86fb0055016e28285030a0e1e0c016829b051a1e340cf80270e621a5c15287b7015900d628285030542103c205829f053600d404885c3016603542ec817b015205f402d82de82fb02cc2818505081e0a7c15080350122170c2838783005a1cc420b817d0fba1e7c03e87c082fb140c282840f053e0a8401a80910b86016e371805a82f71ec43ca807d0f9902ce282850302fa011c207829f054200d404885c30a0e1e0c016840b053603542ec819f0e6202cc013869702e205ea059c0350f221e7405987a4833f0dec18e81a9023a105c014808b059a147c2ad856282fb00dc1508405052a2f8a0bdc7cd0fea02cc40040f58062141428182a10816101414d829501aa03f42ec8003013a026c5db81ef0ec2029436c40358a0a140c2838783005a008c01a841708321cc434b806f007600e42ec85c30236085c1bd831d01ea2faa0b8c0310a0a140c14d82950c5a028c05087610db20a940f8812900c103d62818505005a141c3c18035082e1cc420c86970072170c07a815900b503d6023802d0a0614142838783006a105c39884190d2e00ec2ec8415053e0a6c0b580a90062141428185070f060a6c14a8267100607c43f582010db2075c3f840a98062141428182a1080a0a6c14a810103e2019631680a10db100d601a82dd006a01bc01685050a0613e420783fd0fba215405980a908b60c4403240a9806a00c4440806f0046141428185070f060a6c14a857d0b0615fc2ad853d0152176401d8697042a054c09380d18ff607c40ed86d8815314943c285050a06141c3c1821706f60342037c02d0a0a140c0d381a90d2e00e42e140358046141428185070f0600b427c873106320ddc03785d901521f7442a82cd0ac215d42c080b308b62d0c0d48697006a170a059c5050a06103c1fe82ff00c902a6281850500de17642838509086a057401a85c300b7103c1fe829f051a016a037c5050a06141c3c1873106ee00b418c80230236) (ReplayFast.packedGroup 6 0xbe422c802d0e1213143ab402b881e0ff4182813309ce00ac016821110ca175443e843705c1084601685070a060a7c14d845910ce0be43ad84a90832222c3438b5302d5077643f85390275071617c80b1856608045c040af82661424207840507fa0a6c14680b104122f2c18283a3015e21bc44c884d113e221c4488bc703ee116437440af881e0ff41828133051a0a6c1048307015e070c1888459005a1484273841b0a3d070e42381f7112902c603d8509081e10141fe809f060a0e8c1a180b103a207cc06180c10386207c4378899110e22445e384590e121d3406f865e838712b420283fd0746103c182810100f2070c0e384e704220ed41778266838721ac3f081c5170902c620783fd060a14242828173016221bc44c888711222f1c22c86a70eae10f417140b180f605d41fe809f080a0e8c1a181c31696071c2b080b0838f10141fe83a3081e0c1440d87e310da14c40c7839b0d7902c6273805701621f740c7836e816300b420283fd0746103c18280b108b2123c1658866838710141fe83a3081e04040998507081621fc43581c5170a1f845a4806d05be1e9420e814f0a8101ee099840f081610141fe836b073a0c14080807b017e142c2bf81c3038e14d44378bc70691071e099828d053608240418513062e0c1a0e1c133051a0a6c104840f07fa0c14205836b02e613e429a886f178e151a05fc23f0136074405f80f280f7040420283fd073a102c1b5813305360a3428e807b0a5608245e5850b060e148405784590621040642e885f10aa21842b584e7005901ee20283fd073a102c1b5851d0a5601ec04185210aa6151422c814080f704cc28e852b081e0ff41828405073a102c1b585070a0a08b40ba851300f6070c241810106ba050407f8876820314f436181df0ab901ee20783fd060a1474202839d0a26102c1b585070a0a0a7c14d83770202120c5a9854b038e05ac29881df0baa077403d87e08aff04cc146829b0412102c1fe836b053e11540cd452788aa11b227cc40507fa0e74099850b051a0a6c10485130a4e040402b81df062e13e21bbc3fd080a0e84205836b0a0e103c182851d0a56144c080854b0baa077c1bb889309521d922bec29f05360a040b4457b83a606fa2b2c5070a060adc2b2813c862f0d7418b4579893e127406180bc8633080c24f41dd863207722bac015000515c641c818f1129124e283850309262d5402b4493891a124c375456b90ba116442c4569813e14fa1c7c01300050c661c783188acb0d5c0f984a0891f141c28186c1091e1afa2b1c01f00050e3e249838e8ac3030c001455d8a0e141444a887f11262224254876f09aa2262244c4890e95155600e8bd08aa70ddc44a45478a0e140c3a587470dce151c247888c89f31414281874b0e920d2443a84f91131152e1fe84050742102c1b585090a0e140c0c6853d0a6a14ac3a7874d0ea6123422488948a7b0d2429e88988a6b218429a889e8a5f14bc41c45478a1214143a2874908721a922a2c85511060d74438454390560bfc41a4539829e0f543d245318a7214c442e45418d22105c33e453d8a0a140c20283fd0e961d2405684c5074208fc382452f90560d7441743198a0e0c64297453985fa0bfc42840bf817e000a29ac35d10f514ce1fe840f00c60c3444c885d10d60ddc17d80ac86ef21741ae88748633141c1bb876b063114c617d886a8a5f0ddc39484190cf5149e2738835108e21d443581f70a4d14ae2958bdb102114ae1cc8395101d14a620283fd074602741ce4307860e0bbc29444918a0e140c27384910ef514a62828057060e131437a452780ae141c1ca86f3091a0cd2290c5090a0a00b43bb84c50e31147e2848505005a130c3ab431585d20aa207fc4d5099d02b628285030e921d2c261874281071414281831505de1c5c261871480a70e5c3a140518a060a842078405052a03fc17a81710106139c17c86a90c3a02b402880528a271424281889510da21e417c83950a25147628e8bc710dd147644f8b7d10f5146e27384d083f3027c5a5408390da219c273808282e310141fe83a30a121414444886b038a07e40b8451587360b9a289cb470d790c562828503062a1c42287c33510e914361cc8334883b1424283872b0eea10743474455802e1152285c28d053608242828899106a2254423887503ee0d7402b86f109f3130c19a44df851a0a6c104885d10c2217c415845b107913761d484a08693142428183490d7511b623687e4895b063409e44898dce123c3a343778a120dda20dcb6910d90dde344876b0e4d07762838503005a07741bb841b0e5d11b6146829b04121f843e987e30faa116e27386b888ab025408780cc889b141c281802d0ee2106434642ed812a0bb2225c2f716f90f4e00387aa876b077c28485030e12112438643a983e607021c9c357056d0e3e2848507071e1be436f84190dc10e4600b8b7e871f142428386730cea105c33843778a0e140c0ee869486df21fc2ea84e708a90406283850302010d8e262870886931d2c2248744820304041a4848f091a1aca1a4c5030a0e040402b84910d8d0cee00b810f00f10ce614d828d041202bc02b4319882e1a2a18bc1f710810c563b384c50ed101ee207840b00f50c46419888d03ee2112183c50500ae1b6c26186dc85df1324263802a85db043c07942cd842a)) (q (ReplayFast.packedGroup 6 0x155c1414109822e0422044c11d0111043608b810c811f04940474087823a021a0cfc2211731024e092809281230494048417d8a12118a0bac50908c105c6284845e81ab048c06a416b8a0a138a0a0c507098104fe28384be826f141c25e4113823e044a080c50309ed03f628184f48187141427040c18b1614da05fc28307ea2e942ac40bd801a287a041c39705cd01ee2a8828280af0a0c2ad855880a707dc0a6813a80a30c3c1fd8308805700ac5b38052805700ac05780528057140c20783fd053e0a34015885d10c2217c41584df09ce030418287d9033614c40c786c0805700ac2848507085a0b1c028805708da14c41594057817a014402b829b0a0e00ac284842f081e0ff41828053053e0a54041846d0a6201ec0b9809916e205a412581ef02610146283802b0a1210bc029840507fa0a7c146809f0182066c02883a3047e073c0bb81290af901460608507005614242178149081e0ff41828503017e01440f9813b107220ec41a882d10161f4c2a1817c80a303041fe828d0542014c05f8113013e0d0414f819b0a0e00ac284842d081e0c14202829503a205cc15280fd00be069c0b880c300a2071c41c40c390de207c0d887c8818307e40294057851a0a6c1048056817b14a45a540838722014a036c1c11081014e029806d0fb2214c430885d0a12103c20283fd060a21441ce83950a62020c03d874d089205d435e406d817a02b403640bd80da014c415886110a62174207840507fa0a7c146830510a20e741ca80bd0fb2066c298818f0d7902f62838503002e127405e849e80db01b4029886110ba217c27388530a06103c20283fd060a21441ce8083072a1f643a98195033d01b6029882b10c2217442f84e708160ff41b588530a06103c202830510a20e741ca87690ea612440ef806d029204da036c6fb0055014e28385030af2014c0a082110181014e28385030af2103c1fe830504ce102c1fe836b00c610141ce840f060a0a6c146813f08160ff41b58405073a103c18280bf00da014c061810105f203020a0c40507fa0e74205836b112a14cc3f0413f8a16082409f80579076213444f81f700ad04fe146829b0412083409f82f910da116c41f413f88160ff41b5807b08aa2f2a080c86d06ba218a060cb83005501b604b80c0805700ac03685070a062d94080402b80da2154284840f080a0ff4015830d0fb221842b5839d0a62147c3a6402b805601b441581dd040e0402041c86110a6140c20283fd10a20e7429883950ea501b6283850301062d94041802b0a0e140c24f849d06ae081c41a806d04220ada056c20703b901b620283fd073a103c1828083038600ac2848507052a0a3441a8831107620bc4168395042a0be43a6874f0482106404a806d0d09020e041802b081e0ff4182883b028202b4133821110de0b9c1c5839301320d0a056c1410056020c41d840f07fa0c140b5821108160ff41b585090a0e227c4438535015a1d1c1a48745083204fc341416b881e0ff4182826680a7103c1fe830510de2f1c1fe8405073e102c1b5886f10f614d4029881e8283020c44c40ad8926141c281848881070ff4056840f060a0504041802b02d6099c108807b0a5214fa133c1950032077403c80b908b902b60a0802b0106103c1fe830502d6099c14a828d015a0902133c02b0106050420783fd060a15a40b542118a6219fa0b5c5070a0620c441c882d09ce0be43ad84a9049620da0a0c02b106a020c057c01d16fd02b604e853e810700ac207840b080a0ff41b580af02d60c141ce820d010615140a0821508b205d401684e70a25020e20783fd060a0a5414680ad010614c417c82410fb6065419d420d880a0ff41ce840b06d614bc41682f9015902be057816b880a0ff41ce840b06d6142428288750aa622244358083072a05cc3b1876708721aaa057c16b015d07760ca8019028d05ae00e8566818710141fe839d0a0602b404182f9047e21b429584e70ed102be20583fd06d600ac14f829b106220e429784e7015e1134254816b16a620da057c5070a0a140c20283fd0ede1dc426284c30e261d9411f83a080af015c44c8509081e0ff418280ae81832d2c3f0402b8056141c281840f07fa0c140ee849f093a22640f980c3018204f40c6818f00f21f920eec02b16ce141c28181dd10a621441ca8b75093907760ee802b16ce08341088215880a0ff41ce840f060a01ec29882f9107e1f6c176840507fa0e74281852b101e148411784470e3d01ee10a82ef00f508461fe840f060a0a541468241012a084429882f916961f6a108c295051a090411685070a06159415b818d031e0d5c19d84dd0fa908360158b670a0e140c43a886b072a12741ab850e83bb00ac0e1c5070a060c6203dc5050a060b32015c1330a12103c1fe829b051a0c14015820900f62264426889f038607dc057cb77027901ee0158101081e0ff418280af02661424282807b0386139c441886d111a0be422c875706c604cc0ba817310520cec09c857108d9070e016833908b2083203dc133051a0a6c104810110fe070c09d86f905660ad429883570a4d00ae20783fd060a040403d80af013a04cc28485070a0a08fc05f81d1071607cc015886f1132227c4438891178e084422c8755091a12a43a2889b066e1202015c40f07fa0c14284850503ba00ac441886d111a) (ReplayFast.packedGroup 6 0x1722031c4070526030c092811f0242104403f83fd098616e403182b1034206a40f681b30e310ac60908609080e0a4c061871d076e093408f864b07ae09a409185d3024a16e427d811508220a74165811700ae169c2c884f109160c2c38c8465082a0ac438d84250e020c6c1bc80be8563048430484070526030c38e83b7023e192c1eb81230ba604942dc84fb022a12341bd87110a22092c18d831309aa1c0415887070572215a185c11500ae160c09185d3024a16e42068299063a062405f841506f604fc38d42cb823e192c1eb82690246174c09285b909f6103414c81150426082c10b820f0cf21b6c38d86d3021a1c6418e830b027e1594245849b0e1e13c4388836d05950c2e20a842b01a21c042c083790a210436208829d084e1192031c4070526030c08f812100fe0ff426186090e3a0edc32583d704d2048c2e981250b7213ec1ff811508220a740be8719063a111c38383050616018c26481a70b420432264c37106f21c4415c870087fb047c09084c9098a0ff2261c11f0242130c01ac0350ca110ee092812105260a7421d4469901a1ecc1758814877f0efc5de4237813608dc0e74373832a050a08ec37308d204722b2c22508fa05021a9c35106a6104a1ddc3bb05e9142616a85088ac307942434191832e0644151455f8136073c10c81d08a5b09ac098852d025d15761a582aa8ab70b4c218455983ca04ba05dc11f0246026405d444589aa11122abc5230a2d0f7e12681c68443088410c8144815303ac1df80a886bf0b5c00a82c0831306a418e80d08113085c1bd80e70d020222089c26d02260d7c1ef8342830f061c0c482a280cb0ae403282a907820aaa102c01d040a051a2a9c14504e2086401545518aa2154c17e82ff1619154e58d82fb162115464f689e305f22792032c06507c20aac1be841281eb0f6407a454b89aa11da2a3c39505cd141e28381c68a8b0e541994543879202a22a0c3c5015114f60988221025914e60b1812e8a6f060c0ce8221026114d601082c08a6705640968255025d14c618f830a87cb06045c6825702610e1e1f28100844f089c062403b870e00ea07ac37f01e914be17e82e68a5b086c128c1af04a20a8a275c01909d514ae0928123002614aa293c11f0246149a295c159007913ae0ca807282e30cac0b842f3802a0b5405b82ab05860b04179831f06fa0f8420941cb83ca072a1c0c381027d0fce1f783f107e6131413084ea8a4302641b2833e84cf08a4133450f84b6030a162c38904560352065c01f06d20b12064c0c90002032a26ec3bb07820d02015c02b09b90dae015836a81eb00ac07a406580560192168c02b05a1104e0158412854700ac151450384ae07bc04d8bbc880b015402043fd8a5219a201ac0db0c1d00b61a281d308ed00ae2968531005600b401a82e90506000c40f8099062a21ea1e9c34706650cd61eb826917710b8630b865901b21c0a0e4c5db0c6a03743194035805a201c01580b707a500b60158035005a0264297406d829e04e2016c02d10e214b41ca82e110e100b6016806d05c221d2036c50f0a5900b6015802d050614aa016c40507fa0e7429882e110e61164001802d0a42140c116855f03e6072403642e1805614c42968333066a0d5c16282f706720b82298c01f005514b6015803510d62194298852d10d914c64338459005a139c437452f8ac600aa294c71d01b21892079c09b01e5149e0ff80c48a3f00840a2451d85d2017a158c48d0561144e01082c28a1f0e5443a450b831e04e2284c0150585141e5ec81b08a0b0e5419a450390f2139c43d44f985f20aca27bc1590026050a27ac3b9074513be010814684ef09dc089403b8076089c06a438387060df415e444388b2110a276c2c7086113ae0e38bd91765138e2bd813089c30ab426fc34508ed0a5e148829703dd137612a81ab0545136e0ac812c8983240c0038a16897f07dc0de4473895211ca0d9c1b302f912f60fb84b18276052425844b382ce04ba177c35d05dd12c6207812e895f0bec17144ab82b6050a24ac927000e293a0fccba303f1124e110816c892307940e6448f82ca079e0f3812e811f0ca40474489813e0742236c8bf000e26b2231c15d0085118610f813688bf027c0e740b185f602c2183c33d06ae0c1a22dc8fb000e283a22ac34f055511360a7813a86130d341844449845204da21ec00d1171107616982a888370d3c156440f83a606f2205c2f905c50fd6006800911910ed622c8420873f0b74155439385aa0aaa1bbc2cf05810dbe19183048693002445f42ef85de0d221b5c2ab05520df41e08412852b0a545604363801223fa1a4c31705550ce6174834505590cde254847486630bbc1544319821e016a18bc34506610c561cb82e48623079c0ab812e861f07640de430d86520242184c2f305590c1e15582ef858e0ad2176c2e9068a0a9a166c4a909290b2e28885a48543026c0e7429f858e0c5214dc2eb05c50a560068a12851b0e5c19a4283803e2f4208dc2fb056d00ce08d8032823304645c8415186ea0542040c4fd010103ee08c80fa84cf141c3dc424b89fe12ca10ac4ff0961084627f84aa81f3046407c420d89f613b20fcc4fb09dd077e27d84ea823b13fc257408b823a022a069c11b01a5033e08d80ce838f13f426d41c38aee0fd20d8c56f07e9069e2b683f4822f)))) (q (q (q (ReplayFast.packedGroup 6 0x104414e85110362070c2cd853b171e0fac37b80370c9a119408684250c5e19040d28213075d00de019811f024200a42f083ad024a16c41858063081a0a64149840708ae06a401b846702d6050401a8415010210dc21c8643039200fc32380470c6e083c1d782a50c81011e08f81250b620a641498057008e022c01381f1025218ba02bc293053a062c09482a5086100fe08f81250b6204842f08293053a028c23780fb0c6e011c0c58127025218bc013821302a500de08f81250b6204842f08293080e0f7c328816b08f211ec3238637041e08c2014c4070526030c09281210066036c2d581a10c160c740d4811f084e01fc27d8037079e0c2c0318115006a0eac447889708b222140148313042e0dec05f851109b2163c1254029824a04842d5803f0f5200a40138605085617d201bc125024200cc06d85ab0616047c13f82690206098c03f8601034210a43058313063a00940444033806e104414e807b024600dc2e980570e3603040908609024a16e408f864b022a0a4c2038033018614a2019c1a906f6085c1268033020e041408b806b0c360b2a019c24d076e0c740d4837b042e02fc0e1810307d6021c07b803280af030401b81230ba6048430481250b72047c3258063081a0a6408a8293080e036402b82130416083c33c86db0da60434214871900fe0c741eb80cf02d604dc133852909161c041db83790669033e09185d30242182408f864b022a119c23e847b0e1e14a41d883750a0d030601b8411053a140403dc17d0e31015e01b80fd01b2015c09185d30242182409285b9023e192c031840d053204541498407053a045c5d9851700d6186c0698bd901821c040678679004e0544387807b02d605042948415084a0edc04081530e32049c18e843901161a74023818a819f00dc07e80d900ae018c06740fd823e192c090826904c601fc21486da81b3048401b8609023e192c1498407048e093436981890a51033e09185d30242182409285b9023e192c2068115022e2ecc30d8bd901a61c04133807b0e1e0dd405180ce81a7186c0358379075d01ee23384790a520edc0e34057824a16e40d281a90cf2043438c403780c6049408f8115024207b408e80d9048616cc01b83ed07e20fbc1ba837106f20dec33086630caa199c03d80b300fe034c07e8057034a06a431883fd0cc903f6206811f0426083c318863908fa099a069c40d0532047c2d3859d041a122c09b846708f2067a059c3ff0516125c07e407b823e048412e82610c7a10a403f4037823e047406c81250b66090c0f68299022a0484149807b0c62009c0d28213016601fc0d086650a020c740ef825d0c7a10a4333841901a61a6404580a10a3218e42b980c1049600dc23386e481a7084c0d28027023e0484149829d008e012407b81c901a6062c292812703d600da0efc213034a009c08b81df00d6097a059c1ed0426049408f80d90b6606940138243022a104414e84fb04c2077c08b80f700d6022c18e81f880f7047c08e80d9024a16cc0f68063022a04841498407042a01ec13e820b042e083c31e86670c720434332831d085201fc059848b0936198c1e8820d0b4a1444158818988f605aa059c11f02420364214807f024a16cc18e8243081a0a6408a80b3027e11841588669082a119c44e81c70b32166c2c6851109d20622214c3ff0516126407e407b823e048403d826100fe109e1ff828b0201105e1498407018501ee08e80d9024a047c2d98411053a01ec0d481f982fa199203dc11d01b20854092811f0b66090c0f68063081a045402b8517022e1674291806b075e19540fc863900f6199c133846708f60ac40cfc1c70cd101ee08e80d9023e07e431c81ed024a16cc08a82150486145c291811700d60ebc32a83fd0cca01ec2a680570b3a0a4c203819f02d611fc118866083f3045408e80d9042a090c28b852303da02840fc80d28463028c01280d2833f047412180d900c6047c09082b10cd202040e3846b0872119c31c81c9033e06ec11843fd88220a742148464875f00a418d82e181a6097e07b808a842b047c28084ff0cca043433341f9823a047c06c81ed024a00942d941df804e06942ab80d2823b101c1498121023a030c312411d823e04842f5825f03da09140ef8623042e0dec27e8121024a16b408f85eb00c60ffc08a8411053a0a2c447811d01fa01fc1eb8215082a119431081a908b207e210ac11f024217ac1eb84fd024a16b408a81a10c4206a418e8057017e164426b824a8343104414e817c823b13f409081250b5a0454208848b023a105410a859100ae06840d485fb0366188208ec48b00c6223c27e8121024a16b408f811508220a7423288850c4206a420b843700ae184c1708591023a0a9430f41df848a13f408f81210bd6097c09285ad03da018c2068299022a104414e83fd00fe223c2138465027e050444286210916119c22c81a903be168c2d38bd900ae071c10783af0bfa11f430f442780c6048409285ad007e1ea401480270c2610ac2fb403f824a048c008803f085600f201fc125024600fa1fec3ff051603f408f81230932125c064406387fe0a2c080806286db049408f85b103521932189c11f0242193c06d860c806b047c09080348617047c09081230b8e036c2e642cb810e03dc06742b181b20edc33441ed823e048409185cf01b2) (ReplayFast.packedGroup 6 0xe0442d43a185f60bfc43443878fe6001c3cd438185f20bf43eb40ed87fe047c0908407073a03b20b6c1af02d909ce1e0835484db0794242420d813e09b41394093836a024a0e3c3d1098a08342cf81c686f30044062429d86f22a3414e8b2886f30de4599839b151d0de61cb8395152d0c4e0c18176843305fc0afc15f0259081e0f2831281f7086407d4145840e00740a2437586e629e4536839514d50dce5cf839b07322b4a133c267160e29fc1cd8af684cf099c1cc839514f9099e1338a8286e3027c1a0412b83ca04aa079c09701e50db653884d514e90cd653b84e714e509ce13981d0865706040f181308637055418d4329878a2ef218ec23f02ed0c6e0bf812c862714b40e7430d800203d419f430b869e0cfa07ac0f50555087e10c821f090503d615680f5068105660098158810f0074043427f881e04c20aec32b036503be0ae80ee8363025c0d8427d84fa09fa181c09716190c06005897284ff0acc13f813885db025454b42b182b21ea415842e1825e04c40ab818685af0c9c0be42cb886605f60db817c857302544fb42b182b60564496423184620cca152c4b5090108c61a281bf0462133a150c2f916f90a761cc8b2c83fb139c26541cb83fa072a149c1b5012109fe0a484ec84fb115c2294279812a29c213bc095157909d604a8a7c84d303f40f740258516101c1498241004900ee00080950075099e1cb8b0084cb0764051426387c604020b8c1710939098604a88c282b314ac0ac425f812a29e212ec0971455096e25a8484849b063409c424b830604c2124c4b50939091e0038902847b12d40988063890a018c2414221854606440d5c23d02ed056629984f702b2136c0a2812f035609c411082a282b712ac0ad812f0aa604b2121c1d90a9500ae110802a844b07a40984071890e12041128380807700ec023807101960f9c13b423189a6074c2434227813228ba111c00d14d1085604a8099151d01c6065803b00e2011a0d0c097034100ee1038369017e051401d80c88373093c0f7417586060c042094171894609d41c3404182ea05c40dc81b70081050610f814083bf02640ef421381320254536420f812a29aa105c099142d07ee16382ec83f3026451e41ed813229320e4c099039107ae04a89f883bf025404b8a88839302544fd41c38132254a0d8c095151503fe1cc822f01fd06a604a8ab0834f02544a441a5894e108a0d0c09514cd067e04a89fe831702544fe4189812a28020b7c09514e5051e0a18147043605ba0b5c1d50379054e1178b5c82a3282400388f082530034516411d8012043208cc00d1479045e00688ca822b003400488ca821b0034466410b800e23d2083c05900ba0f245de410580b20c3402f40fd84ae095407e829104ae09540488058820709e424f40fd80be0ca402c40fb84d60a8a07bc01308c503ce00e81fb044e0512077c0130289037e17c851481bb1e3c06dc0070f9503660858590809707fc02540d3813e0732068c4a708e9033e00a82d70585030611f82a0817f0da400f82c28177129c25140b383e61394252402587420092051c22f037d028600689b080af0c7c02b408b80320dca044c2db0ab9021e04b8526810308fc0794047803a011a01fc097007d009e137802680ff007c05d407b813e0cfa035c3c70a1d018e12d80618786030a02bc3210551012e04b81cc80930e9c1fb83a4808f081c0a3403f84060732019c22303dd009e1ee8100804b00fc019811f024203bc0128027024a0a4c203817900c21ecc02580490c2e181c02384c701861862025c11f024203bc0128033024a009c2db85bb008e04941498407098e030c2de4047823e04840778025103900fe08f812101de009401f8809004a047c09080ef024a2e343d9800b004a047c09080ef0fcd00fe0938033023e04840778025004e105c40e843b0d3e1a84263869a806f12d42164035896a10ba019c1210822101c17a8125023e03bc0128b8d101200343f34029872a0b92013c12502420ba42348061171a10ea012c027024200cc01280df024a047c06e85a9034217b418e81a90a02048c2e280630526101c014816b0be20eac122842700fe098444784370bca00d41ba83790bce0a942f14035823e048c09085c5081a04540d380bf1742082c10b820d0bbe17bc24584608053009c0908033004a037c092811f01ba16a40d085ed063a06a428081230b8a018c08a8467082e17c41d58245038e166c288837506e20dec2f385e90bde11f405985dd00fe083c1f940278066048408f83ff05160f34080807e804b049408f8411053a00a42d88025063a05f4326402588220a740be80330616009c189837b022a047c09080290bc20eb401a842700fe0f340e18217024a16c41b680250dee0fac1704027806a047c01480330242011c013803707960f3432480b300fd00d60318788804f047c01481210bc200cc185840d05320dd41b883790c8e192432080b300fe00fc1b6804b004e04fc0a08565093611e431b863b006a0924050820f04ca0462013c03f06da047c3268047024a16c41ff8411082a10ac3178027011601ac2c080d1088e191415c83048097047c09285b10242178402582a50c8500fe208829d007d011e08f81250b62104414e831d06361934320803f884a119201bc033023e048401485e1075a04942d8830b022a)) (q (ReplayFast.packedGroup 6 0x27c0388a7509520db4239847103a60d14069807b03e604e2038c34f061609bc03882d0805b29b40168a6703ee0574536834f073e07f61bc89f0805b29e404f83b914ea0db4539833503fa13341c5822d06e200b40e742458012238a00ac01504d5086e00488e0838f0d142a241bd82d227da0bac1750585033e067817586ae14120b4c35d0a0905761d78a74829707dc0b589fa82730d5c16640c7801a27ea05bca77001a2812032c14b027500d601a83b102b20eda01fc065055100d61e289f9016e2a9401a8aa1068e2a7426a847703a6076401f8a86806b29f405b83b7018e00d454d8a9d0272063409d81f3153e094c22c8179083e129c1318176806b0ec40b38034818f0ec40a4812f025a074c0bc8aa5018e2a840b48a9c818f02dc1d883b7029204b40ae8a9b153e05e409781d314fa031c546848b08ce15645438a9d08b2110c0de82e9026a07d42208331037e05d41d981c682bb068c16e833f086100d605b83b1025a00d425a815d086505a622284d505d21382063c2d5002a0b0c1228367018d040625a816908660a1c10d82f30202127a077c263096a0e1a05bc3b7078a29f455183cb150e0bbc5468393016e0f040558a9b05aa27e40498aa106a20c5c1ab825905ee03bc54f89c7061a2a7218bc3b7078a2a8c1778a8d062e0e4a1e5c3d5076d0f2600f817281a303441ee84f4878b0edc54c80a581322dc2013c02701490f0e0918b7e877b0a941b883bd07450ee60918b88876f237c00389f8876329ac00689f881b7034c06d845e875f0c3c4f8435588360ba420542bf91d6002453b429f801a27d2129c443053e0ed20a0c49d02821292030c25300c101ce03983e7060903361fb83f906a900f601e80cc84b3005415f406b80d6096406143ad946628ec26a8a36867b0d3c19e41b9826214f40dc43ab8022010a038c071078e106a1d0c2f105510e3e169845484b309640984389868a03d20e6c1d1049e0732090c005124903f604380fd024105560aa8157010d085e0aa8157024201f60f4808680cf01f403340d181a21272073c21701cd09ce155827305510e1e25c81f0830b0d74286408f830a066a02ac055011d0e0600388f286fb001c47e4379800e23621bbc00b13050dae0068a1486c30034529435f86be2c941cd8b1486bf0e5c1cc8b2086a7075c25f43418012234a05dc35701750c56174831485af10cc16b842c85970b2c216432d85ea11941e0839e85830084135c50905aa091413582c0848b015c1bb405b802e016a0e3c245038d00ee01d8b96816b026c05a425b896a120412c825a85e7128c1f1849e80730cb401c8292840700040b9403785520bcc01b84b507f60b2a02cc0071211009e04f820300b20d9401384a4867f0c9c0d94323858e0ed2190c2d3085a0e141d2417385a605ca0dbc3c7018505a625a8037086606dc0b4430d831e2ec2137c34f0681098e251849f04de098a179c2ab006e0c9c076417385860b040b9826a85c30bec2a3419983320812168c3d907450af60c18313045a138a15dc3e5020d0a8e04f80248533021c075816102590a2e17e8bb084f7080415640fb849e03ea135c3e1018d02ae067839f016e0d7c1be83c107c205cc05540c585a60d8416182bd00020e94062834281b709ac098812f0436036a049c1d9097d01fe16e807f071d019629a8513063e019202dc05b012601e2128c1ff09dd08ae1758444844307540ec8a74843b00345604025804a1242104c389045604da015c0210286147c097812d04e200aa103c2bb06420b7a091c34f0245024e191809283370a44142819b02ed019e17f818f00cd06460068a06818b0f6c1dc834b01de02ac0628bba830f0fa413d810082eb11642284173863e056e16c82a8824b0d3c07ac0f5067d0096012820681eb009407a402b804a00aa091c025061903ee01280fa82430094170411f804a056a07bc025044103be012817481db00941a940eb804a061a06ec02503210196012806481b7009412840d5804a0bca063c02506d5031601282d0815700942094087804a0a8a03fc0ef015603da02cc20303a100f6063821d01a900960128097024a047c0908123007a07cc1bc805900fe1e5c5c6817280ff00343c94059800a0024003812502421ebc5c687e8807b009404380590fda001c01e4059807a016406d803d16d6001c3ff403d80fe0094043803d0f1e01643cc403d804a025c0088087169200f43e8407f804a021c03f80110f322dac3d1407f8ace009202cc025012e047c091801701ba07cc0624025804a0494090807f0f762e3402c882081bb049408f84ad00b501fe012800b0fdd016600687ee804b01640088b7f00490166012807f070e009404c81bb0532047c145812300b200441bc80c706ca0e3c1044059804a0164163807f01d603741c082b281d7009404c81bb0532049408f828b0246005c06380c506ca13ac1044059804a026408f812300b20de407680eb0f2600343cb40eb8012001c3f4405980b203ac012809903760ffc14c8407051608241b283a3068505ce1d0879281d702bc0124059804a047c090809901d60aa40b9812502421044203805905e903b609281210822101c1548b8d05e90096012809501d900960dd8024874f053c1da43a585a60aaa012c3ff004900f60928123007a052409d43a180161e2a1c0c3a1109e) (ReplayFast.packedGroup 6 0x1b600e806d04d6084a036c06d04f2020c56b406d80da0dcc09180ff031e010c56d418f845e08c2091c04315b901b612f8089041d00765a5801d15a627445b888f50a7e2b140c7806d00a62b7a00ec26f16e2000c00e82870246081414780bf04f90a3e56182e113990816563820515c90a1e143828f011203144e7428f8a8e2b0a143cadd0162275213ec9cf00da2b52091c8ef117a23cc47c812311ed09be17c82ff139d09ae57180df15a5098e1cc822f0a3505be080816e84b70d941a1425995b62d6c5054243868e090a12ac37d1421094625a8262848b0e641e94241972a0f544794221850223ca102c9d511fa01b60c7806c821f00240858089001a005446b410d8042022c0ca8205028e0a440d781b502ee13ac0878240821705b40868a0d002a042a086c009002a05b40864211868e084210dc281006900a617580288423076419b420986d62b0a0fec995001629220fdc991001629120fbc1930409077e0c1808d0575076e48080071429075e0a483228393002c4ba41c7931a002c52041bd972a23ca0ddc00d149106de0ea80a283230644003800b1161069616783a08323256400288d28297052c4a5416d8132158a0b5c16b087a22f20b5c009000e26aa0b4cb93114e002c463415d800a001c4af402d82ba001c472802d11c505764ff89fd076a28020a7c14f116a002c46a414f800a001c4ae414b800a23120a0c009001a235a09ec12f02da04c2054c933000e297a040c23f01020cac054413b873614ba09cc327065901ae1e3806a81cf0dec073413783e209540cd412385fa0c32084c1c5149d01ce5a488c880af015c0394101872e010a06ccb49119d034e005897e81a30c540d140c785ba00da041c2f90105031617f818f04f902ee16483a6809f139420f84a709410136027804d088502de17f830c815f0b2427c404581a20c2a013c027016e02b4057804501b200d2057c045015e02dc013803506ea29a40568b85138101160578027008a03bc01a8259002a034a022c02700fe01140fe40b7815e02dc0138035018e02ec06280d9801a26a405889f6818f02bc05b8027006a031c00a80c501a7034c00488ed11c201c447340c7804e02dc0578035018a0dd44e0852f14e5031607780bb001a042450240bb817629da057c0af004d02de01380c5020202dc03f8035018e02c406c40c5818a009a080c0b7004e01fc01a8101057e02ec006810993f606f45034101804e006403f8003065e07f400681c8816f02dc01340bb94d202ec53640ef8042022c0ca8015028e0a2414881af04a209040bb40d9801222ea069c00d135103461ab8b44818b01fc0fe40bb854229ca022c07f008902de010817280e30bf42a3404380e20cca013c027008501c61a28b57055900b61da88e6804f01c4013802d006a02dc06280d1029a00345008a0713fe04ec22c850503e602ec20f40d1865e00d45348a7906ea29cc2a282e503f613e2062ca91156e2acc05fc2f90a8d02de0168027002a031405f814d016d02fe46c8a7314e2053c19180be818b09145374093800e239a038c093004e00b406280990a420d941a6834b068601c41d140c780122372062c02d069e1482038c3dd0281009e013803500e202240c84071804e00d4016832f00920dd40ae84150916119c25a80c514d229cc17c82b706ae0d641ad8249094605c40c381f30e9e2dac32e821101b2042202ac01b02e5009e016802700aa01c406340c581560b4c0804071804e034c0dd800d13ea075c2908365013201c202ac02d004e00d406280ef01a22abc5478aad1552135455582f905660b1c15582a9068a015416b40d181a207cc04f800d140200245b588c3169226a2077c027018e027c1a7826f06160f641de40c58156031410d402794f229b44f8802714ce034c53a822106da11dc1a2852081a70d3c12d82a5036e0ab2068c09f01a612240e680ee816f02fc05b82c7034902de065836902e1024e0638a6c80e30d14068834280ab129c238402786ca009a029c2f904f900b6016804394ca00344f9402d816e010c016803500e2014c1ca8054811300a419c854480ab2dcc02a4071802a0112032c1c7073d014e1778a96808b00240294043805a010c0228065053e07dc09d814d13fa0c3c55a4065805a00241ea805280ab00344fb4053801a230a022c02d0086011402a8aa700a62a2202ac02d008604e2022c0c7013e01c2021c16900ca010c55683531511010e02182dd0125010e04981a301120a7c0fb813b029210cc104813700860114143828f001e0154120813d031a05da032c06502962a22032c123069e0e7c03288db118607dc0b5406580ca07dc0ef80028127076c46d88e90126230a0edc06503ee0a7a0ddc00d140505a601a819102d206ec063809f001209ac15382dd073e068c058834516920b5c4d489cb094e076c23a42a791d2230c47281db09aa0e2423b426b952627dc46e8a9509aa076c26f839e837705a401a81bb04d62a3c00488e1016227240ef8b4884d7027c1a7826f06160e7c1ec83570746137415382c700120ad446e4169832205a403d84570156002447288e909aa10fc174841c82d302ac1c7821a805b00d453c802d04b205a45344259802a07f20aeca7507a627c203dc55b16da0c84224402d94da00b403d8a6703ee05745368139813201c203dca6f14f2))) (q (q (ReplayFast.packedGroup 6 0x26e04e80348123001c48680891229023e0918956810f00144644063969226ca030c1cd02a101460288063012e04ac0f28491039e08ec11a8087043e12ec030826c80c7014404781e504320594098818100c6021c061823b039604fa047c05103ca04cc03fc131025e04f4114806280a30f54028406f81de002c0848a3c80ab0cac0c1824b0a6e06741018107036a021c11d8313032e09c4082809103a2100c281405180aa0144099806f03060674125853706560834101823705320584083809104760374189406f80a201bc04d8131021e078c05a808f019a01fc08088cb12420914491409b80a201bc0878181016a023c04d80cd800e00140fe895081370144037810f030202d4047807f0202232c00588aa80ff00d447688e50052228a02ac051040201fc06682370472014402a8b29165e260404d8b5f02f20a74038831c80ff04cc03f820d049501fe028807f0441026e5948b2f166226041158b32811f08fc04d407f80a204cc047812d092606b418e81cd123a22b4492892b00fe238204dc09b01e1023e028808e8403014410980cd046e080411cc24b033a060c0f18299040608ec0838313032e0a4a11bc40905b209ca100c0510401084e0288213049608860478130842701440998201041b078c0ce8183092606d410181068403073448e88ad124e010c492408f82f2073404741e1919200144a740c388020e14061856082cb078429c40cd83c20594097405580aa0b4c1d2841d04e60334298838283fb04044a4417f8182254209bc00b026d048e005800511a1043e5da839c81830014465406f819a01bc15640b58a82150c15640518182043c091823f00a202d42af820d03e6021c0bf84ad063907ee4c6854b132905760fd815d000e152c4ab41fb915e152c45b412383c608da08bc00b000e22a2087c10f01b6074c15180c102da048c0b6809f01ea0d1408b8200824728dc0058984822f002c23b898709aa260a087c11701b6074c15180c103f6027c07a8345006a043c09141fb9406002c4b54123957e152c55c4117854603040fe8213013e07ec08b895b00fe296a08bc00b022e250c003812283fb036c0e980c1044207f411c895f14ba0bac2058a608473027c0fe800b040a2d2405889468443027c07a83450a9608840e3809f01ea0d142a580df14b1088604f80f5068a002c110854b1319088604f80f5068a002c2a58221169202c449f423180162642110c00b000e152c457421394c6002c4d3420f8016001c45942058016057445b412b82fe058409540c18182080e11f832b0a6e02d4189814704e2021a060c09f01b6078c0f080c1030606740018b8d005e06d404381050476065c18940c1877e03020afc08701d6057a100ca37075a11da069c0d3145907fe05b893883e3027409241eb918600c445c41cd800e00144a9417382e60b7a0e0c969006225020ddc967006224fa0dbc06b109106be4a282ef127505ce1fc837f07460cf20a8c8ad001623320a3c17f174e04b2094c17f010d048e5a488b28237005448540d781d604b2050c913016e2442047c925115a24a4495822b123902060ce818302c203da03fc2eb02f501c60c68b7a80a3026c0404019958a004e00c8012809308e4047401380e201140388049002600340e289ba8093004c00689b28083080420d401380e202c40508041001a0cbc00981f9000501060508071001a01040588a3c808302c4006807f055e01440098041000629245218a3f148207ac17f845901ae0e64024874c822f0bec08d8bc905cd043e5a28bc916a102862aa80710282003400488c3022a037c46940718096043c050810f00e2045c0948123002600345e28027027628d2038c147021e00345178a2d00e228d20a3c10f0245045e1fa810f801200540878116826f001c45540ef931207144cc40e9800e2462045c91d000e28f2021c2f9053500860a481448033117404b8019002a008200cc019008605cc0458137161d022e0218173045e0ea40ee404380320d8400e40198086117400c82c10406065404580ef028e06d40d784eb01d205da021c45d012e010c0a88b0d01122c4a0a8c04b08ba010c091816f001a08bc0568150808705cc0db835f0376010c0568185163d06ee5938083164106de0b981bb0732010c0b981bb009606dc5218263015a291a0ddc173009606ec1cb800d16a229820b9c45d02df02540134151857228e451a83990a3504de59180df1629007600e8ace8247003451d4113800e24aa059c22f038202cc268410d881212dc16d82ca81e707a424340c186520dc2036c09904b5012e02580a5008a012c0b6815080970304036837502160114021804a818301b40228ad114d22b3c1cc8043159901b6140806c804300840b9810c80db0114141815080972b34505801507010116022812300d901160b7801d01e6027c022812300960304013811307360f54297816a82270f5412a40f3848205ba060c23f0182157c09b404b813e012c0ff8489016a073408980f3077207c20b7c01d01322dc422d81c5003a2b74564816f004e08bc04c812504b105be50580070441056e15583250775050e178815a80b7005c0ca805b0285048e1c8801c807b0fe41f083e70079007600e8ad915c205bc09141a186ba0a32091c01d169601b64e980b115b10076036801d012e2b2c56480830341) (ReplayFast.packedGroup 6 0x28bc4a7810113ee001414088c8808300e400780670082013c17584af05c6040417c806c809f0104175840b149d01064aa8953009e039a01cc00f008200e4028800f00ba287201cc051001e28a401c804180a205b45108089145500e60208051001e00cc50e824b144e28ac0f4806b144600e427c8a2105c20b244d78077118d0176019805d00a20bbc510405d86aa289a020c00f00a22534512804102da28840148a2a8083003c0288a27144a2534175840b1439003e02e8071001e010400a813680bb0104028800f000e046a020c00f079201040078015006604cc141805680b3032c1b48171094a0b140c380c88083003c00a8041026600cc02c805c80df08bc5bc405d897a053a02cc0cb06d20bdc0b8807f08fa09ea02bc183049606740f48493036a041a020c00f02da00540288090801f010402c806f0066003c0a18057000e245a02cc06f00e201bc019819d0292003c0c186ed00a201d4020805d050a123c58f8b1b00b22c5428589e50222037400b844b00f101d60378033001e01ae02e84b5051201d4125806b062501d6138810280d703ec128400f808201bc007805100e22c32007c00f00e201ba01cc39108360d3c03580f3030600e40ce400f808201bc0288b1900a22c5c58d8033016e02ec4f2890b001e065c07780eb044a057a02ec48f01d6035c098816100f9015e376816709660e7c16e81b30199003e007808d00ae01d2020c06f00e2010201cc125069e02741558039020d01660ce841b069e0164035854905550166092841b069e0c2404e82f102e60aaa020c06f006601440208059049606740f4814900ee017202cc0510082016202ecb110a16278a020c06f006601440c1824b0a6e07a402e815f00ee154402086ed00a202c44f389e913d627b40418bb101a62712020c041006501de10c8537030603dc0ef405d806601bc02e807b00a201dc003891511820b844864077849607a429b8081000e244c46d808312190176028805d000e243c05088c080bb01bc019824b026606742498147036a2e340f48183020e039402e80e3035a01ec0288077063e0c141fc820705560d1400389150a8a2432069c18d035501ee0198051000e0d54489401183461bb40b382dd00221012037c07b00de071a03dc07b00de0dda053c06b090d01ee03d806f0016029a03dc06f06ee00cc005807a81a300cc20d834f02b60c1a03dc99706aa268a037c07b00de034a03dc07b00de002c080810912c5033623e843480f700cc037800b07862602037c07b00ce01bc005803313120bbc4c98037131e262c05b8939006200d44ca80c78732063a037c00b00ce01ec019806f019a0bbc05a80c7050203444b640b5816a00de019848f006e12d416c823d036e07a4156833101da0d5c179824903e613cc094827e819b00cc042806080df0334073806f009e267c041828112c9013e08084b1016207cc0e08b4505f211641ab8bb1089e04d402740ef82c6079a073c0e705de0404058896d006206ba073c4bd133903360038061011222da05ac06105de053a042c219010901ee005806700f502160b384b303460e7c16e847d027210d203dc05112ea25dc044897c80cf0f0c019c0f10065010e0c1819d034a04c40be829700f6124a019c085006600540bf80850066010c00a801f0006040413080950199010e019816d01dd00ce07880850066296c0198085146e010c52880671489010e0428a45010a02c41c889bc806700cc0218085016a28b40428101050227da05ac0330086021405a8a41010a014450f8a4901fe086a05ac08500ce0404058819f01f1019e04281010162019c175840b00db06245a589ba80cf069c05a4033810a00cc4a78085145a28cc0428a2f00a228745af838b00da12f451c4033808602140338a41010a01440198a3f148602dc0fc806280cf019c0738085016207b407ccb4b1371039e04280b101f20bac5af840b071612f452f806d149d019e042805101cd010e042804303c202140bf808500ce02244af4067820202c400281ea80870214047808503c2021402189511196290c0fc8b4b00ce26ca021c0850162010c00280f9926a070c5a540439142010c46940e7943e28740e28a26816b2d2c49a407b82da02d403d40c3868a152a052c24b0a6e09a2042c0f1010a08c40528085001601440e481d913120d1c0fd4085810a030c0058985002a083a061c085014a002c4cd80b10202250c018896a810b039c05280c30016001c07c80851306005445740f9930203be00a806081cf01440618169001600544b940c381860294005800701de0214053c0b1020206ea042c3470a8a07641e9830f16b6040423a838d03ea11dc26c82330a9e186c04280e701f2029a077c00b01dd030e052805102d2002c4bb810105022582052c0f100a202940b6800b01a604dc0e380331316263c04c8b4b03fd029607880a480671bb40b384b305ba060401983aa814b0294005816d130a02c41c88942814b030c08281d9014a001c00588a301460812038c18300e20af2082c13300a20274001806902090426140811680d3060c1258537037205dc0f783e500d20122082c1050502083a082c0c303b2027400580f5068a0a040ae40c3818603c60c18051033a06e40a4824d0625030e061805102da0c02061c0510392014400581c512f502d608682d304e5)) (q (ReplayFast.packedGroup 6 0x3c0258009029a0064469850b0007000c00b816a800b007400a8005003e000a002ca1315e208745098005002604c40f481d30a7a008c573803315de284c00581bf12de08b4189818d01ba0124003828b11fe00445764013806200bc5758033002615141a38a12805f00cc0b68015078600d44b7802f00b100d600a816d00b90006000803c805b000401c402b800200da014c001169d009600080d880470004012402180022d2200ec0010a7d004e0098015806602c400a80488027004c57a401980022dc200ac0011695004e50d80010aea013a001c00300030054009809900420004007801c800300840098001012a026404b820b0032002c00389711206077c02a8183049614dc02881b9033607ba010c013012a026409380270232005400680130132089c52980df149d005600a8013001e042a00ac0990026000400a8903000e082a009c0130792000404a80970042005401180290095008e02b8042804300840098001002a008a010c013002a003c01081150379008604a8101001e009a009c013000200cc08080208027004c0078045005300840808029004200345248153018e2912014c097017a0034044825c80430084007816e80430004019809500bd004e0008095002629ec15c800f0445004e0098101159a0c0c51681d501462cb2009c001001e040401940058306019a000c0990026000408f809702b200a4010802b00b601b40168047006a01a401d803f000a268409d898a807f000408f82b10276247a01dc9b713de27a4026893c806b01b404c801302b20642016c06d0132004c0ac80350076023c01f802d00c100fe4d28005126100ee04b8911000a25e201ac9a3000a24ba016c22f073200b4117813b16f22632016cb79127d008601080990026056401680e9044d00b601080990052004c016839902020ccc1818a2d068e08bc5958b7900d625fa016c0990026056448d8007147500a60108095012e00ec016821505722a140148a9504860bb2014c0950132004c0168021042a00ec035896305da00a401a402d812a02640098001023e00ac01f82c702b20524016406d8132004c0ac809700d6029202dc099002605640ca81dd033202e40aa805b0496093c189403b8132004c0ac80210002047c04a8a93155223940d481b113fe00ec13b8211157601ac002896680c304844cb404781320182010c099002601bc02380210202294c0ac8112804302640098001023e2cdc59a8159167a2ce4491845905920bbc21080211681011e04c801302b20264023808b008e01bc04c8013012e01b458d8a4304ca002c59d806b131d01b603781850132004c000811f00de011c1cc82af06660d1415682ab058e0c9415982df05fe10040368347148e02b44d9406d8a1a0d5c1cc80990026025c17a806b167e02cc58e404780de037c036804701321252023c06d00de011c0d080a8808f0264009831b008e0514056819302ae03f40c8406f8132004c04a803502b2025404c801300e201bc04488e080df02640098001023e01bc003818a80df02bc03740718002047c55b8159157e02bc476406f812a024c0c4406d81320564009406b83ee01aa034c03f03ae00aa02fc089150500be0178ac1013e2dc41b14059852a060c02c81310a6e2bd40f7805f04ae147202cc0691789008e011805880bf05ec53d40558066285c02a8aeb01aa091a02ac05500be12bc024405f960a14dc02f83e5010201dc58180af1205017e04684c080ab099c172803280a30ba415681830496017c0f48328806300c40288af2806300c402480b1006500c60188a81006601445798b0905f200cc28a8b0a80a300544828007143100be06d81e3013e060c101819d00aa000c0178106806701440198af680a301b40288afe80db28540368ae903b20f4c1a38477037e131c580405183b62dc41b58ac300662bdc0288b0115d2031c13a403380662bea036c3d503b5014657d81e509662be409881790ab205241298afc80672c04028809f041200940198afe80a308245748b01142a01440368aff0a962d6c1a2822f013603d2036cae9142a01445808125013a028c01a405183a6076457f834f014e106a019c0db006603d2024c049135a0054036404980de275c4ee89d90092276c4ef80af0106014445f406f88da278402489db00ca2762028c2811385012603789c300a201c4024807300960a041a440738a6e092c10181ee80a301444d6407180de07c44e1406f93c227640b689d707362d444ef406d800e22fa028c00b126d008e011805080d70c4410b80d680cf002c4b7406381560504020405d8016284a02cc8a500162312028c0070295013e0038906809b0e640374041801e012a01cc073136100de03188ca8067074c061400f801e0f24020400f80a2003c01c8a1f145a010401983c3147a0bbc01b8a4680830104007803900a201c450f4041801e00e44a88041002a0302020c00f007228fc5168051001e00e450f89511482290c05d88cb01a20a0451e8035149208bc1cc804d01c100e602080710071010602080150072003c1e4808f009e05b400280610052235a027c9551142113425e81f300b22572020c00f006601044ab8a33009e293452c808313fe0a04091404f86aa2962020c00f00660104027894f010a021a027c04100ce00e4019808501690106033800f0082) (q (ReplayFast.packedGroup 3 0x3c025800b000e292c00280c5136a008408e400b800a000c003800f0096002c5258a2f001202ac466400b800a003c0258001000e0e54297800b002201941fa4011800a003c0258001019e0b4c0ba801b001222e2005c3950a5e28c401489b68003001c0028a570002018c51d4001800a003c530800714ae000c52982af00a602c4080818d137e009c18c833b002e0084000836e80070014007804b00060d04001816d146a001c52a81a300420ba44dd84af1485000e0028007001e012c004800b000600944db400382da0024016800303460ba4205802a800700140078002801700240b6801907ea02c44654007800a) (ReplayFast.packedGroup 1 0x80410009000600680050002003c02580090032232a000c00b000a003c0258341000e002c52a8003149e0194000400b8016000405f8003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19142 : (runProg 6 (evenMask 217) (s19142,get4 s19142 0) p19142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h69 h74 h75 h85 h98 h114 h117 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s19142 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6220 u74 74) u119 119),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1401,(R (R Z7198 u74 74) u119 119),Z1401,Z1401⟩,(R u112 Z2477 112),Z5127⟩,⟨⟨Z357,Z6664,Z357,Z357⟩,⟨(R u32 Z1633 32),Z7420,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R (R Z2993 u114 114) u121 121),Z5389⟩,⟨⟨(R Z723 u74 74),(R Z6810 u101 101),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z2010,(R (R Z7611 u101 101) u125 125),Z2010,Z2010⟩,(R u48 (R u32 Z3284 32) 48),Z5712⟩,⟨⟨(R u85 Z1126 85),Z7002,(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u112 Z2274 112),Z3831,Z5871⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6358,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1450 96),(R Z7241 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z5183⟩,⟨⟨Z471,(R Z6714 u74 74),Z471,Z471⟩,⟨(R u96 Z1657 96),(R Z7465 u101 101),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R Z3048 u121 121),Z5479⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6860 u101 101),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u112 Z2061 112),(R (R Z7711 u101 101) u125 125),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3433,Z5749⟩,⟨⟨(R u32 Z1215 32),(R Z7026 u125 125),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R Z2344 u125 125),Z3881,(R Z6012 u118 118)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z6508,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1515 u125 125),(R (R (R Z7267 u74 74) u101 101) u118 118),(R Z1515 u125 125),(R Z1515 u125 125)⟩,(R (R (R Z2756 u50 50) u53 53) u182 182),Z5258⟩,⟨⟨(R u75 Z557 75),Z6737,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R (R Z1814 u97 97) u115 115),Z7492,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,Z3104,Z5565⟩,⟨⟨Z968,(R Z6897 u119 119),Z968,Z968⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z7817 u101 101) u125 125),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3528,Z5816⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z7068,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,(R u112 Z2385 112),Z4900,Z6080⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z6600 u125 125),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1576 32),(R (R (R Z7289 u74 74) u119 119) u125 125),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R (R Z2888 u118 118) u119 119),Z5293⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z6786,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z7548 u119 119),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,(R (R Z3208 u118 118) u125 125),Z5669⟩,⟨⟨Z1028,Z6935,Z1028,Z1028⟩,Z2229,Z3658,Z5852⟩,⟨⟨Z1335,(R Z7106 u125 125),Z1335,Z1335⟩,(R u112 Z2432 112),Z5062,(R Z6156 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z6294,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1408,(R Z7206 u74 74),Z1408,Z1408⟩,(R u112 Z2481 112),Z5143⟩,⟨⟨Z378,(R (R Z6676 u118 118) u119 119),Z378,Z378⟩,⟨(R u96 Z1645 96),Z7437,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z2998 u114 114),Z5404⟩,⟨⟨(R Z746 u11 11),Z6830,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R (R Z2026 u101 101) u119 119),(R Z7627 u119 119),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,(R u112 (R u96 Z3310 96) 112),Z5728⟩,⟨⟨Z1138,(R Z7009 u101 101),Z1138,Z1138⟩,(R u112 Z2287 112),Z3860,(R Z5951 u125 125)⟩⟩,⟨⟨⟨Z159,Z6396,Z159,Z159⟩,⟨(R u96 Z1457 96),(R Z7246 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2673,Z5189⟩,⟨⟨(R u75 Z539 75),Z6722,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z7469 u118 118),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,Z3054,Z5487⟩,⟨⟨Z920,Z6866,Z920,Z920⟩,⟨(R u112 Z2071 112),(R Z7769 u101 101),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3439,Z5776⟩,⟨⟨(R u32 Z1221 32),(R Z7038 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2350 48),Z4751,(R Z6026 u125 125)⟩⟩,⟨⟨⟨Z261,Z6524,Z261,Z261⟩,⟨(R u32 Z1532 32),(R (R (R Z7271 u74 74) u101 101) u125 125),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2796,Z5262⟩,⟨⟨(R u75 Z561 75),(R Z6755 u74 74),(R u75 Z561 75),(R u75 Z561 75)⟩,⟨Z1828,(R Z7514 u101 101),Z1828,Z1828⟩,Z3121,Z5580⟩,⟨⟨Z989,(R Z6902 u74 74),Z989,Z989⟩,(R Z2162 u34 34),Z3566,Z5826⟩,⟨⟨Z1292,Z7075,Z1292,Z1292⟩,(R u112 Z2389 112),Z4916,(R Z6100 u125 125)⟩⟩,⟨⟨⟨Z332,(R (R Z6614 u101 101) u119 119),Z332,Z332⟩,⟨(R u32 Z1582 32),Z7402,(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2958,Z5305⟩,⟨⟨Z656,Z6790,Z656,Z656⟩,⟨Z1924,(R Z7580 u101 101),Z1924,Z1924⟩,Z3228,Z5683⟩,⟨⟨Z1036,(R Z6942 u119 119),Z1036,Z1036⟩,(R u75 Z2235 75),Z3677,Z5856⟩,⟨⟨Z1351,Z7122,Z1351,Z1351⟩,(R u112 Z2437 112),Z5067,(R Z6178 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z6324,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u32 Z1426 32),(R (R Z7214 u74 74) u125 125),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2485 112),Z5147⟩,⟨⟨Z404,(R (R Z6688 u118 118) u125 125),Z404,Z404⟩,⟨(R u96 Z1649 96),Z7455,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3009,Z5409⟩,⟨⟨(R u75 Z767 75),(R Z6834 u118 118),(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u48 Z2038 48),(R Z7701 u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3337,Z5738⟩,⟨⟨(R u85 Z1177 85),(R Z7013 u101 101),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2308,Z3864,Z5960⟩⟩,⟨⟨⟨Z174,Z6428,Z174,Z174⟩,⟨(R Z1488 u21 21),(R Z7259 u74 74),(R Z1488 u21 21),(R Z1488 u21 21)⟩,(R (R Z2677 u114 114) u115 115),Z5203⟩,⟨⟨(R u75 Z545 75),(R Z6727 u119 119),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z7474 u118 118),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,Z3077,Z5508⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z6877 u118 118) u125 125),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7779,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z3460,Z5788⟩,⟨⟨(R u96 Z1241 96),(R Z7044 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2361 48),Z4773,(R Z6036 u74 74)⟩⟩,⟨⟨⟨Z267,(R Z6572 u101 101),Z267,Z267⟩,⟨(R u96 Z1547 96),(R Z7275 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z5266⟩,⟨⟨(R Z590 u11 11),(R (R Z6759 u74 74) u118 118),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u98 Z1846 98),(R Z7538 u125 125),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5597⟩,⟨⟨Z1008,(R (R Z6909 u74 74) u101 101),Z1008,Z1008⟩,(R u98 Z2176 98),Z3614,Z5830⟩,⟨⟨(R (R Z1306 u81 81) u121 121),Z7088,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,(R u48 Z2407 48),Z5001,Z6118⟩⟩,⟨⟨⟨Z346,Z6632,Z346,Z346⟩,⟨(R u96 Z1603 96),(R Z7406 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5353⟩,⟨⟨(R Z669 u69 69),Z6797,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u98 Z1963 98),(R Z7601 u119 119),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3236,Z5696⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),Z6964,(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,(R u48 Z2249 48),Z3760,Z5861⟩,⟨⟨(R Z1359 u74 74),(R Z7188 u74 74),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u48 Z2466 48),Z5071,(R Z6192 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z6336 u119 119),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1440 96),(R Z7224 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2646,Z5163⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R (R Z6700 u119 119) u125 125),(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z1653 96),(R Z7461 u101 101),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z3032,Z5453⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6849,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2047 48),(R (R Z7707 u101 101) u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3394,Z5743⟩,⟨⟨Z1191,(R Z7018 u119 119),Z1191,Z1191⟩,Z2314,Z3877,Z5978⟩⟩,⟨⟨⟨Z186,Z6444,Z186,Z186⟩,⟨(R u85 Z1500 85),(R Z7263 u74 74),(R u85 Z1500 85),(R u85 Z1500 85)⟩,Z2749,Z5242⟩,⟨⟨(R u75 Z550 75),(R Z6731 u74 74),(R u75 Z550 75),(R u75 Z550 75)⟩,⟨Z1796,(R (R Z7479 u118 118) u119 119),Z1796,Z1796⟩,Z3087,Z5558⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z6893 u101 101),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z2113,(R (R (R Z7811 u101 101) u118 118) u125 125),Z2113,Z2113⟩,Z3512,Z5807⟩,⟨⟨(R u96 Z1247 96),(R (R Z7048 u74 74) u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2375 112),Z4854,Z6048⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z6584 u118 118),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1558 96),(R (R (R Z7283 u74 74) u118 118) u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2841,Z5280⟩,⟨⟨Z621,Z6779,Z621,Z621⟩,⟨(R u98 Z1856 98),(R (R Z7542 u101 101) u119 119),(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z3176,Z5652⟩,⟨⟨Z1018,(R (R Z6913 u74 74) u119 119),Z1018,Z1018⟩,Z2191,Z3619,Z5834⟩,⟨⟨Z1317,(R Z7099 u101 101),Z1317,Z1317⟩,(R u112 Z2428 112),Z5056,Z6136⟩⟩,⟨⟨⟨(R Z352 u69 69),Z6648,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1607 96),(R Z7410 u125 125),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2984,Z5368⟩,⟨⟨Z695,(R Z6801 u118 118),Z695,Z695⟩,⟨Z1989,(R Z7606 u101 101),Z1989,Z1989⟩,Z3264,Z5702⟩,⟨⟨Z1095,(R Z6987 u118 118),Z1095,Z1095⟩,(R u48 Z2260 48),Z3827,Z5865⟩,⟨⟨(R Z1385 u11 11),(R (R Z7194 u74 74) u101 101),(R Z1385 u11 11),(R Z1385 u11 11)⟩,(R u112 Z2473 112),Z5087,(R Z6208 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R Z6224 u74 74),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨(R u75 Z1402 75),(R Z7199 u74 74),(R u75 Z1402 75),(R u75 Z1402 75)⟩,(R u112 Z2478 112),Z5137⟩,⟨⟨Z359,Z6668,Z359,Z359⟩,⟨(R u32 Z1642 32),(R Z7422 u125 125),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2994 u114 114) u121 121),Z5391⟩,⟨⟨Z738,Z6811,Z738,Z738⟩,⟨Z2021,Z7612,Z2021,Z2021⟩,(R u112 (R u96 Z3300 96) 112),Z5720⟩,⟨⟨(R u85 Z1127 85),(R Z7004 u118 118),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u112 Z2279 112),Z3832,Z5872⟩⟩,⟨⟨⟨Z141,Z6380,Z141,Z141⟩,⟨(R u96 Z1451 96),(R Z7242 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z5184⟩,⟨⟨Z472,Z6716,Z472,Z472⟩,⟨(R u96 Z1658 96),(R Z7466 u101 101),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z3049 u115 115) u121 121),Z5480⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6862 u101 101) u125 125),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u112 Z2065 112),(R Z7714 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3434,Z5752⟩,⟨⟨(R u32 Z1216 32),(R (R Z7027 u118 118) u119 119),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R (R Z2345 u101 101) u125 125),Z3882,(R Z6014 u119 119)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z6512,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u32 Z1522 32),(R (R (R Z7268 u74 74) u101 101) u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z5259⟩,⟨⟨(R u75 Z558 75),(R Z6749 u74 74),(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z7493 u101 101),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,Z3108,Z5572⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z6898,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,(R (R Z2135 u97 97) u121 121),Z3531,Z5823⟩,⟨⟨Z1281,Z7069,Z1281,Z1281⟩,(R u112 Z2386 112),Z4903,(R Z6084 u118 118)⟩⟩,⟨⟨⟨Z300,(R Z6604 u101 101),Z300,Z300⟩,⟨(R u32 Z1578 32),(R (R Z7291 u74 74) u125 125),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R (R Z2890 u118 118) u119 119),Z5298⟩,⟨⟨Z647,Z6787,Z647,Z647⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7551 u125 125),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R Z3210 u118 118),Z5671⟩,⟨⟨Z1029,Z6937,Z1029,Z1029⟩,(R u75 Z2230 75),Z3660,Z5853⟩,⟨⟨Z1338,Z7119,Z1338,Z1338⟩,(R u112 Z2433 112),Z5063,Z6164⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z6300,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u32 Z1419 32),(R (R Z7207 u74 74) u101 101),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2482 112),Z5144⟩,⟨⟨Z379,(R Z6680 u118 118),Z379,Z379⟩,⟨(R u96 Z1646 96),(R Z7439 u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2999,Z5405⟩,⟨⟨(R Z747 u11 11),(R Z6831 u101 101),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R Z2027 u101 101) u119 119),(R Z7631 u125 125),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,Z3331,Z5730⟩,⟨⟨(R Z1147 u118 118),(R Z7010 u101 101),(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z2295,Z3861,Z5954⟩⟩,⟨⟨⟨Z160,Z6416,Z160,Z160⟩,⟨(R u96 Z1458 96),(R (R Z7247 u74 74) u125 125),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2674,Z5191⟩,⟨⟨(R u75 Z541 75),(R Z6723 u101 101),(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z7470 u119 119),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,Z3073,Z5494⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z6868 u125 125),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u112 Z2073 112),(R Z7773 u101 101),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3452,Z5779⟩,⟨⟨(R u96 Z1229 96),(R Z7039 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2351 48),Z4757,(R Z6028 u125 125)⟩⟩,⟨⟨⟨Z262,Z6528,Z262,Z262⟩,⟨(R u32 Z1534 32),(R Z7272 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2797,Z5263⟩,⟨⟨(R u75 Z563 75),(R (R Z6756 u74 74) u101 101),(R u75 Z563 75),(R u75 Z563 75)⟩,⟨Z1843,Z7515,Z1843,Z1843⟩,(R (R (R Z3126 u53 53) u57 57) u189 189),Z5583⟩,⟨⟨Z992,(R Z6904 u74 74),Z992,Z992⟩,(R u98 Z2164 98),Z3572,Z5827⟩,⟨⟨(R (R Z1302 u81 81) u121 121),Z7079,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,(R u48 Z2402 48),Z4920,(R Z6102 u74 74)⟩⟩,⟨⟨⟨Z333,(R (R Z6616 u101 101) u119 119),Z333,Z333⟩,⟨(R u96 Z1599 96),(R Z7403 u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2959,Z5306⟩,⟨⟨(R Z665 u69 69),Z6791,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1934,Z7598,Z1934,Z1934⟩,Z3233,Z5684⟩,⟨⟨Z1037,Z6943,Z1037,Z1037⟩,Z2236,Z3708,Z5857⟩,⟨⟨(R Z1354 u74 74),(R Z7123 u118 118),(R Z1354 u74 74),(R Z1354 u74 74)⟩,(R u48 Z2456 48),Z5068,(R Z6180 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z6328,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 Z1430 32),(R Z7218 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2487 112),Z5152⟩,⟨⟨Z405,(R Z6692 u119 119),Z405,Z405⟩,⟨(R u96 Z1650 96),(R Z7456 u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z3018,Z5414⟩,⟨⟨Z774,(R Z6835 u119 119),Z774,Z774⟩,⟨(R u48 Z2039 48),(R Z7704 u125 125),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3339,Z5740⟩,⟨⟨(R u85 Z1185 85),(R Z7014 u101 101),(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2310,Z3873,(R Z5962 u74 74)⟩⟩,⟨⟨⟨Z177,(R Z6432 u118 118),Z177,Z177⟩,⟨(R Z1490 u21 21),(R (R Z7260 u74 74) u118 118),(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R (R Z2678 u114 114) u115 115),Z5211⟩,⟨⟨(R u75 Z546 75),Z6728,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z7475 u119 119),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,Z3078,Z5526⟩,⟨⟨Z936,(R Z6879 u119 119),Z936,Z936⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7781 u125 125),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z3462,Z5791⟩,⟨⟨(R u96 Z1242 96),(R (R Z7045 u74 74) u101 101),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2362 48),Z4779,Z6042⟩⟩,⟨⟨⟨Z287,Z6576,Z287,Z287⟩,⟨(R u96 Z1549 96),(R (R Z7277 u74 74) u125 125),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5267⟩,⟨⟨Z591,(R (R Z6760 u74 74) u119 119),Z591,Z591⟩,⟨(R u98 Z1847 98),(R Z7539 u101 101),(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z3158,Z5603⟩,⟨⟨Z1015,(R Z6910 u74 74),Z1015,Z1015⟩,(R u98 Z2179 98),Z3615,Z5831⟩,⟨⟨Z1307,(R Z7091 u119 119),Z1307,Z1307⟩,(R u48 Z2408 48),Z5007,Z6120⟩⟩,⟨⟨⟨(R Z347 u69 69),(R Z6636 u118 118),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1604 96),(R Z7407 u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z5359⟩,⟨⟨(R Z670 u69 69),(R Z6798 u101 101),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u98 Z1968 98),Z7602,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z3256,Z5699⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),Z6983,(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,(R u48 Z2254 48),Z3762,Z5862⟩,⟨⟨Z1360,(R Z7189 u74 74),Z1360,Z1360⟩,(R u48 Z2467 48),Z5072,(R Z6198 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z6344,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1444 96),(R (R Z7226 u74 74) u125 125),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2647,Z5164⟩,⟨⟨(R u65 Z449 65),(R Z6708 u125 125),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1654 96),(R Z7462 u101 101),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z3035,Z5455⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6855 u125 125),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2048 48),(R (R Z7708 u101 101) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3395,Z5744⟩,⟨⟨(R Z1199 u119 119),Z7019,(R Z1199 u119 119),(R Z1199 u119 119)⟩,Z2315,Z3878,Z5994⟩⟩,⟨⟨⟨Z187,(R Z6448 u125 125),Z187,Z187⟩,⟨(R u85 Z1503 85),(R (R Z7264 u74 74) u125 125),(R u85 Z1503 85),(R u85 Z1503 85)⟩,Z2750,Z5247⟩,⟨⟨(R u75 Z551 75),Z6733,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨Z1798,(R Z7480 u118 118),Z1798,Z1798⟩,Z3093,Z5560⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z6894,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z2116,(R (R Z7812 u101 101) u119 119),Z2116,Z2116⟩,Z3514,Z5809⟩,⟨⟨Z1254,(R (R Z7049 u74 74) u119 119),Z1254,Z1254⟩,(R u112 Z2376 112),Z4871,Z6058⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6586 u119 119),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1560 96),(R (R Z7284 u74 74) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2865,Z5284⟩,⟨⟨Z622,Z6782,Z622,Z622⟩,⟨(R u98 Z1858 98),(R Z7543 u101 101),(R u98 Z1858 98),(R u98 Z1858 98)⟩,Z3181,Z5658⟩,⟨⟨Z1019,(R Z6914 u74 74),Z1019,Z1019⟩,Z2200,Z3620,Z5836⟩,⟨⟨Z1327,Z7100,Z1327,Z1327⟩,(R u112 Z2429 112),Z5058,(R Z6140 u101 101)⟩⟩,⟨⟨⟨Z353,(R Z6652 u125 125),Z353,Z353⟩,⟨(R u96 Z1608 96),Z7414,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2985,Z5376⟩,⟨⟨Z697,(R Z6802 u119 119),Z697,Z697⟩,⟨Z1990,(R (R Z7607 u101 101) u118 118),Z1990,Z1990⟩,(R u48 (R u32 Z3274 32) 48),Z5704⟩,⟨⟨(R Z1116 u21 21),(R Z6988 u119 119),(R Z1116 u21 21),(R Z1116 u21 21)⟩,(R u48 Z2261 48),Z3828,Z5867⟩,⟨⟨(R u75 Z1394 75),(R Z7195 u74 74),(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u112 Z2474 112),Z5097,(R Z6212 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R Z6228 u74 74),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u75 Z1403 75),(R Z7200 u74 74),(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u112 Z2479 112),Z5138⟩,⟨⟨Z374,(R Z6670 u125 125),Z374,Z374⟩,⟨(R u96 Z1643 96),Z7435,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z2996 u114 114) u121 121),Z5392⟩,⟨⟨Z739,Z6815,Z739,Z739⟩,⟨(R (R Z2024 u101 101) u119 119),(R Z7614 u119 119),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,(R u112 (R u96 Z3306 96) 112),Z5726⟩,⟨⟨(R u85 Z1129 85),Z7006,(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u112 Z2280 112),Z3858,Z5930⟩⟩,⟨⟨⟨(R u2 Z152 2),(R Z6384 u118 118),(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u96 Z1452 96),(R (R Z7243 u74 74) u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2671,Z5185⟩,⟨⟨Z475,Z6718,Z475,Z475⟩,⟨(R u98 Z1749 98),(R (R Z7467 u101 101) u125 125),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R (R Z3051 u115 115) u121 121),Z5482⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6864 u118 118),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u112 Z2067 112),(R Z7717 u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3436,Z5760⟩,⟨⟨(R u32 Z1218 32),(R (R Z7030 u118 118) u125 125),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R (R Z2346 u101 101) u125 125),Z3885,(R Z6016 u119 119)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z6516 u118 118),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1523 32),(R (R Z7269 u74 74) u101 101),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z5260⟩,⟨⟨(R u75 Z559 75),(R Z6751 u74 74),(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R (R Z1817 u97 97) u115 115),Z7494,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,Z3109,Z5574⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z6899,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,Z2136,Z3533,Z5824⟩,⟨⟨Z1283,Z7071,Z1283,Z1283⟩,(R u112 Z2387 112),Z4904,(R Z6088 u119 119)⟩⟩,⟨⟨⟨Z310,(R Z6608 u101 101),Z310,Z310⟩,⟨(R u32 Z1579 32),Z7398,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R Z2892 u118 118),Z5303⟩,⟨⟨Z650,(R Z6788 u118 118),Z650,Z650⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z7556 u125 125),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z3211,Z5679⟩,⟨⟨Z1030,Z6940,Z1030,Z1030⟩,(R u75 Z2231 75),Z3672,Z5854⟩,⟨⟨Z1342,(R Z7120 u101 101),Z1342,Z1342⟩,(R u112 Z2435 112),Z5064,(R Z6168 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R Z6318 u101 101),(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u32 Z1420 32),(R Z7208 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2483 112),Z5145⟩,⟨⟨Z380,(R Z6684 u118 118),Z380,Z380⟩,⟨(R u96 Z1647 96),(R Z7453 u101 101),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z3005,Z5407⟩,⟨⟨(R Z749 u11 11),Z6832,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R Z2028 u119 119),(R Z7697 u101 101),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3333,Z5731⟩,⟨⟨Z1148,(R (R Z7011 u101 101) u118 118),Z1148,Z1148⟩,Z2300,Z3862,Z5956⟩⟩,⟨⟨⟨Z161,(R Z6420 u101 101),Z161,Z161⟩,⟨Z1466,(R (R Z7257 u74 74) u101 101),Z1466,Z1466⟩,(R (R Z2675 u114 114) u115 115),Z5192⟩,⟨⟨(R u75 Z542 75),Z6724,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z7471,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,Z3074,Z5501⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6873 u125 125),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u112 Z2074 112),(R (R Z7775 u101 101) u125 125),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3454,Z5785⟩,⟨⟨(R u96 Z1232 96),(R Z7040 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2352 48),Z4763,Z6032⟩⟩,⟨⟨⟨(R u2 Z264 2),(R Z6532 u125 125),(R u2 Z264 2),(R u2 Z264 2)⟩,⟨(R u32 Z1535 32),(R (R Z7273 u74 74) u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2807,Z5264⟩,⟨⟨(R u75 Z564 75),(R Z6757 u74 74),(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R Z1844 u34 34),(R Z7531 u101 101),(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R (R (R Z3127 u53 53) u57 57) u189 189),Z5585⟩,⟨⟨Z993,(R Z6906 u74 74),Z993,Z993⟩,(R u98 Z2167 98),Z3589,Z5828⟩,⟨⟨(R (R Z1304 u81 81) u121 121),Z7082,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,(R u48 Z2404 48),Z4926,(R Z6104 u74 74)⟩⟩,⟨⟨⟨Z334,(R Z6624 u101 101),Z334,Z334⟩,⟨(R u96 Z1601 96),Z7404,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2962,Z5309⟩,⟨⟨(R Z666 u69 69),(R Z6792 u125 125),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1946 u34 34),Z7599,(R Z1946 u34 34),(R Z1946 u34 34)⟩,Z3234,Z5686⟩,⟨⟨Z1040,Z6944,Z1040,Z1040⟩,(R u48 Z2243 48),Z3758,Z5859⟩,⟨⟨Z1355,(R Z7124 u119 119),Z1355,Z1355⟩,(R u48 Z2457 48),Z5069,(R Z6182 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z6330 u118 118),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 Z1431 32),(R (R Z7219 u74 74) u101 101),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2628,Z5157⟩,⟨⟨(R u75 (R u65 Z443 65) 75),(R Z6696 u119 119),(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u96 Z1651 96),Z7458,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5416⟩,⟨⟨Z777,(R Z6838 u125 125),Z777,Z777⟩,⟨(R u48 Z2044 48),(R Z7705 u101 101),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3341,Z5741⟩,⟨⟨(R u85 Z1186 85),(R (R Z7015 u101 101) u125 125),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2312,Z3874,(R Z5964 u74 74)⟩⟩,⟨⟨⟨Z184,(R Z6436 u119 119),Z184,Z184⟩,⟨(R u85 Z1497 85),(R (R Z7261 u74 74) u119 119),(R u85 Z1497 85),(R u85 Z1497 85)⟩,(R Z2680 u114 114),Z5217⟩,⟨⟨(R u75 Z547 75),Z6729,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z7476,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,Z3080,Z5529⟩,⟨⟨Z941,(R Z6884 u74 74),Z941,Z941⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z7802 u101 101) u125 125),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3467,Z5795⟩,⟨⟨(R u96 Z1244 96),(R Z7046 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2363 48),Z4848,Z6044⟩⟩,⟨⟨⟨Z289,Z6580,Z289,Z289⟩,⟨(R u96 Z1556 96),(R (R Z7279 u74 74) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5272⟩,⟨⟨(R Z617 u74 74),(R Z6762 u74 74),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u98 Z1848 98),(R Z7540 u101 101),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z3163,Z5624⟩,⟨⟨Z1016,(R Z6911 u74 74),Z1016,Z1016⟩,(R Z2185 u74 74),Z3616,Z5832⟩,⟨⟨Z1315,(R Z7094 u125 125),Z1315,Z1315⟩,(R u48 Z2410 48),Z5028,Z6128⟩⟩,⟨⟨⟨(R Z349 u69 69),(R Z6640 u119 119),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1605 96),Z7408,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5360⟩,⟨⟨Z671,Z6799,Z671,Z671⟩,⟨(R (R Z1974 u101 101) u118 118),(R Z7604 u125 125),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,(R Z3260 u125 125),Z5700⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),(R Z6984 u101 101),(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,(R u48 Z2255 48),Z3763,Z5863⟩,⟨⟨Z1371,(R Z7191 u74 74),Z1371,Z1371⟩,(R u48 Z2471 48),Z5077,(R Z6200 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R Z6346 u125 125),(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u96 Z1445 96),(R Z7239 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2648,Z5171⟩,⟨⟨(R u65 Z450 65),(R Z6710 u125 125),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1655 96),(R (R Z7463 u101 101) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z3046 u115 115) u121 121),Z5459⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6856 u101 101),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2050 48),(R Z7709 u101 101),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3397,Z5745⟩,⟨⟨(R u32 Z1203 32),Z7020,(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R (R Z2342 u101 101) u125 125),Z3879,Z5996⟩⟩,⟨⟨⟨(R Z188 u66 66),Z6500,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u85 Z1506 85),(R (R Z7265 u74 74) u101 101),(R u85 Z1506 85),(R u85 Z1506 85)⟩,Z2754,Z5253⟩,⟨⟨(R u75 Z554 75),Z6734,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7481 u118 118),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z3101,Z5561⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z6895,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R (R Z7814 u101 101) u119 119) u125 125),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3515,Z5813⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z7050 u74 74),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,(R u112 Z2377 112),Z4874,Z6060⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z6588 u119 119),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1573 32),(R (R (R Z7286 u74 74) u118 118) u125 125),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2866,Z5287⟩,⟨⟨Z628,Z6784,Z628,Z628⟩,⟨(R u98 Z1860 98),(R (R Z7545 u101 101) u125 125),(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z3182,Z5661⟩,⟨⟨Z1025,(R Z6915 u74 74),Z1025,Z1025⟩,Z2203,Z3654,Z5837⟩,⟨⟨Z1330,Z7101,Z1330,Z1330⟩,(R u112 Z2430 112),Z5060,Z6148⟩⟩,⟨⟨⟨Z354,(R Z6656 u118 118),Z354,Z354⟩,⟨(R u32 Z1628 32),(R Z7415 u101 101),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2988,Z5377⟩,⟨⟨(R Z720 u74 74),(R Z6805 u125 125),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1993,(R (R Z7608 u101 101) u119 119),Z1993,Z1993⟩,(R u48 (R u32 Z3280 32) 48),Z5706⟩,⟨⟨Z1121,(R Z6991 u125 125),Z1121,Z1121⟩,(R u112 Z2269 112),Z3829,Z5868⟩,⟨⟨Z1399,(R Z7196 u74 74),Z1399,Z1399⟩,(R u112 Z2475 112),Z5122,(R (R Z6216 u74 74) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),(R (R Z6232 u74 74) u125 125),(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u75 Z1406 75),(R (R Z7201 u74 74) u125 125),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u112 Z2480 112),Z5139⟩,⟨⟨Z377,(R Z6672 u125 125),Z377,Z377⟩,⟨(R u96 Z1644 96),(R Z7436 u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z2997 u114 114) u121 121),Z5396⟩,⟨⟨Z740,(R Z6817 u125 125),Z740,Z740⟩,⟨(R Z2025 u101 101),(R Z7617 u125 125),(R Z2025 u101 101),(R Z2025 u101 101)⟩,(R u112 (R u96 Z3309 96) 112),Z5727⟩,⟨⟨Z1133,(R Z7008 u125 125),Z1133,Z1133⟩,(R u112 Z2286 112),Z3859,(R Z5934 u118 118)⟩⟩,⟨⟨⟨Z158,Z6392,Z158,Z158⟩,⟨(R u96 Z1456 96),(R (R Z7244 u74 74) u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2672,Z5186⟩,⟨⟨(R (R Z482 u9 9) u138 138),Z6720,(R (R Z482 u9 9) u138 138),(R (R Z482 u9 9) u138 138)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z7468,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,Z3052,Z5484⟩,⟨⟨Z883,(R Z6865 u119 119),Z883,Z883⟩,⟨(R u112 Z2070 112),(R (R Z7729 u119 119) u125 125),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3437,Z5775⟩,⟨⟨(R u32 Z1219 32),(R Z7035 u125 125),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R (R Z2347 u101 101) u125 125),Z3886,Z6020⟩⟩,⟨⟨⟨Z247,(R Z6520 u119 119),Z247,Z247⟩,⟨(R u32 Z1531 32),(R (R Z7270 u74 74) u101 101),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2795,Z5261⟩,⟨⟨(R u75 Z560 75),(R Z6753 u74 74),(R u75 Z560 75),(R u75 Z560 75)⟩,⟨Z1818,(R Z7500 u125 125),Z1818,Z1818⟩,Z3115,Z5576⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R Z6900 u125 125),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,Z2146,Z3564,Z5825⟩,⟨⟨Z1286,(R Z7074 u101 101),Z1286,Z1286⟩,(R u112 Z2388 112),Z4910,Z6092⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),(R (R Z6612 u101 101) u118 118),(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1580 32),Z7400,(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2946,Z5304⟩,⟨⟨Z651,(R Z6789 u119 119),Z651,Z651⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z7579,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z3222,Z5681⟩,⟨⟨Z1031,(R Z6941 u118 118),Z1031,Z1031⟩,Z2232,Z3675,Z5855⟩,⟨⟨Z1348,Z7121,Z1348,Z1348⟩,(R u112 Z2436 112),Z5066,(R Z6174 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z6320 u101 101),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1425 32),(R (R Z7211 u74 74) u119 119),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2484 112),Z5146⟩,⟨⟨Z403,(R (R Z6686 u118 118) u125 125),Z403,Z403⟩,⟨(R u96 Z1648 96),Z7454,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3006,Z5408⟩,⟨⟨(R u75 Z761 75),Z6833,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R Z2029 u101 101) u119 119),Z7698,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,Z3335,Z5733⟩,⟨⟨Z1167,(R (R Z7012 u101 101) u119 119),Z1167,Z1167⟩,Z2306,Z3863,Z5958⟩⟩,⟨⟨⟨Z173,Z6424,Z173,Z173⟩,⟨Z1485,(R Z7258 u74 74),Z1485,Z1485⟩,(R (R Z2676 u114 114) u115 115),Z5197⟩,⟨⟨(R u75 Z544 75),(R Z6726 u118 118),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1765,(R Z7473 u125 125),Z1765,Z1765⟩,Z3075,Z5505⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z6874 u118 118) u119 119),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z2083,(R Z7777 u118 118),Z2083,Z2083⟩,Z3456,Z5787⟩,⟨⟨(R u96 Z1238 96),(R Z7042 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2360 48),Z4767,(R Z6034 u74 74)⟩⟩,⟨⟨⟨(R u2 Z265 2),(R Z6570 u101 101),(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R u96 Z1546 96),(R (R Z7274 u74 74) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z5265⟩,⟨⟨(R Z588 u11 11),(R Z6758 u74 74),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u98 Z1845 98),Z7532,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5586⟩,⟨⟨Z999,(R Z6908 u74 74),Z999,Z999⟩,(R u98 Z2170 98),Z3595,Z5829⟩,⟨⟨(R (R Z1305 u81 81) u121 121),(R Z7087 u101 101),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,(R u48 Z2405 48),Z4932,Z6112⟩⟩,⟨⟨⟨Z336,(R (R Z6628 u101 101) u125 125),Z336,Z336⟩,⟨(R u96 Z1602 96),Z7405,(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2965,Z5312⟩,⟨⟨(R Z668 u69 69),Z6793,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1950 u34 34),(R Z7600 u118 118),(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z3235,Z5692⟩,⟨⟨Z1041,Z6962,Z1041,Z1041⟩,(R u48 Z2248 48),Z3759,Z5860⟩,⟨⟨(R Z1356 u74 74),(R Z7162 u125 125),(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u48 Z2461 48),Z5070,(R Z6190 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),(R Z6332 u118 118),(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u32 Z1432 32),(R Z7220 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2645,Z5160⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R (R Z6698 u119 119) u125 125),(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u96 Z1652 96),(R Z7460 u125 125),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3031,Z5417⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6848 u101 101),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u48 Z2045 48),(R Z7706 u101 101),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3393,Z5742⟩,⟨⟨(R u85 Z1188 85),(R Z7017 u118 118),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2313,Z3875,Z5974⟩⟩,⟨⟨⟨Z185,Z6440,Z185,Z185⟩,⟨Z1498,(R Z7262 u74 74),Z1498,Z1498⟩,Z2748,Z5236⟩,⟨⟨(R u75 Z548 75),(R Z6730 u125 125),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z7478 u125 125),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,Z3086,Z5541⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z6888,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z2110,(R (R Z7807 u101 101) u125 125),Z2110,Z2110⟩,Z3510,Z5801⟩,⟨⟨(R u96 Z1245 96),(R Z7047 u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2364 48),Z4850,Z6046⟩⟩,⟨⟨⟨Z293,(R Z6582 u118 118),Z293,Z293⟩,⟨(R u96 Z1557 96),(R (R Z7282 u74 74) u125 125),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2840,Z5277⟩,⟨⟨Z618,(R (R Z6763 u74 74) u125 125),Z618,Z618⟩,⟨Z1854,(R (R Z7541 u101 101) u118 118),Z1854,Z1854⟩,Z3175,Z5649⟩,⟨⟨Z1017,(R (R Z6912 u74 74) u118 118),Z1017,Z1017⟩,Z2189,Z3618,Z5833⟩,⟨⟨Z1316,Z7098,Z1316,Z1316⟩,(R u48 Z2411 48),Z5053,Z6134⟩⟩,⟨⟨⟨(R Z350 u69 69),Z6644,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1606 96),Z7409,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5362⟩,⟨⟨Z676,Z6800,Z676,Z676⟩,⟨Z1977,(R Z7605 u101 101),Z1977,Z1977⟩,(R (R Z3261 u119 119) u125 125),Z5701⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z6985,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u48 Z2259 48),Z3764,Z5864⟩,⟨⟨Z1375,(R Z7193 u74 74),Z1375,Z1375⟩,(R u112 Z2472 112),Z5083,(R (R Z6204 u74 74) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R Z6348 u125 125),(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u96 Z1446 96),(R (R Z7240 u74 74) u101 101),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z5173⟩,⟨⟨(R u65 Z452 65),(R Z6712 u125 125),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1656 96),(R (R Z7464 u101 101) u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z3047 u115 115) u121 121),Z5476⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6857 u101 101),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u112 Z2058 112),(R Z7710 u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3399,Z5746⟩,⟨⟨(R u32 Z1210 32),(R Z7023 u119 119),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R Z2343 u101 101),Z3880,Z6008⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z6504 u101 101),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u85 Z1509 85),(R (R Z7266 u74 74) u101 101),(R u85 Z1509 85),(R u85 Z1509 85)⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z5257⟩,⟨⟨(R u75 Z555 75),Z6735,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R Z1813 u97 97),(R (R Z7485 u119 119) u125 125),(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z3103,Z5563⟩,⟨⟨Z967,(R Z6896 u118 118),Z967,Z967⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7815 u101 101),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3527,Z5815⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R Z7052 u74 74) u125 125),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,(R u112 Z2378 112),Z4875,Z6076⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z6596,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1575 32),(R (R Z7288 u74 74) u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R (R Z2887 u118 118) u119 119),Z5288⟩,⟨⟨Z634,(R Z6785 u101 101),Z634,Z634⟩,⟨Z1869,Z7546,Z1869,Z1869⟩,Z3184,Z5668⟩,⟨⟨Z1027,(R (R Z6916 u74 74) u125 125),Z1027,Z1027⟩,(R u75 Z2228 75),Z3656,Z5849⟩,⟨⟨Z1333,(R Z7103 u119 119),Z1333,Z1333⟩,(R u112 Z2431 112),Z5061,(R Z6152 u118 118)⟩⟩,⟨⟨⟨Z356,(R Z6660 u119 119),Z356,Z356⟩,⟨(R u32 Z1629 32),Z7416,(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2991,Z5381⟩,⟨⟨Z721,Z6809,Z721,Z721⟩,⟨Z1996,(R Z7609 u101 101),Z1996,Z1996⟩,(R u48 (R u32 Z3283 32) 48),Z5707⟩,⟨⟨(R u85 Z1122 85),(R Z7001 u101 101),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u112 Z2273 112),Z3830,Z5870⟩,⟨⟨(R u75 Z1400 75),(R (R Z7197 u74 74) u118 118),(R u75 Z1400 75),(R u75 Z1400 75)⟩,(R u112 Z2476 112),Z5126,(R (R Z6218 u74 74) u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19142 ok19142)
