import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s26285 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 927841584031490102) (lf 286731) (lf 286731)) (node (lf 8120639543) (lf 17248092168) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415315) (lf 1107975676205760532) (lf 135804250415315) (lf 135804250415315)) (lf 114852675792889672121417788)) (node (node (lf 10537246853) (lf 1144052852273938467) (lf 10537246853) (lf 10537246853)) (node (lf 1459208065542299714) (lf 1157540566109143108) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 6241820701) (lf 7453232293481722200100) (lf 6241820701) (lf 6241820701)) (lf 3522841)) (node (node (lf 48929945329673) (lf 8855401018067335692328) (lf 48929945329673) (lf 48929945329673)) (node (lf 8560262142083443753096) (lf 9224110701968642834440) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9003074085041038983332) (lf 9076707919149887209540) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408225)) (node (node (lf 1035927981128999046) (lf 9298140907827865796680) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5436448841) (lf 9224263826554996965388) (lf 5436448841) (lf 5436448841)) (node (lf 1675405039931916340) (lf 9224435013918372233320) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 981863889644052496))) (node (node (node (lf 11208302727) (lf 1080973869248479299) (lf 11208302727) (lf 11208302727)) (node (lf 172627486801979) (lf 1157559254048997388) (lf 172627486801979) (lf 172627486801979)) (node (lf 9076770979996205891734) (lf 1107994367903711252) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2105473)) (node (node (lf 13892706439) (lf 9372080975723843518480) (lf 13892706439) (lf 13892706439)) (node (lf 8412670170696942895236) (lf 1157552661139882058) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376087631) (lf 8560199067492894195748) (lf 6376087631) (lf 6376087631)) (lf 3309863)) (node (node (lf 10478164998020239958036) (lf 9372062981116543303732) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 119860459299010) (lf 7748542312855034740744) (lf 119860459299010) (lf 119860459299010)) (node (lf 128108474212521) (lf 8560199086184591867974) (lf 128108474212521) (lf 128108474212521)) (lf 3178861)) (node (node (lf 128105521160329) (lf 9298122896727891165262) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728595) (lf 9224470992137856385036) (lf 1728595) (lf 1728595)) (lf 69827109511223) (lf 918817891968114712))) (node (node (node (lf 92918464454791) (lf 1117005965339246659) (lf 92918464454791) (lf 92918464454791)) (node (lf 1564855) (lf 141302814277652) (lf 1564855) (lf 1564855)) (node (lf 14564384921) (lf 16778215444) (lf 14564384921) (lf 14564384921)) (lf 3293443)) (node (node (lf 936836693155233932) (lf 9150404802561591132190) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 127008023044231) (lf 17248911468) (lf 127008023044231) (lf 127008023044231)) (node (lf 106390194915959185433296928) (lf 9002893904764476096550) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3162439)) (node (node (lf 270365) (lf 9372062982216054931510) (lf 270365) (lf 270365)) (node (lf 130306960629963) (lf 134149546344456) (lf 130306960629963) (lf 130306960629963)) (node (lf 1639378441600868458) (lf 135253218738246) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3252619)) (node (node (lf 1564815) (lf 8855419057754612645974) (lf 1564815) (lf 1564815)) (node (lf 46734814781461) (lf 107761669537806) (lf 46734814781461) (lf 46734814781461)) (lf 66528440393833) (lf 1134992876326379548))) (node (node (node (lf 7379454317793297612932) (lf 1117012562409111619) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 2105529) (lf 1157536165915082788) (lf 2105529) (lf 2105529)) (node (lf 122610245066955) (lf 108861718052886) (lf 122610245066955) (lf 122610245066955)) (lf 3244303)) (node (node (lf 1252047979033116695) (lf 1116985074618155048) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 99135754527527676485861384) (lf 747672307484491784) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990885) (lf 8707908129171172032550) (lf 1990885) (lf 1990885)) (lf 3490125)) (node (node (lf 15369314469) (lf 1144031961552699450) (lf 15369314469) (lf 15369314469)) (node (lf 114912858300615) (lf 6125057699778824273932) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846332147) (lf 9076861044835752968266) (lf 16846332147) (lf 16846332147)) (lf 3506557)) (node (node (lf 16443187381) (lf 9372081028500401651824) (lf 16443187381) (lf 16443187381)) (node (lf 1098999269854716114) (lf 9224317870850037137422) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 69827377979483) (lf 954855485616750627)))) (node (node (node (node (lf 1597573) (lf 1144014369366392867) (lf 1597573) (lf 1597573)) (node (lf 8120639529) (lf 141296639574028) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631495) (lf 945847186716147732) (lf 122609976631495) (lf 122609976631495)) (lf 139104664527069)) (node (node (lf 918820095555379332) (lf 5829873768000938803216) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 125907840344261) (lf 1157559257807093828) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832853205) (lf 7453367401470543560740) (lf 14832853205) (lf 14832853205)) (lf 3359007)) (node (node (lf 972865490711134344) (lf 9371927866530652176424) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 58829979623499) (lf 7453367386077380771848) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781959) (lf 9003056050843736145988) (lf 16577781959) (lf 16577781959)) (lf 3514795)) (node (node (lf 57727112241161) (lf 9298276015816687157320) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436416017) (lf 9002920912068589207564) (lf 5436416017) (lf 5436416017)) (node (lf 136905641205973) (lf 135255768875116) (lf 136905641205973) (lf 136905641205973)) (lf 1134986279256350736))) (node (node (node (lf 13355835527) (lf 981896874993221667) (lf 13355835527) (lf 13355835527)) (node (lf 8389107765) (lf 1157507577135939598) (lf 8389107765) (lf 8389107765)) (node (lf 5973401685) (lf 13556596756) (lf 5973401685) (lf 5973401685)) (lf 1056881)) (node (node (lf 9346855575561) (lf 9371864807339775852568) (lf 9346855575561) (lf 9346855575561)) (node (lf 1468216364308684866) (lf 1157562556744679498) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 14967070935) (lf 9076707901557701165092) (lf 14967070935) (lf 14967070935)) (lf 3522857)) (node (node (lf 1302559) (lf 9371846809433940754486) (lf 1302559) (lf 1302559)) (node (lf 42336231399437) (lf 9002920909869565952008) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063144) (lf 9076707920249398837318) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375473)) (node (node (lf 1044936279962468488) (lf 9372062995410194464846) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1522266157846519874) (lf 909805195020632078) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 1684412239320891446) (lf 981868287690563608))) (node (node (node (lf 92918464454789) (lf 1117009263874179139) (lf 92918464454789) (lf 92918464454789)) (node (lf 2089151) (lf 141303753916436) (lf 2089151) (lf 2089151)) (node (lf 16711885001) (lf 90170020102166) (lf 16711885001) (lf 16711885001)) (lf 3416479)) (node (node (lf 46731190542357) (lf 9372026940224896368670) (lf 46731190542357) (lf 46731190542357)) (node (lf 8486466154191170060422) (lf 16778215457) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105567) (lf 8707755006783841157158) (lf 2105567) (lf 2105567)) (lf 3375433)) (node (node (lf 1319069) (lf 1117002666804314170) (lf 1319069) (lf 1319069)) (node (lf 114912724033677) (lf 9224470989938833129480) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 8560235117180634153034) (lf 15906676941) (lf 15906676941)) (lf 3408249)) (node (node (lf 7583703057) (lf 9372026971011221946454) (lf 7583703057) (lf 7583703057)) (node (lf 64327672045589) (lf 9076689875064563744782) (lf 64327672045589) (lf 64327672045589)) (lf 113643749955258445950812216) (lf 954849988058832926))) (node (node (node (lf 5033271307) (lf 1117024657037197379) (lf 5033271307) (lf 5033271307)) (node (lf 565315) (lf 1157559255659610148) (lf 565315) (lf 565315)) (node (lf 14967070923) (lf 111060741341206) (lf 14967070923) (lf 14967070923)) (lf 3490065)) (node (node (lf 100615582834823) (lf 7896107275837910876200) (lf 100615582834823) (lf 100615582834823)) (node (lf 110514274869385) (lf 1062924286098046984) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990851) (lf 134151559610406) (lf 1990851) (lf 1990851)) (lf 3195219)) (node (node (lf 12148056197) (lf 1135039055815114810) (lf 12148056197) (lf 12148056197)) (node (lf 113813078204559) (lf 7231871351402665394188) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 9076897073632771997770) (lf 16577880275) (lf 16577880275)) (lf 684626312694005776)) (node (node (lf 1098981675520925860) (lf 1157502079175065608) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1761367) (lf 9076861011850404134926) (lf 1761367) (lf 1761367)) (lf 69827243630683) (lf 1116985074618007587)))) (node (node (node (node (lf 11074084997) (lf 116553870164003) (lf 11074084997) (lf 11074084997)) (node (lf 12416639129) (lf 1157516373094875148) (lf 12416639129) (lf 12416639129)) (node (lf 118211661586583) (lf 1125991174495322132) (lf 118211661586583) (lf 118211661586583)) (lf 9445872513899808129212)) (node (node (lf 9961593097067841052682) (lf 9371756716550672252944) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 125907571875973) (lf 1157540566243360838) (lf 125907571875973) (lf 125907571875973)) (node (lf 14832804045) (lf 9002893903664964468772) (lf 14832804045) (lf 14832804045)) (lf 3227941)) (node (node (lf 14698143901) (lf 9372062974519473537064) (lf 14698143901) (lf 14698143901)) (node (lf 58829979607051) (lf 107761266884616) (lf 58829979607051) (lf 58829979607051)) (node (lf 1908841) (lf 9076861041537218084932) (lf 1908841) (lf 1908841)) (lf 3228003)) (node (node (lf 89464347826477860678565896) (lf 9150666036628746534988) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 16174948559) (lf 115458116829196) (lf 16174948559) (lf 16174948559)) (node (lf 9298276040563618513108) (lf 137455329034356) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 702645109250031640))) (node (node (node (lf 1122313) (lf 1135019264605519939) (lf 1122313) (lf 1122313)) (node (lf 16980091061) (lf 17248141326) (lf 16980091061) (lf 16980091061)) (node (lf 8120901717) (lf 1044950569250865172) (lf 8120901717) (lf 8120901717)) (lf 2105585)) (node (node (lf 82208726765350394861289480) (lf 9371864809538799108124) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 127007486189767) (lf 1157559258746617938) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967038159) (lf 129753378816036) (lf 14967038159) (lf 14967038159)) (lf 3350935)) (node (node (lf 10551960982613844549654) (lf 9150512902146787754038) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 100344237589254090412032012) (lf 115457848393736) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052578913616040) (lf 115462009143366) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3482023)) (node (node (lf 1941669) (lf 8855419056655101018196) (lf 1941669) (lf 1941669)) (node (lf 133605361377491) (lf 7453160223793056235534) (lf 133605361377491) (lf 133605361377491)) (lf 140204310192311) (lf 1134990677302861848))) (node (node (node (lf 110512261111941) (lf 1144030862041055299) (lf 110512261111941) (lf 110512261111941)) (node (lf 499761) (lf 1157533965952270358) (lf 499761) (lf 499761)) (node (lf 52232909905995) (lf 7748380190965030502422) (lf 52232909905995) (lf 52232909905995)) (lf 3547567)) (node (node (lf 1243039680132481045) (lf 7600878305864728363048) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 48933166964805) (lf 5239505895649074839560) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777873) (lf 8560199068592405823526) (lf 1777873) (lf 1777873)) (lf 3490121)) (node (node (lf 319523) (lf 1144026463994478650) (lf 319523) (lf 319523)) (node (lf 8707854109071898132676) (lf 747674506507747340) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577380161132188794928) (lf 9076743951245441122378) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3506553)) (node (node (lf 16241836212) (lf 9150666044325327929434) (lf 16241836212) (lf 16241836212)) (node (lf 119311307530437) (lf 111060204470286) (lf 119311307530437) (lf 119311307530437)) (lf 136905641238745) (lf 1116979577060089886))) (node (node (node (lf 42333143965709) (lf 1135039060579942512) (lf 42333143965709) (lf 42333143965709)) (node (lf 1614019) (lf 1157532867514368038) (lf 1614019) (lf 1614019)) (node (lf 16846119115) (lf 8560235088593331830806) (lf 16846119115) (lf 16846119115)) (lf 3162391)) (node (node (lf 118209782210711) (lf 9371846801737359360040) (lf 118209782210711) (lf 118209782210711)) (node (lf 128107132035269) (lf 6124994647185017716744) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 7748524331441874059332) (lf 15638241477) (lf 15638241477)) (lf 3342675)) (node (node (lf 1368103) (lf 9371864833728054919240) (lf 1368103) (lf 1368103)) (node (lf 8191291231262545068174) (lf 9224119711366920847372) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990867) (lf 9003056058540317540434) (lf 1990867) (lf 1990867)) (lf 810727102260609040)) (node (node (lf 12416639127) (lf 1157516372826439688) (lf 12416639127) (lf 12416639127)) (node (lf 65426781003847) (lf 9224480000436622770190) (lf 65426781003847) (lf 65426781003847)) (lf 1144052860663513306) (lf 1144006672784883747)))) (node (node (node (node (lf 13221798021) (lf 136347495383075) (lf 13221798021) (lf 13221798021)) (node (lf 16711622837) (lf 1157540562351046668) (lf 16711622837) (lf 16711622837)) (node (lf 135804116066455) (lf 909835981346619412) (lf 135804116066455) (lf 135804116066455)) (lf 1153061709118619838)) (node (node (lf 113810124972175) (lf 9371864802941729341456) (lf 113810124972175) (lf 113810124972175)) (node (lf 125908377182341) (lf 1157560357452955718) (lf 125908377182341) (lf 125908377182341)) (node (lf 14832738461) (lf 8707755005684329529380) (lf 14832738461) (lf 14832738461)) (lf 3162407)) (node (node (lf 1786012) (lf 9371864822732938641460) (lf 1786012) (lf 1786012)) (node (lf 99740291233317385788735498) (lf 7453376393276635529224) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500509225) (lf 9076897070334237114436) (lf 66527500509225) (lf 66527500509225)) (lf 3211625)) (node (node (lf 101716168335497) (lf 9372062994310682837068) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027432081) (lf 9076842996352382992396) (lf 14027432081) (lf 14027432081)) (lf 9298262528114529304756) (lf 83566776311832))) (node (node (node (lf 40134926082057) (lf 954876376337989699) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228341791) (lf 141298384551956) (lf 4228341791) (lf 4228341791)) (node (lf 103972048106303450790821912) (lf 1099005860212703252) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3219847)) (node (node (lf 79724190736521) (lf 7895963155152276619294) (lf 79724190736521) (lf 79724190736521)) (node (lf 127007083520135) (lf 17248878696) (lf 127007083520135) (lf 127007083520135)) (node (lf 14966972575) (lf 137449960325156) (lf 14966972575) (lf 14966972575)) (lf 3178821)) (node (node (lf 12819095695) (lf 9150548930943806783542) (lf 12819095695) (lf 12819095695)) (node (lf 114912724082829) (lf 9003056017858387312648) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 9003056051943247773766) (lf 1941613) (lf 1941613)) (lf 3277173)) (node (node (lf 15906152589) (lf 9372026969911710318676) (lf 15906152589) (lf 15906152589)) (node (lf 1089990970954113218) (lf 6125057700878335901710) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 9372063017957968232630) (lf 85765799567388))) (node (node (node (lf 110512261243017) (lf 1144031961552699459) (lf 110512261243017) (lf 110512261243017)) (node (lf 1564857) (lf 1157554856673509398) (lf 1564857) (lf 1564857)) (node (lf 138003542139091) (lf 107762206408726) (lf 138003542139091) (lf 138003542139091)) (lf 3293449)) (node (node (lf 47832447000599) (lf 9371765736944066543656) (lf 47832447000599) (lf 47832447000599)) (node (lf 57729259970569) (lf 639585915219591176) (lf 57729259970569) (lf 57729259970569)) (node (lf 876611) (lf 115459861659686) (lf 876611) (lf 876611)) (lf 3375437)) (node (node (lf 1315079681179164706) (lf 981902372551442490) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1695823) (lf 9395404812) (lf 1695823) (lf 1695823)) (node (lf 140753663525072) (lf 9003056054142271029322) (lf 140753663525072) (lf 140753663525072)) (lf 3244411)) (node (node (lf 64324987297813) (lf 9372063002007264231514) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771141) (lf 8560235084195285319694) (lf 134704738771141) (lf 134704738771141)) (lf 9445854497302006923448) (lf 1144001175226966046))) (node (node (node (lf 112709673787525) (lf 1135043453861691427) (lf 112709673787525) (lf 112709673787525)) (node (lf 1613893) (lf 1157533969039278148) (lf 1613893) (lf 1613893)) (node (lf 6241869901) (lf 129752439291926) (lf 6241869901) (lf 6241869901)) (lf 3408153)) (node (node (lf 963870386419851398) (lf 7896134297435675148328) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 128107668906121) (lf 82472499068936) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676901) (lf 7748542345840383574084) (lf 15906676901) (lf 15906676901)) (lf 3293529)) (node (node (lf 12282306727) (lf 9150548940839411433544) (lf 12282306727) (lf 12282306727)) (node (lf 5436465229) (lf 7453376395475658784780) (lf 5436465229) (lf 5436465229)) (node (lf 66528305913909) (lf 134154512400466) (lf 66528305913909) (lf 66528305913909)) (lf 927820693310562320)) (node (node (lf 16577388711) (lf 909801900177178632) (lf 16577388711) (lf 16577388711)) (node (lf 65427317907479) (lf 882795691481792532) (lf 65427317907479) (lf 65427317907479)) (lf 139654823035098) (lf 1116991671687995444))))) (node (node (node (node (node (lf 548875) (lf 981884780365135907) (lf 548875) (lf 548875)) (node (lf 3825639449) (lf 1157559253780561928) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748119) (lf 1125990074983677972) (lf 119311441748119) (lf 119311441748119)) (lf 114852675792886373586534460)) (node (node (lf 112710479093893) (lf 1144052852273938499) (lf 112710479093893) (lf 112710479093893)) (node (lf 1459212463588810818) (lf 1157552660737228868) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 8389369933) (lf 7748380198661611896868) (lf 8389369933) (lf 8389369933)) (lf 3391773)) (node (node (lf 84628054252200188107210772) (lf 9150548923247225389096) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1663051) (lf 7748380183268449107976) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 9224281871739832057924) (lf 16577798375) (lf 16577798375)) (lf 3440993)) (node (node (lf 1384489) (lf 9371927884122838220872) (lf 1384489) (lf 1384489)) (node (lf 7583965261) (lf 7748542315054057996300) (lf 7583965261) (lf 7583965261)) (node (lf 1675407238955171892) (lf 135255500439656) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 981863889644314640))) (node (node (node (lf 13355786375) (lf 1117002666804314179) (lf 13355786375) (lf 13355786375)) (node (lf 4094124085) (lf 1157560353560641548) (lf 4094124085) (lf 4094124085)) (node (lf 9076798002144061472918) (lf 945866977925742612) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1056895)) (node (node (lf 13892837519) (lf 6198817661073102192664) (lf 13892837519) (lf 13892837519)) (node (lf 8412670172895966150788) (lf 17248632906) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523604059) (lf 8707773020082839044132) (lf 8523604059) (lf 8523604059)) (lf 3326247)) (node (node (lf 10478164998020239958028) (lf 9372080995515052818484) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 119860593516738) (lf 8560199052099731406856) (lf 119860593516738) (lf 119860593516738)) (node (lf 132506789159081) (lf 8707773038774536716358) (lf 132506789159081) (lf 132506789159081)) (lf 3244397)) (node (node (lf 828755251310133384) (lf 9371909873022863589454) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12470404365078758056002) (lf 9224479999337111142412) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 66528440148023) (lf 927825091357073432))) (node (node (node (lf 110510650499207) (lf 1135020364117164099) (lf 110510650499207) (lf 110510650499207)) (node (lf 12819292319) (lf 141303082745876) (lf 12819292319) (lf 12819292319)) (node (lf 14564368585) (lf 1108019656671526932) (lf 14564368585) (lf 14564368585)) (lf 3318163)) (node (node (lf 936836693155233928) (lf 9371765731446508404766) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8486466157489772093634) (lf 1157559260491448428) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1827037) (lf 9224254833649393369126) (lf 1827037) (lf 1827037)) (lf 3211591)) (node (node (lf 270361) (lf 9372080996614564446262) (lf 270361) (lf 270361)) (node (lf 121509793849485) (lf 135249057988616) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639378441399517260) (lf 137452242026566) (lf 1639378441399517260) (lf 1639378441399517260)) (lf 3277175)) (node (node (lf 12752044174) (lf 9298140915524447191126) (lf 12752044174) (lf 12752044174)) (node (lf 64327135158293) (lf 7453376396575170412558) (lf 64327135158293) (lf 64327135158293)) (lf 66528306077785) (lf 1144000075715076124))) (node (node (node (lf 7379454317793767399558) (lf 1135026961187029027) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 2105505) (lf 1157552658589745188) (lf 2105505) (lf 2105505)) (node (lf 138003676356819) (lf 7748542320551616135190) (lf 138003676356819) (lf 138003676356819)) (lf 3408145)) (node (node (lf 87421443301511) (lf 1134999473396072488) (lf 87421443301511) (lf 87421443301511)) (node (lf 114912455614661) (lf 882780298318872584) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876163) (lf 129753513033766) (lf 1876163) (lf 1876163)) (lf 3359055)) (node (node (lf 99517145063557) (lf 1080983764853276730) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912858300559) (lf 7305649320498383061004) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662547) (lf 134153975529546) (lf 16443662547) (lf 16443662547)) (lf 3383707)) (node (node (lf 12685058213) (lf 9372081032898448162936) (lf 12685058213) (lf 12685058213)) (node (lf 1098997070630109380) (lf 127552879132686) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 69827377979451) (lf 954855485616971816)))) (node (node (node (node (lf 1597575) (lf 1144014369366499382) (lf 1597575) (lf 1597575)) (node (lf 8120639513) (lf 1157507577001721868) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068499) (lf 1062940778772611092) (lf 135804653068499) (lf 135804653068499)) (lf 9445872513900345131228)) (node (node (lf 1171471) (lf 9371657637358869921808) (lf 1171471) (lf 1171471)) (node (lf 112713432342661) (lf 1157560357318737988) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832853197) (lf 7748515306650433257508) (lf 14832853197) (lf 14832853197)) (lf 3408159)) (node (node (lf 972878685320454294) (lf 9298239969427482083368) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 50032947060747) (lf 7748515291257270468616) (lf 50032947060747) (lf 50032947060747)) (node (lf 16577781927) (lf 9076843027138708570180) (lf 16577781927) (lf 16577781927)) (lf 3539297)) (node (node (lf 57727112224777) (lf 9372062992111659581512) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965201) (lf 9076707888363561631756) (lf 7583965201) (lf 7583965201)) (node (lf 136905641074869) (lf 137454792163436) (lf 136905641074869) (lf 136905641074869)) (lf 1134986279256612880))) (node (node (node (lf 11208417415) (lf 1080976068271767619) (lf 11208417415) (lf 11208417415)) (node (lf 8389107741) (lf 1157515273717448718) (lf 8389107741) (lf 8389107741)) (node (lf 5973401673) (lf 1098989367538040852) (lf 5973401673) (lf 5973401673)) (lf 2105599)) (node (node (lf 26939175854093) (lf 9372026936926361485336) (lf 26939175854093) (lf 26939175854093)) (node (lf 1468220762355195970) (lf 1157552661676752978) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 14967070927) (lf 9224281854147646013476) (lf 14967070927) (lf 14967070927)) (lf 3391797)) (node (node (lf 34636696838159) (lf 9371864823832450269238) (lf 34636696838159) (lf 34636696838159)) (node (lf 59928551710733) (lf 9076707886164538376200) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855486620552901755048) (lf 9224281872839343685702) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408241)) (node (node (lf 1044936279962452104) (lf 9372081009808703979598) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 120410953392339) (lf 9529622542) (lf 120410953392339) (lf 120410953392339)) (lf 136905775538391) (lf 981868287690825752))) (node (node (node (lf 110510650499205) (lf 1135023662652096547) (lf 110510650499205) (lf 110510650499205)) (node (lf 17114325151) (lf 141304022384660) (lf 17114325151) (lf 17114325151)) (node (lf 14564270233) (lf 9076536757075279380502) (lf 14564270233) (lf 14564270233)) (lf 3449251)) (node (node (lf 46732801155093) (lf 9372062969021915398174) (lf 46732801155093) (lf 46732801155093)) (node (lf 8486466157489704943750) (lf 17249026170) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1810649) (lf 108862791794726) (lf 1810649) (lf 1810649)) (lf 3408201)) (node (node (lf 1319065) (lf 1135017065582231610) (lf 1319065) (lf 1319065)) (node (lf 130306960629957) (lf 9224479997138087886856) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484301) (lf 8707809069770579001418) (lf 16980484301) (lf 16980484301)) (lf 3424633)) (node (node (lf 16308953269) (lf 9298276023513268551766) (lf 16308953269) (lf 16308953269)) (node (lf 64327135043605) (lf 9224263827654508593166) (lf 64327135043605) (lf 64327135043605)) (lf 113643749955258445145505848) (lf 963857187447791646))) (node (node (node (lf 5033287691) (lf 1117024662070427760) (lf 5033287691) (lf 5033287691)) (node (lf 581699) (lf 1157560355171254308) (lf 581699) (lf 581699)) (node (lf 138003407855819) (lf 9002920917566147346454) (lf 138003407855819) (lf 138003407855819)) (lf 3522833)) (node (node (lf 118207768879239) (lf 8043681228427855724584) (lf 118207768879239) (lf 118207768879239)) (node (lf 128107132035271) (lf 9126969352) (lf 128107132035271) (lf 128107132035271)) (node (lf 133056343867586) (lf 137450094542886) (lf 133056343867586) (lf 133056343867586)) (lf 3227987)) (node (node (lf 15369412773) (lf 1144046255204073530) (lf 15369412773) (lf 15369412773)) (node (lf 122609439694991) (lf 7748380185467472363532) (lf 122609439694991) (lf 122609439694991)) (node (lf 2023667) (lf 9224471026222716846154) (lf 2023667) (lf 2023667)) (lf 702640711203520528)) (node (node (lf 1499191) (lf 1157503178686709768) (lf 1499191) (lf 1499191)) (node (lf 48934106587159) (lf 135249460641806) (lf 48934106587159) (lf 48934106587159)) (lf 69827243630651) (lf 1116985074618228776)))) (node (node (node (node (lf 13221568645) (lf 117653516009507) (lf 13221568645) (lf 13221568645)) (node (lf 16711622839) (lf 882794047046451212) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164759) (lf 891820483057057812) (lf 135804116164759) (lf 135804116164759)) (lf 9445872510601273245884)) (node (node (lf 1216014781417381898) (lf 7896026197850478526480) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 125908377247941) (lf 1157552660871446598) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353237) (lf 9224254832549881741348) (lf 16980353237) (lf 16980353237)) (lf 3260709)) (node (node (lf 1294492) (lf 9372080988917983051816) (lf 1294492) (lf 1294492)) (node (lf 99740291233317385855918146) (lf 9002893888271801679880) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66528037642313) (lf 134153572876356) (lf 66528037642313) (lf 66528037642313)) (lf 3260771)) (node (node (lf 101716168335525) (lf 9298239989218691383372) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027448465) (lf 9002956940865608237068) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040563618513076) (lf 137455463252086) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 756688304778575896))) (node (node (node (lf 22541666230281) (lf 1144026463994478627) (lf 22541666230281) (lf 22541666230281)) (node (lf 1548445) (lf 1157559254183215118) (lf 1548445) (lf 1548445)) (node (lf 5973385241) (lf 14093533204) (lf 5973385241) (lf 5973385241)) (lf 3162371)) (node (node (lf 82209907429036952849072140) (lf 9372026939125384740892) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 113812943986823) (lf 1157560358258262098) (lf 113812943986823) (lf 113812943986823)) (node (lf 17114587351) (lf 9224434976534976888868) (lf 17114587351) (lf 17114587351)) (lf 3408193)) (node (node (lf 10551960982613844549646) (lf 9371873831031705026614) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 100344827939109294114897932) (lf 9002956938666584981512) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8255283307) (lf 9002956972751445442630) (lf 8255283307) (lf 8255283307)) (lf 3506545)) (node (node (lf 1548429) (lf 9150566961834990714964) (lf 1548429) (lf 1548429)) (node (lf 981902380739748034) (lf 82472901722126) (lf 981902380739748034) (lf 981902380739748034)) (lf 135805189939383) (lf 1134990677303123992))) (node (node (node (lf 92919001391241) (lf 1135024762163740707) (lf 92919001391241) (lf 92919001391241)) (node (lf 466993) (lf 1157540563022135318) (lf 466993) (lf 466993)) (node (lf 67626072694859) (lf 91269531746326) (lf 67626072694859) (lf 67626072694859)) (lf 3383707)) (node (node (lf 1237015) (lf 7896026211044618059816) (lf 1237015) (lf 1237015)) (node (lf 57729259987013) (lf 7305541231908302716936) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105561) (lf 8707773021182350671910) (lf 2105561) (lf 2105561)) (lf 3539273)) (node (node (lf 1351717) (lf 1080980466318344250) (lf 1351717) (lf 1351717)) (node (lf 8117504253868195217548) (lf 909804095509004300) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577380161131920359472) (lf 9224317903835385970762) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3539321)) (node (node (lf 1982644) (lf 9298239996915272777818) (lf 1982644) (lf 1982644)) (node (lf 121510330785989) (lf 9002920913168100835342) (lf 121510330785989) (lf 121510330785989)) (lf 136904835801273) (lf 1134993975837745182))) (node (node (node (lf 1207006482650996746) (lf 1144046255204073507) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 1630403) (lf 1157552658723962918) (lf 1630403) (lf 1630403)) (node (lf 9224371956933029675210) (lf 8707809041183276679190) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211543)) (node (node (lf 819742003801809030) (lf 9150503887250951602216) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 114912455598217) (lf 7305586267904576503816) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 108864805060676) (lf 15638241445) (lf 15638241445)) (lf 3391829)) (node (node (lf 161630893957154) (lf 8855365006862502707272) (lf 161630893957154) (lf 161630893957154)) (node (lf 999913480378728590) (lf 8560172032700990390284) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 2007157) (lf 9076843034835289964626) (lf 2007157) (lf 2007157)) (lf 79168729800720)) (node (node (lf 101717107859607) (lf 1157532865501102088) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 747680004065902612) (lf 47834326425623) (lf 47834326425623)) (lf 139654890217714) (lf 98959939239971)))) (node (node (node (node (lf 882795696314450053) (lf 139646432919587) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12416524441) (lf 1157552656979132428) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061571270) (lf 945864778902454292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445881521099733975230)) (node (node (lf 13892722831) (lf 9298122862643030704144) (lf 13892722831) (lf 13892722831)) (node (lf 8412670172896167502018) (lf 945866977925742625) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980353181) (lf 108862657576996) (lf 16980353181) (lf 16980353181)) (lf 3211559)) (node (node (lf 1786014) (lf 9150539922645040398388) (lf 1786014) (lf 1786014)) (node (lf 120410416455883) (lf 7748524298456525225992) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361843598065704) (lf 9224471022924181962820) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3260777)) (node (node (lf 128104447402121) (lf 9372081008709192351820) (lf 128104447402121) (lf 128104447402121)) (node (lf 16174948553) (lf 129751768203276) (lf 16174948553) (lf 16174948553)) (lf 9298276040562678857908) (lf 900803493189935128))) (node (node (node (lf 1188972293469110281) (lf 963883575726948419) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 8523341883) (lf 141300532297748) (lf 8523341883) (lf 8523341883)) (node (lf 14564384981) (lf 15838576660) (lf 14564384981) (lf 14564384981)) (lf 3227907)) (node (node (lf 114908697043081) (lf 9371702681051725103134) (lf 114908697043081) (lf 114908697043081)) (node (lf 127008023109831) (lf 1157559260223012968) (lf 127008023109831) (lf 127008023109831)) (node (lf 17114587295) (lf 7453367402570055188518) (lf 17114587295) (lf 17114587295)) (lf 3227973)) (node (node (lf 14966579343) (lf 9371909859828724056118) (lf 14966579343) (lf 14966579343)) (node (lf 121509793849541) (lf 9224416946743304585224) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930667) (lf 9224416980828165046342) (lf 68727060930667) (lf 68727060930667)) (lf 3342709)) (node (node (lf 129754989887628) (lf 9298276022413756923988) (lf 129754989887628) (lf 129754989887628)) (node (lf 1744981) (lf 90169483231246) (lf 1744981) (lf 1744981)) (lf 9372063017957162926262) (lf 981870486713819164))) (node (node (node (lf 6198790635083801870468) (lf 1144031966183538774) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2105535) (lf 17248206870) (lf 2105535) (lf 2105535)) (node (lf 14832853203) (lf 9002893895968383074326) (lf 14832853203) (lf 14832853203)) (lf 3244301)) (node (node (lf 47832447049751) (lf 900812289283145768) (lf 47832447049751) (lf 47832447049751)) (node (lf 57729796874249) (lf 7453124191697502322696) (lf 57729796874249) (lf 57729796874249)) (node (lf 876579) (lf 9002956955159259398182) (lf 876579) (lf 876579)) (lf 3391821)) (node (node (lf 160532187619362) (lf 1080981565829988410) (lf 160532187619362) (lf 160532187619362)) (node (lf 43435743043599) (lf 1125976880844013580) (lf 43435743043599) (lf 43435743043599)) (node (lf 140753663492304) (lf 9076843030437243453514) (lf 140753663492304) (lf 140753663492304)) (lf 3391869)) (node (node (lf 11363716799950966136868) (lf 9372081016405773746266) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134705007206597) (lf 8707809036785230168078) (lf 134705007206597) (lf 134705007206597)) (lf 9445854496202495295672) (lf 819747495654899752))) (node (node (node (lf 10537279629) (lf 1135043453861691459) (lf 10537279629) (lf 10537279629)) (node (lf 46734412161093) (lf 909834881834975265) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369947) (lf 134150485868566) (lf 8389369947) (lf 8389369947)) (lf 3424537)) (node (node (lf 13745439023113) (lf 8855364989270316662824) (lf 13745439023113) (lf 13745439023113)) (node (lf 8560262142083443769540) (lf 7453223270889304653832) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547845) (lf 8560199085085080240196) (lf 16443547845) (lf 16443547845)) (lf 3359067)) (node (node (lf 11342766215) (lf 9298122893429356281928) (lf 11342766215) (lf 11342766215)) (node (lf 5436465225) (lf 7748524300655548481548) (lf 5436465225) (lf 5436465225)) (node (lf 68727329169461) (lf 135254024044626) (lf 68727329169461) (lf 68727329169461)) (lf 954842291477176336)) (node (node (lf 16577388695) (lf 1157540562082611208) (lf 16577388695) (lf 16577388695)) (node (lf 65426780905495) (lf 909817289648668692) (lf 65426780905495) (lf 65426780905495)) (lf 2072701) (lf 1135006070465789987))))) (node (node (node (node (node (lf 141841429446666) (lf 1080963973643788342) (lf 141841429446666) (lf 141841429446666)) (node (lf 8120639541) (lf 1157560353292206088) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 882796790993436692) (lf 135804250415303) (lf 135804250415303)) (lf 139105067245805)) (node (node (lf 13758472325) (lf 1144052856904466556) (lf 13758472325) (lf 13758472325)) (node (lf 1459212463857246274) (lf 1157554859760517188) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 6241755165) (lf 91270471270436) (lf 6241755165) (lf 6241755165)) (lf 3440925)) (node (node (lf 84628054252200188107210760) (lf 9150566937645734903848) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 50033081294923) (lf 8707610875103090622472) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257863) (lf 115461874925636) (lf 15638257863) (lf 15638257863)) (lf 3473761)) (node (node (lf 22542605918217) (lf 9298239987019668127816) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448785) (lf 8560199054298754662412) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576213) (lf 137454523727976) (lf 139104664576213) (lf 139104664576213)) (lf 1080943082922860560))) (node (node (node (lf 10134610055) (lf 1135017065582231619) (lf 10134610055) (lf 10134610055)) (node (lf 8389107771) (lf 1157562552583929868) (lf 8389107771) (lf 8389107771)) (node (lf 9076798001593970114710) (lf 1044946171204288532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056893)) (node (node (lf 927828394321764486) (lf 6715371531134182948888) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1630279) (lf 1157559258209747018) (lf 1630279) (lf 1630279)) (node (lf 8523604047) (lf 111061680865316) (lf 8523604047) (lf 8523604047)) (lf 3424553)) (node (node (lf 85837127663781805736230924) (lf 8855337975369133785142) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1679437) (lf 8707773004689676255240) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 111063962566726) (lf 136904835670185) (lf 136904835670185)) (lf 3260781)) (node (node (lf 1044936279962468516) (lf 9150666037728258162766) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1522263958689046594) (lf 675618010907705358) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 69826975031351) (lf 954846689523687448))) (node (node (node (lf 92919001325703) (lf 1144027563506122819) (lf 92919001325703) (lf 92919001325703)) (node (lf 17114325175) (lf 2105364) (lf 17114325175) (lf 17114325175)) (node (lf 16711885013) (lf 1126035154961088532) (lf 16711885013) (lf 16711885013)) (lf 3326211)) (node (node (lf 936836693155217544) (lf 9371864810638310735902) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7896134315035445444742) (lf 17248977012) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1827033) (lf 7453376409769309945894) (lf 1827033) (lf 1827033)) (lf 3293511)) (node (node (lf 270353) (lf 981894675969933370) (lf 270353) (lf 270353)) (node (lf 130305886871693) (lf 137448081276936) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091597) (lf 9076897071433748742214) (lf 139104396091597) (lf 139104396091597)) (lf 3342711)) (node (node (lf 3288670225) (lf 9371927891819419615318) (lf 3288670225) (lf 3288670225)) (node (lf 64327672045637) (lf 7748524301755060109326) (lf 64327672045637) (lf 64327672045637)) (lf 113643749955258445950943320) (lf 86865311195166))) (node (node (node (lf 7379454317793767399556) (lf 1135026961187029059) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1153025970829459616) (lf 1157554857613033508) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 14967070931) (lf 8560199059796312801302) (lf 14967070931) (lf 14967070931)) (lf 3440913)) (node (node (lf 100615985504407) (lf 1144006672785031208) (lf 100615985504407) (lf 100615985504407)) (node (lf 119310502125765) (lf 909801896485748744) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990887) (lf 9076861025044543668262) (lf 1990887) (lf 1990887)) (lf 3457359)) (node (node (lf 125906229469349) (lf 1117012562409111610) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912858267791) (lf 7453223273088327909388) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007283) (lf 135253487173706) (lf 2007283) (lf 2007283)) (lf 3506559)) (node (node (lf 16443220149) (lf 141296371245064) (lf 16443220149) (lf 16443220149)) (node (lf 1098999269653364932) (lf 9224416950041839468558) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 68727732002875) (lf 981877083783626787)))) (node (node (node (node (lf 13020217476) (lf 1144021519950659638) (lf 13020217476) (lf 13020217476)) (node (lf 12416639157) (lf 738678858970333196) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631447) (lf 11140382740) (lf 122609976631447) (lf 122609976631447)) (lf 9445872513900345131196)) (node (node (lf 43431850270731) (lf 7895963147455695224848) (lf 43431850270731) (lf 43431850270731)) (node (lf 125908377215173) (lf 1157562556342026308) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980353243) (lf 8707745998485074772004) (lf 16980353243) (lf 16980353243)) (lf 3178789)) (node (node (lf 7969822190145161576584) (lf 9372026945722454507560) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 58829040082955) (lf 8560172030501967134728) (lf 58829040082955) (lf 58829040082955)) (node (lf 15503777959) (lf 9224416979728653418564) (lf 15503777959) (lf 15503777959)) (lf 3162467)) (node (node (lf 89462576903014139050622984) (lf 9372081006510169096264) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14027448525) (lf 9224281840953506480140) (lf 14027448525) (lf 14027448525)) (node (lf 139104664461525) (lf 9224480052113669275756) (lf 139104664461525) (lf 139104664461525)) (lf 1143993478645309456))) (node (node (node (lf 13355901063) (lf 1117004865827602467) (lf 13355901063) (lf 13355901063)) (node (lf 1548469) (lf 1157540562485264398) (lf 1548469) (lf 1548469)) (node (lf 8120901719) (lf 1107996566926999572) (lf 8120901719) (lf 8120901719)) (lf 2105597)) (node (node (lf 26939175854089) (lf 9372080980121890029592) (lf 26939175854089) (lf 26939175854089)) (node (lf 1468220762757849154) (lf 1157554860700041298) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 17114587355) (lf 115459727441956) (lf 17114587355) (lf 17114587355)) (lf 3359035)) (node (node (lf 52228882882575) (lf 7896134305132256542774) (lf 52228882882575) (lf 52228882882575)) (node (lf 59928551661581) (lf 9224281838754483224584) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150634525732254580904) (lf 8560235114981610897478) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3441009)) (node (node (lf 1548453) (lf 9298122900026426048596) (lf 1548453) (lf 1548453)) (node (lf 133605092925651) (lf 1107963581577723918) (lf 133605092925651) (lf 133605092925651)) (lf 136905775308983) (lf 1080947480969371672))) (node (node (node (lf 92919001325701) (lf 1135023662652096579) (lf 92919001325701) (lf 92919001325701)) (node (lf 516153) (lf 1157515274254319638) (lf 516153) (lf 516153)) (node (lf 16711884953) (lf 9224110709665224228886) (lf 16711884953) (lf 16711884953)) (lf 3482023)) (node (node (lf 46732801187861) (lf 9372080983420424912926) (lf 46732801187861) (lf 46732801187861)) (node (lf 1646665) (lf 1157560360539963508) (lf 1646665) (lf 1646665)) (node (lf 1810641) (lf 9076689888258703278118) (lf 1810641) (lf 1810641)) (lf 3424585)) (node (node (lf 1319057) (lf 1144024264971190330) (lf 1319057) (lf 1319057)) (node (lf 121509793800333) (lf 78074720927756) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135039063399366860) (lf 115462277578826) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3449251)) (node (node (lf 1491124) (lf 9372062999808240975958) (lf 1491124) (lf 1491124)) (node (lf 102762089264516544363790356) (lf 7748542316153569624078) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 113643749955257345633878072) (lf 981871586225446942))) (node (node (node (lf 1155085) (lf 1135039055815114787) (lf 1155085) (lf 1155085)) (node (lf 614467) (lf 1125990077601628196) (lf 614467) (lf 614467)) (node (lf 14698569931) (lf 9076707893861119770646) (lf 14698569931) (lf 14698569931)) (lf 3277077)) (node (node (lf 118209782161559) (lf 9150485872852442087464) (lf 118209782161559) (lf 118209782161559)) (node (lf 128107668906183) (lf 1107960283042840584) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 9224471006431507546150) (lf 15906709733) (lf 15906709733)) (lf 3277139)) (node (node (lf 15369281669) (lf 1135043453861691450) (lf 15369281669) (lf 15369281669)) (node (lf 122609439662223) (lf 8707610877302113878028) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846315731) (lf 9224480033421971603530) (lf 16846315731) (lf 16846315731)) (lf 711647910458277904)) (node (node (lf 65424633159703) (lf 141296371138568) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907539) (lf 137448483930126) (lf 65427317907539) (lf 65427317907539)) (lf 69827243499579) (lf 1134999473395925027)))) (node (node (node (node (lf 11074117765) (lf 119852807700515) (lf 11074117765) (lf 11074117765)) (node (lf 12416622761) (lf 1157532865769537548) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068487) (lf 909834881834975252) (lf 135804653068487) (lf 135804653068487)) (lf 2089087)) (node (node (lf 9731956871) (lf 9150404794865009737744) (lf 9731956871) (lf 9731956871)) (node (lf 117111747289221) (lf 1157554859894734918) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832803997) (lf 7453376408669798318116) (lf 14832803997) (lf 14832803997)) (lf 3309861)) (node (node (lf 14631026844) (lf 9371765743541136310324) (lf 14631026844) (lf 14631026844)) (node (lf 99740291179273090748661770) (lf 9076680864566774104072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642281) (lf 135253084520516) (lf 66528037642281) (lf 66528037642281)) (lf 3309923)) (node (node (lf 92919941079177) (lf 9372026965513663807564) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027432137) (lf 9076743917160580661260) (lf 14027432137) (lf 14027432137)) (node (lf 9298276040563618382004) (lf 9224480056511715786868) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 810731500307120152))) (node (node (node (lf 40133852274697) (lf 1144026463994478659) (lf 40133852274697) (lf 40133852274697)) (node (lf 2072765) (lf 1157560353694859278) (lf 2072765) (lf 2072765)) (node (lf 8120901705) (lf 1126015363751493652) (lf 8120901705) (lf 8120901705)) (lf 3187075)) (node (node (lf 82209907429036952849072136) (lf 9372080982320913285148) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 127008023060679) (lf 1157562557281550418) (lf 127008023060679) (lf 127008023060679)) (node (lf 14967038111) (lf 134151425392676) (lf 14967038111) (lf 14967038111)) (lf 3440961)) (node (node (lf 86441664369572614550765582) (lf 9371900852629469298742) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 114912724082885) (lf 9076743914961557405704) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742795) (lf 9076743949046417866822) (lf 7315742795) (lf 7315742795)) (lf 3539313)) (node (node (lf 1941693) (lf 9150666041026793046100) (lf 1941693) (lf 1941693)) (node (lf 1089988771796639938) (lf 9076473702282449567758) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 9372063017957968363734) (lf 1143997876691820568))) (node (node (node (lf 110511187435657) (lf 1135024762163740739) (lf 110511187435657) (lf 110511187435657)) (node (lf 96718788214909369626001440) (lf 1044923634303172630) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 12765570287955625001034) (lf 9076545764274534137878) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178761)) (node (node (lf 30238650343447) (lf 8855256902879259574312) (lf 30238650343447) (lf 30238650343447)) (node (lf 40136939708425) (lf 7453115184498247565320) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105553) (lf 111061815083046) (lf 2105553) (lf 2105553)) (lf 3244363)) (node (node (lf 1315079681179164706) (lf 1117009263874179130) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 8707854109071898132620) (lf 945832893064839180) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 111225898279994892218925104) (lf 8707908148962381332554) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3187075)) (node (node (lf 1982646) (lf 9372026973210245202010) (lf 1982646) (lf 1982646)) (node (lf 134705007206611) (lf 9076707889463073259534) (lf 134705007206611) (lf 134705007206611)) (lf 9445854497302812360920) (lf 1134993975838007326))) (node (node (node (lf 86321394720901) (lf 1144046255204073539) (lf 86321394720901) (lf 86321394720901)) (node (lf 1663171) (lf 17248337958) (lf 1663171) (lf 1663171)) (node (lf 1810525) (lf 115458787917846) (lf 1810525) (lf 1810525)) (lf 3277079)) (node (node (lf 963857191877664902) (lf 9298077839840896450600) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 128107668906181) (lf 7453160220494521352200) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 9002902928456405270596) (lf 16443613413) (lf 16443613413)) (lf 3424597)) (node (node (lf 1324087979945549858) (lf 9150512912042392404040) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 999913480378695822) (lf 107761535320076) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 68727597867093) (lf 129756465823826) (lf 68727597867093) (lf 68727597867093)) (lf 900799095143686160)) (node (node (lf 12819292327) (lf 1157533965012746248) (lf 12819292327) (lf 12819292327)) (node (lf 65426781003799) (lf 10066509844) (lf 65426781003799) (lf 65426781003799)) (lf 139654890217690) (lf 954862082686615587)))) (node (node (node (node (lf 9597689991) (lf 954873077803057219) (lf 9597689991) (lf 9597689991)) (node (lf 16711622825) (lf 1157554856002420748) (lf 16711622825) (lf 16711622825)) (node (lf 8191327264458147414166) (lf 13288128532) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1153061709118423230)) (node (node (lf 10671480967) (lf 9372026932528314974224) (lf 10671480967) (lf 10671480967)) (node (lf 7822338331541218279556) (lf 945866981079924810) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826911) (lf 9224263839749136498724) (lf 1826911) (lf 1826911)) (lf 3227943)) (node (node (lf 1286173) (lf 9298113875234985246772) (lf 1286173) (lf 1286173)) (node (lf 981897982156300482) (lf 108860778528776) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 128108608430249) (lf 9224480030123436720196) (lf 128108608430249) (lf 128108608430249)) (lf 3309929)) (node (node (lf 101716168319113) (lf 8043744299713359953998) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027399313) (lf 9076861010750892507148) (lf 14027399313) (lf 14027399313)) (lf 2023543) (lf 900803493190197272))) (node (node (node (lf 1188989886728896521) (lf 981897974504865827) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 4228309023) (lf 141300800765972) (lf 4228309023) (lf 4228309023)) (node (lf 14564384969) (lf 16375513108) (lf 14564384969) (lf 14564384969)) (lf 3252619)) (node (node (lf 720655664502898824) (lf 9371756724247253647390) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 118211393151111) (lf 1157560359734657128) (lf 118211393151111) (lf 118211393151111)) (node (lf 778329) (lf 7748515307749944885286) (lf 778329) (lf 778329)) (lf 3293509)) (node (node (lf 8191210140627843072142) (lf 9150666024534118629430) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 130305886871749) (lf 129751499767816) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 129755660517446) (lf 68727060930637) (lf 68727060930637)) (lf 3211639)) (node (node (lf 1564839) (lf 9372062998708729348180) (lf 1564839) (lf 1564839)) (node (lf 64327403610195) (lf 91268994875406) (lf 64327403610195) (lf 64327403610195)) (lf 9372058511608756486326) (lf 1080949679992627228))) (node (node (node (lf 7379382255801213173892) (lf 1080983764853276707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1548473) (lf 1157559254720086038) (lf 1548473) (lf 1548473)) (node (lf 138003542139083) (lf 9076680872263355498518) (lf 138003542139083) (lf 138003542139083)) (lf 3326221)) (node (node (lf 1252047977422454807) (lf 981877083783774248) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 99135164195684672269221896) (lf 78074452492296) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 194620672196642) (lf 9076743931454231822374) (lf 194620672196642) (lf 194620672196642)) (lf 3440973)) (node (node (lf 12148088997) (lf 1117010363385823290) (lf 12148088997) (lf 12148088997)) (node (lf 52232104501263) (lf 7748308127873434304524) (lf 52232104501263) (lf 52232104501263)) (node (lf 1153054011597586640) (lf 9224416983027188301898) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3416479)) (node (node (lf 93091568025198314593222676) (lf 9298276037806919712880) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834406084) (lf 115458251046926) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2056315) (lf 92362869375011))) (node (node (node (lf 112710479126669) (lf 1144050653250650147) (lf 112710479126669) (lf 112710479126669)) (node (lf 11953868503918762827842) (lf 909834885526011972) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6241869853) (lf 135249997512726) (lf 6241869853) (lf 6241869853)) (lf 3473689)) (node (node (lf 31337759301653) (lf 9150512894450206359592) (lf 31337759301653) (lf 31337759301653)) (node (lf 7969930299079227113608) (lf 90169080578056) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547813) (lf 111063828348996) (lf 16443547813) (lf 16443547813)) (lf 3318163)) (node (node (lf 127005875314855) (lf 8855419050058031251528) (lf 127005875314855) (lf 127005875314855)) (node (lf 7583965263) (lf 8560181039900245147660) (lf 7583965263) (lf 7583965263)) (node (lf 1675407239156768852) (lf 137453047332946) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 954842291477438480)) (node (node (lf 9076653869361651826838) (lf 1157552656710696968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151174) (lf 11006148628) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 68727732084845) (lf 1135006070465912884))))) (node (node (node (node (node (lf 1106053) (lf 1135007169977434147) (lf 1106053) (lf 1106053)) (node (lf 3825541145) (lf 1157562552315494408) (lf 3825541145) (lf 3825541145)) (node (lf 119311441649815) (lf 891803990382395412) (lf 119311441649815) (lf 119311441649815)) (lf 139105067245789)) (node (node (lf 13758603405) (lf 5756068777307456864272) (lf 13758603405) (lf 13758603405)) (node (lf 117111747322053) (lf 17248583748) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369885) (lf 9224119724561060380708) (lf 8389369885) (lf 8389369885)) (lf 3490077)) (node (node (lf 84628054252200188107194376) (lf 9298140890235679752232) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 43435877294091) (lf 7305793433487435923464) (lf 43435877294091) (lf 43435877294091)) (node (lf 15638257831) (lf 9002956971651933814852) (lf 15638257831) (lf 15638257831)) (lf 3490145)) (node (node (lf 57727112241189) (lf 9372026963314640552008) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965257) (lf 111060070252556) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028053) (lf 9076897090125446414440) (lf 139104933028053) (lf 139104933028053)) (lf 1116971880478695440))) (node (node (node (lf 11208351879) (lf 1144024264971190339) (lf 11208351879) (lf 11208351879)) (node (lf 4094074909) (lf 141296773791758) (lf 4094074909) (lf 4094074909)) (node (lf 1777753) (lf 1062960569982205972) (lf 1777753) (lf 1777753)) (lf 1056889)) (node (node (lf 1187857) (lf 9371765728147973521432) (lf 1187857) (lf 1187857)) (node (lf 47834058006599) (lf 1157560357721391178) (lf 47834058006599) (lf 47834058006599)) (node (lf 6375989279) (lf 9002920925262728740900) (lf 6375989279) (lf 6375989279)) (lf 3457321)) (node (node (lf 990895282853224588) (lf 9150485880549023481910) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 59928551710789) (lf 111059801817096) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579048063176) (lf 9002920943954426413126) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3285391)) (node (node (lf 1044928033423917192) (lf 9372026966613175435342) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1522266157712302146) (lf 891790796242714638) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 1684415537923154006) (lf 954846689523949592))) (node (node (node (lf 110512261111943) (lf 1080980466318344259) (lf 110512261111943) (lf 110512261111943)) (node (lf 1564831) (lf 141303619682324) (lf 1564831) (lf 1564831)) (node (lf 14564368537) (lf 7453223278585886048278) (lf 14564368537) (lf 14564368537)) (lf 3350935)) (node (node (lf 29139004497941) (lf 9371900839435329765406) (lf 29139004497941) (lf 29139004497941)) (node (lf 8486430125394151096454) (lf 17248993398) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1827025) (lf 7748524314949199642662) (lf 1827025) (lf 1827025)) (lf 3342663)) (node (node (lf 1319071) (lf 1080973869248479290) (lf 1319071) (lf 1319071)) (node (lf 130306155323589) (lf 9076897037348888281096) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177933) (lf 9224471024023693590598) (lf 16175177933) (lf 16175177933)) (lf 3375481)) (node (node (lf 7583703081) (lf 9150666042126304673878) (lf 7583703081) (lf 7583703081)) (node (lf 51132995510293) (lf 108861181181966) (lf 51132995510293) (lf 51132995510293)) (lf 113643749955258445950943288) (lf 954849988058570782))) (node (node (node (lf 1006739467) (lf 1144034160575987747) (lf 1006739467) (lf 1006739467)) (node (lf 1597507) (lf 17248321572) (lf 1597507) (lf 1597507)) (node (lf 138003676356811) (lf 8707773012386257649686) (lf 138003676356811) (lf 138003676356811)) (lf 3457297)) (node (node (lf 118208171548823) (lf 7600959370658021179432) (lf 118208171548823) (lf 118208171548823)) (node (lf 128106595147973) (lf 945830694041583624) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892547) (lf 9224434977634488516646) (lf 1892547) (lf 1892547)) (lf 3162451)) (node (node (lf 125905424130181) (lf 1117024657037197370) (lf 125905424130181) (lf 125905424130181)) (node (lf 122609439695047) (lf 90169349013516) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846348531) (lf 137452510462026) (lf 16846348531) (lf 16846348531)) (lf 119859854393379)) (node (node (lf 16443154597) (lf 141302814277665) (lf 16443154597) (lf 16443154597)) (node (lf 1098999269854716100) (lf 129751902421006) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 68727731871803) (lf 1080956277062393896)))) (node (node (node (node (lf 9463472261) (lf 109955995090979) (lf 9463472261) (lf 9463472261)) (node (lf 12416639145) (lf 1157515273583230988) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164807) (lf 1098969576328445972) (lf 135804116164807) (lf 135804116164807)) (lf 9445872513900345000124)) (node (node (lf 43432789811215) (lf 9371702673355143708688) (lf 43432789811215) (lf 43432789811215)) (node (lf 117111478853765) (lf 1157536168196784198) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832853149) (lf 107763145932836) (lf 14832853149) (lf 14832853149)) (lf 3195173)) (node (node (lf 972878685320454280) (lf 9298275998224501112872) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 50033081278475) (lf 8707745983091911983112) (lf 50033081278475) (lf 50033081278475)) (node (lf 1108013067185733798) (lf 129755526299716) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3195235)) (node (node (lf 89464347826477860678582280) (lf 9371900864724097204300) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027448521) (lf 8560235083095773691916) (lf 14027448521) (lf 14027448521)) (node (lf 134705544077493) (lf 135256305746036) (lf 134705544077493) (lf 134705544077493)) (lf 1143993478645571600))) (node (node (node (lf 13356032135) (lf 1117004865827602499) (lf 13356032135) (lf 13356032135)) (node (lf 12685058205) (lf 1157552657113350158) (lf 12685058205) (lf 12685058205)) (node (lf 5973385289) (lf 1126010965704917012) (lf 5973385289) (lf 5973385289)) (lf 2105593)) (node (node (lf 44531361882121) (lf 9371765730346996776988) (lf 44531361882121) (lf 44531361882121)) (node (lf 118211393167559) (lf 17248698450) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070879) (lf 127554355527716) (lf 14967070879) (lf 14967070879)) (lf 3391803)) (node (node (lf 10551816850933027094542) (lf 8855364996966898057270) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 100344827939109294114947140) (lf 8560235080896750436360) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052579047833768) (lf 8707809067571555745862) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457393)) (node (node (lf 1351821) (lf 9371909876321398472788) (lf 1351821) (lf 1351821)) (node (lf 133605361361107) (lf 1125977980355641358) (lf 133605361361107) (lf 133605361361107)) (lf 135805995245751) (lf 1116976278525206552))) (node (node (node (lf 110511187370117) (lf 1144030862041055267) (lf 110511187370117) (lf 110511187370117)) (node (lf 516145) (lf 1157516373765963798) (lf 516145) (lf 516145)) (node (lf 1794139) (lf 7305658333195195957270) (lf 1794139) (lf 1794139)) (lf 3514795)) (node (node (lf 1243022086335823893) (lf 7379517376979811090472) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 44535120453701) (lf 1157562559563251828) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105565) (lf 7748542329347709157414) (lf 2105565) (lf 2105565)) (lf 3457353)) (node (node (lf 303139) (lf 1080976068271767610) (lf 303139) (lf 303139)) (node (lf 130305886822541) (lf 9224011624975863758860) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 9002956974950468698186) (lf 1974385) (lf 1974385)) (lf 3473785)) (node (node (lf 16241836212) (lf 9372081014206750490710) (lf 16241836212) (lf 16241836212)) (node (lf 102762974726248130400518164) (lf 8560199055398266290190) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 136905775456473) (lf 1080950779504255006))) (node (node (node (lf 15944059559947) (lf 1135039055815114819) (lf 15944059559947) (lf 15944059559947)) (node (lf 680003) (lf 1157562554194542628) (lf 680003) (lf 680003)) (node (lf 16846119123) (lf 9224281846451064619030) (lf 16846119123) (lf 16846119123)) (lf 3293461)) (node (node (lf 100615985488007) (lf 9298059825442386935848) (lf 100615985488007) (lf 100615985488007)) (node (lf 128106595147913) (lf 1125974681820758024) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443580645) (lf 7453376426261984362564) (lf 16443580645) (lf 16443580645)) (lf 3293523)) (node (node (lf 1026919682362613892) (lf 1144050653250650170) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 999913480378728646) (lf 91268860657676) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 2056435) (lf 127557442535506) (lf 2056435) (lf 2056435)) (lf 756683906732064784)) (node (node (lf 12416639143) (lf 1157507576733286408) (lf 12416639143) (lf 12416639143)) (node (lf 52232641470487) (lf 9224470993237368012814) (lf 52232641470487) (lf 52232641470487)) (lf 13946306041455445885018) (lf 1134999473396146216)))) (node (node (node (node (lf 13221601413) (lf 131948912001059) (lf 13221601413) (lf 13221601413)) (node (lf 12416622745) (lf 945844441829752844) (lf 12416622745) (lf 12416622745)) (node (lf 122609976533143) (lf 13153894420) (lf 122609976533143) (lf 122609976533143)) (lf 14093889002893577273406)) (node (node (lf 10671497359) (lf 9371765723749927010320) (lf 10671497359) (lf 10671497359)) (node (lf 125907840311429) (lf 17248600134) (lf 125907840311429) (lf 125907840311429)) (node (lf 16980353229) (lf 7748524313849688014884) (lf 16980353229) (lf 16980353229)) (lf 3326245)) (node (node (lf 14631026844) (lf 9150503893848021368884) (lf 14631026844) (lf 14631026844)) (node (lf 99740291233316286277107722) (lf 9224254817156718952456) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129453998121) (lf 137452107808836) (lf 62129453998121) (lf 62129453998121)) (lf 3342691)) (node (node (lf 128104447402149) (lf 9298276018015710412876) (lf 128104447402149) (lf 128104447402149)) (node (lf 16174948557) (lf 9224317869750525509644) (lf 16174948557) (lf 16174948557)) (lf 9150688575524852891828) (lf 819738699561877528))) (node (node (node (lf 40134926016521) (lf 1144026468625399884) (lf 40134926016521) (lf 40134926016521)) (node (lf 16980091037) (lf 141297310679060) (lf 16980091037) (lf 16980091037)) (node (lf 8120901657) (lf 15570108436) (lf 8120901657) (lf 8120901657)) (lf 3195139)) (node (node (lf 82209907429036952849055752) (lf 6715371534432717832222) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 118210990497927) (lf 1157554862176436328) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114587343) (lf 135250937036836) (lf 17114587343) (lf 17114587343)) (lf 3547567)) (node (node (lf 10671546511) (lf 8855401025763917086774) (lf 10671546511) (lf 10671546511)) (node (lf 130306155323595) (lf 9224317867551502254088) (lf 130306155323595) (lf 130306155323595)) (node (lf 8255266891) (lf 9224317901636362715206) (lf 8255266891) (lf 8255266891)) (lf 3178869)) (node (node (lf 1941645) (lf 9298239993616737894484) (lf 1941645) (lf 1941645)) (node (lf 1089990970819895490) (lf 9224047654872394416142) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 9372063017957968363702) (lf 1143997876692082712))) (node (node (node (lf 110512261177481) (lf 1144031961552699427) (lf 110512261177481) (lf 110512261177481)) (node (lf 1564861) (lf 1157552657650221078) (lf 1564861) (lf 1564861)) (node (lf 121510733439179) (lf 7453367393773962166294) (lf 121510733439179) (lf 121510733439179)) (lf 3211529)) (node (node (lf 47830836387863) (lf 9150404808059149271080) (lf 47830836387863) (lf 47830836387863)) (node (lf 57729259986953) (lf 9224002615577585745928) (lf 57729259986953) (lf 57729259986953)) (node (lf 9445732885817342951584) (lf 9224281855247157641254) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3293515)) (node (node (lf 160531382312994) (lf 1135023662652096570) (lf 160531382312994) (lf 160531382312994)) (node (lf 8707854109071898083468) (lf 1044912086343385100) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140753663525096) (lf 127556905664586) (lf 140753663525096) (lf 140753663525096)) (lf 3219847)) (node (node (lf 1482805) (lf 9298276025712291807322) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 9224281842053018107918) (lf 134704470319301) (lf 134704470319301)) (lf 9445854497302812229816) (lf 1144001175226703902))) (node (node (node (lf 9731940485) (lf 1144046259834699888) (lf 9731940485) (lf 9731940485)) (node (lf 1728707) (lf 1157559255793827878) (lf 1728707) (lf 1728707)) (node (lf 6241869909) (lf 9224317875248083648534) (lf 6241869909) (lf 6241869909)) (lf 3326231)) (node (node (lf 963870386017198214) (lf 9371864816135868874792) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 128106595131529) (lf 7748308125674411048968) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 9224263857341322543172) (lf 15906676933) (lf 15906676933)) (lf 3359063)) (node (node (lf 161631833481250) (lf 8855401035659521736776) (lf 161631833481250) (lf 161631833481250)) (node (lf 1712209) (lf 9002893890470824935436) (lf 1712209) (lf 1712209)) (node (lf 68727597867061) (lf 9076861049233799479378) (lf 68727597867061) (lf 68727597867061)) (lf 918813493921603600)) (node (node (lf 12282290327) (lf 909801896485855240) (lf 12282290327) (lf 12282290327)) (node (lf 52232641372183) (lf 747687700647411732) (lf 52232641372183) (lf 52232641372183)) (lf 138555311407322) (lf 981883680853491747)))) (node (node (node (node (lf 10134560903) (lf 981894675969933379) (lf 10134560903) (lf 10134560903)) (node (lf 16711622809) (lf 17248124940) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571222) (lf 1098987168514752532) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153061708849987774)) (node (node (lf 113810124955783) (lf 9372062961325334003728) (lf 113810124955783) (lf 113810124955783)) (node (lf 8412634141899923931268) (lf 1157540566511796298) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376087639) (lf 7748542328248197529636) (lf 6376087639) (lf 6376087639)) (lf 3260711)) (node (node (lf 51129237020685) (lf 9372026952319524274228) (lf 51129237020685) (lf 51129237020685)) (node (lf 113263389532354) (lf 9224263824355973709832) (lf 113263389532354) (lf 113263389532354)) (node (lf 136904835899593) (lf 7748542346939895201862) (lf 136904835899593) (lf 136904835899593)) (lf 3342697)) (node (node (lf 128104447385737) (lf 9150548944137946316878) (lf 128104447385737) (lf 128104447385737)) (node (lf 16174948497) (lf 137448349712396) (lf 16174948497) (lf 16174948497)) (lf 69827109511255) (lf 918817891967852568))) (node (node (node (lf 1188989886728962057) (lf 1080977167783411779) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8523341879) (lf 141301337702420) (lf 8523341879) (lf 8523341879)) (node (lf 16711885015) (lf 16509747220) (lf 16711885015) (lf 16711885015)) (lf 3260675)) (node (node (lf 7674566190327676371080) (lf 7896026205547059920926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 127007486173319) (lf 1157562558757945448) (lf 127007486173319) (lf 127007486173319)) (node (lf 761937) (lf 107763280150566) (lf 761937) (lf 761937)) (lf 3342661)) (node (node (lf 270367) (lf 9372026953419035902006) (lf 270367) (lf 270367)) (node (lf 112713566560397) (lf 9224434961141814099976) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788193594314408012) (lf 134153707094086) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3228023)) (node (node (lf 1368207) (lf 9372081013107238862932) (lf 1368207) (lf 1368207)) (node (lf 64327135158341) (lf 9224119712466432475150) (lf 64327135158341) (lf 64327135158341)) (lf 2039929) (lf 1116978477548462108))) (node (node (node (lf 7379454313395251101828) (lf 1117012562409111587) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 2105533) (lf 1157560354231730198) (lf 2105533) (lf 2105533)) (node (lf 14832853195) (lf 7453376400973216923670) (lf 14832853195) (lf 14832853195)) (lf 3211535)) (node (node (lf 1252047979033067543) (lf 1080956277062320168) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 99135754527527676485877768) (lf 9224011622776840503304) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892581) (lf 9224317884044176670758) (lf 1892581) (lf 1892581)) (lf 3457357)) (node (node (lf 11342749829) (lf 1135024762163740730) (lf 11342749829) (lf 11342749829)) (node (lf 12322848423588720623686) (lf 9076473701182937939980) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16577896691) (lf 129755928952906) (lf 16577896691) (lf 16577896691)) (lf 3473789)) (node (node (lf 12416622757) (lf 9372063014101892137072) (lf 12416622757) (lf 12416622757)) (node (lf 990910679573217476) (lf 9002956941965119864846) (lf 990910679573217476) (lf 990910679573217476)) (lf 69827377979499) (lf 900812289283219496))) (node (node (node (lf 13758505101) (lf 1144050653250650179) (lf 13758505101) (lf 13758505101)) (node (lf 11953868503918762827842) (lf 1157536168062566468) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 8389369941) (lf 137449020801046) (lf 8389369941) (lf 8389369941)) (lf 3490073)) (node (node (lf 48929945346069) (lf 9298113868637915480104) (lf 48929945346069) (lf 48929945346069)) (node (lf 8560262142083443769480) (lf 9076536749378697986056) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 9002920942854914785348) (lf 15369543845) (lf 15369543845)) (lf 3375457)) (node (node (lf 15503646887) (lf 9150566955237920948296) (lf 15503646887) (lf 15503646887)) (node (lf 5436465169) (lf 108861046964236) (lf 5436465169) (lf 5436465169)) (node (lf 1675407239156768820) (lf 9224471030620763357266) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 963849490866397200)) (node (node (lf 3825655833) (lf 1157554855733985288) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 1098968476816801812) (lf 119311441748167) (lf 119311441748167)) (lf 114852675792889672658288700) (lf 900819985864613942))))))
set_option maxRecDepth 524288 in
private def p26285 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18bc4a086310c5a134c267854d02aa094c2188435126a24a414383de9ce707241c585549be308a4301425382aa18c4316854d0c56133c131825f1be2094c738c8af010e049a129cab10a7218ac31789410c6224fc31689430c42134c1318261090e08ac3018e570eb6094c104820b0c922364453872b021e155402c8387125137c6315862f128218b44a184d3099e15cc2ba8df09caf08ac24385cd0c061d2425fc75d0eb50556318862d0a9a2ac429c862b0c5e250449f89430c42133c131825f02aa236410481c71ce239cc2e687490e961924325875b0e5a155425f838b0c06225c115807f1cad39ce315862f12822034269826304c210d421b8929114e043c72d804f001939c6316862b0c5e25044a1826104be15cc2bb8915036207a2735c647112e00cc404c10f114d191e26a826300fe0312321c643050909f613e86438d7e37bc0ad41558c6218b42a68325156218ac404880d101618bc0c18e6b0ac616442c984eb07760f5c0eb815d0c8e141c53381550d1a1a5431a86430d321af4142817514e1191e5318a830c8e0552737c6951cdb1bf435e4e6b8c56098412f8e6b0d2f39a448a46478d2e191c1424e6b8c5618bc4a0862d128615dc5624ab1956218ac318893f0c5e250428989290a2a2364288880d0ae20744130815d0356399e0238e62956318ac318893f0c5e250428989290c5a399c558854d1cd60d3c1438e558c5a18ac4a1862f128224d42ba8e549cd718ac318893f0c5e250428a88d904c2097c7358e6982ba07a2558ce670c5618bc4a0862d1286134c26784f707ba24d42ba8ab11cd22a22735c62b0c5e25043168943122a15dc55884d3099e0f7454489351cd30f045234e678c5618c449f862f1282144c494851511b2144440684d509a613d473382fb0aca18bc316826109d6164c286815d0349399e318862d09ea1534315893f0c5e25042898929050e39962b285909cc701440064a49949217045204e6189ba1ae472fc7550e193956315825f099e098c09388af148e134c72a8e5b114e032449a83e11cbb15c40ea4e5b89a6098c130810b003e043a72ac62b101a133c131826104be00345238127115e39540f481cc9cb3133c131825f024d395e09388ae9cab18ac269826304c237140088935021e03244534e538ade0752728c4e103a9393e27e8dbb8aca36ea376c3a90c7f001437687270c7d393609b81149c9713542698017001e0c0232ac7550ca9392603a81269c0f1a8c70382aa9c8f10441654e45805a0b2a721c1d902b53906318862d0a9938fe31584b709ad38f60ae81a2859709cc1654e3b872a38ea714c24102f238a271dc28705f92856138838f095638d471584d70636110c151455d8c620e6c2ae4a13942628541324e39850e12441a94e378c62157271ac48909160a8a719c31b06e138c635982549c570e3c71584d69c5f09c41504e2d82ba06aa715c2e506e116ee13982b3001916e62dc84e50b7538a60fe8e278ad6074a712c64b0e951c1e327870709811b8638486e08ce71d5c3394e238eba1aaa710c1a9005e0bfa70fc4cb060129be27882a0941f14942ed4a0d845a05745078a0d04c929b65368a6f04c938760a58df709a6099270dc5250b21386627684ea9c2f08b41324e1589f213fc1a84e13851213aa6fbc14b02191bae6fb869a8d3b1b5437546618d3a1d0433043ef84ea0c8a1f5c3ef07d613023acc7630d590c161828330858709cc16147298e821d6237fc27105ce0b0a37bc56b09d50ff626083fd0dfe1d8c37b46e38e521d8c37147218eaa1c82708cdd102e523be38784dc8ceb1c9c33a48e189aa133c00f800d0026003c1ab48df84be006400b81ba8bbf05c4316862b04c2054c0c381a511e2177c47748db8c6218bc47088db0a26237a707c6fd0d8938366e08698938f18c431789c68c8f191c35f4e0b8c8e1a8a704c6a3055a381e32386c69c0b18e413586c30559380e1378dfa8cbf1d5c32f4e018c7e00126ffc013001924f6318862f0a2e146449e4dfd84de37f24e3c5170a32271a6fec3f11bf70ab41d48df98d8637de3ab86e88dab1d0436a4df5850a37ce35c86350c6718cc0024df187c224d26f7c6470d2d37ae6f582751bce37b62b784ea9bd718b43158de989c217ca6f3c62d0c5613942f94de58c6218b44ab4de384ea005c19f82a29bc309bc1d34ddf9b6a1b9a6eec01f00191bbe37e86ee8e271c4c26e4ddb89ba0e9c389c7131bb31c9c3764dd78c6218bc316862b13be15dc4f04dd585ce149a6e9c4dd0e1e18e434d81769ba3137434d87570e1d255e19e854c92ab18bc31689550aee255a6e7c62d0c5637362b685f29b97005c0064dc98196291a6e3c4df0c6218bc26a84d30a0a0bf42984dc589a6133c00c83e69b871c4c26e4dc18eaa1a326dfc26d0a6a18f26d0cda10da936f602180c29353168c4d44dbb8c5e18b40f385929b73369418c46d78dfa1b5a6dbc029001918f618b86d50c7a18ee31d80049b4b369436a4db58eaa1ae26d9c62f0c56103c2da4db189ba1c54320c6430c8200126d7c025001936b600e800c9b570ab46d4c6c30c7218de31b80049b4f1d5c3614da58c7a1c4638884dc9b4716d40fd841c9b431d043884d9f8eae1a6a547c26b04da2a3a6cec15102ed366e0fc850b0b6d0e8e13783a29b330e1c0e385170aa5365e13081790349) (q (ReplayFast.packedGroup 6 0x82c318893f04a224a42898435070e055426a84cf04be0d5c0dd827902a6057417088d90da6071c0c886510d511d7e315862f1282120c453820b0aa218c449f82511252144c21a838702aa18b44a1862109aa133c56185cd0a7a1d3c495864d0d9e191c170875f04f20d5a323c62b0906229c1288929006200d43238896890718ac2a881550906203426984cf07ce396c46f800c8aa31544277862f0c5a18c4128852709ca164c28385310ae60554315880d04c2097c71e815d006206ec007875f0e56229a3afc06d0c5618c449f862f128209444948513086a0e1c310820b0b9a1d2c325875f02861994457807b112e072405b475f80da18ac318893f0c5e250412889290a2610d431689430c42395c558853d112e01fc495472b9cb600322a8c62b0c6224fc316894302aa18bc4a082511252144c55b853d125615cc21a880d09a6098c130855100da01fc0438897115e2ac4105872a8aa318ac318893f0c5e250412889290a262904316894302aa2adc29e892b101a134c267826304c2097c0dd8127115e1544395c8a7021e1a5e470810a8aa3054c3158631127e18bc4a082511252144c21a86210416031c2e689150e9e057432688d90d4e071c01c8190890718ac318893f0c5e250412889290a2605543168943101a24d42ba848311be0a8453784fb1575120e316862b128618bc4a089350c6224fc12889290a26055426a84cf04c2097c241892b06ae01b4395855100fe021c44b88af1ce20824102869711b11cae26784d502aa18ac31689430c6224fc1288929090624ac1ab806d0c5e2504289880d04c201fc0428087112e22bc73882090416081446c88a7122a05740d5804500191546318862f0c5a13bc2c884e50a4d120e29e827b150909460aa862b0c5e2504318893f0c5a250c26a84d30aa200c4404892b0a7a094449a857515860ccc1808a8509de16442b18aad0782290a199c62f0c5a13ec732425189aa154401884d31caa0bfc28888c304f218ac318893f101224ac1c1862d128614f4241862f12821884130825f127601b419986db0dbe1924326872b0ebe155412881c70c0623642b985770d2d395646181550c5618c449f862d12862024495853d0aa200c4317894104c20b9c55b851511b206ac0d7893b8c56202449585510062135413180c51caa225a461c5510062134c26a82fd118618ac318893f0c5a250c404892b0a7a0554267826304c2290c08783df114e03ec52c841101ed230e3158631127e18b44a18809125614f42a8803102aa1324131826104be096c014802d056e04f470e8a591276230c06b88a6901318ac40488d90aa200c4269826304c239aa73bc02d00192a562b184ea90170a1c1f348098aa200c40aa862b09aa134c2678a950c8e225c4058357060201b40438511115e39c449a88091cf22ac2404c551006218ac317894109a6098c130843710112ac6316862b128608ac24381450c5e25043108ab09ce318b431589430456121c0a2862f128218842ba84311563173473d8748901718ac3168943152a1544018862f1282188426984cf04c6098412f8279050e24d42ba843108fe202c28885cd0e92192437983cf021e229c0648e70901718b43158943050e24d431789410aea0a242a8803104c206ac0ae859b158915460aa862b0c5e2504318893f0c5a250c26a84d304c2202c288851511b215444ff8301035614f427f892b02ba0a1c48a859b0aee280a2a8c62b0c6224fc31789411016145446c862d1286188473b805900ae229c44b814307162ac4495853d1caa01b405b86690c9e1ccc2a84e558c5618c449f862d128614f40aa8a1d00e239f2558c62b0c6224fc31789411016145446c8057112e01644538e7702aa13542678ab106ae0a1c1448e549cfb39644574e558c5618c449f862f1282145446c81550c5a097c0dd8e5502ba166a558c62b0c6224fc1c5814300da02dc33186490d0624cc04388ae926718b43158943090e08ac091480b82aa18ac318893f0c5a250c26a84cf101614f44958a9512662ac41ab806d00fe021c44b88af028a0724243822b04a6198c73dc6490d06048a54ac62b0c5e2504269826304c2082c73e8808926718ac3178941126a10c431689430aea18c449f880b0a7a24ac0aa862104be17343a5864b0cca24cc4fe86471406225c27781c90b36164412984e50376057429449338c5618bc4a08935086218b44a185750c4217343a7864d0d4e1d2c32586650c6224fc405853d1256055426a84cf04be39dc129835703760a2417b8153157606442cd815d11b1094e036807f112e0514129480b82aa18ac31789410c6224fc31689430c4227fc55b82ef05ee39dc499872d0c961d2c73e880b126a15d421885cc901718ac317894102aa27fc73e8ab705de0bdc5428a95059a202c1dd8e7b085a0aac740c2831cff36d43604e7d8412082c46c8059114d39ee0aa89ff156e0bbc17b862b0c6224fc73b89330e5a192c3a5862f1282188426984cf0b9a39e62b983e6926705543158631127e188426a84cf099215541c1837d071624ac499889706ae02e41ba4e77838e072446c8057112d39d6269826304c2043a558c1550c5618c449f862d12860a1c495853d13fe0bdc55b4253871602da0aac62b0c5e2504316894309a6133c558815509ee13b427a8abb0aea0f9c49a41558c56) (ReplayFast.packedGroup 6 0x279408788a9086e082c03b85cd11321d4c0e4838b016e194433548338c562314419862f0c56266413182610062134c462810f1152005c3ac81db114e23dc0d185070c5a266c01a89710a4202044588915123214ec2bb80c7148d245612f81db0c5620dc13081e91197159427548c583b609f412f81ba914f00c431584d509a6098c13088a7018a232a453c62b0062134c1318261021e22a4019883380ee22623acc1db04fa18bc31589990c62265412f81bb106623dc28a87591c96003c03b897113fa00dc44c47598c5e18ac4cc8631132a20cc47b85151482076c5318837001a1cac45488a714ae1d6407d801d13f9229e00f802b13fa061453947598c5618b44cd81db0c5e26643188995106623dc28a883712a2089439588a9086e082431084c904c6096c09e88c5117608e42e682210eb21d1a41ac03313f920ce0ed827d04be06ec315883704c206ac0d286398042164e007800c8a7718bc31684d3099e164c2ca856307bd08a601280c283b706bc0a9862f0c562664316899b0c62265426984cf04c6098412f81db0a2614544b888f70c72226429d814502ba24641148127116220cc08788a9018e2912419c205006201644548437018e041c0ee8e230cf11a9e26a84d304c2011c710464d805e06a229dc62b0c5e2664318899503b6145447b862d133615dc29d463989aa098c02b80c483b7076c32689150c5609f431789990c5a266c31884d509a6133c131826111ee14bc31c8575131e0f841f382f7018a043c44c88a9006627fc6e785fd140d18e648a86310c5e18ac4cc88f7041214bc0a986388c9b245431581530c5e2664318857303b623dc29782090c7318ac13184d304c218e444c864d0062229a326c6310c5626541c581c70c420644352864b0e5a154a31cc6310c5626540e3862f1332188426a8263018a00c402a819111521a9c21b864d0e9e17320edc62b03b614ee0ae8918832f13cc318862f0a0e065c29441db84fa18bc31589990c5a266c2bb81db1c9e2b0a0edce4f0c5618c44ca862d133614ec3178999040a08a42bb81d7122a13cc0a98833106a18840ed86ab0c921d242e68431086a263c4b88dc509ba05bc28e870f0c721a6c317862b133218b44cd8577122a13cc41986310a52060c0cb817314ed245613e862b0c5a266c55b8e4f157617f455f88d98ade18b431585f2918f1c3426e48c3885a1732321c06909ba368418a427d917a231c0eb862d0c6218ac41988350c5e26644cd899509aa134c26788c30aea263c0d88e4109be138427684f707ba190c2e0851312e20bec6d98a8b04fa29aa321ca630c862a0a465c899114f00cc45348c3918e18b4318862b106620d43178999132a230c0b5854c918f18b4318862b106620d431789991336265448c88bd0aee06c4461ca691c8213b427b8abb1512144c28a82811cde055a45ec6310c5a13d42a648bb8c5e18ac4cc862d1336098412f85730aee07a448c48af8d061d7433c48a7821e22a244fc57303d1225e01380c29123097c0068169001e06ea298c6310c5e2aec534819f0a5f14c426f852e816b07fc05a488f93ea27cc16989fc90b71734170880d8e9e198e39886ce8b3715942c945958b3613842ca41ff8aca075205ac0d302aa035404c80d90992098c12d80b50cc607fc09e4663859a18c4317862d0c56098412f88cd1192232c46385130aea032c5618a03157622f42768531033e07a20ffc0d302aa035406c8099016a0b34331862f0c56098412f81ff03d205a4006801d0052009c4ff89f513e213e40f682a1140a27cc2b585b705a6140c4fe46638c56134c264827304ee107442d41ff82aa034c06a80d9013202d440681ff0c5e18ac33189bd01962482331c2cd01a618ac31084d30992144c44786630aaa1cb432586cd0e960b8416f85cb07960a942ce8423135d223e318862f15862aec2768527111713940e8480d8c6218bc316862b099e098c130825f10ee27844ef89b90aea032c0648a03123e22cc00e81e9024e1d7e00a800c813318c431584c904c6096c1c3838906f6232444e89a7013204f205ac4d3099e0f9c13881ff0c6218ac26a84c904c6096c05a875f027a23240e381c91176222c06180c1001e2026020800c8ebf134c26783e704e218c431584d504c61d7c46481c9111602540068dcb002603123afc4d3099e0f9c13c86310c5e18ac32382e10d9e19343a7875f13be072404b889e8ebf134c26784c907ce09c4318862b0c42098412f85cd0b96167433189c91bae108c48f802903d2371400646638c5a18ac0e381c90cc615dc04b88a08cc718ac130825f012e2244734888e816b09e4264826304b6198c05a813c8cc718c4317862b0c422324465851305c21554366874d0e5902d613c86210c8e0b84366864b0e5a155405a464784e218c431582610a22198c28985190c8e2432331c51104e218c4317862b04c2277c28b89110c8f094c013800d0aa3006400981aa84a709840d281a904a300446d640b58116050c318862b0cca02d404b889c82ab18ac2a88631127e18bc4a082511252144c0aa862d1286098412f875f0aee2454129892b0a7a2adc0f484838c6218bc0b5815d0a61094e3158483114e050c318893f0c8e2024036808700fe22bc44b81c904a6198c324868312652026323862b0c5e250431689430ebe15dc48a8483114e))) (q (ReplayFast.packedGroup 6 0x3ae315863109aa098c05880c5113a02b432486830c5a27841158487028203ac143804500e2048a075c4d3099e393c1f340ad8c5618c40a080b10c5e277c26a82630cf21d24056891f01d622ac21b820b020a00c4062889d006624340ae862104c2097c0f481ab0ae614442e640eb89a6098c130810b0c5618bc31889df01d60824097890c81d718ac31880ad123e03ac4e4862b0c6218843a4862f13be10b4269826304c2097c0878933002224d40f485730b9904be131826109a6043c72d862b0c6221dc09a40eb8c5618c4359862d13c208ac0a0862f13be188407380ed01d623240aa8201047a095431586310d16050405884d509a6098c130810f049e2274060808b025d093e318862b10ee07144868135809a0032056c6b30d1619e4316862b0c6227841158141016218bc4ef862109aa098c10288b11156263c25e842d086a27244c3892101ce03b44648155047a095409a808b0182227405686310c56134c130824f038a02ac486813500b223240738df6815b18ac318862f13be263c21a8987085a272425e8679116222ac10286b30d1618b44f0822b028202c43108a0b01ce03b44648155047a095409a81c5015a243402c89e8931f18ac317863113be081431689e10aee18843a485cd0cf222c445584d304c609840878933126b013c02688a89267396c49948b1840a050421b80c702051d1e5248a468d5b18bc315850b03f2129e2b585b686ff18bc31683d70ac61642058c0b10c5618c443b800d002e005449a88ab0c5a278431789df09a6133c130825f06fe159435681d502f2129a356c017001e24d4318862f09aa134c3288e4b05fa141427785288ca7280c07d8a46894f18ac31880b110ee00343158631126a22ac31689e10c5e277c26a84d3099e098412f8015001e005c0d186511c960bf4282852909de0dfe1f381e9137222c448f412b89e2149a058c62b0c6202c449a88ab012a18ac317863113be082c21b862109aa1324131825b0186007c01180210086010409e88a90a5e232452b8a2f128204ac2ce85cb0e8e194c356862d0c5618c44f0896b044a0882058c25b01620074099c021038502c63158631113a24d445580b1130e00d450040b1816218ac318889d0c5e277c49a88ab041610dc0a1862d13c2188413086a70a22263c04580271332269c1bf809d1192129c4ca824f1c7a247c2bb85cd0e8e194c09949958c5618c449a88ab028601b44ca80b2933302844c749958c5618bc31889df041610dc31689e10c420984332864b0e9617342bb8e3d123d263e058895184b624ee0bd81c2870b001c318862b0c5e1324131826104b600b4014802f027a06a40d188c90a0a13cc49d8527139216ec06b89a7011e28a2058c62b0c62227400389351156050c036890d006607144a88651131e192c33280b701620dfc04589a70b760e124c7c1c5006618ac317863113be082c21b81430c421354269867b0d4a1d2c08280d312e20bfc288818f0b9605c42ce894092e3001c318862b0992098c12d85bb0052269c4f5813d011e23224a8c62b0c62227448681c5126a22ac019862f13be082c21b814300da18b44f0862109a61324131825b003a007c0118021027a23244a880b70cca192c33d874b020a250406b859d1392172420e857504fa26e24a8c62b0c621354264837f06ea269a4a0c6310c56134c264826104b6108c0fe893f939203640aa493b8c6218ac26a8263057a008c15b89a70186261c44e8035011e27aa1c2c62b0c62135413180c3113a134c264837f07120e144d38987008a0dc419f82fc926b396c49489338c6218ac495c877001924a6269826304c2003c087492184c60984269810a92330fcc4e448a78a2e229a48ac0ed1bed0496115812491e315dc6f8488f840a17323acc759111e29e416b8a82915318c431588a90a2623c2454c6310c5622a44c348f784c238b241ac5151069038e26984c904c6098412d80e31bee007409e41338d1204ca39ec7570e791d6644782d90eb123c628c890c83b7244c28981da91772a2c1938aa69153145447848a7806e27f244cc62d0c5618bc4f1863113c213542698301131a144c01a89fc906f18bc316862b13c6168c4e742d18c5a18ac264825b04c604f4466862f13c6188426a84d305f628bc5418a9314ae263409682d109821734712870281d318b4315862f13c618c44f084d509a6098c07480c3122600a428a82fd0a5e2ae23acc2d515251946318862f0a5e18ac4ef88ab121a261c28c81db807227f2022c045114e15cc462806d0eb214440ed862f0c56266431889950c4209843288e5b1152050c21b85cd0e96192c332883701d222640e4838b016e00c40bd81a2906f19443ac88a709de18c4317826104b614a42838503106e07f401281c2906f229c317875909de18c4294807789ca0752022c62b00ee20dc3178999041223dc022800c914f229c0ed862b0c5a266c03b88370c5e266426984cf04c2097c0f4872b07c22464454898f116315dc6e448a783b6097c1308571112f07a40e940e989aa098c1308041112e068a022c62f0c5626642698261041608044548155008a03a46fb483385ee0a7a3a9c6310c5e141c0cd85288ca301dc3158837001909f61d5811a80ef076c13e825f037620cc3ac851103b618bc31589990c62265431084d304c60984036800f1176) (q (ReplayFast.packedGroup 6 0x27841158487016221dc31789df0c42135426984cf0992098412d803101d626e40ee88ab086e082c08e80990ae6048c4628e3906aa0d4c4c3853907ae02d43018e570eb622a432487490b92167420f81fd139200840be83f507f60b245484123813202c412f81231c9e06ea091c325117a02660a0862d0c5618c44f08487045600c407589b90132048c0ee88ab0c5e277c21b820b023a031c48f887709a6133c130825f07ce07a400984ff024a0114216829e824b18b4315863113c2121c115803101d626e40ee88ab0c5e277c21b820b023a134c26780c7123e098412f83e7002607a4058887709aa098c1438125113a36b406040998c5618c401880eb13720774455862d13c2121c115862f13be10dc07180ad01a602c431084d509a6133c264826304b61a0c34386490c9e1b2c3b0812f0ae60f841f38279039623141438355130e14e4300896b0bce27541d589c901ae232404c813d0c8e0b820e5c62d0c5618c44f08487045600c407589b903ba22ac31789df086e082c08e84d3099e04bc2b980c7123e098412f81e907ce13fc00980b110ee0c9414f81cb085a0c947208a1c839718ac31888770c5a2784243822b006203ac4dc81dd115618bc4ef84370416047426984cf0ae60f9c13080c7123e097c0f484ff00260c9414f83e1016217f42168dcd144904be343864f0ec21a0c32487490c5618c401881dd115618b44f08487045618bc4ef843704160474063891f0162188412f85cd0c0614e40dd815d115212f405880e3099e135429c8355008a097c0dd8011085904760a0811c81d718ac317863113be18b44f080ad01a608ac24384d304c6098409740e3815a034c316862b0c62278411584870c5e277c269826304c2038c01880eb137204be09781218862050410580c9023b041c457812081d7038c318862b023a275423680ad09a6133c1ef80d30c6218ac43b84d30992098c130825b0026003400e8023027a107446489c901ae04ba071c6310c5603ac4dc825b04be098405680d31c3a04744ea846d10ee18bc26984cf01c6138427281cb0ca21a2c293800d035600641ef41cb8c6218ac07589b909aa098c05880c5113a04744ea846d10ea21dc16681cb13d227ec34b8071074e0034373828f0c6a27cc35c827e839718c431580eb1372038c31789df04b6097c13080ad01a63874455820b086e135413180b1018a227408e89d508da18b44f0822b090e050443b862109a6132407d80330242243434186490e9208f428885cd0b9615dc2ce891f083e072c49f423d89aa134c18086a7051e0032075c62b0c5e18c44ef825b04be098405680d31c3a22ac105843709aa098c05880c5113a18b44f0822b090e050431084d30aea032411e81210c921a1433c87490c96041c2e686f5006a14441e7898704f20c02071c62b0c62096c12f8261015a034c70e88ab09aa098c05880c5113a04744ea846d10ee134c26480eb001a1a2c34b8033121a1a9c1c2851d083a038c4e480d711911a5e315863109aa098c05880c5113a02b406984d313d225c40388e3b11891a2e315863104b6097c13080d31c3a22ac26a82630162031444e84d30992261c3288035070a27ec20e891913e903ae1dd862b0c62096c12f8261015a034c70e88ab09aa098c05880c5113a04744ea846d10ea093c4c3803513d227ec03883a7118a1b9c075863513e61ae4142424f89a6133c14783de823b113c08e811881c71324069825b04c604f4318862f0c56134c0718029004e22ac20e85b51281077605680d3124104be08588aa81d718c4315801305160a544c389b9025e093a056c62d0c5618c44f0822b090e18bc4ef862104c2097c05686490eb603ac0ee853911e2180c44f891e83bb02c412f81bb01d718b431880eb09f21534318862b0c5a278431789df045602b4324875b090e188407585390c0615d44dc857303ba134c267880a81d7077407580ad0c921bcc316862b0c62278424380b110ee18bc4ef84d509a6133c13182610d160d5c13c8287137215d421883cf01921a5c455468b81d607740228011016218c43158877085a3774505442d8c6218ac21644bd9c9e2882216c87700e22274021800c840b13fc15041dd81d60044315863110ee0774102815d123e031c39588aa840b03ac00886310c5621dc31789df115214bc6ee8a5683bb03ac26a8263016218ac318862d13c202b4324862f13be08ac355815303ba247c092889d018218ac31880eb003a00444954125814e04920eec577040a0772092c01102ba017c72d806481d702b4324862d0c5618c44f0862f13be04942b98577123e12f4216862b0c6202b4324823d01d626e225ec6310c5608f44dc84d504c602c4062889d09a6133c13084bd021e0f9c4558287008a01c434541258c6218ac0568649047a26e43ad86830c5a278411584870c42180c29c812501d612f2345c9e902ba00cc48644bd8c5618c4131826109a6043c45580c7123e057432841258c5618c426a82630162031444e862d13c2121c0a084cf024a01c44628357050e10b64c3824f8c5618c426a82630162031444e84d304c2043c4f68035115508f6315863109aa098c05880c5113a1d6c37986830c5a27841158487028218bc4ef8621099e15d421886030a7204bc09283cf00e209e41ab88c4825f18c431584d304c60984064810f1155) (ReplayFast.packedGroup 6 0x22b431789e30132098c26a84d301d2263435382ff122600a441a80c311410156316862b0c5e278c04c826309aa015472d88ad040203a4044898d018a1a9c450883512250806316862b0c5e278c02a8e5b115a082c45a85730132188413184c904b600c4011801f003a04f44668201131a144c0ed8a4114ae09e406480d701da26fc4e783ab0229080626a84d306fe0bea044c62b0c5a015472d88ad000e22d413184d509a60394074898d05fe0fac01480c3011103a6315862d1cb622b407282790c5e278c10585730132188413184d50a26076c520803501f622841148a5681cb18b4315826309aa134c1808899131a22843ac802901850156315862d01d2248c31789e3110a026413184d509a609840728055021e0c04456898d0a2627f401c89130356058c00640558c5618b431789e3110a026402a811f8a2614544c68e6312250156316862b110a164c100862d0c5618bc4f18055086e082c01888b5028215cc31085cd0ea21c2433f810501a61d2c3a6870301ca03b42b18a831482221426a84d30992048c50d82fb1526047c4c682cf09820b441fb8253139e366c21142018c5a18ac31789e30ae6015410584370c4217343a5874d0e5a0394541809909aa134c2678913038e04c40918a1b05f62a4c4c682cf0aaa14e41968357133504c6316862b110a164a02ac03101ca18b431588b5028215cc31789e30132188413184d509a60984456810b02620bec02a805902462284489806d03920e2c28a8209016e03b433484110e12273c3a888c2826318ac31680e9124615cc31789e3110a0264310898d070e144c21a81311226071c10485cd0e961d343968555026b14e444841318c5618b44568885026903b6316862b09a6133c1ef8601137d0396315862d01d2248c45a81410ae618bc4f180990c42098c269826104f207741fc898d070e144c21a8aab0b1e00c40ed82e1049a080410586c90da2250c45687630e12042c344875101a603b407285c5139e23341f681308b1f0264316862b0c5e278c289826309a6098408789fd115a00e447b891287f318ac31688b5110a1354269837f05fe372c09143eb83ba038c317862d0c56133c2648287067e26fc2c880c90ac228fc5258a3d08e6114c4ed437f8c5a18ac31789e306fe0f3e104820b12260164456437f85d200c40ee85730c5a18ac31789e30132188426984c9079e22b421b83eb0a2a244c02b88a103920e2c2c785c90b3a106c4e783f913360a1c4df80c9147e0dfc51d43f98282121403880b70cd6199c35b87310e1619f426083f90209163e04c838b039218b4315862f13c610dc0a0874b0ea21d3438486650cfe02dc08380710192266c14389be87d718b4315862f13c60f3c456843705d200c40ee81410ae6026431084d30992290455585cd01921d2c3a889bf0e9a1c2414387030cfe266c0828383090a034c1f5841d139d0f3e174803103ba050407185730c5a18ac31789e30132188402a80591142244c0e4838b0a2a2aac549837f157a171c2af874b0b221d341438665133601c405b437f8c5a18ac26984c90b3a0fc420d89ce83b70e1c289843510b503a6071862f0c5a075c2cd40e38c5a18ac44284fb09fa13bc32480e303b603a42c7892306fe22d4006862d0c5618bc4f1809909aa134c72d88ad018e29042898515131a244c023830086ff076c316862b110a01ec04388a1001a0f3c236832081d313f427780e303b618b431589bf01d2191a0edc62d0c5618bc4f1809904c2392c494800f131a22b40d581da81d313bc27e84fb0c5a18ac325802306fe03a4450464b8c5a18ac31789e31cb622b4105814309de13ec2b9809909aa134c17d898d0eb20e1c289801f003a290454183c705a1192627784fb0c5a18ac31789e30132135426984cf07be26fc30085130a2a26344898301008e0144323c62d0c5618d6442800c8c03290454183c1155514765498aab14ae0fcc4e744bd8b720492218c55f09de10b628184ea879f18b4315862f13c6026413184d50992098412d837f074e008400f801d034a0dc409e89131356233428a808f145d0e9e04c862d0c561354269826103560bfc4898385914e26321bfc62d0c5618bc4f1809904c6134c130802f005a008c0d2810d122620d4456423d84e6004c174829e83bb13ec1bf41258c5a18ac41b8125139d072e282830082fb18c431785050a5104be2af84ea824b036452f412384be133c131812701c609cc091850d1195048e139826104b61594275811303aa142408ec1fd026e070a075c4fb09d5038e12f84fd09ea06ea05ac27306d20c8a058c62d0c5617d2057c2e900bd02b604c862f0c5625bc28a88e4813318c431584cf04c6097c0588099024e22ca04cc0b10c5618c426a826304c2097c12d80ad01a602640628e1d113a22ac057804500e227a407d8a08815f18ac317863113be096c12f8261015a034c04c8e1d09aa02c4071862d13c202bc05a85750aee26e448f8e391cd2194205ac0af0c5618c412d825f04c202b406980991c3a194c45540af89aa02c407184cf06a60d5427b85390c5618bc31889df04b6097c13080ad01a6026470e88ab041610dc13180c5113a18b44f0822b090e050431084d3099215cc1bf86030eb6192438087490b92167420f89c907ea0fe450c89fb015e130204cc0e3015a034c316862b0c62)))) (q (q (ReplayFast.packedGroup 6 0x133c12f8127023e22d406480c7137e248c1f384ff012a01c44cd815d050e244c0be8384812b18b4315826104b627a40198a0d1225013e026862d0c56221400680950c5618b426a8263009e030c45084d3099e098412f810f024e22b445a81250032014c08fca0913da02a451340958c5a18ac08f84d504c6013c06188a109a6098408788ad025a00cc4898095148904b60278a00816f10dc1c581c9028a144c01a80b705c219ac35b86d2824b18ac316826304c2134c08788ad0086135426782fd07ce26344df8035019227b208fc04d0c5a18ac44280810019013e026862d0c5618bc4f188850132047c0274095808618b4315826104be22d40638e69124501fe021862d0c5618bc4f186ad0e8d014e021862d0c56098c267826104be049c0f488b5018e248a027c62d0c5618bc4f18053079e014c04a804f05ee01fc315862d006204b439a86b70d521cbc398874f0c5e278c3108125122601640cf88ad086e048c2e6412d813218842a94125831e05c4071407f8c5a18ac04c826309aa0e2c1c188a1133601fc060404f80a6025404c862d0c56188413184d509a6132417d804f0aa60e2c1be8383114226ac4cd80c1067e0dc2027c05300862aec04a80310c5a18ac31789e304c2097c39787350e621adc354804f115a016448982090322054c082ca4103d20764491404f8cfa1d3c4f38a930c5a18ac31789e30c42134c264820b086e172c082859d07f6034c0274095813218b431581c70392244c02b88a080a700c4021862d0c5618bc4f180990c4226341c38435012a22b40928abb148201d417086d10e121ccc2a98d990392244c02988a080eb010c316862b09a6133c13c83cb00e9049631786310a5e066c071c25b0385025604a80d30c5a18ac31789e3131a10d404c8387006218c431081430416041433f86810e121adc3a886d30b9a0b8413c80e30a5e067c091c0430c5a18ac31789e309a6133c130825f03d20f9c07bc9230af226fa071c62d0c5618bc4f186210416263421a8031012a034c0a1810501320e1c34086b70da60b7c38584d5099228bc07b84c106ba038a07bc0990c5a18ac4c68387006218bc4f1843501a6050c10581050d021adc36982e104f2188433f87090ea2173402184d3099e0f1403a40958c5a18ac4c680310086098c264825b027a233449088ad01ee2aec517809514ad03de315862d124222b44c680310c6218bc297819f024618b4315862f13c6082c02180990c42134c267826104be07a449180f703b6291c13c80cb00e9048e315862d124222b4264825b04c604f4466898d0062010c2988a4d012a28aa07bc62d0c56132412d8263027a23340ec8a37144e0256096809481c70dd44d54095827e18b4315862f13c610d404c8513070e010c31084d3099e132410580d7139e108c2ce85cb0e961d3c3a8874d0e621c2438186cf0cfe13041708107079209e403ac3e7137d013612d813304b6013402ac02f0385013604c862d0c5618bc4f1804d131a144c26a84c900ea28bc549805515420dc41ad89aa80eb0134318862f04b624ec29740558c5618b426a82630186228404c862f13c601344c68513000e221451789fd074e1d6405484ff053e0cfc50d404d812a096c026802b03850136316862b1356013445082630992096c09e88cd011e28c2026c26309aa36f2021c62d0c5618bc4f180990c4215cc02a8511009a396c456820b086e17343a5874d0e5a01d402188a10392038a04ac4d509920acc1ba40438c6218bc13184d50186010c020852e80eb01d4036862d0c5618bc4f18573009a396c456820b00aa144431084370b9a1d2c3a686650286026404580b3012a2282059c1c9071602ca03ac0990c5618b4026807511420724310862f13c615cc72d88ad0416015428884370b9a1d2c3a6872d01c70e2c2a9407584c61354062801d0181013e21189ce809b18b4315863500ea015428880e30ae618b4315862f13c6221404c86310c42004c29d804f131a14bc21a804d009222b4450820b0b9a1d2c3a6872d026a39ca027c62d0c56097c007801100aa14442b9862f13c60264310804f009622b4450820b086e17343a5874d0e5a39cc29c81ba80eb0154071862d0c5e098c26a84d3099e09840878075024a04c417e812302fa191c00a81a30aca07dc2c880f708220f7a098c0750262191a092c07509aa134c323812505fa04c61478332824b191c03a862d0c5618bc4f1857304c60984269810f115a082c02a85110c4210dc2e6874b0e9a1c0c0a180e3024605f400a81a30aca1ab42c8824f026204940bc894282630264316862b0c420abc1d589ab13b60df425084c108fa11e445a8083133503a6317862b0a0616d2044c55f0b6901d6317826100aa038c318852f0a4e141c6dd81a280ab18b4315862f13c6221404c826309a6133c130825f00aa049c04480e9021e22b4098898d0a2627f401a88a100ea0032098c62d0c56098c044825f099e015409388851c960032076c479060903a6044825f099e098c02a8131024d022613185730c5a18ac31789e301321884264825b1cb622b40a1820b011200c4011801f003a04f446680e9131a0e1c28981db1482295c13c80d705a203b44e783c704fa26fa074c089003e008c316862b0c5e278c04c84d509a6132417d804703ba244c20e85150a390226315862d1cb6) (q (ReplayFast.packedGroup 6 0x7f4012800d07ee0fe40b4854d06a60a541c144838eaa1a340ab447d9c820fe221bc2ad0d821d5435c8285150d0fe612f88df0376057c0088dc687ef139c00682611b96003c00a81a31b8d0806316862b040225621f6c9291cb10fae13583c982a2374a0bec4e70c5e094c0be88db078a145c28a894886ff00941bf43c7958e0fec52d43a7874e0f2454c43a7878e0e9a1e7c92d0b42267a1e4ca9107ea29421e3c3f107f6294a1c2c63107090f1611486310c5e063c2f188db12ce14644a3418f8c6218bc316818e874f2acc1f98a5e870b24044e38976845318bc3158099115208a428b898a870716440f4437f826e03e21aec13702350cb635e8280860b09ac6d542d18bca17ac01342cf8e260ea2150c6310c5e0a8449e89250a2a249a150c6310c5e235446b8513119d09f66e88174849f00446ee424d926e234c28a8938846f23ec47e851311cd08a6317862b11522442105c513120508265668ab303ba2a2a100c9c30bc627120c8c4e709ca098c267826104be096c0ea81fd004a04dc00681910149076e38b84dc83233924089418f93ba242c28c898482fb139c26a84d305f60bfc0b1c01d1bfd04d62f685e7004d04ce272826104b6075408d813703f9049e27384df002e0a7a092c1511c21019626784d307ce098412f81e90c5e28f45508aa714fe298455281d90796170448d406380ca001c03141238b0a1634275410d846602ca085c4ad0c3d041e13b811b077212d409e4105846e1842081c38d1c6503de1ca848b09ad039e0a580e7027903961ce80c0816705240934095802613c4419407f89ee0a7a03ac4f70545014e26184c706a9013621e84b1071e135a021c4410215009e12f8261099e134c131862b0c5a2214021802700a601d445683e701ca01344df8127116a033449181e900221caa03ac075009b0134029801d004e010c316862b110a291c0068011024501d601380430c5a18ac13184d3099e097c1f380e500e9014e01380430c5a18ac31789e304c6135426984cf04be039406288a1028a014c0698e75115a082c21b80950e9a19ec08183e700eb049c03f40538c5618b426a826301ca03144508145004e18bc4f1862109a6098408688ad041610dc44c8511012a1d343a5867b0b9a014c4c6803513e601d408340538c5618b4131826109a6043445680950e9a19ec26a80e5018a228401388990c5e278c21b820b028a18c417e85050166244c294803309e6014c08340b38c5618b426a826301ca0314450802704c2134c08688ad11320bf402680290c5e278c31084370416144404a874d0e96173444280f70166003207bc261037e068a059c0430c5a18ac31789e302c6371407b40958c5618b426a826301ca031445080271132144404c8145009a022c31086650e5a02cc04a8e7281cb0414026862d0c5622146d6804304c218ac31684d3004e133c1f389bf0c5e278c09985791246098c08788ad024a0414026888509aa003401480e505fa120a099c62b0c5a098c13084d3021e22b40218105009a22145018a4701f636bc52e4105804e003c00a812481d3159c2f9404f8902089c0904027804e010c316862b0c5e278c13184d509a6133c130825f0026005c00c8127018a07a408788b51142248c45680c7148e27b42bc8035137e0a3c4c640278c5a18ac442800d0c5618b41318261009a0094269801d021a22b4013804f025a13c444088830c6218bc12d810503d607f4281856b0a52149c0748183059a0fa409a817d0266293c07d89f082fb294407d89f4826b28e451d81339c0e05d2082c62b0c5a098c130804d004a134c00e810d115a013c096862f128612f4317862b09a6132420e84230ae2140c2db404f8c5a18ac31789e3110a026426a84d3009e04142898515131a244c73382fe820b18ac3168133009e013444284d509a6041400c8205001a007417f4133809a18b43158885026604145208019001a00740128e5b13fa295c07d88ac8267013c316862b0c5e278c442809909aa134c2898515131a244c17f828f008e003205bc29d054213dc1aa404f809a18b43158885005200340098019009d01fe4df80c91169013e316862b0c5e278c04c82610356244c28a8104809b18b4315862f13c60264130804f009a01fc05b812d145e144c28a898d122604c617481aa825b18c4317850502570b9c09540b7808601fc519804d024501fe026804f016e01fc17782e7024b010c316862b04c6134c267826104be07a4087812307ce248c4568125148d01fe05b804d009e010c316862b0c5e278c04c84d3099e098412f81e9020a248c28a891303560694174805900fe0f9c4568125819626fa05bc04d0c5a18ac31789e30132263428980b7024a04160218abb14c618b4315826104be0412092c0990c5a18ac4c683870c5e278c21a804f054a144c16f86d10e121d4402680430c621884130825f0a0a149c27881e90246223c49140b78c5a18ac4c6826309aa00c406188a1015202da04ac06d0c5a18ac26a84cf0a7239641ab88b500e2266a026c04d0c5a18ac442826309aa025445080c30022003204ac62d0c560254008804d0c69047e2b885091b650256026862d0c5622143af8094816f18ac316826304c2134c08788ad008618bc4f18099006a02dc501807513d90256315862d04c60984269810f115a054c02780430132) (ReplayFast.packedGroup 6 0x180e3128602862b09b418a431784da0c5a189c26d06250c661368318800b1ac400246198d6219da309c6b10cb910e637e84388c231bf4337460f8dfa1962306c7310dc9182e39886de8c031d3437a45eb8e9a1b322f3c75d0db517963ae86ae8bbf1d8c37d45db8e4e1ce22ecc7270cd9175e3a087228bab1d0432d45cd8eae1c622e4c7570cad171e3aa873689bb1c5426e44c18e0a13022e2c703098116e638084c088731be421c40058c8a00121d2c26f07490ea613783a88b3709c46e5417582a205d20b9c15102e50ab613582ac81cf12d4073458f81020432081c4ab0205042e315810a820b18b408240e5829a0392021c14b0085081600c820480ff09c403f407584e201d22c2c14f1c85156e0168e468ab309c471a4557842a38f22aac27114dd03160a680c4817f053405f40bd829a02f2061c14d01850a7e138829e81830534060431f84ea0c7a09ec1470279154e318855a8a6318c42ac44838c62155a14ec27105390a8e13882a2876b09dc1da43b384ee0eca21bc6291b310a6e138829a859309cc16442c584e60b12163c273058d0ede13b83b6877309dc1dc410f8296043a084c14b02110c7613a831c864309d419043f78c5a184a1f6c62f0bb50f26315861e878f18bc2ec43a78c5e175a1c2c62f0ba90e0e315861c865b18ac30d42fb8c561862154c62d0c210a9e316860e853318b430642918c5a182a04ac2710129095612a86b50e9a1a92144c4dd09061c32100c137014905fe13583f1052104763168acb14ce2b045438ac5148a17f41e581d91239038e1938dbe8117038c13b808b00ee15c42c784ea81c72364144808b01c6065c26484d5023a0dd4131825f04b605fc13a831f040206ec043808502260034015813c840301dc318862f09aa134c276833d0a4e1d4c17e417f899e132423984d308362b1c1c18a3081c7038c08ec1bf023a09d426984c90836022c03b86310c5e098412f825b074e163c0fe852909d607342b28e68823b133c264847309a6106c565817f0401022e54b808b023a1ab453a429188a637ea144c0770c5e18ac26984c90aa5022e0458164846f14c4317862b0709059e27b8de48117059c2b8811d14ea09dc26984c903aa07dc21183b5078e2ae408e8a7500ee13ac2aa81790115059e26984c9083609ac318862d09aa2ae4563817f046e170456285651c9e299c0a7816709ea13ec2cd8ac105f62a1c26e82d30e2a25ec4bb86fd0a7a0cb20b3c07702ce093e13a84ea846f18bc316862b139627342f1895c82cf177426784c908e6080208ec11d02cb2364565411d952e09ac1e483ed09c613840b880770c5e18ac12f825b023a16dc2da81eb07d2389c0b581c307ee36741ac86a1063e1bf42a486c503760aac042833f1b5a1d6208ec16515720fb41e4811d086e059c1f483ab046e09ac2718151049e137438787570d860ab4155835905ae0b4c18f8a01150e13dc470424f8b3606c427b8a67150e0b4c2ef423789c6135426982fb05120a442c2416782e20fb40b3811d09c613841da8555011608a4271862f158e167c11b82a7049e23b211bc3bb04d6138c26a84c9046e0dd4012800d05322a1c1698e810551059e271826102ce06920b2c11d07da138c270817109a61324130825b084607f41da81d10aaa059455c84c909a6108c1e3808a886f09ac1e483ed09c613841f78321076e0ee41ac832507760a4c1f48436883b145c46d43c9883a0fb472881eb0791107629b8aa281d318b431580e887db0fb403b862f0c56134c264856b0b6e16d40fd841d04ee13aa1e4ca8f079116ce3ab869b1b390fb608e827700ee094e2b884ea823b05c412984e904ea133c264826104b62364239811b023a0752129c4d30992106c0b8826104b6070c1d381fd04a50e9e09b8025022603d41f6800c84a713240b8825b0386094c269841b06fe0e9c55c8ac714b607b4126459b8a662b022c7c26104be138427984ef112d0fde03b862f0c5616dc2da81eb07d20fda2c6c14f0321161626a84d31bba0bfc14e416584c205940d2455589aa134c14682fa8aa715ac6d185b682cf06a40b38ddc85131354269828905f514ee45f808f112514c6317862b0a6226a40aa45318b3e1694498451d804237fa287c8c1011e2252273c5c10b5108de318823709ce146428a897289cf18c431789a50a2e25d2191c46d06450f3e393874282b7053c0ad4385879e268a0bfc385158d01de03b84e502fe075225ec59f158d08de318862f046d0936318862f04990fe60098ddc849f06240c38a01049e299a105c9050a2623aa045c62f04160fe203bc0770116038a1c1c4c909aa022c1ba8acb152e2a8c1c2835b07050e1654b83f1155d082e3178385138e082a23ec26b05510fe61c289790a2a23a20c8c15b02fb137472f868c80ef28c40df80771462139c014800d0a121394130825b03aa06440fe82bb014603d41f6811282ef18bc315809913b2145448441338c6218b404c89d30bc6258a03bcde7152e2b2c518813300ee16cc51881330a062ae453a815104d618bc31585b903d605dc35186b10e2e05f416884dc87ef09ac7048d9c870718b431589a1134617844ce42018c5a18ac100813512c217844af413389ce137c287819102660e0c050831b001a0fdc23e438389ce139426f86310c5e18b426a84cf04c2097c12d81d503a6))) (q (q (ReplayFast.packedGroup 6 0x1dc02a82c682ef04c416680770c6218bc2768526826305dc098812d011515260ec815882ef059c318862d09aa133c09884ed0eaa1532098cab902ce01dc318862f0c5a18ac26a84cf0a2205dc04581b1023e225c05881b7026215241a9854d09c216d42db83e91b2e02b45548ab5151a28941df83290502377c1d2454982ee022c139807709ee1bda0bdc1b10116059c03b84d5099209840d281ab037e05ec1748892826306dc0b38177112e02c404582730362144403b84d5099e098444c835309ee13ac2af8acf0a9204c405648998a2201dc318862f0c5a18ac2a688bd09c22b3c2db8d970159225e045811f099e13240748472912b133c26483ab08e5224e1b982c6906f022c03b84cf04be20dc16380b31123028c0894765877e1d92447c18702ae38340b9417782ee059231ec26d0c79221627a84ea90b7075c0e8468b82ce135426787551069169e137826d153e077455240ad8d1602b20bbc5a702ce18c431684d5099e098412f808b036206dc0bb883706a6153427088bd112d20de27b828b1c8105de1398055001902b6056813502ed1d2601185928d1718c4317862d0d1604d42f0896912da1454471468b8c5a04cc3458515120e178c46e468b8c5e18b44eb85e312c9169e2d381670c5e18b4315868b106e2a9a345c68b150e14dc2d3862f0c5a18ac3a488378b8226244c585e312911d260d8826d14d6053c26e8e6d05020ca40db8a228d17022c2a4c54909ee09cc2ee816700ee133c26484eb0d1611cc1d783b11c5e1c1600382c88b4f059c3828aa504da14dc2d3814f0e22231c36a8db50a921d2454484f71c820c941a7831700d228823a4c74905011c1604582730e09152609a862d0c561522382c4f50bba059c03b862d0c56133c26484eb0ac611cc34581350a911a2e316862b128a260c2f189808b4f06c45344549929a17844a5416782ce022a27cc68305590f9e34583ee85a317042d3416782ce2a1c267816709a620dc2b983e707ba216c27c80550a9220d4190844f04d201dc16888850e0a2aba168c077155e0efc382869514ce16140ad895505a2292a442c4dd029e299a1f3c1b710b6138402a883702ce21dc1b480770992096c1f382c9082204f4267825f08da02cc08a43e78ae60abc26984cf07ce0ed243bc2750645216e13a807704a618b4318854d064a20dc134857302ce09d403b84d3099e0f7455783bf050a1afc7368def09d615bc56581b114ce053c0ad84dd05a2255241bc8371589015612d802900a920de2b284f504ea01dc27548358c6218b43158de90a991c163778e6d077e20cc382828290670efc1d1480b80460b223b2ce6105051d8e0b481d28097012c06244bf897e16e23aec45307511d6622982ce8b5f16bc3ac464384da190a039c06700e5175603385d48eb700bc0d1475989a613242b8841e8eaf1a3c6cf81748eab06dc1a9475391de173428d47518be22b2a3a7c345063d1d363a689fd030e27c23a6c185031629ca3a5c00f00bd1d260a986310c5a0c94130825f0a9a138444b474784260f1a3a1c019053d1d0602c821b021d1ce627d83d905ca005c7174737818a029239aca5714aa0992399c441021d1cc61fa83a48e5f07b40ba472d88de1b32395c1eb1b391c9e13b800c8c7709b431d47239432285c1324719877e160a38bc5c10afd1c5600c84ff0aba0a7c1cb8e368e2709b4092470f877e303a34fc3cf0d3d1c361f882aa8e170eec384c44f1bc11c1e1d28705859a0fa416446cb89be0b1a356c505058d193e17b86ac8c7718ec36586d50c9d1c0e2b683b7076a0ffc231410b8bee17cc122810a8e03084c1d3464786b6191c23e46fd85a60a0237dc3d71c5d1be60f68c488deb13c4173829e8de713ec1eb82a28c9f0b343274663843a0e9a170c2e10cc61302231c45908c6135a372c017053d1b7e2fb83f704ae0f2236dc721118d1b4e27d829e82fb05f435746d19b821aba367c3d707691b362b683b88d9737cc14046c986b6383c15646c5872e14c2361c3910a611b06166829a8d7b0c6434e8de08d730f0c1d246b7805e1a8a35ac01305d238ba359c2e3058d1ac628282e7058d1abe0c281568d5b004c2aa46ab871a0a7a351c5050d451aa60f68d9c8d4b113c1ae460d8c1a1302351c2e705911a6e73086208d2f13c400b8555053e10ec24884d68d1b10fc1d3468b889e0ea232dc27109e213aa30bc2cd077638ba11fc5a90b4e188c11f865b0c2d1a2616b82aa8d0f07ac0c181808d0b17042c046498c921372341cdf907491a066da827e8cff0d34151467d848604f2039c0a900e50c161ad83048cf70b54155464f8c9e0b1a33cc3bf07862fe233bcc9107822ffa337c32707820a12336c18b02ad19ae1f48359059519a637786948bab02a431d85d500e5199e2b781f703a91996138800c81d709c42b080ea8cbb1cf42d4465b8e0e1d9232cc4ff0545195e27f80190545194e13780048ca30c9c142464f86b20c52325c56f03a5192637783a48c8f0c541668325053d19166ef82848c6b09cc73b405d85d2008c02e4621864e0a0230fc35b055902de13880b68903083c714412189020482057c013015d187610a8e168c3718bc507428584d20a122e5c6270b95185e311861684ff09a413f428384d20a0a140c2690501055e0a78156855709ac1554159829e05622ffc6250bfd) (ReplayFast.packedGroup 6 0x18ac2b585b482c310441dc410784c2003c72581ab04510266130825f04b602641958a13064e0262028c16b02c2014204cc065150a0ca450e405182d6026429082610356014435384e3001902660838aa3013213cc0b5808b083a01dc1638359051213c427784a703061384316862b158a299c5438157064e1a5434886d70bae0c4c2a1844f0bfa1d42144c09909e6129c136816b03060194532814f051106966e08158813313d427e816b020e135426481a501160dcc04c41a584c206fc0d244f582d605840b58261034a06ac01080650a02097c2cd81ba894f019429a8ac08763175c2a043af805e06020bec7e90ea505ae08384e100ca18b431584d5099e2a8c56083af157205ac56383b109fe13f470a8a87158a0c9c1e285fd02fa2b2a1e2c6310c5e18b44c988f50a2a265a1d8ca6702d62b1c1d88acb029e18bc03b862b09c216d41f480651582041c551853504da022c3ac8208876318ac27081070c5a05f644b85f082d7019456084e10c5a18ac0b584fb158a05f40b58065020e2a8c1d78ac10a6a2ae413684ff14ce053c46385c709f62b1438b81d9148905f62fe817c82d70ebc55c80651582041c551853504da18c4317862d09aa133c5438351064e0ec427e8ac50b8220b44cb88f31322231c28b8db504fe05ac2bd89168763041c551806515822a1c1d7853504da18bc3168a670a02053c4638db50ca20eec2ca81d70b190ebe2788a870c6218bc29782cd09e6299c0838aa300ca2b0419382811cda053c29a826d09b905f62f98aca820f01941d7826f01162b0446c8acb0a66041c533814f0762008c0178a0102fa29d21d8c10714ce053c1e283af11b22b2c0328ac10a6609bc318862f076213c4277852f150e2b1416687648763041c533814f00ca097c0dd83af11b22b2c560853304de138c55c88c71b8219b42c98a00820f0f1446c8acb00ca2b041d7810709a6133c27f84fd09e60f741d8441d84c2008c3ad43c582c2299c0a7806503060ebc46c8acb158214cc1378288876318c4317862d150e2b1455c83bf0bfa26dc4dd851511fd0ebe0838aae859f0fd41674323803a1c9a18ac0210019041e083826388da0c82083c323020e0da4045410789c20c8c18d831504c6096c083432389c60c8a08ec1e902390e8e19f831e862b0c54208808a862b138423683b884132b1c08f8aae80ab01540b24135805e0b22099c0770c5e18ac25340ad80ee02b2098c5af09d501860108011032a0182056c27309d5026603b8261058e008c32640898ada13aa02ac2cd00ca18c426a84cf00aa02640bb8533026a178c2f085fd015a04c40448351129d022603b86310b4e04cc18a885d09ba1b5c0448aa50c7a0c4c0358359041228ca044c5a70c62217426e86d71b8637641dd827900ee077404483e907462a7c31e831300d60d645168209811600a41634089813201dc318862f0c5627042cf80891bc2082218ac5dd099e1324239818f83ba2b12099c06509aa133c717829b002e0d52098c6310c5e259a056c177026a17f402a80990bc2177416680650c6218bc19280ad13a204c426784c908e618bc318886b00ee13ac318862f075e158c0c789b48263237c14f40ad826a015404c85e10bba133c2648131015a11cc09940ad8a320c940bb81350bfa015404c85e10bc6177416685110c6218bc31688db026602b445d859f12b60ec444a859112a6063e13d8a888263177426784c9026604c4239413580aa1774318862d099e13240c7847313a604d44b4418f8c5a18bc318805513ba21c4436886f059a063c0bb85330a2201dc09884eb0ac6231c390853f064a02b445d85c1154a0c9c544417b87d20ea202acaa3059a145c29b808b00ee13542648055058e0dcc38981bf14e905de0328ac082cf114c5574131823e022a058c6db0a8502b614f82610aa10196318862d09aa133c0b38131059a05dc0568aa111b22aa4032854d036e0d4c0bd822911260f142f1841c80cb02b40b388d9155205dc55081310c5e18b431584d3099e13dc27a8a7f154a019454f83dd077e02c418a8513137617844de43158c6218b404c85e1136d02c6056816709ee29fc27a8aa500ca2a7c1df84cf09a60f7446c84c908e605dc55081310c6218bc4d98513136101960458167015a05dc27b81b109ea047c03240af804602ba056c0b1062a13dc045807702620b3402a82c909aa1d540b384c906e60d641398177099e06c40bd8e4109d60c941a7868b0c861d2c53180ad076211ca3a5c08b09aa1d540b384c906e6015418a8177037e026c0bd80af01621d340a7826d0511190e130825f04b629b4512814f0c851a2e27b8e41069e01dc27584d30992159c2b6841f106e36ba058c315011601dc09882cd00aa0b2426a875502ce13241b982730c5a18ac2698537159606dc05880e90be620dc1d88daf083d0c5618a85370d162b2a18ac1b114ce022c26a875502ce13241b981bf113209b40a7831503b629c4705889c862b022c26a875502ce13241b981bf02ee226409882d9036209840d28893059a08a41ac826d029e1c440ed86d51c161d2c18a8319064a0ca42f08835036e28923a5c08b00aa13543aa816709920dcc0df8177113206c413081a5013604c41668069113a28443a589f0913b061c0b9489982ee2ae2449c2cd0c5e18b40c785170a26243a3aac131059a)) (q (ReplayFast.packedGroup 6 0xc8234cc1e1039d143e12b82490a1d1a5e1378dda8d17141417384f10a551a1e70286e88bff0efc2ff88328cb313bc465414d878209fa0a3c14d028e19360148369014902c62fe80b08aa30e4c2a84643842a08340c04631826e0d74317c1130c5b123c059442585de008c1634421884a1314210462b841e05e40d44621897604f230ec26904da33ba30dc44308760b222ffcddf050517ce1b4831e8bdb09cc15784f30e86124410245df887e0e122a0c6550079118e1f983a487ef0e4471b40e584820834000406189fe05ba02dc0210022016c10b821108c605ba02dc05b01ca01821e4c29907ee130c24683c90bf10c0618082c886671504199848d055116c61ca8e1f06ad16be15485988b4f06b42c9c1bd00890e0e1248382825f13f40974177892e05da2a8c09b0181150640b88730bc621b229dc5e30bda218a290c1af03620d5a288c449088a0812287c5f50bf215841fb44558bbe1152280c4b7048a0cb226dc4db063d13d62548077087a10ec10244f3809a12c4102843b00ed136e00c84ff0cb20c843a18443095612241c7807689af0c7c1f782c705960f1625483c489ab114c35e44bf897e17fa269c4531bc1133e24c80b2833b00440ce816e84b700bc12d439b8736154a25ec011032a12f2264c49100ed12f6116816e894f00bc165446389be0602225c38d06e5107625b83c887bb086c079403f81f600fa1b8c45306e109562258740840f08cc089418d829e0544019820704aa06321e2c43d01d10dc618c869d07510d3e0db80b28667217443985ed102d0c5e3e985e30fad0c4e19d82e500ed03c612180f1054312d409e4289855e0dc20a5c14d0296008400882888293051c0a481128513065402d427f84f60a120b2c50902c909f6192828484f7377c6f04265830a05cc368869884c315c41da425f8722154a12dc50d058d094e26d84d90c6d093621d8237896201da114c26d1b71082e2d68700841310fc1e341dd882615a41da4197843a186a0c7c4b3048a16c4196417d867a0c7a0bbc2350a960aa20b5c44d043e043a0b2c02d08320b2a0aac2f50a5904ce235832082630d3c372412d8f3e1e6c13d87a4823f122c24883b68003000470b411d80021a5a083c0010e0503de000846281d3000407b404d8002013206dc0011429022e000861c810b000471540778002135a022c265000300046f5804480cb0c941ac831e808b096c02281c30002022c13a836900520c7c042800c808b022c0178001008a09d4032807709aa134c12f800d0ae2159406d88df0376065c008815f0602060416481f70b5d036e03284d3099e098412f8017002a0f7408e40d780ce1902042c06511be1354267808506ad02b63348de080ab09a46d8405186aa005c1a8400180020592022c08b00a202b2013c5cd0e7a146c34385a880030004045812d150e000455181770c5e18c403b80510a4e009c166853704da299c310814f1cc1009e0bb808b000204b4028863100ee18bc29382cd1546065c29b826d150e29d40a8869a8017054413e400180ca2b04045800b023e0144139807701ae000454a8acc8003009c06b800b157201940288055154614dc136862f0c5a13542678ac503ba158c2c88351150e0eec193827f008a1aec73685e10daa13740008316804f035c045800b023e2ae455185370c6218bc316826104b6009c06d886d10f2167c2d0851510a6201c3f6841102f207f206dc08b04e62a8c028807701b60c9c0c78a951511036e551826d09ba39b40c7805100aa0a0454340d78bfa022c0058ab907422a8c29b826d0c5e18b410485c110f2370c2ed871703ae02662b881d280172ae40328ac10016014402a8099099e177426484731546019426a8261002e003c00a80d7020e0d440d584530bc2036c1e2400b899e1774264847301d22abc55185370c5a002c0a7886314ce17f47278ac48017022c0058aa304da014403b8dc30e22059c6ec86d507760ea41f482cb06b20c4c192832705462a1a04cc4cf0bba13242398aa300ca13541aa80e902622b0403284d5099e0d5455185370c6218b40998099065605540b388630a7a21720b3c26d1bb505561dd833314420f0c50441338a6e20a431e8069143d04c629b826d00ca098412f825b155a1c8c034832b062e20a46d240e982ce2a8a06dc065155a0c9c54040d986b205ec16540d78c6218bc1308e4b001e00544bf897d03561454105400b8116002c0178a748017014403b86310c5e002c294808b00522542005c08b02e22a8c26a84d30992098412d802d004600a46fb813d018606a400582cd05660adc0b581fd01d2036451489eb146a06240f688b711a6035c45240d984c2096c0b8816b03fa036412680db031228140f689ee81b722e447c808f11190366130825b02e207f42698df704da0194317813101b229644f78a5f0a6a06242d1817c81b307b406d80d9140a062445141318c6218bc098892f11a21454498413182aa18bc25e850e81d3098412d817102d607f4264813d0c5e097c5178735157a08dc0f681550a76167c287400b80520544551826d0452047c0b583e9001628bc55580e900d62afc22986ec801705c4016822902d6098401181a90016014403b813302620a82099c1eb026508a6016800b00a201dc26984c90452094c20f42298052132403b84d506e60b0a0b5c0770c5e) (ReplayFast.packedGroup 6 0x6dc298493d8166046249dc563076a001c27d892e9273158c1db49378482011249ac449070924ce21d82369263122421d84a900ed24be71782a3078a0eda496c4b106e51326717829f08761322495c4af023124a619f829e924f0f045fe4925987e10c461e412f8a1204ba267c5d117f9020e04184ce8bab053c2ea492384d619020c6c1c503190bb613a8dec84ef1414176408984ee022202ec01300b91b3e2b186ce912b141444a42ef8a0a0bba31fc5090c7d02e600780b9003a017a490c11b123b091c0e148ab923a11a4455409f813e046a48fc44f02352476455845f0671246e13a800c914309cc6db45f18c0a17c2032c0650501205e283819b11411a0634086e68d7f0f041df8c2a828f00a40a3459387e220a41ac84f8897b1bc435f83bf102d052e25e814b0b25059e1348166923316a416689178b7e14b213dc45304f5194670586a884f709ec328491387e20e92488c6bf0de2205a127c56b0a06093a384c3c10e11243e6a1890d8a6e3492485c1511213053c642470984d21c22322c3c106d217cc1f78325089e1914353490781f6037a482cd5f0a6e362a481cc410a6e30a2383c3bf0e0d24061df869685b339b416c46eb98fe14dc63445d18782205a176c2ed0ba2149a33ac6a907ea1baa070c67501c123fe3908301098a0dca47ec5331acd0bae175853091f7190c00048f98b321644104c2190411203640682de81a303ec06848f7881e0b2a47ac36d06ca01da479c471024101560a7805491e311c419048ed830e055a475c2691be922ae1f788ab0641051e1b4814709ad23a673686ef0e0f1c1c14148e787ea0cca472c3ef11c60c7a306c60d06bd238e18d825b078a129a470c4050591237e1e18de08c170fcc13584dd1c1e1bbc45b83a9061e36c2260c60b098123762f586dc89df13bc6ac84f119fd13be27784fb19f5236e1df8332916309ac6d488b091a70f0446947099bea001419286f10e120c820c8c1d90321236623883ee8eaf1d5c0ac46fd85a61b1c35f847d00ca1bf246bc5331a2d23560c3869502ad21c61ac887091a70efc61c48d18d8e1bc443645d787e6175c45848cf90522ff2466ccb10a6632e2186c18b0619175e6fc83a88a7f175c29f45d983b20f0c2ec48938f360dd2405c80b1125232e3348548919303ec0ec83c30316176606885d90a9123166f785489187110408448c185aa11f245fc4c3099a0dba453c8a70a9122f60c3818b160522ee2998d74917314cc69e48b787e60ab245ac3bf0782307a438c3f310e11a1e1f9868708c520a61e0882891670f0416982831cfe22c61f982aa915f09040e14339867201dc1b0831e915b138412081d491570d9c19c48a984320fb2453c60f0d2917fe16a85fe914b056c2a185d70d21228e1208e5c905b090400047138d8e0aaa19cc33910590f7627084df07fe186c1da423787de1c4c11b41f3805607cc1ee8180914300840c04199804206640c041918a66064244fc2470279227624682908b03176c2c04817850a205c6f0466f84d214d4730866e8ca708741f6430b87e20cca0b3c4dd03b639b40b382850616194a44cc6950a91225e22e8320912b00b417684070591224e34a8158911b1224248832090e7061c34fc1ed02ea1a7c2734871889e380a436c2ad07cf0d641f3486b801e377241bc2d30d0509362358133049a0fba41ac48900ed1bae37583a485df008c17782c88c7f10641f2c02d05910f8e1f284cb07c50c360ac85790a3506460a7826903210c26184830d0c7d20ce22985370d2d09f62278e6d04fa0c82416c34300ed20a618f83ef064a113c13f4817889e0c941904649877e0e9437486e71b4e36d414280650559191e0358646866709bc32443058bba0cca0cac06b060906360a2818c80b7065402d45ed89fe17b227ac27109e913ce13884f286270b8c189480b829e19023cdc38d0f351c8e13587228d370cf434d425380ce094a0aac4f102a903b61bc80ec8f3f13dc3cf474b8ae20ee235dc2f50d75162e119874a897711142c544a78a1a129a212c5050849092e12584ba8c43092c31041358a1a04d230ec26b0c39065e22481968a2309c4288420b887e082a098c4f702611d0e27f87428b1f12542c7410589360412341c3bf0e1a0fc434142d985b20a0a3f4c39301811f5e11a849305511f4e139850d09d51e7e19e823c8f371334268838f053e0a7427d83e08ecb0f0c34b475b87f60aaa301c5650b2d172e21a85130b95171e24682a68407050c1018e308b070e3c18f4487890e180a2b3c5c70b05009e2e08026883b17dc2fa856708391d662b4840f077104861a28320806700cc09040b18a6602c22d5c5ab09d516262c483ec8eab0cfc00b83a3064217cc06d829e8ea708340fe475187e21ae233cc61b00ed19de33c86768c7f18fc6f043018e420c023a6c217088e043a3a5c087099d162e10c858b07d90f6e1ec83db00ed1d0619e83208e6b1bc41d4472382a20012390c2c9071e0b2a389c321071a0fba388c33704c51c0e009829c8e03122c1aa46ed8b9a1a3a372c2e9101512ee25d832c8db70704022467f802e19fa36ac1d30da308340ea46cd867e0c720e5c4c5098e0b2c0e582c48d7b0b94717424d871a15b408f856d0d9a09341db46bb87a21552353c3c11bc1081613882048bb31764349469d801e36b234dc17d0956))))) (q (q (q (ReplayFast.packedGroup 6 0x5ce14a83b68127024c33081728c430614405460b85ce15522f2c0050de1139e0028712879f139c1e782a681af11f400286c6806700cc06b412d806604b2071c03301c50c2e019830a8bc700cc46d41678066059a2d0c0330e1115de01988328aaf00cc473453b80662402167c033059d1486019860a8a2300cc45844dd8066248a24dc0330cdd12060198764816300cc058430980660c221efc0331b610656019819487ab00cc34b4229806608a2199c03306650d3e019863c862f00cc31d4305806618da17ec0330c650bee0198e0083b700cc0ed42a78066370a125c033118d091601984dc848700cc47740058066001211dc2751b5908e60198640844b00cc47542238ad60742110c511032e0b9c4548060842f0ba417381a88087086c021420d888e0422027c733009d07f6278852c83e712c420f41e783f239720f1c5db0e35073e120825904ae07fc0f441c987be1b4c1f0407d873201f424c8354832715940f381d2831b08bc059415187aa24e20a7c211122904b61378640822315940e940c78a0a13aa024c489095a01da019c149009215bc06380330daa1b6a019c0c7009200cc227856f0bf20524088812d039e0914022412d82220124019844f0ade17e40a4824900010446088825903850446024856f0066113c2fc86670c42046a063c0490ade00cc22782350bed025e33c8374809f00ac07940498066113c0a4811b018e01240f1824300010126019844f0232031c117811b012e053c0a882590daa083410a821703c21394270856b0ae2092c2c58321022206fc03d8181027a001c01780210986131c26282a701660f840db82a303260bf4096804918062c0407d8c4c809312d40a7804f009104466438c8308a63202063c033089e046408d80970292053c0a88099039a090c119804503de07c46438c8308a632041f784b9014604f204bc033089e05440f9825903be057c08d86d503fa02640e481cd1c4e1594108820f04960184063811107c6025c42587f50ef61e9440887e1109e1894111823b0319018600c806083fb00cc2278119035a041424d834e83e700cc2278149023606b40f182430089078e019844f023605240e68247000103a62b883b681ab223449940ab83de00ac0f980e91115013e6248cb707f6326a024c85310ae178c40940419cba1d4c04c403382a201040198049009e242402080330092013c0a4814f037a078c02281ef044a1b54729807b039a15ac05585c7042e08641108239197207f42fe80d48473053c65a42218082078c0198113091e02cc0db8049009e053c65840d5829e220440387b110f2035411042258aca1a62110c5a1189507f618b87c483c700cc1034193829e322c64983e31922323433b85fd1095013e0a4804f037a057c0d6804482bf077c04ec1ef0399013e04e814902a2013c04c81cd03a606b412084e10aca06bc2e381c9008a1204108819d02de02f400c83e302221fd43e387e11022212c3bd87a5044608e4312818c809f078c0274111822232f466083c318090446088870f181104461e583c119b502760a4856f0c9607540ef882c809300cc02081bf013a242c0a4804881d307c410b80f2813b07040df809d0392242a04ec1c11c4e07340df81fd04ba242c027c1af0c5d00ce020814902a212bc1238193037e0274051809702be06b40e486db03be1b540888099039a192c713848109ca13842b280ab042608440b7819d0b8e00640d883e304060b2c110803301d211cc266853105fa013c1128cea81d300cc04c8221036205240d68151063e117c29080e9072e013c1128c11198620a466f422584760c1431485e30ff61e243d887ed04460632027c80f10321e643b987b910221fcc3ee8037009d00ce440881b0f1a1f0c3f8887d0f6a213c11280328443132c26884730a420c7a101c421083e10f416341c9829206b402281df038f07c40e64193848e0104257813d123a01ee0a481f7005607540e684e511f501060208193035a01ec0a481bf03821b6c0ef8213041e217c0d881c702de13840e941c78fee20540a887630c961594055829910ce218c29d857719d907162b881d080f701ec0c9c04102bf053c0a881bf190905760a4822d0db501ee0208149039a01260f181df0db5010603d81ad00f6052402081df00920112086c56b03a901060e688150482052403d81ad008a084c42f862703e2031c3e681df04221ea43fb8041044608e410185e50441031e120813d098604640d7810c80f701240a4892100f607bc0228233023101ee490807b023502ae2b5856f05f501ee4018049029207540e684e50ad615bc12588670002053c10b82190c861ea442f802b0042168457f8c4b01f63002024c247023501060a7815100821e040e4885d009201ec12381bd0f9a2ee4055808f16c220f40db86c280f701043c081c50fca012403d8149029e05440458045036607340bc8bb901562d8203dc215041e0732024c0410f0207143f2804904b2064c0e1404980821e040d881c50fca05740d68815039221740a48151008a24dc2d382470492073c3e685310d86219c2b784cd107a0aa4047853b177d01063b3893f10ba071c3f2804102be06bc40480bc808305240208179037a022c0e64041829e054402080bd0346155c03d821b0fee1eec3d480c717ed01063b380410092003249fc39f0182) (q (ReplayFast.packedGroup 6 0xb1a444c341046d221e46588de910309bc682487d80d608e2251c453094521e629885269027115c03b47c78886012230dc38d0e9e0a262588288834705e40d144898912186c3e347bb805e143400986e505d21eec3a782c68f771e6c359451f89c2147a06bc26b01ad148e1078044886b14142914387870e10d239bc4c70e6d135629b84d488b71eec22d40ad878602b23e3c02f0f8d1eee27887ba8c8313dc4ab463786061902224c01712510e962b488128613122c22440c384da0c2202bc39d00ae030a155c26f074905d66d382ab1b3e19cc06f803902e90d461cc835506a201e471744a38c6e0ea221ac43509451016202807686170f0418547cd8f9a21e466683f319b921e61fa83fb198d219e24584a900ed0b3e13782ce90c712ac22e836100ed13d6284840f058513ce41a81e588ca01da072c4db066a0cec27a84f307dd026672e80e5013107860f081e500891ed6014850911ed189e19e84f70c4e110c15147079cda1bbc38343b98ad20ee2056c0ad0b09025e0a387670ee61d0434d817d0eca122404b46cd8ad60482303c445097d173e23486cc84ef141417384f10a4e09dc2e784450a451816302860706a911ee27d87b480e70cac03942a1848e0a821c4c38908f508be3ad8e0f1095020e1178082873f0e7c298473b878a12a400b834909910d3e034834e8d0b07643428187118a1cea42fc0690db9047600b811c90bb0d9401482e30589215e19a807690a724d41c283d11c5d1dee0c387568be3111425d874703a10c06137824a83bb15842f8416582ca10642848569102607743bd81610d560c02360c26f0d81213e1eb8938909709ac122477386c21dca41ec69b07b60d8c0be483587720edc419c409105b0f4c03b481b86760cd41b383130a12238403b48198cae08141ca83548b2f137c2728596902b0d8c18f445b89e21d3a0f9c2c903e60b1a180c02d0c36116c18047b18972028c44f417389f60f5c2b1829b02e638ba338c5370f61050e012859a828314dc1ad87b081370e4c04d40e7828605040a2813f0186221c07388888cab19543384619877e15da0efc6190e89038e22980e28003077c0004813800e142420783b9076a0b2c39084ab0912186c03b444989560e3403b43a788920e9a175c5050a5a0bac294481184de0c123a7c4b109911096278801305de193c11e84250876124425887bb00ed1796173850509e2103c2b482c90586001c30586ab07710e962f283a48e2f09c428e434584da1792090c1d301ca075204dc09b018501d6090874f09560d1400b862709ee1e6c03a84430ab201da1d7c50d075d078e2e0871703c6146a376c6ed0a35203e2c78118901b00b4163480b917635f2032ce0f1cda019423e477b88221dea404c80718da10446944807881e104c62f477b89c20ee4016877a8b130b2c390858881ab1d2c06a80e88117022c0e6480383a61b5400047fb8ade394c07281d28fef007c48d47dd887a0abc3ee47f58436068a365c023047a0ba4365437389560dca14cc23505310cb6124832c8fe70f4c1d9868d055e0c8445f468d8536172e27083b68a4713c43058dd50d16001c10e868d0d45121e10e8044845708ac243439b8a460e6a25fc2f50aa9128e289880d0b9511361ca8076843f113410f83a688f7189423d84a30bc212fa3f8c4fb05351fb60fb81fe848300bc28683af00c209043d447e582fa13dc3a080db0c4d1f861e88076883b2364238841c8fbb0e3c17f463384d618cc38647a587ae1e923e6cc4f18aa0fc462846dd84da0f7a300c6010db9072e25581ca8f8f14342538721095601da355c4ab09120f443aa807701b61aaa3e2c4e5076903d607a80f90423111c10847c3804a04dc07a445b8a0a00b42ad816108222254255872108b601da3ddc38d05e20a7a3dcc4b1053e0e3426447b58ac60f5c0a4411d89e20a7c1a4811c8f63114c114414982920ed2004c00909d505260a4892e8f53052447d44c98292132206ac14901a908de0a482368f4b052449d40e582920392024c14900911e660a48930812f052404b478d829222aa3c4c14911c51e060a488e48eab052447a424d8292093219cc14906710f6e0a483da8e2705243aa45a78292169a36dc1490db50f160a483c48bdb05242f644f5829213d2279c14909e50c4e0a4831289af052426b44db8292136a000c149000104760a4811c820f052408340f7829203da026c1490099036e0a480da8b13052471f408b8292022a042c149010901de0a48076808b0524022451f8292122426f8077009212ac2de87130586084c28f85888ef7052426f82cb09561c841da83dd10691dce19a831e8ecf0cf427b800702fa16ec14f476582920cf427b829b05ce0b94171869b0e8201dc246839b0a9904360fd810c8e6f04ec39b476384d20a143a9cdb504951c6e07a82118422043a384c26b0e111bfe28286fe8e2714242da42b189be0ac414f470f89ee38ba384c00511a108ee009823a8da709c41618e13063d196e282865a8d8318cc45b469984e21bda285c50b0ded1a5e276824e829b114c0a646798a66091233bc3f50c510dc629b83708cdf378423e83bb0d81199e19383168cc30fcc46846418a6a241231ecdc10a9110b62b5842c8c77001c717462984de18a231bcdd9054d18ce6d382428c5317941d444e784d6139a313c33d00fd) (ReplayFast.packedGroup 6 0x21e2219c773087e01dc2548236886309bc13484310ada10ca218c45d086217da219c89706763412218c45d092e0c8220cc2a3078a38ba1e6c2f300ed0936368826f04d609346984075813201d41bcc26b04de34c21abc26904d609bc67884fb001234bc26c843d087e10ec14d85910b2e081419285fb03ae229464b40758ac209a403a84d1087a10fc21d835711de13ec39c85910c0a0a6a1abc07504d209bc1ab87391a090d5e134826f06ae0aec0758d0486af10ec21f843d0ac20d5c27d82050b2222fc14d435789a2132c0048357063d01d603a84b109520d2e136826f07de353203ac26904de01d42c7832f9a0a01fe19d885680eb01d413488ef09f61584075865b0fa60ad43a1807e80eb0c7c43183208013151403a81010012102419b8221863e0c841b08812801300240f4c2691101048e13488ef03d63972080c00901db09b41348cfc801301d42a28009068e0d2c03b84090201002603a843109ee151429c823d001203b414d82e705c6048c2088409081e01dc0f485630c1223e20f4c47511860a6c136826904de24d40ee8c2b185a30942e08841105e21243d7837908660cbc30083cc83bb0a6c49a88c3059a195c13681b904420774136818b1ab231940ec80fb0f4e1ebc3ca857503d21eca110c26d16562ca459185c110921ebc06487bf091e03a20dcc26d03722bec5958b2904422c8a0dcc26d037207766538ca1188e32a42e080fb0f5d06e613681b903ba31ac63282218dda15220eec03f0b921a3c0ab41b984da09ac4048d69114e00fa091c075020310c42c740ed89ee01d411e84310a8a09b4133826f090a0a7c15a82e30f3220cc59080ed07b6308c259841703ba318c1068d5301f61eac3db85e102461eca076c22100da01d427b8485053e0b8c3cc82e7056a0024218826d04ce09bc1f48d4f083203b42d585de81db09b413782e71a9213dc11e8b21153a2a6c03682cd077609a44308841105e11e4250837901da179c2dc81b9193e062c28d871d08720404611441980ea13dc242829f05ce09b413784311a9208f45908a9d15360b8c3cc80090a8a09a42e185c11aa2106420a8c6300ee11d4611820d01f61e8c3d087ab06f21302110c07509ee121414f82e30f320b9c004823d0862151429c826d04de161c11086e100ee11d41e9849518462e0c5908d491a9e11542e08d510832318c10680fb018a1e442a587a088ab09b4134826f10c2210441784a106f20cbc22a86d88dc301d4204858e8b0f01d427b8485053e0b8c17382cd047a10c42a2826d04de09ac2c38415107a102464f8b211a92353c0c585c10a361c7c32fcdef0cd9163e136826f1a99161e136826704de01dc1e98c9f1642308c6a48d4f0316152434785c9007a00fc2c38daf18c5121600480750862001c14780190d5a096c03f83ab101d02460528247100501fe136826f193e35244478cce801313dc03a82af00fe0a6c048858f07260ddc26682bb0a7209b4134865f0eee1dac242832f0dc21d84004422b81f61da2004c54504560f841d680088cbf13dc03a82af02620a6c0488365057608f421882670b0e0eb4275458784da09bc5c18b2101522f32115c5730a72099c11581230f15024627b8075055e0a6c1dd8743026212c41ac823d08621514136826f0f320f6c03b83d3092a2e0c64f8b211846353c0ec858504da000c137868f0d2a197c30880d118c604547268129179a02a404844318eca1dcc3cc874080eb1514136826904ce09bc135871119e2347c27b833d1112106c03a8b7b0e8205f422f8077009a23f42c1881507220e4c58d83e1178a190405484310b0e1e143ba87870a2634b2444c4a909620c72388c6d10e221b442a2881311121b442a288130641160e2c1829a920309ac69246ed8b821bb247ec34705e6004c03f46d184d609b469241df8f6617843db40df81be077c2d4454b80e21da20f4c2310cae07a42b886d08a8b09b4137826b087a10fc21d844111fa13dc38782050536004c19e89011632306468f84030802317c69480fb0f4e15142b1854b0b2115163d7826d04d609bc68f8d270b8215d42bc8d210f661e542a282310a5e07140f4490184de23f421e843b09ee0a6c19e826d07fe353247ec26904de23ec1ff8d0491f709ac1348cf2907b35442048d28809736bc02580a48c2f0ccc30b863287f309c41fc416182c210442728e448dbb14d436e46818d023782409c46110251d4e43383ee866f0d0419b80768c4f09a43a982808ab30f2c3b143a7867a189c3a082a30ab220f41f0420b8416084c1d382c891ef0fc430f48f58c6e23f448248ef84de09b467c4443911a110c03b4489805e1222342c3c30d0923ae29b81da91cf118422b87e104c123961df83f5055521f6009891a89c707e40ea431584da21f206bc06b06b6035a008c4e300220c52325c2310c95238e32588f108e2020c08c450187d20dfa0c7c18f0a020b2a470c0290e4d236e1f883c3055505fe1ad817e91970fc4468485b83d6216c0ac48c7801e246a456c4e1115a200a462c01706920a7245fc2350a9606ea0e2c20f042a07120d1c20f0345180e0eb81d90c0634ca27ec4fd152922ee0fc8e50916f07bc022436b86d601da458c2e507fe0b22455c203059522a629b83de8cd3152433486b8912b14cc6c2488b869a0a72260c4a1098203b22aec55d07ee))) (q (ReplayFast.packedGroup 6 0x96a0f1c58f0822010c00380750012137c27084fb09e20a5c16383b70bbe22741fb819b84da05640cb819b0f5e1e7428987ac833709b40cf819b10461e1c4178869006a14f4592419b8aea066a0cfcc6b165203ec615419b908e144c40e41979aba35542fe8d5882b309b43d9887b0f16209443780350a262c8a05bc205020a1554717829d034e138408f825b071a02da082c01305d211d435a829d016e138408f408380ae163c0c1826d04d634a40ac80830026193c690810502d6349c24985df0b820b3402c88490f5e078c0658c1882d713ec2b18148820b09b413580091a4601d469585fb0bfa349c27d856311f1020e0ac826d04d600545bc8bc30012348c03a8d2b00ae163c58c80bd01521df4082878b0bfa349c27d85630b32164460c820902d614943b48e2f05360324041876a820b1df403a800904da09ac082876b1832033406487710ed20854399415984da09ac00a8b791786002469180751a56015c2c783d707a6349c14885fd012a2c6405e80fd81521e2a04ac26d04d6002469180751a56163c1eb8d270bfa0f4c14880fd092613c404a40fd84da09ac6938d2905ee24d41604095802609b413580091a4601d4695858f07ae349c2fe8c1909b2124c14f819f064a32540ec88a480af163c03a800904da09ac2ce840f0816104c20088071a56348c5e1805707ae0f4c05d8d2700ee0a4460c80430062004c2fe82f30f66209407e8095053e186c1cc88430f16023c15087d4812b060c136826b09b213c427f8653192a21ec0ab838707621a4202bc26d04d600542c7840f0012348c03a8d2b080215a402b80130c9e025469386530bfa047427f83b7113a21ec42685790376048e11687fc823b15a40a440958ad213ec0a4405784da09ac00a858f081e2de45e1880708262c6405e80a907c23062023c26d04d6348c6958d270bfa1e2c44e83b6802b163c03a800904da09a41358015081e102c2098401100e34ac6778d231786011c69385fd012a02ec07f84cd0522015a07fc0770a32048c27882fe80af213446282f10fba015c0cb8843054211aa05dc26b04da2c646918d2b1a4e17f41348cef07a60834148851b18310256136826b0012163c2078d2300ea34ac205840104d233bc0238d270bfa201c209806d006202541d583d300ee0a4460c804306ee0d2417988650f6620c441280ff08f20b7446e8330812b09b41358d231a5609a467780471a4e17f42b4818309b2193c329809509be13fc1db8c95089e2274426887b0af2056434887290bde18542db81eb0eae079c6624095802e14641e68e2e808f005c27d83d70de614642268e2e802b163c136826b002a0474007804701da02ec64a819b081a100c23d826b04da34a40048d2300ea34ac69385fd012a01dc1e98123056e193c49a848d05831214690409586920bcc04a8492856f0f4c2e58518833709ac1368d290012348c03a8d2b0b1e317c0cd843d05ee108c69084c30952213c49a854a8337163c0cd84fb0df5066e135826d1a52163c0c184931a4e066c6628c1903da07643ab40bb87fe104420482e9024601dc05d804300b9011e00a811d001e163c023861d00461c9a023c015023a067c007858f056e011c39342b7840a1d0c21d83d707560eb41a48835092504762c7826d04d2099c1358b1916120ffc20482b70246047403b83490e8504762048415058100562c78267006204742bd83ff0812130400a812300ee0d243a182c1834e00bc6e54123802e0f4c44540158b1e04742bd8411006209b41348c57058200540d38c15008603ec09181790f2d0b06136811d04d233ec2c7857b0822315c68080310306099c1f48587005e0b040d38cbb0d3e13f467f45878e4e163a260c58f023a15ec208818304da09a41f482cd056e130462b42b7856e099c6e5457b8062163c03a800904da09a41358d2b19de348c6948d21002e15b421e82ff099a0d2437985df0a97349c148854a8adb09ac136826919de163c13384930f4a0032249c26b04da348469480091a4609a467780751a56177c69385fd0b8221ec44e82910926125c346454b8bfa12162e0887a823b163c03a800904da09a413584851a5633bc691801709e214642a5811d0aaa103460c804307ae317c07d82911a4e17f43d9454b84d209ac1368cef0d76002469180751a5600c417880770952103462f80e907ae08342a2c2911a4e30642fe851b81f61eca28cc3d30cfd13060918c15120e195401f44858b1e102420a80ec88b300d43c7441585ce04721f0c0430455093626684d107c210ca03ac26f04da105403a8d4c820f041c43488230a2e1faa083c1070fbe144c3f341078a3214544104075849a15b403a84cd08b217dc249810688d711ac04787870aea1e2a235c7d10aea1f52219c2e31c5e0a6c003846a80eb002403a856d049a1024207846f086511d617180230d6a1c0c26f846b871a1aca22ec26d1ac510c642487f90af621ea20ac24d00ea002421884150ada1024207846b08671b7c2fc4415849a10c40f484150ee610140048075086610e422ac26f1af635e42e08d6e882b093421881e90ee6105403b84b111b110561378009049a07a43b98075086210cc21c84051af60fa421e843b0882101c10287af04ce09bc6bc8d6f18ea32b44398cd9005e0034619801301f62cc2202c415080910e628282e709e2) (q (ReplayFast.packedGroup 6 0xa4c14a874f0f3200fc03a800904da09bc13580b3067e347c6958d2302e6103404182911a4e02e42fe8bc310861f54047878b00fa0452059c05309220a4c14a874f0f3200241f7835480a70c9403a800904da09bc13582050166032c0298555000e005c02886b10e02306424c84971a3e32546958d23019205442fe8d2680a7032c059800901ba039438080530b1e0edc27284e1058e001c26440e58166037412d80cb040a01d4136826f07d2005c1a68e2f080a137c27084fb058e203401180e5076e327c6a48ccf1aa2353c63188bd0d3d0396254847307fe219a06ec0cb04da09bc1358d1f01ba005c71784e109f60edc249840110cd0376136826b04de347c00483550e02047c0a885690925032e059887701660814192803f00ea0024137826b09b2032c2788555000e1ac460d8d371a5e325c3a9843f02aa180c2728357114a17f469940cb81661d4c21f803f001209bc71b80e6816702cc06584b100fe10fc01f800904de037407282bb057a1574073c1071add0396137826b1a5a38dc08340dd887e00fc137826b02aa0aec69840cb8166163a064c4d90f82213406688a4816702cc24580e8817709b46558c4715f6329c5fd80fb0f6617f465140b38962002403b83ff080202cc028845b1c5e13ec24940b38636035201fc099007d01666a18d3d0bfa34fa01ac783006a207a023c459104d00fe01f80150012016407287730a6202ec023831f07de1e04433879904ee1ad40d340478176002400a8059007e1dcc29880470962032420f82770165032615782bd0ee6101440d888d053502ce01f8059002a099c053877301760abc3a7801301ca069c0d58215043a09740de804700ea12c41c183690fd2002420f84cb084e10ec15480b30536165422a87bf01ce1e24411887f10f6218421887870ff2089c1c440bb80b200fc00a80e509be13c405d82bd1236004c3158e508177135c3c08023034d029e00b800d057a0e8a02cc0470d9a1082023c03f002a011c0538059004a04dc11d81a30fea03ca053c1bf008d016600a80e5007d011e1bc803f002a00b402e826f172200540048075007e101c20b807f005a0164023887d04de35d405e80710eee14f43c587d7046a195c0dd404784de011c05e878500e32f740548b30808f20ac00982e90d961c0c3f481c9092a011c3c2405d802e246a02cc39b0d861ab4241404780e21ef2021c6c30d8a0c7a01fc26904de341447d801507fe08842368237004f126408c401581da010c2c78075001209b41358059002a132c268843d0876100c1ff8b1918be009c02887f10209009e2c7801507fe100421d843d097e15b200ac059002a163c00480a7099a0f4c01f840f0176009c102829b0a62047c2b18435008d009e2c78015007e009c14588e0804f163c05383d3007e103c17381e3056a0b3405d80150052017402c818304da0fa432b81dd034e30945fd8c2d1856055c013868e8177005402c84f109fe011e0df81a6807f163c05383d3099a130c02e80590086060c03a800904da09ac6958d231632317c21180ff0ad2031405d8c9502ae1a3c2e4803f09f613c41db8d27008e0bfc44e85fd05b900fe2b483d304da09ac60c803f059a047c14d40bb803213fc08e40a7814e0054136805d04d6163c02c80bb0192317c58c80091a4601d469580430a8a005c27d8419109d029e136805d04d6163c00a80590176032462f8b190012010c0c1807507d2206464a81570d1e172433980cb00ee04143d284fb183203ec01f803b01ba0b34053812905360e34052410584da09ac69185451a55032e25480e881931024014875500ee1ac435982e30a1a08140d340bb80ba016402180150b1e060c03a800904da0fa41eb82910106103c419875505c6096c01486b1034e194c3a18715073205640cb809508ba02de05b85fd1ada1a7c66b40b79ac21a7c6694095841231aa041c26d04d602ec62f405d802a163c02e83ab06b9017600a802500ba13342cd826d04d600242c784111a4601d469580430106349c14885fd0f66213460c80c901961f040c687fc81070054012858f00b2010c0b58019026e068c079405d84d60164136858f082201d46958413081a005400480ff00ee017400c8c190106349c27d856303c6213c08f848d1c360a6a041c26d04d6348c64a85fd03b206ec11a812280bb0094133800c80b3004c00a82671b59010e10d8441021e163c021841301da0174009809500b205ac327849280bb10440214015802a03b202bc26d04d6183200ac58f01060ffc20880b71066010c00a805d07320e4c36540158106163c1ff80b710660b8c2088043001201d41eb83d305220eb402b801504da02f408281b9052e0b0416e820901f6196c2ef81970f5e17046b685fd1ac10b763d9803510490b0632d82b784da01d45968009164a17f459585df090a2c8a14bc26d0f161da410480fb165a17f4592420998ce17f4637410584da2f4c5948b89033e02a43b440b78b1e02dc08281e7878a03a20dcc26d184e30bc5a98ae5175203f62fe80fc820b015c04180b705ce163c20483ff05c601dc0f18935002a04141668411030609b432b8043037230a20f1c4fb0ac623e4246884e816f015c041858f002a041405e80b703c60a6c003840903ce112c35841e780ae020c2c78015020a02f405b81e30536081420481a70896) (ReplayFast.packedGroup 6 0x1d42078079072a0e5c34585df019503a601a80c5004e09b4396808300720a5414982870e96032435583970dfe13d442980cb820e3572047c5390ae600d406280270bba17f401b8083052200e414a8293050e01441c6839707321bfc16284f5008e214c0ac802d041901460628083019100e604183b3076a119427284e1086601dc02886bc806f15cc01a80c5004e103c01c8079099a0e541cb839908ea0a44412868b0f1600dc15b407980a6031201cc03508220ffc20780c5004e1244143883305220e5c1cc868b015e177c1068158806b0314013826d04d600e44278d2700f2002403a803f01fa348c69585fd0ae203a408f8287052200d4432884306ee0e5c25080cb10dd01e63a58039804e09b400e826b17860314133848b020611942378d2b0072349c03c80c904c20d1c1a48399052a348c44e8b790bfa210c3c580a9011e2c643ea8ddd113d01e6136802704d600e4693846f1a56122c0628009007e0f141d58d23113a00d42fe83970732209443787ef00f2145c58c864f1a4100e6013826d04d615c4245801d1786031427d86cf07ae1cec0a48009007e0f145bc835500260d442688b1901521dd43b780390ed2053c0ea40fd818a0074013838d051200d2079cc6d18ca170463540cd86e61d2a062c26d04d2009c67e401d804e007407640b984da31a45938d67017230a200ec01d071a014c062802704da09ac066849107a21d5469240cd871a0ecc1da84ab061213941b780291161007600e80c5804e163a059c4e501660f1c12e82190b5d02ce2728597019a1642048c0250401020e2458491076501c608380fc808303ec3c9401d804e03b400e80c5072a01c442e825b0f6a00a420880a5048e0102038c0c5068e02cc013809104c21b3c39680710f86020a048c26d018a009c135834701662c641ca801d0ae2047c03c87a5012101e6135826d00ea34ac01f8d231a4e0a442fe8078818b02cc2b8811f04ce0314064800d1b5e23843d280f281fb065c0ac40798f16209401bc0370fdd00761cc8571023e01e40628267001a36bc014801d0f4a0324079c027001201d401a808303cd01e61cc802704da09a4135835319de01e445040c98e96098423287e0818b15c408f802700a20a5408082608167004c1914027816621dc013407f80520b12038c57104c21d3410881d0808f008c162402783d202cc013833f067a0cd40648047050e0fbc038846900fd01c616283ef00ae008c01480bf005a09bc37f8e37088e1114062807101fd03161378c7117b22cbc5c780f31861015e1e88812808f032401380b3021e0ba408284c5093a0cd419e826f0dfe38dc19f83ef01fa12b4257846702ee03143268115027e04742ce85090da6157c0238bdb17c217f45ef40478c46048c02b877d0ef21e143b6847f08520df402340578c4609bc135814500ae20fc41c838b08fe10a41fe411d84de04745ee413f84de1e2c038c07117210476091811d1072015c3be411d824611fc214811c80af051404787c90f9e11fc214805682471dfc41d808f0f950476091883f0ef2051408e412382461e143b6813f00ad048e0a2808f0f9e04761378d7b00ae20ec2d2859f10021d1c42040578c460df402b41159106214442c884510ea1f643c78625085211fc1c58046821f0b0c16284df0c75041603f831305860b1426f80070d7903f623083130f8a0b0a066c23105510326059802701920cd447383ee819309bc13580c9067a11c40bb8d3708d234bc013832509b2306c2c586cd1a6a0cb409085651a6617f42a1885511061f04392859f0bb615f4066857e80af129402b40c987de02ce05984b90636046a05cc0fb01f902ce0598027063601fc05c826b04de032469840fd83be1eaa079c0a90455032618d80c9004e1d2a064c36704de09a401380c9026a0c4c68240c986ce09bc134832f04de09a468284cb019217741b48367071a009c19f833d062603cc06f80bf01ba08141ec829101f903fe3c287750a261e1a07ec26f1aea2cc46bc8b9101fa2f72079c6a30872001c30340c986d20d9c18d838d004e02cc19f831300fe04d405c80c9040a037c06e855501cb001c35140dd84de03746b740938152061404940dd834e02fc06e40df8046004c33240dd84de2cc466c8b9117ba02a40c4876e8193009c18d80b306ce01fc05c826f1afa02cc14a8665057e0a4c17640b987a20eca059c31b004e1d2c0f44027816602e406480dd06ce0c6c134826f1a0a0ffc013807681bb03241378269017202cc68283ff0ea5032e136826b0fde210c412835f0dc610da064c0b304de09a41c688771a0902e647d80b3866a0cec01a804d078a0fba029c035078a014c19d804d07dd014e01a805304d609b414383c504de03a468f4053806a0a1c1e280e900a501f613687e30fde1fac3c98575033d014e01a82af078a0d2a023c13f00ad00d601f800904da09bc029843b05261e6414a849100ee1d3c01a80b3067e011c419825b080a105c6a48ccf1aa2318c0f68e37020e1d1c40287ff0a2e1f6a023c26d04de09ac68f81730816124a01ac053092210ec03b84b305260a543a78799064a00fc03a800907d201f4419825b084a14143458405082e07f42a7839f0b7e0fbc136826f09b2354c6a58ccf1642354463181ed01be16a401a80470e7e178429f407d80a6124421d8077096a)))) (q (q (ReplayFast.packedGroup 6 0x4fe0358008826b01ac02a412b85aa08ba093c65d01e9049647480f68247369c07a411f80d2037208ec06b028104566ec8100821f36d407c4003800623aa084c0030cf100ce0018032820f000c2ea40b1800602c2082c0030609040e00182fc8203000c17d40ff8006076a07ec003054d03e6001824a81ef000c12240f58006090a002c003000903ce001858c81db0eec1ea40c98192193a074c183122d039e345812b04ee198a072c01300461b9417487b9058d03760018620819b09c427b84ea81970bbc1f483450eb903261dd85768173000c29b80b881870f0404d40c18aca221205fc2ef01770fa43ae40b987e2128a05bc06909b902ce0018238815f0efc04dc16701860894188827e8017061c00540958ade3862049c2d70c6502261388082810b0fc430b40839176142a03ec56b09c501de0f0811080eb13c4281869880e30b9c31f4049878607642a486690eae1a4c2d185808017000c005404785aa1a0a020c00307e20f3a01fc003115100e63358628806f14dc229834e806b000c09240278c5e046a00ac38f088500261ef80038006020c0764003800609b40418900800702bc00a8027006e00d400185e5081e0e940b286cf00120b8c27a829d007e0fb425d82130445002605780030ad2103c00a802700121d6428f83b4801302bc00183a5081e179400a82a3053e00e40444003802a020c0578037006a009c136800300921024020883300ee002414d82e703c607746144009802a02bc0138049008220cc32b840900ee01d40048083006e00d4001810904da138427d84f1106a11741c2848d056e01f405d818b1aad0106024807500120fa40238015015e009c0418037006a000c084826d099a0b8c3a1825b00e213ec278804080e3011c171825b002a1d0c266804900ea00241f480af004e020c01b803500060424136829f0536001c1eb86b100831174148838500820adc05d8095031602dc3f74049808e005402482e3058a0b0c00384df053d01260578037009201844518000809300540578037010600d40018027021202cc3678385008e129c2a982670082041c2b88261051e0a3427582b90019011e05780710092011a038c047002a02bc3f9848d099a009c07b83d3010600dc01a800302120024157829b09f613c41c28e370136066a023c015015e009c0418037006a000c084826d009a011c004807508120abc148807707260e44345838500e1011e00a80af009a009c3aa8083000602cc1c280cd007f005405980af004e020c01b803502120b8c1c88743026a041c0204003802a020c0578037006a009c1368003082200b401f80b30d9e0e140238359097202e403b8755010a0e443908743026a041c0938b23179e33445c28093194102e6057841100930f4c1304047805a10442ad82c502c2139417184af105a0ed201fc411005a007201bc037002a00fc0598049034e011c05740898a1215a42da87c7077100de01b80150e8602bc0e28216806f00540578027007e0124367874309fe0b8c32b83d300ee00dc12a8083005e14342448589011206c414880b8812b020c13680f3012a21ea059c0e50de902be041858e814f22440be4083816609ac1378d31002a17cc00a831f015e0054065877304de02cc1b38083000e00bc3b382b30dea38dc3a1829d034e03744468339088a039a041c0a706ce00540658773010604d4172807708be0c82041c0830196029c35180af0ee602cc02e80dc814f02bc05f80cb0ee602cc1338009007e029c2f683af01ba1b0c34540af8196005400986cb00460124158803f018202ba05fc0cb017e004c011891a817f03d406580c9016622bc017850d01d2017405f8179048203fc00485310d1603f413780f90ede35bc0c58cac81ff05e4286802f031e09bc09a84a70d6e0b9412f874701fa03e43bf87870f0a1e3c3b785150b3e35ca07ec26f166103e613780f901522f7207cc26f172103d60fc88ae8107020c06540c18196017406580c101d30d8435940cb816607a2064c01511e103161c8817c809b13ec1eb86cf009a0a6a059c01504c5017e320805f0e81023e1b1836a8107005426d40798a9a017e11a85c6808309b46688c2519422c8c6328185008100d60138013047a1b2c174802300be13841c980350539015e282855280a7015c190405188ae1fcc18e4049847a137c37240478e961434244826080731b3c1718027126a0fb428483a50ad2084c15185bd00920ee201bc02d01ea12e42578160806b0f4c279402787a20b9414d829d000e0f7200ec71b01f10056013826d04de35340628035002a0e54029808e802b005401a80c5003a009c1368037001201d401f840f07fe01e41a4839707321a2c057803917a62e242ef80508073133427d83d7016610ca01bc015006a031400e802704da1b3c041803917a60a5414983d1006e15c43a580c90d560d241cb83990dfe011c5c485f100a3356459480a901fd00de2b484f5071a13ca00ac035018a009c01b8015011e04d4028838d0dfe011c0e281a88073023c1da80390e1e1394382408f81060e5414382e503ca0eca01bc0c5011e00dc0418573019200d4062802704da13441c68347072a0e5c37f84f5070a041c6aa40378ae600d4062802704da002403a840f00f200dc1ca83970d16177c0838196811f15cc01a80c5004e09b429c808f01d2) (q (ReplayFast.packedGroup 6 0x8fe1fa86771022001405982ab0b9a1cf434a80ff047e14dc2f48d5705a2358a11fc4771ace36145648b451b22114418685c1077a0b6c11f42b7805e07e415ac06b0b360a32159c53318fd0256041809504e6141c32c810b8ade394c08581f50c960f22106c20d195614cc651428b85162e6a100c20117a10ac61f983f118d90abe18a8cfc85530fcc38442a7802e0592151cbed0a662f9a150cb2705ae355a14fc1031b050a6e319800905aa019c5c38cfd002e0a6a01ec0f71c1e183c01e418b831614cc5ce82371a21062e68e8237174502365cc82371a1500f60c582d7007a023423e429b84f218cc04282d709dd0a5e1ad8d628393072425e410385ae040a14ac19519f9098e30f8c28846f0cfc131833f07460c842558236851f14cc147415180d60542081c18b02050a4e0198ad48207019c081429196ea06dc687428f8cbe03fa146c067170d08860338220851714cc5cf42898a662d12081c0a90205080e017850d013213c435b86b1049a24b2077c0990542046c0778203083e13441b94287862a349a141c06b1a4904d629a813484ff04dc0894225844a353213ecd650a6a362213bc2271a9901060208c9684df12ac39b426d9a4e114c6a3426b84d607fa095cd0518ea2cc40958d7a84d707d403b426987f624643ad412989f60f6414d401d8986132c20d801c81c30fd407081290ced020e139808284cf13940904261824213940a3424f848a00bc28681bd09ae1ea43d881cd040e22da122c1f70117022c1d742438782155a076c05d002e0cfc1d18321056603b211bc01711260e8a0fdc48f08e5074604c8040828701343a0869b067a090c22b823707a20bd40e840418ff601046568143194a02e465c4143808207ec1ac8cad07e2050c49384f883f732b44678142835306f40cfc02b03ee1ea40e6417f81ee0efc13e853a82eb06d40db8630828732b4647819f194a050c62483f302ea2eec1ad806b06e206a20bac3f304e21fec0b18cb915fa1d743748da70d1232bc2788175085a32da0bac3f30eba1ba40df8c8503da05d20a1cca502862eec0bf8cb703f6394c134417f82fe06a63fd8cb882871fec0a18cb916ce114c034862907e2043465b419f995a323c1528303048a06a462483f3033e321401a80db04be23447058260833f1fec0cf807d196d06a61228bbb195a323c18182a504ce321401a84f101b6093c5b38cb700ce06a2133c02b00fa017465b8b6707e2019c3844245995a1fec65c8c8f06060a941228c49037e00d4278824f04be099c65b4245848a323a134cca500d60d6c3388cb884cf06e40848cb0810309d40408dae84c306ec6ce822d0495097e3a0887102f9096e12a81ba80f706f403d425782fa1a6c062c05f018a0dd212ac2570385067e0cf81b9119a03da122c14303c902ae0f58500809f07dc09b837f0156013a099c33d026501466ec81a6809b0cf4028804c806b326c65282450069092e0f581cc80a70cf427b801311fa014c1514245990a0914124c565024109160438caf119a32d412180990d9a323c65b88371959090e02f80c50aa5090607b86ef07e60f9c360404d809a05f201acc85047232bc64d8035191e0b4c31980418d9a32da01ac6cd196e04842b28035196a2bf402083f90df108f61e0810e847302646564237811e0cdc18f406585aa019407b42298a6e2d1201cc0390451041e1958106846b01a45a64231844e0152115c06900a904ee27b87fb0c6d02961e085768123026404882cb014a04ec10142278a6e35f2112c5351ae9088e29b8d16844302cc34a866c81d30b3407440e181c204020c4c1871a19049e034814e806b062401a40e981fe382c0f6872f01d2049a104c209194907a60f48cd4843b338c2998cea83cf00a40f3421b80ce002210cc02f0a1a23fc253421780ce2e3206ac46d01a9043e0878282842b04fc108c5371b25083629a85371965082629b8cb8840b0b6407b42018a6e2fb20fec11b035a18ba0fcc8f50011072e29a83270ec5052e27b83a681cf141407340ef8952072a008c0110295014619d8050813f027c07741e98a6e33aa0f3c3650d65079609b82070c6100ee07d803a83c7078c5b94081826e081c08980810c61078e34e8b0c8097080c09b804a82c709c40b141e187e20fcc62e41df87e606520eec44f124104a6094891e83b7070c12380268247048c47b416582ca03da0e8c4f70535045e1398748812b09cc04a41038a82040a043c1d111e2236423881db0146021c08b41db82e223c41a1847111e6143c0e1409f88e2236413a88e3013e0032077c47101de23620e8c47111e222fc20e82490be903be077856f03a212dc2fc41d1913e046a077c47104ea238c729800d01de046a04ac505012907260338004838b212c0dcc6ef1c1e0fc443641ab8a0a051a0d4c7231195069e27b833d0e8205f422783590cdd067e3a0817d089e0d646fe419b8782164a0cbc4f7067a1d040be869b089e0dd46f083bb0b0503b614e844f01d9036e00b833f07460c8427880db053d045608a8de0831f004c3f241778046231a00fc01f118d05ce05988d482d7075c0f5877a82cf14dc09f408b837a022a0b2ce0f0dae191a0b0c6c910950566035835b045105566ec80fc82a314dc05dc67101ee0d6437780bb094d053e194831682931c1c07b41458a6a199a0a0cda71181) (ReplayFast.packedGroup 6 0x8c4015402f804201646a6402180560084017803f0ff6011c049807d014a2eb2023c0b917d900fe0108059007e01ec5d8402f804200bc023802b00b21fec02a8bcb014a2e9a017c02b00b2008402387fb00aa0804017807b014a2e92017c02f0a1a0524046405597862ec4286802f03ee06040ea81830aca2f4c38388991751011e03e87fb007e0084015804717922fc45d683c104f602745f4404780b200843fd8201007e00840158243059e114c5d7403f804200ac02c807d17aa1fec10082431751008603e8021008e077c01f8054808f01f4045803f807e008402c87fb00f61bac0918c68807f00ac02c802107e21fec0ca803f164e011c40b81f503de011413581b511ea1b042f18296808f0fc40ca8d57116630a201fc02b00b200841f887fb032a011c16a829b0a22175c47a8067089e046c1238077036e2e22010c073007e00ac02c807d1a8201f401082730a1a1fec31c8d6500d60544108814f1745015603d8c7c807f01cc01f807d1a8100fe01f8095005601f404f806b0422015204fc07d011701646b2403f80fa01643fd8b4300fa00fc0358d5b1ada02741478d6080e7099c045802b00b2027c039809d015200ac010807b00d6051463c40a980b201ec634409f87ea027c3fd80a8813f09cc3fd809f00d6054447281f90182364204fc2730c721fec1fa809f013a23d204fc0090666019c1e08b528117099c04f808b03523182045c09d005601ec02c808b026a31e2045c08b03ee31a204fc05900560fd43fd809f0a1a02a648780a8813f00ac02c87fb013e0fd404e80bd019a01ac6958d27121a178a04fc09f0ff600ac02c80bb01a602f605e81fe81a70a0c066c8e504da19da05ec1eb03ea07bc070806b00ce01140d98b788177167404582730cb200bc10588ad02f20baa04fc7fb01760164015809f013a243a05dc7fb00b223d4015809f87ea09e4054802f013d02a607b85e304920a1a04fc0d30b3a03bc10c4059813e016403d8c74813f016401580a9013e01f46bd409f813e16740698279037a099c041846908be227c0898207008a07bc0cc81cd025606340db880a815301641278d30812701f45f8408d976e1fb45f7405980fa0164049807b011a0fc463e409381a60fcc046c1bd0106113c23483a9027a1b9c1038dc1008a056c0f7808583ae0732041c11b0f620fba02cc07d00b2093c5e340598ff6093c015805900e701ec630405980b2093c09085651a8a12f46f7858518410166069827907ea093c210807300ce2dfc09081b70aca0a6402c83e3116a26b2039c8e5007b092469f402b807a341401e8bc1005600f4039808300f63162041c3f3052901ce01e8d05007a2f0403e802b007a1fec60b807300f604840f0856511a237bc120858518b501ce46b807300ce0a42039c0051196345201ec717007a00ac0398bdd054a020c03e84f70ff609dc13381b500f606f402281ef039a190c003808502ca318a042c277010a05946a840838ff6080a039c03d0056020c5ee822500fa22b4039807b18e62bdc6318107054e2d72039c8ad044a03fc07b80850c26383c36b8b351aee35440398647002e2e52042c3fb02c23532041c02b054a08dc03d81bb045a081c11981cd125619f201ec717007901460828da700a2040201ec07d005600f4046808517d6141c04182151ac90216015803d011a0214283808304020fc407b86ef0752383c1568009061e2f42042c02b007a0234283808309e2024c00b81b711ea0212049c08304e202a406080bb07e2065404940bb87e206545c3825300ce369c6b188db04c502a61f8819511ea024e1468008811b141c0418271054a02f411b865904ae02340498bb505460902049c093048200240338b5e81270a940c58067000a23441f98c7c811b03341528237017500f6015808d0ff6024c5f58b43015206dc13e80f700120c5401e8d5a81532d0c6c1810305ae035c5c54093805602a41008be301262b72054c3f10152005c0db88f5115a0212054c195051a065415084e6811b00ac15287fb046e080c0548beb054a2d0c075800900ce00f404640eb854a0a7c0c540cd8546071205dc8cb03720014033828b109502a646581c5000a02261518067051500ae0158089178d020e2b780cd010502260158bc100561fec1228bdd013a2ecc0448beb05460fd407e8dd9049e2fb43ae8bd0810703ac085402b810634c405480bb01061fec03e85071a863504692806b08a619dc630802b03ee1fb40c08d3f0306221c60e40a98d9a020c69880bb0ff6020c0548cf2817b06f4283819e8153141c13a86590e2e08dc12b829900f610846a08c6100b22c745bf83f5015202f444d40bb810634c404187fb0176350c692890d01ee01ac09640bb81061fec67982750a3a08dc10180bb117204a2101c1bd00ee095a094c00901fe019c6f78b7d0cda2b4a05dcb1f1702088469d408380fa1fec1278083025234141018cfd00d6088c05d42039a0601ac1118008825300bc35882e70d6e080c258844b02521fb420f40838106093c3fd823f013a23d415780f6847f093c11f82ab013b00bc28681b5037a1ea404e8044855700bc6a68d75056a1b7211fc24f005e1fec11f82ab007f364c01f8d64855701ac033859b171508fe122824f0ff60adc27b87bb04e61434060802f056a08fc3758c7f18d231ec229848117e9))) (q (q (ReplayFast.packedGroup 6 0xec43580b3037500ee02b803300ee004c2998057006602b412a87fb011a026436681bb1aea362408b86a91a7a382c330401f80ae00cc3fd801e8027015c01987fb0026007e03b821c802702643fd80570026007c04b8088803f02b4009803b0ff606dc00f880b011a1b340418049089e19441fa87348077015c3fd8adf00f6019c0db8ad6802702b402b87fb002606dc03e803b009a014c56f8ad7166e014458f407d815a1fec05d8d1680271fec03d801300fa1fec05dc0991afa1684620407b8ff601ea009c7fb0076004c6a180990fee35f41548c7e816700cc02b8076815b015c3fd88f5012f00cc03bc1b500df06dc0ed406d8c8a323a02bc06d00ae1fec1308b1d05122cf404080d504921b3457c8b3116822d0c1fa825f0c922c4202bc09900da08ec01987fb04c200bc0378c0d1882305c6198c1d0a66015c61d8c370d2e30fc1f882490c9230f2037c06d04c208ec019806f19b232fc66583c110520d64343808118a501be036823b00ee01bc04082490106344c22780ac80ef1fec130823b10163414698807300ae35bc2768697034235ec03b86c70e8a02041338c7503da09a203bce0b01021aa463a406f80da0f044888def0c8a070409080770ad616146c7819b1a7d01b603687fb120501b601987fb012e14dc037816303d223d467e806d036e2e1a036c53700da1fec47a81b50242092436685711ac635943188277079619d4375409780de058c3fd8d671a2e0264061827680e706d436d407182ba074a037c7fb04522c9a02ec15f0b4d016e021808680a7063c02980c480af061c37e8def02ad011e02181d08077011c02e803b00d6359a01dc05b002e00ec06d8099175e2f9431a8267115a039402b856501d2044202dc05d008e01bc02d8bd680df01ac10b4047808e002202ec0471882017412480db04c22e7c10d8bef03b203ca02ecc4101b600ec04c805d002e05dc01680bd1b0a35f46c88b45119231fa02bcbe517c22fbc56f88c9176d011e023806f1881011e023803b01b6061c02b8d5d0f3e01ca037c03b0132099c03780db00e2051c070880b00e623540b986ef0112005c19f83210e160a72038c06f01b6099c023803b013209cc6ae8d5311ea04c45c6817300ce2f5c01482c907d219a40608d6a80df099c01d80471ace051c06d82e5012e01cc0b9878d0111012605d8d8c808f099c18180db00760264139804705d21b3402b88f51b26310411380c10092364202bc187030a2cea023c13b008e09cc37b40478606026413b8637026213dc072827309d6159406d8047188a2d2c6ca8ba303b2047a023c2730c6e13dc27580e50aca036c01d8057030a011a02bcaef16921a1459d404784e618dc27b84eb0262159406d81570d2a02cc0348311174202b45ad403b807614141398658807731046c8806f00ae011c17380db030a141404c803b0a920f946f783e90cd209dc07f406f884a2d1202bc05700e2364401dc0db030a00ec2ec80fb18fd00ee04c842501b630d46bf8b3718ee07640c280fb01ba152434786950b92184401d80d1019e0eec037860b002e2e5a02bc4f10a0a015c29880e681d305ac0ea405180ce0142062c013029502d63fd8cf68137361c6b88d3911a6026c0cd8d5880ff06ac1b485f3016a16c4227817b00fd01360be869b026601340a180c481c31dcc023869b07b61d9205ec4fb0179036e0218cb881af010c65a400b830e216c00540d39c1e1bbc0d3401d804a04dc00e835d04de11ca04ec1d901390336021802e817b378c22487730b76173c1ed40bb8a66364a055c2d508a6134c34081150dd20c1c0a040a99b4e16cc055867a80871fec0c98042808b22b405e4001848e227c0228001038d024e26184af1279010e0d888ad035e02ec0218061835a07f41238045000207340f8867d08d2020a021c0bb035a01840d7809903fa099c04080a904c21b6c09c80010f621a846cf8043039a0c7c736852304260c9429480f5050a0a04405809305a6234a05dc1af11ea02ea05ec1af03fa06b41238001033a0112030c8ad00c1027e04f8ae280c306bc0d681fd048e011400081cd041e01840b780bd1b3e01f407a40bd8e5605a40e640bb81fe382c054c1fd048e3674000824a813f2c4c5838751162902762fe85330ace03e204ac33d09b5024e45c8d4281230a2459e408d856631e2045c06b046901f646b8d0e80f70a2459f4037865200da039c8951b01018e296821f00c5017e1498ada80b701a45a740598052024202bc0990499015604c81f2806b016c0104033837e0082002cbbb013232b40108c8504920014019808719490016010806b17fa32d400286f103ba237a019ccb902ce00cc0e88035192a329c6558c89077e015408b8afb04ce22b40db820d194603f408782050bfa176c1668ca10e3215f40eb85bf039a068c296405596ca082410d4035806600d40db8054806b015c019cca5006a011c46680ed0065011e3b980468067233401980f6806b0744010803501b62d8c0338c9d000a02cc3788109032e326202bcc8f196a07245b34055919a03f407b8dd91cda133c6474047812e015c02f403380662d9a01fc3fb01d208ba010c03f004208e201fc3a100422eec01081d1193600846568021049e32943fd8151197100be0e88c9a80430264010402b81e2046a010c02117ba00bc03587fb0042) (ReplayFast.packedGroup 6 0x76023801d02c602d42298c13017a00e467a401d813200ec00487fb009e2c7c569845300d219dc00e8af2809f003c58e4047801200ec02380c30005011e02380210dde000c1e086a70e62113c1ae8c5e808f03bc001403b801200ec0b187fb1a2a011c02780c31889013e30c80a50492310a023cd29185a0f0405980bb0d4a0ac201dc00916561fec5a5845315da02f401c8b4680670fc470786ef0e1a0ab448983a9085e0dec250847705c1005602380008013000c000804300b6013c0048005005e0264070806d1959002604c8249115a0184027805900e6000400182610d9a005419083ef064a0d04047803b0032020c6f781570306061c2a3800905f200ca01dc00104ca00ea00ac003009e00040db805904c21b34030805100e6016c021812100c6139418f8815002a02842a885531236017400d4063800204842a384e50032018c0418def02ae061c004406384ba096429584870a4d0146039825d0c5a0064166811301460c7c192802100a2383c68c8cf50e1a341a030c04f00b201cc12e81b70e8218b4053405d8342018a02cc00102e20954037804f809e0984025c00102e222bc02540578002010c0178049809200f600180190079013e000805b0092350c024803d009234f40008043005e000c06a804d1a61012e0008171008607340e781c28093000402181d1008b00c403d8dc103d602140ad403b815a37640188db50076174402c403b813e2c2a019c5d30a5d002604d8d088007000c614800100862ff400486cd02e230fc067804f1b82367c3578aeb0d522fd4040805704aa01dc0dd4009813230ca001c099186600040218bfd0ff6002461b8c410066307400180ad1bde376405f86af15d500ce0198c3f0ff602e46204033813200040198c330076305c0228c1d009e047406280f117562fd45ac80a9001e2baa022c2730076305c04c8c33001230dc019859d0c32249201dc00100862ff401d826515d500ee0048c37013230cc0648032806b039c5aa40338ff63102012c265000100260008043111e2ff2000c009004a00cc01281bf035e0004045828d17a10096124803b0ff633a401a800119aa33ac22980450092012c05e802101d22ef401a800119aa02dc5f98025013a32fa025c3bf015501260008cd519d633a401a80970002335422980cd017a03cc60240458002335406280359996000466a80350052017201cc5650daa01c201acccb04e602640008cd50ff6099c6758035197e00e41948045036e03040768ce8808b000466a8035197e1fec6758039064e00ec0528c0a8073000466a803b029a303201ac0350b362dba01acccb0002335401d87fb19d6114c13380690071007e133804b06ba09fc1b681fa803301242c2400181aa000200ac07906410006000803519b1000601a80010242159406c4001997e000400a87fb01c222b4130871304b5005666580150032023404486cd0102315200cc0210002095406981ba8003006465f81af000201146038829003e028c0fe4045835e0194046804501222bc200cc7fb19d6064c04a8ce909b60c9400080b10042332460586ef0ea21b34672400182a6000400c88a1177a06bc0338b6e802b0e8c19f83210956018400a88ad089101864568de2803f06bc0304001997e0004642802904e609443af81b101ee007c0638cd4803f007c03f40c7914205b40d8827304a230341e0827309362c1406880c719c103de01482730ebe0944272814719aa02bc674812f0ac203dc1e08c0c81ef072c5b68ce700d2012c1ac84d4800300140d681af03fa024c000405d80ba2ef207ac63d006103760d2803080b32b9c06e8b32809700a404c827300b21cdc16382cb073a012a079c16315c103b65b58b690c322dc206cc0ed19d102762cd8b5080231b5c37780d90139002e008800a81e3004442f40ef80220c2a076c01102fd03ae008822a81d300440ac40e78022049a06ec0110ab100fe008803e80cb004403240d18022081201cc0110071033e0088300819b004429d40c58022148205ec011090102ee00883d48167004419940ad802203f204ec0110631025e08e8bbc80af015c435409181020182046c0110481022600881c4810f004411e4083802203fa03ec01f0d71019e0338008801f015c34e400d801e015c006407b80220faa02ec011027d015e274812080a7004409240518022189a027c01101e901361e1809c80933704018c01101f1008600880f6803f00440aa4013802203ca004c00900231fec01880d500620124019801f0042004c66c801101c2332c12f8c5280230124019801f002600c40108cbf04921b34041804d089e004413080768023007c66c80210022332c3e685fe809b007c674403180621fec00f805d03d100c63fd801f006607a200fc01f008600140188261019900c602187fb04110086008803100920084026807700250136040804d003e004c0248175000901360088031009200843fd81e88043013c01040498362004e3fd80128077026466c4013802600d602e803280270874009801f84ca0042009c0430026021c46640138ff623d2008c011002606bc01940138ff6007c009821c80230044009c1b100250046008801f0ff60872008c033036200ec00881bf006900ee3fd8090803f010c009c0130a66015c019801f00ee2cf200fc01f00ae00cc056825504ea)) (q (ReplayFast.packedGroup 5 0x1c00080051a0900060048001000a001c67e4001800e00043fd80050086323c001800b001a076405e80dd08a60622006c00b000a001c0008043191e00344478d08801b002c00280070002010c02b8c8f009600a41398565001a114c010802504ce074c0ea801103ae07ac034877b03c5003600387fb000a345a005c003000a001c02b804b00521fec124800b001a0bbc1f4807d16ee346c03480ca8017001400380010086015c64788a10ff6006c0db8025162e2c3c0268b12800f026402b87fb0012002c26684c708e6001c2cd826703ce04640c68040800f02643fd84c70012133423982e309a2001c014802d0f36099c04c82c3083e15ac01581d48017015c06f8009009622840148017001e0b9c28286a3002610e421f80150ad6002a00ac09900521fec00f80548027037c45080170a0a01d404c802900121fec00f81b5004d003e02b800f0096037c0008043000600243fd8013194a036c22980bd0072035a009c001002600540c3800101ea099401c8b40802b000400a845304ca02f401c8b38802b1fec0128b3a80270094593400f80ae026400781d303ae000402180131959003e04c8001008632b40018267115a03942b28019004a2cca005c5ad03a9001600a800900161fec00e80990002010c002800f195a329465c803716cd0076004800b007a00bc00e803101e2030c01080830dde37bc3fd8023001a00045ad80bf11da2d5a018c0230076092435f40278132009c049889f014622aa00ec02f003a02640178023001a099c01a8c22803b0264011800d04ce092400c8d4f01ce2e4a005c09916620004021801d000a1fec01080311cda1bbc6e0803f054a016401981b7008a2cb44fb89f915ca2c941e080870d4e064414280b308560e0423c849f165217142b285eb00160b7a022c0c315b22bbc574806b01c500ce00e802100b21fec02f8315006501060008171115e073201fc001008600740248004807b0114000401d801200740148003078200ee1338052803b000400e802f00761fec5a2403b80421bbc00180a50782118c0868af480672b4401b8ade802b00540008033008600941248ca5015e32d200ac001002a00bc0218261004a0012019c025013200040218cac802b00041328014805f0004021803d005d007600e8009013200cc598816301323412019c0990066010c02080eb01322cc40078b90806702645908d1f0132010c64f800f1aa2223c45682671a9200fc0f28c62803b010c004803b008e00740278cef191229f453d8032809f010c0b18b1913f227dc57d80338042223c019401d808e00ec00e87fb008602e412481d11a2e058c00180191691) (ReplayFast.packedGroup 0 0x132))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26285 : (runProg 6 (evenMask 217) (s26285,get4 s26285 0) p26285).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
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
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h55 h57 h69 h74 h77 h85 h89 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u77 (R u65 Z449 65) 77) 89)
  have u13 := (R u77 Z618 77)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u93 := (R u89 (R u85 (R u77 Z1509 77) 85) 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u86 := (R (R (R u85 (R (R Z1093 u69 69) u81 81) 85) u93 93) u117 117)
  have u87 := (R (R (R u85 (R (R Z1094 u69 69) u81 81) 85) u93 93) u117 117)
  have u22 := (R u86 Z1095 86)
  have u23 := (R u87 Z1148 87)
  have u88 := (R u96 (R u87 (R u86 Z1229 86) 87) 96)
  have good : Claims4 f s26285 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4483,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z1420 32),(R (R Z6016 u55 55) u119 119),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2218,(R Z7213 u74 74),Z2218,Z2218⟩,Z3182⟩,⟨⟨(R u86 Z290 86),Z4729,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R Z1735 u2 2) u50 50),Z6544,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2361 48),Z7493,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3439⟩,⟨⟨Z580,Z5404,Z580,Z580⟩,⟨Z1870,Z6805,Z1870,Z1870⟩,⟨Z2574,Z7746,Z2574,Z2574⟩,Z3759⟩,⟨⟨(R Z986 u81 81),Z5781,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u48 Z2041 48),Z7008,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7836,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4029⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4575,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1487 u13 13) u21 21) u25 25),Z6092,(R (R (R Z1487 u13 13) u21 21) u25 25),(R (R (R Z1487 u13 13) u21 21) u25 25)⟩,⟨Z2239,(R Z7263 u74 74),Z2239,Z2239⟩,Z3264⟩,⟨⟨(R u87 Z345 87),Z4903,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1762,Z6608,Z1762,Z1762⟩,⟨(R u48 Z2403 48),Z7540,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3505⟩,⟨⟨(R Z694 u13 13),Z5651,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6856,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2670,Z7770,Z2670,Z2670⟩,Z3810⟩,⟨⟨Z1035,Z5826,Z1035,Z1035⟩,⟨Z2083,Z7035,Z2083,Z2083⟩,Z3006,Z4087⟩⟩,⟨⟨⟨Z173,Z4639,Z173,Z173⟩,⟨(R u96 (R u87 Z1603 87) 96),(R Z6212 u74 74),(R u96 (R u87 Z1603 87) 96),(R u96 (R u87 Z1603 87) 96)⟩,⟨(R u112 Z2275 112),(R (R (R Z7289 u55 55) u74 74) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3325⟩,⟨⟨(R Z403 u88 88),Z5255,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1811,(R (R Z6676 u55 55) u119 119),Z1811,Z1811⟩,⟨(R u48 Z2471 48),Z7594,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3642⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5706,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1958,(R (R Z6878 u55 55) u119 119),Z1958,Z1958⟩,⟨(R (R Z2756 u22 22) u50 50),(R (R Z7792 u55 55) u119 119),(R (R Z2756 u22 22) u50 50),(R (R Z2756 u22 22) u50 50)⟩,Z3854⟩,⟨⟨(R u87 (R u85 Z1188 85) 87),Z5853,(R u87 (R u85 Z1188 85) 87),(R u87 (R u85 Z1188 85) 87)⟩,⟨Z2145,(R (R Z7133 u55 55) u119 119),Z2145,Z2145⟩,Z3054,Z4183⟩⟩,⟨⟨⟨Z191,Z4699,Z191,Z191⟩,⟨(R u96 Z1654 96),Z6372,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2332,(R (R Z7366 u55 55) u119 119),Z2332,Z2332⟩,Z3385⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z5370 u93 93),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1844,(R Z6751 u74 74),Z1844,Z1844⟩,⟨(R u113 Z2508 113),Z7618,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3677⟩,⟨⟨(R u86 Z922 86),(R Z5742 u93 93),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z2004,Z6946,Z2004,Z2004⟩,⟨(R u113 Z2924 113),Z7810,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3878⟩,⟨⟨(R u89 Z1337 89),Z5871,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2185 u74 74),Z7157,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3108,Z4285⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4509,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1431 32),(R Z6036 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2226,(R Z7220 u74 74),Z2226,Z2226⟩,Z3201⟩,⟨⟨(R Z295 u69 69),Z4751,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1750,Z6560,Z1750,Z1750⟩,⟨(R u112 Z2375 112),Z7523,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3460⟩,⟨⟨(R Z613 u74 74),Z5411,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1879,Z6840,Z1879,Z1879⟩,⟨(R u113 Z2615 113),Z7756,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3763⟩,⟨⟨Z999,Z5786,Z999,Z999⟩,⟨(R u48 Z2048 48),Z7013,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2986,(R (R Z7844 u55 55) u119 119),Z2986,Z2986⟩,Z4041⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4601,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1532 32),Z6108,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2243 48),(R (R (R Z7268 u55 55) u74 74) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z354,Z5028,Z354,Z354⟩,⟨(R (R Z1788 u3 3) u51 51),Z6628,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2428 112),Z7544,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3515⟩,⟨⟨Z724,Z5671,Z724,Z724⟩,⟨Z1931,Z6860,Z1931,Z1931⟩,⟨Z2676,Z7774,Z2676,Z2676⟩,Z3826⟩,⟨⟨(R Z1040 u88 88),Z5836,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z7045 u74 74),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,(R (R Z3023 u51 51) u57 57),Z4101⟩⟩,⟨⟨⟨Z179,Z4663,Z179,Z179⟩,⟨(R u96 (R u87 Z1607 87) 96),(R Z6228 u74 74),(R u96 (R u87 Z1607 87) 96),(R u96 (R u87 Z1607 87) 96)⟩,⟨(R u112 Z2285 112),(R (R Z7316 u55 55) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3331⟩,⟨⟨Z472,Z5309,Z472,Z472⟩,⟨Z1815,(R (R Z6697 u55 55) u119 119),Z1815,Z1815⟩,⟨(R u112 Z2475 112),Z7600,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3652⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5714 u93 93),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1963,Z6882,Z1963,Z1963⟩,⟨(R u86 Z2779 86),Z7797,(R u86 Z2779 86),(R u86 Z2779 86)⟩,Z3859⟩,⟨⟨(R u32 Z1221 32),Z5859,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2155,Z7143,Z2155,Z2155⟩,Z3075,Z4227⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4711,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6392,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u77 Z2336 77),(R (R Z7373 u55 55) u119 119),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3397⟩,⟨⟨Z546,Z5376,Z546,Z546⟩,⟨Z1848,(R Z6759 u74 74),Z1848,Z1848⟩,⟨(R u113 Z2518 113),(R (R Z7627 u55 55) u119 119),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3699⟩,⟨⟨(R u86 Z926 86),(R Z5748 u93 93),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z2016,Z6961,Z2016,Z2016⟩,⟨(R u113 Z2933 113),Z7815,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3975⟩,⟨⟨(R Z1359 u74 74),Z5956,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2189,Z7165,Z2189,Z2189⟩,Z3119,Z4301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z4525 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1445 96),Z6052,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2230,(R Z7226 u74 74),Z2230,Z2230⟩,Z3208⟩,⟨⟨(R Z322 u3 3),Z4837,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1754,Z6576,Z1754,Z1754⟩,⟨(R u112 Z2385 112),Z7528,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3491⟩,⟨⟨(R u77 Z648 77),Z5416,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1891,(R (R Z6844 u55 55) u119 119),Z1891,Z1891⟩,⟨Z2628,Z7761,Z2628,Z2628⟩,Z3769⟩,⟨⟨Z1015,Z5811,Z1015,Z1015⟩,⟨(R u112 Z2064 112),(R (R Z7018 u55 55) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2993,(R (R Z7850 u55 55) u119 119),Z2993,Z2993⟩,Z4051⟩⟩,⟨⟨⟨Z141,Z4615,Z141,Z141⟩,⟨(R u96 Z1558 96),(R (R Z6156 u55 55) u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2254 48),(R Z7272 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z374,Z5164,Z374,Z374⟩,⟨Z1797,Z6644,Z1797,Z1797⟩,⟨(R u112 Z2432 112),(R (R Z7557 u55 55) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3613⟩,⟨⟨(R Z747 u13 13),Z5684,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1946,(R (R Z6865 u55 55) u119 119),Z1946,Z1946⟩,⟨Z2680,(R (R Z7778 u55 55) u119 119),Z2680,Z2680⟩,Z3830⟩,⟨⟨(R u86 (R u85 Z1128 85) 86),Z5843,(R u86 (R u85 Z1128 85) 86),(R u86 (R u85 Z1128 85) 86)⟩,⟨Z2121,Z7060,Z2121,Z2121⟩,Z3044,Z4113⟩⟩,⟨⟨⟨Z183,Z4671,Z183,Z183⟩,⟨(R u32 Z1633 32),Z6260,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2306,Z7325,Z2306,Z2306⟩,Z3339⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5355,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1820,Z6713,Z1820,Z1820⟩,⟨(R u112 Z2481 112),Z7606,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3658⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5724 u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1971,(R Z6904 u74 74),Z1971,Z1971⟩,⟨(R Z2864 u55 55),Z7801,(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3863⟩,⟨⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5863,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨Z2164,(R (R Z7148 u55 55) u119 119),Z2164,Z2164⟩,Z3092,Z4243⟩⟩,⟨⟨⟨Z262,Z4716,Z262,Z262⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6412,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u77 Z2341 77),Z7377,(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3422⟩,⟨⟨Z557,Z5381,Z557,Z557⟩,⟨Z1856,Z6766,Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z7734,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3706⟩,⟨⟨Z936,Z5760,Z936,Z936⟩,⟨Z2025,Z6970,Z2025,Z2025⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7820,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩,Z3999⟩,⟨⟨(R u89 Z1389 89),Z5980,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2203,Z7172,Z2203,Z2203⟩,(R Z3152 u117 117),Z4309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z4541 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1452 96),Z6076,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2235,(R Z7257 u74 74),Z2235,Z2235⟩,(R Z3259 u119 119)⟩,⟨⟨Z335,Z4875,Z335,Z335⟩,⟨Z1758,Z6596,Z1758,Z1758⟩,⟨(R u112 Z2389 112),Z7534,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3498⟩,⟨⟨(R (R u77 (R (R Z669 u69 69) u73 73) 77) u93 93),Z5624,(R (R u77 (R (R Z669 u69 69) u73 73) 77) u93 93),(R (R u77 (R (R Z669 u69 69) u73 73) 77) u93 93)⟩,⟨Z1897,Z6848,Z1897,Z1897⟩,⟨Z2648,Z7766,Z2648,Z2648⟩,Z3794⟩,⟨⟨Z1023,Z5815,Z1023,Z1023⟩,⟨(R u112 Z2071 112),Z7025,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2997,(R Z4077 u93 93)⟩⟩,⟨⟨⟨Z161,Z4623,Z161,Z161⟩,⟨(R u32 Z1575 32),(R Z6184 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2266,(R Z7280 u74 74),Z2266,Z2266⟩,Z3320⟩,⟨⟨Z380,Z5202,Z380,Z380⟩,⟨Z1801,(R (R Z6660 u55 55) u119 119),Z1801,Z1801⟩,⟨(R u112 Z2436 112),(R (R Z7563 u55 55) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3632⟩,⟨⟨(R u77 Z764 77),Z5695,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1954,Z6871,Z1954,Z1954⟩,⟨Z2734,Z7784,Z2734,Z2734⟩,Z3847⟩,⟨⟨(R u86 Z1140 86),Z5849,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R Z2135 u73 73),Z7082,(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3048,(R Z4145 u93 93)⟩⟩,⟨⟨⟨Z187,Z4691,Z187,Z187⟩,⟨(R u96 Z1644 96),Z6276,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2327,(R (R Z7358 u55 55) u119 119),Z2327,Z2327⟩,Z3357⟩,⟨⟨Z522,Z5362,Z522,Z522⟩,⟨Z1834,(R Z6731 u74 74),Z1834,Z1834⟩,⟨(R u49 Z2500 49),(R (R Z7614 u55 55) u119 119),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3671⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R Z5738 u93 93),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1977,(R (R (R Z6913 u55 55) u74 74) u119 119),Z1977,Z1977⟩,⟨(R (R Z2890 u88 88) u119 119),Z7805,(R (R Z2890 u88 88) u119 119),(R (R Z2890 u88 88) u119 119)⟩,Z3869⟩,⟨⟨Z1327,Z5867,Z1327,Z1327⟩,⟨Z2176,Z7152,Z2176,Z2176⟩,Z3103,Z4251⟩⟩,⟨⟨⟨Z286,Z4721,Z286,Z286⟩,⟨Z1712,Z6536,Z1712,Z1712⟩,⟨(R u48 Z2350 48),(R (R Z7388 u55 55) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3433⟩,⟨⟨(R Z564 u73 73),Z5391,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1864,(R (R Z6775 u55 55) u119 119),Z1864,Z1864⟩,⟨(R u113 Z2555 113),Z7741,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3730⟩,⟨⟨(R u87 Z967 87),Z5776,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u48 Z2032 48),Z7001,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2962,(R (R Z7827 u55 55) u119 119),Z2962,Z2962⟩,Z4019⟩,⟨⟨(R u89 Z1401 89),Z5999,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2208,(R Z7205 u74 74),Z2208,Z2208⟩,(R (R Z3157 u93 93) u117 117),Z4459⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4493,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1425 32),Z6020,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2219,(R Z7214 u74 74),Z2219,Z2219⟩,Z3184⟩,⟨⟨Z291,Z4731,Z291,Z291⟩,⟨(R (R Z1736 u2 2) u50 50),Z6548,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2362 48),Z7494,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3452⟩,⟨⟨Z588,Z5405,Z588,Z588⟩,⟨Z1871,Z6811,Z1871,Z1871⟩,⟨(R u113 Z2603 113),Z7747,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3760⟩,⟨⟨Z989,Z5782,Z989,Z989⟩,⟨(R u48 Z2044 48),Z7009,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7838 u55 55) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4031⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4579,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 Z1520 32),Z6096,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2240,(R Z7265 u74 74),Z2240,Z2240⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u87 Z346 87),Z4921,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1763,(R (R Z6616 u55 55) u119 119),Z1763,Z1763⟩,⟨(R u48 Z2404 48),Z7541,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3506⟩,⟨⟨(R Z695 u13 13),Z5652,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6857,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2673,Z7771,Z2673,Z2673⟩,Z3813⟩,⟨⟨(R Z1036 u88 88),Z5827,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2105 u9 9),Z7036,(R Z2105 u9 9),(R Z2105 u9 9)⟩,Z3009,Z4091⟩⟩,⟨⟨⟨Z174,Z4643,Z174,Z174⟩,⟨(R u96 Z1604 96),(R Z6216 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2279 112),(R Z7290 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3326⟩,⟨⟨(R Z404 u88 88),Z5257,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1812,Z6680,Z1812,Z1812⟩,⟨(R u112 Z2472 112),Z7596,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3644⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5707,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1959,(R (R Z6879 u55 55) u119 119),Z1959,Z1959⟩,⟨(R (R Z2759 u22 22) u50 50),(R (R Z7793 u55 55) u119 119),(R (R Z2759 u22 22) u50 50),(R (R Z2759 u22 22) u50 50)⟩,Z3855⟩,⟨⟨(R (R (R u87 Z1199 87) u88 88) u119 119),Z5855,(R (R (R u87 Z1199 87) u88 88) u119 119),(R (R (R u87 Z1199 87) u88 88) u119 119)⟩,⟨Z2146,Z7137,Z2146,Z2146⟩,Z3066,Z4185⟩⟩,⟨⟨⟨Z192,Z4701,Z192,Z192⟩,⟨(R u96 Z1657 96),Z6380,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2333,Z7370,Z2333,Z2333⟩,Z3393⟩,⟨⟨Z543,(R Z5371 u93 93),Z543,Z543⟩,⟨Z1845,(R Z6754 u74 74),Z1845,Z1845⟩,⟨(R u113 Z2509 113),(R (R Z7623 u55 55) u119 119),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3680⟩,⟨⟨Z923,(R Z5743 u93 93),Z923,Z923⟩,⟨Z2007,Z6950,Z2007,Z2007⟩,⟨(R u113 Z2927 113),(R (R Z7812 u55 55) u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3881⟩,⟨⟨(R u89 Z1338 89),Z5872,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2186 u74 74),(R (R Z7159 u55 55) u119 119),(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3109,Z4287⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4511,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z1432 32),Z6040,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2227,(R Z7222 u74 74),Z2227,Z2227⟩,Z3205⟩,⟨⟨Z300,Z4783,Z300,Z300⟩,⟨Z1751,Z6564,Z1751,Z1751⟩,⟨(R u112 Z2376 112),Z7524,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3462⟩,⟨⟨(R Z614 u74 74),Z5413,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1880,Z6841,Z1880,Z1880⟩,⟨(R u113 Z2616 113),Z7757,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3764⟩,⟨⟨Z1005,Z5787,Z1005,Z1005⟩,⟨(R u48 Z2050 48),Z7014,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2988,(R (R Z7845 u55 55) u119 119),Z2988,Z2988⟩,Z4043⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4607,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1535 32),Z6116,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2247 48),(R Z7269 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z356,Z5053,Z356,Z356⟩,⟨(R (R Z1789 u3 3) u51 51),Z6632,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2429 112),Z7545,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3564⟩,⟨⟨Z741,Z5679,Z741,Z741⟩,⟨Z1934,Z6861,Z1934,Z1934⟩,⟨Z2677,Z7775,Z2677,Z2677⟩,Z3827⟩,⟨⟨(R Z1041 u88 88),Z5837,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2110,(R (R (R Z7049 u55 55) u74 74) u119 119),Z2110,Z2110⟩,Z3028,Z4103⟩⟩,⟨⟨⟨Z180,Z4665,Z180,Z180⟩,⟨(R u96 Z1608 96),(R Z6232 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2286 112),Z7318,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3333⟩,⟨⟨Z475,Z5311,Z475,Z475⟩,⟨Z1817,(R (R Z6700 u55 55) u119 119),Z1817,Z1817⟩,⟨(R u112 Z2477 112),(R (R Z7601 u55 55) u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3653⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5715 u93 93),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1967,Z6883,Z1967,Z1967⟩,⟨(R u86 Z2780 86),Z7798,(R u86 Z2780 86),(R u86 Z2780 86)⟩,Z3860⟩,⟨⟨(R u89 Z1284 89),Z5860,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2156,Z7144,Z2156,Z2156⟩,Z3077,Z4231⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4712,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6396,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2338,Z7374,Z2338,Z2338⟩,Z3399⟩,⟨⟨Z547,Z5377,Z547,Z547⟩,⟨Z1850,(R (R (R Z6760 u55 55) u74 74) u119 119),Z1850,Z1850⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R Z7629 u55 55) u119 119),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3701⟩,⟨⟨(R u86 Z927 86),(R Z5749 u93 93),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z2018,Z6964,Z2018,Z2018⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7816,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,Z3979⟩,⟨⟨Z1360,Z5960,Z1360,Z1360⟩,⟨Z2193,(R (R Z7168 u55 55) u119 119),Z2193,Z2193⟩,Z3120,Z4303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z4529 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1446 96),Z6062,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2231,(R Z7248 u74 74),Z2231,Z2231⟩,Z3210⟩,⟨⟨(R (R Z323 u3 3) u23 23),Z4843,(R (R Z323 u3 3) u23 23),(R (R Z323 u3 3) u23 23)⟩,⟨Z1755,Z6580,Z1755,Z1755⟩,⟨(R u112 Z2386 112),Z7530,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3493⟩,⟨⟨(R (R u77 (R (R Z665 u69 69) u73 73) 77) u93 93),Z5417,(R (R u77 (R (R Z665 u69 69) u73 73) 77) u93 93),(R (R u77 (R (R Z665 u69 69) u73 73) 77) u93 93)⟩,⟨Z1892,Z6845,Z1892,Z1892⟩,⟨Z2645,(R (R Z7763 u55 55) u119 119),Z2645,Z2645⟩,Z3771⟩,⟨⟨Z1017,Z5812,Z1017,Z1017⟩,⟨(R u112 Z2065 112),Z7019,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2994,(R (R Z7851 u55 55) u119 119),Z2994,Z2994⟩,Z4059⟩⟩,⟨⟨⟨Z158,Z4617,Z158,Z158⟩,⟨(R u96 (R u86 Z1559 86) 96),Z6160,(R u96 (R u86 Z1559 86) 96),(R u96 (R u86 Z1559 86) 96)⟩,⟨(R u48 Z2255 48),(R (R (R Z7274 u55 55) u74 74) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3317⟩,⟨⟨Z377,Z5189,Z377,Z377⟩,⟨Z1798,Z6648,Z1798,Z1798⟩,⟨(R u112 Z2433 112),Z7560,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3615⟩,⟨⟨(R Z748 u13 13),Z5686,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1950,Z6866,Z1950,Z1950⟩,⟨(R u49 Z2686 49),Z7779,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3831⟩,⟨⟨(R u86 (R u85 Z1129 85) 86),Z5844,(R u86 (R u85 Z1129 85) 86),(R u86 (R u85 Z1129 85) 86)⟩,⟨(R Z2131 u73 73),(R (R Z7064 u55 55) u119 119),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3045,Z4115⟩⟩,⟨⟨⟨Z184,Z4685,Z184,Z184⟩,⟨(R u32 Z1636 32),Z6268,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2312,(R (R Z7328 u55 55) u119 119),Z2312,Z2312⟩,Z3341⟩,⟨⟨Z512,Z5357,Z512,Z512⟩,⟨Z1821,Z6722,Z1821,Z1821⟩,⟨(R u112 Z2482 112),Z7607,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3660⟩,⟨⟨Z883,(R Z5734 u93 93),Z883,Z883⟩,⟨Z1972,(R Z6909 u74 74),Z1972,Z1972⟩,⟨(R Z2865 u55 55),Z7802,(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3864⟩,⟨⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u93 93),Z5864,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u93 93),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u93 93)⟩,⟨Z2167,Z7149,Z2167,Z2167⟩,Z3098,Z4245⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u22 22),Z4717,(R (R Z270 u2 2) u22 22),(R (R Z270 u2 2) u22 22)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6428,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2342,Z7378,Z2342,Z2342⟩,Z3424⟩,⟨⟨(R Z559 u73 73),Z5387,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1857,Z6770,Z1857,Z1857⟩,⟨(R u113 Z2552 113),(R (R Z7737 u55 55) u119 119),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3708⟩,⟨⟨(R (R (R Z959 u3 3) u23 23) u51 51),Z5764,(R (R (R Z959 u3 3) u23 23) u51 51),(R (R (R Z959 u3 3) u23 23) u51 51)⟩,⟨(R Z2027 u119 119),Z6995,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2946,Z7821,Z2946,Z2946⟩,(R Z4005 u93 93)⟩,⟨⟨Z1394,Z5992,Z1394,Z1394⟩,⟨Z2204,(R Z7175 u74 74),Z2204,Z2204⟩,(R (R Z3153 u93 93) u117 117),(R Z4425 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),(R Z4549 u93 93),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u96 Z1456 96),Z6080,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2236,(R Z7258 u74 74),Z2236,Z2236⟩,Z3260⟩,⟨⟨(R u87 Z336 87),Z4892,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1759,Z6601,Z1759,Z1759⟩,⟨(R u112 Z2390 112),(R (R Z7535 u55 55) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3500⟩,⟨⟨(R (R u77 (R (R Z670 u69 69) u73 73) 77) u93 93),Z5635,(R (R u77 (R (R Z670 u69 69) u73 73) 77) u93 93),(R (R u77 (R (R Z670 u69 69) u73 73) 77) u93 93)⟩,⟨Z1899,Z6849,Z1899,Z1899⟩,⟨(R (R Z2652 u50 50) u51 51),Z7767,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3797⟩,⟨⟨Z1025,Z5816,Z1025,Z1025⟩,⟨(R u112 Z2073 112),(R (R Z7027 u55 55) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2998,Z4081⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4627,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u32 Z1576 32),(R Z6200 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2269 112),(R (R (R Z7283 u55 55) u74 74) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3321⟩,⟨⟨Z392,Z5207,Z392,Z392⟩,⟨Z1808,Z6664,Z1808,Z1808⟩,⟨(R u112 Z2437 112),Z7589,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3635⟩,⟨⟨(R u77 Z765 77),Z5697,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1955,Z6873,Z1955,Z1955⟩,⟨Z2736,Z7786,Z2736,Z2736⟩,Z3849⟩,⟨⟨(R (R u86 Z1147 86) u88 88),Z5850,(R (R u86 Z1147 86) u88 88),(R (R u86 Z1147 86) u88 88)⟩,⟨Z2136,(R (R Z7091 u55 55) u119 119),Z2136,Z2136⟩,Z3050,Z4169⟩⟩,⟨⟨⟨Z188,Z4692,Z188,Z188⟩,⟨(R u96 Z1647 96),(R (R Z6280 u55 55) u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u77 Z2328 77),Z7359,(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3375⟩,⟨⟨Z531,(R Z5363 u93 93),Z531,Z531⟩,⟨Z1837,Z6740,Z1837,Z1837⟩,⟨(R u49 Z2501 49),Z7615,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3672⟩,⟨⟨(R (R (R Z908 u2 2) u22 22) u50 50),(R Z5739 u93 93),(R (R (R Z908 u2 2) u22 22) u50 50),(R (R (R Z908 u2 2) u22 22) u50 50)⟩,⟨Z1990,(R Z6916 u74 74),Z1990,Z1990⟩,⟨(R (R Z2891 u88 88) u119 119),Z7806,(R (R Z2891 u88 88) u119 119),(R (R Z2891 u88 88) u119 119)⟩,Z3874⟩,⟨⟨(R Z1329 u25 25),Z5868,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2179,Z7153,Z2179,Z2179⟩,Z3104,Z4267⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4723,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1723,Z6537,Z1723,Z1723⟩,⟨(R u48 Z2351 48),(R (R Z7392 u55 55) u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3434⟩,⟨⟨Z567,Z5393,Z567,Z567⟩,⟨Z1865,Z6798,Z1865,Z1865⟩,⟨(R u113 Z2556 113),Z7742,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3733⟩,⟨⟨(R u87 Z968 87),Z5777,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u48 Z2035 48),Z7002,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2965,(R (R Z7828 u55 55) u119 119),Z2965,Z2965⟩,Z4021⟩,⟨⟨(R u89 Z1402 89),Z6004,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2209,(R Z7207 u74 74),Z2209,Z2209⟩,Z3158,Z4461⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4499,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z6024,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2223,(R Z7217 u74 74),Z2223,Z2223⟩,Z3189⟩,⟨⟨(R u86 Z292 86),Z4732,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R (R Z1737 u2 2) u50 50),Z6552,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2363 48),(R (R Z7497 u55 55) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3454⟩,⟨⟨Z590,Z5409,Z590,Z590⟩,⟨Z1873,Z6813,Z1873,Z1873⟩,⟨(R u113 Z2604 113),(R (R Z7750 u55 55) u119 119),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3761⟩,⟨⟨Z992,Z5784,Z992,Z992⟩,⟨(R u48 Z2045 48),Z7010,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2978,(R (R Z7839 u55 55) u119 119),Z2978,Z2978⟩,Z4035⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4583,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1523 32),Z6100,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2241,(R Z7266 u74 74),Z2241,Z2241⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z348 u69 69),Z4940,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1765,Z6620,Z1765,Z1765⟩,⟨(R u48 Z2409 48),(R (R Z7542 u55 55) u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3510⟩,⟨⟨Z697,Z5668,Z697,Z697⟩,⟨Z1924,Z6858,Z1924,Z1924⟩,⟨Z2674,(R (R Z7772 u55 55) u119 119),Z2674,Z2674⟩,Z3814⟩,⟨⟨(R Z1037 u88 88),Z5832,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z7037 u74 74),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3018,Z4093⟩⟩,⟨⟨⟨Z175,Z4647,Z175,Z175⟩,⟨(R u96 Z1605 96),(R (R (R Z6220 u55 55) u74 74) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2280 112),(R Z7292 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3327⟩,⟨⟨(R Z405 u88 88),Z5284,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1813,(R (R Z6692 u55 55) u119 119),Z1813,Z1813⟩,⟨(R u112 Z2473 112),Z7597,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3649⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5712 u93 93),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1960,(R (R Z6880 u55 55) u119 119),Z1960,Z1960⟩,⟨Z2774,Z7794,Z2774,Z2774⟩,Z3857⟩,⟨⟨(R u32 Z1218 32),Z5856,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2153,Z7138,Z2153,Z2153⟩,Z3073,(R Z4209 u93 93)⟩⟩,⟨⟨⟨Z193,Z4703,Z193,Z193⟩,⟨(R u96 (R Z1658 u88 88) 96),Z6384,(R u96 (R Z1658 u88 88) 96),(R u96 (R Z1658 u88 88) 96)⟩,⟨(R u77 Z2334 77),Z7371,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3394⟩,⟨⟨Z544,(R Z5372 u93 93),Z544,Z544⟩,⟨Z1846,(R Z6756 u74 74),Z1846,Z1846⟩,⟨(R u113 Z2512 113),Z7625,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3684⟩,⟨⟨Z924,(R Z5744 u93 93),Z924,Z924⟩,⟨Z2010,Z6951,Z2010,Z2010⟩,⟨(R u113 (R u89 Z2928 89) 113),(R (R Z7813 u55 55) u119 119),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,Z3885⟩,⟨⟨(R u89 Z1340 89),Z5874,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2187 u74 74),Z7162,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3114,Z4293⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z4512,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u96 Z1440 96),Z6046,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2228,(R (R (R Z7223 u55 55) u74 74) u119 119),Z2228,Z2228⟩,Z3206⟩,⟨⟨Z304,Z4793,Z304,Z304⟩,⟨Z1752,Z6568,Z1752,Z1752⟩,⟨(R u112 Z2377 112),Z7526,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3488⟩,⟨⟨Z616,Z5414,Z616,Z616⟩,⟨Z1881,Z6842,Z1881,Z1881⟩,⟨(R u113 Z2617 113),Z7758,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3765⟩,⟨⟨Z1010,Z5788,Z1010,Z1010⟩,⟨(R u112 Z2058 112),Z7015,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2989,Z7848,Z2989,Z2989⟩,Z4045⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4609,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u96 (R u86 Z1556 86) 96),Z6144,(R u96 (R u86 Z1556 86) 96),(R u96 (R u86 Z1556 86) 96)⟩,⟨(R u48 Z2248 48),(R Z7270 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z359,Z5056,Z359,Z359⟩,⟨(R (R Z1791 u3 3) u51 51),Z6636,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2430 112),(R (R Z7548 u55 55) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3589⟩,⟨⟨Z742,Z5681,Z742,Z742⟩,⟨Z1943,Z6862,Z1943,Z1943⟩,⟨Z2678,Z7776,Z2678,Z2678⟩,Z3828⟩,⟨⟨(R u86 (R u85 Z1126 85) 86),Z5841,(R u86 (R u85 Z1126 85) 86),(R u86 (R u85 Z1126 85) 86)⟩,⟨Z2112,(R Z7051 u74 74),Z2112,Z2112⟩,Z3035,Z4107⟩⟩,⟨⟨⟨Z181,Z4667,Z181,Z181⟩,⟨(R u32 Z1628 32),Z6240,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2287 112),Z7319,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3335⟩,⟨⟨Z478,Z5312,Z478,Z478⟩,⟨Z1818,Z6704,Z1818,Z1818⟩,⟨(R u112 Z2478 112),Z7603,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3654⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5716 u93 93),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1968,(R (R Z6897 u55 55) u119 119),Z1968,Z1968⟩,⟨(R Z2781 u117 117),(R (R Z7799 u55 55) u119 119),(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3861⟩,⟨⟨(R (R u89 (R (R Z1301 u73 73) u81 81) 89) u93 93),Z5861,(R (R u89 (R (R Z1301 u73 73) u81 81) 89) u93 93),(R (R u89 (R (R Z1301 u73 73) u81 81) 89) u93 93)⟩,⟨Z2158,Z7145,Z2158,Z2158⟩,Z3078,Z4233⟩⟩,⟨⟨⟨Z247,Z4713,Z247,Z247⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6398,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u77 Z2339 77),Z7375,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3417⟩,⟨⟨Z548,Z5379,Z548,Z548⟩,⟨Z1852,(R Z6762 u74 74),Z1852,Z1852⟩,⟨(R u113 Z2549 113),Z7631,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3703⟩,⟨⟨(R u86 Z928 86),(R Z5750 u93 93),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z2021,Z6966,Z2021,Z2021⟩,⟨(R u113 Z2936 113),Z7817,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3983⟩,⟨⟨Z1380,(R Z5964 u74 74),Z1380,Z1380⟩,⟨Z2201,(R (R Z7169 u55 55) u119 119),Z2201,Z2201⟩,Z3121,Z4305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z4533 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1450 96),Z6064,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2232,(R Z7249 u74 74),Z2232,Z2232⟩,Z3211⟩,⟨⟨(R u87 Z332 87),Z4846,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1756,Z6584,Z1756,Z1756⟩,⟨(R u112 Z2387 112),Z7531,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3495⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z5597,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨Z1894,Z6846,Z1894,Z1894⟩,⟨Z2646,(R (R Z7764 u55 55) u119 119),Z2646,Z2646⟩,Z3773⟩,⟨⟨Z1018,Z5813,Z1018,Z1018⟩,⟨(R u112 Z2067 112),Z7020,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2995,Z7852,Z2995,Z2995⟩,Z4071⟩⟩,⟨⟨⟨Z159,Z4619,Z159,Z159⟩,⟨(R u96 (R u86 Z1560 86) 96),Z6164,(R u96 (R u86 Z1560 86) 96),(R u96 (R u86 Z1560 86) 96)⟩,⟨(R u48 Z2259 48),(R Z7277 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3318⟩,⟨⟨Z378,Z5192,Z378,Z378⟩,⟨Z1799,Z6652,Z1799,Z1799⟩,⟨(R u112 Z2434 112),(R (R Z7561 u55 55) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3616⟩,⟨⟨Z749,Z5692,Z749,Z749⟩,⟨Z1951,Z6867,Z1951,Z1951⟩,⟨(R u49 Z2687 49),Z7780,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3832⟩,⟨⟨(R u86 (R u85 Z1130 85) 86),Z5847,(R u86 (R u85 Z1130 85) 86),(R u86 (R u85 Z1130 85) 86)⟩,⟨(R Z2133 u73 73),Z7066,(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3046,Z4117⟩⟩,⟨⟨⟨Z185,Z4687,Z185,Z185⟩,⟨(R u32 Z1642 32),Z6270,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2317 u13 13),Z7330,(R Z2317 u13 13),(R Z2317 u13 13)⟩,Z3351⟩,⟨⟨Z518,Z5359,Z518,Z518⟩,⟨Z1822,Z6723,Z1822,Z1822⟩,⟨(R u112 Z2484 112),(R (R Z7608 u55 55) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3665⟩,⟨⟨(R (R Z904 u2 2) u22 22),(R Z5735 u93 93),(R (R Z904 u2 2) u22 22),(R (R Z904 u2 2) u22 22)⟩,⟨Z1974,(R Z6910 u74 74),Z1974,Z1974⟩,⟨Z2866,Z7803,Z2866,Z2866⟩,Z3866⟩,⟨⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u93 93),Z5865,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u93 93),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u93 93)⟩,⟨Z2168,Z7150,Z2168,Z2168⟩,Z3099,Z4247⟩⟩,⟨⟨⟨Z284,Z4719,Z284,Z284⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6436 u55 55) u119 119),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2348,(R (R Z7379 u55 55) u119 119),Z2348,Z2348⟩,Z3427⟩,⟨⟨(R Z560 u73 73),Z5388,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1858,Z6771,Z1858,Z1858⟩,⟨(R u113 Z2553 113),Z7738,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3710⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5765,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z2028 u119 119),(R (R Z6997 u55 55) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2958,(R (R Z7823 u55 55) u119 119),Z2958,Z2958⟩,Z4011⟩,⟨⟨(R u89 Z1397 89),Z5996,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2205,(R (R (R Z7184 u55 55) u74 74) u119 119),Z2205,Z2205⟩,(R (R Z3155 u93 93) u117 117),Z4441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4563,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 Z1457 96),Z6084,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2237,(R (R (R Z7261 u55 55) u74 74) u119 119),Z2237,Z2237⟩,(R Z3261 u119 119)⟩,⟨⟨(R u87 Z343 87),Z4900,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1760,Z6603,Z1760,Z1760⟩,⟨Z2401,Z7538,Z2401,Z2401⟩,Z3501⟩,⟨⟨Z671,Z5636,Z671,Z671⟩,⟨(R Z1919 u69 69),(R (R Z6852 u55 55) u119 119),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2664,Z7768,Z2664,Z2664⟩,Z3799⟩,⟨⟨Z1029,Z5823,Z1029,Z1029⟩,⟨(R u112 Z2074 112),Z7029,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2999,Z4083⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4629,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1578 32),(R Z6204 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2273 112),(R (R (R Z7287 u55 55) u74 74) u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3322⟩,⟨⟨(R Z400 u88 88),Z5246,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1809,Z6668,Z1809,Z1809⟩,⟨(R u48 Z2457 48),Z7590,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3639⟩,⟨⟨Z775,Z5702,Z775,Z775⟩,⟨Z1956,(R (R Z6874 u55 55) u119 119),Z1956,Z1956⟩,⟨Z2748,(R (R Z7787 u55 55) u119 119),Z2748,Z2748⟩,Z3852⟩,⟨⟨(R u87 (R u85 Z1185 85) 87),Z5851,(R u87 (R u85 Z1185 85) 87),(R u87 (R u85 Z1185 85) 87)⟩,⟨Z2139,(R (R Z7103 u55 55) u119 119),Z2139,Z2139⟩,Z3051,Z4175⟩⟩,⟨⟨⟨Z189,Z4693,Z189,Z189⟩,⟨(R u96 Z1648 96),Z6284,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2329,Z7360,Z2329,Z2329⟩,Z3380⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z5368 u93 93),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1840,(R (R Z6744 u55 55) u119 119),Z1840,Z1840⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z7616,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3674⟩,⟨⟨(R u86 Z920 86),(R Z5740 u93 93),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1995,Z6925,Z1995,Z1995⟩,⟨(R Z2892 u88 88),Z7807,(R Z2892 u88 88),(R Z2892 u88 88)⟩,Z3875⟩,⟨⟨Z1333,Z5869,Z1333,Z1333⟩,⟨Z2183,(R (R Z7154 u55 55) u119 119),Z2183,Z2183⟩,Z3105,(R Z4269 u93 93)⟩⟩,⟨⟨⟨Z288,Z4725,Z288,Z288⟩,⟨(R Z1733 u50 50),Z6539,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2352 48),(R (R Z7393 u55 55) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3436⟩,⟨⟨Z568,Z5394,Z568,Z568⟩,⟨Z1866,(R (R Z6802 u55 55) u119 119),Z1866,Z1866⟩,⟨(R u113 Z2557 113),(R (R Z7744 u55 55) u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3756⟩,⟨⟨Z971,Z5779,Z971,Z971⟩,⟨(R u48 Z2038 48),Z7003,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7829 u55 55) u119 119),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4023⟩,⟨⟨Z1411,Z6008,Z1411,Z1411⟩,⟨Z2210,(R (R (R Z7211 u55 55) u74 74) u119 119),Z2210,Z2210⟩,Z3163,Z4463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4505,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z1430 32),Z6028,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2224,(R Z7218 u74 74),Z2224,Z2224⟩,Z3190⟩,⟨⟨(R u86 Z293 86),Z4733,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1749,(R (R Z6556 u55 55) u119 119),Z1749,Z1749⟩,⟨(R u48 Z2364 48),Z7500,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3456⟩,⟨⟨Z591,Z5410,Z591,Z591⟩,⟨Z1875,Z6839,Z1875,Z1875⟩,⟨(R u113 Z2605 113),Z7751,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3762⟩,⟨⟨Z993,Z5785,Z993,Z993⟩,⟨(R u48 Z2047 48),(R (R Z7012 u55 55) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2984,Z7840,Z2984,Z2984⟩,Z4039⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4587,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1531 32),(R Z6104 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2242,(R Z7267 u74 74),Z2242,Z2242⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z353,Z5001,Z353,Z353⟩,⟨Z1770,Z6624,Z1770,Z1770⟩,⟨(R u48 Z2410 48),Z7543,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3512⟩,⟨⟨(R Z723 u74 74),Z5669,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1930,(R (R Z6859 u55 55) u119 119),Z1930,Z1930⟩,⟨Z2675,Z7773,Z2675,Z2675⟩,Z3823⟩,⟨⟨(R Z1038 u88 88),Z5834,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z7044 u74 74),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,(R (R Z3020 u51 51) u57 57),Z4095⟩⟩,⟨⟨⟨Z177,Z4659,Z177,Z177⟩,⟨(R u96 (R u87 Z1606 87) 96),(R Z6224 u74 74),(R u96 (R u87 Z1606 87) 96),(R u96 (R u87 Z1606 87) 96)⟩,⟨(R u112 Z2281 112),Z7312,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3328⟩,⟨⟨Z471,Z5297,Z471,Z471⟩,⟨Z1814,(R (R Z6696 u55 55) u119 119),Z1814,Z1814⟩,⟨(R u112 Z2474 112),Z7598,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3651⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5713 u93 93),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1962,Z6881,Z1962,Z1962⟩,⟨(R u86 Z2776 86),Z7795,(R u86 Z2776 86),(R u86 Z2776 86)⟩,Z3858⟩,⟨⟨(R u32 Z1219 32),Z5857,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2154,(R (R Z7141 u55 55) u119 119),Z2154,Z2154⟩,Z3074,Z4225⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4705,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1659,(R (R Z6388 u55 55) u119 119),Z1659,Z1659⟩,⟨Z2335,Z7372,Z2335,Z2335⟩,Z3395⟩,⟨⟨Z545,Z5374,Z545,Z545⟩,⟨Z1847,(R Z6757 u74 74),Z1847,Z1847⟩,⟨(R u113 Z2513 113),Z7626,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3697⟩,⟨⟨Z925,(R Z5747 u93 93),Z925,Z925⟩,⟨Z2014,(R (R Z6955 u55 55) u119 119),Z2014,Z2014⟩,⟨(R u113 Z2930 113),(R (R Z7814 u55 55) u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3954⟩,⟨⟨(R u89 Z1342 89),Z5930,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2188 u74 74),(R (R Z7163 u55 55) u119 119),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3115,Z4299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4513 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1444 96),Z6048,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2229,(R Z7224 u74 74),Z2229,Z2229⟩,Z3207⟩,⟨⟨Z309,Z4798,Z309,Z309⟩,⟨Z1753,Z6572,Z1753,Z1753⟩,⟨(R u112 Z2378 112),(R (R Z7527 u55 55) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3489⟩,⟨⟨(R Z617 u74 74),Z5415,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1886,Z6843,Z1886,Z1886⟩,⟨(R Z2626 u119 119),(R (R Z7759 u55 55) u119 119),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3767⟩,⟨⟨Z1014,Z5801,Z1014,Z1014⟩,⟨(R u112 Z2061 112),Z7016,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2992,(R (R Z7849 u55 55) u119 119),Z2992,Z2992⟩,Z4047⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4611,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1557 96),Z6148,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2253 48),(R Z7271 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z366,Z5137,Z366,Z366⟩,⟨Z1796,(R (R Z6640 u55 55) u119 119),Z1796,Z1796⟩,⟨(R u112 Z2431 112),(R (R Z7553 u55 55) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3591⟩,⟨⟨(R Z745 u13 13),Z5683,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1945,Z6863,Z1945,Z1945⟩,⟨Z2679,Z7777,Z2679,Z2679⟩,Z3829⟩,⟨⟨(R u86 (R u85 Z1127 85) 86),Z5842,(R u86 (R u85 Z1127 85) 86),(R u86 (R u85 Z1127 85) 86)⟩,⟨Z2115,(R Z7052 u74 74),Z2115,Z2115⟩,Z3041,Z4111⟩⟩,⟨⟨⟨Z182,Z4669,Z182,Z182⟩,⟨(R u32 Z1629 32),Z6244,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2295,Z7323,Z2295,Z2295⟩,Z3337⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5353,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1819,Z6708,Z1819,Z1819⟩,⟨(R u112 Z2479 112),Z7605,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3656⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5721 u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1969,Z6900,Z1969,Z1969⟩,⟨Z2840,Z7800,Z2840,Z2840⟩,Z3862⟩,⟨⟨(R (R u89 (R Z1302 u81 81) 89) u93 93),Z5862,(R (R u89 (R Z1302 u81 81) 89) u93 93),(R (R u89 (R Z1302 u81 81) 89) u93 93)⟩,⟨Z2162,Z7146,Z2162,Z2162⟩,Z3086,Z4239⟩⟩,⟨⟨⟨Z249,Z4715,Z249,Z249⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6400,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u77 Z2340 77),Z7376,(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3418⟩,⟨⟨Z555,Z5380,Z555,Z555⟩,⟨Z1854,(R Z6763 u74 74),Z1854,Z1854⟩,⟨(R u113 Z2550 113),Z7733,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3704⟩,⟨⟨(R Z933 u81 81),(R Z5751 u93 93),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z2024 u119 119),(R (R Z6967 u55 55) u119 119),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R Z7819 u55 55) u119 119),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,Z3987⟩,⟨⟨(R u89 Z1388 89),Z5968,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2202,Z7171,Z2202,Z2202⟩,(R Z3126 u57 57),Z4307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z4537 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1451 96),Z6074,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2233,(R (R (R Z7253 u55 55) u74 74) u119 119),Z2233,Z2233⟩,(R Z3235 u55 55)⟩,⟨⟨(R u87 Z334 87),Z4848,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1757,(R (R Z6588 u55 55) u119 119),Z1757,Z1757⟩,⟨(R u112 Z2388 112),Z7532,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3496⟩,⟨⟨(R (R u77 (R Z668 u69 69) 77) u93 93),Z5622,(R (R u77 (R Z668 u69 69) 77) u93 93),(R (R u77 (R Z668 u69 69) 77) u93 93)⟩,⟨Z1896,Z6847,Z1896,Z1896⟩,⟨Z2647,(R (R Z7765 u55 55) u119 119),Z2647,Z2647⟩,Z3774⟩,⟨⟨Z1019,Z5814,Z1019,Z1019⟩,⟨(R u112 Z2070 112),Z7021,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2996,Z4075⟩⟩,⟨⟨⟨Z160,Z4620,Z160,Z160⟩,⟨(R u96 Z1561 96),(R Z6172 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2261 48),(R (R (R Z7279 u55 55) u74 74) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3319⟩,⟨⟨Z379,Z5196,Z379,Z379⟩,⟨Z1800,Z6656,Z1800,Z1800⟩,⟨(R u112 Z2435 112),(R (R Z7562 u55 55) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3620⟩,⟨⟨(R u77 Z761 77),Z5694,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1953,Z6868,Z1953,Z1953⟩,⟨(R u49 Z2698 49),Z7781,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3842⟩,⟨⟨(R u86 (R u85 Z1131 85) 86),Z5848,(R u86 (R u85 Z1131 85) 86),(R u86 (R u85 Z1131 85) 86)⟩,⟨(R Z2134 u73 73),Z7067,(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3047,Z4119⟩⟩,⟨⟨⟨Z186,Z4689,Z186,Z186⟩,⟨(R u96 Z1643 96),Z6272,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2326,Z7354,Z2326,Z2326⟩,Z3352⟩,⟨⟨Z519,Z5360,Z519,Z519⟩,⟨Z1828,Z6730,Z1828,Z1828⟩,⟨(R u112 Z2487 112),Z7611,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3668⟩,⟨⟨(R (R (R Z906 u2 2) u22 22) u50 50),(R Z5736 u93 93),(R (R (R Z906 u2 2) u22 22) u50 50),(R (R (R Z906 u2 2) u22 22) u50 50)⟩,⟨Z1976,(R Z6911 u74 74),Z1976,Z1976⟩,⟨(R (R Z2888 u88 88) u119 119),(R (R Z7804 u55 55) u119 119),(R (R Z2888 u88 88) u119 119),(R (R Z2888 u88 88) u119 119)⟩,Z3868⟩,⟨⟨Z1307,Z5866,Z1307,Z1307⟩,⟨Z2170,Z7151,Z2170,Z2170⟩,Z3101,Z4249⟩⟩,⟨⟨⟨(R u86 Z285 86),Z4720,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6440,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2349 48),Z7382,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3430⟩,⟨⟨(R Z562 u73 73),Z5389,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1860,Z6772,Z1860,Z1860⟩,⟨(R u113 Z2554 113),Z7740,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3716⟩,⟨⟨(R (R (R Z962 u3 3) u23 23) u51 51),Z5775,(R (R (R Z962 u3 3) u23 23) u51 51),(R (R (R Z962 u3 3) u23 23) u51 51)⟩,⟨Z2030,Z6998,Z2030,Z2030⟩,⟨Z2959,Z7825,Z2959,Z2959⟩,Z4015⟩,⟨⟨(R u89 Z1400 89),Z5997,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2207,(R Z7202 u74 74),Z2207,Z2207⟩,(R (R Z3156 u93 93) u117 117),Z4449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4571,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u96 Z1458 96),(R (R Z6088 u55 55) u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2238,(R Z7262 u74 74),Z2238,Z2238⟩,(R Z3262 u119 119)⟩,⟨⟨Z344,Z4902,Z344,Z344⟩,⟨Z1761,Z6604,Z1761,Z1761⟩,⟨(R u48 Z2402 48),Z7539,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3503⟩,⟨⟨Z689,Z5649,Z689,Z689⟩,⟨(R (R Z1920 u69 69) u117 117),Z6855,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2668,Z7769,Z2668,Z2668⟩,Z3800⟩,⟨⟨Z1031,Z5825,Z1031,Z1031⟩,⟨(R u112 Z2076 112),(R (R Z7033 u55 55) u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3005,Z4085⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4635,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1579 32),(R Z6208 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2274 112),(R (R (R Z7288 u55 55) u74 74) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3323⟩,⟨⟨Z401,Z5252,Z401,Z401⟩,⟨Z1810,Z6672,Z1810,Z1810⟩,⟨(R u48 Z2462 48),(R (R Z7593 u55 55) u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3641⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5704,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1957,Z6877,Z1957,Z1957⟩,⟨(R Z2755 u50 50),(R (R Z7791 u55 55) u119 119),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3853⟩,⟨⟨(R u87 (R u85 Z1186 85) 87),Z5852,(R u87 (R u85 Z1186 85) 87),(R u87 (R u85 Z1186 85) 87)⟩,⟨Z2144,Z7106,Z2144,Z2144⟩,Z3052,Z4179⟩⟩,⟨⟨⟨Z190,Z4697,Z190,Z190⟩,⟨(R u96 Z1651 96),Z6288,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u77 Z2330 77),Z7362,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3384⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z5369 u93 93),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1843,Z6747,Z1843,Z1843⟩,⟨(R u113 Z2506 113),Z7617,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3675⟩,⟨⟨(R u86 Z921 86),(R Z5741 u93 93),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R Z1998 u55 55),Z6930,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u113 Z2921 113),(R (R Z7808 u55 55) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3877⟩,⟨⟨(R u89 Z1335 89),Z5870,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2184 u74 74),Z7155,(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3107,Z4275⟩⟩,⟨⟨⟨(R u86 Z289 86),Z4727,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R Z1734 u2 2),Z6540,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2360 48),(R (R Z7394 u55 55) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3437⟩,⟨⟨Z569,Z5401,Z569,Z569⟩,⟨Z1869,Z6804,Z1869,Z1869⟩,⟨(R u113 Z2558 113),Z7745,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3758⟩,⟨⟨(R u87 Z980 87),Z5780,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u48 Z2039 48),(R (R Z7005 u55 55) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7831,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4027⟩,⟨⟨(R u32 Z1419 32),Z6012,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2217,(R Z7212 u74 74),Z2217,Z2217⟩,Z3181,Z4475⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26285 ok26285)
