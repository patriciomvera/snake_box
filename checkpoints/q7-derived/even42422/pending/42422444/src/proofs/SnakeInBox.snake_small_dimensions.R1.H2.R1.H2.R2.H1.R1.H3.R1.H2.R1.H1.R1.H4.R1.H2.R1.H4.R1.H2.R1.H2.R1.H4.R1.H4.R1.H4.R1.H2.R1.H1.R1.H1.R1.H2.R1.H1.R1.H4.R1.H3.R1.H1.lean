import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s19482 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9297861653864642740240) (lf 90117) (lf 90117)) (node (lf 93696104730989123407855654) (lf 8781388847497343172622) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 16711884953) (lf 3293443)) (node (node (lf 14295670937) (lf 9298239960631389061144) (lf 14295670937) (lf 14295670937)) (node (lf 12685058205) (lf 111060741341206) (lf 12685058205) (lf 12685058205)) (lf 778329) (lf 3211591)) (node (node (lf 999903581552427150) (lf 7896134291938117009438) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 99740291179273090748661770) (lf 127555295051826) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129856700463) (lf 3211639)) (node (node (lf 131404458745999) (lf 9298086854736732602422) (lf 131404458745999) (lf 131404458745999)) (node (lf 50033618231379) (lf 130855977467986) (lf 50033618231379) (lf 50033618231379)) (lf 9372063017957968363734) (lf 1116979577059827742))) (node (node (node (lf 4899151889) (lf 7822320286348798918672) (lf 4899151889) (lf 4899151889)) (node (lf 9076653868811560468630) (lf 137448483930126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 138003676356819) (lf 3211543)) (node (node (lf 14429659287) (lf 9371702679952213475356) (lf 14429659287) (lf 14429659287)) (node (lf 17114325179) (lf 111061009776666) (lf 17114325179) (lf 17114325179)) (lf 16040927463) (lf 3440975)) (node (node (lf 1368103) (lf 9297942731852075089960) (lf 1368103) (lf 1368103)) (node (lf 13758980237) (lf 135253218738246) (lf 13758980237) (lf 13758980237)) (lf 1974385) (lf 3441021)) (node (node (lf 11879702697) (lf 9298239987019668127816) (lf 11879702697) (lf 11879702697)) (node (lf 1531287651155116117) (lf 9076870068527682142312) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 1121530463204868280) (lf 1135002771931029550))) (node (node (node (lf 81000834017446539126980612) (lf 9371648634557661675544) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16711622825) (lf 7748542316153569624078) (lf 16711622825) (lf 16711622825)) (lf 8389369941) (lf 3178789)) (node (node (lf 50031738740763) (lf 9371846795140289593372) (lf 50031738740763) (lf 50031738740763)) (node (lf 614467) (lf 9076599815166644076580) (lf 614467) (lf 614467)) (lf 1621361843598065704) (lf 3473751)) (node (node (lf 3825541157) (lf 7896161319033439420456) (lf 3825541157) (lf 3825541157)) (node (lf 114912858300615) (lf 134156391448686) (lf 114912858300615) (lf 114912858300615)) (lf 16577880275) (lf 837748700024881168)) (node (node (lf 133603213615283) (lf 84671790792716) (lf 133603213615283) (lf 133603213615283)) (lf 103367511432038939215052822) (lf 2072701) (lf 927851479636181059))) (node (node (node (lf 9961593105863934074890) (lf 7895990173451506008088) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1126004373065261234) (lf 9076536757075279380502) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 8523604055) (lf 3309875)) (node (node (lf 121506572230797) (lf 7379454321087469649950) (lf 121506572230797) (lf 121506572230797)) (node (lf 12101532535098593321030) (lf 135251071254566) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 1958123) (lf 3342691)) (node (node (lf 97318390243469) (lf 7822320302841473335342) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465169) (lf 8781695112063214223410) (lf 5436465169) (lf 5436465169)) (lf 1117027414004367540) (lf 1144000075715338268)) (node (node (lf 134702591025317) (lf 9076689873965052117004) (lf 134702591025317) (lf 134702591025317)) (lf 1777753) (lf 140204578889919) (lf 1117012562409111619)))) (node (node (node (node (lf 1161964990027087876) (lf 7379454313390888255504) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 135802102669491) (lf 91268994875406) (lf 135802102669491) (lf 135802102669491)) (lf 52232909905947) (lf 3482023)) (node (node (lf 14228553880) (lf 7600770212876601507868) (lf 14228553880) (lf 14228553880)) (node (lf 1564735) (lf 8781559988681230073878) (lf 1564735) (lf 1564735)) (lf 1827037) (lf 3342663)) (node (node (lf 1351717) (lf 7896161313535881281566) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 1622086) (lf 129207314800843) (lf 129207314800843)) (lf 13503584176538449985582) (lf 3309943)) (node (node (lf 1071961176731410574) (lf 9298113876334496874550) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 120410953392339) (lf 135255500439656) (lf 120410953392339) (lf 120410953392339)) (lf 9372063017957162926262) (lf 1116985074618007587))) (node (node (node (lf 1188989885655154692) (lf 7822347307946563190800) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 3825639465) (lf 8560090969007209201678) (lf 3825639465) (lf 3825639465)) (lf 138003676356763) (lf 3375385)) (node (node (lf 118209782210711) (lf 9297942725255005323292) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325167) (lf 91270471270436) (lf 17114325167) (lf 17114325167)) (lf 16577847527) (lf 3195219)) (node (node (lf 1324087980348203042) (lf 7896026211044618059816) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1695823) (lf 134153975529546) (lf 1695823) (lf 1695823)) (lf 16175194345) (lf 3383707)) (node (node (lf 11879686289) (lf 9372081009808703979598) (lf 11879686289) (lf 11879686289)) (node (lf 16443449557) (lf 9224471046013926146158) (lf 16443449557) (lf 16443449557)) (lf 69827243499579) (lf 927841584031383587))) (node (node (node (lf 94568470151309) (lf 7600770210677578252312) (lf 94568470151309) (lf 94568470151309)) (node (lf 34638576115739) (lf 9003056021156922195982) (lf 34638576115739) (lf 34638576115739)) (lf 14832853205) (lf 3326245)) (node (node (lf 120407194837147) (lf 9298086840443081441308) (lf 120407194837147) (lf 120407194837147)) (node (lf 12027664488512367419458) (lf 9224416962136467374116) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 136905372803273) (lf 3318163)) (node (node (lf 128104447402149) (lf 8855401018067335692328) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405532717255) (lf 137455329034356) (lf 131405532717255) (lf 131405532717255)) (lf 16309182643) (lf 963849490866135056)) (node (node (lf 133053390700723) (lf 111060070252556) (lf 133053390700723) (lf 133053390700723)) (lf 119311441748119) (lf 1711436585662906428) (lf 1144024264971190339))) (node (node (node (lf 13892837519) (lf 9297978751853001097240) (lf 13892837519) (lf 13892837519)) (node (lf 1548349) (lf 1228822) (lf 1548349) (lf 1548349)) (lf 8523603999) (lf 3473719)) (node (node (lf 52228882915351) (lf 8855193846986918133790) (lf 52228882915351) (lf 52228882915351)) (node (lf 127557309112518) (lf 111061815083046) (lf 127557309112518) (lf 127557309112518)) (lf 16040943819) (lf 3342697)) (node (node (lf 12684992677) (lf 9371873826633658515502) (lf 12684992677) (lf 12684992677)) (node (lf 7583965201) (lf 9224480020227832070194) (lf 7583965201) (lf 7583965201)) (lf 69827109511223) (lf 819741998096760862)) (node (node (lf 16443154597) (lf 82472901722126) (lf 16443154597) (lf 16443154597)) (lf 5973385289) (lf 1148555360443678942) (lf 5756068777307456864272)))) (node (node (node (node (lf 1237135) (lf 9297915697060171284496) (lf 1237135) (lf 1237135)) (node (lf 100617327796375) (lf 1163278) (lf 100617327796375) (lf 100617327796375)) (lf 67626072629275) (lf 3211529)) (node (node (lf 47830836387863) (lf 9297870667660967264284) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309023) (lf 9003083047152732979222) (lf 4228309023) (lf 4228309023)) (lf 1810641) (lf 3195211)) (node (node (lf 10773132748219717271556) (lf 9371909846634584522782) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128657491853515) (lf 1949806) (lf 128657491853515) (lf 128657491853515)) (lf 140203907735727) (lf 3539321)) (node (node (lf 3288719401) (lf 9372080996614564446262) (lf 3288719401) (lf 3288719401)) (node (lf 133055269994707) (lf 9076843028238220197958) (lf 133055269994707) (lf 133055269994707)) (lf 13872496543863466033208) (lf 900815587818102830))) (node (node (node (lf 1812045835) (lf 9371900831738748370960) (lf 1812045835) (lf 1812045835)) (node (lf 12416639157) (lf 108861181181966) (lf 12416639157) (lf 12416639157)) (lf 138003407790235) (lf 3277083)) (node (node (lf 1261056277933662230) (lf 8855256896282189807644) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 1564861) (lf 1343524) (lf 1564861) (lf 1564861)) (lf 16577781927) (lf 3342675)) (node (node (lf 12282306727) (lf 7896107275837910876200) (lf 12282306727) (lf 12282306727)) (node (lf 61028197556239) (lf 130855977467986) (lf 61028197556239) (lf 61028197556239)) (lf 16175145137) (lf 3506559)) (node (node (lf 16174686353) (lf 9372026969911710318676) (lf 16174686353) (lf 16174686353)) (lf 52232641470535) (lf 139105067032763) (lf 1116992771199623222))) (node (node (node (lf 1171471) (lf 9297870665461944008728) (lf 1171471) (lf 1171471)) (node (lf 103916399648923) (lf 9076870019049658892302) (lf 103916399648923) (lf 103916399648923)) (lf 14832804045) (lf 3309863)) (node (node (lf 119857371906203) (lf 8855401011470265925660) (lf 119857371906203) (lf 119857371906203)) (node (lf 127008023109831) (lf 9224480012531250675748) (lf 127008023109831) (lf 127008023109831)) (lf 1117024664621465768) (lf 3473761)) (node (node (lf 8560118009301034123428) (lf 9372026945722454507560) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 131405532717199) (lf 130853829984306) (lf 131405532717199) (lf 131405532717199)) (lf 66528305913909) (lf 927825091356811288)) (node (node (lf 101716973740197) (lf 134149814779916) (lf 101716973740197) (lf 101716973740197)) (lf 122609976631447) (lf 1139548161054572732) (lf 1117005965339246659))) (node (node (node (lf 10035389090457605750796) (lf 8855337958876459368472) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4094009373) (lf 127553416003606) (lf 4094009373) (lf 4094009373)) (lf 14967070879) (lf 3350935)) (node (node (lf 105014032031895) (lf 7379517371482252951582) (lf 105014032031895) (lf 105014032031895)) (node (lf 1663051) (lf 135251071254566) (lf 1663051) (lf 1663051)) (lf 16980222125) (lf 3342703)) (node (node (lf 1433647) (lf 9371900848231422787630) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 130855172161606) (lf 14027448465) (lf 14027448465)) (lf 1684415537923153974) (lf 918821190502998046)) (node (node (lf 31339772698647) (lf 9002686725987477143566) (lf 31339772698647) (lf 31339772698647)) (lf 14564384969) (lf 1148553160883421374) (lf 7600743184681767469072)))) (node (node (node (node (lf 1630359) (lf 8855247882485865283600) (lf 1630359) (lf 1630359)) (node (lf 9076653869361651925158) (lf 127552879132686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 138003542139083) (lf 3211535)) (node (node (lf 1252047979033116695) (lf 7600815248872875294748) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341855) (lf 9224480004834669281302) (lf 8523341855) (lf 8523341855)) (lf 1925351) (lf 3342667)) (node (node (lf 98967590600869) (lf 6715398561528040243240) (lf 98967590600869) (lf 98967590600869)) (node (lf 14027432139) (lf 111063962566726) (lf 14027432139) (lf 14027432139)) (lf 8855513644349823500462) (lf 3277179)) (node (node (lf 7583703085) (lf 7896161336625625464904) (lf 7583703085) (lf 7583703085)) (node (lf 12544308438262711230546) (lf 8560235117180634153034) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 136905641238745) (lf 963865983540641827))) (node (node (node (lf 5033385995) (lf 6420169582758764707864) (lf 5033385995) (lf 5033385995)) (node (lf 12416622761) (lf 134149948997646) (lf 12416622761) (lf 12416622761)) (lf 9224371956933029609626) (lf 3359007)) (node (node (lf 1269787) (lf 7822320292945868685340) (lf 1269787) (lf 1269787)) (node (lf 1548465) (lf 130852890460196) (lf 1548465) (lf 1548465)) (lf 66528037642313) (lf 3473749)) (node (node (lf 26940786663461) (lf 7896134297435675148328) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364581849158054887438) (lf 130857453863016) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 16846332147) (lf 711647910458277904)) (node (node (lf 1378133375302656034) (lf 9372081028500401651824) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 65427317907479) (lf 9372081034555501134042) (lf 927843783054745658))) (node (node (node (lf 43433863553039) (lf 9297915701458217795608) (lf 43433863553039) (lf 43433863553039)) (node (lf 138001528610995) (lf 84672461881366) (lf 138001528610995) (lf 138001528610995)) (lf 14832738461) (lf 3457327)) (node (node (lf 51129237069837) (lf 9372026939125384740892) (lf 51129237069837) (lf 51129237069837)) (node (lf 5436416071) (lf 111061815083046) (lf 5436416071) (lf 5436416071)) (lf 1925227) (lf 3195235)) (node (node (lf 1417261) (lf 7822239238048180518958) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 9002902918560800620594) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136905641074869) (lf 1143997876692082712)) (node (node (lf 12148170917) (lf 111060070252556) (lf 12148170917) (lf 12148170917)) (lf 9076798002144061571270) (lf 14093884496544365527102) (lf 1144030862041055299))) (node (node (node (lf 936845489248256140) (lf 9371873814539030609944) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12685107373) (lf 8781451902290172985366) (lf 12685107373) (lf 12685107373)) (lf 17114587343) (lf 3473729)) (node (node (lf 855771350710796430) (lf 7822320294045380313118) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 50033081278475) (lf 1458226) (lf 50033081278475) (lf 50033081278475)) (lf 138554170245292) (lf 3482023)) (node (node (lf 11142328850567662002214) (lf 9372080992216517935150) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16174948553) (lf 115462277578826) (lf 16174948553) (lf 16174948553)) (lf 140204444672231) (lf 963857187447529502)) (node (node (lf 65424633258007) (lf 90169483231246) (lf 65424633258007) (lf 65424633258007)) (lf 16711885013) (lf 3227907) (lf 7379400270195359711248))))) (node (node (node (node (node (lf 548869) (lf 7379409277394614468624) (lf 548869) (lf 548869)) (node (lf 93696104730989123407757334) (lf 9002749776382260445198) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 9150562459341049888920) (lf 3318163)) (node (node (lf 14295670941) (lf 9372026936926361485336) (lf 14295670941) (lf 14295670941)) (node (lf 16980091061) (lf 115458787917846) (lf 16980091061) (lf 16980091061)) (lf 761945) (lf 3227975)) (node (node (lf 303139) (lf 9150512888952648220702) (lf 303139) (lf 303139)) (node (lf 99740291233316286277107722) (lf 130853829984306) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 69826438324303) (lf 3228023)) (node (node (lf 855780697969049742) (lf 9371873831031705026614) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1522263958689046594) (lf 135254024044626) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 9372063017957968363702) (lf 1116979577060089886))) (node (node (node (lf 4899282961) (lf 7896107262643771342864) (lf 4899282961) (lf 4899282961)) (node (lf 3825655861) (lf 97866064740366) (lf 3825655861) (lf 3825655861)) (lf 122610245066907) (lf 3277079)) (node (node (lf 118209782161559) (lf 7600842270470639566876) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292319) (lf 135250265948186) (lf 12819292319) (lf 12819292319)) (lf 16577798375) (lf 3457359)) (node (node (lf 30239724216359) (lf 9371729708147047514152) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027432077) (lf 115462277578826) (lf 14027432077) (lf 14027432077)) (lf 1657386792661942320) (lf 3473789)) (node (node (lf 11879702673) (lf 8855392031758801862734) (lf 11879702673) (lf 11879702673)) (node (lf 14564368595) (lf 9224444021117626990696) (lf 14564368595) (lf 14564368595)) (lf 2056315) (lf 1144009971319988270))) (node (node (node (lf 112710479126669) (lf 6198817661073102192664) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622809) (lf 9076707889463073259534) (lf 16711622809) (lf 16711622809)) (lf 6241820701) (lf 3195173)) (node (node (lf 50031738707979) (lf 7822347314543632957468) (lf 50031738707979) (lf 50031738707979)) (node (lf 680003) (lf 9224173767756588924964) (lf 680003) (lf 680003)) (lf 136905372803303) (lf 3539287)) (node (node (lf 7046766629) (lf 8855392010868080934952) (lf 7046766629) (lf 7046766629)) (node (lf 131405666967755) (lf 135255903092846) (lf 131405666967755) (lf 131405666967755)) (lf 16577880243) (lf 900799095143424016)) (node (node (lf 102266796671155) (lf 91268860657676) (lf 102266796671155) (lf 102266796671155)) (lf 103367511432038389123694614) (lf 68727731888189) (lf 954873077803057219))) (node (node (node (lf 9961593105864873598986) (lf 8855220865286147522584) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1126004373065261210) (lf 9224110709665224228886) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 6376054815) (lf 3326259)) (node (node (lf 990895282651873420) (lf 7600815249972386922526) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 128107668906183) (lf 137450094542886) (lf 128107668906183) (lf 128107668906183)) (lf 2056427) (lf 3178857)) (node (node (lf 11879686309) (lf 8855337970971087274030) (lf 11879686309) (lf 11879686309)) (node (lf 5436448841) (lf 9224416969833048768562) (lf 5436448841) (lf 5436448841)) (lf 1135041812513849524) (lf 783713199668355102)) (node (node (lf 16443187381) (lf 9076870017950147264524) (lf 16443187381) (lf 16443187381)) (lf 5973401685) (lf 140204578824415) (lf 1144034160575987779)))) (node (node (node (node (lf 106501) (lf 7600815242275805528080) (lf 106501) (lf 106501)) (node (lf 135802102669479) (lf 8781397854696597929998) (lf 135802102669479) (lf 135802102669479)) (lf 67626072694859) (lf 3514795)) (node (node (lf 14228553884) (lf 7822131141761518780444) (lf 14228553884) (lf 14228553884)) (node (lf 4228341815) (lf 9224281846451064619030) (lf 4228341815) (lf 4228341815)) (lf 1827033) (lf 3424585)) (node (node (lf 29139809902597) (lf 8855392005370522796062) (lf 29139809902597) (lf 29139809902597)) (node (lf 1053962173398221003) (lf 1654858) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 140203907735783) (lf 3342711)) (node (node (lf 1071961176664227982) (lf 9371900852629469298742) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605361361107) (lf 134156391448686) (lf 133605361361107) (lf 133605361361107)) (lf 9372058511608756486326) (lf 900814488306475052))) (node (node (node (lf 1188989886728896516) (lf 9298086833846011674640) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 3825639449) (lf 8781451897892126474254) (lf 3825639449) (lf 3825639449)) (lf 138003407855819) (lf 3424537)) (node (node (lf 963870386419859607) (lf 7379517370382741323804) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 17114325151) (lf 91270471270436) (lf 17114325151) (lf 17114325151)) (lf 16040911047) (lf 3227987)) (node (node (lf 100617059377319) (lf 9297978760649094119464) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535523106831) (lf 135253487173706) (lf 44535523106831) (lf 44535523106831)) (lf 16175194289) (lf 3408255)) (node (node (lf 16174686381) (lf 8855401042256591503444) (lf 16174686381) (lf 16174686381)) (node (lf 16443482325) (lf 9224480053213180903534) (lf 16443482325) (lf 16443482325)) (lf 13946306041455445885018) (lf 954863182198366262))) (node (node (node (lf 112160656195725) (lf 7822131139562495524888) (lf 112160656195725) (lf 112160656195725)) (node (lf 67624193450035) (lf 9076842997451894620174) (lf 67624193450035) (lf 67624193450035)) (lf 14832853197) (lf 3211559)) (node (node (lf 120409073885339) (lf 7896161312436369653788) (lf 120409073885339) (lf 120409073885339)) (node (lf 1468216364308684866) (lf 9076870031144286797860) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 136905372803241) (lf 3375457)) (node (node (lf 128104984289447) (lf 9298122875837170237480) (lf 128104984289447) (lf 128104984289447)) (node (lf 113813078204559) (lf 137455463252086) (lf 113813078204559) (lf 113813078204559)) (lf 9224480056519836713138) (lf 1116971880478433296)) (node (node (lf 1482805) (lf 115458116829196) (lf 1482805) (lf 1482805)) (lf 135804250415255) (lf 16980599029) (lf 1144026463994478659))) (node (node (node (lf 927837191354318991) (lf 7600959361861928157208) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094124085) (lf 108861718052886) (lf 4094124085) (lf 4094124085)) (lf 14967070935) (lf 3522871)) (node (node (lf 10551960982613777399830) (lf 9297915704756752678942) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 127557845983430) (lf 115459861659686) (lf 127557845983430) (lf 127557845983430)) (lf 16846250187) (lf 3211631)) (node (node (lf 11611185293) (lf 7896161322331974303790) (lf 11611185293) (lf 11611185293)) (node (lf 14027448525) (lf 111063962566726) (lf 14027448525) (lf 14027448525)) (lf 66528440148023) (lf 837756396606275614)) (node (node (lf 9002857885867424759972) (lf 6567716508253387145230) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 5973385241) (lf 1148555360443678910) (lf 5829855753602429288464)))) (node (node (node (node (lf 1368207) (lf 7379481334988652527632) (lf 1368207) (lf 1368207)) (node (lf 135801968418983) (lf 108861181181966) (lf 135801968418983) (lf 135801968418983)) (lf 104576584825608357357961242) (lf 3293449)) (node (node (lf 47832447000599) (lf 9371657643955939688476) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341879) (lf 9076870023447705403414) (lf 8523341879) (lf 8523341879)) (lf 1777873) (lf 3244363)) (node (node (lf 10773132750418740527108) (lf 9298239963929923944478) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128657491869899) (lf 1998964) (lf 128657491869899) (lf 128657491869899)) (lf 140203773452495) (lf 3187075)) (node (node (lf 7583703087) (lf 7822347338732888768584) (lf 7583703087) (lf 7583703087)) (node (lf 133055538430163) (lf 9003083073541012045894) (lf 133055538430163) (lf 133055538430163)) (lf 13872496543862660726840) (lf 918829986596020270))) (node (node (node (lf 5033271307) (lf 9298122862643030704144) (lf 5033271307) (lf 5033271307)) (node (lf 12416639145) (lf 115458251046926) (lf 12416639145) (lf 12416639145)) (lf 9224371956933029675210) (lf 3293467)) (node (node (lf 12416393367) (lf 9297978754052024352796) (lf 12416393367) (lf 12416393367)) (node (lf 1564857) (lf 108862657576996) (lf 1564857) (lf 1564857)) (lf 15503777959) (lf 3375445)) (node (node (lf 12282355879) (lf 8855337967672552390696) (lf 12282355879) (lf 12282355879)) (node (lf 61028197523471) (lf 134154512400466) (lf 61028197523471) (lf 61028197523471)) (lf 132506789224625) (lf 3539327)) (node (node (lf 1466419) (lf 9372081013107238862932) (lf 1466419) (lf 1466419)) (lf 65426781003847) (lf 140204578857179) (lf 1135007169977540662))) (node (node (node (lf 43431850270731) (lf 6715371531134182948888) (lf 43431850270731) (lf 43431850270731)) (node (lf 138001394393267) (lf 9224443971639603740686) (lf 138001394393267) (lf 138001394393267)) (lf 16980353237) (lf 3326247)) (node (node (lf 119859250954395) (lf 9298122869240100470812) (lf 119859250954395) (lf 119859250954395)) (node (lf 14430101703) (lf 97867675353126) (lf 14430101703) (lf 14430101703)) (lf 1080992019110232232) (lf 3490145)) (node (node (lf 1044931881915957412) (lf 9372080988917983051816) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 131406606491847) (lf 135251876560946) (lf 131406606491847) (lf 131406606491847)) (lf 68727329169461) (lf 927825091357073432)) (node (node (lf 12416622771) (lf 135249326424076) (lf 12416622771) (lf 12416622771)) (lf 135804116164807) (lf 2089087) (lf 1144027563506122819))) (node (node (node (lf 97316511015053) (lf 9298059816646293913624) (lf 97316511015053) (lf 97316511015053)) (node (lf 8389107757) (lf 130851950936086) (lf 8389107757) (lf 8389107757)) (lf 14967038159) (lf 3375425)) (node (node (lf 122606218076311) (lf 7600878300367170224158) (lf 122606218076311) (lf 122606218076311)) (node (lf 58829979623499) (lf 7453376409769309945894) (lf 58829979623499) (lf 58829979623499)) (lf 138554573144268) (lf 3375473)) (node (node (lf 34637770711055) (lf 9298122879135705120814) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432137) (lf 134153707094086) (lf 14027432137) (lf 14027432137)) (lf 1684412239320891446) (lf 927828389891694622)) (node (node (lf 34638307680295) (lf 9076473702282449567758) (lf 34638307680295) (lf 34638307680295)) (lf 16711885015) (lf 3162371) (lf 7822104113566684741648)))) (node (node (node (node (lf 1630375) (lf 7822239221555506102288) (lf 1630375) (lf 1630375)) (node (lf 9076653869361651925142) (lf 130851414065166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 121510733373595) (lf 3244303)) (node (node (lf 10671562903) (lf 7822176177757792567324) (lf 10671562903) (lf 10671562903)) (node (lf 12819325111) (lf 90170288537626) (lf 12819325111) (lf 12819325111)) (lf 1990887) (lf 3440973)) (node (node (lf 11544101029) (lf 7379481348182792060968) (lf 11544101029) (lf 11544101029)) (node (lf 114912724082829) (lf 115462009143366) (lf 114912724082829) (lf 114912724082829)) (lf 9372026984762365821102) (lf 3375485)) (node (node (lf 7583703081) (lf 9298113886230101524552) (lf 7583703081) (lf 7583703081)) (node (lf 1531274456747122770) (lf 9076743951245441122378) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 1121531563521933528) (lf 963865983540813870))) (node (node (node (lf 1155085) (lf 6715317487938654404632) (lf 1155085) (lf 1155085)) (node (lf 12416622745) (lf 135249460641806) (lf 12416622745) (lf 12416622745)) (lf 6241869909) (lf 3440927)) (node (node (lf 50029859676187) (lf 7896107269240841109532) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515697) (lf 135250937036836) (lf 1515697) (lf 1515697)) (lf 62129453998121) (lf 3490133)) (node (node (lf 2751782949) (lf 8855364989270316662824) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644900102929465358) (lf 134155988795496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16443662547) (lf 756683904920084496)) (node (node (lf 1378133375436873762) (lf 78074720927756) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 65426780905495) (lf 9372081034555501134010) (lf 963872580610580538))) (node (node (node (lf 43433863667727) (lf 9371702677753190219800) (lf 43433863667727) (lf 43433863667727)) (node (lf 138001528610971) (lf 90170020102166) (lf 138001528610971) (lf 138001528610971)) (lf 1826911) (lf 3195187)) (node (node (lf 1279072875734867994) (lf 9372080982320913285148) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 57730333745223) (lf 115459861659686) (lf 57730333745223) (lf 57730333745223)) (lf 8255299691) (lf 3228003)) (node (node (lf 26941055082509) (lf 9297978763947629002798) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 8560199075189475590194) (lf 1712209) (lf 1712209)) (lf 139104664330421) (lf 927827290380328988)) (node (node (lf 134702322573477) (lf 115458116829196) (lf 134702322573477) (lf 134702322573477)) (lf 9076770979996205891734) (lf 14093884494345342271550) (lf 1117010363385823267))) (node (node (node (lf 114361021636750) (lf 7896161310237346398232) (lf 114361021636750) (lf 114361021636750)) (node (lf 12685107357) (lf 9076599807470062682134) (lf 12685107357) (lf 12685107357)) (lf 14966972575) (lf 3522881)) (node (node (lf 999886538786652302) (lf 7896107270340352737310) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 58829174300683) (lf 108863597101106) (lf 58829174300683) (lf 58829174300683)) (lf 1957999) (lf 3506545)) (node (node (lf 97318524477583) (lf 7896107283534492270646) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399313) (lf 127556905664586) (lf 14027399313) (lf 14027399313)) (lf 136905775440087) (lf 963857187447791646)) (node (node (lf 34638307581975) (lf 6567779558648170446862) (lf 34638307581975) (lf 34638307581975)) (lf 14564368537) (lf 3252619) (lf 7600761199080276983824))))) (node (node (node (node (node (lf 286731) (lf 7822131135164449013776) (lf 286731) (lf 286731)) (node (lf 93696104730988573316399126) (lf 9076536752677232869390) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1794139) (lf 3326211)) (node (node (lf 12080873624) (lf 9372080980121890029592) (lf 12080873624) (lf 12080873624)) (node (lf 12684992669) (lf 135249997512726) (lf 12684992669) (lf 12684992669)) (lf 761937) (lf 3260743)) (node (node (lf 319523) (lf 9298086841542593069086) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 135251876560946) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 69826438094895) (lf 3252619)) (node (node (lf 1071961176731410598) (lf 7896161326730020814902) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1522266157712302146) (lf 130857453863016) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 9372063017957968232630) (lf 1144001175226703902))) (node (node (node (lf 4899282969) (lf 8855337954478412857360) (lf 4899282969) (lf 4899282969)) (node (lf 3825655849) (lf 7305712371992677990414) (lf 3825655849) (lf 3825655849)) (lf 138003676356811) (lf 3293463)) (node (node (lf 12282224791) (lf 7822203199355556839452) (lf 12282224791) (lf 12282224791)) (node (lf 17114325175) (lf 97866870046746) (lf 17114325175) (lf 17114325175)) (lf 15638257863) (lf 3490127)) (node (node (lf 1324083581899038754) (lf 7379517376979811090472) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 14832738445) (lf 127556905664586) (lf 14832738445) (lf 14832738445)) (lf 13577312605488242360368) (lf 3506557)) (node (node (lf 16174686383) (lf 9298122896727891165262) (lf 16174686383) (lf 16174686383)) (node (lf 14832804051) (lf 9224471042715391262824) (lf 14832804051) (lf 14832804051)) (lf 69827377979451) (lf 1144013269854871604))) (node (node (node (lf 112711552868493) (lf 6420178589958019465240) (lf 112711552868493) (lf 112711552868493)) (node (lf 1531963) (lf 9224281842053018107918) (lf 1531963) (lf 1531963)) (lf 8389369933) (lf 3260709)) (node (node (lf 10404369013426366930954) (lf 7896134290838605381660) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1630279) (lf 108862657576996) (lf 1630279) (lf 1630279)) (lf 136904835915977) (lf 3359067)) (node (node (lf 97318121824421) (lf 9298113868637915480104) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912858300559) (lf 137454926381166) (lf 114912858300559) (lf 114912858300559)) (lf 16846315731) (lf 927820693310300176)) (node (node (lf 133053122248883) (lf 9076545758776975998988) (lf 133053122248883) (lf 133053122248883)) (lf 119311441748167) (lf 1711436586065756252) (lf 1080973869248479299))) (node (node (node (lf 10671497359) (lf 7379517368183718068248) (lf 10671497359) (lf 10671497359)) (node (lf 1126003273486450842) (lf 91269531746326) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 8523604047) (lf 3359031)) (node (node (lf 1302559) (lf 7822176178857304195102) (lf 1302559) (lf 1302559)) (node (lf 1044953874766045382) (lf 97867675353126) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 1925323) (lf 3211625)) (node (node (lf 11879686285) (lf 9298059828740921819182) (lf 11879686285) (lf 11879686285)) (node (lf 7583965257) (lf 9076870038840868192306) (lf 7583965257) (lf 7583965257)) (lf 2023543) (lf 783713201077731358)) (node (node (lf 12685058213) (lf 6051207674188580175886) (lf 12685058213) (lf 12685058213)) (lf 5973401673) (lf 140204578824383) (lf 1144050653250650147)))) (node (node (node (node (lf 303109) (lf 7895963147455695224848) (lf 303109) (lf 303109)) (node (lf 105015642841255) (lf 9076545759876487626766) (lf 105015642841255) (lf 105015642841255)) (lf 50033349713947) (lf 3547567)) (node (node (lf 1237015) (lf 7895918118056491204636) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 8781695096670051434518) (lf 8523341883) (lf 8523341883)) (lf 1827025) (lf 3457353)) (node (node (lf 10773132750418941878306) (lf 9298113863140357341214) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 119860593524939) (lf 1720402) (lf 119860593524939) (lf 119860593524939)) (lf 132507192058063) (lf 3449251)) (node (node (lf 1450033) (lf 9298239977124063477814) (lf 1450033) (lf 1450033)) (node (lf 133605361377491) (lf 9076707920249398837318) (lf 133605361377491) (lf 133605361377491)) (lf 2039929) (lf 927836086473351212))) (node (node (node (lf 1188989886728962052) (lf 8855391997673941401616) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 3825541145) (lf 9076599803072016171022) (lf 3825541145) (lf 3825541145)) (lf 120410684874907) (lf 3490073)) (node (node (lf 1253401) (lf 7822239228152575868956) (lf 1253401) (lf 1253401)) (node (lf 9371806279240076607646) (lf 7748380198661611896868) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16040911015) (lf 3277139)) (node (node (lf 11745435815) (lf 9371765736944066543656) (lf 11745435815) (lf 11745435815)) (node (lf 61028197556295) (lf 137452510462026) (lf 61028197556295) (lf 61028197556295)) (lf 132507192074417) (lf 3441023)) (node (node (lf 11879653521) (lf 9298122900026426048596) (lf 11879653521) (lf 11879653521)) (lf 1098999269854716114) (lf 13946297033705294348346) (lf 963870381587218467))) (node (node (node (lf 112161729937549) (lf 7895918115857467949080) (lf 112161729937549) (lf 112161729937549)) (node (lf 67623924949019) (lf 9224416950041839468558) (lf 67623924949019) (lf 67623924949019)) (lf 16980353243) (lf 3227943)) (node (node (lf 120409073901723) (lf 8855392004271011168284) (lf 120409073901723) (lf 120409073901723)) (node (lf 1468220762355195970) (lf 9224443983734231646244) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 136904835670185) (lf 3408225)) (node (node (lf 128105521160357) (lf 9371909852132142661672) (lf 128105521160357) (lf 128105521160357)) (node (lf 131406606491851) (lf 108863597101106) (lf 131406606491851) (lf 131406606491851)) (lf 2007157) (lf 711652306357305368)) (node (node (lf 33538661834789) (lf 127552744914956) (lf 33538661834789) (lf 33538661834789)) (lf 122609976631495) (lf 16980598973) (lf 963883575726948419))) (node (node (node (lf 1187857) (lf 7822320290746845429784) (lf 1187857) (lf 1187857)) (node (lf 4094124077) (lf 111060741341206) (lf 4094124077) (lf 4094124077)) (lf 14967070927) (lf 3359035)) (node (node (lf 10551960982613777367054) (lf 6715398556030482104350) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1044953874766045382) (lf 127554489745446) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 16980517069) (lf 3244399)) (node (node (lf 12684992653) (lf 8855392014166615818286) (lf 12684992653) (lf 12684992653)) (node (lf 14027448521) (lf 115462009143366) (lf 14027448521) (lf 14027448521)) (lf 69826975031351) (lf 900806791724818462)) (node (node (lf 1499191) (lf 8559964868217642598414) (lf 1499191) (lf 1499191)) (lf 8120901657) (lf 1148555360443547838) (lf 6420151563962208682000)))) (node (node (node (node (lf 1630351) (lf 7822203192758487072784) (lf 1630351) (lf 1630351)) (node (lf 135801968418967) (lf 111060204470286) (lf 135801968418967) (lf 135801968418967)) (lf 104576584825608357357895706) (lf 3326217)) (node (node (lf 47832447049751) (lf 6715371533333206204444) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 9224443976037650251798) (lf 4228243487) (lf 4228243487)) (lf 122060556402896) (lf 3260747)) (node (node (lf 99517413531813) (lf 9372026940224896368670) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679437) (lf 2015350) (lf 1679437) (lf 1679437)) (lf 9372026984762366017742) (lf 3219847)) (node (node (lf 3288703017) (lf 8855365006862502707272) (lf 3288703017) (lf 3288703017)) (node (lf 133055538446547) (lf 9076870049835984470086) (lf 133055538446547) (lf 133055538446547)) (lf 136905775554793) (lf 927837185984806947))) (node (node (node (lf 1812062219) (lf 9298239956233342550032) (lf 1812062219) (lf 1812062219)) (node (lf 12416639129) (lf 127552879132686) (lf 12416639129) (lf 12416639129)) (lf 8191345281055680184474) (lf 3391773)) (node (node (lf 14563877015) (lf 9371765730346996776988) (lf 14563877015) (lf 14563877015)) (node (lf 1564849) (lf 111061680865316) (lf 1564849) (lf 1564849)) (lf 9076870068535266164902) (lf 3391829)) (node (node (lf 1035927981531660455) (lf 9298059825442386935848) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 100949364644900102929465414) (lf 135254024044626) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1085498367650955440) (lf 684626310546522128)) (node (node (lf 32439284441139) (lf 9298239994716249522262) (lf 32439284441139) (lf 32439284441139)) (lf 47834326425623) (lf 140204578660539) (lf 1144014369366392867))) (node (node (node (lf 25840603766799) (lf 7895963151853741735960) (lf 25840603766799) (lf 25840603766799)) (node (lf 138001394393243) (lf 9076897040647423164430) (lf 138001394393243) (lf 138001394393243)) (lf 14832803997) (lf 3457325)) (node (node (lf 119859250970779) (lf 9371909845535072895004) (lf 119859250970779) (lf 119859250970779)) (node (lf 1035945575865450695) (lf 1359910) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1117020816129196200) (lf 3514795)) (node (node (lf 1044936279962468516) (lf 7896161321232462676012) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8781587041621250719886) (lf 7453376416366379712562) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1675407239156768820) (lf 1116976278524944408)) (node (node (lf 103915996995749) (lf 137448349712396) (lf 103915996995749) (lf 103915996995749)) (lf 118211661586583) (lf 69827243729007) (lf 1080980466318344259))) (node (node (node (lf 114908697059469) (lf 8855364980474223640600) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389107741) (lf 135249997512726) (lf 8389107741) (lf 8389107741)) (lf 17114587351) (lf 3408193)) (node (node (lf 105014032031887) (lf 7822239229252087496734) (lf 105014032031887) (lf 105014032031887)) (node (lf 58829040082955) (lf 8781541983078813581350) (lf 58829040082955) (lf 58829040082955)) (lf 138554573144236) (lf 3408241)) (node (node (lf 61026049777679) (lf 9371909855430677545006) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948557) (lf 135253218738246) (lf 16174948557) (lf 16174948557)) (lf 1684415537855774774) (lf 927828389891956766)) (node (node (lf 30239992635415) (lf 9224047654872394416142) (lf 30239992635415) (lf 30239992635415)) (lf 14564384921) (lf 3195139) (lf 7895891089861657165840)))) (node (node (node (node (lf 108862792450190) (lf 9297978747454954586128) (lf 108862792450190) (lf 108862792450190)) (node (lf 9076626847213796245654) (lf 134149948997646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 138003542139035) (lf 3457297)) (node (node (lf 118208171548823) (lf 7895963154052764991516) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325103) (lf 91269800181786) (lf 12819325103) (lf 12819325103)) (lf 1990891) (lf 3359055)) (node (node (lf 12080971941) (lf 7822203205952626606120) (lf 12080971941) (lf 12080971941)) (node (lf 14832738507) (lf 127556637229126) (lf 14832738507) (lf 14832738507)) (lf 9372026984762097385646) (lf 3391869)) (node (node (lf 7583703057) (lf 8855401035659521736776) (lf 7583703057) (lf 7583703057)) (node (lf 12544308438262711230546) (lf 9076870052035007725642) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1121531563521802424) (lf 1080959575597277230))) (node (node (node (lf 24740152582155) (lf 7600761203478323494936) (lf 24740152582155) (lf 24740152582155)) (node (lf 16711622837) (lf 137448483930126) (lf 16711622837) (lf 16711622837)) (lf 6241869901) (lf 3490079)) (node (node (lf 32437673615371) (lf 8855337961075482624028) (lf 32437673615371) (lf 32437673615371)) (node (lf 104466222612656) (lf 137449960325156) (lf 104466222612656) (lf 104466222612656)) (lf 66527500509225) (lf 3359063)) (node (node (lf 57727112241189) (lf 9298086847040151207976) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929432590) (lf 135255500439656) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16443662515) (lf 783705503086960656)) (node (node (lf 102816619602099) (lf 9076437672385918910476) (lf 102816619602099) (lf 102816619602099)) (lf 103366625961301253300994070) (lf 9298289549712696230074) (lf 1116994970222878778))) (node (node (node (lf 9961448981879765196810) (lf 7600842268271616311320) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 138001260109979) (lf 6567779563046216957974) (lf 138001260109979) (lf 138001260109979)) (lf 6376087639) (lf 3227955)) (node (node (lf 1279072875734867980) (lf 6420223629252828135454) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 5973286983) (lf 127554489745446) (lf 5973286983) (lf 5973286983)) (lf 7449960523) (lf 3260771)) (node (node (lf 33538124849165) (lf 7896044228741662457902) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465225) (lf 8781560004074392862770) (lf 5436465225) (lf 5436465225)) (lf 1135043461982863572) (lf 1080949679992627228)) (node (node (lf 16443154611) (lf 134149814779916) (lf 16443154611) (lf 16443154611)) (lf 9076798002144061472918) (lf 140204578889967) (lf 1144031961552699427))) (node (node (node (lf 114361021636748) (lf 9371900836136794882072) (lf 114361021636748) (lf 114361021636748)) (node (lf 16980091067) (lf 9224173760060007530518) (lf 16980091067) (lf 16980091067)) (lf 17114587295) (lf 3547567)) (node (node (lf 999903581552459926) (lf 8855337962174994251806) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 58829979607051) (lf 111062620389426) (lf 58829979607051) (lf 58829979607051)) (lf 69826572574799) (lf 3539313)) (node (node (lf 131403519221927) (lf 9298059833138968330294) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948497) (lf 130855440597066) (lf 16174948497) (lf 16174948497)) (lf 136905775440055) (lf 1080950779503992862)) (node (node (lf 65424633159703) (lf 90169483231246) (lf 65424633159703) (lf 65424633159703)) (lf 16711885001) (lf 3260675) (lf 7895909104260166680592))))) (node (node (node (node (node (lf 548875) (lf 9297870661063897497616) (lf 548875) (lf 548875)) (node (lf 101717107957927) (lf 9224110705267177717774) (lf 101717107957927) (lf 101717107957927)) (lf 51133398212635) (lf 3350935)) (node (node (lf 14228357272) (lf 6715326497336932417564) (lf 14228357272) (lf 14228357272)) (node (lf 16980091053) (lf 8781541974282720559126) (lf 16980091053) (lf 16980091053)) (lf 1585318752055656528) (lf 3293511)) (node (node (lf 417827) (lf 9371873817837565493278) (lf 417827) (lf 417827)) (node (lf 120410416455883) (lf 137450899849266) (lf 120410416455883) (lf 120410416455883)) (lf 13503521126143666798638) (lf 3277175)) (node (node (lf 1071953480082833550) (lf 8855392018564662329398) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1522266157846519874) (lf 134155988795496) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 9150697582724241866934) (lf 1144001175226966046))) (node (node (node (lf 1188972293469110276) (lf 9298059812248247402512) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 3825655833) (lf 7453286324582622838798) (lf 3825655833) (lf 3825655833)) (lf 122610245001371) (lf 3326231)) (node (node (lf 14429708439) (lf 7895990175650529263644) (lf 14429708439) (lf 14429708439)) (node (lf 12819226783) (lf 108861986488346) (lf 12819226783) (lf 12819226783)) (lf 15638257831) (lf 3162451)) (node (node (lf 1324087979945549858) (lf 7822239234749645635624) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 990906280989769868) (lf 130855440597066) (lf 990906280989769868) (lf 990906280989769868)) (lf 1657386792259289136) (lf 3359103)) (node (node (lf 11879686313) (lf 9371909873022863589454) (lf 11879686313) (lf 11879686313)) (node (lf 16443416787) (lf 9076897093423981297774) (lf 16443416787) (lf 16443416787)) (lf 69827243630683) (lf 837769590745808950))) (node (node (node (lf 112711552966797) (lf 7379409281792660979736) (lf 112711552966797) (lf 112711552966797)) (node (lf 33539064487963) (lf 8781695092272004923406) (lf 33539064487963) (lf 33539064487963)) (lf 8389369885) (lf 3309861)) (node (node (lf 10404369013426501148682) (lf 8855364982673246896156) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 47834058006599) (lf 127554355527716) (lf 47834058006599) (lf 47834058006599)) (lf 136904835915945) (lf 3391835)) (node (node (lf 101716168335525) (lf 9371900844932887904296) (lf 101716168335525) (lf 101716168335525)) (node (lf 122609439695047) (lf 135256305746036) (lf 122609439695047) (lf 122609439695047)) (lf 16846315699) (lf 927820693310562320)) (node (node (lf 133053390684339) (lf 1146892) (lf 133053390684339) (lf 133053390684339)) (lf 135804250415315) (lf 1711436586065559612) (lf 1117002666804314179))) (node (node (node (lf 13892722831) (lf 7600878297068635340824) (lf 13892722831) (lf 13892722831)) (node (lf 1126004372998078618) (lf 97866601611286) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 6375989279) (lf 3424567)) (node (node (lf 17044242358287) (lf 7895963155152276619294) (lf 17044242358287) (lf 17044242358287)) (node (lf 118761216090310) (lf 108862791794726) (lf 118761216090310) (lf 118761216090310)) (lf 16846282987) (lf 3309929)) (node (node (lf 103915460010125) (lf 9298086850338686091310) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416017) (lf 9224443991430813040690) (lf 5436416017) (lf 5436416017)) (lf 69827109511255) (lf 819741997224189982)) (node (node (lf 16443220149) (lf 6124994650483552600078) (lf 16443220149) (lf 16443220149)) (lf 5973401625) (lf 140204578693311) (lf 1144050653250650179)))) (node (node (node (node (lf 2483134469) (lf 8855193839290336739344) (lf 2483134469) (lf 2483134469)) (node (lf 105015642841239) (lf 97866064740366) (lf 105015642841239) (lf 105015642841239)) (lf 67626072694811) (lf 3178761)) (node (node (lf 30238650343447) (lf 8855148809891132719132) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309039) (lf 9224416954439885979670) (lf 4228309039) (lf 4228309039)) (lf 1810649) (lf 3162443)) (node (node (lf 10773096719422698307588) (lf 9298122870339612098590) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128656686547147) (lf 1900648) (lf 128656686547147) (lf 128656686547147)) (lf 132507192058031) (lf 3506553)) (node (node (lf 3288719405) (lf 9372026953419035902006) (lf 3288719405) (lf 3288719405)) (node (lf 119861130461395) (lf 8781695123058330501190) (lf 119861130461395) (lf 119861130461395)) (lf 66528440393833) (lf 837765192699297838))) (node (node (node (lf 1006739467) (lf 9298113855443775946768) (lf 1006739467) (lf 1006739467)) (node (lf 8120639513) (lf 9224173755661961019406) (lf 8120639513) (lf 8120639513)) (lf 138003407855771) (lf 3244315)) (node (node (lf 3825410071) (lf 7896026204447548293148) (lf 3825410071) (lf 3825410071)) (node (lf 1441185969646010416) (lf 97867541135396) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 16577781959) (lf 3293523)) (node (node (lf 127005338443943) (lf 7600959370658021179432) (lf 127005338443943) (lf 127005338443943)) (node (lf 43435743043599) (lf 127557442535506) (lf 43435743043599) (lf 43435743043599)) (lf 16175145169) (lf 3473791)) (node (node (lf 16174686377) (lf 9371909876321398472788) (lf 16174686377) (lf 16174686377)) (lf 1761367) (lf 13946306040904549089338) (lf 1116992771199516707))) (node (node (node (lf 112161730035853) (lf 8855148807692109463576) (lf 112161730035853) (lf 112161730035853)) (node (lf 11585104751533025091610) (lf 9003083042754686468110) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 14832853149) (lf 3260711)) (node (node (lf 102265185861787) (lf 9371900838335818137628) (lf 102265185861787) (lf 102265185861787)) (node (lf 1468220762757849154) (lf 9224471005331995918372) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 1117024664621465800) (lf 3440993)) (node (node (lf 828759099802173604) (lf 9298239969427482083368) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 122609439694991) (lf 127555295051826) (lf 122609439694991) (lf 122609439694991)) (lf 68727597867093) (lf 783709902542848024)) (node (node (lf 64324987412517) (lf 130851279847436) (lf 64324987412517) (lf 64324987412517)) (lf 135804653068499) (lf 16980549821) (lf 1080977167783411779))) (node (node (node (lf 1140973581) (lf 7896107267041817853976) (lf 1140973581) (lf 1140973581)) (node (lf 4094074925) (lf 115458787917846) (lf 4094074925) (lf 4094074925)) (lf 17114587355) (lf 3473723)) (node (node (lf 87421577519247) (lf 9297942726354516951070) (lf 87421577519247) (lf 87421577519247)) (node (lf 127557846040777) (lf 134151559610406) (lf 127557846040777) (lf 127557846040777)) (lf 16174915757) (lf 3285391)) (node (node (lf 846773498580074636) (lf 9298113871936450363438) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16174948559) (lf 127556637229126) (lf 16174948559) (lf 16174948559)) (lf 1684415537923154006) (lf 900806791725080606)) (node (node (lf 31339772796967) (lf 8781325797102559870990) (lf 31339772796967) (lf 31339772796967)) (lf 14564384981) (lf 1148555359906676926) (lf 7379382255796850196496)))) (node (node (node (node (lf 1368215) (lf 9297942718657935556624) (lf 1368215) (lf 1368215)) (node (lf 135802505322663) (lf 115458251046926) (lf 135802505322663) (lf 135802505322663)) (lf 121510733439179) (lf 3293453)) (node (node (lf 1252047979033067543) (lf 7379454319987958022172) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341871) (lf 9224470997635414523926) (lf 8523341871) (lf 8523341871)) (lf 194620672196642) (lf 3293515)) (node (node (lf 98967590600869) (lf 9372080983420424912926) (lf 98967590600869) (lf 98967590600869)) (node (lf 1495245659191222346) (lf 2048122) (lf 1495245659191222346) (lf 1495245659191222346)) (lf 9372026984762366017710) (lf 3244411)) (node (node (lf 3288702993) (lf 9298086864632337252424) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 9076897071433748742214) (lf 1744981) (lf 1744981)) (lf 136905775554777) (lf 927837185984978990))) (node (node (node (lf 5033287691) (lf 5829873772398985314328) (lf 5033287691) (lf 5033287691)) (node (lf 16711622839) (lf 130851414065166) (lf 16711622839) (lf 16711622839)) (lf 9224371956933029675162) (lf 3490077)) (node (node (lf 118759605084310) (lf 7600959364060951412764) (lf 118759605084310) (lf 118759605084310)) (node (lf 1548473) (lf 115459727441956) (lf 1548473) (lf 1548473)) (lf 1908841) (lf 3424597)) (node (node (lf 1384489) (lf 7822347321140702724136) (lf 1384489) (lf 1384489)) (node (lf 100948774286038799349235726) (lf 137453047332946) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16577896691) (lf 711647908310794256)) (node (node (lf 1378131176279400482) (lf 9372081014206750490710) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 65426781003799) (lf 138004481663163) (lf 1144014369366499382))) (node (node (node (lf 43432789811215) (lf 8855193843688383250456) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015911276699) (lf 9224470993237368012814) (lf 105015911276699) (lf 105015911276699)) (lf 16980353229) (lf 3359023)) (node (node (lf 1286173) (lf 9298239962830412316700) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 108862791794726) (lf 1646665) (lf 1646665)) (lf 1117024664621220008) (lf 3162467)) (node (node (lf 1044936280432255142) (lf 6863008546213539004462) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8781650092566125265038) (lf 8781541989675883348018) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 139104664576213) (lf 1116976278525206552)) (node (node (lf 12685058227) (lf 108861046964236) (lf 12685058227) (lf 12685058227)) (lf 135804116164759) (lf 14093884496544902398014) (lf 1117009263874179139))) (node (node (node (lf 114358941237388) (lf 9298086838244058185752) (lf 114358941237388) (lf 114358941237388)) (node (lf 12685107381) (lf 137449020801046) (lf 12685107381) (lf 12685107381)) (lf 14967038111) (lf 3440961)) (node (node (lf 122606218076303) (lf 9297978755151535980574) (lf 122606218076303) (lf 122606218076303)) (node (lf 58829979639883) (lf 8781559997477323096102) (lf 58829979639883) (lf 58829979639883)) (lf 131957100478636) (lf 3457393)) (node (node (lf 11142112670088899641358) (lf 9298239972726016966702) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027432081) (lf 137452242026566) (lf 14027432081) (lf 14027432081)) (lf 140204444672243) (lf 954849988058832926)) (node (node (lf 65424633258023) (lf 84671925010446) (lf 65424633258023) (lf 65424633258023)) (lf 14564368585) (lf 3219847) (lf 9297843639466133225488)))) (node (node (node (node (lf 2751668241) (lf 7600959357463881646096) (lf 2751668241) (lf 2751668241)) (node (lf 9076653869361651826838) (lf 135249460641806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 122610245066955) (lf 3490065)) (node (node (lf 12282175639) (lf 9297915703657241051164) (lf 12282175639) (lf 12282175639)) (node (lf 12819325087) (lf 1261594) (lf 12819325087) (lf 12819325087)) (lf 16242262246) (lf 3408207)) (node (node (lf 12081004709) (lf 7895990182247599030312) (lf 12081004709) (lf 12081004709)) (node (lf 121509793849485) (lf 130855172161606) (lf 121509793849485) (lf 121509793849485)) (lf 9372022478413690945710) (lf 3416479)) (node (node (lf 11879702701) (lf 9298122893429356281928) (lf 11879702701) (lf 11879702701)) (node (lf 1531287651155091538) (lf 9003083092232709718120) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 1121531562716496056) (lf 1116988373153112110))) (node (node (node (lf 81000833945388945089052676) (lf 7895909108658213191704) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416524441) (lf 9076689875064563744782) (lf 12416524441) (lf 12416524441)) (lf 6241820749) (lf 3522847)) (node (node (lf 50029859659787) (lf 9298059818845317169180) (lf 50029859659787) (lf 50029859659787)) (node (lf 581699) (lf 8781451909986754379812) (lf 581699) (lf 581699)) (lf 1621357445551554600) (lf 3424599)) (node (node (lf 7046766631) (lf 9371873823335123632168) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644899552838074382) (lf 137454523727976) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16846348531) (lf 783705504496336912)) (node (node (lf 133602945179827) (lf 82472767504396) (lf 133602945179827) (lf 133602945179827)) (lf 103367511432038939215151126) (lf 9372076526007534436538) (lf 1144016568389754938))) (node (node (node (lf 9961593097067841052682) (lf 7822203197156533583896) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 855787295844221082) (lf 8781388851895389683734) (lf 855787295844221082) (lf 855787295844221082)) (lf 6376054863) (lf 3277107)) (node (node (lf 10537361549) (lf 6715371534432717832222) (lf 10537361549) (lf 10537361549)) (node (lf 7047028807) (lf 130853024677926) (lf 7047028807) (lf 7047028807)) (lf 8255266891) (lf 3309923)) (node (node (lf 1351112876781576204) (lf 9371783754641110941742) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 7583965263) (lf 9076707909254282559538) (lf 7583965263) (lf 7583965263)) (lf 1135043461982863540) (lf 1116978477548462108)) (node (node (lf 12416622757) (lf 135249326424076) (lf 12416622757) (lf 12416622757)) (lf 9076798001593970114710) (lf 140204578889951) (lf 1144031961552699459))) (node (node (node (lf 14295474329) (lf 9371909843336049639448) (lf 14295474329) (lf 14295474329)) (node (lf 12685058221) (lf 108861718052886) (lf 12685058221) (lf 12685058221)) (lf 778333) (lf 3162439)) (node (node (lf 999903581552459918) (lf 9298059819944828796958) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 99739700883462732043010058) (lf 115460666966066) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 69826572574767) (lf 3178869)) (node (node (lf 131403519221903) (lf 7822347328837284118582) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 135253487173706) (lf 1728595) (lf 1728595)) (lf 140204310192311) (lf 1080950779504255006)) (node (node (lf 93694038668630720082395158) (lf 8560027918612425900046) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14564270233) (lf 3285391) (lf 8855139796094808195088))))))
set_option maxRecDepth 524288 in
private def p19482 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32763018c9b8cc22eb264bc255192d32661bb807a992f096c15e4c9588020222649c1e5023d31d61518100808301bc0204c31839606e2616c143108b0034087471f832619da38ac23b05791c4e00681128e1b1b6438085728dff037c02746f98a8e09740e346ef8376198c34c46e58ba615ba371c40d070d1b7e19782ce8dab037c04546c98a46121e37b84868d4b2114616410f8206043a164c2bf05910b3615f82cc8227040c089411182060442086c10302190c06160830086070b0418142ff85820bfa182c2c1060919c636a86a48c7b1b5431e40098ce20022331c6710cc5189e33886268c2b19c430a46338d9218ca312c6c90c49185e36486168c271b2430946a38df21a8a32cc6f90cb1195637c86548d7f1c3435f46b78e1a1ada345c70d0d15199e38686668d8f1c7c36346318dde18c2368c7150dc9184638a86108d9f1c4c37f46cd8e261b8a24bc6df092d121e36884868d971b3c24346798d9a121a302c6cb090d0abe33c82ae8013181400445f58bea00221c1c2c307050e1e1618386978f041c5e341b9820e06e2093c105024d04960828124859f0afc1674c2f86ca31d260ec239185d2f8611c8c1c97a30a14618467d81be034a339c673055d19ee157867d0cf52ed60828bd08ddb0afc1d98be086b3125c5da86ec86ab05d456b418b86b212341aa4187830e0ad40c5461b806a186a5f5c4db17d5323e15f8c8e8e5314ec24f46578e52195a648cbbb0c85323e082865297af041c5eb4be188162f82645c107191532365dd865a9917073c0864c8987760b3a643c58f0ae53216216831299070afc1678c818ae61a14383c6ef0e0d1c6637787188377041c0dd46818e2a1a04165c2bf059531fe34187058e0a1bb25e2c107178904a60948601801218043284c7d892e002430086de98f70afc1678c7980121a0438a85f498ef2f640934beb8baa1422375c7150dd51b863708496978304145f5461b81ce018c0048bc10c35155e2ab849e98eb066c25d852698e706a403c4c7188de17c2637c47507b10bae1be81b100f50ba6174849305d531b61b9844b092931ae0c985228ab7156c22985d08b8f09d42e34c6988fa0aac2f885ef18cf14fc632c4a3182d318e1b6849498c3138428f4c53890e314c0764c5f87ce02440584c5d8a760e9c1c9461d890e187405846538ca6049a62dc4a109a1187e37d86d50c3d31660ce836900e1315e29b860b8946127a06ec4470c16037206dc44704ea036a31fc537093d1836306863e8c6f07a40b740db81b6182e31b860b0e4a1722315c70d0c5519de33b82ae8d77182c35d466b8c1a19aa332c7290cc918b636a862c98ab064c29340a3814602da06ec27501b9314e31c86ca8c3b18ac38686ce8c13182430e4c518de618e63948638989f196c380c7150e0117f62fe8008836f04140db46d78dae125a37bc6090ded1a3637c868c989b06741b485268e3b1c7c38e4c4b880a0ebc1ca4c49822a054228ec011016d146e28e84990a35311e2a3825d0391311616080370601310e1c386ad80121ab437785fc988312a428a4be984ba033a307c7130c1d194e3298be9059930fe23c8494985f069c08a814e8743121c61783a0987b121c2eb87270d9530ee142811e987309ec61bc29b057930d62a381c4908b016402b8844986714e424f4c2d9092015442e46758cea0aba2c4cc2d055d16162c2849b0b1124b62a181c6923324b414b89189863116402380e2985f1b3435ac71f0d691b4e30586d3090d30b633987278e521c9a310c7150c4130ae1fe859e9853031c355862f8e0a18ba613c24d15f1309627184f8984709641068547039130860d3827f022a05ba60fc53f093d307608a8c1b84fe07aa60cc4a7093d305e271849e982b077c0a3811c98270214605808a98230474607c23f181530360ec81c698170fec05b4c0982d60122603c3ff016d301614f80f897bb151c24f464b97ba192a601c6930d5530060318bfb0d052ffe255849e8c6b09d431a4bfd8952127a326c64d17f71c1430d4bf988c2176a5fbc5dd0952162a5fac3d3072919b6394866c97e713a4189469589ce127a31ac447055e037433a871f0c6917fe29282af0dee1be433c40018006000406386310bfe1a5418247178e0a1c5a362c4870d8a1ca43654bf18a86127a35ec7290d792fbe379869d8e521a725f6c1e9023d2fae5ec81248db31b6424b46238dde188a343c6c90d0d2f0e5e183048bf317e400446038012180630186008c0f181c3294be98c0e1a225f3c2c317c1186638a861897cb1a1c364865097c70b0c1d98be1859e0e1c5efc68117bb1c5435446938e0a1a4a2f9c5f300112f360828bcc8c93181c324438585860e125dec009177a044a5e9c10517a51abe36486ae8dbb125c1c286dd17b71bbc3564bd9892e192c38a86d897af0b0c1c381bb17ab1abc364866097a705d40944bd1827a049a5e7c10503ee2f1624b8bc5037517de5d9865a836f06dc32d85f70c96049a5e6c1f703752f2e36e84968c831c4c3204bc9978e2f1424b4bc7839e06e25e2c6dd0cbf1bbc32f4bc380121a4c5e0c7050bf117ee2fd83048d2f1b2434b45fb8bf61a4a5dfcbbb0d212ef632087130be52eee38a86808bf717ec36dc6db092d2ee624e8bb787aa0e525dac7050db52ece38a864a976304140944baf8962160a5d6c107036d) (ReplayFast.packedGroup 6 0x8cc1ef40418016010269fc4e71aa5322615f8c888a470da42914155894634fa0a9c1550576054a620c4e71881353e2708d4e9aa313846a84d61807235826aac4eb1aa92fde29f8bf69ac714fc6b14de58a9230322e3c4470b8d37561508dd481530a8c0544db787f236da6d6c2ab1b59365e1558d969b2b0afc6ca4d578486355a6c5c2a11b15378e2a481c89bc315240e34d5f9abe13026efc52909a1187e1b480710c3e148a6eec3bb0599376e22685d09bb3067c0c14525832614926ebc5010a4937562da846f0bdd374e2db82609ba315e424f4dcf8a7e305a2e4c4470b91373629b8bfc890f0da42438c4c97fb13845fe4dcb8962127a6e4c4e10a52128428b4bf58a822fd26e3c4e119cd37161a88bf28a47067429146c9833a0da43644dc38baa15d26e0c4e506420c426dfc53d03ba071a69fc59509a11b2e2348d3e8c5b18b405843bf8d961afc1df4dbd8c120aba6ddc4ad0a861a52128c251038d36e622780e2815302a423b80fc9b6f08f42ac85a080fb06a403e4db587f60eb26d9c035001136c60828008985336742078c289b5f0c441b583128a1b138c29c85cb0b790dbe286836f0a692f0e160833117851aae34c83048cbb197435581b9070a072c1cb808a9b5b11f42f64d7d990a10b424e83949acf0a6c08f8d7d02392efe01c832d196a2efc6b04d4d86d615146a685451982359c1c94dab87460f241c746dd85861b72620c5dd188136a65f282ca9b4f16542af4da58a82127a6d1c53d0389332e66581ba9b4305ac08f4d9f83b204726cec40f070d366e1978c7a87bf08c408e43db87be122c1ed4d9980aa0a540764d9788fa04026cac2c116d535ee2a48d7b0392301414f80ff07a236526bdc549054635ec07f8d9588e20e526c9c40f0709058e0b481630579156e0b0816705790a0e141855a9b23172c2dd4d8f894e134a6c4c4b1183d2d5e2748351061d2d56307802a944f0ed41c1437b86f601ea512c37108da0d5a3cac0df019d0136190816b00991dce0a4874582d6046a3a1c10715f11cf6512873d06620ccc5aa473d96ba0cbc5ab473b855611f407f473580de1cd43a180250e751cde39e87731b121cda39ec7950e7a016c3a2479580aa36243ca4a25945628941968a269b1b052411e811c9b1711bc2da85ec9b13016402b87628473047c11c811a9b0f046c13f811c9b0b006c1744d8387e616823f2c4790bdd1ebe3d787db0ada1f926b6c58f1ada1302601c40b18050f3e1e783949b0310ac6604d7f86620c12601c30518060e1a6bec2331af135ee15180a908ee04026bcc1a704f20af26bbc149094e13526bac149023535ce5f683ac9ae30ed45f34d6f8a920e42329c2bf0ca5115e27a84f70506115c2e84d6d8d0e1b9a27cc49909f213d41ba85349ad711dc07d4d6981320b3c31386889acf0fbc6b2c4730929358e25485dd0b01358626f8411060917ee16085fa9abf2ecc5dd82cd0ad6049a683c10503ea341a6aec3f30b3d356e27384a1186535661eb8541072106660cc85228aff11d4152857f0bd9348609f84c11a42049a6abc4010b41355621583109aa714fc5fe4d518a5212846a782a90a29353e25085290a31353622584510725352e027804b035201ea6a4c08b010e08ec05b42678a5213da132c2650562099a6a3c56d0a11351601786029a8704dc08e4d418a920e5261ec469053230f269fc2990bb120fe446808f107d20ee4438091107534f639385d89a7710bc0684c77820a31da69cc13f0249194e08283bb03fa194a69bc1f51759346601a8d189a6b18640304d338c820442698c03906090d661ac8bea9a5f2f2c696c65f175934ae32081129a5304145ec8bd29a4f10b41884d25874e0e42386c1f90e19348e09e81248dfb1bf40dc4d218c0e1ba268fc013031134760f681cb0389336609b8cd89a37138424f4c9f993e0b3a2b7c58f0add346607380629a2f1a1c16545af8e3216ba68ac1750249344e01a86029a231c7433c4d0f88160e1a686c1050db5342e05b808898d707d45e24041805e010237ecbd50709170e0c98c6b0de61bec37e87270cf61b4c2e185d89a13190c5d981269a0f1804093468186021a043484d0589ca0c841874d0389c21452680c4e5061d33fe0718281011133f6224843899f7151c6064cf98036061a67bc3f707de0b5267ac545085e0e4a679cc79059533c616b84d299df0ecc1674c8d991a2eb233ac71d0ce933b61db838299d707dc0934ce983fa049a673c4a1093d33962178cc099c707e40dd4ce184fe067c15e4cdf867a2fbc2924cdd83ee2eb266dc137024933660e5811c99af07dc362c127026e1b1265dc7070c9d1b1665d811c88271b142094cd587660b322c4c5890bb1334e0ed81c499a3077c08e41e1829a078408e4ccf872e10141c24c7386ee31ca666c3af059d332e32f85fc999316f42dd82a518e1088611b859c843b0884159821c998f04fc0934cc5880a0ebc6604cc383fa2ed2660c545072932fe03980488e2b037c33e80870116095412d8714997b0cbc34382ce9977072c5d64cb984ba19f265bc4e71865038606880e10929211609d8844996b0cb41674cb3801a180a658c06501360402657c1fd176132b6310809899572efc1824ca987e61672653c405070d32960e78bac994704ec5e044bd8ae612f40934ca185be0b3264fcbdf0705)) (q (ReplayFast.packedGroup 6 0x162a770c1d70e853b7e0ec87429dbb033c76dc2a303913b561358ed49db315240e247338a86151c2f5466b8cd61cca76bc45901c53b5611486728b2b14f40ed81c7838a359c0e345118a760e4a0aac5950a6e12c40098133025a160c0aa8511055206940c44ddd975a196c5dd8ddc9da7052408e4ed18a72158c2ae83fd047a167a1b8c04b06e2019c6a54ecf893612641888393072a1144766c3ef1ac933ce16f8cf29d9732542b0437986f213ca764c261053e0342763cb1102ea2b52727c40f1c9d3b160ba8b029d8707a408e4ec180d2035275fc121003939c606f804e86db0db47384e5d8582397271fc1051c7d3af615f86029bff0b046ff4c438586310a6a6c4eb1a9937de2a08e0883270d7c0c94de781be33dc1ff8086993337dc2138c9887ff0ffc6f34ebb85c631b2712c23b03d537de64c841b1c49025e04b8df717593ab606f80849d13047c744811a9d17122c21a4cad84f2097a2dcc5cb0b7104a60838128818704f468440bf83ea3a2a05ec3b503ea3ab405e80c3017e32b2756c1f5076a041c2fe8c431d5a2f0a6fbc1cb1bed39e60838e789d73129c2758c329d6f02dc24780e2993b041c64e4eb5869a2fca759c40517e5369e29b8da68a0f141c2d94c258b963092758c529099d33c605680aa99af181c66b45b397762ecc1658cf10249145618985b30a293abe15a825e9ae30ed475782fb05fa35c2757c10718f60bdc6214e5589d6395271dc4eb1c753ab631180c1013102f61da80bd070d313e2b1855d039616345d68c4f0ae5307e2518c1e8cdb19b412745038a0615d2362c1f50d892f561d98bd517993aae2708b029d530fbc2c34ea7823a047c0a3855a9d4b0d446a74a4594a613745224ea389d23a86254863e9d3f18e40764e9d8a6e16542ae4dcb8a6e372a74dc6511a2916ae2ea85aa9d33137c5d44b6789ba137c5b34d31881a34c274bc371035a01ea74ac4750bd12a562728a9489f3126c2e5850d0b7613e4749c2b518e13a4626e8a729d1f137c53b4e8d8a52134a678c13719e13a2e6d087451d13072c09b81b69ceb1374598452189b639d2283c5210a0d3a1e29c8c169cd3172c734850c9d0b172c2b14e8381ce05d44764e8183ee2f4a73fc6af1a1d39f657184db15bd290601c803514812cde59184df166d113622684f299972cb426d8b269787041c6654a9586820d1c24a831d08360c42545c03717852a2654584df09b62a22545ca8b09ba2a52684cd09021d39ee23a85ee9cc3139c7304e77806a039c73b85fc9cf3103c1268e4f806a039c72785fc854b0a942c04e778c46026273acbcb0e0e370a739c4eb062539c6248848d06e610dc1864e6f806e2822306c5db01da18343994e6d89d6307a735c5950b01399e2a3869497b3041c5ec8e669cd316e415085f09ccf07d46978cd9024d399611e8d5c9ca313ac7284e33820a38ca731c4eb1cc3151424f412983ea04a2300c103027a180264ec1f51939397e0ba8062999707d4665432586460c9272ec4dd0dc1396e01c8b289cb30f4c5fb46018c02345272bc4311b8118ce31981ba9cab10c4188435989b60d62729c651024d394664c842508323892727c631018d32661898c99062139360fa8bd28fcb181c71642a58b0e0a943f246ab80720cbc71786aa9c9708dc2d042f9876a0afc63e84970d0e1abc71482f9070d392617b83869c8f122c0804cad995a06ea30dc2bf065e186a63cc2bf18f20b32722c2bf1bae0cbc34c8c449c7b039c71e4c8199023772666c3291999390e2ee85be9c6338c42c54bdf859a2f7c51345f79a6e17dc7164e418c32017a319c0c70c661982600cc01059538fe15f833302ea186a71ec3bb013138ee21883129c7307d471bc13b1c6b34240884e33806a31f2689c2bf1a2537d61d981f7024e37d43284e2d827a38b2718c5d30a1132b6656865a9c5f0afc6d94e2d83ea049a5ebc6890d6237ca310c3b51c5a0b3205ec6a917ae188405e80989c5b2f7c1c34e01876a0afc70046ad881a00e43564e2b8426161a714c3b5059d0b361da82cc864b0c9424a4e2781be021a712c31b092a0d041874e2382762822710c49108a2352a70fc313061e11ac225843699330d1c18d404f80923264027428183d60a040434e1d847a168270dc23b07ea02da06bc2f51429031606b80c49c3309dc6f1431f850209fc18f82b9050209fc03d80489c2f0c3c23684369c2b084c09a4e1399220b2a5eacbd50705384634482cc863f013c1bb804886370c6c18f4d65862636bc6b24d2d88e203ea322c1111a5a1912707c16d02ca0af2706c47306ad382e00b89e89c13084c0e24e059c0a286a703c29b04c5381626e8a149c07112422883109c0337fc35886e29bff00e40044dfd803227a26fdc1cf19b937e61e483a3072137de056808897cf34146e08329080a2f9a6fac6870d5e37ce1678ca78652329c1894df18276049a6a6c42b1aaa35341894def87f20e4269bc1cf1a6d37b609e81cf022137ae6a986e085eb137c51042f385e60bd43564de983da174c2c5431f863e1252603c0b7180e379e1fa82d49bbf1ac46c946ad8d5a0e125e1c4dd178534be0838d2e8e1b041c3864c43820e310a6cdc0371b352f260818bc89baf041c6d94cb3820632ca06ec27501b9374e2508dde8c3f067430f41938326375a6d8c2791ba5354e15f8db087bf) (ReplayFast.packedGroup 6 0x158e29b8562879f15041e741538b42054c0ab81a717d91c6613b829d0579154e32f8bdb0e3206e41c285530b5937ae2948d029b9f0afc4e68cd48b5f16bc2664db389423a32631c3fd18c5314662880ec9b3710bc6238ef10df109ee068827b04c1362623884771a8134a626d8d289b0f14fc2738e429b0b151460b4d838816166a6bcc037065e300a5f2cbe5059d35a613b82bc9abb00dc004407d808a01f26a2c4dd0b35347e15f8d1e9a63138c6c44d2b865e3112164c0090d120b22690c3d319c920fe41f88ae9a3f00245eb4d13939a38a2679c3b50421334e1da87dc99370edc3ee4c959a561a3a63ec4e117fd31ee2ea878698f30eec1084c0389be300a61dc00f0db530e60e7864498032ecc1314bcb8c1e15aa5dec331157713746984a9b9766160a545c4a11ccd274e490893d00b623aa3eec2c30fb927365dd82628fbb24b41c347db857e1f6a3a8c22119351c3e006813b0c5b1d440884591978e00343ee43ed87da08bc2c8862d0e1d1a06196868092f704ec092492d80121ac22dbc5b718651f7611086608fb7002470847ad886603423d4c7a912f6024447847a98126023c47d4789895a346a3c2c1490f03129c09a477d8b1e34823bcc70709991db616580090d111d9e2558e668ec712ac34a4755895e373a3a8c2210c8d00160028e528e9b00146a24749800a3bb23a1c00519e5148600285208e6f00146f54735800a3972370c0051ced1aae00286aa85f3001417c46dd800a36ca36dc0051779186e002861a8db3001468946d7800a38ba356c00518f11a0e0028ebc8cd300143564603800a37fa2fec0051c010bce00282f28bf7001463e45f9800a366a2fac005151517ce00286dc8b3700142fd4359800a0d622c1c0050be915ae00285f28a6700142fc452d800a17f2292c0050dc113360028bca8997001436b4497800a1b6a1edc005092d098e00286d8844300143014009800a0022108c00518f5081e19982ce8403001472741d1804a1fca0e3c0b50752021a0d2c5430389055612081a702ad052e1508262826714f466941078d5e289a082c14703a20472002c743000a041477b81d9038e041c2cd859d029a0472083c3f91929041677b8743010b150c10481d9125a071414d80a2800b04143a18085000a3bdc0ec8c151c1204740998107186a070c5a582450146006c12b801716422a8c53a8013076a1d5461441338e8607647048c15010a0dfc08e811f020e070c6bc82a10036005c1ed856b0f59041e0a2874303b230541088c130e86083461d4105820a2b52042c105010a2b52081c549053e3b6a057c3fb0155028e77a811c810b1d0c58685490206041c08280a3040e1cd425b84a7026605240a5801714b6021415e8289041a3b646f182a104ae0a7c14e8013153627e4073874d0ece1d8c3c280af01261de40ee8155157608042c18669099a132c37b876d0efa0d9427f852482ab15946548780810b04cc0a58743040e028c0eb8de11db230e40424133803608840818743094e1e241038133057a134455d801714b62acc0d28ab902aa004c4fc8ee1026a07b470e44d1842638646fb41a58e8605ee2a48dc682ab1d0c25387891a3e04ce1108743094e028c081800509a205c40cf817d02f6069455c89f902663b6467c80171566296c199852d15760554299845709a6139416b818b18021ea404787508a671d0c2a48c168a5b0ccc3a18103000a32243418bfb0e0a018c5f58ef8826704cc268c221094e1d0c08180170e9604d452d8abb0026006c0f689f915660eec268852d0a6606c455c83331ad2039439b8e0d0e9113461dd84d309a20b5c2c68c8084431d0c2538789040e165408d8d87023a0af467081ab0e9604d4269822109a11e261068def1bc508861fe82208e6b2c3477b87431b06051476f819f0e9606a415a82070ab6357405180130b2a361439a474b8962385239ac73513a504660ec811888e7350476683ef08e60f7239ac7890e96163c50c873513991eb63ed87ad0ad21f7276fc74303b23b7a4e9ca1f0e6a274a3c4c9d10e6a28723aaca1f1546039c53a474b8eaa1d2c00f87889dbf360c0a281169b073b7c3a18ed91bc2081c61c80a3010935762a48d5d1bee36dc0ed8d831add37be14e81349abb167c6ae8dee87371adc1cd4ef9957a039c6238a9a9def040c5584e1d87761d0c0818333059e35a434280e70e0e2a6c6e186f915791e063a181030542095c14f878115351e662f88c7108ea3502103c743040e1e62051c7430146081c11d8ed898170fd41fd839081471d0c70e821118161d0c70e80a31add38763a18ed90a92005c70d808107212ebe2a18baf1dc60fcc70e4e098a86382277acd79023d071e3a1853d038d3bce08a85628d8f373429a44158cf21b1c20a451b858e0cf20d1c1a30a353b5e24c84f2850b0a140b7404380863b5a61dcc3b0579394e6a28e529de306f4766808301a5028e11a80a29ddf04fc16f8652986f08c461b4eed8586180a775c5cb09c614342dd846f089210d225ec70117662eec1d981f7097a3352104c20903a60712774c085011211540714ee7894a127a051c3f501453b960be814b02691e0607387670f0215a43c24ecd8a920e4a3dace031d9910e6225830708711ebe10a858a8f33074c76c456b8f5e159c2b587b48e931de43cc80550e913b8e2a182130962))) (q (q (ReplayFast.packedGroup 6 0x224445488b305261832116c5390b96157461281e70b72138c2dd822d06fe138c27a83750802122c2258299086a0c8467f41e7984a138c2e584f506ea14e42ae8d0b047a0e7c22581e6873f309427185cb09ea0dd411e85390a1a09dc15082bd0a6214ac1cf8dd11cd108b62718539045a127a1cfc48b0bc50a6621480cb092a100404341e788de12542cc85970532179429581e705790a667498534845b138c2e584f50a721574261822d0b7a16ec2bc84f8845b14e42e5855d09c613d42618c2506ea342c13b81dd045a100412185790d8e16e415a844b092a10a412f422d845a0ebc29c83911a1609dc2e5855d09c613d42618c2506ea08f42d18299056a0a8412d829f0d8e0dbc2dc859f0896122c21a83211b720a6c1d780ab073e2a0a14ccd0b03ba09dc29c85cb0aba138c27a84c3047a0af4295850b053216e2285c50b04bd0e7e1f083fd073e02540498849108e20dc2418850873f20ec264846301222194433839f10d1132647988f111ee120e22f839f86ba30aa14cc5790b3e122c734422d89c6172c27a85390aba342c11e81e7045a0f8414c85b90a1a0a8415e85311ba2167a14cc22d090612041f08d0b184a138c2e584f506ea14e42ae823d0a9a168c225849508de11c4235839f135a24244d785c5093e1c6c26187270b3e159414c439f86ea0f84225849508d6120c2a685a307d213242e287210d6e0e7a264c23d133e0bb4264422d9a1607740f389cd045909ce1128588845b342c0f481dd03ce309427185cb09ea0dd429c855d047a15342d18d17089612542cc840107e6165c1c8849f09f216ec28584351b160c8427d84ad0a56143c6dc8919057a0a2414f822d04e611a6221844111a509ce359839c845b25ac4d68909135e250443d8955032209cc234822d0b111ace35986bb0e4e1c942e2890f0d9626da6c5ceaf0a69142e065808689f3138c2e584f51b16142c27c4d179a16079c27185cb09ea14e42ae823d0b72143415082bd0a5637442f849cd984a138c2e584f506ea14e42ae8d0b047a122c4e685b90bce178c29882bc939b122c61284e30b9613d41ba85390aba342c11e842908de16ec24f84c30b3e3abc36342cf8666136c4e682ce995712bc1e982d498b3108c24a4585865a32ac65a42179db215246a08d6f0b0a162c2518db68417085c10582bc981b38641c846cd868e0d0424a83f91d1919fe2a08394897f0b7c68b8c8288ab037c02441fb885a349c186849d068e0d041c983951c9e0fbc22a849483e330345f54197801a04fc16f83b5059a323c33f81fb03e2183c32086cd005630b408884bf032e31641378dbc9b47172c27a4d3d857e17ea5fec54117f90c5e21f83168c531af43144bf98ada2fe203cc32100f10cd6163835d06692b1e45688cb0ada233a18bc363062d2aae12a85ba8bc7177c2f1859f057614d2491c2950c1924660d7815090632b1c09f8aaa9037117c230893e84871004121859e8fe72464149828f124507463f981d110411fce011801f10d91b3e41888050fe6206c14b808f0c1915560e784cb0d9e15525fcc29317f10a361468d3d1da90a6614c85d69b070fc41f98eb09a2713ac1854d0b8a723a1267dccfb03b2359c61a4c9f827a38d22c2cde30b0e16142548dd48b7314e427185b8991b0b0c6894c83857e0f6a2b0c4a11bd505560f48bed1d8605542b04c8185660adc0e9826085db14fc60f849f095e0bb223bc4771bfd31fe1b8830e8c231844013473389be0cbc6c1469583ba368a2f7c3b319060b3c64f8551191917ae0ec8da08b43076470442a785360a8c06742538e320a9c06741a183ca0af20c2c1f91bb905f67658d0a8267163c1dd81f9190104be2708d05064205ac026835105d613da095c5450233128434a4117823204ac154810502fa0af413c8719025a045a08cc253026604bc08c413384a60aa43998105030a17bc73d85eb0916084c7158d75026616820c2c2a9025606140d08d9e981b31fc167412b855204ac3998c0c82570aa4082817d057a0754770812b03853b86082817d057a075408e4253855204140b1418584a60af408281849aff00dc26e8d7e9c8300bc0378e410b053b7e1138093016130de13b8c369db711b41b584949d7b0ff42ce4ea98586160a04bc6230cbe025a735c3f91d5124b62518e6a870724b41c14c5189523142746c54107260e4420b83c7092930a601a80e7076a30a273bc47708f635f20c1c1a103060acc0ab41bf837a06fc6644e1385be384c6164e5d8d7e1cb2729c0b519fd0a0614080889c9f03446ff80d29c87029c69d477d83ee1df2717c2b9057607aa714c3a3092938761d38cf499ff33fc0434e199c36021a1b8c0df06e137be6a087b51d99337e1558dee90a711844294c518bba139c28b4203844a048c101461d88861872306c46900b6141430641938326016c14a8c5097df0d7c66f433d86be14040c98bef06793856148846701d9062615882b90311349615485ec85930afc1644d118a7634922e4c2750b9130ae2238d110b8d13262648c2a834706c40d14e118b32125207fc47101fd0d861b080571c1b119c6294e018486100405b4dff853e04026f7c47d01f924a622883730929237e1bb807c90ab1004121859c90a715b42eb48439086237c42a809510a5237e04780911251210e47388430126237a28dc45f0a35) (ReplayFast.packedGroup 6 0x22e41b4c36908be067a1b3c3e306ce202449a8931126624bc223839e86cf10841e083670b9230ac39186f70a46252422f893a88432034405848310210f8e44c88971136227444f845f06ba18321e0c945129624f44a78443073f117c36443798fea1fa43f887ef09061fda14cc5cb019a342c29c855d048608f42cf84e309e60a642de8307008f079c1bc8047010d0a6607685390b961574685823d019a167c24582a10be2144c68d4291915615b4460420383f2313a065c0cb17a103b62e584e30a7216ec2dc855d1a1608f4066859f0926123c73284f303ce03b415a81650d4a10c419340ed8b96138c29c85bb0b72122c2478d0b0aba08f464b80ed064206761c8843481db342c0f3827f0c6d03362e584e309e6342c0f3827f0a7215742cb8291019a03b40a8c3250c6d03b668585390b96157411e81e709c6372c279859705220334624827f057a17842dd825b17a216e42258edb053e1c6461b82890aca15342d1845b08d60544176819d04ea09cc076808d1c0103b61f182990886080c076891712f226e402d835f1c1903b62eb872d0e621afc31e86d307820cac1af80ed1225080e4c089a912ce175c335820284e70f8c3f5871b0e4e18e433286bd0bae0e7c139809501da18341e08203065625a2139c893122a09cc483439f930622d4139898e84eb09fc11e82bd05121534700808d04ea1fac38d87270c72175c4d3891112ea016c076427592e6243c4db8923134901c63f580dd0e46231445387fd111a22ec304805b03220d9c038419d84fe08f415e82890a9a0dcc0ce89ad1356261446585c90336089413a867486e70dcc112839f0bae233c4b889b3136209d410186670e3d0e7e395872d0e3a199c10188a50b8e25ba1b9c98b11ea2564491897e833b09fc11e82bd051215340f4816f007601140ce88ad01ba26220cec095044a2014445890d1216067431a42ed86e6250449388e5012a0bb21b9c2e50bae1cac398871d0c7a1fac4a5892b11d6274c49e80951c290b964a68953127e254445083e304e70d7c61541519a1614e42e5855d03ce09fc11e84e309e6165c14880cd057a17842dc85bb04b611ac22d848d1b9631245e8844b1db60a7c38c8c37051215942a685a302a209cc17683730bae253442d8953127e25441f382e486e71cac396871d0c561fac4a588590bc624aa176c94711ca2474491893684e715942d18273004a007c17688df1046207c413882508c20e7a139c273106e20e441e8923108109ce139837310be21f4491884a86e7110c1b9846908420f8c43f892310c109ce43b887910ba219c43a827509fe0644139446986be220c49188628843183461e888486e711a442641519a1614e42e5855d03ce09fc11e84e309e6165c14880cd057a17842dc84210b76096c2358373095e12346e5807d02a111a6428884f109211861af819e85cb0d7c306415183ce342c13f85390b96157411e82bd09c616ec14f8c370b72112c76d871908c20dd40a88ef30e8a0c9a0a8c15110860b9401287a888c3342c29c85cb0aba08f427185bb0e32079c13f82bd053e01ac61b81e902a2210c71189f885230c6418e8495084a177c2dc41a791121fec02a88a2819b14e42e5855d09c603346e885ba833f0f8c30640cd8a72138c24f80cd08c2079c0d3819f02ca14e42e5855d0b2e159427184f30a9a168c2bc84af0afa15ec2dc82e50cf210740658edb01720c9c1ad8291135a267c4db846907d230f2148c0db113a22ec46288af1196234445388d5044a0fa423382910a02170a066c46103ce059429c85cb0aba165c27184f30b463a1c2bc84af0af616e41728679083a03340658edb064e2404446891111f6243c484835b08ca12ee1f48c2a88c314e42e5855d09c613cc1d786791ba2079c29c85cb0aba33d405c81a9034e067c0c6859709c61594279854d0b4616e427c841d0852032c24a8edb18da0d6c230857d093d118636383e308c212ec39284c90526214c395872f0e3a1a8c3f588ff11de241440380590a0a146a25dc3e308c60254306897d125626044ad898d103a2644163850500aa12ec5f7446187c6118426484630c1a26044ad892313211326264888688c31b3c392829310a611841f1872b0e5a1c7435f83c10fd623fc16389048fd711042e24725922e036c44946cf87c6118c148860d01d60a6431c86cb88861812363c6c708c61b2c04a829101d618ec31e86670e62214c4a3820312e11b2e45680db13111b1e44580db12191836220860c8cf3079c0b282b50a72172c2ae84e3195a35bc5f886790af216e2359c2b50d490de62478493064d0dce11e8539057a30dc15085b90b16167c2478e8a85cb0b941b983788d4b07746564679889610d424683268c1b19e438e85c48bc70f8c76f45318912112c734452f812a064a0ffc22502460a3c0ff450f85523382285c4e30b9614e40d58c97057a16f42dd85e50bce178420e850b092614bc2cf450b9c2214d227cc4e30b9614e42dd85b9089611c4066843489eb112c235849485cb0ff417244018b7214342f38d6883cf138c2e584f50a7215740f384c3182d079e68581dd03cd0e7e41486cf10290dd635287f10fd6016c3f6422d907e20ec04a8093106d079e61281e70b72112c11684e30b9613d41ba84950a721574685823d0b3e10a469f85bb04ee362a14cc8c911b6)) (q (ReplayFast.packedGroup 6 0xd6c1ec83dd06fe33d404680cd00e20cec011844301ba02740c6839d0d721bdc06d8835003e22020c6c3eb07d221ca06ec06b01b9008e4cd8023105d03762a6844301ba066c12c86fb0d760e741f48965067a209a06ec913134220d44bb829500ae0fa47064071811a111c2e3871b0e421c8c31c86650d6e1bdc06e80db00e20e7424083e9104a258c6cc88fc80e3268c485898700e220b206ec08d013a0a7c15e818d0a4e32b40d980dd12da07fc4c340dd873a0fac1f48870819b02342a680cd013a0a7c15e818d01ba0bb445e40dd8a4e1bcc37a87270e3a07443f5833b11b622cc149846509fa1762066c54d00d6033406e833b1002235c19e88a881bb17143f5847f119a230c45281931115033638d87230c721bdc06680db8336149a066c8c71162223c3ff807180ae385201dc5390b961574685823d03ce138c27980471d3a089c07688df093e129c6e381bf096e15342d180cd00760d6c2468319064639a42da80cb00e2036c56387eb0e461bdc0ce8c97031a149c46c88b10ada234206dc5cb09c613cc29c80471d3a089c0f388df1b8e00ec18c848d1cd203342a680da80e3172c27184f30a72157402385991d3a089c10181e711be371c10c806b1cd2127c2538ee70486067c18a854d01ba2b8403880db81b602e40ce407180d601c451f8b8d172a05d419888a280e301ac0388b9d14a20cbc0d3407180e2290c26e832d00661a0401187fa81bb03744f189c513c226f4038c1750666228a01dc1e70b96138c279825f0196011c74e82270a7215742cc8495084a11bc172845b1a1608f410180ed11be033424f84a71b8e06fc2628243033e168c193803b1c1e0594144854d045a0234055807106e609cc13a407181ba2b1c3f580710e460a4437b8c2f05db008c3ff422d81ba01ac700822d03a227a4038827306ea0094148425f8b96138c27985390aba011c2cc8e9d044e342c11e81e7092a16e420085e702ca0c9c2e584e309e614e42ae80470b323a7411382031a16079c13f8e3b03ba097a172c5391b8e31a423885b8819b342c29c85cb0aba08f40f380ed09c6011c74e849f098a13cc2cc82270406090c0cf833b05ca125422d80cc85cb172c27184f30a72157402385991d3a089c1018d0b03ce090c0cf849f098a08f42538dc7037e03b419d8ee7091a0c6473482190b6a01ac17289b512ee263448989b9012a15b449142e585da0b9419ec50100b2282c0f4813b14010cee4cb80231055033602385390b961574271849f098a13cc2cc8e9d044e080c121819f019a26840118834819b14e42e58d0b09c6157411e80471d3a127c2538dc7037e131477384f30b32089c1018243033e12dc06682ed904e20cc40e8817058e048c2808af4819b066c12c86f30d3a0334172c02312c903361af850100b20cec30f82f101990a662de846f0b7509661af85268487138c29c84c7093d089e29c8dc70485080e1b58edb187e16e20cfc5390b96157402385991d3a12dc27184f31a16079c13f823d0a9a168c0cf849f1dce371c25384c5037e090c12c85bb0b7203b406584f508d60d6c1bb83dd011a080c04e829f057a063414c82e5128a254c49a892b113e21641f48227127a119430e42e58fd6172444d42998e461bdc293893310ae00844074259896e168c634850f08ea31bc24a83dd19ea0d6c1bb808d17a2080e101847f04b21bd438e85c5127a119c475425984b2119c4058c4d127509664748c5511b9080e1018899125e202c49d8937127a111c1f4848684070964101894f1242064c475425991ca24740c9894284071fac306871b07d218e4470891b1b3220220cfc0470a72172c2ae84e3033e131424f419f8a72172c2ae80470b323a7427184f303ce342c11e8db30486067c18c8e3b092a109420086b30a19067e29c85cb1a16138c2ae823d008e3a746c78db3037e12dc0f3854d0b460864101835b0532143c0cf893911ce24c44a0894b08ce09620cfc19f08be118c471419f85ca067c49e894f126a24844e982c706790b9649388e5123a24dc29789428533080c1ad8299008e36cc10c85390b96342c271855d047a3a746c781bf09e6079c2a685a30b7603b406587f306ce206c176836105ca15b444a89250976249a172c2e5128d0d9e49c894d126225044a5846504b30fa43064203808e36cc26982190532172c27184f31d3a090c29c8d0b0aba08f46c781bf094a166425b81e70a9a168c24a845b08de10a42dd8bd101da1fcc17683270076383c022825900d60d9c49c88e7123e252439e820303250d9e1b080dd114215b444a436192a615b44954299808e36cc2e584e309e63a7412185391a16157411e81e70b72143473482a1091a383c193424389c614e42984219808e172c27184f30a7231a41c884f8837f06fc664829b043103b614e8ce0819b00ec19340478b96138c2798d0b03ce09fc29c855d047a15342d180cd0b3e090c7328ed10926122c1f080ed0a1e0a6402383211c762f4403e836118420d9c27d85f1056a18da1b0cbd106c20094011837886c32f441b0837910da21cc437887106d221aa1b0cbd1073e0d8466f80110e750d861e088211332264c4cd896111f2111c1b043c188860f04412899d132a258c47e8361852a02441b043c1803e204c40f880306be0a5402d882308be0244629439f8ff222f445b88bb117e) (ReplayFast.packedGroup 6 0xc3e387c30f82163c19f8b730d3e1a742ae86b50de613b427883990f8a1e2c242819880070afc55380e9062a365468289d70582001c00180d90b1e1d5c3eb87d1011e0cfc1ae85730d3a1c243658617004200fa06cc2bf1b2a34144eb8aa705822dcc2ae84ed0b9e36e406c84b906ca1f5c3e8875f06721a7436540d98eba1f3c3ea80d906ba0e821cdc2bf0f061dbc2c784b916e61dfc276855c866f0afc5538a7f05862db400380e501fa004c0818ae7169a11840fe863281530afc5bb82c316da0f1c5ba83c914fe0fd41f783f107c2122c1d78b711d2a17543e987d90f921d641ae83370f0e02a407e87b7020607e45a6433785820afc233808f066e370c34e87030c0a1c5c220822686930afc6ca82c316da0c5c0a8842b16ee0db455383c716ea0f2453f8d2d1462039c1a48b711d2a31ea1a4cd95062e05441b682bf05862db41e48d2d154e29fc51880e707e21dbc1f98783071a0f1c5ba84e507de07445b7858f09722dcc3bf855d09da0c3a18bc2bf06da2a9c1618b6d078e2dd41e48a7f1b2a0fbc1f983f107c2122c160834908320e6c0e8835116de34b451880e70eee1dc43c1876f087e0c5c2c7869b0d6e0e621cdc2bf1b2a0b0c5b683ef1aaa2ddc1e38b7507e20f841608b711d2a17543e587d90f920c5c21f839b0d3510662458d9506da0d24272831086db0afc1618b6d078e2dd41e48a7f1b2a13941f783f307e20ebc67a8d27085a2ddc6f785111d9e2d345b981f906da08742bf841916de163c64387e70fc21c2c2d4866319c5106615f800309aa35dc09b8c3915890db615f87b10f56163c2a78b6f0f6613b42674349857e0b0c5b683c9078e0c1c239834906a20afc5b882c316da0f1c5ba83ef06da15145bb8e9508c209942ea87be86db0afc161839316d90d2615f8aa705862db41e48a7f078e2dd45a681f907e6124c518835701f6039c0e887830ed22dbc10e858f095a2dcc16ac53b1a350546272831281c70b0c1e28b0c812700641ff837f01c60d2427480931c3e0b52049c3ff14d20db41a48bf3080a006c161801502a2284456a8b0f138e002c09f806f005e001475487dd012618421b6c4ab069213a46f38c9885df20c420c814315d9025e1cb809685ab0ffc1bf80e3069212ac27482d506da2fcc187844b086e05441774469839209dc0e242ef891611ac17782d485db107c17643ff87fe2c32232c31d08c90ffe23484e90692321468284ab17e60c3c20f8417063212541ff8cfe88d30d2425584e919ee2fcc1878e03083e119618c849488c32c5c22ccc27153d110e0fe8443195d111e0fe8ce9088732ec2ba40e3869234140714419827620c2185cb13162a1df458740e389560d240718019088638ec1858e73083233fa221c23b180d038e1a484ab01c60adc185808907fe10e600c80b6861712ac1a48cf709d20c2a071c349095613a40718cf70617353470182cf075907fe5808d3915a5038e1a48e3b09d2022404583ff1ca2038c6dc8459061505461a48d4f0ac214a421c84431a4a05440ff44438692158421c84e917e60c3c63e8ebb0aee067a21cc34908de2fca0a3c145028e0af2057c3ef015d10d61d986de884b380c1fb84948843137c292440187d219421f5c299192232821f4c2c1006e08821f1c037065e0a4a1eec3af1a210f6626f89c887830ecc64186af1b3909460eb8250873f0cbc376439d87662f5a1c1c1751c9a193468c437989be13745d1437587ea13d21b9c04518e50dbe1bb807686d300d4659426789c2099a1b3c3291d650d862c787790ae10d7e6d78311063a12521a7c34f09290d6e1a68494805b2f2c016433d9aba1cd219dc2991966191a19ac1ed1c610c9e0fb829e813b07d404e43239d8e2842179cc0d01150bb620b849485cb073c14c42cf895632da154c2df027e1b446af429f801a38da14cc143001a0442129c2b504a50a4e15f876c85233bac00f4289857e1d0a13ac4dd0b0909ce15f82ce8483002c72041538482054a12fc213175d0806161820082a3126c0a840bd857e02f212cc2c31cf1036e27180da845b117c19a422789b616aa10cc5430f5d07fe2758bfe83cf095c76e41d18942360a0dfc5371259069e0f48d66833f1284758419d88da10e20cdc4a71dc9064e2258eda831b0fdc494416f85820bca0a8c4e90a29037615f873681b714e473440cd858219a2065c2c3070502760fc8af080e30ea400f40478b96157a01dc1f71509008e3368672803f14e42e584e30aba079c00f81ab0046127c261836e8047079c00f8d0b04fe14e42e5855d047a06ac15e8071054216e427180470a160274011803a813b342c0f3827f0a72172c2ae823d003e06ac15e8071054216e426185b680e3138c2e585390b7617842f280710986127a038c5350926167a023c2a9053a16ea011cc610952167c732848f0916008a01dc1e7003e342c13f85390b96157411e81ab057a142c271849f098614d4248848d0926167c2f0857b0b72008e13f81e9072205bc6828434803f14e42e58d0b09c615740238e9d1b8e13cc2cc801f053216f42dd8c71056a079c13f8150803f14e40238dc70b963a74271803b003e16e423a8e68803f00ec29c85cb0aba342c11e81e704fe138c27980470b323a74113820301da237c24f84a71b8e06fc2628ee70486067c25b854d0b4613d423585b50196)))) (q (q (q (ReplayFast.packedGroup 6 0xcf222fc0030aa90906001824088a7000c2d74447800634a2222c0030ea1110e0018c3a8883000c2c840058006001221fc0030e9904a600181288877000c6b844258006327220cc00318d51056001852087ff000c5e143f580062f621f9c0030c010fc600186e087df000c71943e780061b721f0c0030db50f6e0018dd6878f000c68343c380061c321acc00306b10efe0018d0c877b000c2c143a1800615aa1cdc0030a650e66001852c8727000c292438d800613321b9c00309950db6001849686cb000c1ed42638006098a110c00304410026001800886b7000c5e2434f80062f3a1a4c0030bf50d161eb8bf686831bac283433f80061c3a19cc0030a4a192409d800d05320c9e68e8110862f1aa4724430d876639fc64142d582e20b52184c00317910c1e5d8812705c305c409b82d59b92374c2e9858d0ae10b4e0e58c9e8587151c60b42c186fe14e400f8291072e09145ea42bf8006073c0fb8d2e857307dc0e7813d0c890a8e0e78326853f04ec0fb8268853304ec134429783960a7a143c2df1b9d0a0e1da81f5191d09f6001813b0a4a09a432481ed0532072c0d2421b839e086a13dc3b305be35b46504271856e304a134c00318ed085e6a08d6f1bc6085c2378dd50bba33f211bc0031a5d03b63c280ed1ae907ee0ec81fa845f000c54d8bd2845b0f4c688422b8292367a10dc00d1c7107ee76c8d671bc107460cf85610b1a1b9201fc4a90bba358c1fc803e837309ec06a418d856a0ae4130418984ee0982081c003178103fe0fa80fd97ca049a07dc24d13ed03e61cb80cc81b715041c987b50cfd036616f8da91a71023e25682d480ab16e423c80da80070b040018b0a807f1604725858a80070b0c5868003007e00546aa80f9058600fc1ff805508a6023c0c38189096617442728556811f03e41418003007e015c06c8de11db209f47034055800600fc02b80fb01b2015407d803f05860ffc001805701f21e8407e8341068e0b4c3cd8793088a35046bd841706120bb43b282a5084a0f841fc83fb08c617a43c8879f0e9e023c3d140d980aa118406c40fd8006340207dc22b007d03e62728003061e000c07c803f00ae35541a082ed078a35bc23080031aaa03e4161803f07fe0d041768057002a0f146b7805504ca33e43c740f980060c5c18840bb8a823a3420f839281230d0c1ad408f8ace02441b183be80fb09340dc4079868a0d3a03bc4f709e60a1c6ed405b802a0c8a02bc42d1a4e0c345dc81fa80ab023c02b8055007d016600a8b0880af005401f405583a2006c191404389d20c3c188834305d9000e001808e800f0dac2288e288007000c03b800700f2350420f8d6f008635f4183805506ee0e8c176405580d6004408180fc80870b0c15f805701f2015c03c800300ee001c6be8d7b1a82107c6b7818d0a920b0c15f80590f9a1dd43e08463052a01541f2874706ee0dcc176878d18160fe40c787530fa2024411783bd0d8619ec134827100861d6a02cc05700f2000c03b80071afa35ec6a0841f1ade063402c805b06ee1dec3b782ed07f21e0c03e82eb0efd01f61ae83e505820afc28084b9045a02ec170405780f2000c03b80071afa35ec6a0841f1ade06342a483071b020b0c15f87970f361d943c8846307ca0d7403e80570e7e0ddc1768c0b07f21d3c3cf8091077a1b0434682e109720bac3ce407d85860afc5188a3d07fe32ac51b85e9147617543d14079860e01dc00180071b0235f403e807908c2099407d405980b6016439c40fb85860afc3b5878f0f72016c07cca3100360d2203cc07d060e01dc00180071b0235f403c826508c2023439d82bf0f7e1e3c3dc80f90a0a1e9c15180ff00320e545b8849b093a147a07cc2c3057e1efc3c787b90f7614142b6845f17f239741e1407980fa000c03b80071afa0c1c6c080fb01f2301410d848d056a11843c787b900b201e43a0407d860e01dc00180071b0235f4028807d00d6004410d407d80ee000c0038d811afa0afc1bb8011002a004c5538b77169a29fc03e8ae7049a07d40dd865b1766049c09b813b02362b1210dc2c1057e337c13284610f1e1efc3dc87bb052e141422f833f0ce21cc42ed8bf90aca159c3d387bd054608dc10d4307807e0054115c01b05860ffc0c340bb8d161a8203bc33908f611e41a6845b00ee0c1c00182bf16e20afc1618b6d0cfe2dd405d8d810baa2dda05dc2bf05862db41c787e30fbe1e1c115876101a202ec553422b85860afc041807f0f4a1d64115809107ce317c31483bc867301dc183800305860afc5b6836508c90a9625785410d9a0a9203bc077068e0c1c1b5800306720c1c03b800306cb0e8c1c7434987fe0c8a19cc49508a20e3a03bc01b06960b0c1ff836b06420b0c4ed8a3317022bac0ba807700de061c39f43378baa110a18bc49d072507ee1a581fa83a3024c01f41998baa111a062c23d1951022e062808a82a312946194003800600fc0478007079a038e23284e506be038c18740e981d2139454a830e81d3139418e831909ea3592071c34105d90366132878e815312946c2408f85822c2a01fc2bf1611000e0718002804310ec20a400785862c32001c3f507de0fcc1f883e109160b0416182bf075e36545b684e507920f1c53f8b7506da2a9c18b8151080a0e34215834900a20c3c05484fb03a22dbc19b839b01d2) (ReplayFast.packedGroup 6 0x5be1618b2482a33b146918b60827300d457d82c3163903363258ce8818f139c2508ce717ba14fc53d4063801a031c50b8139019a054400780c7164629040b783bd0aca168c57f8b2f0812018a0b7cb23148217e41d783990cbe15942d18aff00c617745fb81bf03da3294599406387c617e41f283bd0c32354c378832f1cea2cc43558e4502ea018a09cc0cd02a2003c0638b2314820b0c59783e305ae29041de8d530de2128c09c84b3026e36ca09cc4a30bf20ebc1978e7507022cc453781750a12174c10c40cd819a003c0638a41077a2ecc09c8b2f15fe160459a4139948204e2031c0630a120d8c2038c3c8273088409c8aff05822cd209cc3bd17661492066c00f018e290406682c3165d03360a8800f018e2c8c5208d530de2151c59a85f9065e371c73a8b3102ea351c28040c782a2003c09c8a1502de031c0c7853f0072033406e839709ba007c0da84a9182d06d65238a2b090e293a0c7c1510272003c50a816f018e00e416180391aa61ac42fe86e301ba27b41d784dd042a2fdc52340c780720e6431887490ca2191c6a986b1081a134c525813d0a1e2ed46918473021e28b40f781f3031e07340da85fd0dc619cc06383b11d3d05be6338a15007210342698a1e8273054400780350db21b5c1de86470cc21a2434c8505052204e42fc832f086a10345de850b075e0bfc0b78397162a007c183855d095212cc5fb813d03da32945c3455d970a37b45c5430796a210245a74139801e0c1c09c452796b62d74204c13d0a5d0c1e01a83bd0afe2c9c2548597096504e62d18b2b02722bf2148c00f02a21b5c3448291086a142c26c857a8523141414842c18e12194418341398db21c243308651006a0ecc269840902710a4636c86610172138c57e8291183e1662148c2c10a720a442e58b2b048a30c46d3450b881a1aaa1a0c33302ea0d02282c6d70d321a2458585f9086a2ef41d783b516222c54534821517ed05462ae8151142d0b0e11082c282a3003c2ae8a4102a22c6c2858aff165e04f428284731662073c1678b328a17003c2ae81511482003c5918b2f07d20b0e328850a82a3138c5208b1b0586054460f85268b07288c2898a388abb2844007859f1616157401a840d073218c43a4865115f22c3c621813d0b0603322aec0350ab9142e09e850a8b3f2c242718c1f058600d43a4865115f204ec6758b148b332bf45958dfb1651165e09e8b248a4f088433085268b23137419c4585803227aa2c1c12708e6072c0da808a8a17142c0934581827a33aa2bfc3f3164915f65c78d3f172113d65ac84f5172d132626e8348890f04f4264428d89ba121a09cc1f71d0233ac5e68cdd0aea04e414640f981f2007a0e8c70703a1003e6a6800e8ad7002c03782df027e0d2e5aa83a0821704ec0068d08801f2c340078e570215003e558800f021638ec1a5852306522be409d801114d20ed407f455783ee17ba1a5c00f021638ec1a58b088a4710c471d825d1d810a5e37c8297188d003e4e3810b1c76148c0078479805e2842007c00f065211e429ac289161d11e6007832904220ecc275857a814b10c471d84eb014a151c12e853508f216fa29acc4704ba31d406a410b82162a7a291ca11138e2c2401780930a3d02962188c4704ba029406a45219566024c55c450d8032296a27bcc830d5e1a1c1d98df28217042c55840d9866605d406c42c3894a0b0a07ec1fd077603f2085cd4d02162c321c0ca171c7e2cc2085c4eb0a4613dc08585790701042e05e81f5076a2f5c3038663024e042c5d6438189ee1434291408b872e0e04045450d801a13ac29a813b1bea28442908b15006a12a42864535801a13ac2b58b15142214fc36b85348a1b12cc1de44f78a46143457c83b50a8e155c27b8b0e8aaf13ac09d85570af7307c58a450d8a1a15e60088a688a1b2be450880350a1915ce07280aa8ad704ec6fa45679a6e2c4a2aec50f161d155e1ce860719d115562978b148a9f088432342d383da0b4a285c50b08e514de58a8dfb162514d6275839d18ca2c52286c00d02761432299c651024e07b4298cc3503960cfa297c4a9096514b66a983bd0dd2357a293caff166a37ec599452595fe2cd47408b30860f07dc183450b8396142a291cb09002a024c50880350a3d14865888a110a0a2c3a28fcb1109fa284228dca1909fa2ce228ac031006a26ea289c1cf067d144625184a11729143e09e850d8e9211cc32881cb024e142e0f68c348a0f00445354505806a0fca280c035045d0f366c083cd078a119227fc475024d0da61b4813b1d3513f6006813b08ea345227cc00f138d13de09e82df07d634746474317876612f40fb831701f913d609d8cea89c331742708d1089e30e9c00f44ed83f208da270c3af080a09d226ac1f906b5134e1d987dc899f32f464144cd876e343a265c1cf046d13260e78472898f088433044c58422331418244c3892e32d225dc037069112e61d78ca0896f0ca416b81d089672ecc5dd85dd09ce049c09281ed02e22fdc666851e893b0b943248392892f2eec131448782ea040a14bc1ed052d0c161828693073512162a183388907137c1a4448185ee084223fc0370e6511d6110865088430e9c6ac400380061082016c00300590da6001836888e7000c316436180060d82235c0031945118e0018c008677000c19d433d8006)) (q (ReplayFast.packedGroup 6 0x1c0409b82d517610b860b782e306a628b451784df0006098c303870105c10d4e171816f006e0d2426f8b6907d2194438482e183fa32bc1708ce885c705bc17882e301ae0a960fa82a485c705bc01b83e90ca207d41e38bb1026e05c46d98dd31b92353c171859d06a60acc2f6435994f227ac53e8a7b067b0cc40ba8358862f05bc1c982690c0e04ec66389fe85ff00cc01b89ba85a700dc508421f87be087a0d0c1a1023d0b0e26f8ae2858307e41f842a98baa0d82152c237143a073c4fc4297803229da0b7c01b02dd078625d84df160d05be504816f067a36142558ade82fb14ec0f481e1074e05f2148c0930549094e017856a84330acc129420989ca0d7a0f9c4e31b45029629180a4832f150c104403f821200fa0c7c24d0dde35820b7cae3006e120a07cc03f1569030e01f8ab8817b00fc5584063956e00fe006803f00c62c3a01fc03f002229a409e816f007e003c04683c70bee38b4328864f0cbe02f4061818f01f22a7a0c7c42f18ba063a07cc687002a396c58c80c789723442061c0f9017b05bc71686510c4a07d464f81cb0186056409e83c70bee02f401f803900662a7c0638ce5075e02640728d3b01be38744e840c79666272c36a86ff01be0ea4063416f95f20034007816f05862c2a0b7c16f001e366c54f806305222c920b7c00d017a018c0078b2305862cba07cc0bd001e2c8a05ec00d076203e401f80bd070103e600682c100c600fc007816f00a22c0457e813d002a2bec07c8033032d03e61da808d04423aa41088651065a03e40f9416f82de086401c82a882df0b04031803f00a2003c592816f052e2a7c018819705fd0b0e161803905a50b061608317007e00445334317862e003416980390a1d0b4e54f86f905a6311a18bc063062e29c2160c00f062e29b210dc4dd1621018e031803f07e6387416080111626086c534440989ba130a203c43b05f10fce006803f001e0b045868b0b002a0e06584838105f215e21c0c43b0af10b06031829715f104e60f38e0f197e0af207cc52f1605031e19280a7885203dc0684063801a018c0538a9f001e2c2c01c80a9018e003c1488b0a818f0884330854509c6371c60f8b03168607dc65284f11681018e0318b0c814f029c05ec015007d029e54f8381014e04ac09c8b1e814f2c6c031c00d018e2a7c05e80f9081a00e40538d5309a61a6403183f31a7e0b021f9cc671685029e01f80390e9219443308015014e06cc2b28dfb09e903e654f80f9017b031c0078a9f007e0e0405e801114d90ec60078b0a8703003c01f82ff802a2c6217ec3b3076a2a12063c00d001e2a7c01f83171616031c206803914ce180c64d869905fd031e585840d0072005417e8d5309a61a6403185fd018e29ca17fc2ff002a139c57d806316050c5e008803e85fb151c5458591163d00fe006803e859f0bf417d8be28583144c5a340a798ce2c8201fca11001e00fc54f82c1059e2c2c01b80a7161e04f41e38a6901be0064584831707622c3218bc037051a03741de8b11062e1552053c00f007e2a7c16082cf1616037c1c080a716190e0601b83e900120ef4330868907e62c2421a838087e7006428f8a691ab6159a1d8ce4319c90e0e06f80a7885e339469d867d014e11da1b1c6d5199e19f2167c9c7058210fc328802f077a0d8c587813d07e633ac2398b151622073c2978b13059e2c221b1c00f007e2a7c1608b0b087e198401783bd06c62c242fc83af19ca2c341d98381962a147c09d852e86c712942718e87183e14da1a2c795085231d219fc331080a0c12183c6d51b6a3ab217fcc1f16090b0657c803f05530a5c54f4215892e10d20e6c32d1a8904e601c84c880c70cb455d403f801e018c09c803f039a285401c800d015200341de813b146a28dc16f852d0a5e28ea0e6c03f0272018c10a8039052207342c1429180720866006813b044214ca0e6cd5b09c228da0dace05069102a619684dd098900fe09c8063001e284c0548019142a086401c800d0a8a13c40e683d3072200fc0da4219942a00e400682c3143106d600684c9036902a603181390152284a10ac00f027228520e6c215039a08841e38661027a34dc524421593d627b44f982b913e107be0e789f0839b28b451489eb027a11d46744139801a04e20a8c687194104e601a8063001e0024344813902a207bc0e6832f0dbe0a241d78d11067e073c5c341cd877a2ecc09d812703da0f1c67581cc83df00d41de8bb300121a24007813b09fa33ac09383c703da073436f83af1a220cfc0e7812b1715073654081cd068a2dfa0a8c139006a018c2a2815109fa07bc3b183bd176604ec67582210c8e0e6432f82151c5a0b9410c801907a63444548421989e22e9a10acba100320f4c5468d111a6e2e7a0f7c035077a2ecc09d8ceb09fa06cc110864703de15f41728d3f09e213d20f7cb8f172a38b41728a8708422e4a0a8c139006a018c05483bd176604ec67584fd0a22361209cc03500c6003c09c815103de0cbc29a4151806a0ef45d98545027613f409381ed0a62371c5a84139806a0ef45d98063042a13f409c8afb027600640a88b01198e07cc0f68e58827300d410a82c302721d9c01a851a82df05bc57e421581522c220f9cb0519d2299a0f7c035077a0da40b78b5b0a4e0aa45af41cd89fa2df20dfc3310705063e5368d371651) (ReplayFast.packedGroup 6 0xa7e01789c0843f087c001427d87a6360210fce63085636041e682d11a2502760c383230aca027410f41fd849a07f2135c70b190d04a600d8a0881f32ac40948549000603e42728ee681d30f1407440f9803603e4001809306462c5c56a8b11161e348c26d846283fb131c5e641298252024c001412982522c0c0948a0f02522abc094801b01f22c1c0fe8ae48253006c00180f9058a04a429089f9157a2aa4135850c845f00d4126822e825304a458840fb89b603ec20c4129803603e40948a2109b600645048263176627a40fa8df083fb136c13e4129853e136c00d8019025209f45324129853e000c094842d17ea006c58a81fd15a904a600d800d003204a4532836914b104a61918a9f15aa00d4094429f81f22c5a14bc4db09a907f60fe844684fb05d4235400380062c2a135c1f5088d08be2638ce2845b00d450a40f99a9a000c00d80f915d1035e0d6804e8007035c0fd8002843f2d4c5528b5115ca07f4741409d953e027407388ec83c335ac6968cc08007006457c80d70006006c53480bf15a9000e0b78002837f002c4df41b58a7605561d381548323002c4ef417b80362b520b7c00b138d035e00180c3801a2ac2001c0c31bfa05ec0b780c3000606442a28c7d141e035c17881b48323030c17a800302de030c1a48a0f01af02fc17f40c381861d5406b817b83f6000a06bc0d7006e000c0b784bb09ba00640bd8a93037e2d920bdc4dd032205ec53c41919d2200dc0c841bf83ea08bc5a1417b83fa05ea0c8c3c719b210920bdc3e90ca205ea06bc0d70187000c0fd80c282e715240ec8de50032071414d821e8187030c25d84df052d030e061817282f73b145d84173806e0a341a440c38956030c2a08d1a818707840b780370006030c2418b4a818700dc21281cb07d219446a18ce8800705bc001803f13f2030c001816f007e1432061c16f000605ec6cd8a9f01ce00dc1cd8bfb037e05cc061417b806e05bc0b98003007e15140bd84af07a6348400c8a9f0322297452f83db09ba0cc40ba822f0de20cd20c8cd21153e00dc01f80e707362fec0df8191157d06fe01b83311cbd06466908a9f007e06fc55c417b82de05cc001803f006e15140bd819114c22b2c5db84dd067d064601f8aaf006e07dc0c8417b82de05cc001803f006e05ec0fe8191845e2ae20bdcac105722b2a0b9c00301af12ac730400382f627f40b98003045a0bc40bd816f01ae09f451a417382f627f40bd81730322000c2a4829e82f72ac4001822d02f605bc0f7827d161d08b613589f902de09ac11681910006152419c429f867205ba135c22d04d612ec26e84df175509ae0b7817b045a000c146829f0a9209ac0f681fd038a072c00c83930c92044409e8a70853f2ae419e8abc851b137426f8b4484d7098c1348bb3027a2f4c59c422d8006152463e422989be2d2a113c01914d107be26f8b1682f7000c2528549054905ce0bd8003800608b40b9419185e20d7a0b9c173141e06440b981ee8323000c29d8c7c82e7000c0b78173032212ac252826b140a280450382290baa07dc29d83bf04c6105438b8701075e15c42c682370396157c2e08395080a089a135c16f04d60aa4146426b94321f94135419182e6000c0c889f8851b27bc4fa89f31a2207dc1d78414832305bc00c853b03220a3414f89f2851b05bc0fa829882e7000c0b78173051a12ac1518037027a0f1c178834915120aa61ea8d10851b14ec00c8d1b054600dc09e83c7051a29ca0b9c17305510ae60ba81288553000c29d82a58976064626c849e800706445118003095607bc0c8c003095e1294255816f03220a9413582b9140a28045018a07045207dc15442b98c0e19240b7813d0222073c6758a54854b292c4ff8a4906f20afa0c8c4af095605cc0c882a3897608a626e84df1599064601b813d051a0d2426f8bab05722ea20b9c4a509560de425d400382de0484151800307a6150400c8173032228a451789fb13d6137c09e826903da0e442c3858b1cd6355c0a98d97108507be5b384ba832307840b9c003054605cc0c8816f003208a413581ef1402279426e81f5062d09ae39a839309be294a0f7c13d0c92181c0888e2d03dd08a600c816f13da29340fa84df062d06466d284d9097505ce5fe8003854605bc001801902e62d9c1c98607097628b451489fb198627aa0b9c19105c20bc454484ba80070a8c0b78173045228b45148a2f13f604f4001860719d21612114c2a302e605bc00c80370452120c5614229845204f425d84df14fa2da42008ce8845300dc2418b6282e70a8c00c816f02e6064617182a509be293452b85f7140d05ce01b84fb02e60d2426f8a9914c62a3c15c8a9682e700dc0fa842507fe0fa413586510e120d241e3812909be08a40c8817305aa2b245688acf0b1e321c2b883b90b110b5671681cf17490a8e16a8a0f05460b545fa84050bea15047558ee685ab0a8c2a08ee709b200640b784bb054a27a2151c01902de0b541a9835905e20b541a98a8902de12ec4f989f1054627921a9c2d502de0d4c5b384bb145a27ec0fe829886a70b540b782f105c20d4c1afc4df14890d4e152816e85c307d401b822f084a2ae40e78e9906910b5617082d514cd0b8e4f989f113ca27d40fb81cf09be08da16ac2e102de2a140fb82d509be298c1518a9685ab0e4c13182690c0e))) (q (q (ReplayFast.packedGroup 6 0x23c0544119865e00dc2678c4b0b3504462048c4b0399023e70e808f006e0cbc29d85f9075e0e54202828d060902a6011802d01160de4054808f022214ec08c8b2682bb0b7c5bd411987aa2c42088c3dd04e502a670e8b1680ab14e42188e3b07aa34c402a402d86f2008c04580b9005a0bc41f480a9049200dc1de8bbb086a0d2417884d909be0b8c7508b4a815300dc1cd8693065e168c0548289165e129c0888305188a10f408c83b91661046601b83bd177632d41f1845d05ba0b64209411189b230ca054c037069200dc26483bd177610d41dc84d91b962d0a016c0a9005a2c2a063c3b319de12dc66a4053805e2722016c02301160de4016811902222c3427484f702ba315c06383650d0e184c029415d89d213dc58a411186f2022c088802282332c34016811309620a5a089c3650d0e044c1e98b42822709945884111869200b6016802f02220b944e54111805e04446e6802f138e2c541d98be6822313646e581111a0a3704194840517c60d4a088c9d509b6273a016cb0d001213642a6839d005a031c62b8b1481530de4011808b01520444591834906ca1a1c3098053164a044c6ad8b2682270ccc646811880a7050c16f802b00a60b2a088c02306f2022c1dc8e3b09d610c46d78e55058a0d5c244848b0405031e6e58b3c815302a4585402d877a2eec34186e7005902a671d843109b214e46e583d500a9008e0ae815f0152022c1bc8a1d142a073c05c817906e60c2411b8641051607b4089811102b206541368225004605dc24e83491436286406382fe82ef073c11b83730c8204441128309022609b40ca828b04c62eec1b6870502420cb4510867b055e1274388865908120b2c0bb83e50a120d642c985a508bd008e2d1802282f3073c26f8a2119ca0ebc15283eb1431057e0ae8a1702ba382c0ae83790152101c50a415d86f202a404580b902422c2c01b832f07d2198458981cf09762f1c65283e108e6132426f828b032a09b4127866f0caa19640af817903e1050601b832f0816137c18240a981522842063c19b1ce102a61bc808b05822c4c17284e5039e2c5c4e380c7005e02a4037844306520ccc195847308822c3c0ac815b02ba0c3c5888141049614a41b785ff08ae2062172c32106e23412160c08b06f22c4c72b8e3b0652073c063c9c7005e07c4054844508e605c40638b0e84b3005c5344247884e3ad2063c1ed026e1e02045c08b15f102a616f834a811700345088379018e2a7c054808b07b61a6412c824716150966585825907722c4212cc03509c1022e0548379018e022a124cb371905022e0458a9e8233005c536408b8db219841ed86990232022c123c3c5162d022e5918b2d049a01f40e5808a82330ee412c40a986f2031c54f82c107b61a6408c80a9006a073c23981370db2198465281ed00fa191c59682e5167e129c09a801702e2186c53b40a9806a1b642a2835f01521e2436c8661194a00d40e78473044a0f840ca8bc7048e092409086730cae05e430d801714e50d7e32382e5054a2c9208cc03516520cbc1e2828916922cec2a2811906be2d02160c379153e2c4c58680170581096601a833d0691031e54f8259006a0de40638d4d1626118422040c787b61a241b48b1109d20e440638b0e87ab12b4274849e86d300d41ee82a284b3096454f402d85be050c66a802c84b30de4586801705822c4c1ed868914d20ed412c8ca106d22c5a160c6d90cc200d40e7844100fa091401a8a69162e0b041da8cd3162a0a8c2028d8716210f4e1328b14879b0ccc679402d85be130401686ad07d90f1e0e7807c878b0cbc6b043bf9c4e389436a42bf8a760e9c179408b806a0e6c317840f057e022c3ee434b828600bc1a5433589c60cd21dcc4ad196d0ec636a83fb1d590d2e037834a85830edc1604391894e1ca21c0c4311c76034423d8e4e86f3006c58443699d722c3a1b3c00316110d8665a8b1086bf0cb426e800d09890d661968bea86a72d2c26d8b42868f12b4730404783c6011a19fc5750e02098a19ec21b16150cd62e68aaa862f2f8c58a42f580120e72171c28d19950b8607b843284e3098413b827085ab0e3432f824d037637a422942d1876a0e346468bdb194d0afe1f38dde81b710b406d406380c62ab215cc48f091610ca0f8c02f03e10aa61dd8272854b129c6c242a38666084214bc4e50c7d0a461eb867e84fb1154032879483e3002c0378d35077905d6199817503e109961998cee843f04fc13d421d88ca010a0c3c3650d5e0ed46468367070d05ce1d180ba82530ccc646407989ca01e407dc465061d03e616f87da819707e41db8399012e032a074c1f7000b001466c844481c7198c66b4003802a000a05ec4dd15bd027605e8ad4806700cc4e140578066271a003c3d913a9000e04e801b000605cc07c40038032000c02b80931436015c507805701d2001c07189e9000609f451080fb141103a60748057000e27da074c057141e015c00180931436015c07180e9049a136c09489f3069e279a094c24d01720a5c07d8a0c81d3015c10f8a2081c7015c090812880af089c02b809d895e0f4c2a08003043e2fd41c88417083e0a4467b80e280af2c540018093043e006c04e8007800610b402b80e91afa0e3c1a3800681d303a4001409d8646023410e818704ca02742308dad1ad6257c4ab856d12b9) (ReplayFast.packedGroup 6 0xd2413480ff03ea15e2002c059003e001411280930942346c584854b020605bc041410382fe3a92041c0ff01890016272816f010629a40fa8005002a2c241da8bd70c0e198c3624005938e03fc0028a10810705bc272801101fe284408183bd0c16020c00c8b088107128c1a080c516210166041859501062fb40b580588223037c764867c819b07940b3811e81072c2c586801f162e102c58981ef01060e3406685530bd62be2066cb0d003e2c5c20581ef048a04440ec8085023a047c0e18b15026e05840b38233019a0af41078a6882230914586801f15f211841fa85f301be1e5453483970136021a066c0cd0999020e02c8085003e2c2c5868b170816020c584816f1616015c0428b15161a326c1134083962a2c3400f8b1703de0c3202cc08300b2014c00f8b0b03de054a041caf9003e2c2c5868b1703de11fc0a88a1080cf3adc609405180a23414033804c803f007c6a6801f03f6020c1b3801e8107007c088812b024215140aa8af9003e044469f8b1502562c3c0418b128223007c2a280030242138c60b811115f62c7c58c84dd06ca0fd434b8a6b02ae12d414884051afe00445094157800613741318bb3183e2c8474085071425044619e801f04c62eec0ab8ce5075e044400883610335044667283af04c62eec2a283830306014c08882071429066e57e83f514d9055e00f854502ad060e50d8119164d055e54f8b0b162200e408840e9857a325c071c0f50f2900ee6d98ebd1ba5007e00f8cfb15f1007e00f8015003e03a407181570eaa05ac05f803b1d1106061fa8a6882af0b4c3aa8103805e271a074c0e302062c2c00f8093002a1d54074415382de0d22081c0bf14d103a607480ff88f2271a074c12106462c540fb8bb10ca205bc11040e38032007a017c16f162a03a4508402183ea00bc093401f96120604010801e80a304bc028401f8242007c0d08121003e2c545878b1303ee0ecc071826a80a334140268a251b81008608181810b462c3c01081cb03be01440fa813f036d0146534805101830044508405180a22c3c090819701b22c443a28157030606bc6284021961a2c3c08e813702a607d41da8127050603fc328864f05b60d7431286af0cbe026451383870376119c06082f70041054e6d08a690022065a057c0af0759040e0c081030335007e29c8ec303d2172c00f855f0752054a081c181161e04fc0a8810283432cd459780831665066e0cd8262833f0bf41c3419b962a2c3425e8b0e832f2c3c0c5ca1104a6271a081c2630242040c29783228303060429c8ec303d2172c121855e83032c240c58b0d1626065c294817f1a9e31441948557162905fe089818102fe058c0d041978942139c0cd8e6d032e2c520cdca1116262c2c19785571a7e2c520c5cb0918ce138c0c5419781c60e720c5cb0d162a2c4458981f701c617bc196839d161505461fa857880ff01fc055414d80722ad20a5c2570385028e08981d90146047c0e1820f02c5014e17f80531429028e0ec82570145011e29c8046806b00d40fe408b8296022a051c1130145052e01a829e824700e41164113829a3342083c013004502b61db833680df0974623834519710176349865c805f041c3284029875e07b41d0860f07362fec037802f058e00ac0148123015a15cc02e402f83da00bc00583a10c1e01bc0f88241024603946788026818b1a0c32880c5065215846a7857702e2039e66d8dd2818b0ef429484a905260b5c2d9819f02e215dc6e4408f869a14a42748dd31b660ff46318465089a0822041c2df0ef900de6d5821c804b320c1dd815080472ac45088023011e04a412c8023011e031404183af0296023401b80248107084c6f18d411baa3b8a01bc08f02262c2c01b8b11004609d42028082804b023c001814b0316008c0628df70396084c04681131af62a7c10b803501ce0ebc70d8197164e0cbc0068849059200942394197801a0a8a0a5c023011e03140468113029610b4041414b842635346f184d102963b8c1d78b1104e62c5a062cb150226023c1dd819705e20cbc36f86850c4603141dd828d099d0316001818b077602340118d9b1846078454f879901ce38f4483890103da15a476c8de3120639940628559094e16dc76641979616044c0478d4d162e0aa458841298a921e22041cecd1bee0f3c0418e4e82270d9c04740a585f20b3c64d82f719e5023e5868a11014a0de408981290046023c6dd801716160cbc53483b518062c5a094c0a506f2003400b808f02520cbc6798a6882532df41e68a80822700341bc80a5002e0bf408985f916fd044e0478ea9177610d458540a5961a284400680230226084c00b854306f202946dd81a5039211a40e58197048a2c5c53483b518520fac54f8b0f04ae066c15e40a58046005c1bc80a5044a2c440948a68814b005c052820316220f34534411381860de40118113039e08a42748b15073a002401789c7064231fa114cb1504060e645ed83b3162e367454f41cf814a080c00b82fd09d2347a089c3790046073c1128112839f02940e7820305462c42112cb1109b62c5a101c035153d073e1d98b14818f1a2438580c6832b08a4595417988e204020bbc5470f11008e0118ab082bf0ed46ce40a9862e2c32047c0371615022e28a89f6804700340118af8805b0ed468f40239422008c0458379005a)) (q (ReplayFast.packedGroup 6 0x1645864055808601545858107009a015e00980fe80ab015403380570069019e083804280af015402b833d16d61364021803b00520574033800b15022de44ec862117be1d142028397028a1c52033c0291502010c3568b9905121f6c19483af07762e6c29f85dd18822fdc19a852b0415015e02a8043068e0cf202ac04315f20154584802909b2041c0268a69044a1e240b7802d161a036c29d83bd1776041c3c484d90a96044c6428329051232245c440558052353471d8e5700aa0ca4698805700ce2a0c4ed8b83001631e2033c02905fa084400581bf032227740fc85ee80af35346988e5700522db453f8b7513ae002c065404395aa007e00f812b0145007e02b8b0900ae0484014801d00ce028c01f84d9044a010c6e28b57080a0c6405d8b0d076a18845eb82df0c0e007c5874067805229a202bc0a3007e024c1124043827600fc014805714d208940338b14808300fc56a402982a2005c014809d006900de0838ad88053004401480430642023c049801701162b52014c04306420c74014808f008200dc26c8077062603240484077833a01fa021c029011e010426c8311008614a4250872900ed010e047802900860f2406a801715aa001404982e91bf20e8c68880890a92100c11e828081ab00a404780b50085022e0cb8b08805305440118ad502a22ac409d84d901f60c44020803701aa113c202808f061e0d0c00680931a96022c50889c7161200a458640fb82a22ac4020802315aa04ec19080ff001a023c049803714222c5c4e38b09153e2c3420780298fba00a427f40c98746394a03fc4d90ac23544237843700fe17b2047c0410449021e081811a806f046401b804182a2041c0b3403782a604640a88107044a091c01b8137028604ec56e84d90a5236cc62d808f07fa03ea01bc011142205440838ad502320b9401b815902a6003408786470c2e021c18a8041138d021e08c8225006e05640a9810b03da00340878643176604940b886470d5e091c0a884d9061e0c446938405083602a40488157016a021c14280c9056a06ac0558517079617b20abc397070a2c320a9c151156104660a88ab1023204ae01f8034823305440838aa902a2041c08c813302ae02f208cc151020e04cc0a8810715b204640a88107017a0544083803700320564095800d15ae2b747098c2d05f6153a095c00d09b204ac56b8adb01b2307c570411982a2054a01bc037006a054408380e715a903160838ad4806f054401b810702ce089201bc247018a10b401b40c580220544558810715aa024c0b983211612062c0498b09001a2c3458780ff1b8e031408c8b1482e7024c584801102a2041c56a82670dfe065a0b3c00f15a9055e2a38d9b0152305a0aace6f15b1054e0838ad282a3005c09e40bd817a2b6209fc0a91ccd04f60028ad482670b0c56c412f83960612093c2df0265046626c82f4805b1364016400f800a003a089c09307aa05246d98dd31b1a0ff475e82e70aee0d0c2b0403b983214fc01d4103828e058c649403b9832052429c8dd31b1a00ea07ec1071551039e01f80a281b30b3c1d98481188502a658680e7015203f401f8b16815303f425480e701b22c54255849b09322c240818b0b0152044c1d98387080a37146e0839d01fe354a089c13d0d521a9c5d984bd0c82049c1938af8815313e46828dc106521014054410389be0a1a07ec0a301cf12b456a40d989422c3a05dc0bb02e60e9424a82ed079d035670b8310818f322c57740bf87762eec3808503191102b624280a3800a2ac204bc0df00220afa041c06500ea31640684067877633a432980fd0c9e0b5c19481d080b3150458a4051953e0fbc508404d80a201343a28d05002a3a5a02bcb15161e3bbc5344031938e00c454f402f80ae2c2a00fcdc706a23714752856102e211bc692857701cd001600281fb15f2019c00f8083005e00d60f78b0a805f007c02c822509b200d40028351190a11840174083800a019c02c8003003e02fc747805114d900be4e3816f153e00bc534406783020166008803595f200140908035036a000c5088b0f16120b7c06c830b17fa2c4201ac01f000a019c0908a11162e020c26c81ef00fe2c2c58a812f00b205bc01a8a9e8107007c0418a9f08c2007c58b800507ea0d3c5348b1507ae0a442518541080a0b52041ca11000a044c1fa839314d2181c0418b151d0233ac58881370075020e0018b090a820a4408c842d161501fe2a0860a80cf05f41d381e91a2202840444059800610b400e8dab041210b41e88e77071e06e406a80d1053601fa017c03107fd00860338ee8800b2c3400280590042005400f8093010a00bc0908323162a29a458b80ad162100be00c8021961a2c240108059000a021417e8ebf003e2c545348b171dde2c3c6cf8103026e066458840219612001402c8011010a165400f8b13162a2c5c50883b3043e05d45878b110022284402880a3018e05bc36b8a9e800b2c3457c801f000a3b0c09b81e900b2020c53481f5024e194432786af0cbe06ec122846106c600bc00a8b09076a025c01040839d8604dc0f4805900223684017ca110242271c07f816f005e10fc751865106460492002caf900b2007c0028083025f04bc112408383020064028400580b20014587801f027e020c11280931612065c16f8011050629a2041c13f02de) (q (ReplayFast.packedGroup 6 0xadc02382610f2a00dc07b8078809f004400180df009e00c4183404f81be012c36a800307620eb4224806501a1012602980df009e012433e80d101ea03bc138806d02c2156c38a81df18223ab2036c0490cfa037c02780d101ea014c077827104aa000c37f8cbf17da00c415e81df060d0126027800301be0124245816b0dfe00440364049809e037c024848f089200446a4404981061bfc027808100e601240268003086612541d881df192e038c2ad4083809e0204039804d0006112c46f8433019a08e4074408181be3022024c04f0006037c248849300ea012c008836b1a9201241d68ead181e3b0a024c0df0092013c0ef855b01ea0864035406d806235cc6a4404f81be05ac3a280d708a900de001867d0f2a11241704031891e11446a4400381be013c1d283a30006020c025803101ee0c92018c0df009e0e941d180030106012c00880530f2a34ec068819300d60a7413840238cfa09dc08840038046000c027401d80621c4a001c003003a0e0c1d383a3074a014c06f803702b205ac0b6816502221744211838b07120c94025837105d60dec76b806d056603c4153814f0f2a02ac150858b1a06215426b80670c92181c558832305de07fc09280c680db05ac558816502da056402982bd01663ab40e58be1047a018626b80670c920bbc08640378706014c37f8e71064a0ad421180f30371008e011803702d60ad4738405988aa0ddc37f404f8daa389c11d8cf500a6037c03084550dfe01641bb879501a20dd40c482771a220ad41df804f000a004c56a406180a601840b5809680c31b54713823b01be01840118017022a156c17982a70432126c09a406180a61b5413f8e27000600740508d1102d60efa029c2e500a62c2a02fc09b1c4d016604d80df08aa019402780b7056a391a029c2f100c2038402c80531d5a037c12881e700be0712030c05900a63ab406f85491db209440f3805f846a0af202cc0531d5a037c15d805f00b23b6202fc2f101c2014c0e282bb1d5a037c02cc09f1825014e17880df03a6075c07d805903ce0af4029810e80b3151c0e0810a80a70ad407d811305e2037c029848b016a01640808165197d0166245848f17d21eb2029c1130102014c06f80d101be0412029c315080a064c192845b08e211bc3ca81bd05e203ec089808101f2033c0e580590366037c05c8d49011a004400c815515620214348868f0c321904029804902b21c4a029ca0905e2055403681a30086017c030829501d6014c56d863b0c7a03543338731039a08142ed898281f7044c04080fa8227075c0e980df1c4e044c2a483a303ce0af408783251b12108c06841139c4e0bc408981d301be114407086ff03ce383a089c1d703a60bc406f811301c204e2089ce2703ba0eb407c80cf00b22ac417881551c4e075c0e981cb01be0fe41fb80e103ce383c15e8455035a06c426b833b15d9043e06f804b03521bfa070c0df0a8e14f408581c104ae1b5475683fb075a1224248844908a20384658804a8217037c33e879508e210cc24784491c4e041604d8d48819f041402c8ab1161a00fc58b80cf0a862c540458bdb099a29a4008801914220e7c58440cf80b2033a082c05902071524067c0cf156103ee36a8d6f0142386a07cc059020d025e36a8e270476025c1df8c1b00a309dc13e4007800e0142076c00709d90376003833e81b7001c16840d9800e061a06ac0070429034e0038298819f001c19c40cb800e34aa064c007078102fe0038c8c817b001c25f40bb800e1062056c00701b9029600382368123001c2f9408f800e0f0a045c00707190226003836c8003001c0004087800e0c02042c007060501fe00385ac80ef001c1ad406f800e132a033c0070725016606f81d9023a3ab408f823f0ab6095c15381c280ab034c0bc80ce80a70d5457a404380862bcc1988af480870ccc1978af68077001c056402183aa076c2a1803b04be00840e44025800e009201dc1050426150c0d280ed039100de60a8163010d00d6003826280631904016c00706e500a600383648043045c15081470e95007e0038d3c80170d24003c04306f2001c178801f006a010c69884d900ce010c01d817700ce002c0148a6915f205bc5878b151b420b7c097400b8086041c021801f001612b46c284d9007605dc0038029077234fc0108a6714de036453a4021800e0084052843b1609008657f8b2f1666049c59a401f8436001a005c1ef000f019c003804d005a007c014800b006202140ec811d023e165409b8169006e39f40828147004208340a54037961a024c00f8ad516122c4c58a811304f62c3a018c1fb0059002e67d802c800f00b400f800719f600da003c007005a007c09982e302522cda003c37f005a001c018801f19f6004c0994007805a014c006800b156233ec0ec8da1000d014e1bf8053005a01546df8695034e00c6083803080a700b400f80290246014c550806f026617ac0834055805a007c0148a6d15b22ca4083800919f6076402a870b165a3b4c1db8c9b0b4e15bc592405599f602140ca4031805a007c099813f017900b6016801b008500b65858055008601640838b091a620134018802914d22be40b78b15005a0ef41dd81f9161a03e405f82a5068e2e1202cc055153e010c02a82250026041c3c4804d00522be40b78a6908c22c5c5088201045e) (ReplayFast.packedGroup 6 0x1161a0024584800705be000c558800515aa00d45dd82cd04b100260018ab1000a05ea003cb0f0006003c0038b11002628440048b15003634fc00b8b09162e29a41da8d7901b22c2a004c10702923b0c0048af91626096401486af076e07e40478ced0aa20292004c22b020d001e00b8a6900362c240098a11066602fa001c0030032002c0848107000d000e00580090212041c56a803f162e022c0018bdb153e364c20783970022001c0064011953e04240838ad5007e022438b80670cc62c5c57c845900fa0f1c03f81cb162617042b1400b80022c32004c001161a2c54084810715aa019c30380c30276001c0048ceb161600e457c80cf153d001e0458bdb15aa00fc0848b1700162a7c0618007002a0044584815f14d1002e033860715aa002c584809300b625ea005cad50016007c03386070c92185400189c702762114069897b003a056c137803d051e088c27286770056009c06d862b05ba02c2005c01f001500660178018801b008456a80230042003407e8b0b0002168400b80290d5e2a7c586840d033d008e010837915a9008600280c3153e008458480150246002a010c0670002001454f803b1aa6053401c802d007e2c8c0648b2c803f000c27c4001804200042a4801f0f122b5200fc0010046007c1b3854916222c540128b0f002e129c534849f077613942048b0a804b0d9c01280bd14d20ccc060402395aa008600281030001007e1098df70042041a000c00106cd003e09e80308003000457c400d82120312000c0011422003c00680c3015a080c00180fe801f0014006c00d15a900060088000801b005c000c00d020e003c3b9800d06ce041c007801314220134011800107c62c2a000c01f001a0d9c0838bfd0a8212c460b800f009a29a45858b171622000c0008a9e8047008c1b3401f94d200341b38107001e2c540fc83bb01da072c753811d026204b403380dd00ee189c2e9824501320394156400f82de003c02b800c801f007c1b3400d95aa00340078a69036600cc23080ba806707d4002842d156201bc62e8b12801b29a4020813d006200dc006800b006600e40018a9c808329a456c803783ea034c051403181462aa2016cb2b00722a8a011c2df161d00061268411065a2efc0008095031d0076699802c803305bc005400380a6006422a8059003a00dc0018ead00621e540c6807b00460acc28e40238006006422a80df00620164029801d0f2a063403d801104e1000e01b801d0032016437f845500a6008c225849508e21e546408189056a000c28e807a8007014c011801900b200dc37f844b092a11c43ca8245000610140e580431c4d00de1d88037004700740298022806f000c00c801d0dfe0c8415c401d8092000c00e8405006e0e5c083804100c500de02480530032016437f801d089610a424a8071006e0ec402883be806f006437f8049003a01642258429092a0ec402980711c5e39c200ec0df01a20074018c01900b21bfc22a86d51d5a0ec4228849501ee03cc03d82bb016d007600e867d04b6095400c84550092014c01882bd03d606c40f9403180320aec738401d81be034400c806508a9006602980310562006433e825b02210066172803101be000c0298405006e11c42368795048a0a7400e8315008a01ac00c8b0b1612284457c8b0d00ba032a00cc0470396037c0298003080a00dc2388795048a122c00c8d4900870e5c021404780060124172803708e21e5400e8031053a11b4022806b0852122c1598ead08722c2c0618a11161a2c5c0a08b08803b00c401b848b091a012406f82b3003a3ab428e8d4a803b05640e580c5003a028a021caf90dfa2c3201bc037091e1244224844b01be35240088d4a806f0b9401882b1008e096c2718795055600dc29c8d90806f0acc15880490006014c0f583068063014c06f8031006e015413c8261070200dc06f803100a6000c024810700aa091413c826101ce012c18a8ad902aa010c2028e4f09161224068847d02ca16e41d687148097012c01880df1a95012e01880030092041c02980df006e015413c826101ce09142468e4f080a36c42d8843115b20554021831500960df42794043810a1a4c569865d15b500de018803700860c7c0344043809200c455881590006041c06f806d0396307402180b3047a078c7138e21075a124c1fb8d4b09de0182021c049020e01b40e58037006237640ac805301be07ac15e81c7021e06ac079831b0032037c02184951c42017a021c31500922ac4001810709220dac02380e7009e2b64504800d1cde010c64a8086808f000c029804680db00dc034c09b1d59011e2198110806f000c024810700a6037c3ca80d104f2098420280e7006e1b541cb809115b500de06f80d100a61e5413c8261083a000c70780b30462078c0578e268063004406f803101a2014c3ca8271083a000c0248107006e01a4020804680d3124c03a8d4900960eb41b581e319c201aa023c0df00620344029879504e2107405384050006012401b827f092a01c41df839700c500c606f8047006201a2023c049020e0274023404f89ce013a034c0650095018e083809100c5013e0548518808f03dc0018053006e09fc088843300d2341201bc05301be1b5475683b1009e0eac0088c131c02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19482 : (runProg 6 (evenMask 217) (s19482,get4 s19482 0) p19482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h34 h50 h51 h57 h67 h74 h85 h98 h114 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u16 := (R (R (R (R Z6453 u21 21) u34 34) u85 85) u98 98)
  have u80 := (R (R (R (R Z6454 u21 21) u34 34) u85 85) u98 98)
  have u64 := (R (R (R (R Z6455 u21 21) u34 34) u85 85) u98 98)
  have u128 := (R (R (R (R Z6456 u21 21) u34 34) u85 85) u98 98)
  have good : Claims4 f s19482 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4766,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1382,Z7091,Z1382,Z1382⟩,(R u112 Z2287 112),Z3325⟩,⟨⟨(R u74 Z501 74),Z5052,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1557 96),(R (R Z7354 u34 34) u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2457 48),Z3644⟩,⟨⟨(R Z775 u80 80),Z5286,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1894,(R (R Z7637 u21 21) u85 85),Z1894,Z1894⟩,Z2797,Z3852⟩,⟨⟨Z1194,Z5685,Z1194,Z1194⟩,⟨Z2084,(R (R Z7750 u34 34) u98 98),Z2084,Z2084⟩,Z3046,Z4241⟩⟩,⟨⟨⟨(R u4 Z159 4),Z4861,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨Z1412,(R (R Z7117 u21 21) u85 85),Z1412,Z1412⟩,Z2333,Z3424⟩,⟨⟨(R u67 Z547 67),Z5087,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u96 Z1602 96),(R (R Z7426 u21 21) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2602 113),Z3683⟩,⟨⟨Z936,Z5338,Z936,Z936⟩,⟨(R u118 Z1960 118),(R (R Z7658 u21 21) u85 85),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z2840,Z3876⟩,⟨⟨(R u96 Z1232 96),Z5784,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2162 u10 10) u34 34),Z7838,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,(R Z3104 u128 128),Z4415⟩⟩,⟨⟨⟨Z270,Z4920,Z270,Z270⟩,⟨(R u96 Z1457 96),Z7145,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2360 48),Z3488⟩,⟨⟨Z634,Z5156,Z634,Z634⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7520,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2652 u50 50) u51 51),Z3721⟩,⟨⟨(R u4 Z1003 4),Z5397,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z2004,(R (R Z7682 u21 21) u85 85),Z2004,Z2004⟩,(R u113 Z2933 113),Z4007⟩,⟨⟨Z1287,(R (R Z6934 u21 21) u85 85),Z1287,Z1287⟩,Z2214,Z3158,Z4559⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4973,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R Z1514 u85 85),Z7318,(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R u48 Z2407 48),Z3560⟩,⟨⟨Z706,Z5198,Z706,Z706⟩,⟨(R Z1839 u34 34),(R (R Z7576 u21 21) u85 85),(R Z1839 u34 34),(R Z1839 u34 34)⟩,(R u118 (R u113 Z2708 113) 118),Z3774⟩,⟨⟨Z1133,Z5544,Z1133,Z1133⟩,⟨(R u48 Z2039 48),Z7719,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z2996 u114 114),Z4187⟩,⟨⟨Z1348,Z7007,Z1348,Z1348⟩,Z2242,Z3250,Z4699⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z4789,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1390,(R (R Z7095 u21 21) u85 85),Z1390,Z1390⟩,Z2308,Z3335⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5065,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1572,Z7373,Z1572,Z1572⟩,(R u112 Z2472 112),Z3651⟩,⟨⟨Z883,Z5292,Z883,Z883⟩,⟨Z1911,(R (R (R (R Z7643 u21 21) u34 34) u85 85) u98 98),Z1911,Z1911⟩,(R Z2813 u51 51),Z3856⟩,⟨⟨(R Z1198 u85 85),Z5691,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2110,(R (R Z7757 u34 34) u98 98),Z2110,Z2110⟩,Z3050,Z4301⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z4876,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u32 Z1424 32),Z7122,(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2337,Z3432⟩,⟨⟨Z557,Z5113,Z557,Z557⟩,⟨(R u96 Z1607 96),(R (R Z7489 u21 21) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u113 Z2612 113),Z3699⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5357,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1977,(R (R Z7664 u21 21) u85 85),Z1977,Z1977⟩,(R u118 Z2867 118),Z3881⟩,⟨⟨(R u96 Z1241 96),Z5837,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u74 Z2178 74),Z7850,(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3121,Z4481⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4929,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1478,Z7160,Z1478,Z1478⟩,(R u112 Z2375 112),Z3496⟩,⟨⟨Z648,Z5170,Z648,Z648⟩,⟨(R Z1787 u3 3),Z7556,(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2671,Z3756⟩,⟨⟨Z1019,Z5404,Z1019,Z1019⟩,⟨Z2015,(R (R Z7686 u21 21) u85 85),Z2015,Z2015⟩,(R u113 Z2939 113),Z4025⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R (R Z6974 u21 21) u85 85),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,Z2219,(R (R Z3184 u54 54) u64 64),Z4587⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5000,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1519,(R (R (R (R Z7333 u21 21) u34 34) u85 85) u98 98),Z1519,Z1519⟩,(R u48 Z2411 48),Z3577⟩,⟨⟨Z737,Z5204,Z737,Z737⟩,⟨(R (R Z1867 u68 68) u98 98),(R (R Z7589 u34 34) u98 98),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,(R u113 Z2719 113),Z3800⟩,⟨⟨(R u118 Z1139 118),Z5565,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u48 Z2050 48),Z7732,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3006,Z4207⟩,⟨⟨(R u74 Z1353 74),(R (R Z7056 u21 21) u85 85),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u48 Z2253 48),(R Z3258 u128 128),Z4733⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4797,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1400,(R (R (R (R Z7108 u21 21) u34 34) u85 85) u98 98),Z1400,Z1400⟩,Z2315,Z3352⟩,⟨⟨Z519,Z5071,Z519,Z519⟩,⟨(R u32 Z1578 32),Z7392,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2478 112),Z3663⟩,⟨⟨(R Z907 u50 50),Z5302,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R (R (R Z7648 u21 21) u34 34) u85 85) u98 98),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2822,Z3864⟩,⟨⟨(R u32 Z1206 32),Z5707,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2133 u73 73) u97 97),Z7785,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R Z3075 u64 64),Z4383⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4888,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1440 96),(R (R Z7128 u34 34) u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2341,Z3446⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z5134,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R u96 Z1643 96),(R (R (R (R Z7502 u21 21) u34 34) u85 85) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2616 113),Z3706⟩,⟨⟨(R u67 Z970 67),Z5376,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1993,(R (R Z7669 u21 21) u85 85),Z1993,Z1993⟩,(R u118 Z2879 118),Z3885⟩,⟨⟨(R u96 Z1247 96),Z5849,(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2200,Z3141,Z4503⟩⟩,⟨⟨⟨Z300,Z4935,Z300,Z300⟩,⟨Z1498,Z7168,Z1498,Z1498⟩,(R u112 Z2385 112),Z3505⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5179,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1808,Z7566,Z1808,Z1808⟩,(R Z2676 u114 114),Z3761⟩,⟨⟨Z1037,Z5414,Z1037,Z1037⟩,⟨Z2019,(R (R Z7693 u34 34) u98 98),Z2019,Z2019⟩,Z2962,Z4089⟩,⟨⟨Z1335,(R (R Z6979 u21 21) u85 85),Z1335,Z1335⟩,Z2228,(R Z3207 u128 128),Z4639⟩⟩,⟨⟨⟨(R Z377 u16 16),Z5017,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u32 Z1533 32),(R (R Z7337 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2431 112),Z3613⟩,⟨⟨Z762,Z5248,Z762,Z762⟩,⟨Z1871,(R (R Z7595 u34 34) u98 98),Z1871,Z1871⟩,(R u118 Z2780 118),Z3825⟩,⟨⟨Z1148,Z5571,Z1148,Z1148⟩,⟨(R u112 Z2065 112),(R (R Z7737 u34 34) u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3021 u51 51) u57 57),Z4219⟩,⟨⟨Z1368,Z7065,Z1368,Z1368⟩,(R u112 Z2273 112),(R Z3262 u128 128),Z4743⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4834,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1408,(R (R Z7112 u21 21) u85 85),Z1408,Z1408⟩,Z2329,Z3384⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5080,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1582 32),Z7397,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2511 113),Z3670⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5328,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u118 Z1953 118),(R (R Z7652 u21 21) u85 85),(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z2836,Z3870⟩,⟨⟨(R u32 Z1216 32),Z5768,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2157 u34 34),Z7797,(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z3092,Z4397⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4907,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1450 96),(R (R Z7134 u34 34) u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2345,Z3460⟩,⟨⟨Z618,Z5150,Z618,Z618⟩,⟨(R u96 Z1649 96),(R (R Z7508 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2645,Z3712⟩,⟨⟨Z990,Z5391,Z990,Z990⟩,⟨Z2000,(R (R Z7674 u21 21) u85 85),Z2000,Z2000⟩,(R u113 Z2924 113),Z3983⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5871,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,Z2208,Z3152,Z4523⟩⟩,⟨⟨⟨Z310,Z4950,Z310,Z310⟩,⟨Z1505,(R (R Z7297 u34 34) u98 98),Z1505,Z1505⟩,(R u112 Z2389 112),Z3540⟩,⟨⟨Z680,Z5189,Z680,Z680⟩,⟨(R u4 Z1825 4),(R (R Z7570 u21 21) u85 85),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2681,Z3767⟩,⟨⟨Z1095,Z5525,Z1095,Z1095⟩,⟨Z2029,Z7702,Z2029,Z2029⟩,Z2988,Z4119⟩,⟨⟨(R u74 Z1341 74),(R (R Z6993 u34 34) u98 98),(R u74 Z1341 74),(R u74 Z1341 74)⟩,Z2236,(R Z3235 u64 64),Z4671⟩⟩,⟨⟨⟨(R Z403 u80 80),Z5035,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u96 Z1547 96),Z7349,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2435 112),Z3617⟩,⟨⟨(R Z771 u80 80),Z5270,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1886,(R (R (R (R Z7633 u21 21) u34 34) u85 85) u98 98),Z1886,Z1886⟩,(R u118 (R Z2785 u114 114) 118),Z3830⟩,⟨⟨(R Z1170 u21 21),Z5586,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u112 Z2073 112),(R (R Z7741 u34 34) u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3030,Z4229⟩,⟨⟨Z1376,(R (R Z7083 u21 21) u85 85),Z1376,Z1376⟩,(R u112 Z2280 112),Z3321,Z4758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4774,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1385,Z7092,Z1385,Z1385⟩,Z2292,Z3326⟩,⟨⟨(R u74 Z504 74),Z5053,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1558 96),(R (R Z7355 u34 34) u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2461 48),Z3645⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5289,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1896,(R (R Z7639 u21 21) u85 85),Z1896,Z1896⟩,Z2801,Z3853⟩,⟨⟨(R Z1195 u85 85),Z5686,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7752 u34 34) u98 98),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3047,Z4243⟩⟩,⟨⟨⟨(R u4 Z160 4),Z4862,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u32 Z1414 32),(R (R Z7118 u34 34) u98 98),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2334,Z3427⟩,⟨⟨Z548,Z5107,Z548,Z548⟩,⟨(R u96 Z1604 96),(R (R Z7432 u21 21) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2603 113),Z3684⟩,⟨⟨Z941,Z5339,Z941,Z941⟩,⟨(R u118 Z1966 118),(R (R Z7660 u21 21) u85 85),(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R (R Z2864 u54 54) u64 64),Z3877⟩,⟨⟨(R u96 Z1235 96),Z5819,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u74 Z2166 74),Z7839,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3105,Z4419⟩⟩,⟨⟨⟨Z288,Z4921,Z288,Z288⟩,⟨(R u96 Z1458 96),Z7150,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2361 48),Z3489⟩,⟨⟨Z638,Z5165,Z638,Z638⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7521,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2659,Z3724⟩,⟨⟨(R u4 Z1005 4),Z5399,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z2006,(R (R Z7683 u21 21) u85 85),Z2006,Z2006⟩,(R u113 Z2934 113),Z4009⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R Z6959 u21 21) u85 85),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,Z2215,Z3168,Z4563⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4975,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1516 u85 85),Z7319,(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u48 Z2408 48),Z3561⟩,⟨⟨(R Z721 u80 80),Z5200,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1852,(R (R Z7577 u21 21) u85 85),Z1852,Z1852⟩,(R u118 (R u113 Z2712 113) 118),Z3793⟩,⟨⟨(R u118 Z1134 118),Z5547,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u48 Z2041 48),Z7722,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z2997 u114 114),Z4197⟩,⟨⟨(R u74 Z1349 74),Z7032,(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u48 Z2243 48),Z3251,Z4707⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4791,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1395,Z7103,Z1395,Z1395⟩,Z2312,Z3337⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5066,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1573 32),Z7376,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2473 112),Z3654⟩,⟨⟨Z897,Z5294,Z897,Z897⟩,⟨(R Z1918 u97 97),(R (R (R (R Z7644 u21 21) u34 34) u85 85) u98 98),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2818,Z3857⟩,⟨⟨(R Z1200 u85 85),Z5692,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2115,(R (R Z7763 u34 34) u98 98),Z2115,Z2115⟩,Z3051,Z4331⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4881,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u32 Z1425 32),Z7124,(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2338,Z3434⟩,⟨⟨(R Z561 u73 73),Z5128,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1608 96),(R (R Z7491 u34 34) u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2613 113),Z3701⟩,⟨⟨Z967,Z5361,Z967,Z967⟩,⟨Z1984,(R (R Z7665 u21 21) u85 85),Z1984,Z1984⟩,(R u118 Z2870 118),Z3882⟩,⟨⟨(R u96 Z1242 96),Z5839,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u74 Z2181 74),Z7851,(R u74 Z2181 74),(R u74 Z2181 74)⟩,(R Z3126 u57 57),Z4487⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4930,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1479,Z7161,Z1479,Z1479⟩,(R u112 Z2376 112),Z3500⟩,⟨⟨Z654,Z5172,Z654,Z654⟩,⟨(R (R Z1788 u3 3) u51 51),Z7562,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,Z2672,Z3758⟩,⟨⟨Z1022,Z5406,Z1022,Z1022⟩,⟨Z2016,(R (R Z7687 u21 21) u85 85),Z2016,Z2016⟩,Z2942,Z4037⟩,⟨⟨Z1307,(R (R Z6975 u21 21) u85 85),Z1307,Z1307⟩,Z2225,(R u118 Z3189 118),Z4619⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5013,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1520 32),(R (R Z7334 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2428 112),Z3579⟩,⟨⟨(R Z747 u16 16),Z5206,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1868 u68 68) u98 98),(R (R Z7590 u34 34) u98 98),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,(R u113 Z2724 113),Z3820⟩,⟨⟨(R u118 Z1140 118),Z5566,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2058 112),(R (R Z7733 u34 34) u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3009,Z4211⟩,⟨⟨Z1355,Z7057,Z1355,Z1355⟩,(R u48 Z2255 48),(R Z3259 u128 128),Z4734⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4816,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1401,(R (R Z7109 u21 21) u85 85),Z1401,Z1401⟩,Z2318,Z3357⟩,⟨⟨Z522,Z5072,Z522,Z522⟩,⟨(R u32 Z1579 32),Z7393,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2481 112),Z3665⟩,⟨⟨(R Z908 u50 50),Z5308,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R (R (R Z7649 u21 21) u34 34) u85 85) u98 98),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2830,Z3866⟩,⟨⟨(R u32 Z1210 32),Z5761,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2134 u73 73) u97 97),Z7791,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R Z3077 u64 64),Z4387⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4892,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1444 96),(R (R Z7130 u34 34) u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2342,Z3447⟩,⟨⟨(R u74 Z594 74),Z5136,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1644 96),(R (R Z7503 u21 21) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2617 113),Z3707⟩,⟨⟨(R u67 Z979 67),Z5378,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1996,(R (R Z7670 u21 21) u85 85),Z1996,Z1996⟩,Z2885,Z3886⟩,⟨⟨Z1254,Z5852,Z1254,Z1254⟩,Z2203,Z3143,Z4507⟩⟩,⟨⟨⟨Z304,Z4940,Z304,Z304⟩,⟨Z1499,Z7169,Z1499,Z1499⟩,(R u112 Z2386 112),Z3506⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5181,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u67 Z1809 67),(R (R Z7567 u21 21) u85 85),(R u67 Z1809 67),(R u67 Z1809 67)⟩,(R Z2677 u114 114),Z3762⟩,⟨⟨(R Z1038 u68 68),Z5417,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z2020,(R (R Z7695 u34 34) u98 98),Z2020,Z2020⟩,Z2965,Z4091⟩,⟨⟨(R u74 Z1336 74),(R (R Z6980 u21 21) u85 85),(R u74 Z1336 74),(R u74 Z1336 74)⟩,Z2229,Z3211,Z4647⟩⟩,⟨⟨⟨Z382,Z5019,Z382,Z382⟩,⟨(R u32 Z1534 32),(R (R Z7339 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2432 112),Z3614⟩,⟨⟨Z763,Z5250,Z763,Z763⟩,⟨Z1879,Z7597,Z1879,Z1879⟩,(R u118 (R Z2781 u114 114) 118),Z3826⟩,⟨⟨Z1165,Z5575,Z1165,Z1165⟩,⟨(R u112 Z2067 112),(R (R Z7738 u34 34) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3023 u51 51) u57 57),Z4221⟩,⟨⟨Z1371,Z7066,Z1371,Z1371⟩,(R u112 Z2274 112),Z3317,Z4744⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4842,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1409,(R (R Z7114 u21 21) u85 85),Z1409,Z1409⟩,Z2330,Z3385⟩,⟨⟨(R u67 Z543 67),Z5081,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u96 Z1599 96),(R (R Z7399 u21 21) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2512 113),Z3674⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5330,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1954,(R (R Z7653 u21 21) u85 85),Z1954,Z1954⟩,Z2837,Z3873⟩,⟨⟨(R u32 Z1219 32),Z5772,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2158 u10 10) u34 34),Z7801,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,(R Z3099 u128 128),Z4399⟩⟩,⟨⟨⟨Z247,Z4909,Z247,Z247⟩,⟨(R u96 Z1451 96),(R (R Z7135 u34 34) u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2349 48),Z3463⟩,⟨⟨Z622,Z5151,Z622,Z622⟩,⟨(R u96 Z1652 96),(R (R Z7510 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2647,Z3713⟩,⟨⟨(R u4 Z992 4),Z5393,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z2001,(R (R Z7675 u21 21) u85 85),Z2001,Z2001⟩,(R u113 Z2927 113),Z3985⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R (R Z6889 u21 21) u85 85),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,Z2209,Z3153,Z4531⟩⟩,⟨⟨⟨Z320,Z4951,Z320,Z320⟩,⟨Z1508,(R (R Z7308 u21 21) u85 85),Z1508,Z1508⟩,Z2401,Z3555⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z5192,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1826,(R (R Z7571 u21 21) u85 85),Z1826,Z1826⟩,(R u49 Z2692 49),Z3769⟩,⟨⟨Z1107,Z5530,Z1107,Z1107⟩,⟨Z2030,Z7706,Z2030,Z2030⟩,Z2991,Z4159⟩,⟨⟨Z1342,(R (R Z6994 u34 34) u98 98),Z1342,Z1342⟩,Z2239,(R Z3236 u64 64),Z4681⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u80 80),Z5036,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨(R u96 Z1548 96),Z7351,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2436 112),Z3619⟩,⟨⟨(R Z772 u80 80),Z5271,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1887,(R (R Z7634 u21 21) u85 85),Z1887,Z1887⟩,Z2787,Z3831⟩,⟨⟨Z1180,Z5666,Z1180,Z1180⟩,⟨(R u112 Z2074 112),(R (R Z7742 u34 34) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3033,Z4231⟩,⟨⟨Z1377,Z7084,Z1377,Z1377⟩,(R u112 Z2281 112),Z3322,Z4760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4777,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1386,Z7093,Z1386,Z1386⟩,Z2295,Z3327⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5056,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1559 96),(R (R Z7360 u34 34) u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2462 48),Z3647⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5290,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1897,(R (R Z7641 u21 21) u85 85),Z1897,Z1897⟩,Z2807,Z3854⟩,⟨⟨(R Z1196 u85 85),Z5687,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z7755 u34 34) u98 98),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3048,Z4249⟩⟩,⟨⟨⟨(R u4 Z161 4),Z4864,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u32 Z1418 32),Z7119,(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2335,Z3428⟩,⟨⟨(R u67 Z555 67),Z5108,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u96 Z1605 96),(R (R Z7434 u34 34) u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2604 113),Z3686⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5353,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u118 Z1970 118),(R (R Z7661 u21 21) u85 85),(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R Z2865 u64 64),Z3878⟩,⟨⟨(R u96 Z1236 96),Z5826,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u74 Z2169 74),Z7841,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3109,Z4467⟩⟩,⟨⟨⟨Z289,Z4923,Z289,Z289⟩,⟨Z1466,Z7151,Z1466,Z1466⟩,(R u48 Z2362 48),Z3493⟩,⟨⟨(R Z643 u9 9),Z5166,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1765,(R (R Z7522 u34 34) u98 98),Z1765,Z1765⟩,Z2662,Z3733⟩,⟨⟨Z1016,Z5401,Z1016,Z1016⟩,⟨Z2007,(R (R Z7684 u21 21) u85 85),Z2007,Z2007⟩,(R u113 Z2936 113),Z4017⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z6969,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,Z2217,(R (R Z3179 u54 54) u64 64),Z4575⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4992,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R Z1517 u85 85),(R (R Z7322 u34 34) u98 98),(R Z1517 u85 85),(R Z1517 u85 85)⟩,(R u48 Z2409 48),Z3572⟩,⟨⟨Z724,Z5201,Z724,Z724⟩,⟨(R Z1865 u98 98),(R (R Z7578 u34 34) u98 98),(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R u118 (R u113 Z2713 113) 118),Z3794⟩,⟨⟨(R u118 Z1137 118),Z5549,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u48 Z2047 48),Z7728,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2999,Z4199⟩,⟨⟨(R u74 Z1350 74),Z7054,(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u48 Z2247 48),Z3252,Z4725⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4793,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1397,Z7105,Z1397,Z1397⟩,Z2313,Z3339⟩,⟨⟨Z512,Z5067,Z512,Z512⟩,⟨(R u32 Z1576 32),Z7384,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2474 112),Z3656⟩,⟨⟨(R Z905 u50 50),Z5296,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R (R (R Z7645 u21 21) u34 34) u85 85) u98 98),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2819,Z3861⟩,⟨⟨Z1201,Z5703,Z1201,Z1201⟩,⟨Z2121,Z7774,Z2121,Z2121⟩,Z3052,Z4339⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z4885,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u32 Z1430 32),Z7126,(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2339,Z3437⟩,⟨⟨Z565,Z5131,Z565,Z565⟩,⟨Z1624,Z7494,Z1624,Z1624⟩,(R u113 Z2614 113),Z3703⟩,⟨⟨(R u67 Z968 67),Z5362,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1989,(R (R Z7666 u21 21) u85 85),Z1989,Z1989⟩,Z2873,Z3883⟩,⟨⟨(R u96 Z1244 96),Z5841,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R Z2183 u98 98),(R Z3130 u57 57),Z4489⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4931,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1485,Z7162,Z1485,Z1485⟩,(R u112 Z2377 112),Z3501⟩,⟨⟨Z660,Z5174,Z660,Z660⟩,⟨(R (R Z1789 u3 3) u51 51),Z7563,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,Z2674,Z3759⟩,⟨⟨Z1030,Z5407,Z1030,Z1030⟩,⟨Z2017,(R (R Z7688 u34 34) u98 98),Z2017,Z2017⟩,Z2946,Z4053⟩,⟨⟨Z1312,(R (R Z6976 u21 21) u85 85),Z1312,Z1312⟩,Z2226,(R u118 Z3193 118),Z4627⟩⟩,⟨⟨⟨Z353,Z5014,Z353,Z353⟩,⟨(R u32 Z1521 32),(R (R Z7335 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2429 112),Z3589⟩,⟨⟨(R Z749 u16 16),Z5223,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1869 u68 68),(R (R Z7591 u34 34) u98 98),(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R u118 Z2774 118),Z3821⟩,⟨⟨(R u118 Z1141 118),Z5568,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u112 Z2061 112),(R (R Z7734 u34 34) u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3018,Z4213⟩,⟨⟨Z1360,Z7062,Z1360,Z1360⟩,(R u48 Z2261 48),(R Z3260 u128 128),Z4737⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4819,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1402,(R (R Z7110 u21 21) u85 85),Z1402,Z1402⟩,Z2319,Z3359⟩,⟨⟨Z531,Z5076,Z531,Z531⟩,⟨(R u32 Z1580 32),Z7394,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3666⟩,⟨⟨Z920,Z5309,Z920,Z920⟩,⟨Z1924,(R (R (R (R Z7650 u21 21) u34 34) u85 85) u98 98),Z1924,Z1924⟩,Z2834,Z3868⟩,⟨⟨(R u32 Z1212 32),Z5764,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2135 u73 73) u97 97),Z7792,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3080,Z4389⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4899,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1445 96),(R (R Z7131 u34 34) u98 98),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2343,Z3452⟩,⟨⟨(R u74 Z595 74),Z5137,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1645 96),(R (R Z7504 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2626,Z3708⟩,⟨⟨(R Z984 u81 81),Z5380,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1998,(R (R Z7671 u21 21) u85 85),Z1998,Z1998⟩,(R Z2891 u128 128),Z3973⟩,⟨⟨Z1255,Z5858,Z1255,Z1255⟩,Z2204,Z3147,Z4509⟩⟩,⟨⟨⟨Z308,Z4946,Z308,Z308⟩,⟨Z1502,Z7170,Z1502,Z1502⟩,(R u112 Z2387 112),Z3531⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5182,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R Z1812 u97 97),(R (R (R (R Z7568 u21 21) u34 34) u85 85) u98 98),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R Z2678 u114 114),Z3763⟩,⟨⟨(R Z1039 u68 68),Z5488,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z2026,Z7697,Z2026,Z2026⟩,(R (R Z2968 u50 50) u57 57),Z4109⟩,⟨⟨Z1338,(R (R Z6981 u21 21) u85 85),Z1338,Z1338⟩,Z2230,Z3222,Z4659⟩⟩,⟨⟨⟨Z383,Z5032,Z383,Z383⟩,⟨(R u32 Z1535 32),(R (R Z7341 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2433 112),Z3615⟩,⟨⟨Z764,Z5251,Z764,Z764⟩,⟨Z1881,Z7601,Z1881,Z1881⟩,(R u118 (R Z2782 u114 114) 118),Z3827⟩,⟨⟨Z1167,Z5576,Z1167,Z1167⟩,⟨(R u112 Z2070 112),(R (R Z7739 u34 34) u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z3025 u51 51) u57 57),Z4223⟩,⟨⟨Z1374,Z7067,Z1374,Z1374⟩,(R u112 Z2275 112),Z3319,Z4745⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),Z4847,(R (R u67 Z139 67) u68 68),(R (R u67 Z139 67) u68 68)⟩,⟨Z1410,(R (R Z7115 u21 21) u85 85),Z1410,Z1410⟩,Z2331,Z3395⟩,⟨⟨Z545,Z5082,Z545,Z545⟩,⟨(R u96 Z1600 96),(R (R Z7411 u21 21) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2515 113),Z3680⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5333,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u118 Z1958 118),(R (R Z7654 u21 21) u85 85),(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z2838,Z3874⟩,⟨⟨(R u32 Z1221 32),Z5775,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2159 u10 10),Z7813,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R Z3101 u128 128),Z4407⟩⟩,⟨⟨⟨Z250,Z4913,Z250,Z250⟩,⟨(R u96 Z1452 96),(R (R Z7136 u34 34) u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2350 48),Z3465⟩,⟨⟨Z632,Z5153,Z632,Z632⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7511 u21 21) u85 85),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z2648,Z3716⟩,⟨⟨Z993,Z5395,Z993,Z993⟩,⟨Z2002,(R (R Z7676 u21 21) u85 85),Z2002,Z2002⟩,(R u113 Z2928 113),Z3993⟩,⟨⟨Z1281,Z6899,Z1281,Z1281⟩,Z2211,Z3156,Z4543⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4971,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1511,Z7309,Z1511,Z1511⟩,(R u48 Z2402 48),Z3557⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z5194,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R u4 Z1827 4),(R (R Z7572 u21 21) u85 85),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u49 Z2693 49),Z3771⟩,⟨⟨Z1112,Z5536,Z1112,Z1112⟩,⟨(R u48 Z2035 48),Z7708,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z2993 u114 114),Z4175⟩,⟨⟨(R u74 Z1343 74),(R (R Z6998 u34 34) u98 98),(R u74 Z1343 74),(R u74 Z1343 74)⟩,Z2240,Z3248,Z4689⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u80 80),Z5041,(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨(R u96 Z1549 96),Z7352,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2437 112),Z3620⟩,⟨⟨(R Z773 u80 80),Z5273,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1891,(R (R Z7635 u21 21) u85 85),Z1891,Z1891⟩,Z2795,Z3832⟩,⟨⟨Z1181,Z5670,Z1181,Z1181⟩,⟨(R u112 Z2076 112),(R (R Z7744 u34 34) u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3034,Z4237⟩,⟨⟨Z1380,(R (R Z7085 u34 34) u98 98),Z1380,Z1380⟩,(R u112 Z2285 112),Z3323,Z4762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4782,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1388,Z7094,Z1388,Z1388⟩,Z2304,Z3328⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5061,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1560 96),Z7366,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3649⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5291,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1899,(R (R Z7642 u21 21) u85 85),Z1899,Z1899⟩,(R Z2810 u51 51),Z3855⟩,⟨⟨(R Z1197 u85 85),Z5689,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7756 u34 34) u98 98),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3049,Z4251⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z4866,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u32 Z1419 32),Z7120,(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2336,Z3430⟩,⟨⟨(R u67 Z556 67),Z5109,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u96 Z1606 96),(R (R Z7444 u34 34) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2605 113),Z3697⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5356,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1972 u98 98),(R (R Z7663 u21 21) u85 85),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R (R Z2866 u54 54) u64 64),Z3880⟩,⟨⟨(R u96 Z1238 96),Z5827,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u74 Z2172 74),Z7849,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3119,Z4471⟩⟩,⟨⟨⟨Z293,Z4927,Z293,Z293⟩,⟨Z1472,Z7159,Z1472,Z1472⟩,(R u48 Z2364 48),Z3495⟩,⟨⟨(R Z644 u9 9),Z5168,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1770,(R (R Z7525 u34 34) u98 98),Z1770,Z1770⟩,Z2663,Z3735⟩,⟨⟨Z1017,Z5402,Z1017,Z1017⟩,⟨Z2014,(R (R Z7685 u21 21) u85 85),Z2014,Z2014⟩,(R u113 Z2937 113),Z4019⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R (R (R (R Z6972 u21 21) u34 34) u85 85) u98 98),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,Z2218,(R (R Z3182 u54 54) u64 64),Z4579⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4994,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R Z1518 u85 85),(R (R Z7332 u21 21) u85 85),(R Z1518 u85 85),(R Z1518 u85 85)⟩,(R u48 Z2410 48),Z3575⟩,⟨⟨Z735,Z5202,Z735,Z735⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R Z7588 u34 34) u98 98),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,(R u113 Z2718 113),Z3799⟩,⟨⟨Z1138,Z5564,Z1138,Z1138⟩,⟨(R u48 Z2048 48),Z7729,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3005,Z4205⟩,⟨⟨(R u74 Z1352 74),Z7055,(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u48 Z2249 48),Z3253,Z4727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4795,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1398,(R (R Z7107 u21 21) u85 85),Z1398,Z1398⟩,Z2314,Z3351⟩,⟨⟨Z518,Z5069,Z518,Z518⟩,⟨(R u32 Z1577 32),Z7387,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2477 112),Z3661⟩,⟨⟨(R Z906 u50 50),Z5301,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R (R (R Z7646 u21 21) u34 34) u85 85) u98 98),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2820,Z3863⟩,⟨⟨(R u32 Z1203 32),Z5704,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7783,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3054,Z4379⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4887,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1432 32),Z7127,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2340,Z3445⟩,⟨⟨(R u4 Z573 4),Z5132,(R u4 Z573 4),(R u4 Z573 4)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R Z7501 u21 21) u85 85),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,(R u113 Z2615 113),Z3704⟩,⟨⟨Z969,Z5374,Z969,Z969⟩,⟨Z1990,(R (R Z7667 u21 21) u85 85),Z1990,Z1990⟩,(R u118 Z2878 118),Z3884⟩,⟨⟨(R u96 Z1245 96),Z5842,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2189,(R Z3131 u57 57),Z4501⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4933,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1490 u21 21),Z7167,(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u112 Z2378 112),Z3503⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5177,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R Z1791 u3 3) u51 51),Z7565,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R Z2675 u114 114),Z3760⟩,⟨⟨(R Z1036 u68 68),Z5413,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z2018,(R (R Z7691 u34 34) u98 98),Z2018,Z2018⟩,Z2958,Z4067⟩,⟨⟨Z1316,(R (R Z6978 u21 21) u85 85),Z1316,Z1316⟩,Z2227,(R u118 Z3202 118),Z4635⟩⟩,⟨⟨⟨(R u4 Z354 4),Z5015,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R u32 Z1530 32),(R (R Z7336 u21 21) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2430 112),Z3594⟩,⟨⟨Z761,Z5233,Z761,Z761⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R Z7594 u34 34) u98 98),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,(R u118 Z2776 118),Z3823⟩,⟨⟨(R Z1142 u85 85),Z5570,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2064 112),(R (R Z7735 u34 34) u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z3020 u51 51) u57 57),Z4215⟩,⟨⟨Z1362,Z7064,Z1362,Z1362⟩,(R u112 Z2269 112),(R Z3261 u128 128),Z4741⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4824,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1404,(R (R Z7111 u21 21) u85 85),Z1404,Z1404⟩,Z2326,Z3378⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5078,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1581 32),Z7396,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3668⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5312,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1945 u34 34) u54 54),(R (R (R (R Z7651 u21 21) u34 34) u85 85) u98 98),(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,Z2835,Z3869⟩,⟨⟨(R u32 Z1215 32),Z5766,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2136,Z7794,Z2136,Z2136⟩,Z3081,Z4391⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4904,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1446 96),(R (R Z7133 u34 34) u98 98),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2344,Z3456⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z5149,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u96 Z1648 96),(R (R Z7505 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2628,Z3710⟩,⟨⟨Z989,Z5390,Z989,Z989⟩,⟨Z1999,(R (R Z7672 u21 21) u85 85),Z1999,Z1999⟩,(R u113 Z2921 113),Z3981⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5862,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,Z2205,Z3151,Z4511⟩⟩,⟨⟨⟨Z309,Z4948,Z309,Z309⟩,⟨Z1504,Z7171,Z1504,Z1504⟩,(R u112 Z2388 112),Z3536⟩,⟨⟨Z671,Z5188,Z671,Z671⟩,⟨Z1818,(R (R Z7569 u21 21) u85 85),Z1818,Z1818⟩,(R Z2680 u114 114),Z3765⟩,⟨⟨(R Z1040 u68 68),Z5521,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z2028,Z7701,Z2028,Z2028⟩,Z2978,Z4111⟩,⟨⟨(R u74 Z1339 74),(R (R Z6992 u34 34) u98 98),(R u74 Z1339 74),(R u74 Z1339 74)⟩,Z2231,(R Z3234 u64 64),Z4663⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u80 80),Z5034,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨(R u96 Z1546 96),(R (R Z7342 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2434 112),Z3616⟩,⟨⟨Z765,Z5256,Z765,Z765⟩,⟨Z1885,Z7608,Z1885,Z1885⟩,(R u118 (R Z2783 u114 114) 118),Z3829⟩,⟨⟨(R Z1169 u21 21),Z5582,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u112 Z2071 112),(R (R Z7740 u34 34) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3026,Z4227⟩,⟨⟨Z1375,(R (R Z7070 u21 21) u85 85),Z1375,Z1375⟩,(R u112 Z2279 112),Z3320,Z4749⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z4860,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1411,(R (R Z7116 u21 21) u85 85),Z1411,Z1411⟩,Z2332,Z3397⟩,⟨⟨(R u67 Z546 67),Z5086,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u96 Z1601 96),(R (R (R (R Z7424 u21 21) u34 34) u85 85) u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z3682⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5334,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1959,(R (R Z7656 u21 21) u85 85),Z1959,Z1959⟩,Z2839,Z3875⟩,⟨⟨(R u96 Z1229 96),Z5777,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2161 u10 10) u34 34),Z7837,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,(R Z3103 u128 128),Z4411⟩⟩,⟨⟨⟨Z269,Z4915,Z269,Z269⟩,⟨(R u96 Z1456 96),Z7143,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2359 48),Z3467⟩,⟨⟨Z633,Z5155,Z633,Z633⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7518,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2651 u50 50) u51 51),Z3719⟩,⟨⟨(R u4 Z999 4),Z5396,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z2003,(R (R Z7677 u21 21) u85 85),Z2003,Z2003⟩,(R u113 Z2930 113),Z3995⟩,⟨⟨Z1284,(R (R Z6922 u34 34) u98 98),Z1284,Z1284⟩,Z2212,Z3157,Z4551⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4972,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R Z1513 u85 85),Z7316,(R Z1513 u85 85),(R Z1513 u85 85)⟩,(R u48 Z2406 48),Z3559⟩,⟨⟨(R u74 Z702 74),Z5196,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u4 Z1828 4),(R (R Z7574 u21 21) u85 85),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u49 Z2698 49),Z3773⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5541,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u48 Z2038 48),Z7710,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z2994 u114 114),Z4179⟩,⟨⟨(R u74 Z1347 74),(R (R Z6999 u34 34) u98 98),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2241,Z3249,Z4691⟩⟩,⟨⟨⟨(R u74 Z498 74),Z5046,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1556 96),(R (R Z7353 u34 34) u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2456 48),Z3642⟩,⟨⟨(R Z774 u80 80),Z5275,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1893,(R (R Z7636 u21 21) u85 85),Z1893,Z1893⟩,Z2796,Z3842⟩,⟨⟨Z1184,Z5680,Z1184,Z1184⟩,⟨Z2083,(R (R Z7746 u34 34) u98 98),Z2083,Z2083⟩,Z3044,Z4239⟩,⟨⟨Z1381,Z7089,Z1381,Z1381⟩,(R u112 Z2286 112),Z3324,Z4764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19482 ok19482)
