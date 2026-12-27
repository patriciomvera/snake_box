import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s13222 : Store4 := (node (node (node (node (node (lf 1351817) (lf 1564849) (lf 3375385) (lf 17247944742)) (node (lf 120409073901723) (lf 14027448521) (lf 3342691) (lf 137448483241998)) (node (lf 130304007577771) (lf 9224371956933029675162) (lf 8855139800492854706200) (lf 10335617050)) (node (lf 3825541145) (lf 139654084542638) (lf 8855337962174994251806) (lf 129755526299716))) (node (node (lf 3020136465) (lf 1646665) (lf 3326245) (lf 74769340989448)) (node (lf 122606218043535) (lf 64327135158341) (lf 3219847) (lf 10334978068)) (node (lf 11745452175) (lf 16980353181) (lf 7379535382582227583000) (lf 134151425392676)) (node (lf 138001394393259) (lf 66528440393833) (lf 9298113868637915480104) (lf 966760))) (node (node (lf 1187857) (lf 119860593524939) (lf 3178821) (lf 90169080578056)) (node (lf 12148121765) (lf 65426915254355) (lf 7822104113566684741648) (lf 1062942977795899412)) (node (lf 1466419) (lf 1827025) (lf 6715326497336932417564) (lf 852006)) (node (lf 8389107741) (lf 114852675792886373586534460) (lf 7822347338732888768584) (lf 8389107741))) (node (node (lf 5838921751) (lf 990906280989769924) (lf 3424597) (lf 107761266884616)) (node (lf 32438747504683) (lf 16711885001) (lf 7379481334988652527632) (lf 93468555034646)) (node (lf 134702859460787) (lf 1941613) (lf 8855337961075482624028) (lf 11409473578)) (node (lf 12819325111) (lf 2105585) (lf 9298239994716249522262) (lf 12819325111)))) (node (node (node (lf 122889) (lf 2105533) (lf 3522841) (lf 13556596769)) (node (lf 119859250970779) (lf 14027432081) (lf 3375473) (lf 107761669537806)) (node (lf 130304812884133) (lf 8389369941) (lf 7600770210677578252312) (lf 882795691481808932)) (node (lf 12416622761) (lf 16175177905) (lf 7822203205952626606120) (lf 137452107776068))) (node (node (lf 147339658756124) (lf 99135754527527676485861384) (lf 3326251) (lf 74773770174472)) (node (lf 270365) (lf 102762974726248130400632852) (lf 3441021) (lf 93461307244564)) (node (lf 3288719401) (lf 8523604047) (lf 8855337958876459368472) (lf 882798990016725030)) (node (lf 138001528610987) (lf 140754200232120) (lf 7896161321232462676012) (lf 16375529588))) (node (node (lf 936845490254913672) (lf 1679437) (lf 3457353) (lf 882780298319020040)) (node (lf 3691372583) (lf 122609976631447) (lf 7379400270195359711248) (lf 137450899259412)) (node (lf 102816619602099) (lf 2105561) (lf 7822176177757792567324) (lf 2048038)) (node (lf 16980091067) (lf 9445872513900345000124) (lf 9150539933640156676168) (lf 16980091067))) (node (node (lf 117659959230615) (lf 14027448463) (lf 3375457) (lf 9127657480)) (node (lf 1342130966965370923) (lf 50033349713947) (lf 8855337954478412857360) (lf 7748542320551616135190)) (node (lf 1098981675520925860) (lf 139104127393965) (lf 7896161312436369653788) (lf 107764085456946)) (node (lf 12819292335) (lf 3482023) (lf 17248141326) (lf 12819292335)))) (node (node (node (lf 319503) (lf 9445588753034933305504) (lf 3326235) (lf 17248911468)) (node (lf 990895282853224602) (lf 1728595) (lf 3178869) (lf 9530310670)) (node (lf 1062952877763674276) (lf 14832853197) (lf 8855193843688383250456) (lf 7453250307880231714852)) (node (lf 1531963) (lf 1675405039931916340) (lf 7822257249148155150376) (lf 134153975529546))) (node (node (lf 3154370575) (lf 118761216090248) (lf 3309875) (lf 82472499068936)) (node (lf 1319069) (lf 121510330785989) (lf 3359103) (lf 115454224154644)) (node (lf 11879702697) (lf 14967070927) (lf 8855364980474223640600) (lf 1098971775351734310)) (node (lf 138001260044443) (lf 139654890217690) (lf 8855337970971087274030) (lf 138001260044443))) (node (node (lf 1243039680132513813) (lf 5436448837) (lf 3293515) (lf 1098953083654029320)) (node (lf 31338833174565) (lf 5973401685) (lf 8855139796094808195088) (lf 851988)) (node (lf 1482805) (lf 66528037642313) (lf 7379481341585722294300) (lf 107763548586026)) (node (lf 12684992669) (lf 17114816703) (lf 7896161339924160348238) (lf 12684992669))) (node (node (lf 84628054252200188107210760) (lf 5436465225) (lf 3490145) (lf 16778330120)) (node (lf 12483657899) (lf 122610245066955) (lf 9298113855443775946768) (lf 7748371185964799000602)) (node (lf 65424633258023) (lf 138554371571884) (lf 9371909845535072895004) (lf 129754318340146)) (node (lf 17114325167) (lf 3244301) (lf 1157522970835828758) (lf 17114325167)))) (node (node (node (lf 40134926016521) (lf 178126521434181) (lf 3195173) (lf 639585916427550728)) (node (lf 86441664369572614550765582) (lf 14363033811) (lf 3252619) (lf 16778379278)) (node (lf 11879702699) (lf 16980353237) (lf 7379517368183718068248) (lf 111061680865316)) (node (lf 103916399648939) (lf 138555110105300) (lf 9298059825442386935848) (lf 129756465823826))) (node (node (lf 113260302041231) (lf 1486246156383649867) (lf 3375425) (lf 7231817306008113594376)) (node (lf 160532187643941) (lf 1098997070630109380) (lf 6198790635077291409424) (lf 801734195516096532)) (node (lf 11879686289) (lf 17114587295) (lf 8855401009271242670104) (lf 945863679390810150)) (node (lf 4094124077) (lf 2072701) (lf 9150485880549023481910) (lf 4094124077))) (node (node (lf 47832447000599) (lf 130305886871749) (lf 3277139) (lf 8707628889501600137224)) (node (lf 57727112224777) (lf 14564384969) (lf 7600815242275805528080) (lf 2048020)) (node (lf 64324987297813) (lf 1621361843598065704) (lf 7822257242551085383708) (lf 115460130095146)) (node (lf 4228341807) (lf 1056881) (lf 9298122900026426048596) (lf 4228341807))) (node (node (lf 50029859676187) (lf 7583965257) (lf 3195235) (lf 82472901722126)) (node (lf 59926403964965) (lf 120410684874907) (lf 6715317487938654404632) (lf 97866870046746)) (node (lf 105015642841239) (lf 2089167) (lf 7600878300367170224158) (lf 1098976173398753330)) (node (lf 1056817) (lf 3457297) (lf 311329) (lf 1056817))))) (node (node (node (node (lf 1613961) (lf 2105535) (lf 3424537) (lf 17248370730)) (node (lf 102265185861787) (lf 14027448465) (lf 3211625) (lf 93468018163726)) (node (lf 103915460059301) (lf 9224362949183415074970) (lf 9297861658262689251352) (lf 10335731738)) (node (lf 12416639157) (lf 13577380161132188794928) (lf 7896161313535881281566) (lf 134153572876356))) (node (node (lf 5167751197) (lf 57729259970569) (lf 3211559) (lf 765686706262409224)) (node (lf 8191210140627843104918) (lf 46734814781461) (lf 3375485) (lf 90162503909396)) (node (lf 12819226767) (lf 6376087639) (lf 7600959361861928157208) (lf 11006820388)) (node (lf 138001394393243) (lf 136905641107641) (lf 8855401018067335692328) (lf 2048104))) (node (node (lf 82209907429036952849072136) (lf 13826097355) (lf 3227973) (lf 7748371176069194350600)) (node (lf 98967590600869) (lf 65427317907539) (lf 7895891089861657165840) (lf 1098971775351734292)) (node (lf 168228903354419) (lf 2105567) (lf 7895918118056491204636) (lf 15838576678)) (node (lf 12685107381) (lf 139105067245805) (lf 8855365006862502707272) (lf 12685107381))) (node (node (lf 118209782210711) (lf 1062970472298815684) (lf 3490133) (lf 882780300735184904)) (node (lf 1342104577880981547) (lf 14564270233) (lf 7600959357463881646096) (lf 111060741341206)) (node (lf 134702322573477) (lf 13429734148749316948012) (lf 9298059818845317169180) (lf 16778608682)) (node (lf 12819325103) (lf 3187075) (lf 9372081014206750490710) (lf 12819325103)))) (node (node (node (lf 188425) (lf 1515697) (lf 3162395) (lf 13557047370)) (node (lf 1286173) (lf 16174948553) (lf 3457393) (lf 7453367389375915655182)) (node (lf 846773498580123812) (lf 6241820701) (lf 7822131139562495524888) (lf 11006165028)) (node (lf 16711622837) (lf 132507057660081) (lf 7379517376979811090472) (lf 115462277578826))) (node (node (lf 25840603766799) (lf 118761216090308) (lf 3162419) (lf 1098953083653881864)) (node (lf 270361) (lf 102762974726248130400518164) (lf 3473789) (lf 107756703236116)) (node (lf 7583703081) (lf 6375989279) (lf 9298059816646293913624) (lf 11408850982)) (node (lf 102816351084699) (lf 140204713140411) (lf 9298122878036193493036) (lf 16779214964))) (node (node (lf 46731190542357) (lf 59928551710789) (lf 3490121) (lf 9127116808)) (node (lf 1324087980348211239) (lf 122060287959250) (lf 7600761199080276983824) (lf 13153894420)) (node (lf 12215287987) (lf 2105553) (lf 7895963154052764991516) (lf 137452510068774)) (node (lf 12685058221) (lf 9445872510601273245884) (lf 9298113886230101524552) (lf 12685058221))) (node (node (lf 963870386419859607) (lf 14966972619) (lf 3408225) (lf 129751499767816)) (node (lf 102816082665643) (lf 12765570287955624935450) (lf 7822347307946563190800) (lf 945838392099880982)) (node (lf 1499191) (lf 138554573168844) (lf 8855392004271011168284) (lf 111062620389426)) (node (lf 12819292319) (lf 3514795) (lf 909805195020738574) (lf 12819292319)))) (node (node (node (lf 319511) (lf 1613893) (lf 3490077) (lf 2105462)) (node (lf 120958896832669) (lf 185823237144659) (lf 3277173) (lf 129751902421006)) (node (lf 1062952877965025444) (lf 16980353243) (lf 7895981166252251250712) (lf 97867541135396)) (node (lf 32439015923739) (lf 1675407238955171892) (lf 7600959370658021179432) (lf 13556957258))) (node (node (lf 43433863667727) (lf 1663051) (lf 3326259) (lf 675614717875765256)) (node (lf 1319057) (lf 134705007206611) (lf 3383707) (lf 6979633172)) (node (lf 11879702673) (lf 17114587355) (lf 7896161310237346398232) (lf 137450362322982)) (node (lf 7010609527555859234970) (lf 139654890217658) (lf 7896161322331974303790) (lf 7010609527555859234970))) (node (node (lf 1237015) (lf 6241755205) (lf 3342667) (lf 7231889363602151653384)) (node (lf 22542605918217) (lf 5973401673) (lf 9297861653864642740240) (lf 15838576660)) (node (lf 29140480991253) (lf 66528037642281) (lf 7895990175650529263644) (lf 7748515309948968140842)) (node (lf 16980091053) (lf 1153061709118423230) (lf 8855392031758801862734) (lf 16980091053))) (node (node (lf 84628054252200188107194376) (lf 7583965263) (lf 3514795) (lf 945830695518486536)) (node (lf 12483674283) (lf 138003676356819) (lf 9298122862643030704144) (lf 765696601867206682)) (node (lf 65424633258007) (lf 2089201) (lf 9298239962830412316700) (lf 134152364916786)) (node (lf 17114325151) (lf 3293453) (lf 909809596758573078) (lf 17114325151)))) (node (node (node (lf 40134926082057) (lf 178126521466949) (lf 3227941) (lf 78074452492296)) (node (lf 87421577519247) (lf 14631469267) (lf 3309943) (lf 7748542316153569624078)) (node (lf 11879702671) (lf 14832803997) (lf 7600878297068635340824) (lf 115459727441956)) (node (lf 103916399648923) (lf 138555110105268) (lf 8855364989270316662824) (lf 134154512400466))) (node (node (lf 113261375783055) (lf 1486246157188956235) (lf 3408193) (lf 84671522357256)) (node (lf 160532187676709) (lf 1098999269653364932) (lf 6420151563962208682000) (lf 882798990016725012)) (node (lf 16174686381) (lf 106390194915959185433296928) (lf 9298122867041077215256) (lf 1098986069003108390)) (node (lf 4094124061) (lf 14020102025498824900700) (lf 7896161326730020814902) (lf 4094124061))) (node (node (lf 3691241495) (lf 130306960629963) (lf 3293523) (lf 97865662087176)) (node (lf 101166882300068) (lf 16711885015) (lf 7822176171160722800656) (lf 134148204068884)) (node (lf 101716973740197) (lf 7315742795) (lf 7600959364060951412764) (lf 11409358890)) (node (lf 4228243487) (lf 2105599) (lf 9371909876321398472788) (lf 4228243487))) (node (node (lf 1270064576834273307) (lf 5436416017) (lf 3228003) (lf 84671925010446)) (node (lf 7315234859) (lf 138003407855771) (lf 7379400274593406222360) (lf 107762474844186)) (node (lf 104465954169010) (lf 2089135) (lf 9297978755151535980574) (lf 111063828348996)) (node (lf 96718788214909369626001440) (lf 3277077) (lf 1318950) (lf 96718788214909369626001440))))) (node (node (node (node (lf 1613989) (lf 1548473) (lf 3473689) (lf 17248436274)) (node (lf 119857371906203) (lf 14027432137) (lf 3244397) (lf 7453250295785603809294)) (node (lf 130303739125925) (lf 9224371956382669815962) (lf 6420178589958019465240) (lf 16778477594)) (node (lf 12416639145) (lf 111225898279994892218925104) (lf 8855392005370522796062) (lf 13154304068))) (node (node (lf 147337511141392) (lf 12101460473106039078920) (lf 3244331) (lf 801715503818244104)) (node (lf 8191210140627843104910) (lf 64327135158293) (lf 3391869) (lf 11006148628)) (node (lf 1450033) (lf 6376054863) (lf 7822320290746845429784) (lf 16778559524)) (node (lf 105015911276715) (lf 140754200461496) (lf 9298122875837170237480) (lf 15838658668))) (node (node (lf 114908697059465) (lf 14631403723) (lf 3293509) (lf 738665113598590984)) (node (lf 3154452519) (lf 65426781003799) (lf 9297843639466133225488) (lf 11945787412)) (node (lf 168229171789875) (lf 1810649) (lf 7379454319987958022172) (lf 16375513126)) (node (lf 12685107373) (lf 139105067180221) (lf 7896161336625625464904) (lf 12685107373))) (node (node (lf 100066162573463) (lf 1695823) (lf 3391835) (lf 111059801817096)) (node (lf 1342130966160048171) (lf 16711884953) (lf 7822320286348798918672) (lf 115458787917846)) (node (lf 134702591025317) (lf 13429788191944845393964) (lf 7896134290838605381660) (lf 945849387216158762)) (node (lf 12819325087) (lf 3252619) (lf 17248092168) (lf 12819325087)))) (node (node (node (lf 319497) (lf 2105529) (lf 3244315) (lf 17248632906)) (node (lf 1946378261) (lf 14027399313) (lf 3482023) (lf 111060204470286)) (node (lf 1062946280693907620) (lf 8389369885) (lf 9297870665461944008728) (lf 137449959637028)) (node (lf 16711622825) (lf 1153054011597390000) (lf 8855256902879259574312) (lf 13556842570))) (node (node (lf 43432789811215) (lf 114362699776136) (lf 3227955) (lf 6051207670890045292552)) (node (lf 270353) (lf 119311307530437) (lf 3506557) (lf 311316)) (node (lf 7583703057) (lf 8523603999) (lf 7822347312344609701912) (lf 909820588183601190)) (node (lf 138001260109995) (lf 139105067032763) (lf 7600959373956556062766) (lf 2048118))) (node (node (lf 1243022086335823893) (lf 5167996997) (lf 3162443) (lf 909801896485896200)) (node (lf 1384489) (lf 122060287959190) (lf 7822122127965194256400) (lf 13556596756)) (node (lf 12483723443) (lf 9445732885817342951584) (lf 9297915703657241051164) (lf 1098993765584617510)) (node (lf 12685058205) (lf 1720445434923302974) (lf 8855401035659521736776) (lf 12685058205))) (node (node (lf 117659959279767) (lf 122609439694991) (lf 3440993) (lf 134149546344456)) (node (lf 102266259734699) (lf 121510733439179) (lf 7896161305839299887120) (lf 738675003834531866)) (node (lf 34638307680295) (lf 138554573168812) (lf 8855401011470265925660) (lf 115460666966066)) (node (lf 17114325175) (lf 3547567) (lf 909805198712061966) (lf 17114325175)))) (node (node (node (lf 1122313) (lf 1459212463857270853) (lf 3359007) (lf 2105594)) (node (lf 1302559) (lf 185823505580115) (lf 3309941) (lf 134149948997646)) (node (lf 1433647) (lf 14832853149) (lf 7379481339386699038744) (lf 107763145932836)) (node (lf 11584834534455804051482) (lf 136905641074869) (lf 7896107275837910876200) (lf 16778870858))) (node (node (lf 113811198828687) (lf 58829979623499) (lf 3359035) (lf 6051225685288554807304)) (node (lf 1351717) (lf 134704470319301) (lf 5756068777307456864272) (lf 134148203528212)) (node (lf 16174686383) (lf 14967070879) (lf 8855392002071987912728) (lf 11945787430)) (node (lf 9224227824150620029082) (lf 138555311210682) (lf 9298239972726016966702) (lf 9224227824150620029082))) (node (node (lf 30238650343447) (lf 7315497029) (lf 3162451) (lf 93467615510536)) (node (lf 57727112241189) (lf 5973385241) (lf 7379409277394614468624) (lf 16375513108)) (node (lf 64324987412517) (lf 62129453998121) (lf 7896026204447548293148) (lf 9002893906963499352106)) (node (lf 16980091037) (lf 1056895) (lf 9298239990318203011150) (lf 16980091037))) (node (node (lf 119307280507017) (lf 5436465169) (lf 3539297) (lf 9529622542)) (node (lf 1417261) (lf 138003676356763) (lf 9298239956233342550032) (lf 10335076378)) (node (lf 65424633159703) (lf 1974479) (lf 7379481342685233922078) (lf 11946344498)) (node (lf 466993) (lf 3326221) (lf 141297311465494) (lf 466993)))) (node (node (node (lf 13490069641) (lf 14295867589) (lf 3260709) (lf 639585920856735752)) (node (lf 122606218076303) (lf 14631485651) (lf 3449251) (lf 765694402843820052)) (node (lf 105015105904783) (lf 16980353229) (lf 9297978751853001097240) (lf 11006705700)) (node (lf 138001394393267) (lf 138554908508340) (lf 9298086847040151207976) (lf 14093828178))) (node (node (lf 927837191354318991) (lf 1486246157188972619) (lf 3522881) (lf 693629116385280008)) (node (lf 99517413531813) (lf 1098999269854716100) (lf 7379382255796850196496) (lf 11408850964)) (node (lf 16174686377) (lf 1827037) (lf 9371909843336049639448) (lf 13556596774)) (node (lf 8389107771) (lf 14020102025498824900668) (lf 9150666024534118629430) (lf 8389107771))) (node (node (lf 5838725143) (lf 130306155323589) (lf 3342675) (lf 801715507442368520)) (node (lf 101166882300040) (lf 16711885013) (lf 7895963147455695224848) (lf 90170020102166)) (node (lf 134702591025331) (lf 7315742763) (lf 7822320292945868685340) (lf 129753781469226)) (node (lf 8523341871) (lf 2105597) (lf 8855419056655101018196) (lf 8523341871))) (node (node (lf 1270064576834289691) (lf 7583965201) (lf 3260771) (lf 90169483231246)) (node (lf 7315234853) (lf 138003407790235) (lf 7822122132363240767512) (lf 111061009776666)) (node (lf 104465954168982) (lf 1695919) (lf 7600959365160463040542) (lf 115461874925636)) (node (lf 1564861) (lf 3293461) (lf 1056806) (lf 1564861))))) (node (node (node (node (lf 13154680968) (lf 1548465) (lf 3490073) (lf 141299190513714)) (node (lf 119859250954395) (lf 16174948557) (lf 3285391) (lf 97866064740366)) (node (lf 130304007577765) (lf 6241869901) (lf 7379409281792660979736) (lf 765702099425345572)) (node (lf 16711622839) (lf 16175177937) (lf 9298122870339612098590) (lf 16778821700))) (node (node (lf 147339658756112) (lf 12101532535098593320968) (lf 3309867) (lf 9126969352)) (node (lf 270367) (lf 64327135043605) (lf 3416479) (lf 90166933094420)) (node (lf 3288719405) (lf 6376054815) (lf 7896107267041817853976) (lf 801734195516096550)) (node (lf 138001528610995) (lf 1153058410180837560) (lf 9298239969427482083368) (lf 16779149420))) (node (node (lf 936845490254913678) (lf 14631420107) (lf 3342661) (lf 801715503818391560)) (node (lf 3691323431) (lf 119311441748119) (lf 6198808649475800924176) (lf 97863514603540)) (node (lf 168229171806259) (lf 1777873) (lf 7600815248872875294748) (lf 966694)) (node (lf 12685107357) (lf 9445872513900345131196) (lf 8855392028460266979400) (lf 12685107357))) (node (node (lf 117658348617879) (lf 14027448523) (lf 3318163) (lf 115457848393736)) (node (lf 1342130966965354539) (lf 1794139) (lf 7896107262643771342864) (lf 16778444822)) (node (lf 846777897163571364) (lf 132507057627309) (lf 8855364982673246896156) (lf 9002956957358282653738)) (node (lf 17114325179) (lf 3350935) (lf 10805690382) (lf 17114325179)))) (node (node (node (lf 188431) (lf 2105521) (lf 3293467) (lf 2105448)) (node (lf 85837127663781805736280084) (lf 16174948497) (lf 3506545) (lf 115458251046926)) (node (lf 1062952877965025450) (lf 14832853205) (lf 9371657641756916432920) (lf 93469494558756)) (node (lf 16711622809) (lf 2007157) (lf 9150404808059149271080) (lf 129755928952906))) (node (node (lf 43433863553039) (lf 118760746287240) (lf 3277107) (lf 675614713446580232)) (node (lf 1319071) (lf 134704738771155) (lf 3539325) (lf 111055640772628)) (node (lf 11879702701) (lf 14967070935) (lf 7896134288639582126104) (lf 1062942977795899430)) (node (lf 138001260109979) (lf 140204578660539) (lf 7822320302841473335342) (lf 138001260109979))) (node (node (lf 1243039680132481045) (lf 7315497035) (lf 3244363) (lf 1062924286098194440)) (node (lf 26940786663461) (lf 1777753) (lf 7895909104260166680592) (lf 14093533204)) (node (lf 12483739827) (lf 2900074) (lf 7895981168451274506268) (lf 97867943788586)) (node (lf 16980091061) (lf 17114816735) (lf 9298239987019668127816) (lf 16980091061))) (node (node (lf 1253401) (lf 13893197967) (lf 3473761) (lf 9127772168)) (node (lf 11678351531) (lf 138003542139091) (lf 8855391997673941401616) (lf 90170288537626)) (node (lf 30239992635415) (lf 131957301805228) (lf 9298122869240100470812) (lf 11946229810)) (node (lf 12819226783) (lf 3178765) (lf 141297310810134) (lf 12819226783)))) (node (node (node (lf 22541666230281) (lf 178125984563269) (lf 3178789) (lf 6051171642093026263048)) (node (lf 17044242358287) (lf 185823505596499) (lf 3342709) (lf 9530425358)) (node (lf 97318524510351) (lf 14832804045) (lf 7600842268271616311320) (lf 882795693897973796)) (node (lf 11584834534455803985946) (lf 139104664330421) (lf 8855337967672552390696) (lf 14093713490))) (node (node (lf 95668115996815) (lf 1486237360290627659) (lf 3350935) (lf 693629111956094984)) (node (lf 160531650773029) (lf 990910679573217476) (lf 5829855753602429288464) (lf 16777527316)) (node (lf 11879686313) (lf 14967038159) (lf 9298113859841822457880) (lf 13153894438)) (node (lf 9224227824150619963546) (lf 139654822838458) (lf 8855337975369133785142) (lf 9224227824150619963546))) (node (node (lf 47830836387863) (lf 130306155323595) (lf 3227987) (lf 7453250292487068925960)) (node (lf 57727112241161) (lf 14564384981) (lf 7379454313390888255504) (lf 966676)) (node (lf 64324987412501) (lf 66527500509225) (lf 7379535384781250838556) (lf 111062083518506)) (node (lf 1564735) (lf 1056893) (lf 8855401042256591503444) (lf 1564735))) (node (node (lf 1269787) (lf 5436448841) (lf 3162467) (lf 909805195020632078)) (node (lf 3020251173) (lf 138003407855819) (lf 5829873772398985314328) (lf 93468823470106)) (node (lf 101717107957911) (lf 1974447) (lf 7379517371482252951582) (lf 16778674226)) (node (lf 1056825) (lf 3440913) (lf 141299189956646) (lf 1056825)))) (node (node (node (lf 900812294652559497) (lf 116561924391109) (lf 3309861) (lf 738665108095533064)) (node (lf 105014031999119) (lf 1744981) (lf 3187075) (lf 10066509844)) (node (lf 12819226795) (lf 14832738461) (lf 9371765728147973521432) (lf 129753378816036)) (node (lf 103916399583387) (lf 1684412239320891446) (lf 7896161319033439420456) (lf 16778936402))) (node (node (lf 113261375897743) (lf 120410416455883) (lf 3547567) (lf 7231862342004387381256)) (node (lf 12148088997) (lf 1761367) (lf 7600743184681767469072) (lf 945849385739436052)) (node (lf 16174686353) (lf 1827033) (lf 9298239960631389061144) (lf 14093533222)) (node (lf 8389107757) (lf 14020102025498287898684) (lf 8855337977568157040698) (lf 8389107757))) (node (node (lf 47832447049751) (lf 130306960629957) (lf 3375445) (lf 9002812823478508863496)) (node (lf 1400875) (lf 14564368537) (lf 9297915697060171284496) (lf 10066640918)) (node (lf 103915996995749) (lf 7181262891) (lf 7896107269240841109532) (lf 134151828045866)) (node (lf 8523341855) (lf 2105593) (lf 9298239993616737894484) (lf 8523341855))) (node (node (lf 120409073885339) (lf 14027448525) (lf 3309923) (lf 9529769998)) (node (lf 97318390292645) (lf 8191345281055680184474) (lf 7895909108658213191704) (lf 115459056353306)) (node (lf 3825655833) (lf 17114456239) (lf 7822320294045380313118) (lf 13154189380)) (node (lf 1564857) (lf 3326229) (lf 2105382) (lf 1564857))))))
set_option maxRecDepth 524288 in
private def p13222 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa520efc1df079907ee19681df03f51506153842480ab150c02a84fe89f3150402b84f886cb0d6c1b247ed836203c23f5c1bd03f51f2e07c80b70f9a0d7423b47c78f9a02e23e1c42f02851ede151848a8f630d5405b40e9847a03a23d7c3cb08ed1b060ac80b88d6b03dc28b46118c22085a1f4c4a5045d0cee3e5814284f306c407941b381ee06ca0c3c187075107d6056833b04f20fa4201804303ea01ca0f7c1ef0149185617d829a8c1f00fc01c860d82660122303c3f508a510ee252843a8943092c2504605853e0b9c14d460181f61eca2ffc2fb053917de1bd83b68beb072c097821086b30e841ac4397872e0ed22f8c00d0cb517be0b880ca8bd305c40a145bd85421ad22dcc00d0ccd16de006863a8b1f17a41e6458d82c6052a2c5c0090c951416045802889670ad414d44a7888a086a1f2c3e508351276173834f088a1272250c23b093f0b9c24ec29b053e086a179c2ef05e60d32110c221043d126622782948923000c2484493802219f2248c00d0c81123607c80ba890f088c31d448587420e42241c19d0299120612582e90f810c860ab814283ab0c840ea809288ff06440734475879610aa239c2c50db911be125846d8546086a235c0d9016d119e0738465817611860c884368897116c20f443f82a61f3c0a1443d85420a4a1b2c7b50f720d9407d80e686cb06443da83dd069e11443e182e7076a0ee407d824f06c910e60d7814c886f05440a6429785d20a5a1fcc38308920cea047c0a9011d00ae282802a85ab0b541fc43bf87ae0efa0c4c1890b790f361ea83cc877b0f5c1de4073815601ca038c0ab00e10f061eb83c087770f5c1dd438387b20e0a219c4730895105e21b8432882310dc20843ff886e0ffa1fac43707e9103e233840e87fb119c1fe43f388ce0fca1fdc49d08c10fc6253846487c3121c24943df890e0fea1eec49909090f6e24c83f087a7128424143cb893e12421a7c47f069d0cee237833a84f311b419d422f88d60cea021c0ad0085043e13c822e81630714087404981660122023c0b3008d02460588090814702bc05143c986be08ea1e3c3dd07950ea61ef83a8874f0f7c1d343a587be0e92052c0af01490e7e1ed83d286a30f741e4434b87ba0f1a1a4c1d10be907ee0fd833b08ea10f21a1c43903f508de0fd843f0879083604d80388413039406280b68407092c3e341b381b602da0b7c16f048d05d61d0839e81b70d3c302841680db01b430a83db07ba0ecc0d880da82df020401f406d8c2a0f6c1ee83b300da06bc06dc2370bfd01b61ed83dd07620ecc1a48343041a0824101817b0366020417d834b01b60b2c307835100da05d42f7816f02e617da1abc09b00d90d4e04d808886a30f841ef835106ae16dc1a985b882eb05bc0b881750be10d461f083df0b1a163c1a8858a88d3026c01f446389020d3a1a5c34b069208c61158003046108e61af823887f302a4025818100e50e160e88092845f0f640958355070908b61168347045d024e0588092821f03ac08743bf83820efa04cc33b07f2026220ac15502b21b12209c1510735023e18681c10782023c25684730825100e24e840287ef100c24e83f687d70fac231440788e6101a1fcc41508d10fa61f483f8882b12cc20a4409881211820b7c60702de1802212c21b0c1a02e21f2c3e50849122e220821a88ef11dc1a74239869e1ebc11c444987d2122a107c48d0891036e107820d01b6000406e44a5894e1292309c61104350f8e1a783e308ed085610a8611888e108405d460d883e111623384448813127425443ed87da1022220c34f0882181624f84768c0706bc0a745ad835e020a2bec09b0109145e0ac80ba8a0b00bc0168504821f04bc087438d87c20e32015c5090056145a21dc43b03f515d62be802f005a15d22bec57d005616b22f4c5e903f511d61f684748beb02c418f809088e30fac238833a8bd310e4258c4b30961179603e8457081b126420640bd826e072c05e810a8b7b072c09b821088f30d7c1ad86c0889f1fa422b4435896610d2214c1ad01e50f9e23c834e847b0f9c2144237846e0f741ed83b3035a06441d882e707c2003400885e90bca180c11e87b1022a0e04132826f0f6e183211ec60307c20f74107820906ba18441b68001021508de10183e107ba0f6c104823707020ecc0d981210be908de1ee83db076208dc13785f4846f0b9c132860507c20f741ed83b30322184c30687d3085a0f942278237047a09241ad836b0c210d5e1f083df06aa0d5c2de47e98932113a210c3e708410f8e1f1841701751f9e22b82948fcb0a843f1c29508ab086c3df84548fc3023403d47db828a1f6c14a445b88ce116a23ec34f052a11f422cc48708b11f7e12c836a8fbb0a5c0a387db88b6119c21847d981aa02e23ebc1710f8b0d3c3e281468fab023402845f5802217a20b7c16f0be91f4e0b881468fa311f41a747cf817610ac3e6c49f082d1f263e487cb8f8a0d3a3e4c15502890fbe24f83ee8f8f0d6c3e047af8f5e113a23dc35b069e11ec1f2844f0f851f1623e842f890e10ba3d9c7b301cd1f0e127823a8f6f1edc11e445188ce11423e0c23b0f6f1edc22747bf893e11023dec0fd049e1eee0468028884b109407347b1869e1ec407447b9893210923dbc3e50f6b11ec1a747b3869e1ec621287af893211ea211c4a10845) (ReplayFast.packedGroup 6 0xe403642f380720bca0c4c03903110d3601c834c842300e4108405580aa15521e4c0fd08d50df612683c881671ad407b83e4815f055442340398bce02cc057803706fa00e22f3c5fb0bcd1f0e0a987c2843b087414d474d86be03922fdc0110bf5130600d84c083d707940f5434b86960f1c177831905351cee1d487f905ba0a621d5c06901450e7e1d5839e87e31e543cf82e90e090bae11783f105d504ce0998380844f089c0874739850e098235fc139021507860f0817c8d63073440442b385660a6a1a8c18306a10cce15287ff0fa902460c18815012210a208fc3c310560ecc199830f05fd02c608480b080c3047c03042bd857a0a6a355c851010516f62de87390e760a9435545bd8d7e16f435846bf854e0a8c3a644a18622090a0f5c1eb029d03b60d580ec885b0e741cc82e103160ea21fcc83d04890e8e126823a85170a2c1b5437f87460b94034806703d605ea1b1c2a10d7d0c7e1bf8818852f20b418f826282e709bc41c411987b20fe203ec35b0941018608c821080b7003c02d405d87860ec202dc05d02e6219c419805a80bb05cc433836300b60644417405b85d2016c03e840d085a115c0a38061052d016e02e805a9143003433248938d4a0004313417380261d1c007867f112620bc1378191048e0b9c0b9489f8e16002c000864a87bf0f7c3ea489d820a03c2410c2a1104120ce0c9886490430554410845d88ba111c419489b820a0f0c1b6489985ce20721efc3df07fa1074411c4311045225e1dc80f506e122561af873c91271cac3a3819302e6003c17382e90cfe20d439e48918786223e1ba836a911b03d4445c3c306e1065e21a81969113004434c488786ba1e9a103c26f08a905ce0b98206910b1e541af87629107004c34f437f86fe09e2440c3c306d521fe40e8235043500a6126802890870f0c4214879854e1212421c39d0736210c43c44558546090c123824905ce115243ec3c30739115622a881c90f7054c410846290f30b7415b404f809e02e243bc2a310652086210841710411f0e3e187dc90eb1ee407a83dc863b0c74131487383161fe2438c0110ce919ee008867a8cf31b7c008867890df0044343442b82ae1c821e5c42b079612123e2c0110d1903a60c987c508c60324074421784aa03f410b486d82b20a9c3d8c24d0f6121ae15387d48d7f0a9c35f4869849a086a41dc2fd04890dfe1bf82fd1075126e22d849a90cf004c39e45e58bca0a52419c21b10660a52432c0130e55218e040803e90c30a9414a485b90b61ef2303c24f0f7a181c11d4845908a118a42cc42f10b11f261af87c881b70d7406d485f84aa1ec63d887d490bb00a442dc3f3083d216618a882e90af095407e8028874f03541d3485581f61eea300c35d0c01214e12a848a90a30744078416f905e0484137816e8d870a8c36143ed87da12ba397c0fd0e5d1b0e15086c281cf0d74073484588421f7240cc2fd048d1f760a980b8891b108442240db81b6054c24643dd8326039a1b1c0130cfd085e1a787b508ee11141ee87cd06c6085a02dc05b0fb91b0615181530849013e40c804e8897112c360484f86b6118a426c4210d8120560d680f08f63205410d43638f620d8a425c2a105461b52253c249094d2126090842889330d7c23b44958492122a1c8c49507210af616b82bc83f70ba424c41e9814e07ea048c1e900d901fe03f809086a307841084091838e02420e4c3ad03920d423e4c1930f91211e05c87c38f86107223ac4750725211620b882288df0d6c220846e90870c3c18b82449083003430d483f858e0a623f9c2f70fe620f619b824689030d6c24042bb8356053215cc2bb068a0ae224cc499047520ee0d883b68fdf1fbc1c848398486091c12482e70fc520de23e848b10670b9c41941fb87aa07ea1fcc0ad07f11fee02487fa811f0f5c047412d84fa04b2044c1ab01110efe18683be90270744405439585ba0e521c2c1e710250cf618d8384860b06644134303860a0cf41814227891e10cc11343c1861a0f0241ac26f048d04b6096838287f304b413e83f89067092412241df865a077a097c12f0225066e0cd814c874f03dc05b4025815202b4012439583160e541d3404982720122418c259048920be09080f2905b091413f824690570f0c1da482982c60e72413c11d022e0842412c14d0306053a411c153104302ec0a280f5103f0644078433784fe17d414e8337053520761518294903703dc3ea80bb10330f7c20e47cf87860dec1d943f781fa02da18ac1910289081e16287dc830b1f3c0a2413181360d4c088c083062a024a086c10d040e0442021c3f7008503760c2813101b9162e008858a821304240838210902f09bc121481587fe111a052c1f306720292409c333075e0e7a408c1f103ce03ca3fec1e90ff9203e0828370901b06c41da480b863e024a404c31b0125201e14a87ef090920161118216882310442294103820603c2401c2f70539200607981c501dd1ffe14a83ff08b91ff60f080f2866f0b5c19b834c8103079419a808101451fee024813301dd1fe616d83a88fef03cc07781c50272044a3fac25904850b8e16c82e300d11fce17b82448beb0c4418b829a80db01b42fa42f380da0bca0c4c06d03110d36036834c842301b41084101820203ba24ac44509291fc61c982950fdf116c24a43cd8896)) (q (ReplayFast.packedGroup 6 0x7c02f817d01ae0ef409e81bd0ab1035e28180d70ac505f625184ab086a11240be812d021e13220bec5010376035e1e080d680bf151c2a284c70a92152c2a6832504e202b405f405390260a640a080a703960d8417f80770c0609e40f681890422098435f812502fa084c00f805303ae01fc056808f0a8e15142a4854b00be1532047c1dd011e070419584a3095610d42248195025a012c28841958b2216240ec819483bb16842d2859d0b4e0c2c08c407f898e12e426d84df009601fa0ebc0d303ae02ac0ef81e907b205fc26584c909a61334267832503b905fe02584ed09d613c4272832502fd07a6268804b09dd077e0c0801700e210042028435041e112409681bb04f608920ddc5bf0b6206ec2b041d7837e02a60548497003214ac29385290a460c2408cc325023106fe26184b5097e12f409384c4815306fc29c853f0a0214d4298852907ae0c241df8325094a02a20dfc27d070612242478435086608a4290851509f606ee0ec81bb032906a643e802103960f0c1cc818b037d04de1bc810790fa0f0c1cc818b00420dac43983a9068a0cfc02e842d03ae063c0d48107026e04e400f829905fe1f7c00341dd84e204fa0ebc05d07860ecc43e802103960e640c582fd035e06fe0df81288353008443e81cb07860e640c58211076606a4060810a81a7163c06986a2827f0b4405f413d86120eea05fc3d7061202fa094c345068e098202cc059050a0a2a05fc22f094a0eea054c0ad05a6142a053c1f100d9017e1eb830907760c9413883e880b30b84115402190fa0f0c1cc818b00420ea2015c02b097e12dc01984ba80ab015427c805f00b213da03fc309055610241dd402187860e6417082e5067e222c314805d06220ecc010829106da21f403f8829035e069c17f815d04b204f409f848480ff0f0c1cc82db05c20b94167888b0c520174188887d0766070c010836d050e062c1b0838f071a06fc13080a905fa08fc029808107120ddc1a882110252075c02a865f02ce02fc03f80a6837f00140b340a985b6222c18883c306da0a1c130823f07120ddc108837f03ca00fc33c407f83be02a2010c3c3004218a41d9402190fa070c1e1839906da062c01081a707d5008643e83c30732070c010818b00fe059a094c12900be0164284850709ee049c286412989f204a419380570a1e146428d851d07aa05fe1388274825315e42bb857b024f0c9413883d704e901fe15f8001053216e439f402187860e6443e818b07520f0c1b6887d0042070c1b983b2804321f41e1839906da117c1e1839905b60b8417282cf11160c441b6887d03160d841c78629076601fc010821106ea0d4431981e5025217642ed85a90b66171429985690ba216ec2c181c1024e0c340bf412983be04a4054856f0ae2157c27f854f0aa615942aa8543037e049c0bfc27102fe07a2054c0a90096149c29e853b0a5e0f541dd832909590086092813d026a04fc21d81df00420cb42d5402187ae0eec25484af07f60aa401084ff0a9e152c2a980ab037e060411b81dd0ae1008602585130042130a21dc5d90c3e176c2d4859f0b6614cc2b483d7037e06040ee843b077d117e0c5805d1056079c0e183eb87120842196c56f004213ca0efc30b061215ba094c1df0551029e2d980a70bb2160c2ed859f0a6616a409481bf065a060426041df88be0fac25884ad0776161c0ef85e28c530f0c28fc37306d9035e00d80d70cc60354324447588ea05120b0c453047a11343e6835d01f2119a0aec15d02c208421cbc2fb0c2a10e40d78396879b0bdc12041c7838e225c1e6851688e306ac2384049824203bc024803a81a7034c06c86b28a1f147c02f850e8c4b0364312450b84f608ba053c0a70156142a30fc0ad015213322f4c0d70c82088c38e40d78c7e1c5c06b87088b1f18a434f861e89830f542c7418f85ca063c1d4435786ae0eaa250c4970982139224bc019002e1492242c01f000d0d8e1b1862b0ecd0e360e6880a851f0a3c09f838c872b056424280d5109a125a19ac7d507260cc61ff8496862b0b741ca818702950c0e1988335007d07be3d78484838f0a940ac87f080eb01440458315010d01a6163807500d1024e2be8353038e024a01ac33503de0c041818035094107be19a81ee86a3070c1a8427f866209fc1a643cb82ae0f2c2f44487835a11c60a68471029d0fe617c83f888e3060c07980f10ffa01b21e0c4870e010e461c8821a8673185417d87ed03620cf404342d98e3605543cd40918c06024415d41f983e60ce20fbc00d0ce107d616c834c80e707d40fb81f90087010c039410d825e09e4086432b83820f02194c32904e211c213ac0a9061a0fa41df4133827e04ca114c355045100b60538275005a0cac04c43398672028a024c28900910e7e0f3839e8d4f1a9c07b80fd0eb91a9e38f80fb0e1d18ce0e181e3042118be17e880c8c5b18cc31680d50c5d1a8e35180d70d4d1a7e06a86208cbf1a7c362805b0d410d8e1b18753054a1aea315c6c30ea91896312815302b21de2312c6db02aa1b1a2fdc09b00cd179e07b80ba833f067c35542d785ae197c0ac862485af05540a9862a85970b5c165406180221a0a01cc03900c10fe601c83f8812300e404840b1807202c21a8c03906a111ae01c87f2860b00e41824109807204221f2c039104d0cde01c833680db) (q (ReplayFast.packedGroup 6 0x2dc3e68477037a000c335835d0ca9079633481e380061dfa0efc4550da2035405b87cd08ee1b4c1ae86bc821701840dd80d500221f2c349408f8392023c053810b03ca07a2085c4870522084c0f181e7104220bc137819108aa077a053c48700221a4434380d50cea029c34b408f8392023c08581bd03cb09bc3fa41bd8ea21dfc40b80f7074e092420f83f30f761b2a085c26f03ca20e2047c1c9037a1fd412c883106ea223c1b783ad078a0f0c085820b02d20534047886e837b070c0088691037a108422e82a30ce907b620f882283d3121c0e482910ed21dfc06a86cb03c61f7420f83fd0faa0a7c15280170f05079e3b786c50fb20a8c210845c83cb0a7c00b884a83c70544421803283bf1b5c36a87d3002e105c14f845c83bb003432a408f80221a4434b808f0d29076e008869283b30e141c041d7801a19820eac0111081072623581c90022205c34741c988d607243b682490f2e121c3ac80f7074e107c1f987bb0d9d072623581c90f360b6400686670f2e035405c841f0d9e0ff43ea82a700061df20e4c46b03aa075c3cb824303920954448879883af09243cb81c903ab1df40e9c00d0006199a0e4c0d503921b3a0e7c0110d1d07260a987dd084a107c14f83f3002e1eec07e87988387004434441c185ee0a6c2fa8319079a0de41d841bf86ba214a0dec0d5002202dc07b86828377004434841b9824203ba0d4c0f708cd065e382818b83161bd2010c1b90041062e0c587010dde121c37c819701aa1f0c350419782e21c0a08bc35f01ee093408b418b8dde1bf40c586f4832b0d7c0bd418b8e021bdc0c4c35f030f03540d9406d820e01b40a6418186be1bda0bfc00d000618ea0bec24d091505ee126849d0f81058607c824b02c2045c302823a82eb0a7c00b406d80da03ca083c305034a041a0b3c2ef05650526122882d0639013e0a9804e827f0cbc0fa413d8006199209cc243048a099c03c40a383d6028a040c081048d04de382877703261d8a096c0d5014d010e19e804282570ad400b412785620bbc14d4125869a0bcc164829c80fb114c03e411f829e070c0a540fb81f60f7203cc2f100f1047612d82570699046631282d6822f086c309844302a21ee423f814c8143205c41a826f062211a401f80a1060101b608b811d00da18cc078401d803a1fea087c2a10fde10f2083c199020304041084103887a126c0ba40d78696073c24140d3835e10e441d82fd071a021a066c29b029a1ac404340bf80de019205ec2a305d21f8a03ec44700f902c60e98369025d02be1278854815b05dc0a540ab80261b72054c35d08c5029e0b887c28133112c430408f82e20354057407f83ca00da03cc2ed069901ce14f801706c501c61cd839d05ba061a035c38706d5017e08f801680b70a941e5405783c602c202ac1990205014e188827e80970c4c0e4404786be1d2a021c1d506e100ce00d8773082a1c4a016c26f103100ae36f8747058a1cfa010c1970685006e00d815302aa1b5200dc42b0d490066179829c802f21f4010801702760f0c1cc818b0396084400c83c307a20eca00cc1a70182059a00bc3c306d621f401081cb0732062c1b0838f0752063c439842d068e0cfc1678107014e04dc01581a9100620641a4802d002e017c0c488110179005e1a480cd003e005c00c80ab0036010c0198053008e0c9413880bf009613d2023c567008e1752025c0ab064a02fc2b985b50616012c017807280a715b42f0804785aa0fb41df403389de15ac2ef85d70ba609ec1eb80328087006c0c08355021e19cc31e865d091e016c2038070803306fc13d801909fa14d429b85330a5a0f64019c32504e9006613d80ad003214fc29c80550a61006600c827b06aa089a00bc349002e06fc292852b0a4e14a429180ad00d500b609c8047042207cc01f401781560d24029801703e607e4052817b06ad005e00b85c709ca17142e085cb0b5e15fc1ec830d0059005e185804b002e13a42e685cf0b8616c42c083d7005b076c02b802c802f0f6400b84e109c6135413981db0066139c055832500ae026200bc12b0302005c2ba827d0085014e26485610ab6157c2b1806b0ab900ae09b887d07860e640c58021020e029c1d482cf067e10b4439818f06d6072c1b0838f053220a4409805303ce0ebc0a481af035a06241d586bf003e017c069802b011e13ec26485610ab6157c2b1855d015601ae13e8055864a04fa015c06b0056006c03c80550c5901e600d804b00fe0d5403c85d70c8a11cc321407f811a18f203cc35501aa17742c280790c6d00ae01e81bf0056006430c861d01aa185a029c3c306d6008443e881310520e644398299028204dc0c58107014e0ea4167833f068e0d14216818f0492072c07a815106c20e3c1da80530fbe03cc17e810b017a1afc092801f00fe017c06980a90bd2023442e80ba8153023c27d84c90ac2156c2af85630aba15442ab80ab03020f6413e8325061207643f5408f81520f5c195808f02fe12f2054c52b0096172a047c4a90956100c224812d0a52171c00b82d480bf017c04784d70b3216542cb8593061a0462047c08f03ba09ec1eb832b04ea12ac224812d0b460c942cd408f89ba136409384de80ff007c06b80a9011e135c1e0807e8153034c09e804b037e02a41e082a30c221bc209ec4a10c7218d41e0821481af) (ReplayFast.packedGroup 6 0x21b43d2829f002e1ea2026c0b9004900a601280d50fba107c1fe84190846054c009802100fa00b4014818b01721b9404d8759036209e404181150116032c026816b017d00a606a87dd083e0ff41f98153001a199c001877d011a0184014402580260092027c2fb01261852012c02500d6013c0a7807d0ede00b43a783390242062c07780f501aa02dc20f83f30d8a1eec006824d0cb6000c3b4404f80de0624027806f890e023c016818b0d7a1d6c06a800d0caa01bc42d83f680df1d74001875110da1d7c0c183c3053e0c5420987b080d70094035802103121e5a035c0210eda121c3ac404f801a19a408b81e2804b008403e802d013a1dac2438757004a062c04781cd0dd100960168793001a009406a802d0dc619941d380f70832107c20e83d307e6103c1f086cd0f76092402782c700d61e440ac839510f20d6414f82210ef501ae1248167024a01ac3c78255039101ae1e1806a809f0a7414c82e7053e1f84230881a804b0084016878a8043013c06a807d004a01cc0378021001a000c313404f8042000c0534025809e024401281dc809f04f4010402580060086010807d004a01cc02780d50d9601be0a987dd10b21072027c77f004301cc012802100de01f40278141005a093405e86d3024209e4077818b01ea0ba40d381750fc501be039802500421b44027c2a3016207b4222845b10fd0086016877b00e60094016860b0c121b3406f815305460f7c0104025804a02443a88073004a013c04880d5049a1b0435e404f81221d6a012c013013a01cc016875701ee0e9c20f841b083a0fcc3dc842f004a03240c9877b00fa00b40c5845b01aa01cc36682a3009e05b4149806f01a617ca064c1470192038a04ec02d0f1901ce0098073090e06f403e8073090e00b43b4876b049a048413c818b09020ba43b887e503461dca039c02d00e602743b5814f86be06a204ec74f00e701cc04886bd00fa00b4370875b03ea073406a809903161d7c04e847b0eb902761488017029e0a7c20687e680e704f4039802d0ea202443bd407380e600b404e874f0ed60d7c151876f02c21dd41ca848b08c61dcc124888d03bd027604e809103e507d617382e9031606bc1a941f3813a0a8c03e802d0f261e3437183950f2206fc0e6878f0316005c1e1881b062a104a04ec2a3005a1d5c3b0875b072a11bc3af81830eba0c541e1839b02a20272039c07303e21d441af81870efd06a60c3876e813b09343ad809d01aa109204ec09d0eb602f61ad821680e707c403986c703121ae2039c07d005a01cc0c581cd017a1a72039c24d05220ba40d487e300e611e43e041f1805a1b320f4c0f7049a184a049c57d0636024a04ec29f0542060a042c2f5013a02120f3c317056d02e60a9835f017102f607b81af049a06a405e82e707e6141404341cd835e10e404d8131039a16b205ec427083e02f20f2c1530f61077e210823d0411045e08b86050351050e0a9843f028603d421880f107fa103c0c887d50c0a1f8209ec02d001a04f20e4c0030ef506ee006862683530d7c1d1844d08a61f3411e81a88347005c068c29f018d033e12687e4818f09343f140c5801a195a03ec1c900fa00b400880910d1902e623180b9067502c60a98845018e0cea048c0f706be118c0d9823d018a1d3203ec0cf00221a24016807d0316024434183390d1d0246048802d00fa02c40c540b98842031c05c40b18d0609343f680f50161033e0088091005a01f40c585eb0bda1a1434583390d3619dc010c153054605b420f84310fba02ec06880cf004105b6222845b0436086414981a3052900860a1814502da00820d1c323060e0b4c13b82ea83071d7c00b875c812321bc0d18011005a01f40c5843902a206ec06a80b90f9a126404841618ee20d943a740d783621f3c13c408f85f60e5c21c8603035e0ed40c18169078a035a03ec00d0022186c00180110d120584008808f03461a1c33a869102a61f64210807d0d2621b43d881750d29058600886890282068c008808f02c2077c341416182c219d43488695054e0e5434b416186be05843498017053e045a0efc4870d0d073e1d98313078d068e01687c482ff0034329408f8392023a0a7c07700be06440d687e10d79023e04781c2817b0d7c0d4408f805a0044346868f0cea093405e40618faa03f414f82a3054e1e6400b879a805b11ac01680610e3500b6047802d029d023e235808f00c21bfa0a7c061029e0bf440c883b066e073a0a7c08f0cf5034e15f85fa80c3053c03080d310760bf400986dd06a615f40d1880a829f018424940d3829e1bbc030c061005a034c0a7817e81a7034c0168060834f00cc425861281a701840a781df029e1bec0d380d283bf1a8438083a7083e111440b824908da1bea030c0610393000c0ea41bd800617c2048c68701221a0a069c6f9090e1bda030c1c301a606f441d8061049203dc00880b18cea0a8c0a9861280c306f40588060837b053c33d41a78dee042c35040b1816220ea069c14f0cf6034c43740b184f21fb4058862e809309bc0248816829f0a440a7808f034e1c540478490834f023c38d808f034309bc22a86a4829f023c249413b834e053a085c2a3091a1172053c00d0cd1023e047810b014e20bc090826f106a06841c280ef022604ec1c0410b811e0724353810b001a09bc0ef81e501aa)))) (q (q (ReplayFast.packedGroup 6 0x5641d0880703de0e4417382350492091439e41398e6a1bd439b87410e8e1d143568157027104d640b826f106a04840dc83af070200ec1b3828e82670a7c15080fe8227000c2c54107853e03fe3a280170e9103e60a986ac81df11ac3a4408981121d22073c87b0d5903162c5867e801f003c36f408988d61cfa022c6ad008a1d12041c09d020d01ce039846301ee077a01fc26f007d01ce02a80bd0e26020c38d8055011201ca060c2a102e502260d080ca80e7015438c80730e420304065824d01120d9438f8017053e07ec0e686ee81830154392408380aa02f4041805502f61c6205ec06b00c101fe091807e81371c54035c06b0006006c0fb406180c2006c3c3406b80060034035408980aa02aa035c0550c81018602a871480b3041400280f101de226c421813502ca18ca02ac05500b2000407c81d480ab01ac099800500c2015404d80bd00ea022205ec0bd018203140cd40c1833605ec05ec35b0181026e002805902f2093405e809a818b03fc0cf40bd820a06e4444409b82da00343e0848b01fe0b9c14f80010536199a01bc09b006d01d60828017017a041444d81670e72222a035c0010375018600081bb018a016402a81430226016403080e7000a0a4403a81450f020044035414582ae0a940a2885f0666004417388350d1101d618f816f03b61e1c12a8074828b1c0402d870281cf044c030805501ce1154008826f0d0d039e02a80e68227044c0624143820a03c40c88001000a075c2f880c9854e055c064411380c2016402a8113054e050c3b68157028a1e6442f879f063e1bfa0a1c06100b203e40a14145820a207c064414388d62222089c06100b200140e180f980020122076c2f1028d039e0028768819311d40a283b90862129c407407582ae0a9c10d87e5088e0b9c1ff841700e9030600680010cd5018609980c5018200140648171064210c4222806102f1032600680010cdd031600680010cd9030602a818880d71a4c103879880b3022402ac05901920154060806b035a2272060c1630182001442140c1800a0302035c00100d6039c07681d5040e06ea035c00103ba001407681d701f2228202ac0c9090e032402a806b000a02be0b1858d02260532035c18d000200140354055819202bc0d6805502c6053202ac0c9015e06b402a818306f610a2057c00102b603140ad80af000a05fc00681430c4502be057815b819200040ba40ad82b602b2035c00d00d6075a073c00503ad00d60298835102e0284188803501cd067e00085b8833700140bcc00103ad04ce00680010cc903fe151817c81db01642dc40af8eb201660578133019a05e40d58059104a07ac108800101fe03b41f281d4819b06bc17d80cc82f302bc1fc8005110a05e40c6c00103b905e600081d7069e1114228818d0f2900f6134803c8267057c0cd40af800a02bc24380c9800207da057c00103ba16dc0fb81d70266003433686270b1a058c235814d0cca06441af824d01920b9c14d829f00e2086c1e184430cd60f6c057413383ee00340eb838f02f20d7c099866482f311ac0bd866482670bdc0e0819e807b046c099803c827705e409d419f857a0a72094c8530c0a080a044c001011102f605e888a8113003409480050cc1014e1378817106a014c04440c18786005c05e888b110203041cd82dd056e0c3c1b9805c80d7189c336806b0cd504a6006865b03ee00343138655025211ac3338011040e186a094c6270cca0d7c12687b70cca0d7c333801303aa18c402780e90c7502f609481e6806f00fc05e8036831b093424f837c83130034000865a8307073c1db4175801a19941b2866a82db1e541ad87a682c3052c0f0814c82bb004c3734053868e014a065c0cb0cf9053e11982e705d2062c0d885f704f1051e1358246828711bc32c410186be040209ec0f50322061209cc879066221aa098c0030ce104be17e883b052e021a014c08d005104662208804822701c41d6814882230d74037410185d2005c14f81fb052a092422b8875111503e61af884b02f902de05b8119017503ce001878680df03e403740e786020d04136860e81c30d9438f40d3802e1c82065c0110e1503261d184110fc102fe001871481130224234409d83fe027205ec2830ff502761058177013902e6097811301e608040da40a7855e20fa051c2f90127024c14d409d82ba052a047c303014600fa029c28900a6083200cc2ad003100e601c81008117047409c40898c1a0832041c70b00fb00b43924073854205f2037c7b508c61ee4210846501cd01ae15381be80c30a9c43440598356022402a811080a30d7c399401d851a007200dc0b50035011615281c6805305641538050804b006c38c40218036124a00fc71b0037007c00d802100fa004c012802906721d6a014c7650dd606c404d819f0261009601080250036007c016818b0f2e1d6c36887a102e2050a00fc02d00361e3400d802501721b4200dc01b005207c200dc00d00d6018401480d5004a01f436b862702e2000c42386cb02a2006c05e81670da60f0c00b839b055e1cec02c818f031a0494022801e80d700a4441404d81aa0132030c02900421b3a026c7d707ce118c21181df01c217ba014c025005a04b43c98025025a03540168029009a0034030818b06721d82030c7dd083e0ff41f981530cde000c3c287bd0faa) (ReplayFast.packedGroup 6 0x32c3838269105e04841cf8380808f01340958009020a011c04187310e4e055c19a40358e7a002600480970046005401a8291004600340444009812e008c004869880a703ac121824706ce0762023c13b015a042201bc023001a008c032805300460034011808b008e02040118015024200da045c8950e56008c13c812100c9014e011801500a501461af872a808f0144023872c81071abc1af86a881030024340407580ca008a026c075009a008c01f80150092031203dc03f0e9101d603a835d009a221c050874280eb01343b180a10e550136026803f0e79013603d803f801a008e03a80a90002008c34c801100ea1d22011c023007e037c040808b011e01340418718811f008c03a808b0102020c386408b8116023a040c03f0116008c03a86b70d92037c02686cc807f022c011807502de20bc090826f100200fc0da809f0101023e03a87768117008c052804900460294034c16f00b6048441a826f01da023c01d87f700da01a404540a5814e01d4338802300ea000c4178199035606940cb874900ea1e1c03a879500ea008c0ae816d0e4a00e443680a4815301d4338406982ee01a2053c0750db1029604e87aa81430154016407580ea025e235800e80eb025c00080748133015439e4075812e0154011864d06b6193c0828621000a03c4243864900ea064432380c90ca1025e01180970036121c06f8719009a1c4a03bc15500ed025e32580030046121c04b87350132062c0508017053e1cdc05281b9105e03d40c8870b01f20612052c73d0196079435640a1890e04e404cc339001d025e03d873c8107054c03b407b86b61d0a011c08300460154016801b00f31c64041802300aa006c1af870e8057006c02a802d00f61c42011c02300be020a011c083110e00ac44280231112205c41a825700f2057405387aa804722140418097004622243d1881701aa00c412481590a81025e04180f303ed00ae4428083012e00ac001806080572224015879e812f07dc041c72b0106225200cc0190531020e0418088812b000c39b40838522003a03dc04d00be01be02a801b019620bc0c887d70e450136026805f00aa006c06582330372048441786a501ea09e40c88723032e1f4c046843107e6103c3dd823500f501363b1823300aa222402687250372064407a818502a61b62026c885105e2222007c04d00d6003a026c04d00de01f43a087430106192c06c80090f9619fc02d872a8107000c007407d80de013400787410e861cf4427842100060f243254077905e04f40dc407186b6181a037c0670e15013602680670e92003c38580030c961ab403782590fea20c41ba82e711020112037c7410e16036439e806f06be1cac0a7848701321cd43a280ff03da054c06b829f07fa1f5437a406f83662114004872b0e6a212433f4067800a003a032c0090cfd013639f802583a6003a011c05506be01f438c400f801e0154011802d0f0e009402a802d111200ae13784550061009602a802d0f3d008e007805500461c6c00d879e8047008c007805500ca00ac06f804d06be0094442404d802601543e8807308b203a43eb819100ce01340cb86dd01960d4c44c803080cf0154033402b801e019402a802b00cf1c7400d87a280cb0154391801b0f5900ae011800f00aa00ac02ec71900361e52015c00f00aa00ac065801b111100ae007802b00ba017e02a870f00361d8a02ec0550062017423787a700361c7a02ec031054620bc02a805d029e031a02ec0550e4a057409680830eed00c600681471125008e030800f80be1cfc0158737001e1bd43a4802305ce0bf444a803080471d2439b838f00461cf41af83650e8603fc1e1805d053e0dcc24a836a804720641bc83b100ba0522007c05f00ee1cfc39b802b071e1d24032873d00460b9c41a867f00de1d0c07f805d014a0de41e782410596047400782df00cd01be1ae80a9047a01bc07d873480df0d741b080af00de1c2a011c0230e860d74018c47d05461ab2011c38f00ca1cf43a480ff07860a7c038867f004606441d98379006101c6137803188aa1ab2011c29508ae103403d85e50f721f8c018802301c501961af82e9090211f4083874280bf1cfc015838f0e6e1cac02f867f0242016c39e806505d212043a180d101fd019639586f504f21d2202fc73f0e6e1d04395802b01421cf402f86f500ca1d0c1ad824b040604643a4864b0002053a032c0d70e91017e39e838f00ee0ba424087430e9203fc1e1805f053e06440d685e50e6a025404b87db0dbe0544038839b031e0192050c72b01421cd4067c4870e91028639b858b00021ab4085870a80b70484417813504de20d405088628057016c02a86ad00b601543a2805b00aa1cfc02d80c100aa16f415c85fd0bf21d043a383a1019e00ac16082c302061cd409c815700ee201c1c8825304a20934175410380aa1d043a383a1015a0e940008741045a192c11185c8819f0e84081810f02d605440ab814b0e69030602a873680b7050c02d87150efa1dfc36581450f05016e0a1815b02c60a9c0b2805b00361eb41ca87a280b71c7406580c1054e1c6400987250e461b7402d824d019e1c4c24582e9029e07340c0416582c61c6c3cb82a7072a1e720b1c72100361eaa0adc6a5028f006c36c414580360a941ca8788828716f439f870b0e6e1d043a387450d5a)) (q (ReplayFast.packedGroup 6 0x400c800b0e561d0c06d8111016d000600280cb00aa19fc000858a800b002c002805500261c3c00c800b000a0154353801300221d44035875f006e1af2008c0130016004403e875a8027007c002801b002602443ca4013803e001403980110036004c016800b106a028c17381370e0a0144018401f800a015439280a100510046002805500321c7c002801b0041001600c87430016007c00c80050e0e011c008806b0e8a00dc354401f80560162008c01f008600140088058800b00643a18005003f007c300804c803f01340098193009e1bd2002c001000a00e439e8817003220d4176826305120be4235826f0086002c01d801f0246046c108815f023e053406e8057018500e600c8743001602a4394802b86ca1d22014c01900161c3c38f83650e31008600c87a6803f07fc10281b71049006600c8021005a002c02f40198032007c02a8748803f010c00580290e561c3c005875b01aa007c0a986bc8053006439280190e9203dc04b803880431d2400cc00908d601240cb80190052008438540198056012400c846b0012065c00d873d00d6006c0294019805601241098019017a1c2a00cc03d003220940c8801b005601ac0058745003a0204356403d890606741e281cb0a3e0eca00cc02b00d601240b4814b029a0194108812702c2000c00c834104ba0e2c1b5804b073e0a74031803d016901960fe81ff027605a40b04049800a00ae2358065009200aa034c24d00f10196060802b80d201b4004846b032e002c032800b004200aa036c70b00d301a400d808b00b101a600d873680a7014c3a2406580e61c3a029c73500161f24395404f809e1d22009c0530026227c032801301ee050403840138026014a032c0530016219202cc0ef0e79014e36f80550dba006c373404d80161caa024c08b0131010e00580b70e9d00a6005870e8023002c385872b022e1cda005c02f001600340178011003604c2005c02f0016022c0304011805e0154005808b0135002e0298043005e01540268471032e1b3438c801300221b8c00580030ef600e402483ff0f1e00a4036809d0f21014e02188a1005d0126017805500861c6407e86cd009a00e401b83f508421e4405d806b02a21dec15d82550f76065a021c02f009a01540218048809b014c3b5802f00aa1c6402686cc808301043384053805e011401780a100aa06e4417816f04de071402980b8809301240054051814202343f081f70816000c1f7885700c10126008802e808b00440054041801a00be0208737001e00ba020c6ad00921cfc02080c6805f010439e802f049e1d0c02280090e910116020873d00921cfc3a280b30e6e00bc127874304921bd41748045010900be024873f0e8a00bc15286ac805f1d24024873f0e8a010439e807f0dea02cc39b87ed036200bc04382e7052a113c032402f83a200140174049819e1cd4024806b0e8a014433f800500ee1c2a028c11300931cdc020808b0e7900de01b8516808701a402440418112033c39a8041000a1cdc02086ad05460a440478743113a0644064874500b21d22020c0af0e1500be004810c805b05040394021813e01ca00fc7c70069003e035800e8013008400f82fb0036002402a80930155007e021802100aa00b400d8061003e1c6401a87bf049a086c14f82a101a5007e02a801e80430294010807b0e15009e132802700a20104017811501a10296021873708d60ce439e81950e5500860218737019a008439f846b0c2a0ce439e829f0e5603140f4402180861cdc052873d02660082052c0430e6e029435640438086003a042c0050e15010e30a82ad0bfe0bec001821d008602d40278085059901ee02a807b0e7d034601d867e819b0334007407b8d5a001439b807b049220ec063c0a50e7901ee151807a80e3031400a406b80e201ac3a4407180d601c2062c6ad02a61cd2038c4b305ce11ac15a8615000a065c095873d0e861ab4038870a816f01cc39a40b580120312052c2a3014902ce15080a481630a8403d406f81ee02b2003c00700dd01ce0038072815f001c07340ad800e1eca054c0070251029e0038186814b001c0be409f800e03a204bc00703bd023e00388528117001c0bd4083800e0e8a040c007016501fe00381fa80fb001c10b407b800e122a03cc0070f8101d600387b480cb001c11d4051800e0392026c00710f5011e07b872e807f05542f34039800e118a01bc7cd006b001c23b403385460082011c007069d00860038836802f001c058400b80161a6200ac00707c5002e33f800980aa0082003c009007e001c36f40098016008a003c023001a01d40048017009a008c00a81b9020a001a00ec05f0e550026011800d001200d200bc04d002e097c12e807b001e006609282c70031005e00e80370072006c0118017105e019200bc01d0072006c019804d002e087c004807d0536049c14c804b051604fa01cc005007e1c2a01bc01d000a002403c801b006b014439e401d801222140198037009a087c011801d006a00fc0404035843e20bc09081b9038a01fc01d8039036a0a040bb82e3046100ce03d800f055a01340938125007e0a7c004838706d60dbc1dc80f5006a1cf405a8023009a04ac00a8051090e02dc20e83e100660e4c3a24035809a002401b80350dfa1bb41af81050de500d61dc804d070e0d0401a835f008e) (q (ReplayFast.packedGroup 4 0x44000870b0e5603dc0018737000a093411c807507b61ee401340058002004439e800903221c2c003872b01ee00540a88005029a02da002c0090322000c00380010e56064c00287488013004400380010e5601bc38540038002003c3a2801100021c2c003872b01ee00d405687cd032200fc2f38437016d00060088013001a190405f80010022004c3928003000e1c3c38d824d01621c8407080010022004c39280030466001c38780730e360024005401380060244003801c801704040cb40038006002c45040118002019a005c003001a028433840038002001c009800b002e1d6400180110ea1005e050805500e6006400b871c8033028402a80a70e49002e00580138e7a025400080130e7d002e02a805c800f002c0178019000e06f200cc00b0006121c020400b805200940058007005e015400d80cb00321c4a00dc007005e006c3bb847100170004017800b0042006c1f8807500461fa422d8083003d00860058007005e015406587130e32121c010400b805e008c222845b10ee002c4384025800200940174007805e001c00d8017802e1b62003c02f00aa001c392402980c200ba010c00100420fc4034402180321dda00fc81d0d9900660d5882e802700cc356401180661af2005c00100b5001637a8009025d000600280450d5a) (ReplayFast.packedGroup 0 0xe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13222 : (runProg 6 (evenMask 217) (s13222,get4 s13222 0) p13222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  intro h3 h6 h9 h35 h50 h51 h57 h61 h66 h70 h74 h99 h115 h119
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u116 := (R u119 (R u115 (R u113 Z2602 113) 115) 119)
  have u123 := (R u119 (R u115 (R u113 Z2612 113) 115) 119)
  have u83 := (R u119 (R u115 (R u113 Z2614 113) 115) 119)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s13222 := ⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R u96 Z1645 96),Z3432,(R (R Z6444 u83 83) u123 123)⟩,⟨Z660,(R u112 Z2061 112),Z3774,(R (R Z7106 u61 61) u83 83)⟩,⟨Z1125,Z2344,Z4917,(R (R (R Z7455 u35 35) u99 99) u116 116)⟩,⟨(R u32 Z1430 32),(R u119 (R Z2837 u117 117) 119),Z5273,(R (R Z7736 u35 35) u99 99)⟩⟩,⟨⟨(R u6 Z261 6),Z1818,Z3496,(R (R Z6751 u74 74) u83 83)⟩,⟨Z768,Z2144,Z3868,(R (R (R Z7193 u35 35) u74 74) u99 99)⟩,⟨(R u119 Z1190 119),(R u112 Z2390 112),Z5002,(R (R Z7536 u35 35) u99 99)⟩,⟨Z1501,Z3054,Z5401,(R (R (R (R Z7785 u35 35) u99 99) u116 116) u123 123)⟩⟩,⟨⟨Z353,(R (R Z1918 u97 97) u117 117),Z3632,(R (R Z6797 u35 35) u99 99)⟩,⟨(R u66 Z926 66),Z2192,Z4744,(R Z7233 u74 74)⟩,⟨Z1254,(R u112 Z2474 112),Z5061,(R (R (R (R Z7599 u35 35) u83 83) u99 99) u116 116)⟩,⟨(R u32 Z1535 32),Z3184,Z5761,(R u32 Z1535 32)⟩⟩,⟨⟨(R u3 Z532 3),(R Z1972 u70 70),Z3710,(R (R Z6839 u35 35) u99 99)⟩,⟨Z1044,(R u112 Z2285 112),Z4816,(R (R Z7334 u35 35) u99 99)⟩,⟨Z1340,Z2734,Z5153,(R (R (R Z7658 u35 35) u99 99) u123 123)⟩,⟨(R u96 Z1599 96),(R u112 (R u96 Z3310 96) 112),Z5858,(R u96 Z1599 96)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R u96 Z1651 96),Z3439,(R (R Z6569 u35 35) u99 99)⟩,⟨(R (R Z670 u69 69) u73 73),(R u112 Z2071 112),Z3826,(R (R Z7128 u35 35) u99 99)⟩,⟨Z1139,(R u48 Z2360 48),Z4929,(R Z7491 u83 83)⟩,⟨(R u96 Z1450 96),(R u119 Z2870 119),Z5333,(R (R Z7768 u61 61) u123 123)⟩⟩,⟨⟨(R u6 (R (R Z272 u2 2) u5 5) 6),Z1844,Z3525,(R (R Z6758 u74 74) u116 116)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2159,Z3876,(R (R Z7215 u74 74) u83 83)⟩,⟨(R u32 Z1206 32),(R u48 Z2409 48),Z5017,(R Z7568 u83 83)⟩,⟨Z1507,(R (R Z3103 u116 116) u123 123),Z5488,(R (R (R Z7794 u35 35) u99 99) u123 123)⟩⟩,⟨⟨(R Z405 u70 70),Z1924,Z3656,(R Z6808 u83 83)⟩,⟨(R u3 Z953 3),Z2228,Z4758,(R (R Z7247 u61 61) u74 74)⟩,⟨Z1281,(R u112 Z2482 112),Z5081,(R (R (R (R Z7604 u35 35) u61 61) u83 83) u99 99)⟩,⟨(R u96 Z1549 96),Z3207,Z5771,(R u96 Z1549 96)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R u119 Z2013 119),Z3758,(R (R (R Z6850 u35 35) u99 99) u116 116)⟩,⟨(R (R Z1068 u5 5) u17 17),Z2313,Z4864,Z7370⟩,⟨(R Z1359 u74 74),Z2780,Z5172,(R (R Z7688 u35 35) u99 99)⟩,⟨(R u96 Z1603 96),Z3335,(R (R Z6136 u35 35) u99 99),(R u96 Z1603 96)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R u96 Z1658 96),Z3449,(R (R Z6584 u35 35) u99 99)⟩,⟨(R Z721 u70 70),Z2083,Z3842,(R (R (R Z7139 u35 35) u99 99) u116 116)⟩,⟨(R Z1146 u70 70),(R u112 Z2376 112),Z4948,Z7504⟩,⟨Z1466,(R (R Z2970 u50 50) u57 57),Z5366,(R (R Z7773 u35 35) u99 99)⟩⟩,⟨⟨(R u3 Z317 3),(R (R Z1869 u99 99) u116 116),Z3560,(R (R Z6770 u35 35) u99 99)⟩,⟨(R u112 (R u96 Z819 96) 112),Z2167,Z3880,(R (R Z7220 u74 74) u83 83)⟩,⟨(R u96 Z1232 96),(R u112 Z2429 112),Z5032,(R Z7575 u83 83)⟩,⟨Z1512,(R (R Z3152 u117 117) u121 121),Z5547,Z1512⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R u6 Z1937 6),Z3668,(R Z6815 u83 83)⟩,⟨Z991,(R u48 Z2243 48),Z4764,(R (R (R (R Z7259 u35 35) u74 74) u99 99) u116 116)⟩,⟨Z1307,Z2645,Z5105,(R (R Z7643 u35 35) u99 99)⟩,⟨(R u96 Z1559 96),(R u119 Z3252 119),Z5817,(R u96 Z1559 96)⟩⟩,⟨⟨Z590,(R u48 Z2035 48),Z3762,(R (R (R Z6855 u35 35) u61 61) u99 99)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z2332,Z4887,Z7404⟩,⟨Z1375,(R (R Z2785 u114 114) u117 117),Z5182,(R (R Z7700 u35 35) u99 99)⟩,⟨(R u96 Z1607 96),Z3375,Z6252,(R u96 Z1607 96)⟩⟩⟩,⟨⟨⟨Z160,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3489,(R Z6735 u83 83)⟩,⟨Z749,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3854,(R (R (R Z7144 u35 35) u61 61) u99 99)⟩,⟨(R u119 Z1178 119),(R u112 Z2386 112),Z4992,(R (R Z7531 u35 35) u99 99)⟩,⟨Z1497,(R (R Z2993 u114 114) u121 121),Z5380,(R (R Z7777 u35 35) u99 99)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z1894 u5 5) u33 33),Z3614,Z6783⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z2186 u74 74),Z4735,(R Z7227 u74 74)⟩,⟨(R u96 Z1241 96),(R u112 Z2437 112),Z5043,(R Z7590 u83 83)⟩,⟨(R u32 Z1521 32),Z3158,Z5669,(R u32 Z1521 32)⟩⟩,⟨⟨Z522,Z1956,Z3703,Z6824⟩,⟨Z1005,(R u112 Z2273 112),Z4791,(R (R (R (R Z7264 u35 35) u61 61) u74 74) u99 99)⟩,⟨Z1327,(R (R Z2652 u50 50) u51 51),Z5141,(R (R Z7653 u35 35) u99 99)⟩,⟨(R u32 Z1574 32),(R u48 (R u32 Z3284 32) 48),Z5841,(R u32 Z1574 32)⟩⟩,⟨⟨Z622,(R u48 Z2047 48),Z3767,(R (R Z7059 u35 35) u99 99)⟩,⟨Z1102,Z2339,Z4909,(R (R Z7435 u35 35) u99 99)⟩,⟨Z1398,(R u119 (R u115 Z2830 115) 119),Z5250,(R Z7720 u116 116)⟩,⟨(R u32 Z1640 32),Z3395,(R (R (R Z6413 u35 35) u83 83) u99 99),(R u32 Z1640 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R u96 Z1647 96),Z3434,(R (R Z6460 u35 35) u99 99)⟩,⟨(R (R Z665 u69 69) u73 73),(R u112 Z2065 112),Z3794,(R (R Z7109 u35 35) u99 99)⟩,⟨Z1126,Z2346,Z4919,(R (R (R Z7459 u35 35) u99 99) u123 123)⟩,⟨(R u96 Z1440 96),(R Z2864 u55 55),Z5292,(R (R Z7738 u35 35) u99 99)⟩⟩,⟨⟨(R u6 Z267 6),Z1834,Z3500,(R Z6752 u74 74)⟩,⟨Z773,Z2145,Z3873,(R (R Z7202 u74 74) u83 83)⟩,⟨(R u119 Z1194 119),(R u48 Z2402 48),Z5013,(R (R (R Z7537 u35 35) u99 99) u123 123)⟩,⟨Z1502,Z3094,Z5404,(R (R (R (R Z7786 u35 35) u61 61) u99 99) u116 116)⟩⟩,⟨⟨Z378,(R (R (R Z1920 u69 69) u97 97) u117 117),Z3635,Z6799⟩,⟨(R (R Z931 u81 81) u114 114),Z2201,Z4745,(R Z7235 u74 74)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u112 Z2475 112),Z5067,(R (R (R Z7600 u35 35) u83 83) u99 99)⟩,⟨(R u96 Z1546 96),Z3189,Z5764,(R u96 Z1546 96)⟩⟩,⟨⟨Z557,(R Z1976 u70 70),Z3713,(R Z6842 u116 116)⟩,⟨(R (R Z1063 u5 5) u17 17),(R u112 Z2286 112),Z4860,(R (R Z7362 u35 35) u99 99)⟩,⟨Z1342,(R Z2757 u50 50),Z5155,(R (R (R Z7659 u35 35) u61 61) u99 99)⟩,⟨(R u96 Z1600 96),Z3318,Z5862,(R u96 Z1600 96)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R u96 Z1652 96),Z3441,(R (R Z6571 u35 35) u99 99)⟩,⟨Z671,(R u112 Z2073 112),Z3829,Z7129⟩,⟨(R Z1142 u70 70),(R u48 Z2361 48),Z4930,(R (R (R Z7492 u35 35) u83 83) u99 99)⟩,⟨(R u96 Z1452 96),Z2882,Z5353,(R (R Z7769 u35 35) u99 99)⟩⟩,⟨⟨Z308,(R (R Z1865 u99 99) u116 116),Z3553,(R Z6761 u74 74)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2162,Z3877,(R (R Z7217 u74 74) u83 83)⟩,⟨(R u32 Z1219 32),(R u48 Z2410 48),Z5019,(R (R (R Z7569 u35 35) u83 83) u99 99)⟩,⟨Z1509,Z3135,Z5497,(R (R (R Z7795 u35 35) u61 61) u99 99)⟩⟩,⟨⟨Z472,Z1930,Z3658,(R (R (R Z6809 u35 35) u83 83) u99 99)⟩,⟨(R (R Z958 u17 17) u51 51),(R (R Z2236 u99 99) u123 123),Z4760,(R (R (R Z7248 u35 35) u74 74) u99 99)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R u112 Z2484 112),Z5082,(R (R Z7611 u61 61) u83 83)⟩,⟨(R u96 Z1556 96),Z3210,Z5772,(R u96 Z1556 96)⟩⟩,⟨⟨(R Z563 u67 67),(R u119 Z2017 119),Z3759,(R (R Z6851 u35 35) u99 99)⟩,⟨Z1070,(R Z2319 u61 61),Z4876,(R Z7377 u116 116)⟩,⟨Z1360,(R (R Z2781 u114 114) u117 117),Z5174,(R (R Z7697 u35 35) u99 99)⟩,⟨(R u96 Z1604 96),Z3337,Z6137,(R u96 Z1604 96)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z1712,Z3456,(R (R (R Z6596 u35 35) u99 99) u123 123)⟩,⟨(R (R Z723 u70 70) u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3847,(R (R Z7140 u35 35) u99 99)⟩,⟨(R Z1147 u70 70),(R u112 Z2377 112),Z4960,(R (R Z7513 u35 35) u99 99)⟩,⟨Z1483,(R (R Z2971 u50 50) u57 57),Z5374,(R (R (R Z7774 u35 35) u99 99) u123 123)⟩⟩,⟨⟨Z320,Z1871,Z3561,(R Z6773 u116 116)⟩,⟨(R u112 (R u96 Z823 96) 112),Z2168,Z3881,(R (R (R Z7221 u74 74) u83 83) u116 116)⟩,⟨(R u96 Z1235 96),(R u112 Z2430 112),Z5036,(R (R Z7577 u61 61) u83 83)⟩,⟨Z1513,(R (R Z3153 u117 117) u121 121),Z5566,Z1513⟩⟩,⟨⟨Z512,(R u6 Z1942 6),Z3670,Z6819⟩,⟨Z992,(R u48 Z2247 48),Z4766,(R (R (R Z7260 u35 35) u74 74) u99 99)⟩,⟨Z1315,Z2646,Z5109,Z7645⟩,⟨(R u96 Z1560 96),(R Z3260 u123 123),Z5819,(R u96 Z1560 96)⟩⟩,⟨⟨Z591,(R u48 Z2038 48),Z3763,(R Z6863 u116 116)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z2333,Z4892,(R Z7411 u83 83)⟩,⟨Z1376,(R u119 (R u115 Z2818 115) 119),Z5188,(R (R Z7702 u35 35) u99 99)⟩,⟨(R u96 Z1608 96),Z3378,Z6263,(R u96 Z1608 96)⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3491,(R (R Z6739 u35 35) u99 99)⟩,⟨Z761,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3856,Z7145⟩,⟨(R u119 Z1184 119),(R u112 Z2387 112),Z4994,(R (R Z7532 u35 35) u99 99)⟩,⟨Z1498,(R (R Z2994 u114 114) u121 121),Z5393,(R (R Z7779 u35 35) u99 99)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z1896 u5 5) u33 33),Z3615,(R (R Z6784 u35 35) u99 99)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z2187 u74 74),Z4737,(R Z7228 u74 74)⟩,⟨(R u96 Z1242 96),(R u48 Z2471 48),Z5045,(R Z7594 u83 83)⟩,⟨(R u32 Z1522 32),(R Z3179 u61 61),Z5687,(R u32 Z1522 32)⟩⟩,⟨⟨(R u3 Z529 3),Z1958,Z3704,(R (R Z6830 u35 35) u99 99)⟩,⟨(R (R Z1037 u83 83) u116 116),(R u112 Z2274 112),Z4792,(R (R Z7280 u74 74) u116 116)⟩,⟨Z1335,(R u49 Z2687 49),Z5149,(R (R (R Z7654 u35 35) u99 99) u116 116)⟩,⟨(R u32 Z1580 32),(R u112 (R u96 Z3300 96) 112),Z5842,(R u32 Z1580 32)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R u48 Z2048 48),Z3769,(R (R Z7073 u35 35) u99 99)⟩,⟨(R u6 Z1105 6),Z2340,Z4911,(R (R Z7444 u35 35) u99 99)⟩,⟨(R (R Z1408 u83 83) u123 123),(R u119 (R u115 Z2831 115) 119),Z5256,(R (R Z7733 u35 35) u99 99)⟩,⟨(R u32 Z1642 32),Z3417,(R (R (R Z6414 u35 35) u83 83) u99 99),(R u32 Z1642 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u96 Z1648 96),Z3436,(R (R Z6500 u35 35) u99 99)⟩,⟨(R (R Z666 u69 69) u73 73),(R u112 Z2067 112),Z3813,Z7110⟩,⟨Z1128,Z2347,Z4923,(R (R (R Z7460 u35 35) u61 61) u99 99)⟩,⟨(R u96 Z1444 96),Z2866,Z5294,(R (R (R Z7739 u35 35) u99 99) u123 123)⟩⟩,⟨⟨(R u6 (R (R Z268 u2 2) u5 5) 6),(R Z1840 u35 35),Z3521,(R Z6753 u74 74)⟩,⟨Z774,Z2146,Z3874,(R (R (R Z7206 u35 35) u74 74) u99 99)⟩,⟨Z1201,(R u48 Z2406 48),Z5014,(R (R (R Z7538 u35 35) u61 61) u99 99)⟩,⟨Z1503,(R (R Z3100 u116 116) u123 123),Z5406,(R (R (R Z7789 u35 35) u99 99) u123 123)⟩⟩,⟨⟨Z386,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3639,(R Z6804 u123 123)⟩,⟨(R u3 Z942 3),Z2205,Z4749,(R (R (R Z7239 u35 35) u74 74) u99 99)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u112 Z2477 112),Z5078,(R (R (R Z7602 u35 35) u83 83) u99 99)⟩,⟨(R u96 Z1547 96),Z3193,Z5768,(R u96 Z1547 96)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z1977,Z3735,(R (R Z6848 u35 35) u99 99)⟩,⟨(R (R Z1065 u5 5) u17 17),(R u112 Z2287 112),Z4861,(R (R Z7363 u35 35) u99 99)⟩,⟨Z1348,(R Z2759 u50 50),Z5166,(R Z7667 u116 116)⟩,⟨(R u96 Z1601 96),Z3322,(R (R Z5996 u35 35) u99 99),(R u96 Z1601 96)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R u96 Z1654 96),Z3445,(R (R Z6572 u35 35) u99 99)⟩,⟨(R u6 Z676 6),(R u112 Z2074 112),Z3830,(R (R Z7137 u35 35) u99 99)⟩,⟨(R Z1144 u70 70),(R u48 Z2364 48),Z4935,(R (R Z7500 u61 61) u83 83)⟩,⟨(R u96 Z1457 96),(R Z2892 u116 116),Z5359,(R (R (R Z7770 u35 35) u99 99) u116 116)⟩⟩,⟨⟨Z309,(R (R Z1867 u99 99) u116 116),Z3557,Z6765⟩,⟨(R u48 (R u32 Z797 32) 48),Z2164,Z3878,(R (R (R (R Z7218 u35 35) u74 74) u83 83) u99 99)⟩,⟨(R u32 Z1221 32),(R u48 Z2411 48),Z5029,(R Z7570 u83 83)⟩,⟨Z1510,Z3141,Z5543,(R (R (R (R Z7796 u35 35) u61 61) u99 99) u123 123)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R u6 Z1931 6),Z3661,(R Z6810 u83 83)⟩,⟨Z989,(R (R Z2240 u99 99) u123 123),Z4761,(R (R (R Z7257 u35 35) u74 74) u99 99)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R u112 Z2487 112),Z5086,(R Z7615 u83 83)⟩,⟨(R u96 Z1557 96),(R (R Z3235 u55 55) u61 61),Z5775,(R u96 Z1557 96)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z2018,Z3760,(R (R Z6853 u35 35) u99 99)⟩,⟨(R (R Z1089 u69 69) u81 81),Z2326,Z4883,(R Z7398 u83 83)⟩,⟨Z1371,(R (R Z2782 u114 114) u117 117),Z5179,(R (R Z7698 u35 35) u99 99)⟩,⟨(R u96 Z1605 96),Z3339,Z6139,(R u96 Z1605 96)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1733 u33 33) u50 50),Z3460,(R (R (R Z6600 u35 35) u61 61) u99 99)⟩,⟨Z724,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3848,(R (R Z7142 u35 35) u99 99)⟩,⟨Z1148,(R u112 Z2378 112),Z4969,(R (R Z7522 u35 35) u99 99)⟩,⟨(R Z1489 u61 61),Z2988,Z5376,(R (R (R Z7775 u35 35) u61 61) u99 99)⟩⟩,⟨⟨Z346,Z1879,Z3589,Z6779⟩,⟨Z883,Z2170,Z4733,(R (R Z7224 u74 74) u83 83)⟩,⟨(R u96 Z1236 96),(R u112 Z2431 112),Z5038,(R (R (R Z7579 u35 35) u83 83) u99 99)⟩,⟨Z1515,(R (R Z3156 u117 117) u121 121),Z5582,Z1515⟩⟩,⟨⟨Z518,(R u6 Z1943 6),Z3697,(R (R Z6820 u35 35) u99 99)⟩,⟨Z993,(R u48 Z2255 48),Z4774,(R (R (R Z7262 u35 35) u74 74) u99 99)⟩,⟨Z1316,Z2647,Z5132,Z7649⟩,⟨(R u96 Z1561 96),(R u48 (R u32 Z3274 32) 48),Z5833,(R u96 Z1561 96)⟩⟩,⟨⟨Z600,(R u48 Z2039 48),Z3764,(R (R (R Z7044 u35 35) u74 74) u99 99)⟩,⟨Z1095,Z2337,Z4899,(R (R (R Z7414 u35 35) u83 83) u99 99)⟩,⟨Z1380,(R u119 (R u115 Z2819 115) 119),Z5225,(R (R (R Z7703 u35 35) u99 99) u123 123)⟩,⟨(R u32 Z1636 32),Z3380,(R Z6288 u123 123),(R u32 Z1636 32)⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),(R u66 Z1756 66),Z3493,(R Z6742 u116 116)⟩,⟨Z765,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3861,(R Z7176 u74 74)⟩,⟨Z1188,(R u112 Z2388 112),Z5000,(R (R (R Z7533 u35 35) u99 99) u116 116)⟩,⟨Z1499,(R (R Z2997 u114 114) u121 121),Z5395,(R (R (R Z7780 u35 35) u99 99) u123 123)⟩⟩,⟨⟨(R Z351 u67 67),(R (R Z1897 u5 5) u33 33),Z3619,(R Z6787 u116 116)⟩,⟨Z920,(R Z2188 u74 74),Z4741,(R (R (R Z7229 u35 35) u74 74) u99 99)⟩,⟨(R u96 Z1245 96),(R u112 Z2472 112),Z5046,(R (R (R Z7597 u35 35) u83 83) u99 99)⟩,⟨(R u32 Z1523 32),(R Z3180 u61 61),Z5702,(R u32 Z1523 32)⟩⟩,⟨⟨(R u3 Z530 3),Z1962,Z3706,(R Z6833 u116 116)⟩,⟨(R (R Z1040 u83 83) u116 116),(R u112 Z2280 112),Z4793,(R (R Z7311 u35 35) u99 99)⟩,⟨Z1337,(R u49 Z2688 49),Z5150,(R (R Z7655 u35 35) u99 99)⟩,⟨(R u32 Z1581 32),(R u112 (R u96 Z3306 96) 112),Z5843,(R u32 Z1581 32)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R u48 Z2050 48),Z3771,(R (R Z7086 u35 35) u99 99)⟩,⟨(R u6 Z1114 6),Z2341,Z4914,(R (R Z7453 u35 35) u99 99)⟩,⟨(R (R Z1411 u83 83) u123 123),(R u119 (R u115 Z2832 115) 119),Z5269,(R (R Z7734 u35 35) u99 99)⟩,⟨(R u96 Z1643 96),Z3418,(R (R (R Z6415 u35 35) u83 83) u99 99),(R u96 Z1643 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u66 Z87 66) u70 70) u74 74),(R u96 Z1649 96),Z3437,(R Z6528 u123 123)⟩,⟨(R (R Z669 u69 69) u73 73),(R u112 Z2070 112),Z3823,(R (R Z7119 u35 35) u99 99)⟩,⟨Z1134,(R u48 Z2350 48),Z4927,(R Z7489 u83 83)⟩,⟨(R u96 Z1446 96),(R u119 Z2869 119),Z5301,(R (R (R Z7740 u35 35) u61 61) u99 99)⟩⟩,⟨⟨(R u6 (R (R Z270 u2 2) u5 5) 6),(R Z1843 u35 35),Z3524,(R (R (R Z6755 u35 35) u74 74) u99 99)⟩,⟨(R u48 (R u32 Z787 32) 48),Z2156,Z3875,(R (R Z7209 u74 74) u116 116)⟩,⟨(R u32 Z1203 32),(R u48 Z2408 48),Z5015,(R Z7567 u83 83)⟩,⟨Z1505,(R Z3101 u123 123),Z5413,(R (R (R Z7790 u35 35) u61 61) u99 99)⟩⟩,⟨⟨(R Z403 u70 70),(R (R (R Z1923 u69 69) u97 97) u117 117),Z3641,(R Z6807 u83 83)⟩,⟨(R u3 Z944 3),Z2219,Z4752,(R (R Z7242 u74 74) u116 116)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u112 Z2481 112),Z5080,(R (R (R (R Z7603 u35 35) u83 83) u99 99) u123 123)⟩,⟨(R u96 Z1548 96),Z3206,Z5770,(R u96 Z1548 96)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u119 Z2006 119),Z3756,(R (R Z6849 u35 35) u99 99)⟩,⟨(R (R Z1067 u5 5) u17 17),Z2295,Z4862,(R (R (R Z7369 u35 35) u61 61) u99 99)⟩,⟨(R Z1354 u74 74),Z2776,Z5168,Z7670⟩,⟨(R u96 Z1602 96),Z3328,(R (R Z6134 u35 35) u99 99),(R u96 Z1602 96)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R u96 Z1656 96),Z3447,(R (R (R Z6580 u35 35) u99 99) u116 116)⟩,⟨Z694,(R u112 Z2076 112),Z3831,(R (R Z7138 u35 35) u99 99)⟩,⟨(R Z1145 u70 70),(R u112 Z2375 112),Z4936,(R (R Z7503 u35 35) u99 99)⟩,⟨(R u96 Z1458 96),Z2946,Z5360,(R (R Z7771 u35 35) u99 99)⟩⟩,⟨⟨Z310,(R (R Z1868 u99 99) u116 116),Z3559,(R Z6766 u83 83)⟩,⟨(R u112 (R u96 Z813 96) 112),Z2165,Z3879,(R (R Z7219 u74 74) u83 83)⟩,⟨(R u96 Z1229 96),(R u112 Z2428 112),Z5030,(R Z7573 u83 83)⟩,⟨Z1511,Z3147,Z5544,Z1511⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R u6 Z1934 6),Z3665,(R Z6813 u83 83)⟩,⟨Z990,Z2242,Z4762,(R (R (R Z7258 u35 35) u74 74) u99 99)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z5096,(R (R Z7634 u35 35) u99 99)⟩,⟨(R u96 Z1558 96),(R u119 Z3251 119),Z5784,(R u96 Z1558 96)⟩⟩,⟨⟨Z565,(R u119 Z2019 119),Z3761,(R (R (R Z6854 u35 35) u99 99) u123 123)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z2327,Z4885,(R (R Z7402 u35 35) u99 99)⟩,⟨Z1374,(R (R Z2783 u114 114) u117 117),Z5181,(R (R (R Z7699 u35 35) u99 99) u116 116)⟩,⟨(R u96 Z1606 96),Z3372,(R Z6244 u83 83),(R u96 Z1606 96)⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3488,Z6734⟩,⟨Z735,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3849,(R (R (R Z7143 u35 35) u99 99) u123 123)⟩,⟨Z1177,(R u112 Z2385 112),Z4971,(R Z7525 u116 116)⟩,⟨(R Z1490 u61 61),Z2991,Z5378,(R (R (R Z7776 u35 35) u99 99) u116 116)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z1893 u5 5) u33 33),Z3613,(R Z6780 u83 83)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z2184 u74 74),Z4734,(R (R (R Z7226 u61 61) u74 74) u83 83)⟩,⟨(R u96 Z1238 96),(R u112 Z2432 112),Z5040,(R (R (R Z7588 u35 35) u83 83) u99 99)⟩,⟨Z1516,(R (R Z3157 u117 117) u121 121),Z5668,Z1516⟩⟩,⟨⟨Z519,Z1953,Z3701,Z6821⟩,⟨Z999,(R u112 Z2269 112),Z4789,(R (R (R (R Z7263 u35 35) u74 74) u99 99) u123 123)⟩,⟨Z1317,Z2648,Z5138,(R (R Z7652 u35 35) u99 99)⟩,⟨Z1572,(R u48 (R u32 Z3280 32) 48),Z5839,Z1572⟩⟩,⟨⟨Z618,(R u48 Z2041 48),Z3765,(R Z7045 u74 74)⟩,⟨(R u6 Z1101 6),Z2338,Z4904,(R (R Z7425 u35 35) u99 99)⟩,⟨Z1389,(R u119 (R u115 Z2820 115) 119),Z5248,(R (R (R Z7704 u35 35) u61 61) u99 99)⟩,⟨(R u32 Z1638 32),Z3394,(R Z6408 u83 83),(R u32 Z1638 32)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z1759 u97 97) u114 114),Z3495,(R Z6750 u74 74)⟩,⟨Z767,Z2136,Z3866,(R (R (R Z7179 u35 35) u74 74) u99 99)⟩,⟨(R u119 Z1189 119),(R u112 Z2389 112),Z5001,(R (R Z7534 u35 35) u99 99)⟩,⟨Z1500,(R (R Z3023 u51 51) u57 57),Z5397,(R (R (R Z7781 u35 35) u61 61) u99 99)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1899,Z3620,Z6796⟩,⟨(R u66 Z923 66),Z2189,Z4743,(R Z7231 u74 74)⟩,⟨(R u96 Z1247 96),(R u112 Z2473 112),Z5052,(R (R (R Z7598 u35 35) u83 83) u99 99)⟩,⟨(R u32 Z1534 32),(R Z3182 u61 61),Z5713,(R u32 Z1534 32)⟩⟩,⟨⟨Z531,Z1967,Z3707,Z6836⟩,⟨Z1042,(R u112 Z2281 112),Z4797,(R (R (R Z7323 u35 35) u83 83) u99 99)⟩,⟨Z1338,(R u49 Z2700 49),Z5151,(R (R Z7657 u35 35) u99 99)⟩,⟨(R u32 Z1582 32),(R u112 (R u96 Z3309 96) 112),Z5848,(R u32 Z1582 32)⟩⟩,⟨⟨Z654,(R u112 Z2058 112),Z3773,(R (R (R Z7098 u35 35) u83 83) u99 99)⟩,⟨Z1122,Z2343,Z4915,(R (R Z7454 u35 35) u99 99)⟩,⟨(R u32 Z1419 32),(R u119 Z2833 119),Z5270,(R (R (R Z7735 u35 35) u99 99) u116 116)⟩,⟨(R u96 Z1644 96),Z3420,(R (R (R Z6416 u35 35) u83 83) u99 99),(R u96 Z1644 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13222 ok13222)
