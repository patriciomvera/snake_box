import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s11645 : Store4 := (node (node (node (node (node (lf 1122313) (lf 1468229559387799623) (lf 17114783935) (lf 78070828679182)) (node (lf 120409073901723) (lf 47834326425623) (lf 3408225) (lf 135247849734166)) (node (lf 1062952877965025450) (lf 17114587295) (lf 102265856147496) (lf 127550328815666)) (node (lf 67623924883483) (lf 8255332403) (lf 74772293885960) (lf 67623924883483))) (node (node (lf 112161730035853) (lf 44535388921925) (lf 3490065) (lf 765693306016710676)) (node (lf 86441664369572614550765582) (lf 14564368537) (lf 3457393) (lf 84667898839066)) (node (lf 7583703081) (lf 7047274567) (lf 112162266251316) (lf 1126027458379579460)) (node (lf 8389107765) (lf 139654621749462) (lf 93461844148257) (lf 8389107765))) (node (node (lf 679957) (lf 7583965201) (lf 3309867) (lf 1098959680724058132)) (node (lf 12282355881) (lf 6241869909) (lf 3383707) (lf 134148203888676)) (node (lf 1482805) (lf 1941613) (lf 116561655005256) (lf 1482805)) (node (lf 4228341791) (lf 69827377979483) (lf 74771488604168) (lf 4228341791))) (node (node (lf 116560313385109) (lf 64327135158341) (lf 3162439) (lf 4966465558)) (node (lf 1342130966965354539) (lf 16980353181) (lf 109961632350236) (lf 4698177586)) (node (lf 3825639449) (lf 17047339182) (lf 138552827412566) (lf 3825639449)) (node (lf 516129) (lf 139105067245757) (lf 1044912086343401484) (lf 516129)))) (node (node (node (lf 92369178460297) (lf 40136939708425) (lf 2105597) (lf 693635708220522516)) (node (lf 119859250970779) (lf 135254830153943) (lf 3539297) (lf 84667361689626)) (node (lf 11879702671) (lf 1827037) (lf 119858042454056) (lf 137447141425202)) (node (lf 138001528610987) (lf 68727329169461) (lf 81368424128532) (lf 138001528610987))) (node (node (lf 1216014783430656015) (lf 130306155323533) (lf 3490077) (lf 81369363791892)) (node (lf 270367) (lf 51133398278219) (lf 3277175) (lf 5503336484)) (node (lf 16174686383) (lf 13282196226605860044840) (lf 139650057355316) (lf 134148203888710)) (node (lf 12685107373) (lf 66528440393833) (lf 17247649842) (lf 12685107373))) (node (node (lf 417819) (lf 14027448465) (lf 3424565) (lf 1098959680724156436)) (node (lf 1491118) (lf 6241820749) (lf 109960827043856) (lf 93463454826538)) (node (lf 64324987297813) (lf 139104396091597) (lf 139651399532616) (lf 64324987297813)) (node (lf 8523341855) (lf 67627683373115) (lf 74771354501128) (lf 8523341855))) (node (node (lf 84628054252200188107210772) (lf 64327672045637) (lf 3162443) (lf 134148203626518)) (node (lf 12483674283) (lf 8523604059) (lf 119857237147676) (lf 134148203774002)) (node (lf 12416639129) (lf 16175177961) (lf 138554572243056) (lf 12416639129)) (node (lf 1564857) (lf 9445872513900345000124) (lf 76971317166092) (lf 1564857)))) (node (node (node (lf 1155085) (lf 57729259970569) (lf 3252619) (lf 693635711039127572)) (node (lf 86322065875085) (lf 5973401673) (lf 3309923) (lf 84666959151130)) (node (lf 12819226767) (lf 1810641) (lf 116559775957036) (lf 1126034055449444402)) (node (lf 1126004373065261226) (lf 138555110105268) (lf 93461307203606) (lf 1126004373065261226))) (node (node (lf 113261375897743) (lf 1695823) (lf 3227941) (lf 81368558632980)) (node (lf 1319071) (lf 67626072694811) (lf 3375485) (lf 4698177572)) (node (lf 11879653521) (lf 136355549880520) (lf 139650191573046) (lf 1126027458379579474)) (node (lf 12685058205) (lf 136905641238745) (lf 8657715268) (lf 12685058205))) (node (node (lf 5704458261) (lf 16174948497) (lf 3440961) (lf 84665750994966)) (node (lf 11879653513) (lf 6241755165) (lf 139647641436176) (lf 1107978974740758570)) (node (lf 134153036562613) (lf 138554573168812) (lf 138552156323916) (lf 134153036562613)) (node (lf 17114325179) (lf 138555311210682) (lf 1044909887320375304) (lf 17114325179))) (node (node (lf 972878685320454292) (lf 134704738771093) (lf 3342667) (lf 5503483926)) (node (lf 59927477723179) (lf 8523603999) (lf 102265185058846) (lf 127550328717362)) (node (lf 16711622837) (lf 7986913395) (lf 8043591149838238384156) (lf 16711622837)) (node (lf 9445588753034933305504) (lf 14093889002893577273406) (lf 1107962482066341900) (lf 9445588753034933305504)))) (node (node (node (lf 112711552868493) (lf 1486246156383649867) (lf 3514795) (lf 81369363677204)) (node (lf 8117414157133615939724) (lf 16711885015) (lf 3178861) (lf 84667898822682)) (node (lf 1450033) (lf 942183) (lf 119858445107246) (lf 137447141359684)) (node (lf 4094124085) (lf 113039213253971786519461942) (lf 8657600534) (lf 4094124085))) (node (node (lf 7674638256168252850312) (lf 5436465225) (lf 3424553) (lf 1098959680724041748)) (node (lf 29140078370853) (lf 122060556427418) (lf 3473789) (lf 134148203773988)) (node (lf 3959857203) (lf 7315742763) (lf 117660227125306) (lf 3959857203)) (node (lf 16980091037) (lf 9445854497302812229816) (lf 134148203888673) (lf 16980091037))) (node (node (lf 46732801155093) (lf 7718215763) (lf 3195205) (lf 93461844148246)) (node (lf 15637749897) (lf 14832804045) (lf 116558433779736) (lf 1098971775351947306)) (node (lf 16577454263) (lf 17114734767) (lf 119860995244116) (lf 16577454263)) (node (lf 12819226783) (lf 114852675792889672658288700) (lf 74772294172680) (lf 12819226783))) (node (node (lf 50029859676187) (lf 134154915848340) (lf 3359067) (lf 127550328750102)) (node (lf 130303739125901) (lf 14967070879) (lf 117658348077086) (lf 127550328750130)) (node (lf 1531963) (lf 8255365235) (lf 6862999530218191224862) (lf 1531963)) (node (lf 178126521466949) (lf 17114816735) (lf 1062926485121810444) (lf 178126521466949))))) (node (node (node (node (lf 22541666230281) (lf 1646665) (lf 1056895) (lf 78069889269774)) (node (lf 102265185861787) (lf 65426781003799) (lf 3440993) (lf 137447141425174)) (node (lf 1433647) (lf 778333) (lf 109962437656616) (lf 129749620506674)) (node (lf 103916399583387) (lf 7718199347) (lf 74775448403976) (lf 103916399583387))) (node (node (lf 1171471) (lf 59928551710789) (lf 3408153) (lf 9002776801278559600660)) (node (lf 105014032031887) (lf 16711885001) (lf 3482023) (lf 1125984577425817626)) (node (lf 7583703057) (lf 7986798663) (lf 116560312827956) (lf 5503533126)) (node (lf 4094009373) (lf 139654621749430) (lf 93467146076202) (lf 4094009373))) (node (node (lf 221207) (lf 14027448525) (lf 3326251) (lf 1044916484390338580)) (node (lf 12215238824) (lf 6241869901) (lf 3408255) (lf 137447141425188)) (node (lf 29140480991253) (lf 13429788193594314408012) (lf 117661166649416) (lf 29140480991253)) (node (lf 8523341883) (lf 69827377979451) (lf 74772293910536) (lf 8523341883))) (node (node (lf 116560313417877) (lf 46734814781461) (lf 3211591) (lf 5503336470)) (node (lf 1342130966965370923) (lf 1826911) (lf 112160655638556) (lf 4966613042)) (node (lf 3825541145) (lf 1974385) (lf 139652339056726) (lf 3825541145)) (node (lf 1056831) (lf 139105067180221) (lf 6272586616372495335436) (lf 1056831)))) (node (node (node (lf 109961364504713) (lf 57729259986953) (lf 2105593) (lf 81367216078868)) (node (lf 85837127663781805736280084) (lf 14899937495) (lf 3162467) (lf 84667898560538)) (node (lf 1450159) (lf 1827033) (lf 102266124582956) (lf 1099005860212703282)) (node (lf 138001528610971) (lf 139104933028053) (lf 81372518072340) (lf 138001528610971))) (node (node (lf 113811198828687) (lf 130306960629901) (lf 3359007) (lf 1044916484390141972)) (node (lf 270365) (lf 52232909905995) (lf 3449251) (lf 129749620244516)) (node (lf 11879686313) (lf 13282196222757367775272) (lf 109963377180726) (lf 137447141425222)) (node (lf 12685107357) (lf 136905775554793) (lf 4698177569) (lf 12685107357))) (node (node (lf 679963) (lf 14027432137) (lf 3522871) (lf 1107966880113115156)) (node (lf 1384489) (lf 8389369941) (lf 112159850332176) (lf 93463991697450)) (node (lf 93091568025198314593337364) (lf 139104396091565) (lf 116561923440716) (lf 93091568025198314593337364)) (node (lf 12819325111) (lf 140204713140443) (lf 74771488718856) (lf 12819325111))) (node (node (lf 84628054252200188107194376) (lf 64327135043605) (lf 3195211) (lf 135247849472022)) (node (lf 1417261) (lf 6376087583) (lf 131951865233436) (lf 135247849619506)) (node (lf 16711622839) (lf 16175177937) (lf 139654889193596) (lf 16711622839)) (node (lf 1564849) (lf 9445872510601273245884) (lf 76970377756684) (lf 1564849)))) (node (node (node (lf 42333143965709) (lf 127557846040777) (lf 3350935) (lf 8559982885914686996500)) (node (lf 103914386186389) (lf 5973385289) (lf 3342691) (lf 84667898675226)) (node (lf 1564847) (lf 1777873) (lf 119858310889516) (lf 1126035154961088562)) (node (lf 1126003273486385306) (lf 136355885252788) (lf 3355713558) (lf 1126003273486385306))) (node (node (lf 82209907429036952849072136) (lf 43435743043599) (lf 3260709) (lf 81368827068436)) (node (lf 1319069) (lf 67626072629275) (lf 3391869) (lf 4966613028)) (node (lf 16174686377) (lf 136355549880488) (lf 109963645616186) (lf 1108019656671526994)) (node (lf 16980091061) (lf 136905641238713) (lf 134148203773985) (lf 16980091061))) (node (node (lf 5704687637) (lf 50033618231379) (lf 3473729) (lf 84667898478614)) (node (lf 15637815465) (lf 8389369885) (lf 86871619387416) (lf 1125993373518676010)) (node (lf 1499191) (lf 131957301805228) (lf 139651667968076) (lf 1499191)) (node (lf 12819292335) (lf 139654822838458) (lf 1062924286098292744) (lf 12819292335))) (node (node (lf 972878685320454280) (lf 134705007206549) (lf 3391829) (lf 5503500310)) (node (lf 59926403964941) (lf 14967070935) (lf 109961766567966) (lf 134148203790386)) (node (lf 12416524441) (lf 8255348851) (lf 7822338307344378200092) (lf 12416524441)) (node (lf 46734412161093) (lf 14093889002893308837950) (lf 1125976880844259340) (lf 46734412161093)))) (node (node (node (lf 112711552966797) (lf 1486246157188956235) (lf 3547567) (lf 1098959680723779604)) (node (lf 86441664234464075638292494) (lf 14564384921) (lf 3244397) (lf 1098962979258925082)) (node (lf 3288719405) (lf 942187) (lf 138550143057966) (lf 127550328815684)) (node (lf 4094124077) (lf 140204444672215) (lf 5503197206) (lf 4094124077))) (node (node (lf 7674638256168252833928) (lf 7583965263) (lf 3162411) (lf 81368827084820)) (node (lf 160531650773029) (lf 137453719216282) (lf 3506557) (lf 5503500324)) (node (lf 7717953587) (lf 8255266891) (lf 119859250413626) (lf 7717953587)) (node (lf 9298010295745849426076) (lf 9445854497302006923448) (lf 74770146312200) (lf 9298010295745849426076))) (node (node (lf 117108525703317) (lf 7718232147) (lf 3227973) (lf 93463991631894)) (node (lf 1044936280432255112) (lf 16980353237) (lf 139648178307096) (lf 93463991894058)) (node (lf 135252682408119) (lf 17047617742) (lf 138552693194836) (lf 135252682408119)) (node (lf 17114325167) (lf 114852675792889672121417788) (lf 76969169567756) (lf 17114325167))) (node (node (lf 50031738724379) (lf 134155184283796) (lf 3539291) (lf 127550328815638)) (node (lf 130304007577741) (lf 14967038159) (lf 119857371365406) (lf 134148203823154)) (node (lf 32439015923739) (lf 7986896979) (lf 8043591150937750011934) (lf 32439015923739)) (node (lf 1468220762757857351) (lf 17114816703) (lf 666610814739972110) (lf 1468220762757857351))))) (node (node (node (node (lf 1188989886728962057) (lf 48933166964805) (lf 1056893) (lf 78070828793870)) (node (lf 119857371906203) (lf 65426780905495) (lf 3490145) (lf 765696601867190298)) (node (lf 34637770743823) (lf 778321) (lf 112161460944936) (lf 134148203888690)) (node (lf 138001394393243) (lf 2007157) (lf 76971317141516) (lf 138001394393243))) (node (node (lf 25840603766799) (lf 42336231399437) (lf 3424537) (lf 81368424267796)) (node (lf 999903581619609754) (lf 16711884953) (lf 3506545) (lf 1098962979259039770)) (node (lf 11879702701) (lf 1908841) (lf 119858847760436) (lf 137447141359686)) (node (lf 8389107741) (lf 139654554370230) (lf 5503336481) (lf 8389107741))) (node (node (lf 417815) (lf 14027448521) (lf 3277107) (lf 1044916484390404116)) (node (lf 1425576) (lf 8389369947) (lf 3539327) (lf 93463052173354)) (node (lf 64324987412517) (lf 13429734148749316948012) (lf 119860189937736) (lf 64324987412517)) (node (lf 8523341879) (lf 68727731871803) (lf 1044909887320260616) (lf 8523341879))) (node (node (lf 47830836387863) (lf 64327135158293) (lf 3227975) (lf 127550328553494)) (node (lf 11678351531) (lf 6376087639) (lf 116558702215196) (lf 5503483954)) (node (lf 12416639157) (lf 13577380161132188991536) (lf 138553095848026) (lf 12416639157)) (node (lf 96718788214909369626001440) (lf 139104664527069) (lf 693631311784656908) (lf 96718788214909369626001440)))) (node (node (node (lf 109962438246537) (lf 57729796874309) (lf 2105585) (lf 81369363562516)) (node (lf 85837127663781805736280076) (lf 1777753) (lf 3195235) (lf 1098962979258662938)) (node (lf 11745452175) (lf 1827025) (lf 109962706092076) (lf 1108013059601662002)) (node (lf 138001260044443) (lf 139104933028021) (lf 81369363652628) (lf 138001260044443))) (node (node (lf 95668115996815) (lf 129757137731789) (lf 3522847) (lf 1098959680723894292)) (node (lf 270361) (lf 67626072694859) (lf 3187075) (lf 134148203626532)) (node (lf 11879686289) (lf 136905372803241) (lf 119858981978166) (lf 137447141425226)) (node (lf 16980091067) (lf 136905775554777) (lf 8657616964) (lf 16980091067))) (node (node (lf 679987) (lf 14027432081) (lf 3350935) (lf 9003056024455457079316)) (node (lf 57727112224777) (lf 6241820701) (lf 117657408552976) (lf 1044928579018047530)) (node (lf 93091568025198314593222676) (lf 132507057627309) (lf 117661435084876) (lf 93091568025198314593222676)) (node (lf 12819325103) (lf 139654890217690) (lf 74771757154312) (lf 12819325103))) (node (node (lf 101715094446217) (lf 102762974726248130400632852) (lf 3244363) (lf 137447141163030)) (node (lf 24741897609229) (lf 8523604055) (lf 138548935098396) (lf 4966629426)) (node (lf 12416622761) (lf 16175177905) (lf 6641539521041959993372) (lf 12416622761)) (node (lf 1548473) (lf 2089087) (lf 76971317280780) (lf 1548473)))) (node (node (node (lf 42334217805837) (lf 118761216090248) (lf 3416479) (lf 9002704743684521541652)) (node (lf 103914386186381) (lf 5973385241) (lf 3211625) (lf 1098962979258777626)) (node (lf 1433743) (lf 9445732885817342951584) (lf 109962840309806) (lf 5503500356)) (node (lf 1126004372998013082) (lf 138554908508340) (lf 10804936726) (lf 1126004372998013082))) (node (node (lf 79724190736521) (lf 14966972559) (lf 3309861) (lf 81369363939348)) (node (lf 1319065) (lf 104576584825608357357961242) (lf 3416479) (lf 5503483940)) (node (lf 16174686353) (lf 131957033337000) (lf 112162668904506) (lf 1126034055449444434)) (node (lf 12684992669) (lf 136905641107641) (lf 5503500321) (lf 12684992669))) (node (node (lf 29139004497941) (lf 5839167571) (lf 3522881) (lf 3355738134)) (node (lf 12416524425) (lf 14832853205) (lf 109961363914776) (lf 93463991844906)) (node (lf 11437512784544570728498) (lf 138554371571884) (lf 116562057658446) (lf 11437512784544570728498)) (node (lf 12819292319) (lf 2072701) (lf 1098953083654127624) (lf 12819292319))) (node (node (lf 1269787) (lf 134155184308437) (lf 3424597) (lf 127550328717334)) (node (lf 130304007577771) (lf 14967070927) (lf 112160789856286) (lf 135247849635890)) (node (lf 16711622825) (lf 7852679251) (lf 8043699236229295472668) (lf 16711622825)) (node (lf 178125984563269) (lf 17114816759) (lf 76971317428236) (lf 178125984563269)))) (node (node (node (lf 94568470151309) (lf 1486246157188972619) (lf 3293449) (lf 765693305077186580)) (node (lf 86441664369572614550798358) (lf 14564368585) (lf 3285391) (lf 1125984577425801242)) (node (lf 3288719401) (lf 194621209395302) (lf 102266661453876) (lf 134148203888708)) (node (lf 8389107771) (lf 140204444672183) (lf 10805198870) (lf 8389107771))) (node (node (lf 188437) (lf 5436448841) (lf 3244331) (lf 81369363955732)) (node (lf 160532187643941) (lf 137453853434010) (lf 3539325) (lf 5503533092)) (node (lf 7718002739) (lf 8255266859) (lf 138550948364346) (lf 7718002739)) (node (lf 1564735) (lf 9445854496202495295672) (lf 74772293795848) (lf 1564735))) (node (node (lf 98966516727957) (lf 7718264915) (lf 3293509) (lf 4563812374)) (node (lf 1400875) (lf 16980353229) (lf 98966515908636) (lf 1098971775352061994)) (node (lf 3825655861) (lf 17047617710) (lf 139652204838996) (lf 3825655861)) (node (lf 17114325151) (lf 114852675792886373586534460) (lf 76970511745036) (lf 17114325151))) (node (node (lf 50031738740763) (lf 1761367) (lf 3318163) (lf 129749620506646)) (node (lf 130304812884109) (lf 17114587351) (lf 139648580960286) (lf 135247849668658)) (node (lf 67623924949035) (lf 7986896947) (lf 8043618184630142189620) (lf 67623924949035)) (node (lf 1468229558850879559) (lf 140204578693311) (lf 8559955861018387841038) (lf 1468229558850879559))))) (node (node (node (node (lf 92919001391241) (lf 57729259987013) (lf 1056881) (lf 78070828908558)) (node (lf 119859250954395) (lf 103367511432038939215151126) (lf 3514795) (lf 84665751076890)) (node (lf 11879702699) (lf 106390194915959185433296928) (lf 116559507521576) (lf 135247849734194)) (node (lf 105015911211163) (lf 68727597867061) (lf 76974471659532) (lf 105015911211163))) (node (node (lf 1216014782356914191) (lf 59928551710733) (lf 3391773) (lf 81368558485524)) (node (lf 999903581619609742) (lf 1794139) (lf 3252619) (lf 4563812388)) (node (lf 11879702697) (lf 62129453998121) (lf 138550545711156) (lf 127550328815686)) (node (lf 12685107381) (lf 2039929) (lf 10805198898) (lf 12685107381))) (node (node (lf 679959) (lf 16174948559) (lf 3391797) (lf 1062930883168321556)) (node (lf 1491112) (lf 6241869853) (lf 102264245534736) (lf 93463186391082)) (node (lf 64324987412501) (lf 13429788191944845393964) (lf 138551887888456) (lf 64324987412501)) (node (lf 8523341871) (lf 69827243499579) (lf 765686706799460360) (lf 8523341871))) (node (node (lf 47832447000599) (lf 64327403610181) (lf 3293511) (lf 129749620244502)) (node (lf 12483657899) (lf 6376087631) (lf 117658213859356) (lf 127550328700978)) (node (lf 12416639145) (lf 13577380161131920359472) (lf 139652607492186) (lf 12416639145)) (node (lf 1564861) (lf 139104664527037) (lf 9224065668171392303116) (lf 1564861)))) (node (node (node (lf 109962438312073) (lf 44535120437257) (lf 3187075) (lf 693635709831168020)) (node (lf 85837127663781805736230924) (lf 5973401685) (lf 3228003) (lf 1125984577425539098)) (node (lf 1433771) (lf 1810649) (lf 112161729380396) (lf 1108019656671526962)) (node (lf 855787295844155546) (lf 138555110105300) (lf 1098959680723755028) (lf 855787295844155546))) (node (node (lf 113261375783055) (lf 120960239378572) (lf 3178789) (lf 1125981278890770452)) (node (lf 270353) (lf 50033349713947) (lf 3219847) (lf 135247849472036)) (node (lf 16174686381) (lf 136904835670185) (lf 138550679928886) (lf 1099005860212703314)) (node (lf 12685058221) (lf 136905775325369) (lf 5503483937) (lf 12685058221))) (node (node (lf 1220629) (lf 16174948553) (lf 3375425) (lf 9224470996535902896148)) (node (lf 10920940896786848227336) (lf 8389369933) (lf 138548129792016) (lf 1098971775351799850)) (node (lf 103366442524820) (lf 138554573168844) (lf 119860458373196) (lf 103366442524820)) (node (lf 12819325087) (lf 139654890217658) (lf 74772294025224) (lf 12819325087))) (node (node (lf 119307280490633) (lf 102762974726248130400518164) (lf 3293515) (lf 4698177558)) (node (lf 59926403964965) (lf 6376054815) (lf 139648446742556) (lf 5503500338)) (node (lf 12416622745) (lf 9445818463007429755056) (lf 6862999529118679597084) (lf 12416622745)) (node (lf 1548465) (lf 115457138711704186634616894) (lf 1098955282677383180) (lf 1548465)))) (node (node (node (lf 112710479126669) (lf 58829174317131) (lf 3482023) (lf 81368424153108)) (node (lf 8117414157133615939732) (lf 14564384981) (lf 3342697) (lf 84667361951770)) (node (lf 12819226767) (lf 876647) (lf 112161863598126) (lf 5503533124)) (node (lf 1548349) (lf 2023543) (lf 17247387670) (lf 1548349))) (node (node (lf 7674638256168252850316) (lf 122059751022734) (lf 3326245) (lf 1044916484390289428)) (node (lf 1319057) (lf 137453853442267) (lf 3441021) (lf 127550328700964)) (node (lf 32439284441139) (lf 7315742795) (lf 116560715481146) (lf 1126035154961088594)) (node (lf 16980091053) (lf 9445854497302812360888) (lf 8657715270) (lf 16980091053))) (node (node (lf 46731190542357) (lf 6107603027) (lf 3178821) (lf 5503221782)) (node (lf 15637881001) (lf 14832853197) (lf 112160387203096) (lf 1044928579018194986)) (node (lf 16577405111) (lf 17114734799) (lf 117661971955796) (lf 16577405111)) (node (lf 17114325175) (lf 114852675792889672658419804) (lf 1107960283043086344) (lf 17114325175))) (node (node (lf 32437673631771) (lf 120960776315028) (lf 3424599) (lf 5503533078)) (node (lf 130304812884139) (lf 17114587355) (lf 116558836432926) (lf 5503533106)) (node (lf 16711622809) (lf 7852679219) (lf 8043735265026314502172) (lf 16711622809)) (node (lf 178126521434181) (lf 140204578889919) (lf 1044912086343893004) (lf 178126521434181)))) (node (node (node (lf 112160656195725) (lf 1679437) (lf 3326223) (lf 765693305211404308)) (node (lf 86441664369572614550798350) (lf 16711885013) (lf 3408241) (lf 84667361968154)) (node (lf 3288670225) (lf 7986815079) (lf 109963242962996) (lf 137447141425220)) (node (lf 4094074925) (lf 136905775308983) (lf 17247649814) (lf 4094074925))) (node (node (lf 417813) (lf 7583965257) (lf 3260715) (lf 1044916484390305812)) (node (lf 160532187676709) (lf 1810525) (lf 3359103) (lf 137447141359652)) (node (lf 11289920815357227335731) (lf 7181262891) (lf 112163608428616) (lf 11289920815357227335731)) (node (lf 4228341807) (lf 2056315) (lf 74771354386440) (lf 4228341807))) (node (node (lf 116558702772373) (lf 1744981) (lf 3342661) (lf 4698030102)) (node (lf 1342130966160048171) (lf 14832738461) (lf 102265050841116) (lf 1125993373518938154)) (node (lf 3825639465) (lf 16107815086) (lf 119861129461846) (lf 3825639465)) (node (lf 516153) (lf 139105067245805) (lf 76971317051404) (lf 516153))) (node (node (lf 120409073885339) (lf 65426781003847) (lf 3375457) (lf 134148203888662)) (node (lf 846773498580123788) (lf 14966972575) (lf 98967321215016) (lf 137447141359666)) (node (lf 67623924949019) (lf 8255332435) (lf 8043735291414593568844) (lf 67623924949019)) (node (lf 1468229559387750471) (lf 17114783967) (lf 78068681195534) (lf 1468229559387750471))))))
set_option maxRecDepth 524288 in
private def p11645 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8e61198218841f09fc0ff4121889e0fc2079c46908ae1cfa078c16b077102d609080b50d6a03c4247831d0e9e1cec236843908ba08c407985e90d7608cc30281150e82170c104859681e3048419186ba819f080c06584a0816b03bc1df80f1041e033c19180b50472122a067c32501de16dc2da871504461c4c249843108b602fc05d81f9019e0e2420742398e9a02fc0a286e481e303bc107823f064a03bc1df85b70b6a1c54111848309261204389843108b6086c1018239017e02ec0fc82e70196033c160829308320cd421d84bb06c6110c078420f81de083c11fc32308a5083e07783bf0e4e0c7c05a8714837f011433940df882210c204ec2eb0139033e149815f044603bc07080df033206fc11f811d08d2033c10c821b041e0b9c1608454816b088c247831d091611b421c845d0e9a086c1a3834503ea07e405f80bb058206841c480b4853b093c14e8212824304842554283863a08cc2164121824211f212ac0470cb9048607784a704aa0c8c24083250e7a048211dc10b01a7034c062412184360aa40778481043208c421f8153077e124c21880bb017e032c062810301be10ec2218345068e0d8c090823b03420e641b38387093d0956141827f01de128c337849304a9128e111828304fe19ba229c48f0946122a193c481064d0d0e023865e81e30d141a180f107b108fe0df874d08ae110c05f80bb03ea0d140cc815f023a08fc229425588b609540fc474f844612d205ac0b5093f0f64259849e8e27088c0fa849308b5095e0fc8257043503ce07982270e260a9c10d471381c20d1c0bc87128cab12f432a473d84460134370473781920314051867582ce056a25ec185097919561e983d107f60f840f844c1849a00e225ec18b03e112be1528060894f129c23e84ab809a1952123c24702660dba23ec48b0e9a03bc247873b08f9129e18f8323008e19d2251c73b0e9a11f224dc1150189124e39d846d0872037c10c83450206122221fc0c9018e040c06580df07db1d3c05d439986be0d6c08183ed01be0e64249843e888310d4220847c892b088c248c7490431120e07782230432120623484710e9a11fe209847d8176037c065810301890f561ea8363068511e60488086840308cc10044298122018a04ec0a90139023e055808e852b0a542144473815612f20e0c4050381102e2058472880f05b4251432f88160cba045c0ab01150fbe20183ee87e3100c1f84365880e0d92035c0ad00d501a6056806887b310141ec43dd880a0f721ebc40507ad107623e841c88ef12ac23b4475895611d2228c4c108f110e6253849a881b12bc24a431d89220c72183c483060d1026240830687d711fc183409b8152026a019c0af00650b2e0d082ca8167092c206403b816e00ea01cc0b70071025e0598096806f02dc01b40a78162029a052c0b101490c9e19f821a816b101c1934071816a01c21f4c40907d50ef620583bc8777102c1dd43b988160ee21dbc40b076d094620483e883cb02dc1284099836a0262067c0cf03ca114425584388e270f541e8448986c608c41af445583ca0c1c24484548cab011c32a45a98b3e16a438983830e6d16a61bf83810e0d167e1bd837d06f21c222cbc22303e910be21780ba8917122c18e44ad8b3e16a4023859688d711ac10e44a9821a0322252c75f03f912763ae81f4889b09840fb441f889a107a249c49d0951123607780e088f702fc217c31d095a10ba216c43d040110ae249831c87b7123418e43c5840e07d217ec31d0e7a07f2144c2fd05110946128813500710d9e2038366838306941ed409f858a101417580a9033a0f1403e81c1013e0f6a050c3070856028204ec09d056a11ec21642cb880a0b2c1c483dc890f04340744427884e07da214c057059a1d82210c4a5090e1082047c2d3011e10a41ee44bd85a606941ee808b085312ec2438428813f12f404f841b883610b23b0c0ad0ec110962558424890b11440f2444b8836112a046c4850119023e0d2808e885710ac23f447b883611ea215c4c108551d860358423011d1d6e0fa875b01791ce639e831c896b0c7439c8218894307d4213c75b0175108e21384b50845105e20b84a08ebf07dc3aec45708c112ce25a84b28eb710d422ec47d08b912b6256848a88e70cb41de426f860e11cc1374415860e10541f74447860e0fcc20ac6c308fd053620a8447029912fe25f84c109611d6605981ab039607c2206c2d9045d0dbe206836e889f113c0f2448988361222242c307084e12d4240409981660b7c00d809888e7120425a84728833106424283068eaf0c2c11b444f889e1b0e26084be8d7f1b0c15786be865f0cbc1de4755825606bc07f444989561122251c1af025607c224cc1cb031d0a8602e8063054201ce05a807288cf0fd41d243f388060fca229c40706ce079425084a308a5110e2568498881f10ec2078499068d10f623e84668823104421e44138826110a3a9c46b03f91d2e3a5831c88db129c2364437882610da3a8c0bf0e9f10ec3a6c4ad085d1ce639c846c888b1274222474b892211bc10e47498e8607d2237c47d08dd11ae231846a8e8f086c3a2c1f90e8711a422bc4ad08ad1d0601a802e8e7f088c0fc473d891a118e2578462887b10f4070473b894e10f2247c48f06391ce6253848e8b3f0134022859e864f08fc090832706cd) (ReplayFast.packedGroup 6 0xee124803a82470b1405680590712048a218c5c1086216fa256c4ad0b92172c10385d0895b12b410582110dc1181609b860a8bcb18f40268626827319ac023870681c304e407045a58b4a1ad4360826b0c3115f62be86d504ca18722f0c7130db116e630a81430d2916ce2d9814302921c2a2d9c64d028a18aa183c62f028a193a13dc2630e0909b60c0817d0bc9048e1728253051e09b41834033824600ca06ac209046609ea068c0d101aa07c2170c2e10372025a2d7c1a703e116462c8875c8b4f164434545a18b221d620b2c59102c908ae2c8822a89271644249459b8b22197a05bc591016d0aa62c882a88877164421d442f8b2210ba203c591080d0c562c8831483e316440f840198032181206fc0ed01be166a2cec207070d039608780e48b2b03b420845918b22013402385948b23167402285a6895f0a7c25740f1854603c2093c0c7024e03222c7c0d10212031201dc131007512fe0be868687b3057409b814a87870bb41e183ef097e0f622c6c58d0d3e1784391458d8b1a1cac15986a08b1b0abc15686a28b130934117412d825a03fa2b6c56d0b5e163413585b88adb15b42c482650b6515b613082630b1d10762d080450b2105a60b4841c82cb05942b6469787be12141e782f705aa0ae2345c2d505ee0c52344c6890d160abc15887188d171c7c15987168d131a7434c82ad0d2d1316262868f0d160ab434444c58d7e0acc15886bc805f00b4398802e86030c04052444b889613123aec1d3025207c20dbc36906a60d3c0db82db04a11d6616a829705e60c5235dc7550669086e112821a849f093c1a7467582ca05ac1c8462181060be4043457d84c21882010c09100410cae190832a881f100c207408f880a023a254c3830d75121e048808282df05bc0a84039895200e424380b1039619d224fc30b057104361ef83cc81630434058857d093d1d4e06c80c6893f00e40868111093d1d461ef83548223056408880c88e4b0eac1c745e185621c922eec5dd040e17823a7c3df069d060e07b818301cd1d0e1b483348e5b0f7c1ca46df8e5a1b6c19d86de8e5b0cf419f872c868b0d1405d4493821e124a20dc41b09890e4e1d583928e830eac1d0473d8e0e0dc4382422b845208aa079c0f3084518861358620816b0dec05a401f806a007a39ac16b077911ae119846b040111d606c849a84db11d413643c586420f120ffc32103fd1cc617f80a4878b0f14245471384c61c4a393c26304c21932311c1450286188a389c2610c450f1622b83c48d770ddc1c087348d731c041c08730888303bc22045c58192059c062457d82ae0322218c2070b89033e10481fc8013033c004434588620d122bdc261084d07fe131820703ee1d7414081fe89830c24187828a845708ac18a44398122017a010c01d09820082080c1af020106c60a881b100bd107614d8072800b033405e8005083a10d2061c0d7018510260548408886310e4218457982b215be08980c88adb072c0f84331819219d4062407d8ade01f42b6807b0af501f603e83308adf15bc2be80790af119be0e680c883b30fd41e640a783b2029a32fc0fd01f607c232ec0450c01186e10481f68c2f0cfc10e427b83ee1d0c10e420f83ee1d74107427984f60c3c13c448d81de1d4424645ff808e17fa204c4030811120618b8480800702bc00145718396056a207c0a9081d0236168808c89430cdc3a744938942032205ac3370169023e0d2808e850b0c8c1424423866e108a107c323041d11ce2028472884b05d42124219867e08620e0c2d30381102e0ba840a865f0a8c197447782ee124a038c17700e10af61b4833285770af418482ba850b0a140ff4425853e102a198c0770ae1058e1b4835c8007058c001429587560cc208fc3ab066501ae0b082948007000c08f842500d50a1e1838477050d16962d2861b04c61ae22d2c26104ca185a2cdc0ed0175164e2cd804d008e164a2cdc59b008a169232ac2f3051500e608680c4801f003c01c4605825a00ea246c3390919104618d84108bd706bc0a745e9836e049407f4483862e120a242c3df07a1085e18b81f5042e07f2212c4250909170e0b480c682db05b40b280c686cf048c1208366848b091411b45b782520dba2dac22503e912f608a80c8895b1bc410486e687470e8c1d282990779129e06c80c48947043c1cc44a1818a03a407281cb02ce02da24fc0e9016e0392095c2ff06020d8205bc12b035207c2058c0b701620434016449d87ea0e82123c35d06c2091c062442384460862197c175065d01c6152807080d3108c0344493854a0ef207cc10f01f1123e1b4847d03b60d6a23ec36906bd116e010801f025a00e222ac36906a5114e06b844f82ae031a154c4ad055110ee2568654885f12b425e4407895a101a216c4ad0eb10c56256831483e312b40f8419582fa060430741938326079c0ca441581ea0392208c0df017d103e17881c90829102617881c908a90fc601a800a86f30de418e43ed812200821c3c32103f90bf610382fc834708cc1c3408d8156068c00a808c87d3052405e40f981f203921dcc3ed01c10ea6259840887330634074423f863e08fa1c3c75304310d1e076842e8657081c24e81fc85fb0c8417e42eb82d60eea051c0a3022200c2173c36f03de0fa2154c1af024a07c211fc3a90655089e11382230bd5)) (q (ReplayFast.packedGroup 6 0x166270808f0a8d00561d183b68007000c0d6801502ea04cc0f88057839619ba00ac003035a031c0b585910189000e00a8057015a000c18a83e50b6e0312001c0ad00f20054046805900ae01f4073821302a2019c006813506de0f7c00186e70d6e1b5c390817d0a16147405c8500800702b400a80570426019c006813506de0f7c04d83bb07fe0fec046800300f201f40a880c703a607541b082f50112019428c85250a12153c289855909f6159c08e819f02be08f416482930811019e00a80ad070a01e4046805900ae000c0a884ad022e046c033843082370b8c08d804d0bb1046e066820b0a0e13fc28285ab0b5a050c1374117809a1c6a04dc01500ae026a056c01500ae026c1de408d87160b6c13a407985ba08b202cc01500ae026c1de8059002a0dbc1f2831507be0f9c0a8800300ae01f403c83bb07f60ffc046859103aa0d8417a8089098a153c0f98558811b0054063805782ea04cc20583bb07f6044c02b80c880fb04bc1a5836e80f301e403e80b90a4607cc290407d8a2207cc28740798a0e07cc28240678416084435840658d12081c2c6400f8a4a14ec09b852c80070054001800f0816031a007c003018e05d4099856f07f5000e00a821302a2147c299819902d60bac1de835b073a0e7c2a085490a86070c14780570006003c02cc1290189003e0a8851f00ae140c0af839f0a860e742a482ed070a0e5c1b7834b0a1a0fcc03880b90986013c0a640038426140c2a4840309aa016400184c9026a003c1b783fb022e0f941b082350629015e0b5813302b20fea00ac151061e0c2c14c829f054a0a8c257807d076a06e400a85430a82135429980ad02c201640328057026603041b783fb0a2a0d2c1ef81bd03ae143415b854902361514176812080cb13542a180650a55005603e801502910196033860480af0ed40a34015837201f41da8151095e0a8c152829f05320a34185830f02660dbc1fd834906960f7c07382b701b6044c06481d703aa0d84044837105c20fc402b851109ca13dc2a585370ab2005403c826c80af02342a7854d09ae13d428784e30a6a01ec0b080650336015a046c089047a07cc34484fb0abe144c29d856709d2100c04641b980fa0ed4151829f06160c3c0a8851f0a460524099836f07f60d241ef8521056e07cc089852501921a240cac1d5011105261da80c7028f031409481d307f501f603e83b702ea026e0b580c680fb054425782a3054a0a7c14c830f075a0ebc04d807d0372051a03ec09b061e0b9c1a580e7061601f40a3c3f504a101f60f383e3056e01f204dc30f05ce0d2c07383490616026c12882b703ce06e403ec087014a01dc0a3807d0b6605240ca83ef0c46155c36382810d9505260a482cd0c1505260a181490cd106560ca814302921c1437981ff0dd106562f2830706f206541408538828f051c30780450c11026e187830b07a60ae403a83bf07460e5c14683e30b220d841b8836d004607c40de81d5013602a405684d281430a34185830f072e0efc09981f107ea119c0de81d3039607541b083d306e20ae42c9802300ea026e04d80a10ac60bbc27e40a1860a0c0c20782ed09f1026e17f84470142155c27b855d01361362223c54309e6152404d84d481430b2411e81f30836158c27e84db00ca1664050441b8806111a17fc54d09ae13d42a9809b80ca0bfc20d809a82a306cc0a8422d869208b21fdc36f050b0f9c0f8416d850a10f40b6426f847a0b241374177854a05dc1dd43ef8afa178436e438d8c5218b4130862486f3186432481450c5105460b8838d02a10bfe0e483ee839b0c34189828a82db0c8c1bc4127824e03240b681cc814f0fec1e7402b85fe00ac0534413880205641d143c58226091c0eb80c883470cdc0d1437186261d5a0b2c1a702c90d4e1b88352875308cc0fe437786fa0ddc39940e1809a011432b804d008a0b34070865b0752128c34143a9808a0134070865b0ce615cc1c083a907b6118c01c86010cee19c4119859c87530cec33b40e1809a01141d4857501c10ea6026804507020ea434140e1809a0114339803f0c1a15cc166842b08260f14070847a878b03ac07685df07da087c1e28670875301340228673007e1834166813d02760ddc24684110cfe19f407580ed0ea2177c10f8091003a19c433b832b075208cc2de80350c0115d619f86768ae7013402283210ce508961128490836306c403044bf8092112e0228652884307dc0fc82250bb9068e11181a281bf05f406f43a9842203343ad4367808a19da1a9c32306390a6e14d805e859b0114024804d0ca5022e022860c80d304cc0b381f080af015c166806901150b4e1fa835c8243100c0cc83c7024105561f7844b02a909b62f1826d0bcd09e61a785e906a5051e027827905a61a6434d82650a46051c34842d3809e0b4c13c836704d6148c0a386868713072c05b43678d1a0b4e027827905a60d9c35282630b72148a1b3c14904d6148a169c2790c221a6434d81c18292099429140778106131429d84fb09d201dc34784bf0d0900ce1b38421006502ae05582d307520702137c29303e609ba1adc38b07790b1e163835b0ae60b042ba435b85860b242bb42c7859a0b44163857e84a7094c1728286811b01dc177808c848305dc15280728033093400c4033848200ca0e6c1a7039a07c2162c36906b5) (ReplayFast.packedGroup 6 0x99c10281f680ef069c24c406788fa1154118806680e30344062406b8d52011432b4067843e0862032c1730b85018e031870905661bda031c2af05621bfa030c37506fe1c42009c2230e7e07d412f8203002501760a2805c80bf0e441ca829f05d5017606680bc801b0a3c006405b8d2e000200ec3850039000e196800280b30e0c1bb405582ce0e22027c339088100de1d5838f03660e4a019c107082900be06b83b3066500960e685a080470a5c14d401d871a099413586e4803709c42f5401787c60f3a006c2c104a500063968025035e0f7c1c781710002003400e8023002e09f4017812f01f60d3c00d803303b20eea019c30f062608ba017c17103e205940e8810d074a0eec187849e80470f441e782f705720c3c1fa83ba803b0074125824e802f0f7c396838f02e2009400081af002e073c0f8812f069e0c0402a401787be1cb41c78025002e05c42f5401b85ae0ae4186822e802f00341ef872d071e05c40128017000206bc1c2818f093207ac0e880ff021a006c04c822900be00dc1d281768037013c00d82990ca9006e27c854d0ac2155c2a1856301520bc4202826e801b0da41ef872d071e05c4012800d002f06bc07a81f103120f3c03080e8801b0f7c1c783b100020094396817107be0d3c0d78017025a003200bc59b01f608ac24782f5002d00360d780ff0eaa07ac092833506ba11f41fc802f048900063968025035e0f7c1c7817106820e141df807500b20d3c02d805d00c20e64031800d00360c941d883350b3607c410a822f025a046400082bf06120b7c23e85eb048a013c011803307ae11cc25c84eb082e0d92019c5690066133a031c1af0036101a030c1db055100361ef838f0e5a05c401281af00b20d3c02d805d003a0e6400d859b045e0b7c096800c803707ac0e881dd01fe006c041405d87be0f3c086818b05ae166c117405b87be0e3c3968171004a06bc02c834f049a08a4125805b079e04340c6807f0eaa00362f5805f001a090202dc34f049608a4121831302e2016c154835e80b705c41fb81db07760e6435d405987be04bc21780a703e101561ef83cf021a0b5c17c8081057100961ef838f06a21cb40b8802500aa0f3c0eb839d02b501560d381cb0b2201a40624037853200dc086839b051100de16b82f3062900961ef83510e5a049c0648359079d00761518212802f043424283fd0b5d0056025865080271c941ea8294802305640ab81f08017024400e400787be0d42001c13306de05d40018011069a001c1ca8477076e0ef41978025061e0c2c1468299002a002c15b82b90142003e0c283ce8017018400581b5012e10b40ca81f080170e5c030839506820b1c02a800f0ada002c2b185490ad614a42a9856709b6101411e81228017002c00983f30836130c25980170596151c11e8550802f147c11e8520802706f40e181c9016e13c2007c5410a96156c2ae855909ee08f41e0840e800f04cc1b7801102ea000c12f829f053a10941dd8017001e0afc184827305aa009401b8175077601541cf8579000d002e17482f109f5001e038808502ea0eec0ec8397070a03ac065859b03e202dc06d819701ee002c0098077000e1a2405d8427086a019422e803d084219e202ac1d5016e021c052403782ea0a7c1dd8025001e13041d24025873a0d640644007870a05d41dd80db000e00941f8859b046e10040898360804b05d41dd81d9072e03ac06580370162044425e80ff016e0a2c1ce8197010e02942f2807700261a2421382070c8a190c15786128027159429d85670abe004c1e1400f82ea04cc008836f053e0a741dd8017084a0e14001831504ee013c02e800f000e036a007c3ff05c60d341a0817500aa00940cb81a9079e188415d800f0aa2138c2a7853500f611ca007c2bb072e08f4007839f0182164c02c81e300260b0c031841909760f7428d81c70ad5004e29d81c30acd003e11e82bb00b61014167801307ba07840ef84b70976106422480630a4a003c0a540638d1208142c6405b8ad614bc293853d0aca07140ae8137078e0552012c13303e2044c0124013859e016c26384df0026023a02dc19d07ba12c425b86c308920fcc29483d90a6100960de83ff05c60e5c1a0812b06c20bec17a83a50396164c02c85510996145c27a854f0a6a009404f405980b2137427484ed09ce13bc26f81a105860f0a02cc23d05a20164009808f0ac215ac148841a80b3133c26384cd09a206941e140558a7e138402c80130991005e0da857903e10046099836f068205d4001836306aa036c072801100aa0e5416c829f053a09dc033822f00b6005c005405582ea036c23b83b7077a0cbc0058413061e16240f88017037500460ba80db0002087c06583a700ae07c40cb81ab00ce0e5423b83bd065e002c187828d0b1200441f8837100aa135428f84e100d6150202ac063072a01e402a807d011a010438e408d84c61ca4103872e80fb09ac03e40558a46139402a84d880fb023403e86b703821c6a046c6b103821c5203ec3210652125c21b83e90b4a1acc046860280f301e403e85fb0c6e18cc31886350c3a08cc19f832106ea12d203ec07900fa18fc32286430bfa1c9c046c2330aa901f6103820d0b1618ec31e861f067e09843a384e50ab60aac15680aa80f318e432082070c99019e16c829f04ee08bc02e80070039))) (q (q (ReplayFast.packedGroup 6 0x16d40fa85f7017217e2006c43d08ba11bc2de8209019e186c2da81fb03ea085c19185850b0e0884006821c804f00a40138105013900e6026803a806f0c8c0fe84a508c6097c1ed80010b3d00b611982090929009619180f0804310e40b784288033043400c401f8122007c23c8621056e0c4416b845a803f015c0c881a903de008200cc3430ddd005e06c80b10ea5003e1fa8123001e0344227810a802b1bec22686e28013005402140038072006408a849b0196002436586a90dde1bdc00180170dca00dc38140038d961bdc19f86a90936032c08a870706461b9401b870300061c1406b835308560f6c2378437081a02ec07580670e02081c11f40098032034c00c81bf00d612f408a85c50012126c00c801f05a60fd41b08231046a0d9c00b8025048e129c196849d02d20a2c14b81b1022600d433e803d0c8d005e0048003002d007e035849b01960064016833f003e000c01d8145017a1d34022807b0d0100de19f80ef006a088c2448344803f00fc00f80ef024d007e24d80cb01760ee43a6817902f601ec04d864b003e00dc041404b80021d4412f811c8077011433f403181d603ec07e8011087d00b600c8366804716042c183ea8033002402680230006005c06b803b0dda1b1c19f80150dea04542e2849b097a007c0168031026208c404282a700321d2c18f86f0802f126c25e811502220b4c1fa801706d201a41b083e3046a0f3415c830f0982029201dc003022a002406b803b0d8a1b3c368807d0156081c2e384a70d9900ee08a803b002a0cfc08a85c5093612f400f802d006204c41188085054e006400d874a80771b8c37e86fb00fa02ac10385cd094e1be200dc32106461c32001c1150b8a126c25e800900020f7c0018017003e00b40188131049210bc21d83cf00320d5c2d3805f0036001a011c04d0012038c066811500b600ec07f833f0936032c25e811501de015408882d307ea0d8c034824706c20cb411a849d00960d14145809b044e010404a802280771aac01d86ad07ea0d8411886a704c203ca02dc49b0196009401d80ff00ab02d407786eb017610dc050403b8d5602d43574025893612f408a811105a60fd40348247004a0f841e64035884611bc027400380b60f7c01a807705a60e441b58002802f04542e2849b097a044416983f5002d00de24d8115003e00b409885c50126121c0f8803b01b20f1200bc36d00d210bc00b401982c60da425383cb06a200641a7403580b60f7c02a807706a20da402f400f87c6003a00fc1150e6d007612f80010039002601c8009003e026c15d8193010200d436586db02fe0acc29d4035830214ec0248062803f0054004c039006e022c36f80650b1e021c36586ef0dee1b94354808d006a024400f800b043e03ac004806f00da0304214825f03f203d422e8231009e028c2cd8702811b1b94046820708ea1c02043c065006e11d40704065806e1b7c04580870dde1c2437b85cf0dca1aa4104866302da1c1c0888065011b1b942f6812b08be16d2043c037011601ac08a84bd093617140a980cb011a02441508141017a10cc2228087070204fc022817d0cb5023636f8087008a196c06f85de806f022c02680370072023401a800b01d6007c10f80390956011c05640c1835e04040f8822b00ae1882056c0730cb219b433082ad064d023612a84ab008e0232039c12500e5023633685db0cc2031404682ad018d023632c808d0bb500de01c808b0182044401b8065812201940564037818201341a184ab04aa04b401b8047018901ce03986c8818b196419e866c806f126c06580470cb216ec2ed820901da0d1c213857b0642097c33480370cc90306045803b022a030201dc115007502b6048847900ae02b2032c0ad0c420adc18782d500ca10e2056c191034e02b2060c0c90b8a0cc42b881d5090d00ee064833103aa00ea012c037004a1d0201dc031005a00ec062403782220304229803703e104b61bf80470cd904ae2f6808d0d950226254870906e61c12042c089085a0212054c453015103c607880ce80d712ac03541298e72033a093c0450cf9038602280e081af035c02c4073867e0cf437f406580ca01ca085c1f1021601c2092c33f06761b4a03fc32300fd035e1c180d6824707a420941218e92086205bc459016e0f6a00ec38d003a09ea08ec21f01e9046e12a86e4803f024400f408b8082022c0208629007a198a004c03500120fc202cc0590e790466026865c822f011402680e181c219ea089c0450ce1043602681be821308cc250867c820f0114026867681ff011c33340f78bfe181a07ac745043102ce00083df01660d3a078c43d06a501fe03f837b0e71039e37b80e3808e198206dc33f01c5035e1bd83750e1d027e19b809e811700fc04540d3808a196a020c04d0082011c30540cd808e1962050c2230141031e238821a8183042406940b9843e115205bc25903ed027e11182388137027c04d40b18e8603c415e40ad83da0a82055c20900f902a601b814f0725029e1908207034502961d087350749028619b847108be095a030c38300c1027e02680470ca1026e22586928133005425f8042802b013402380148087198c0218692812f173c02385ba811f19940238700811b03b421b847e810f0114341408180861a0a03fc27f040101f6130820e80f70df4191848a80f3) (ReplayFast.packedGroup 5 0x3606c83ab0579002e00c800b0926003437287030d961bdc1198034801b002c00c800d06320c6c023825d04b611ac330400d80160064249800d0dca1c0c36586f701de08cc25084810845003612a80470cce011c32c804f08de027c330400b80160e0c2498045027604f4013865a80170064249804d06ce08cc02286710212196c241867c800f1b2c19f86f6800b001c07b8019002208cc00680070132004c00e80970412008c2488225043e001419183210016007c36585ed00621c1a00fc019000e00340098011003a025c11982090046001419183210922087c023801f0cd619941b48579005e0d3c11d8284803f004400c80130132001c00e8097041208cc02380050046003411283210922087c00f866508aa06dc07e80210081007e2f985ef055a098406a400b81f2002c2f840058032004411980130132001c00e80970412008c112800d094a04a412f80250b5209642f680f9003e18a4054805100a6001435c40238676008c0238708803b004c0068019002208cc00380990946025c104801d062e124410f82090946007418b8225064200b401986cb0bda00c6380803108a900ce1fa84a3008e0334332836908aa058c0188278805b0c8c09c401d8412033c252846108ca118c12f801d08ae11b400085b500520cfc30b8129016e0a9c02c85ed03b20f8c01040298d9609843674013800e046a005c033011e060c087800a801b0064003800d0021002e074818700150036009800d066e00b408d40138b92174c2e780a704460cdc03f85d10472175c234845708861cfc00982610ba90096030808880470cec3364011800e039a006c0ff0e05002e00880c303e1001e08c801901320094083804d046603740038045007e1834338801f067e00a2003c019013200340128107009a0cfc1198075077e011401c83df0002097c00380230ce2012c07a80eb043e10fc240874f0cea087409782a70875001e01f813b027a165420880eb000e012c0f28635001617d201cc045046619f401a8670804f123433e4023867e08cc25a842b063a0a0c3a5841f087a0b9416183a9056a009c148823d08a202bc01183eb019e16c2012c045009a124c32d400d8232026400c8045009a041c1198039001a0cfc338803b0b7a0824012802d0242087c026803f008a183433e868100620fb201dc33f046600a62de8209007500360a282330ce200342de8029086a02fc07580e50cb500a6104843d08ba11bc06781fb00f2186c0fa82170b2e0874191826904420b94014841d0b460a1a014c0f90cf900360a28233001a10d405f80eb0b7a082402e8029007708942ef4029862e0cdc1d4846108ae)) (q (ReplayFast.packedGroup 3 0x81c17e8387094a119421e825f0e7611b410e80010e12009400d83c9002e15e406d810300e10006000800f01ad003600280090926002c0098019008e095400a86650ea6129c1b4801103a600bc006815a802b0c84103801d08c2118c22b80b703ee01cc12f8001002a0cfc014401d840e0c8402383a90cc1006e00d85a9063900260098008802f0f9c103832b094a087c12f8355035e0e52009c019000a002c022804d0092026c33b8233092619c408b80d90ea6129c1b48743057a074c101816b021600441f3834f06a2087c2cd849101661b7a008c75301b20af40b587430476129c00b839d058a00ac12282f50109) (ReplayFast.packedGroup 1 0x1806b000203dc08c80018026002c00c80050012124c00686e50dee001c119800101b20da40088743023e080c01b87068003124c36587010642))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11645 : (runProg 5 (evenMask 217) (s11645,get4 s11645 0) p11645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h66 h67 h75 h82 h83 h89 h105 h114 h115 h117 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R (R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117) u121 121)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u98 := (R u113 (R u97 (R u65 Z1695 65) 97) 113)
  have u99 := (R u113 (R u97 (R u65 Z1701 65) 97) 113)
  have u101 := (R u113 (R u97 (R u65 Z1704 65) 97) 113)
  have good : Claims4 f s11645 := ⟨⟨⟨⟨⟨Z141,(R (R Z1791 u3 3) u33 33),(R u119 Z3255 119),(R (R Z7061 u75 75) u105 105)⟩,⟨Z660,Z2204,Z3759,(R (R Z7381 u75 75) u105 105)⟩,⟨(R Z1143 u82 82),(R u112 Z2437 112),(R u97 Z4272 97),(R (R Z7712 u89 89) u105 105)⟩,⟨Z1486,(R u49 Z2911 49),(R Z6001 u105 105),Z1486⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1925,Z3397,(R Z7231 u105 105)⟩,⟨Z749,(R u112 Z2281 112),Z3829,(R (R Z7454 u99 99) u105 105)⟩,⟨(R u32 Z1219 32),(R u49 Z2578 49),(R u97 Z4436 97),(R Z7758 u98 98)⟩,⟨(R u32 Z1532 32),(R (R Z3046 u115 115) u121 121),(R Z6449 u89 89),(R u32 Z1532 32)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R u48 Z2050 48),Z3524,(R Z7262 u99 99)⟩,⟨(R u83 Z967 83),(R u48 Z2349 48),Z3881,(R (R Z7549 u82 82) u105 105)⟩,⟨Z1307,Z2734,(R u97 Z4564 97),Z1307⟩,⟨(R u32 Z1575 32),Z3108,(R (R Z6797 u82 82) u99 99),(R u32 Z1575 32)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z2144,Z3642,(R (R (R Z7345 u75 75) u89 89) u101 101)⟩,⟨(R (R Z1067 u5 5) u17 17),(R u112 Z2390 112),(R u97 Z4152 97),(R (R (R Z7688 u89 89) u98 98) u99 99)⟩,⟨(R u32 Z1425 32),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u97 Z4688 97),(R u32 Z1425 32)⟩,⟨(R u32 Z1630 32),Z3191,(R Z6926 u75 75),(R u32 Z1630 32)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z1822,(R u112 (R u96 Z3306 96) 112),(R Z7173 u75 75)⟩,⟨(R (R Z670 u69 69) u73 73),(R (R Z2236 u99 99) u105 105),Z3764,(R (R Z7403 u82 82) u101 101)⟩,⟨(R u83 Z1180 83),(R u112 Z2472 112),(R u97 Z4296 97),(R (R Z7717 u89 89) u105 105)⟩,⟨Z1507,Z2965,(R Z6193 u98 98),Z1507⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z1966,Z3456,(R (R Z7241 u89 89) u105 105)⟩,⟨(R u48 (R u32 Z787 32) 48),Z2300,Z3855,(R (R (R Z7515 u82 82) u89 89) u105 105)⟩,⟨(R u96 Z1236 96),(R Z2650 u50 50),(R u97 Z4468 97),(R (R Z7779 u99 99) u105 105)⟩,⟨(R u96 Z1547 96),Z3054,(R (R Z6508 u89 89) u105 105),(R u96 Z1547 96)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),(R u112 Z2065 112),Z3566,(R Z7275 u105 105)⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R u48 Z2359 48),(R u97 Z4012 97),(R (R Z7635 u89 89) u101 101)⟩,⟨Z1327,Z2774,(R u97 Z4588 97),Z1327⟩,⟨(R u32 Z1582 32),Z3124,(R (R Z6829 u89 89) u98 98),(R u32 Z1582 32)⟩⟩,⟨⟨Z588,Z2153,Z3661,(R (R Z7350 u75 75) u89 89)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R u48 Z2404 48),(R u97 Z4172 97),(R (R Z7694 u89 89) u98 98)⟩,⟨(R u96 Z1445 96),(R u119 Z2867 119),(R u97 Z4716 97),(R u96 Z1445 96)⟩,⟨(R u96 Z1644 96),Z3207,(R (R Z6952 u82 82) u105 105),(R u96 Z1644 96)⟩⟩⟩,⟨⟨⟨Z247,Z1834,Z3322,(R Z7192 u98 98)⟩,⟨Z702,(R u48 Z2247 48),Z3773,(R (R Z7434 u89 89) u98 98)⟩,⟨(R u83 Z1191 83),(R u112 Z2478 112),(R u97 Z4344 97),(R Z7731 u89 89)⟩,⟨(R Z1514 u89 89),(R (R Z2994 u114 114) u121 121),(R Z6245 u75 75),(R Z1514 u89 89)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1977,Z3491,(R (R Z7248 u98 98) u99 99)⟩,⟨(R u112 (R u96 Z813 96) 112),Z2314,Z3873,(R (R (R Z7522 u82 82) u98 98) u99 99)⟩,⟨(R u96 Z1244 96),(R (R Z2675 u114 114) u115 115),(R u97 Z4512 97),(R Z7822 u105 105)⟩,⟨(R u96 Z1557 96),Z3092,(R (R Z6543 u98 98) u105 105),(R u96 Z1557 96)⟩⟩,⟨⟨(R u9 Z463 9),(R u112 Z2076 112),Z3616,(R (R Z7296 u75 75) u89 89)⟩,⟨(R u83 Z1021 83),(R u48 Z2363 48),(R u97 Z4048 97),(R Z7641 u89 89)⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z2782 u114 114) u117 117),(R u97 Z4616 97),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u96 Z1602 96),(R (R Z3156 u117 117) u121 121),(R Z6833 u89 89),(R u96 Z1602 96)⟩⟩,⟨⟨(R Z614 u75 75),Z2178,Z3670,(R (R (R Z7355 u75 75) u98 98) u105 105)⟩,⟨Z1104,(R u48 Z2411 48),(R u97 Z4212 97),(R (R Z7699 u89 89) u99 99)⟩,⟨(R u96 Z1452 96),(R u49 Z2895 49),Z5122,(R u96 Z1452 96)⟩,⟨(R u96 Z1658 96),(R Z3235 u55 55),(R Z6990 u89 89),(R u96 Z1658 96)⟩⟩⟩,⟨⟨⟨Z289,(R (R Z1894 u5 5) u33 33),Z3337,(R (R Z7208 u82 82) u105 105)⟩,⟨Z721,(R u112 Z2274 112),Z3810,(R (R Z7446 u98 98) u105 105)⟩,⟨Z1201,(R u49 Z2496 49),(R u97 Z4404 97),(R (R Z7747 u98 98) u101 101)⟩,⟨(R u32 Z1520 32),Z3022,(R (R Z6255 u75 75) u98 98),(R u32 Z1520 32)⟩⟩,⟨⟨Z404,(R u48 Z2035 48),Z3510,(R Z7254 u98 98)⟩,⟨Z894,(R (R Z2343 u101 101) u105 105),Z3877,(R (R Z7528 u82 82) u98 98)⟩,⟨(R u9 Z1260 9),(R u49 Z2688 49),(R u97 Z4532 97),(R u9 Z1260 9)⟩,⟨(R u96 Z1561 96),Z3101,(R Z6641 u105 105),(R u96 Z1561 96)⟩⟩,⟨⟨Z475,(R u9 Z2093 9),Z3633,(R (R Z7332 u75 75) u89 89)⟩,⟨(R u83 Z1025 83),(R u112 Z2385 112),(R u97 Z4096 97),(R Z7649 u98 98)⟩,⟨(R u83 Z1404 83),(R u119 Z2822 119),(R u97 Z4656 97),(R u83 Z1404 83)⟩,⟨(R u96 Z1606 96),Z3181,(R (R Z6841 u98 98) u105 105),(R u96 Z1606 96)⟩⟩,⟨⟨Z622,(R (R Z2186 u98 98) u105 105),Z3733,(R (R Z7371 u75 75) u101 101)⟩,⟨Z1131,(R u112 Z2431 112),(R u97 Z4232 97),(R (R Z7706 u89 89) u101 101)⟩,⟨Z1466,(R u49 Z2904 49),Z5236,Z1466⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R u119 Z3251 119),(R Z7017 u105 105),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z1818,(R u48 (R u32 Z3274 32) 48),(R (R Z7085 u82 82) u98 98)⟩,⟨(R (R Z665 u69 69) u73 73),Z2205,Z3760,(R (R Z7382 u75 75) u105 105)⟩,⟨Z1148,(R u48 Z2456 48),(R u97 Z4276 97),(R (R Z7713 u89 89) u105 105)⟩,⟨Z1500,(R u49 Z2913 49),(R Z6003 u105 105),Z1500⟩⟩,⟨⟨Z300,Z1930,Z3433,Z7235⟩,⟨Z764,(R u112 Z2285 112),Z3830,(R Z7460 u99 99)⟩,⟨(R u32 Z1221 32),(R u49 Z2589 49),(R u97 Z4444 97),(R (R (R Z7769 u99 99) u101 101) u105 105)⟩,⟨(R u32 Z1533 32),(R (R Z3047 u115 115) u121 121),(R Z6467 u105 105),(R u32 Z1533 32)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),(R u112 Z2058 112),Z3525,(R Z7266 u101 101)⟩,⟨(R (R u83 (R Z984 u81 81) 83) u115 115),(R u48 Z2350 48),Z3882,(R (R Z7551 u82 82) u105 105)⟩,⟨Z1315,(R Z2755 u50 50),(R u97 Z4568 97),Z1315⟩,⟨(R u32 Z1576 32),Z3109,(R (R Z6799 u82 82) u105 105),(R u32 Z1576 32)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z2145,Z3644,(R (R (R Z7346 u75 75) u89 89) u105 105)⟩,⟨(R (R Z1068 u5 5) u17 17),Z2401,(R u97 Z4156 97),(R (R (R Z7689 u89 89) u98 98) u101 101)⟩,⟨(R u32 Z1430 32),Z2840,(R u97 Z4692 97),(R u32 Z1430 32)⟩,⟨(R u32 Z1631 32),Z3193,Z6934,(R u32 Z1631 32)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1828,(R u112 (R u96 Z3309 96) 112),(R (R Z7177 u75 75) u89 89)⟩,⟨Z694,(R (R (R Z2237 u75 75) u99 99) u105 105),Z3765,(R (R Z7404 u82 82) u105 105)⟩,⟨(R u119 (R u83 Z1181 83) 119),(R u112 Z2473 112),(R u97 Z4328 97),(R Z7720 u89 89)⟩,⟨Z1508,Z2984,(R Z6199 u99 99),Z1508⟩⟩,⟨⟨Z346,Z1970,Z3460,(R Z7242 u89 89)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2306,Z3861,(R (R Z7517 u82 82) u89 89)⟩,⟨(R u96 Z1238 96),(R Z2652 u50 50),(R u97 Z4476 97),(R (R Z7781 u99 99) u105 105)⟩,⟨(R u96 Z1548 96),Z3080,(R (R Z6533 u98 98) u99 99),(R u96 Z1548 96)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R u112 Z2067 112),Z3579,(R Z7276 u105 105)⟩,⟨Z989,(R u48 Z2360 48),(R u97 Z4016 97),(R (R Z7636 u89 89) u105 105)⟩,⟨Z1330,Z2775,(R u97 Z4596 97),Z1330⟩,⟨(R u96 Z1599 96),Z3134,(R (R Z6830 u89 89) u99 99),(R u96 Z1599 96)⟩⟩,⟨⟨Z591,Z2156,Z3663,(R (R Z7351 u75 75) u89 89)⟩,⟨Z1095,(R u48 Z2405 48),(R u97 Z4176 97),(R (R Z7695 u89 89) u98 98)⟩,⟨(R u96 Z1446 96),(R u119 Z2869 119),(R u97 Z4732 97),(R u96 Z1446 96)⟩,⟨(R u96 Z1645 96),Z3210,(R (R Z6982 u89 89) u98 98),(R u96 Z1645 96)⟩⟩⟩,⟨⟨⟨Z262,(R (R Z1865 u98 98) u99 99),Z3328,Z7196⟩,⟨Z703,(R u48 Z2253 48),Z3774,(R (R Z7437 u89 89) u105 105)⟩,⟨(R u119 (R u83 Z1192 83) 119),(R u112 Z2481 112),(R u97 Z4352 97),(R Z7732 u89 89)⟩,⟨(R Z1517 u89 89),(R (R Z2996 u114 114) u121 121),(R (R Z6249 u75 75) u89 89),(R Z1517 u89 89)⟩⟩,⟨⟨Z378,Z1990,Z3493,(R (R Z7249 u98 98) u101 101)⟩,⟨(R u112 (R u96 Z819 96) 112),Z2315,Z3874,(R (R (R Z7523 u82 82) u98 98) u101 101)⟩,⟨(R u96 Z1245 96),(R (R Z2676 u114 114) u115 115),(R u97 Z4516 97),(R Z7830 u105 105)⟩,⟨(R u96 Z1558 96),Z3093,(R Z6557 u98 98),(R u96 Z1558 96)⟩⟩,⟨⟨(R u9 Z469 9),Z2084,Z3617,(R (R Z7300 u75 75) u105 105)⟩,⟨(R u83 Z1022 83),(R u48 Z2364 48),(R u97 Z4056 97),(R Z7642 u89 89)⟩,⟨Z1360,(R (R Z2783 u114 114) u117 117),(R u97 Z4620 97),Z1360⟩,⟨(R u96 Z1603 96),(R (R Z3157 u117 117) u121 121),(R Z6834 u89 89),(R u96 Z1603 96)⟩⟩,⟨⟨(R Z616 u75 75),Z2181,Z3708,(R (R (R Z7363 u75 75) u99 99) u105 105)⟩,⟨Z1105,(R u112 Z2428 112),(R u97 Z4216 97),(R (R Z7702 u89 89) u99 99)⟩,⟨(R u96 Z1456 96),(R u49 Z2898 49),Z5158,(R u96 Z1456 96)⟩,⟨Z1723,(R Z3236 u55 55),(R Z6991 u89 89),Z1723⟩⟩⟩,⟨⟨⟨Z293,(R (R Z1896 u5 5) u33 33),Z3339,(R Z7212 u82 82)⟩,⟨Z746,(R u112 Z2275 112),Z3813,(R Z7450 u98 98)⟩,⟨(R u32 Z1203 32),(R u49 Z2499 49),(R u97 Z4416 97),(R (R Z7748 u98 98) u105 105)⟩,⟨(R u32 Z1521 32),Z3031,(R (R Z6265 u75 75) u105 105),(R u32 Z1521 32)⟩⟩,⟨⟨Z405,(R u48 Z2038 48),Z3517,(R (R Z7257 u99 99) u101 101)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z2346 u101 101) u105 105),Z3878,(R (R (R Z7532 u82 82) u99 99) u105 105)⟩,⟨(R u9 Z1264 9),(R u49 Z2698 49),(R u97 Z4536 97),(R u9 Z1264 9)⟩,⟨Z1570,Z3103,(R (R Z6768 u75 75) u89 89),Z1570⟩⟩,⟨⟨Z498,(R u9 Z2099 9),Z3635,(R (R Z7336 u75 75) u105 105)⟩,⟨(R Z1041 u82 82),(R u112 Z2386 112),(R u97 Z4120 97),(R (R Z7660 u101 101) u105 105)⟩,⟨(R (R Z1409 u75 75) u89 89),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u97 Z4668 97),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u96 Z1607 96),Z3182,(R (R Z6921 u75 75) u89 89),(R u96 Z1607 96)⟩⟩,⟨⟨Z628,(R (R Z2187 u98 98) u105 105),Z3741,(R (R Z7377 u75 75) u105 105)⟩,⟨Z1137,(R u112 Z2432 112),(R u97 Z4236 97),(R (R Z7709 u89 89) u101 101)⟩,⟨Z1483,(R u49 Z2907 49),Z5242,Z1483⟩,⟨(R (R Z1787 u3 3) u33 33),(R u119 Z3252 119),(R Z7043 u98 98),(R (R Z1787 u3 3) u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z1820,(R u48 (R u32 Z3280 32) 48),(R (R Z7088 u82 82) u105 105)⟩,⟨(R (R Z666 u69 69) u73 73),Z2209,Z3762,(R Z7399 u82 82)⟩,⟨Z1162,(R u48 Z2458 48),(R u97 Z4280 97),(R (R Z7715 u89 89) u105 105)⟩,⟨Z1502,Z2946,(R Z6073 u105 105),Z1502⟩⟩,⟨⟨Z308,Z1931,Z3434,(R (R Z7238 u89 89) u98 98)⟩,⟨(R Z773 u75 75),(R u112 Z2287 112),Z3831,(R Z7471 u105 105)⟩,⟨(R u96 Z1229 96),Z2628,(R u97 Z4452 97),(R (R Z7775 u99 99) u101 101)⟩,⟨(R u32 Z1535 32),(R (R Z3051 u115 115) u121 121),(R (R Z6505 u89 89) u105 105),(R u32 Z1535 32)⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),(R u112 Z2061 112),Z3559,(R Z7272 u105 105)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R u48 Z2351 48),Z3886,(R (R Z7633 u89 89) u98 98)⟩,⟨Z1316,(R Z2757 u50 50),(R u97 Z4572 97),Z1316⟩,⟨(R u32 Z1579 32),Z3115,(R Z6800 u82 82),(R u32 Z1579 32)⟩⟩,⟨⟨Z519,Z2146,Z3645,(R (R Z7347 u75 75) u89 89)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R u48 Z2402 48),(R u97 Z4164 97),(R (R (R Z7690 u89 89) u98 98) u105 105)⟩,⟨(R u96 Z1440 96),(R Z2862 u55 55),(R u97 Z4704 97),(R u96 Z1440 96)⟩,⟨(R u32 Z1642 32),Z3201,(R Z6935 u89 89),(R u32 Z1642 32)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1830,(R u112 (R u96 Z3310 96) 112),(R (R Z7181 u75 75) u105 105)⟩,⟨Z695,Z2242,Z3767,(R Z7408 u82 82)⟩,⟨(R u83 Z1186 83),(R u112 Z2474 112),(R u97 Z4332 97),(R Z7721 u89 89)⟩,⟨Z1512,Z2985,(R Z6205 u105 105),Z1512⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z1971 u98 98) u101 101),Z3467,(R Z7245 u89 89)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2312,Z3866,(R (R Z7519 u82 82) u89 89)⟩,⟨(R u96 Z1241 96),Z2672,(R u97 Z4496 97),(R (R Z7802 u101 101) u105 105)⟩,⟨(R u96 Z1549 96),Z3081,(R (R Z6535 u98 98) u99 99),(R u96 Z1549 96)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),(R u112 Z2071 112),Z3613,Z7280⟩,⟨Z1005,(R u48 Z2361 48),(R u97 Z4028 97),(R Z7637 u89 89)⟩,⟨Z1333,Z2776,(R u97 Z4600 97),Z1333⟩,⟨(R u96 Z1600 96),(R (R Z3152 u117 117) u121 121),(R (R Z6831 u89 89) u101 101),(R u96 Z1600 96)⟩⟩,⟨⟨Z605,Z2159,Z3665,(R (R Z7352 u75 75) u89 89)⟩,⟨Z1101,(R u48 Z2407 48),(R u97 Z4184 97),(R (R (R Z7697 u89 89) u99 99) u101 101)⟩,⟨(R u96 Z1450 96),(R u119 Z2870 119),Z5060,(R u96 Z1450 96)⟩,⟨(R u96 Z1648 96),Z3211,(R (R Z6985 u89 89) u105 105),(R u96 Z1648 96)⟩⟩⟩,⟨⟨⟨Z267,(R (R Z1866 u98 98) u99 99),Z3331,Z7199⟩,⟨Z705,(R u48 Z2255 48),Z3794,(R Z7441 u89 89)⟩,⟨(R u119 (R u83 Z1193 83) 119),(R u112 Z2487 112),(R u97 Z4384 97),(R (R (R Z7734 u98 98) u99 99) u105 105)⟩,⟨(R Z1518 u89 89),(R (R Z2997 u114 114) u121 121),(R (R Z6250 u75 75) u89 89),(R Z1518 u89 89)⟩⟩,⟨⟨Z380,(R u119 Z2023 119),Z3495,(R (R Z7250 u98 98) u105 105)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2318,Z3875,(R (R (R Z7524 u82 82) u98 98) u105 105)⟩,⟨(R u96 Z1247 96),(R (R Z2677 u114 114) u115 115),(R u97 Z4520 97),(R Z7831 u105 105)⟩,⟨(R u96 Z1559 96),Z3094,(R (R Z6573 u99 99) u105 105),(R u96 Z1559 96)⟩⟩,⟨⟨Z471,(R u9 Z2087 9),Z3619,(R (R (R Z7309 u75 75) u82 82) u89 89)⟩,⟨(R u83 Z1023 83),(R u112 Z2375 112),(R u97 Z4084 97),(R (R Z7645 u98 98) u105 105)⟩,⟨(R Z1382 u19 19),(R (R Z2785 u114 114) u117 117),(R u97 Z4624 97),(R Z1382 u19 19)⟩,⟨(R u96 Z1604 96),Z3158,(R Z6836 u89 89),(R u96 Z1604 96)⟩⟩,⟨⟨Z618,(R (R Z2183 u98 98) u105 105),Z3710,(R (R Z7364 u75 75) u99 99)⟩,⟨Z1125,(R u112 Z2429 112),(R u97 Z4220 97),(R (R Z7703 u89 89) u99 99)⟩,⟨(R u96 Z1457 96),(R u49 Z2901 49),Z5160,(R u96 Z1457 96)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R u119 Z3248 119),(R (R Z6994 u98 98) u105 105),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z1897 u5 5) u33 33),Z3357,(R Z7228 u98 98)⟩,⟨Z747,(R u112 Z2279 112),Z3823,(R Z7452 u98 98)⟩,⟨(R u32 Z1206 32),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R u97 Z4428 97),(R (R Z7751 u98 98) u105 105)⟩,⟨(R u32 Z1523 32),Z3032,(R (R Z6266 u75 75) u105 105),(R u32 Z1523 32)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R u48 Z2041 48),Z3521,(R (R Z7258 u99 99) u105 105)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z2347 u101 101) u105 105),Z3879,(R (R (R Z7539 u82 82) u101 101) u105 105)⟩,⟨(R u9 Z1273 9),(R u49 Z2699 49),(R u97 Z4548 97),(R u9 Z1273 9)⟩,⟨Z1572,Z3104,(R (R Z6772 u75 75) u105 105),Z1572⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R u9 Z2102 9),Z3639,(R (R (R Z7343 u75 75) u89 89) u98 98)⟩,⟨Z1042,(R u112 Z2388 112),(R u97 Z4140 97),(R Z7670 u105 105)⟩,⟨(R u32 Z1414 32),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u97 Z4672 97),(R u32 Z1414 32)⟩,⟨(R u96 Z1608 96),Z3184,(R (R Z6923 u75 75) u99 99),(R u96 Z1608 96)⟩⟩,⟨⟨Z634,Z2189,Z3756,(R (R Z7378 u75 75) u105 105)⟩,⟨Z1141,(R u112 Z2433 112),(R u97 Z4252 97),(R (R Z7710 u89 89) u101 101)⟩,⟨Z1484,(R u49 Z2908 49),Z5603,Z1484⟩,⟨(R (R Z1788 u3 3) u33 33),Z3253,Z7047,(R (R Z1788 u3 3) u33 33)⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z1821,(R u48 (R u32 Z3284 32) 48),(R (R Z7121 u89 89) u105 105)⟩,⟨(R (R Z669 u69 69) u73 73),Z2212,Z3763,(R (R Z7400 u82 82) u89 89)⟩,⟨(R u83 Z1175 83),(R u48 Z2471 48),(R u97 Z4288 97),(R (R Z7716 u89 89) u105 105)⟩,⟨Z1506,Z2959,(R Z6075 u105 105),Z1506⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z1934,Z3452,(R (R Z7239 u89 89) u99 99)⟩,⟨(R Z775 u75 75),Z2295,Z3854,(R (R (R Z7512 u82 82) u89 89) u98 98)⟩,⟨(R u96 Z1232 96),Z2647,(R u97 Z4464 97),(R (R Z7776 u99 99) u105 105)⟩,⟨(R u96 Z1546 96),Z3052,(R (R Z6506 u89 89) u105 105),(R u96 Z1546 96)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),(R u112 Z2064 112),Z3564,(R Z7273 u105 105)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R u48 Z2352 48),(R u97 Z4008 97),(R (R Z7634 u89 89) u99 99)⟩,⟨Z1317,(R Z2759 u50 50),(R u97 Z4584 97),Z1317⟩,⟨(R u32 Z1581 32),Z3121,(R Z6818 u89 89),(R u32 Z1581 32)⟩⟩,⟨⟨Z522,Z2150,Z3649,(R (R Z7348 u75 75) u89 89)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R u48 Z2403 48),(R u97 Z4168 97),(R (R Z7691 u89 89) u98 98)⟩,⟨(R u96 Z1444 96),(R Z2865 u55 55),(R u97 Z4708 97),(R u96 Z1444 96)⟩,⟨(R u96 Z1643 96),Z3202,Z6945,(R u96 Z1643 96)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1831,Z3318,(R Z7191 u89 89)⟩,⟨Z697,(R u48 Z2243 48),Z3769,(R Z7410 u82 82)⟩,⟨(R u119 (R u83 Z1187 83) 119),(R u112 Z2477 112),(R u97 Z4336 97),(R Z7730 u89 89)⟩,⟨(R Z1513 u89 89),(R (R Z2993 u114 114) u121 121),Z6221,(R Z1513 u89 89)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z1972 u98 98) u101 101),Z3488,(R Z7247 u89 89)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2313,Z3868,(R (R Z7520 u82 82) u89 89)⟩,⟨(R u96 Z1242 96),Z2674,(R u97 Z4508 97),(R Z7820 u105 105)⟩,⟨(R u96 Z1556 96),Z3088,(R (R Z6541 u98 98) u105 105),(R u96 Z1556 96)⟩⟩,⟨⟨Z459,(R u112 Z2073 112),Z3614,Z7291⟩,⟨(R Z1014 u19 19),(R u48 Z2362 48),(R u97 Z4044 97),(R Z7640 u89 89)⟩,⟨(R (R Z1354 u82 82) u89 89),(R (R Z2781 u114 114) u117 117),(R u97 Z4604 97),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u96 Z1601 96),(R (R Z3153 u117 117) u121 121),(R (R Z6832 u89 89) u105 105),(R u96 Z1601 96)⟩⟩,⟨⟨Z606,Z2162,Z3668,(R (R (R Z7353 u75 75) u98 98) u99 99)⟩,⟨Z1102,(R u48 Z2408 48),(R u97 Z4188 97),(R (R (R Z7698 u89 89) u99 99) u105 105)⟩,⟨(R u96 Z1451 96),Z2892,Z5116,(R u96 Z1451 96)⟩,⟨(R u96 Z1649 96),Z3234,(R Z6989 u89 89),(R u96 Z1649 96)⟩⟩⟩,⟨⟨⟨Z288,Z1874,Z3335,(R (R Z7205 u82 82) u98 98)⟩,⟨Z720,(R u112 Z2269 112),Z3800,(R (R Z7445 u98 98) u101 101)⟩,⟨(R u119 Z1194 119),(R u49 Z2495 49),(R u97 Z4388 97),(R (R (R Z7741 u98 98) u101 101) u105 105)⟩,⟨Z1519,Z2999,(R (R Z6252 u75 75) u89 89),Z1519⟩⟩,⟨⟨Z403,(R (R Z2025 u99 99) u101 101),Z3496,(R Z7251 u98 98)⟩,⟨(R u112 (R u96 Z823 96) 112),(R (R Z2342 u101 101) u105 105),Z3876,(R (R Z7525 u82 82) u98 98)⟩,⟨Z1255,(R u49 Z2687 49),(R u97 Z4528 97),(R Z7832 u105 105)⟩,⟨(R u96 Z1560 96),Z3100,(R (R Z6575 u99 99) u105 105),(R u96 Z1560 96)⟩⟩,⟨⟨Z472,(R u9 Z2090 9),Z3632,(R (R (R Z7313 u75 75) u82 82) u105 105)⟩,⟨(R u83 Z1024 83),(R u112 Z2376 112),(R u97 Z4088 97),(R Z7646 u98 98)⟩,⟨(R u83 Z1395 83),(R u119 Z2821 119),(R u97 Z4652 97),(R u83 Z1395 83)⟩,⟨(R u96 Z1605 96),Z3179,(R Z6837 u89 89),(R u96 Z1605 96)⟩⟩,⟨⟨Z621,(R (R Z2184 u98 98) u105 105),Z3719,(R (R (R Z7370 u75 75) u101 101) u105 105)⟩,⟨Z1130,(R u112 Z2430 112),(R u97 Z4228 97),(R (R (R Z7705 u89 89) u101 101) u105 105)⟩,⟨(R u96 Z1458 96),(R u49 Z2902 49),Z5173,(R u96 Z1458 96)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3250,(R Z7016 u105 105),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z1924,Z3390,(R Z7229 u99 99)⟩,⟨Z748,(R u112 Z2280 112),Z3827,(R (R Z7453 u99 99) u101 101)⟩,⟨(R u32 Z1218 32),(R u49 Z2577 49),(R u97 Z4432 97),(R (R Z7753 u98 98) u105 105)⟩,⟨(R u32 Z1530 32),Z3035,(R (R Z6268 u75 75) u105 105),(R u32 Z1530 32)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R u48 Z2047 48),Z3522,(R Z7259 u99 99)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2348,Z3880,(R (R Z7545 u82 82) u101 101)⟩,⟨(R Z1276 u17 17),(R u49 Z2700 49),(R u97 Z4556 97),(R Z1276 u17 17)⟩,⟨(R u32 Z1574 32),Z3105,(R (R Z6796 u82 82) u98 98),(R u32 Z1574 32)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z2136,Z3641,(R (R (R Z7344 u75 75) u89 89) u99 99)⟩,⟨(R (R Z1065 u5 5) u17 17),(R u112 Z2389 112),(R u97 Z4148 97),(R Z7672 u105 105)⟩,⟨(R u32 Z1424 32),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u97 Z4676 97),(R u32 Z1424 32)⟩,⟨(R u32 Z1628 32),Z3189,(R (R Z6925 u75 75) u105 105),(R u32 Z1628 32)⟩⟩,⟨⟨Z654,Z2203,Z3758,(R (R Z7380 u75 75) u105 105)⟩,⟨(R Z1142 u82 82),(R u112 Z2436 112),(R u97 Z4264 97),(R (R Z7711 u89 89) u101 101)⟩,⟨Z1485,(R u49 Z2910 49),Z5797,Z1485⟩,⟨(R (R Z1789 u3 3) u33 33),(R u119 Z3254 119),(R (R Z7057 u75 75) u89 89),(R (R Z1789 u3 3) u33 33)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11645 ok11645)
