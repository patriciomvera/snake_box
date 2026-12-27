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
private def s40708 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9372081034554964132026) (lf 6124994649384040972300) (lf 90117)) (node (lf 103915460010125) (lf 837755297094647836) (lf 9224317882944665042980) (lf 103915460010125)) (node (lf 14430101703) (lf 9297933718055750565916) (lf 14430101703) (lf 14430101703)) (node (lf 6376054815) (lf 8043735281518988918842) (lf 6376054815) (lf 6376054815))) (node (node (lf 9961448981879765196810) (lf 3195149) (lf 9224047654872394416142) (lf 9961448981879765196810)) (node (lf 64324987412517) (lf 5829855753602429288464) (lf 134154512400466) (lf 64324987412517)) (node (lf 52232104501263) (lf 7600878300367170224158) (lf 52232104501263) (lf 52232104501263)) (node (lf 66528037642281) (lf 639588121557712908) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 17044376608779) (lf 3506485) (lf 8559982887014198624278) (lf 17044376608779)) (node (lf 8120639529) (lf 7526974227183351070744) (lf 8120639529) (lf 8120639529)) (node (lf 64327672045651) (lf 7822239234749645635624) (lf 64327672045651) (lf 64327672045651)) (node (lf 140203773485263) (lf 1157536165243994138) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1319071) (lf 3244399) (lf 130852219371546) (lf 1319071)) (node (lf 8523341879) (lf 9150404799263056248856) (lf 8523341879) (lf 8523341879)) (node (lf 16711885001) (lf 7600977388355065577518) (lf 16711885001) (lf 16711885001)) (node (lf 140204444672243) (lf 909824986230177825) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 1677860869) (lf 115457138711704186634616894) (lf 9224110704167666089996) (lf 1677860869)) (node (lf 131403519221903) (lf 1116985074618007587) (lf 7748434242956652068902) (lf 131403519221903)) (node (lf 50033081294923) (lf 8855274910680699322396) (lf 50033081294923) (lf 50033081294923)) (node (lf 778329) (lf 9150548940839411433544) (lf 778329) (lf 778329))) (node (node (lf 3288473613) (lf 3326231) (lf 9076545759876487626766) (lf 3288473613)) (node (lf 12685058213) (lf 6346391609265000529936) (lf 9002902918560800620594) (lf 12685058213)) (node (lf 131406606491847) (lf 7527172388865490616350) (lf 131406606491847) (lf 131406606491847)) (node (lf 1117024664621465768) (lf 1071945231396356108) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 120409073901723) (lf 3162439) (lf 8781397859094644441110) (lf 120409073901723)) (node (lf 34638576115739) (lf 8855148807692109463576) (lf 34638576115739) (lf 34638576115739)) (node (lf 1810645) (lf 7600959370658021179432) (lf 1810645) (lf 1810645)) (node (lf 16175194321) (lf 17248337958) (lf 16175194321) (lf 16175194321))) (node (node (lf 12080971941) (lf 3309943) (lf 9224263834251578359834) (lf 12080971941)) (node (lf 516153) (lf 7600977376260437671960) (lf 516153) (lf 516153)) (node (lf 121510733439179) (lf 9298276001523035996206) (lf 121510733439179) (lf 121510733439179)) (node (lf 9372063017957968232630) (lf 1071965573770756166) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 1812045835) (lf 2105473) (lf 7453286323483111211020) (lf 1812045835)) (node (lf 3288702993) (lf 963870381587218467) (lf 9076707902657212792870) (lf 3288702993)) (node (lf 128656686547147) (lf 9298140883638609985564) (lf 128656686547147) (lf 128656686547147)) (node (lf 2105567) (lf 9150548944137946316878) (lf 2105567) (lf 2105567))) (node (node (lf 14228357272) (lf 3408159) (lf 9002812826777043746830) (lf 14228357272)) (node (lf 93694038668630720082395158) (lf 7527055287578597376016) (lf 7748542346939895201862) (lf 93694038668630720082395158)) (node (lf 5436448785) (lf 8043735266125826129950) (lf 5436448785) (lf 5436448785)) (node (lf 16175161517) (lf 945844441963970574) (lf 16175161517) (lf 16175161517))) (node (node (lf 12684861581) (lf 3490125) (lf 9224173760060007530518) (lf 12684861581)) (node (lf 1126004373065261210) (lf 9150341748868272947224) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804653068499) (lf 9150548923247225389096) (lf 135804653068499) (lf 135804653068499)) (node (lf 16309182643) (lf 17248436274) (lf 16309182643) (lf 16309182643))) (node (node (lf 1035927981531660455) (lf 3416479) (lf 7305658340891777351716) (lf 1035927981531660455)) (node (lf 1548465) (lf 9372026936926361485336) (lf 1548465) (lf 1548465)) (node (lf 9224371956933029675162) (lf 7379535399074901999670) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775456441) (lf 1157562556744679498) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 112710479126669) (lf 3293443) (lf 9076707888363561631756) (lf 112710479126669)) (node (lf 1378131176279400482) (lf 1144027563506122787) (lf 137450899849266) (lf 1378131176279400482)) (node (lf 13758980237) (lf 9371702681051725103134) (lf 13758980237) (lf 13758980237)) (node (lf 1990887) (lf 9298239996915272777818) (lf 1990887) (lf 1990887))) (node (node (lf 12282175639) (lf 3391789) (lf 9076743918260092289038) (lf 12282175639)) (node (lf 135801968320663) (lf 9371864802941729341456) (lf 8781695125257353756746) (lf 135801968320663)) (node (lf 12470404365078758056002) (lf 7379481348182792060968) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 62129856929839) (lf 891801246972297238) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 105014032031895) (lf 3473761) (lf 7748371185964799000602) (lf 105014032031895)) (node (lf 12685107357) (lf 8043564126041450856472) (lf 12685107357) (lf 12685107357)) (node (lf 5973401673) (lf 7379517380278345973806) (lf 5973401673) (lf 5973401673)) (node (lf 136905641074869) (lf 17248878696) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 128105521160357) (lf 819734300642795536) (lf 7453286336677250744356) (lf 128105521160357)) (node (lf 1671368) (lf 9150296715071022415900) (lf 1671368) (lf 1671368)) (node (lf 14832853197) (lf 9298122883533751631926) (lf 14832853197) (lf 14832853197)) (node (lf 13946297033705294348346) (lf 1108016361022341230) (lf 13946297033705294348346) (lf 13946297033705294348346))))) (node (node (node (node (lf 548875) (lf 14020102025499227619420) (lf 6125012663782550487052) (lf 548875)) (node (lf 846773498580074636) (lf 819741997224189982) (lf 9224471005331995918372) (lf 846773498580074636)) (node (lf 5436416071) (lf 8043564128240474112028) (lf 5436416071) (lf 5436416071)) (node (lf 14967070935) (lf 9298140900131284402234) (lf 14967070935) (lf 14967070935))) (node (node (lf 9961593105864873598986) (lf 3211535) (lf 8781343811501069385742) (lf 9961593105864873598986)) (node (lf 93091568025198314593337380) (lf 7526956208386795044880) (lf 134155988795496) (lf 93091568025198314593337380)) (node (lf 100949364644900102929432590) (lf 9150404802561591132190) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1621361844068098088) (lf 1157509776025010188) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 50031738724379) (lf 3359035) (lf 6567779563046216957974) (lf 50031738724379)) (node (lf 12416639129) (lf 6198817661073102192664) (lf 12416639129) (lf 12416639129)) (node (lf 1531287651155116117) (lf 9150404808059149271080) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 140203773255855) (lf 747687708901818404) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 303139) (lf 3375473) (lf 7305712378589747757082) (lf 303139)) (node (lf 12819325111) (lf 7600896311467144855576) (lf 12819325111) (lf 12819325111)) (node (lf 67626206978131) (lf 9150512897748741242926) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204444672183) (lf 1157540564901183538) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 4899151877) (lf 140204578889951) (lf 7453232280287582666764) (lf 4899151877)) (node (lf 855780697969049742) (lf 819750794189783086) (lf 9224173768856100552742) (lf 855780697969049742)) (node (lf 50033081278475) (lf 7600959364060951412764) (lf 50033081278475) (lf 50033081278475)) (node (lf 761937) (lf 9298239987019668127816) (lf 761937) (lf 761937))) (node (node (lf 97316511015053) (lf 3473689) (lf 111060204470286) (lf 97316511015053)) (node (lf 31339772796967) (lf 7895918111459421437968) (lf 8781560004074392862770) (lf 31339772796967)) (node (lf 8781650092566125297862) (lf 8043681222930297585694) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1925227) (lf 1157560353560641548) (lf 1925227) (lf 1925227))) (node (node (lf 119859250954395) (lf 3293511) (lf 97866601611286) (lf 119859250954395)) (node (lf 94905178124558541550665754) (lf 6346436649659320827928) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106587159) (lf 9150485872852442087464) (lf 48934106587159) (lf 48934106587159)) (node (lf 16175145169) (lf 1157536166049300518) (lf 16175145169) (lf 16175145169))) (node (node (lf 1324083581899038754) (lf 3424633) (lf 8781596019677272358938) (lf 1324083581899038754)) (node (lf 499745) (lf 7896134288639582126104) (lf 499745) (lf 499745)) (node (lf 138003542139035) (lf 8043618184630142189620) (lf 138003542139035) (lf 138003542139035)) (node (lf 2039929) (lf 1157560357452955718) (lf 2039929) (lf 2039929)))) (node (node (node (lf 5033385995) (lf 1056881) (lf 9002812825677532119052) (lf 5033385995)) (node (lf 11879702701) (lf 1144014369366392867) (lf 9076743931454231822374) (lf 11879702701)) (node (lf 1495245659191222346) (lf 6346436652957855711262) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 2105565) (lf 9298239990318203011150) (lf 2105565) (lf 2105565))) (node (node (lf 1237015) (lf 3195173) (lf 7748524301755060109326) (lf 1237015)) (node (lf 101717107957927) (lf 9371756716550672252944) (lf 9076707920249398837318) (lf 101717107957927)) (node (lf 14027448525) (lf 9371909846634584522782) (lf 14027448525) (lf 14027448525)) (node (lf 16980517069) (lf 1157555955648282638) (lf 16980517069) (lf 16980517069))) (node (node (lf 17044242358287) (lf 3227987) (lf 8781559988681230073878) (lf 17044242358287)) (node (lf 4094124085) (lf 7379472332187444281368) (lf 4094124085) (lf 4094124085)) (node (lf 135804116164759) (lf 9150666016837537234984) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727597867061) (lf 17248600134) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 2751782949) (lf 3539325) (lf 9002758795676143108132) (lf 2751782949)) (node (lf 1515681) (lf 6346391615862070296604) (lf 1515681) (lf 1515681)) (node (lf 1810525) (lf 9150485880549023481910) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812229816) (lf 1157559258746617938) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 112160656195725) (lf 3416479) (lf 9076842996352382992396) (lf 112160656195725)) (node (lf 133602945179827) (lf 1117010363385823299) (lf 130855172161606) (lf 133602945179827)) (node (lf 1810637) (lf 8043555122140730982430) (lf 1810637) (lf 1810637)) (node (lf 16577798375) (lf 9298276037806919712880) (lf 16577798375) (lf 16577798375))) (node (node (lf 14429708439) (lf 3522861) (lf 9224416950041839468558) (lf 14429708439)) (node (lf 9076626847213796245654) (lf 9371873810140984098832) (lf 9003083075740035301450) (lf 9076626847213796245654)) (node (lf 1522266157846519874) (lf 9150368779262130241576) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 69826438324303) (lf 1157552657650221078) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 122608365592731) (lf 3162467) (lf 9224110711864247484442) (lf 122608365592731)) (node (lf 16980091061) (lf 6715425574329711493144) (lf 16980091061) (lf 16980091061)) (node (lf 8120901717) (lf 8855256906177794457646) (lf 8120901717) (lf 8120901717)) (node (lf 1117027414004367540) (lf 17248927854) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1044936279962468516) (lf 954842291477438480) (lf 9224173767756588924964) (lf 1044936279962468516)) (node (lf 47834058006599) (lf 6641584557038233780252) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353237) (lf 9150666024534118629430) (lf 16980353237) (lf 16980353237)) (node (lf 140204713140411) (lf 1126035157578367094) (lf 140204713140411) (lf 140204713140411))))) (node (node (node (node (lf 2483134469) (lf 14020102025498824769596) (lf 6125057699778824273932) (lf 2483134469)) (node (lf 34637770711055) (lf 963857187447529502) (lf 111061815083046) (lf 34637770711055)) (node (lf 14027399367) (lf 7896026204447548293148) (lf 14027399367) (lf 14027399367)) (node (lf 14967038159) (lf 9372026955618059157562) (lf 14967038159) (lf 14967038159))) (node (node (lf 13892837519) (lf 3440913) (lf 6567779558648170446862) (lf 13892837519)) (node (lf 101716973740197) (lf 6198808649475800924176) (lf 135255903092846) (lf 101716973740197)) (node (lf 131405666967751) (lf 7600896314765679738910) (lf 131405666967751) (lf 131405666967751)) (node (lf 132506789404841) (lf 1157516373094875148) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 50031738707979) (lf 3350935) (lf 8781388851895389683734) (lf 50031738707979)) (node (lf 16711622837) (lf 6715326495137909162008) (lf 16711622837) (lf 16711622837)) (node (lf 14832804051) (lf 7822257249148155150376) (lf 14832804051) (lf 14832804051)) (node (lf 9372026984762365821102) (lf 17248321572) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 29139809902597) (lf 3482023) (lf 9002812833374113513498) (lf 29139809902597)) (node (lf 12819292335) (lf 7600959361861928157208) (lf 12819292335) (lf 12819292335)) (node (lf 52232909840411) (lf 9150548926545760272430) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310421719) (lf 1107983375673507890) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4899282961) (lf 140204578693311) (lf 111060070252556) (lf 4899282961)) (node (lf 8781505959783715618958) (lf 1080959575597105187) (lf 8781541983078813581350) (lf 8781505959783715618958)) (node (lf 99740291179273090748661770) (lf 8043699236229295472668) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1056857) (lf 9372081006510169096264) (lf 1056857) (lf 1056857))) (node (node (lf 7674638256168252850316) (lf 3277083) (lf 134149948997646) (lf 7674638256168252850316)) (node (lf 34638307680295) (lf 6715371526736136437776) (lf 8560235103986494619698) (lf 34638307680295)) (node (lf 8781650092566125265038) (lf 7896125284738862252062) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1630370142700265546) (lf 9529729038) (lf 1630370142700265546) (lf 1630370142700265546))) (node (node (lf 10478020867438799962124) (lf 3195211) (lf 127553416003606) (lf 10478020867438799962124)) (node (lf 138001394393243) (lf 6862945483724127797272) (lf 138001394393243) (lf 138001394393243)) (node (lf 47834326425623) (lf 7822347321140702724136) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846332147) (lf 1071947981584711718) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745435815) (lf 3187075) (lf 9003056027753991962650) (lf 11745435815)) (node (lf 401441) (lf 9371873814539030609944) (lf 401441) (lf 401441)) (node (lf 138003676356811) (lf 9371873829932193398836) (lf 138003676356811) (lf 138003676356811)) (node (lf 66528306077785) (lf 1157540566511796298) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 42333143965709) (lf 2105585) (lf 8560181039900245147660) (lf 42333143965709)) (node (lf 11879686313) (lf 981886979388497978) (lf 9076870032243798425638) (lf 11879686313)) (node (lf 14027432139) (lf 6862945487022662680606) (lf 14027432139) (lf 14027432139)) (node (lf 1777825) (lf 9371909876321398472788) (lf 1777825) (lf 1777825))) (node (node (lf 47832447049751) (lf 3162407) (lf 7748542316153569624078) (lf 47832447049751)) (node (lf 135802102669463) (lf 8043618164838932889616) (lf 9003056051943247773766) (lf 135802102669463)) (node (lf 14027432137) (lf 9371927861033094037534) (lf 14027432137) (lf 14027432137)) (node (lf 138554573144268) (lf 1157560353694859278) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 52231030431771) (lf 3391829) (lf 9224416954439885979670) (lf 52231030431771)) (node (lf 4094074925) (lf 6641611576436974796824) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061571270) (lf 9372080988917983051816) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1675407239156768820) (lf 17248632906) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 7046766629) (lf 3473791) (lf 108862657576996) (lf 7046766629)) (node (lf 2105505) (lf 6862900449926877265948) (lf 2105505) (lf 2105505)) (node (lf 6241869853) (lf 8855364996966898057270) (lf 6241869853) (lf 6241869853)) (node (lf 69827377979483) (lf 1157562557281550418) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 1171471) (lf 3547567) (lf 82472901722126) (lf 1171471)) (node (lf 133053122248883) (lf 1117012562409111587) (lf 115462277578826) (lf 133053122248883)) (node (lf 44535523139655) (lf 7600842271570151194654) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911047) (lf 88520082333708) (lf 16040911047) (lf 16040911047))) (node (node (lf 3825410071) (lf 3195187) (lf 9076897040647423164430) (lf 3825410071)) (node (lf 3825655861) (lf 9372062961325334003728) (lf 9224480033421971603530) (lf 3825655861)) (node (lf 133605361377491) (lf 7600869298665473605672) (lf 133605361377491) (lf 133605361377491)) (node (lf 13503521126143666798638) (lf 1157562553255018518) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 8191210140627843104918) (lf 3309923) (lf 8560036932408750424090) (lf 8191210140627843104918)) (node (lf 9298010295745849426076) (lf 6863008534118911098904) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8120901657) (lf 7600896323561772761134) (lf 8120901657) (lf 8120901657)) (node (lf 69827109511255) (lf 16510099574) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 26941055082509) (lf 1116971880478695440) (lf 7748542328248197529636) (lf 26941055082509)) (node (lf 1468220762355195970) (lf 7600815248872875294748) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 16980353181) (lf 8043681238323460374586) (lf 16980353181) (lf 16980353181)) (node (lf 139105067032763) (lf 78074720927756) (lf 139105067032763) (lf 139105067032763))))) (node (node (node (node (lf 1368215) (lf 9445872513900345000124) (lf 7453223273088327909388) (lf 1368215)) (node (lf 11142328850567662002190) (lf 1144001175226703902) (lf 134151559610406) (lf 11142328850567662002190)) (node (lf 15638077641) (lf 7527109337371195686940) (lf 15638077641) (lf 15638077641)) (node (lf 14966972575) (lf 9150512912042392404040) (lf 14966972575) (lf 14966972575))) (node (node (lf 1140973581) (lf 3211543) (lf 9224110705267177717774) (lf 1140973581)) (node (lf 134702322573477) (lf 7600761199080276983824) (lf 137455463252086) (lf 134702322573477)) (node (lf 113813078204559) (lf 8855274911780210950174) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905372803241) (lf 891801246301208588) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10404369013426501148682) (lf 3473729) (lf 6567788570245471715350) (lf 10404369013426501148682)) (node (lf 9150418326558640242840) (lf 7600770210677578252312) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16443449557) (lf 9150422822457658785832) (lf 16443449557) (lf 16443449557)) (node (lf 13577380161132323012656) (lf 1157562554194542628) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10773132750418740527108) (lf 3309941) (lf 8560181047596826542106) (lf 10773132750418740527108)) (node (lf 17114325167) (lf 8855337958876459368472) (lf 17114325167) (lf 17114325167)) (node (lf 67626072694811) (lf 9150566940944269787182) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204310323383) (lf 1157536168196784198) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1188989886728896516) (lf 9445881521099734106334) (lf 134149814779916) (lf 1188989886728896516)) (node (lf 3288719401) (lf 819754091852234787) (lf 7748542329347709157414) (lf 3288719401)) (node (lf 129207314784459) (lf 9371900838335818137628) (lf 129207314784459) (lf 129207314784459)) (node (lf 106390194915959185433296928) (lf 9372026965513663807564) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 14295474329) (lf 3440925) (lf 7453286324582622838798) (lf 14295474329)) (node (lf 65424633258007) (lf 7600833256674315042832) (lf 9076870038840868192306) (lf 65424633258007)) (node (lf 7583965263) (lf 8855364983772758523934) (lf 7583965263) (lf 7583965263)) (node (lf 16846282987) (lf 801729253887852558) (lf 16846282987) (lf 16846282987))) (node (node (lf 10478164998020239958028) (lf 3342667) (lf 137449020801046) (lf 10478164998020239958028)) (node (lf 138001260109979) (lf 7822176175558769311768) (lf 138001260109979) (lf 138001260109979)) (node (lf 119311441748167) (lf 9371873823335123632168) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880275) (lf 1157562554328760358) (lf 16577880275) (lf 16577880275))) (node (node (lf 15503532199) (lf 3277179) (lf 9224443978236673507354) (lf 15503532199)) (node (lf 1564849) (lf 8855401009271242670104) (lf 1564849) (lf 1564849)) (node (lf 138003407855771) (lf 9298140896832749518900) (lf 138003407855771) (lf 138003407855771)) (node (lf 113643749955258445145505848) (lf 1157559258209747018) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 80999653353768227677749252) (lf 3227907) (lf 7748542315054057996300) (lf 80999653353768227677749252)) (node (lf 16174686377) (lf 1117002666804314147) (lf 127555295051826) (lf 16174686377)) (node (lf 1679563) (lf 7895963155152276619294) (lf 1679563) (lf 1679563)) (node (lf 876611) (lf 9150666042126304673878) (lf 876611) (lf 876611))) (node (node (lf 1252047979033116695) (lf 3309863) (lf 9224281842053018107918) (lf 1252047979033116695)) (node (lf 135801968418983) (lf 9150485859658302554128) (lf 8560235117180634153034) (lf 135801968418983)) (node (lf 14027399313) (lf 7379472340983537303592) (lf 14027399313) (lf 14027399313)) (node (lf 138554572898476) (lf 10066599958) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 86441664369572614550798358) (lf 3318163) (lf 9224480004834669281302) (lf 86441664369572614550798358)) (node (lf 8389107757) (lf 7527055291976643887128) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061472918) (lf 9372026947921477763116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664576181) (lf 17248698450) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 128104447402149) (lf 711647908310794256) (lf 130852890460196) (lf 128104447402149)) (node (lf 680003) (lf 7822131141761518780444) (lf 680003) (lf 680003)) (node (lf 8389369933) (lf 9371900852629469298742) (lf 8389369933) (lf 8389369933)) (node (lf 69827243630683) (lf 1108013062487457896) (lf 69827243630683) (lf 69827243630683)))) (node (node (node (lf 43432789811215) (lf 3227913) (lf 8559964868217642598414) (lf 43432789811215)) (node (lf 31339638579237) (lf 1135043453861691459) (lf 135253487173706) (lf 31339638579237)) (node (lf 43435743043599) (lf 7379508364282998194206) (lf 43435743043599) (lf 43435743043599)) (node (lf 15503777959) (lf 141303216980001) (lf 15503777959) (lf 15503777959))) (node (node (lf 14563877015) (lf 3326259) (lf 6125012669280108625942) (lf 14563877015)) (node (lf 3825639465) (lf 6346382606463792283672) (lf 9076897090125446414440) (lf 3825639465)) (node (lf 133055538430163) (lf 9150395800859894513704) (lf 133055538430163) (lf 133055538430163)) (node (lf 132507192058063) (lf 17248239642) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 270367) (lf 3309929) (lf 108861986488346) (lf 270367)) (node (lf 4228341791) (lf 7822239225953552613400) (lf 4228341791) (lf 4228341791)) (node (lf 14564384921) (lf 8855337970971087274030) (lf 14564384921) (lf 14564384921)) (node (lf 1684415537923154006) (lf 16778272890) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 11068316686594672459788) (lf 963853888912646168) (lf 9224281854147646013476) (lf 11068316686594672459788)) (node (lf 13893181639) (lf 9371702679952213475356) (lf 13893181639) (lf 13893181639)) (node (lf 8523604059) (lf 8043699252721969889338) (lf 8523604059) (lf 8523604059)) (node (lf 138005018534075) (lf 8559928838321111941132) (lf 138005018534075) (lf 138005018534075)))))) (node (node (node (node (node (lf 286725) (lf 9298289549712696230074) (lf 82472767504396) (lf 286725)) (node (lf 12684992677) (lf 981870486714081308) (lf 9224416962136467374116) (lf 12684992677)) (node (lf 15503843527) (lf 6862972507520915324956) (lf 15503843527) (lf 15503843527)) (node (lf 8523604047) (lf 9371900854828492554298) (lf 8523604047) (lf 8523604047))) (node (node (lf 9961593097067841052682) (lf 3244301) (lf 84671925010446) (lf 9961593097067841052682)) (node (lf 64325255864357) (lf 6198790635077291409424) (lf 135254024044626) (lf 64325255864357)) (node (lf 61028197523471) (lf 7896026205547059920926) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129453998121) (lf 1157507577001721868) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 32437673631771) (lf 3359031) (lf 9076491721079005593622) (lf 32437673631771)) (node (lf 8120639513) (lf 7600761203478323494936) (lf 8120639513) (lf 8120639513)) (node (lf 1531274456747122770) (lf 7896026211044618059816) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 131407411798191) (lf 1157552657918656538) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1319069) (lf 3285391) (lf 134150754304026) (lf 1319069)) (node (lf 4228243487) (lf 9297978751853001097240) (lf 4228243487) (lf 4228243487)) (node (lf 14564270233) (lf 9371864819434403758126) (lf 14564270233) (lf 14564270233)) (node (lf 136905775538359) (lf 909824992068845618) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 2751602693) (lf 115457138711704186097745982) (lf 91268860657676) (lf 2751602693)) (node (lf 131404458746023) (lf 1144006672784883747) (lf 8560090982201348735014) (lf 131404458746023)) (node (lf 58829979623499) (lf 9150422815860589019164) (lf 58829979623499) (lf 58829979623499)) (node (lf 778321) (lf 9298122893429356281928) (lf 778321) (lf 778321))) (node (node (lf 5435957261) (lf 3375385) (lf 9224119712466432475150) (lf 5435957261)) (node (lf 16443154597) (lf 6862900443329807499280) (lf 9076689894855773044786) (lf 16443154597)) (node (lf 122609439662223) (lf 7600959365160463040542) (lf 122609439662223) (lf 122609439662223)) (node (lf 1080992019110232232) (lf 1098966829160628236) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 102265185861787) (lf 3211591) (lf 9002758787979561713686) (lf 102265185861787)) (node (lf 67624193450035) (lf 9150296712871999160344) (lf 67624193450035) (lf 67624193450035)) (node (lf 2007253) (lf 7822320299542938452008) (lf 2007253) (lf 2007253)) (node (lf 16175194289) (lf 1157522971909570598) (lf 16175194289) (lf 16175194289))) (node (node (lf 12081004709) (lf 3342711) (lf 7748542322750639390746) (lf 12081004709)) (node (lf 516145) (lf 7896125281440327368728) (lf 516145) (lf 516145)) (node (lf 138003542139091) (lf 9372062977818008420398) (lf 138003542139091) (lf 138003542139091)) (node (lf 9150697582724241866934) (lf 1157555959406379078) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 5033271307) (lf 1056895) (lf 7748434228663000907788) (lf 5033271307)) (node (lf 3288670225) (lf 1116992771199516707) (lf 9224281855247157641254) (lf 3288670225)) (node (lf 128657491853515) (lf 9371927859933582409756) (lf 128657491853515) (lf 128657491853515)) (node (lf 1826977) (lf 9371909873022863589454) (lf 1826977) (lf 1826977))) (node (node (lf 14228553880) (lf 3440927) (lf 9076599803072016171022) (lf 14228553880)) (node (lf 93696104730989123407855654) (lf 7600842263873569800208) (lf 8560199086184591867974) (lf 93696104730989123407855654)) (node (lf 7583965257) (lf 9371900839435329765406) (lf 7583965257) (lf 7583965257)) (node (lf 16980467917) (lf 1044923633766301710) (lf 16980467917) (lf 16980467917))) (node (node (lf 14832345229) (lf 3359055) (lf 7453376400973216923670) (lf 14832345229)) (node (lf 1126003273486450842) (lf 9297915701458217795608) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 122609976631447) (lf 9371909852132142661672) (lf 122609976631447) (lf 122609976631447)) (node (lf 9224480056519836713138) (lf 13288128545) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1384489) (lf 3441021) (lf 7748380198661611896868) (lf 1384489)) (node (lf 1548449) (lf 9372062965723380514840) (lf 1548449) (lf 1548449)) (node (lf 9224371956933029609626) (lf 8043618185729653817398) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641238745) (lf 1157552661676752978) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 112711552868493) (lf 3318163) (lf 9224281840953506480140) (lf 112711552868493)) (node (lf 1378133375302656034) (lf 1117009263874179107) (lf 111063962566726) (lf 1378133375302656034)) (node (lf 1712333) (lf 6862963501421172195358) (lf 1712333) (lf 1712333)) (node (lf 1990891) (lf 9372026973210245202010) (lf 1990891) (lf 1990891))) (node (node (lf 14429659287) (lf 3440941) (lf 8781695092272004923406) (lf 14429659287)) (node (lf 7010591510958326464662) (lf 7896134284241535614992) (lf 9003056054142271029322) (lf 7010591510958326464662)) (node (lf 12470404365078758056002) (lf 7600842277067709333544) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 69826572574799) (lf 909815645481811990) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 122606218076311) (lf 3490145) (lf 8560027925209495666714) (lf 122606218076311)) (node (lf 16980091067) (lf 9150368770466037219352) (lf 16980091067) (lf 16980091067)) (node (lf 8120901719) (lf 7600878309163263246382) (lf 8120901719) (lf 8120901719)) (node (lf 139104664330421) (lf 15972810785) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 828759099802173604) (lf 900799095143424016) (lf 8560090981101837107236) (lf 828759099802173604)) (node (lf 1736904) (lf 9297870667660967264284) (lf 1736904) (lf 1736904)) (node (lf 16980353243) (lf 9371909859828724056118) (lf 16980353243) (lf 16980353243)) (node (lf 13946306040904549089338) (lf 1157560360137310318) (lf 13946306040904549089338) (lf 13946306040904549089338))))) (node (node (node (node (lf 1161964990027087876) (lf 14020102025499227619388) (lf 84671790792716) (lf 1161964990027087876)) (node (lf 1433647) (lf 837756396606275614) (lf 9224480012531250675748) (lf 1433647)) (node (lf 5973286983) (lf 6862999529118679597084) (lf 5973286983) (lf 5973286983)) (node (lf 14967070927) (lf 9371927876426256826426) (lf 14967070927) (lf 14967070927))) (node (node (lf 10671497359) (lf 3244303) (lf 9076491716680959082510) (lf 10671497359)) (node (lf 11363716799950966136882) (lf 7600743184681767469072) (lf 135255500439656) (lf 11363716799950966136882)) (node (lf 114912858300615) (lf 9371765731446508404766) (lf 114912858300615) (lf 114912858300615)) (node (lf 1621357445551554600) (lf 738678858970333196) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 32437673615371) (lf 3391803) (lf 7305649325995941199894) (lf 32437673615371)) (node (lf 16711622839) (lf 6346391613663047041048) (lf 16711622839) (lf 16711622839)) (node (lf 14564368595) (lf 9371765736944066543656) (lf 14564368595) (lf 14564368595)) (node (lf 9372026984762366017742) (lf 11006148641) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 319523) (lf 3408241) (lf 7748434236359582302234) (lf 319523)) (node (lf 12819325103) (lf 7896044216647034552344) (lf 12819325103) (lf 12819325103)) (node (lf 51133398212635) (lf 9298086850338686091310) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775440087) (lf 1157552659529269298) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 4899282949) (lf 140204578889919) (lf 9076545758776975998988) (lf 4899282949)) (node (lf 1071961176731410598) (lf 927837185984806947) (lf 7453376409769309945894) (lf 1071961176731410598)) (node (lf 58829174300683) (lf 8043681221830785957916) (lf 58829174300683) (lf 58829174300683)) (node (lf 1056861) (lf 9372026963314640552008) (lf 1056861) (lf 1056861))) (node (node (lf 114908697059469) (lf 3490073) (lf 115458251046926) (lf 114908697059469)) (node (lf 31339772796951) (lf 8043492064049366286352) (lf 9002920932959310135346) (lf 31339772796951)) (node (lf 8191291231262545068174) (lf 9150485867354883948574) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8255299691) (lf 1125988426924900364) (lf 8255299691) (lf 8255299691))) (node (node (lf 119859250970779) (lf 3342663) (lf 108861718052886) (lf 119859250970779)) (node (lf 11585104751533025091610) (lf 6420223625954293252120) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 52232641470535) (lf 9298059825442386935848) (lf 52232641470535) (lf 52232641470535)) (node (lf 132506789224625) (lf 1157540564095877158) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1324087979945549858) (lf 3449251) (lf 9002956948562189631514) (lf 1324087979945549858)) (node (lf 1056829) (lf 8043708241229526974488) (lf 1056829) (lf 1056829)) (node (lf 122610245066955) (lf 9371846808334429126708) (lf 122610245066955) (lf 122610245066955)) (node (lf 66528440393833) (lf 1126008769299300422) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1155085) (lf 2105599) (lf 9076599801972504543244) (lf 1155085)) (node (lf 11879702697) (lf 1144014369366499382) (lf 9224317884044176670758) (lf 11879702697)) (node (lf 12249052440094493458444) (lf 6420223629252828135454) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1810593) (lf 9372026966613175435342) (lf 1810593) (lf 1810593))) (node (node (lf 30238650343447) (lf 3260709) (lf 8560181040999756775438) (lf 30238650343447)) (node (lf 101717107957911) (lf 7379517363785671557136) (lf 9224281872839343685702) (lf 101717107957911)) (node (lf 14027448521) (lf 8855419026968287068190) (lf 14027448521) (lf 14027448521)) (node (lf 16980517037) (lf 1157559254183215118) (lf 16980517037) (lf 16980517037))) (node (node (lf 34636696870935) (lf 3277139) (lf 9002920917566147346454) (lf 34636696870935)) (node (lf 4094124077) (lf 7527046284777389129752) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068487) (lf 9298239969427482083368) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528305913909) (lf 13556596769) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 57727112241189) (lf 3359103) (lf 9076545771971115532324) (lf 57727112241189)) (node (lf 2105529) (lf 6420178592157042720796) (lf 2105529) (lf 2105529)) (node (lf 6241869909) (lf 9371846809433940754486) (lf 6241869909) (lf 6241869909)) (node (lf 9445854497302006923448) (lf 1108000967859552338) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 112161729937549) (lf 3449251) (lf 9076870017950147264524) (lf 112161729937549)) (node (lf 133603213615283) (lf 1135024762163740707) (lf 134153707094086) (lf 133603213615283)) (node (lf 1679501) (lf 6715398556030482104350) (lf 1679501) (lf 1679501)) (node (lf 15638257863) (lf 9372063014101892137072) (lf 15638257863) (lf 15638257863))) (node (node (lf 14429905047) (lf 3359023) (lf 9003083042754686468110) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 9371900831738748370960) (lf 9076870052035007725642) (lf 9076653869361651826838)) (node (lf 120410953392339) (lf 9371729708147047514152) (lf 120410953392339) (lf 120410953392339)) (node (lf 69826438324271) (lf 1157559254720086038) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 122608365592727) (lf 3195235) (lf 91269800181786) (lf 122608365592727)) (node (lf 12684992669) (lf 7379508360984463310872) (lf 12684992669) (lf 12684992669)) (node (lf 5973385241) (lf 9150404811357684154414) (lf 5973385241) (lf 5973385241)) (node (lf 1135041812513849524) (lf 16375513121) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1044936280432255142) (lf 963849490866135056) (lf 7453376408669798318116) (lf 1044936280432255142)) (node (lf 12027664488512367419458) (lf 6715371533333206204444) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 14832803997) (lf 9372026953419035902006) (lf 14832803997) (lf 14832803997)) (node (lf 139105067229403) (lf 1157562559697469558) (lf 139105067229403) (lf 139105067229403))))) (node (node (node (node (lf 1237135) (lf 16980599029) (lf 90169349013516) (lf 1237135)) (node (lf 61026049777679) (lf 1080950779503992862) (lf 115459861659686) (lf 61026049777679)) (node (lf 14564270279) (lf 8043600157037493141532) (lf 14564270279) (lf 14564270279)) (node (lf 17114587351) (lf 9298276008120105762874) (lf 17114587351) (lf 17114587351))) (node (node (lf 13892968591) (lf 3457297) (lf 8560027918612425900046) (lf 13892968591)) (node (lf 12416622771) (lf 6420169578360718196752) (lf 137454926381166) (lf 12416622771)) (node (lf 114912858267791) (lf 7822257243650597011486) (lf 114912858267791) (lf 114912858267791)) (node (lf 136904835915977) (lf 9395511308) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10404224882845128286218) (lf 3375425) (lf 9076536757075279380502) (lf 10404224882845128286218)) (node (lf 12416524441) (lf 6862900447727854010392) (lf 12416524441) (lf 12416524441)) (node (lf 16443416787) (lf 7896044225443127574568) (lf 16443416787) (lf 16443416787)) (node (lf 9372026984762097385646) (lf 1044925284308811812) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10773132750418941878306) (lf 3506545) (lf 9224173762259030786074) (lf 10773132750418941878306)) (node (lf 12819292319) (lf 7822320290746845429784) (lf 12819292319) (lf 12819292319)) (node (lf 67626341195803) (lf 9298122879135705120814) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204310421687) (lf 1157560356110778418) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4899282969) (lf 140204310388959) (lf 115458116829196) (lf 4899282969)) (node (lf 1071961176664227982) (lf 1116988373153112110) (lf 9002902911963730853926) (lf 1071961176664227982)) (node (lf 99740291233316286277107722) (lf 9371864809538799108124) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 729121) (lf 9371873843126332932172) (lf 729121) (lf 729121))) (node (node (lf 936845490254913678) (lf 3293467) (lf 135249460641806) (lf 936845490254913678)) (node (lf 34638307680279) (lf 8043537100045640073232) (lf 8781596032871411892274) (lf 34638307680279)) (node (lf 8781650092016033906830) (lf 8043699237328807100446) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958123) (lf 10805690382) (lf 1958123) (lf 1958123))) (node (node (lf 10478164982626875817996) (lf 3244363) (lf 130851950936086) (lf 10478164982626875817996)) (node (lf 105015911276699) (lf 7379454317788934766616) (lf 105015911276699) (lf 105015911276699)) (node (lf 65426781003799) (lf 7896134297435675148328) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443662547) (lf 1157555957258895398) (lf 16443662547) (lf 16443662547))) (node (node (lf 127005338443943) (lf 3195259) (lf 9224416956638909235226) (lf 127005338443943)) (node (lf 96718788214909369626001440) (lf 7896161310237346398232) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356763) (lf 9371900851529957670964) (lf 138003676356763) (lf 138003676356763)) (node (lf 66528305946681) (lf 1044946175029739594) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 42334217707533) (lf 3162371) (lf 8781541968785162420236) (lf 42334217707533)) (node (lf 11879686289) (lf 1116994970222805027) (lf 108863597101106) (lf 11879686289)) (node (lf 14027432139) (lf 7379454321087469649950) (lf 14027432139) (lf 14027432139)) (node (lf 2105553) (lf 9371927890719907987540) (lf 2105553) (lf 2105553))) (node (node (lf 1252030385236410391) (lf 3211559) (lf 8560199055398266290190) (lf 1252030385236410391)) (node (lf 105015642841255) (lf 7600959357463881646096) (lf 9076843028238220197958) (lf 105015642841255)) (node (lf 16174948557) (lf 9372026940224896368670) (lf 16174948557) (lf 16174948557)) (node (lf 138554573144236) (lf 1157509776696098838) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 34636696838159) (lf 3424597) (lf 9076870023447705403414) (lf 34636696838159)) (node (lf 4094074909) (lf 6715398552731947221016) (lf 4094074909) (lf 4094074909)) (node (lf 8191327264458147414166) (lf 7895990184446622285868) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104933028083) (lf 14093533217) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 89464347826477860678582308) (lf 3506559) (lf 111061680865316) (lf 89464347826477860678582308)) (node (lf 9445588753034933305504) (lf 7379409283991684235292) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241820749) (lf 9150512902146787754038) (lf 6241820749) (lf 6241820749)) (node (lf 69827377979451) (lf 1071984265468428392) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 25839664226315) (lf 3383707) (lf 6567716508253387145230) (lf 25839664226315)) (node (lf 133053390684339) (lf 1117012562409111619) (lf 127556905664586) (lf 133053390684339)) (node (lf 44535523106831) (lf 7895990176750040891422) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911015) (lf 1319041) (lf 16040911015) (lf 16040911015))) (node (node (lf 5972893719) (lf 3227955) (lf 9224470993237368012814) (lf 5972893719)) (node (lf 3825655849) (lf 9372080975723843518480) (lf 9076843034835289964626) (lf 3825655849)) (node (lf 1089990970954121427) (lf 7822230227550390878248) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 13503584176538449985582) (lf 738678859909857306) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 8191210140627843104910) (lf 3342691) (lf 8781397861293667696666) (lf 8191210140627843104910)) (node (lf 1564735) (lf 7379517368183718068248) (lf 1564735) (lf 1564735)) (node (lf 14564384981) (lf 8043618181331607306286) (lf 14564384981) (lf 14564384981)) (node (lf 69827109511223) (lf 17248993398) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 33538124849165) (lf 1134986279256612880) (lf 8560199067492894195748) (lf 33538124849165)) (node (lf 1468220762757849154) (lf 7895963154052764991516) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1826911) (lf 8855337977568157040698) (lf 1826911) (lf 1826911)) (node (lf 140204578857179) (lf 6567680478356856487948) (lf 140204578857179) (lf 140204578857179))))) (node (node (node (node (lf 1630359) (lf 2089087) (lf 7748371178268217606156) (lf 1630359)) (node (lf 91277957943850287122137102) (lf 783718697226534947) (lf 135251071254566) (lf 91277957943850287122137102)) (node (lf 15638143177) (lf 7600896313666168111132) (lf 15638143177) (lf 15638143177)) (node (lf 17114587295) (lf 9371873840927309676616) (lf 17114587295) (lf 17114587295))) (node (node (lf 26939175854093) (lf 3227927) (lf 91268994875406) (lf 26939175854093)) (node (lf 16443154611) (lf 7895909104260166680592) (lf 7453376416366379712562) (lf 16443154611)) (node (lf 131406606491851) (lf 9150422816960100646942) (lf 131406606491851) (lf 131406606491851)) (node (lf 132506789159081) (lf 945844441829752844) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 102815008792731) (lf 3506497) (lf 7305658333195195957270) (lf 102815008792731)) (node (lf 1531963) (lf 7822131139562495524888) (lf 1531963) (lf 1531963)) (node (lf 1777877) (lf 9297996775047603634216) (lf 1777877) (lf 1777877)) (node (lf 111225898279995991730552880) (lf 11140382753) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 99517413531813) (lf 3211639) (lf 8781541976481743814682) (lf 99517413531813)) (node (lf 17114325151) (lf 9150485864056349065240) (lf 17114325151) (lf 17114325151)) (node (lf 67626072629275) (lf 9371927869829187059758) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204310192311) (lf 945864784204152902) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1188989886728962052) (lf 9445881521099733975230) (lf 135249326424076) (lf 1188989886728962052)) (node (lf 3288719377) (lf 963869282075574307) (lf 8560199068592405823526) (lf 3288719377)) (node (lf 129207314800843) (lf 9371909845535072895004) (lf 129207314800843) (lf 129207314800843)) (node (lf 1827037) (lf 9372062994310682837068) (lf 1827037) (lf 1827037))) (node (node (lf 14295670937) (lf 3473693) (lf 7748434229762512535566) (lf 14295670937)) (node (lf 34638307581975) (lf 7895981161854204739600) (lf 9224443991430813040690) (lf 34638307581975)) (node (lf 5436465169) (lf 9150512888952648220702) (lf 5436465169) (lf 5436465169)) (node (lf 16040943819) (lf 891801246435426318) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537361549) (lf 3375437) (lf 7453286328980669349910) (lf 10537361549)) (node (lf 855787295844221082) (lf 7895963151853741735960) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 135804250415315) (lf 7896161319033439420456) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880243) (lf 11945787425) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282355879) (lf 3342715) (lf 9224470999834437779482) (lf 12282355879)) (node (lf 1564833) (lf 9150548914451132366872) (lf 1564833) (lf 1564833)) (node (lf 138003407790235) (lf 9371927873127721943092) (lf 138003407790235) (lf 138003407790235)) (node (lf 113643749955257345633878072) (lf 1107996569813041226) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 8560199054298754662412) (lf 81000833945388945089052676)) (node (lf 16174686353) (lf 1117004865827602467) (lf 130853829984306) (lf 16174686353)) (node (lf 13758980237) (lf 8043537107742221467678) (lf 13758980237) (lf 13758980237)) (node (lf 876579) (lf 9372026971011221946454) (lf 876579) (lf 876579))) (node (node (lf 10671562903) (lf 3326247) (lf 8560235084195285319694) (lf 10671562903)) (node (lf 135801968418967) (lf 9371846788543219826704) (lf 8781596046065551425610) (lf 135801968418967)) (node (lf 16174948497) (lf 7600833269868454576168) (lf 16174948497) (lf 16174948497)) (node (lf 1957999) (lf 10805755926) (lf 1957999) (lf 1957999))) (node (node (lf 86441664369572614550798350) (lf 3375457) (lf 90170288537626) (lf 86441664369572614550798350)) (node (lf 8389107741) (lf 7600842268271616311320) (lf 8389107741) (lf 8389107741)) (node (lf 9076798001593970114710) (lf 9372062976718496792620) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134706483601589) (lf 15570108449) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 128104984289447) (lf 711647910458277904) (lf 134151425392676) (lf 128104984289447)) (node (lf 14295867593) (lf 7895918118056491204636) (lf 14295867593) (lf 14295867593)) (node (lf 6241755165) (lf 8043744286519220420662) (lf 6241755165) (lf 6241755165)) (node (lf 69827243630651) (lf 1157560359734657128) (lf 69827243630651) (lf 69827243630651)))) (node (node (node (lf 43433863553039) (lf 3260681) (lf 8781325797102559870990) (lf 43433863553039)) (node (lf 64325255864371) (lf 1144050653250650147) (lf 137452510462026) (lf 64325255864371)) (node (lf 61029271330891) (lf 8043591150937750011934) (lf 61029271330891) (lf 61029271330891)) (node (lf 9076870068535266164902) (lf 134151224172660) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14564139161) (lf 3375413) (lf 84672461881366) (lf 14564139161)) (node (lf 3825639449) (lf 6420169582758764707864) (lf 9224471042715391262824) (lf 3825639449)) (node (lf 133055538446547) (lf 9371756729744811786280) (lf 133055538446547) (lf 133055538446547)) (node (lf 140203907735759) (lf 801725399423000602) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 270365) (lf 3342697) (lf 111061009776666) (lf 270365)) (node (lf 8523341883) (lf 7896026202248525037592) (lf 8523341883) (lf 8523341883)) (node (lf 14564368585) (lf 9150485876150976970798) (lf 14564368585) (lf 14564368585)) (node (lf 1684415537923153974) (lf 17249026170) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 97318390243469) (lf 1080947480969109528) (lf 8560235096289913225252) (lf 97318390243469)) (node (lf 127008023060679) (lf 6862963500321660567580) (lf 127008023060679) (lf 127008023060679)) (node (lf 6376087583) (lf 9371864826031473524794) (lf 6376087583) (lf 6376087583)) (node (lf 9372081034555501134042) (lf 8781289767206029213708) (lf 9372081034555501134042) (lf 9372081034555501134042)))))) (node (node (node (node (node (lf 548869) (lf 9372076526007534436538) (lf 7453160222693544607756) (lf 548869)) (node (lf 11611185293) (lf 1116978477548199964) (lf 9076870031144286797860) (lf 11611185293)) (node (lf 1035945575865450695) (lf 7600842270470639566876) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 6375989279) (lf 8855419042361449857082) (lf 6375989279) (lf 6375989279))) (node (node (lf 9961593105863934074890) (lf 3293453) (lf 6567734522651896659982) (lf 9961593105863934074890)) (node (lf 64325524299813) (lf 6346364587667236257808) (lf 137453047332946) (lf 64325524299813)) (node (lf 61029271330831) (lf 8043600158137004769310) (lf 61029271330831) (lf 61029271330831)) (node (lf 66527500509225) (lf 725164211797442572) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 50029859676187) (lf 3424567) (lf 9224065673668950442006) (lf 50029859676187)) (node (lf 12416639157) (lf 7895909108658213191704) (lf 12416639157) (lf 12416639157)) (node (lf 12544308438262711230546) (lf 8043600163634562908200) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140203773452495) (lf 1157559254988521498) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1319065) (lf 3309935) (lf 135250265948186) (lf 1319065)) (node (lf 8523341871) (lf 9371765728147973521432) (lf 8523341871) (lf 8523341871)) (node (lf 16711884953) (lf 7896134300734210031662) (lf 16711884953) (lf 16711884953)) (node (lf 140204444672231) (lf 909824989921361970) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 4899086341) (lf 115457138711701987074490430) (lf 6567788564747913576460) (lf 4899086341)) (node (lf 131403384938639) (lf 963864884028997667) (lf 8781451911086266007590) (lf 131403384938639)) (node (lf 58829040082955) (lf 9297996768450533867548) (lf 58829040082955) (lf 58829040082955)) (node (lf 778273) (lf 9371909869724328706120) (lf 778273) (lf 778273))) (node (node (lf 5436219409) (lf 3408153) (lf 97866064740366) (lf 5436219409)) (node (lf 9002857885867424759972) (lf 7379409277394614468624) (lf 7748542335944778924082) (lf 9002857885867424759972)) (node (lf 131405532684431) (lf 7822320294045380313118) (lf 131405532684431) (lf 131405532684431)) (node (lf 1117020816129196200) (lf 1157559254048997388) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 119857371906203) (lf 3227975) (lf 9076545764274534137878) (lf 119857371906203)) (node (lf 67624193450011) (lf 9297870665461944008728) (lf 67624193450011) (lf 67624193450011)) (node (lf 1761367) (lf 7896107275837910876200) (lf 1761367) (lf 1761367)) (node (lf 132507192074449) (lf 891803996489564198) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1368103) (lf 3375481) (lf 9002920919765170602010) (lf 1368103)) (node (lf 516129) (lf 9371864807339775852568) (lf 516129) (lf 516129)) (node (lf 121510733439131) (lf 9372080992216517935150) (lf 121510733439131) (lf 121510733439131)) (node (lf 9372063017957162926262) (lf 1157559257941311558) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1812062219) (lf 1056893) (lf 8560090967907697573900) (lf 1812062219)) (node (lf 7583703081) (lf 1116992771199623222) (lf 8560235097389424853030) (lf 7583703081)) (node (lf 128657491869899) (lf 9372026939125384740892) (lf 128657491869899) (lf 128657491869899)) (node (lf 1810649) (lf 9371927887421373104206) (lf 1810649) (lf 1810649))) (node (node (lf 14228553884) (lf 3490079) (lf 9224173755661961019406) (lf 14228553884)) (node (lf 93696104730989123407855638) (lf 7895990169053459496976) (lf 8781560015069509140550) (lf 93696104730989123407855638)) (node (lf 5436416017) (lf 8043744273325080887326) (lf 5436416017) (lf 5436416017)) (node (lf 16980467885) (lf 1157552657113350158) (lf 16980467885) (lf 16980467885))) (node (node (lf 8117414157133615939724) (lf 3457359) (lf 7748542320551616135190) (lf 8117414157133615939724)) (node (lf 1126004372998078618) (lf 9371702677753190219800) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135804116164807) (lf 9298140890235679752232) (lf 135804116164807) (lf 135804116164807)) (node (lf 2007157) (lf 13288874054) (lf 2007157) (lf 2007157))) (node (node (lf 26940786663461) (lf 3473789) (lf 8560036937906308562980) (lf 26940786663461)) (node (lf 2105533) (lf 9372080980121890029592) (lf 2105533) (lf 2105533)) (node (lf 9224362949183415074970) (lf 9297996782744185028662) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445854497302812360920) (lf 1071972170840522834) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 112711552966797) (lf 3326211) (lf 9002956940865608237068) (lf 112711552966797)) (node (lf 1378133375436873762) (lf 1117009263874179139) (lf 115462009143366) (lf 1378133375436873762)) (node (lf 14027432077) (lf 7379472335485979164702) (lf 14027432077) (lf 14027432077)) (node (lf 16242262246) (lf 9298276025712291807322) (lf 16242262246) (lf 16242262246))) (node (node (lf 118209782161559) (lf 3457325) (lf 9003056021156922195982) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 9150512881256066826256) (lf 9076843030437243453514) (lf 9076653869361651925158)) (node (lf 1522263958689046594) (lf 7895990182247599030312) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 69826572574767) (lf 1157536164975558678) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 105014032031887) (lf 3514795) (lf 8781388854094412939290) (lf 105014032031887)) (node (lf 12685058221) (lf 9297942723055982067736) (lf 12685058221) (lf 12685058221)) (node (lf 5973401625) (lf 7822239238048180518958) (lf 5973401625) (lf 5973401625)) (node (lf 1135043461982863572) (lf 15973228654) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 8560118009301034123428) (lf 900799095143686160) (lf 8781451909986754379812) (lf 8560118009301034123428)) (node (lf 1736908) (lf 9371657643955939688476) (lf 1736908) (lf 1736908)) (node (lf 14832853149) (lf 9298140897932261146678) (lf 14832853149) (lf 14832853149)) (node (lf 140204713140467) (lf 1157560360539963508) (lf 140204713140467) (lf 140204713140467))))) (node (node (node (node (lf 106501) (lf 114852675792889672658288700) (lf 6567734521552385032204) (lf 106501)) (node (lf 26941189316623) (lf 900806791724818462) (lf 97867675353126) (lf 26941189316623)) (node (lf 7047028807) (lf 8043591149838238384156) (lf 7047028807) (lf 7047028807)) (node (lf 17114587355) (lf 9150666026733141884986) (lf 17114587355) (lf 17114587355))) (node (node (lf 13892722831) (lf 3260687) (lf 9224065669270903930894) (lf 13892722831)) (node (lf 11363716797751741530148) (lf 7895891089861657165840) (lf 137454523727976) (lf 11363716797751741530148)) (node (lf 131405666967755) (lf 7379535385880762466334) (lf 131405666967755) (lf 131405666967755)) (node (lf 1621361843598065704) (lf 1157515273583230988) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 50029859659787) (lf 3473723) (lf 7453223278585886048278) (lf 50029859659787)) (node (lf 12416622761) (lf 6420178589958019465240) (lf 12416622761) (lf 12416622761)) (node (lf 14564368595) (lf 7379535391378320605224) (lf 14564368595) (lf 14564368595)) (node (lf 9372026984762366017710) (lf 11007172644) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 417827) (lf 3441009) (lf 8560090975604278968346) (lf 417827)) (node (lf 12819325087) (lf 8043618169236979400728) (lf 12819325087) (lf 12819325087)) (node (lf 67626341195859) (lf 9371873826633658515502) (lf 67626341195859) (lf 67626341195859)) (node (lf 136905775440055) (lf 1071954578654478386) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 2751668241) (lf 140204578824415) (lf 97865930522636) (lf 2751668241)) (node (lf 1071953480082833550) (lf 963865983540641827) (lf 7748524314949199642662) (lf 1071953480082833550)) (node (lf 58829979607051) (lf 9371846795140289593372) (lf 58829979607051) (lf 58829979607051)) (node (lf 761889) (lf 9298276015816687157320) (lf 761889) (lf 761889))) (node (node (lf 792721505079378060) (lf 3195163) (lf 127552879132686) (lf 792721505079378060)) (node (lf 31339772698647) (lf 6346436645261274316816) (lf 9076707909254282559538) (lf 31339772698647)) (node (lf 8781587041621250719886) (lf 9298059819944828796958) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449960523) (lf 1157562552583929868) (lf 7449960523) (lf 7449960523))) (node (node (lf 1286173) (lf 3408201) (lf 111060741341206) (lf 1286173)) (node (lf 103916399648923) (lf 6641584554839210524696) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232641470487) (lf 9371846801737359360040) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445818464106941382832) (lf 1044926383820439590) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1324087980348203042) (lf 3506553) (lf 9224317877447106904090) (lf 1324087980348203042)) (node (lf 466993) (lf 9150512885654113337368) (lf 466993) (lf 466993)) (node (lf 138003676356819) (lf 9371864822732938641460) (lf 138003676356819) (lf 138003676356819)) (node (lf 66528440393785) (lf 1157562556476244038) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 15944059559947) (lf 2105597) (lf 9224173754562449391628) (lf 15944059559947)) (node (lf 11879702673) (lf 900822184887795747) (lf 9076843010646034153510) (lf 11879702673)) (node (lf 12249052440094493458444) (lf 6641584558137745408030) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1777873) (lf 9372062995410194464846) (lf 1777873) (lf 1777873))) (node (node (lf 47830836387863) (lf 3309861) (lf 8781541969884674048014) (lf 47830836387863)) (node (lf 135802102669491) (lf 7896026197850478526480) (lf 9224317901636362715206) (lf 135802102669491)) (node (lf 16174948559) (lf 9150566932148176764958) (lf 16174948559) (lf 16174948559)) (node (lf 16174915757) (lf 1107974028549603342) (lf 16174915757) (lf 16174915757))) (node (node (lf 52228882915351) (lf 3293523) (lf 9076707893861119770646) (lf 52228882915351)) (node (lf 4094124061) (lf 7600833261072361553944) (lf 4094124061) (lf 4094124061)) (node (lf 122609976533143) (lf 9372026945722454507560) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329169461) (lf 13557309514) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 57727649128487) (lf 3383707) (lf 9224119724561060380708) (lf 57727649128487)) (node (lf 1450145) (lf 6641539521041959993372) (lf 1450145) (lf 1450145)) (node (lf 6241869901) (lf 9371864823832450269238) (lf 6241869901) (lf 6241869901)) (node (lf 9445854496202495295672) (lf 1157560358258262098) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 112161730035853) (lf 3482023) (lf 6051207674188580175886) (lf 112161730035853)) (node (lf 133603213631667) (lf 1144031961552699427) (lf 135253218738246) (lf 133603213631667)) (node (lf 14832738445) (lf 6862972508620426952734) (lf 14832738445) (lf 14832738445)) (node (lf 15638257831) (lf 9372081028500401651824) (lf 15638257831) (lf 15638257831))) (node (node (lf 963870386419859607) (lf 3457327) (lf 9076870019049658892302) (lf 963870386419859607)) (node (lf 9076653868811560468630) (lf 9371909838938003128336) (lf 9076897073632771997770) (lf 9076653868811560468630)) (node (lf 133605092925651) (lf 6715425583125804515368) (lf 133605092925651) (lf 133605092925651)) (node (lf 69826438094895) (lf 1107974029086474262) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7010483411371519295630) (lf 3228003) (lf 7305658335394219212826) (lf 7010483411371519295630)) (node (lf 16980091053) (lf 7600869289869380583448) (lf 16980091053) (lf 16980091053)) (node (lf 8120901705) (lf 9297978763947629002798) (lf 8120901705) (lf 8120901705)) (node (lf 1135043461982617780) (lf 17248977012) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1044936280432255140) (lf 1080943082922598416) (lf 8781541981979301953572) (lf 1044936280432255140)) (node (lf 12027664488512367419458) (lf 6862945485923151052828) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16980353229) (lf 9372062982216054931510) (lf 16980353229) (lf 16980353229)) (node (lf 139105067229371) (lf 5682236762817187397644) (lf 139105067229371) (lf 139105067229371))))) (node (node (node (node (lf 1368207) (lf 16980599005) (lf 6567779557548658819084) (lf 1368207)) (node (lf 11142112670088899641358) (lf 1116979577059827742) (lf 127554489745446) (lf 11142112670088899641358)) (node (lf 15638012103) (lf 9371765730346996776988) (lf 15638012103) (lf 15638012103)) (node (lf 14967038111) (lf 9372062984415078187066) (lf 14967038111) (lf 14967038111))) (node (node (lf 927837191354318991) (lf 3490065) (lf 8781388847497343172622) (lf 927837191354318991)) (node (lf 12685058227) (lf 6862891436130552741904) (lf 135256305746036) (lf 12685058227)) (node (lf 122609439695047) (lf 7896044219945569435678) (lf 122609439695047) (lf 122609439695047)) (node (lf 128108608430249) (lf 10805673996) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10404368998033204142090) (lf 3408193) (lf 9224110709665224228886) (lf 10404368998033204142090)) (node (lf 16711622825) (lf 7379409281792660979736) (lf 16711622825) (lf 16711622825)) (node (lf 1745107) (lf 8043618178033072422952) (lf 1745107) (lf 1745107)) (node (lf 9372022478413690945710) (lf 1098968479837356068) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10773096719422698307588) (lf 3539313) (lf 7453376403172240179226) (lf 10773096719422698307588)) (node (lf 17114325175) (lf 7896107267041817853976) (lf 17114325175) (lf 17114325175)) (node (lf 67626072694859) (lf 9371909855430677545006) (lf 67626072694859) (lf 67626072694859)) (node (lf 135805995245751) (lf 1157562555134066738) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1188972293469110276) (lf 140204310388927) (lf 127552744914956) (lf 1188972293469110276)) (node (lf 1450033) (lf 1144009971319816227) (lf 9076689888258703278118) (lf 1450033)) (node (lf 99740291233317385788735498) (lf 8043708243428550230044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1056849) (lf 9371900864724097204300) (lf 1056849) (lf 1056849))) (node (node (lf 936845490254913676) (lf 3375389) (lf 137448483930126) (lf 936845490254913676)) (node (lf 30239992635415) (lf 9150341744470226436112) (lf 9076843017243103920178) (lf 30239992635415)) (node (lf 5436465229) (lf 7896134291938117009438) (lf 5436465229) (lf 5436465229)) (node (lf 2056427) (lf 9530515470) (lf 2056427) (lf 2056427))) (node (node (lf 10478164998020239958042) (lf 3260747) (lf 134150485868566) (lf 10478164998020239958042)) (node (lf 138001528610995) (lf 7527028270378879615000) (lf 138001528610995) (lf 138001528610995)) (node (lf 65427317907479) (lf 8855364989270316662824) (lf 65427317907479) (lf 65427317907479)) (node (lf 16443662515) (lf 1157559255793827878) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282306727) (lf 3219847) (lf 9003083049351756234778) (lf 12282306727)) (node (lf 1564861) (lf 9371900836136794882072) (lf 1564861) (lf 1564861)) (node (lf 138003407855819) (lf 9371909858729212428340) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445950943288) (lf 1157552661139882058) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 42333143932933) (lf 3195139) (lf 9002902897670079692812) (lf 42333143932933)) (node (lf 16174686381) (lf 927851479636181027) (lf 111062620389426) (lf 16174686381)) (node (lf 114912724082829) (lf 7527028273677414498334) (lf 114912724082829) (lf 114912724082829)) (node (lf 1712289) (lf 9372026969911710318676) (lf 1712289) (lf 1712289))) (node (node (lf 1252047977422454807) (lf 3227943) (lf 9002920913168100835342) (lf 1252047977422454807)) (node (lf 105015642841239) (lf 7896107262643771342864) (lf 9003083073541012045894) (lf 105015642841239)) (node (lf 14027432081) (lf 9372062969021915398174) (lf 14027432081) (lf 14027432081)) (node (lf 131957100478636) (lf 747686058896179222) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 52228882882575) (lf 3359067) (lf 9224443976037650251798) (lf 52228882882575)) (node (lf 8389107765) (lf 6862972505321892069400) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061571222) (lf 8043618180232095678508) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641320629) (lf 14094180434) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 97318121824421) (lf 3539327) (lf 115459727441956) (lf 97318121824421)) (node (lf 581699) (lf 7526983236581629083676) (lf 581699) (lf 581699)) (node (lf 8389369941) (lf 9371873831031705026614) (lf 8389369941) (lf 8389369941)) (node (lf 68727732002907) (lf 1157555961688080488) (lf 68727732002907) (lf 68727732002907)))) (node (node (node (lf 43431850270731) (lf 3178761) (lf 7305586271203111387150) (lf 43431850270731)) (node (lf 133053390700723) (lf 1144046255204073507) (lf 130855440597066) (lf 133053390700723)) (node (lf 52232104534087) (lf 8043564129339985739806) (lf 52232104534087) (lf 52232104534087)) (node (lf 16577781959) (lf 141300532297761) (lf 16577781959) (lf 16577781959))) (node (node (lf 10330573028833030774806) (lf 3277107) (lf 9224480000436622770190) (lf 10330573028833030774806)) (node (lf 3825655833) (lf 5829873772398985314328) (lf 9076870056433054236754) (lf 3825655833)) (node (lf 119861130461395) (lf 7896017203845363302440) (lf 119861130461395) (lf 119861130461395)) (node (lf 140203907735787) (lf 1157515274522755098) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 8191210140627843072142) (lf 3178857) (lf 9076545766473557393434) (lf 8191210140627843072142)) (node (lf 4228341815) (lf 7527091320773662916632) (lf 4228341815) (lf 4228341815)) (node (lf 14564384969) (lf 9371783754641110941742) (lf 14564384969) (lf 14564384969)) (node (lf 66528440148023) (lf 16778215457) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 11068316686594672459788) (lf 711652306357305368) (lf 9002920925262728740900) (lf 11068316686594672459788)) (node (lf 118211393167559) (lf 8043537106642709839900) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087639) (lf 9150485882748046737466) (lf 6376087639) (lf 6376087639)) (node (lf 140204578857147) (lf 7305550241306580729868) (lf 140204578857147) (lf 140204578857147))))) (node (node (node (node (lf 1630375) (lf 69827243729007) (lf 9002749775282748817420) (lf 1630375)) (node (lf 97318524477583) (lf 963862685005709347) (lf 137450094542886) (lf 97318524477583)) (node (lf 1044953874766045382) (lf 7822257242551085383708) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9371950412022486253726) (lf 8043744296414825070664) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 3288473615) (lf 3277079) (lf 7305658328797149446158) (lf 3288473615)) (node (lf 12416622757) (lf 8043483056850111528976) (lf 8560181060790966075442) (lf 12416622757)) (node (lf 122609439694991) (lf 9297996769550045495326) (lf 122609439694991) (lf 122609439694991)) (node (lf 136904835670185) (lf 1157540562351046668) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 120407194837147) (lf 3522881) (lf 7748380190965030502422) (lf 120407194837147)) (node (lf 33539064487963) (lf 7895918115857467949080) (lf 33539064487963) (lf 33539064487963)) (node (lf 16443449557) (lf 9371783751342576058408) (lf 16443449557) (lf 16443449557)) (node (lf 13577380161131920359472) (lf 11141390374) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 98967590600869) (lf 3252619) (lf 9002902905366661087258) (lf 98967590600869)) (node (lf 9371806279240076607646) (lf 9298059816646293913624) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 104576584825608357357961290) (lf 9150666020136072118318) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9372063017957968363734) (lf 1157540566243360838) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 1188989886728962064) (lf 9445881521099197104318) (lf 137448349712396) (lf 1188989886728962064)) (node (lf 7583703087) (lf 1116991671687872547) (lf 8781559997477323096102) (lf 7583703087)) (node (lf 1053962173398221003) (lf 8855419025868775440412) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1827033) (lf 9372081008709192351820) (lf 1827033) (lf 1827033))) (node (node (lf 14295670941) (lf 3490077) (lf 8560090969007209201678) (lf 14295670941)) (node (lf 65425170161687) (lf 6715398548333900709904) (lf 9224471013028577312818) (lf 65425170161687)) (node (lf 5436448841) (lf 9298086841542593069086) (lf 5436448841) (lf 5436448841)) (node (lf 16846250187) (lf 909815644944941070) (lf 16846250187) (lf 16846250187))) (node (node (lf 12684861595) (lf 3391821) (lf 8781451902290172985366) (lf 12684861595)) (node (lf 1126004373065261234) (lf 8043537104443686584344) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 119311441748119) (lf 8043744278822639026216) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315731) (lf 11946696754) (lf 16846315731) (lf 16846315731))) (node (node (lf 15503581351) (lf 3375485) (lf 91270471270436) (lf 15503581351)) (node (lf 2105535) (lf 9371909843336049639448) (lf 2105535) (lf 2105535)) (node (lf 9224371956933029675210) (lf 9372026952319524274228) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554793) (lf 1157560357721391178) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 81000834017446539126980612) (lf 3260675) (lf 8781559983183671934988) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 1080977167783411747) (lf 134152364916786) (lf 1466419)) (node (lf 14832738507) (lf 8855193846986918133790) (lf 14832738507) (lf 14832738507)) (node (lf 194620672196642) (lf 9372062999808240975958) (lf 194620672196642) (lf 194620672196642))) (node (node (lf 100615985504407) (lf 3457321) (lf 8781596013080202592270) (lf 100615985504407)) (node (lf 135802505322663) (lf 7600977371862391160848) (lf 9002956974950468698186) (lf 135802505322663)) (node (lf 1728595) (lf 6641611585233067819048) (lf 1728595) (lf 1728595)) (node (lf 69826572574827) (lf 17248206870) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 86441664369572614550765582) (lf 3408225) (lf 6567779565245240213530) (lf 86441664369572614550765582)) (node (lf 12685107381) (lf 7822203197156533583896) (lf 12685107381) (lf 12685107381)) (node (lf 1777753) (lf 7600869301964008489006) (lf 1777753) (lf 1777753)) (node (lf 139104933028053) (lf 15570575464) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 128105521160359) (lf 756683904920084496) (lf 135250937036836) (lf 128105521160359)) (node (lf 14228750536) (lf 8043492070646436053020) (lf 14228750536) (lf 14228750536)) (node (lf 8389369885) (lf 8855401025763917086774) (lf 8389369885) (lf 8389369885)) (node (lf 69827243499579) (lf 1157562558757945448) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 25840603750411) (lf 3293449) (lf 9002686725987477143566) (lf 25840603750411)) (node (lf 33538661834789) (lf 1144050653250650179) (lf 127557442535506) (lf 33538661834789)) (node (lf 52232104534031) (lf 6863008537417445982238) (lf 52232104534031) (lf 52232104534031)) (node (lf 1908841) (lf 639588115115261964) (lf 1908841) (lf 1908841))) (node (node (lf 972878685320454294) (lf 3391797) (lf 6567734527049943171094) (lf 972878685320454294)) (node (lf 8120639541) (lf 6862891440528599253016) (lf 9224471046013926146158) (lf 8120639541)) (node (lf 1744981) (lf 7379517376979811090472) (lf 1744981) (lf 1744981)) (node (lf 140203907735727) (lf 801725404724740122) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 270361) (lf 3457387) (lf 115459056353306) (lf 270361)) (node (lf 4228309039) (lf 8043600154838469885976) (lf 4228309039) (lf 4228309039)) (node (lf 16711885013) (lf 9298059828740921819182) (lf 16711885013) (lf 16711885013)) (node (lf 1684412239320891446) (lf 891810593559330866) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 11879686309) (lf 1116976278524944408) (lf 8781596025174830497828) (lf 11879686309)) (node (lf 14430052551) (lf 7600833263271384809500) (lf 14430052551) (lf 14430052551)) (node (lf 6376054863) (lf 8043708259921224646714) (lf 6376054863) (lf 6376054863)) (node (lf 9372081034555501134010) (lf 9002650696090946486284) (lf 9372081034555501134010) (lf 9372081034555501134010)))))) (node (node (node (node (node (lf 286731) (lf 2072701) (lf 6051225687487578062860) (lf 286731)) (node (lf 12684992653) (lf 783713199668355102) (lf 9224443983734231646244) (lf 12684992653)) (node (lf 1646665) (lf 7895990175650529263644) (lf 1646665) (lf 1646665)) (node (lf 8523603999) (lf 9150566947541339553850) (lf 8523603999) (lf 8523603999))) (node (node (lf 9961593105864873607183) (lf 3162383) (lf 7748326143371455447054) (lf 9961593105864873607183)) (node (lf 11363464596172608782372) (lf 6715299469142098378768) (lf 130857453863016) (lf 11363464596172608782372)) (node (lf 100948774286038799349235726) (lf 8855256897381701435422) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1621361844068098120) (lf 693631317086257164) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 50029725442059) (lf 3473719) (lf 90170020102166) (lf 50029725442059)) (node (lf 12416639145) (lf 8043483061248158040088) (lf 12416639145) (lf 12416639145)) (node (lf 1531287651155091538) (lf 8855256902879259574312) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 140203773452463) (lf 1157560354500165658) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1319057) (lf 3342703) (lf 137449289236506) (lf 1319057)) (node (lf 8523341855) (lf 7379535382582227583000) (lf 8523341855) (lf 8523341855)) (node (lf 1794139) (lf 8855364992568851546158) (lf 1794139) (lf 1794139)) (node (lf 140204444672215) (lf 1157536166854606898) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 2751668229) (lf 140204578889967) (lf 7305658327697637818380) (lf 2751668229)) (node (lf 131404458745999) (lf 819750793317302307) (lf 9076599816266155704358) (lf 131404458745999)) (node (lf 58829979639883) (lf 9371783744745506291740) (lf 58829979639883) (lf 58829979639883)) (node (lf 761945) (lf 9150566955237920948296) (lf 761945) (lf 761945))) (node (node (lf 82209907429036952849072140) (lf 3424537) (lf 108861181181966) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 7526983229984559317008) (lf 8560199075189475590194) (lf 1499191)) (node (lf 131406606491791) (lf 7896107270340352737310) (lf 131406606491791) (lf 131406606491791)) (node (lf 1117024664621220008) (lf 1107974028415385612) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 981886983952629915) (lf 3260743) (lf 9224119716864478986262) (lf 981886983952629915)) (node (lf 67623924949019) (lf 9371657641756916432920) (lf 67623924949019) (lf 67623924949019)) (node (lf 48934106587207) (lf 8043681228427855724584) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507192074417) (lf 909818394999078950) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 30239724216359) (lf 3408249) (lf 9224281848650087874586) (lf 30239724216359)) (node (lf 499769) (lf 7822347312344609701912) (lf 499769) (lf 499769)) (node (lf 138003542139083) (lf 9371765743541136310324) (lf 138003542139083) (lf 138003542139083)) (node (lf 9372058511608756486326) (lf 1107994370789785670) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 5033287691) (lf 1056889) (lf 8781451896792614846476) (lf 5033287691)) (node (lf 7583703057) (lf 1135007169977434147) (lf 8781596026274342125606) (lf 7583703057)) (node (lf 1679437) (lf 9372062967922403770396) (lf 1679437) (lf 1679437)) (node (lf 1810641) (lf 9150666037728258162766) (lf 1810641) (lf 1810641))) (node (node (lf 116560313417880) (lf 3178789) (lf 7453376396575170412558) (lf 116560313417880)) (node (lf 93696104730988573316399126) (lf 8855220860888101011472) (lf 9002920943954426413126) (lf 93696104730988573316399126)) (node (lf 7583965201) (lf 8855401012569777553438) (lf 7583965201) (lf 7583965201)) (node (lf 15772262573) (lf 1071945231530573838) (lf 15772262573) (lf 15772262573))) (node (node (lf 1302559) (lf 3195219) (lf 8560199059796312801302) (lf 1302559)) (node (lf 1548349) (lf 6420241640352802766872) (lf 1548349) (lf 1548349)) (node (lf 118211661586583) (lf 9371927866530652176424) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867093) (lf 13288611910) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 31338833174565) (lf 3506557) (lf 8781397866791225835556) (lf 31338833174565)) (node (lf 1515697) (lf 6198817663272125448220) (lf 1515697) (lf 1515697)) (node (lf 9224371956382669815962) (lf 8855337975369133785142) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302812360888) (lf 1157555960211685458) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 94568470151309) (lf 3350935) (lf 9076743917160580661260) (lf 94568470151309)) (node (lf 102816619602099) (lf 1117010363385823267) (lf 127556637229126) (lf 102816619602099)) (node (lf 14027432077) (lf 7527046288075924013086) (lf 14027432077) (lf 14027432077)) (node (lf 16040927463) (lf 9372063002007264231514) (lf 16040927463) (lf 16040927463))) (node (node (lf 12282224791) (lf 3506477) (lf 9076842997451894620174) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 9298086833846011674640) (lf 9224416983027188301898) (lf 9076653869361651925142)) (node (lf 1522266157712302146) (lf 8855220874082240544808) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 62129856700463) (lf 1157540563022135318) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 122606218076303) (lf 3539297) (lf 9076536759274302636058) (lf 122606218076303)) (node (lf 12685058205) (lf 9371729699350954491928) (lf 12685058205) (lf 12685058205)) (node (lf 5973385289) (lf 7896026214343152943150) (lf 5973385289) (lf 5973385289)) (node (lf 1135043461982863540) (lf 15972966510) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1044931881915957412) (lf 927820693310300176) (lf 9076599815166644076580) (lf 1044931881915957412)) (node (lf 1630279) (lf 6420223628153316507676) (lf 1630279) (lf 1630279)) (node (lf 14832804045) (lf 9371927874227233570870) (lf 14832804045) (lf 14832804045)) (node (lf 140204713140443) (lf 1157562559563251828) (lf 140204713140443) (lf 140204713140443))))) (node (node (node (node (lf 303109) (lf 14020102025499227422780) (lf 9002704739286475030540) (lf 303109)) (node (lf 61026184060967) (lf 927828389891694622) (lf 108862791794726) (lf 61026184060967)) (node (lf 12101532535098593321030) (lf 6863008536317934354460) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 14967070879) (lf 9298239979323086733370) (lf 14967070879) (lf 14967070879))) (node (node (lf 113810124972175) (lf 3293455) (lf 90169483231246) (lf 113810124972175)) (node (lf 11363716799950966136868) (lf 5829873768000938803216) (lf 134156391448686) (lf 11363716799950966136868)) (node (lf 114912858300559) (lf 7527109338470707314718) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905372803303) (lf 747686058225090572) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 50031738740763) (lf 3506491) (lf 7748371183765775745046) (lf 50031738740763)) (node (lf 12416622745) (lf 6641539518842936737816) (lf 12416622745) (lf 12416622745)) (node (lf 14832804051) (lf 7600896320263237877800) (lf 14832804051) (lf 14832804051)) (node (lf 8855513644349823500462) (lf 11006910500) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1351717) (lf 3457393) (lf 8781451904489196240922) (lf 1351717)) (node (lf 17114325179) (lf 7527172385566955733016) (lf 17114325179) (lf 17114325179)) (node (lf 52232909905947) (lf 8855401021365870575662) (lf 52232909905947) (lf 52232909905947)) (node (lf 136905775308983) (lf 1157559256599134258) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 4899151889) (lf 140204578824383) (lf 108861046964236) (lf 4899151889)) (node (lf 1071961176731410574) (lf 963865983540813870) (lf 8560181054193896308774) (lf 1071961176731410574)) (node (lf 99739700883462732043010058) (lf 7600977378459460927516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 729169) (lf 9372062992111659581512) (lf 729169) (lf 729169))) (node (node (lf 936836693155233932) (lf 3244315) (lf 130851414065166) (lf 936836693155233932)) (node (lf 65424767508503) (lf 6420223621556246741008) (lf 9224281861844227407922) (lf 65424767508503)) (node (lf 8781650092566125297806) (lf 7600977379558972555294) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8255266891) (lf 1157507577135939598) (lf 8255266891) (lf 8255266891))) (node (node (lf 51129237069837) (lf 3162443) (lf 115458787917846) (lf 51129237069837)) (node (lf 138001394393267) (lf 6715371531134182948888) (lf 138001394393267) (lf 138001394393267)) (node (lf 65426781003847) (lf 9371864816135868874792) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896691) (lf 1157552658723962918) (lf 16577896691) (lf 16577896691))) (node (node (lf 100617059377319) (lf 3539321) (lf 8781695098869074690074) (lf 100617059377319)) (node (lf 1056825) (lf 9298086838244058185752) (lf 1056825) (lf 1056825)) (node (lf 122610245066907) (lf 8855364995867386429492) (lf 122610245066907) (lf 122610245066907)) (node (lf 66528440295481) (lf 945866983227408458) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 24740957921293) (lf 2105593) (lf 7453376395475658784780) (lf 24740957921293)) (node (lf 16174686383) (lf 963872580610506787) (lf 9224416963235979001894) (lf 16174686383)) (node (lf 1495245659191222284) (lf 6715371534432717832222) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 2105561) (lf 9372081009808703979598) (lf 2105561) (lf 2105561))) (node (node (lf 47832447000599) (lf 3326245) (lf 9076689875064563744782) (lf 47832447000599)) (node (lf 135802102669479) (lf 9371765723749927010320) (lf 8781695123058330501190) (lf 135802102669479)) (node (lf 14027448465) (lf 9298140884738121613342) (lf 14027448465) (lf 14027448465)) (node (lf 16980222125) (lf 1107963582316724238) (lf 16980222125) (lf 16980222125))) (node (node (lf 52228882915343) (lf 3342675) (lf 9224281846451064619030) (lf 52228882915343)) (node (lf 8389107771) (lf 7895981166252251250712) (lf 8389107771) (lf 8389107771)) (node (lf 135804116066455) (lf 9372062974519473537064) (lf 135804116066455) (lf 135804116066455)) (node (lf 1675407239156768852) (lf 13557047370) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 7046766631) (lf 3441023) (lf 97867541135396) (lf 7046766631)) (node (lf 2105521) (lf 6715326497336932417564) (lf 2105521) (lf 2105521)) (node (lf 8389369947) (lf 7896134305132256542774) (lf 8389369947) (lf 8389369947)) (node (lf 2056315) (lf 1126015366369067090) (lf 2056315) (lf 2056315)))) (node (node (node (lf 918828892453732493) (lf 3514795) (lf 6124994650483552600078) (lf 918828892453732493)) (node (lf 102266796671155) (lf 1144031961552699459) (lf 137452242026566) (lf 102266796671155)) (node (lf 1695823) (lf 7379481342685233922078) (lf 1695823) (lf 1695823)) (node (lf 16577847527) (lf 9372081032898448162936) (lf 16577847527) (lf 16577847527))) (node (node (lf 1253401) (lf 3162419) (lf 9224443971639603740686) (lf 1253401)) (node (lf 1515577) (lf 9372026932528314974224) (lf 9224471026222716846154) (lf 1515577)) (node (lf 133605361361107) (lf 7379508369780556333096) (lf 133605361361107) (lf 133605361361107)) (node (lf 13503584177088541573198) (lf 1157560354231730198) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 8191075032088930599054) (lf 3260771) (lf 7748380193164053757978) (lf 8191075032088930599054)) (node (lf 16980091037) (lf 7896017195049270280216) (lf 16980091037) (lf 16980091037)) (node (lf 5973286937) (lf 9371765740242601426990) (lf 5973286937) (lf 5973286937)) (node (lf 2023543) (lf 16509747233) (lf 2023543) (lf 2023543))) (node (node (lf 1417261) (lf 1116971880478433296) (lf 9076689887159191650340) (lf 1417261)) (node (lf 1468216364308684866) (lf 7379454319987958022172) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 14832738461) (lf 9372080996614564446262) (lf 14832738461) (lf 14832738461)) (node (lf 139105067163835) (lf 6051171644292049518604) (lf 139105067163835) (lf 139105067163835))))) (node (node (node (node (lf 1630351) (lf 16980598973) (lf 7305649320498383061004) (lf 1630351)) (node (lf 11142328850567662002214) (lf 1116979577060089886) (lf 130853024677926) (lf 11142328850567662002214)) (node (lf 128107668906183) (lf 7379535384781250838556) (lf 128107668906183) (lf 128107668906183)) (node (lf 17114587343) (lf 8855365006862502707272) (lf 17114587343) (lf 17114587343))) (node (node (lf 1187857) (lf 3162391) (lf 9076536752677232869390) (lf 1187857)) (node (lf 12148170917) (lf 7379400270195359711248) (lf 137455329034356) (lf 12148170917)) (node (lf 131405532717255) (lf 8043618172535514284062) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905372803273) (lf 17248124940) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10404369013426366930954) (lf 3440961) (lf 91269531746326) (lf 10404369013426366930954)) (node (lf 16711622809) (lf 7526983234382605828120) (lf 16711622809) (lf 16711622809)) (node (lf 16443416787) (lf 8855274917277769089064) (lf 16443416787) (lf 16443416787)) (node (lf 1974385) (lf 1125990074983677985) (lf 1974385) (lf 1974385))) (node (node (lf 10773132748219717271556) (lf 3178869) (lf 7748524308352129875994) (lf 10773132748219717271556)) (node (lf 12819226783) (lf 8043681219631762702360) (lf 12819226783) (lf 12819226783)) (node (lf 50033349713947) (lf 8855419035764380090414) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204310323415) (lf 909835987185123398) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1188989885655154692) (lf 140203773386943) (lf 130851279847436) (lf 1188989885655154692)) (node (lf 3288719405) (lf 1144009971319988270) (lf 9224263840848648126502) (lf 3288719405)) (node (lf 120410416455883) (lf 8043735265026314502172) (lf 120410416455883) (lf 120410416455883)) (node (lf 663585) (lf 9371927886321861476428) (lf 663585) (lf 663585))) (node (node (lf 12147990681) (lf 3391773) (lf 7305712371992677990414) (lf 12147990681)) (node (lf 65424633258023) (lf 6420241635954756255760) (lf 9224416969833048768562) (lf 65424633258023)) (node (lf 5436465225) (lf 8043708244528061857822) (lf 5436465225) (lf 5436465225)) (node (lf 1925323) (lf 17248141326) (lf 1925323) (lf 1925323))) (node (node (lf 85837127663781805736280076) (lf 3293515) (lf 135249997512726) (lf 85837127663781805736280076)) (node (lf 138001528610971) (lf 7600815246673852039192) (lf 138001528610971) (lf 138001528610971)) (node (lf 65426780905495) (lf 9150512894450206359592) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846348531) (lf 1157560355305472038) (lf 16846348531) (lf 16846348531))) (node (node (lf 127005875314855) (lf 3244411) (lf 9076870025646728658970) (lf 127005875314855)) (node (lf 1564857) (lf 8043744270026546003992) (lf 1564857) (lf 1564857)) (node (lf 120410684874907) (lf 9150566944242804670516) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445950812216) (lf 1157555959674814538) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 42334217805837) (lf 3219847) (lf 9076689873965052117004) (lf 42334217805837)) (node (lf 11879653521) (lf 963880277192015907) (lf 115460666966066) (lf 11879653521)) (node (lf 14832738507) (lf 7822176178857304195102) (lf 14832738507) (lf 14832738507)) (node (lf 9445732885817342951584) (lf 9372062998708729348180) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1252047979033067543) (lf 3260711) (lf 9076707889463073259534) (lf 1252047979033067543)) (node (lf 100617327796375) (lf 8043681215233716191248) (lf 9076897071433748742214) (lf 100617327796375)) (node (lf 16174948553) (lf 9372080983420424912926) (lf 16174948553) (lf 16174948553)) (node (lf 138554170245292) (lf 1157516373765963798) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 86441664234464075638292494) (lf 3473755) (lf 9224470997635414523926) (lf 86441664234464075638292494)) (node (lf 4094009373) (lf 7379481339386699038744) (lf 4094009373) (lf 4094009373)) (node (lf 9076770979996205891734) (lf 7600977387255553949740) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664576213) (lf 14093918290) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101716168335525) (lf 684626310546522128) (lf 127554355527716) (lf 101716168335525)) (node (lf 614467) (lf 7600770212876601507868) (lf 614467) (lf 614467)) (node (lf 6241820701) (lf 8855392018564662329398) (lf 6241820701) (lf 6241820701)) (node (lf 68727731871803) (lf 1157559260223012968) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 25840603766799) (lf 3211529) (lf 7453160223793056235534) (lf 25840603766799)) (node (lf 1482805) (lf 1135043453861691427) (lf 134153975529546) (lf 1482805)) (node (lf 61028197556295) (lf 8855220868584682405918) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781927) (lf 141300800765985) (lf 16577781927) (lf 16577781927))) (node (node (lf 12416393367) (lf 3309875) (lf 6051225692985136201750) (lf 12416393367)) (node (lf 8120639543) (lf 6198808653873847435288) (lf 9224444021117626990696) (lf 8120639543)) (node (lf 133055269994707) (lf 8043591156435308150824) (lf 133055269994707) (lf 133055269994707)) (node (lf 140203907735783) (lf 10805788698) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1318945) (lf 3211625) (lf 97866870046746) (lf 1318945)) (node (lf 4228341807) (lf 7600878297068635340824) (lf 4228341807) (lf 4228341807)) (node (lf 16711885015) (lf 7600959373956556062766) (lf 16711885015) (lf 16711885015)) (node (lf 69826975031351) (lf 16778535034) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351112876781576204) (lf 927825091356811288) (lf 9076707901557701165092) (lf 1351112876781576204)) (node (lf 127007486189767) (lf 9150341751067296202780) (lf 127007486189767) (lf 127007486189767)) (node (lf 6376087631) (lf 9371846811632964010042) (lf 6376087631) (lf 6376087631)) (node (lf 140204578660539) (lf 7453124193896525578252) (lf 140204578660539) (lf 140204578660539))))) (node (node (node (node (lf 108862792450190) (lf 69826975227999) (lf 9076536751577721241612) (lf 108862792450190)) (node (lf 131403519221927) (lf 1080956277062172707) (lf 7305712385186817523750) (lf 131403519221927)) (node (lf 1663051) (lf 8043618171436002656284) (lf 1663051) (lf 1663051)) (node (lf 778333) (lf 8855401035659521736776) (lf 778333) (lf 778333))) (node (node (lf 5435957263) (lf 3293463) (lf 8560036925811680657422) (lf 5435957263)) (node (lf 16443187381) (lf 6198817656675055681552) (lf 8781541989675883348018) (lf 16443187381)) (node (lf 131405532717199) (lf 9371783745845017919518) (lf 131405532717199) (lf 131405532717199)) (node (lf 1117024664621465800) (lf 1157552656979132428) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 120409073885339) (lf 3547567) (lf 8560036930209727168534) (lf 120409073885339)) (node (lf 67624059232283) (lf 8043492068447412797464) (lf 67624059232283) (lf 67624059232283)) (node (lf 16443482325) (lf 7527172394363048755240) (lf 16443482325) (lf 16443482325)) (node (lf 16175194345) (lf 11141128230) (lf 16175194345) (lf 16175194345))) (node (node (lf 11544101029) (lf 3277175) (lf 9076689881661633511450) (lf 11544101029)) (node (lf 516157) (lf 9371846792941266337816) (lf 516157) (lf 516157)) (node (lf 104576584825608357357961242) (lf 9298239972726016966702) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372063017957968363702) (lf 1157552660871446598) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1006739467) (lf 9445881518900173848766) (lf 7305712370893166362636) (lf 1006739467)) (node (lf 3288703017) (lf 927841584031383587) (lf 9002920926362240368678) (lf 3288703017)) (node (lf 119860593524939) (lf 9150566931048665137180) (lf 119860593524939) (lf 119860593524939)) (node (lf 1827025) (lf 8855401038958056620110) (lf 1827025) (lf 1827025))) (node (node (lf 12080873624) (lf 3359007) (lf 8781451897892126474254) (lf 12080873624)) (node (lf 65424633159703) (lf 7379481334988652527632) (lf 9224480020227832070194) (lf 65424633159703)) (node (lf 7583965261) (lf 9371873817837565493278) (lf 7583965261) (lf 7583965261)) (node (lf 16175161549) (lf 1157536164438687758) (lf 16175161549) (lf 16175161549))) (node (node (lf 14832345243) (lf 3457357) (lf 9076599807470062682134) (lf 14832345243)) (node (lf 9224227824150620029082) (lf 8855193843688383250456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122609976631495) (lf 8855401018067335692328) (lf 122609976631495) (lf 122609976631495)) (node (lf 16846315699) (lf 11946434610) (lf 16846315699) (lf 16846315699))) (node (node (lf 15503646887) (lf 3391869) (lf 6567788577942053109796) (lf 15503646887)) (node (lf 1548473) (lf 9298140881439586730008) (lf 1548473) (lf 1548473)) (node (lf 8191345281055680184474) (lf 9372062981116543303732) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554777) (lf 1126010968322555978) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 95118293082253) (lf 3285391) (lf 9002920912068589207564) (lf 95118293082253)) (node (lf 32439284441139) (lf 1117005965339246659) (lf 135251876560946) (lf 32439284441139)) (node (lf 121509793849485) (lf 9150341752166807830558) (lf 121509793849485) (lf 121509793849485)) (node (lf 1925351) (lf 9372081014206750490710) (lf 1925351) (lf 1925351))) (node (node (lf 118208171548823) (lf 3375405) (lf 9002956941965119864846) (lf 118208171548823)) (node (lf 135802505322647) (lf 7896125277042280857616) (lf 9076743951245441122378) (lf 135802505322647)) (node (lf 50033618231379) (lf 6715398561528040243240) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856929871) (lf 1157522970835828758) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 87421577519247) (lf 3440993) (lf 7305649328194964455450) (lf 87421577519247)) (node (lf 12685107373) (lf 7895990173451506008088) (lf 12685107373) (lf 12685107373)) (node (lf 5973401685) (lf 9371756733043346669614) (lf 5973401685) (lf 5973401685)) (node (lf 139104933028021) (lf 15570313320) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 128104984289445) (lf 783705503086960656) (lf 137449960325156) (lf 128104984289445)) (node (lf 14228750536) (lf 8855148809891132719132) (lf 14228750536) (lf 14228750536)) (node (lf 14832853205) (lf 9150548930943806783542) (lf 14832853205) (lf 14832853205)) (node (lf 13946306041455445885018) (lf 1157559260625666158) (lf 13946306041455445885018) (lf 13946306041455445885018)))) (node (node (node (lf 43433863667727) (lf 3326217) (lf 9076473702282449567758) (lf 43433863667727)) (node (lf 64325524299827) (lf 5756068777307456864272) (lf 130855977467986) (lf 64325524299827)) (node (lf 61028197556239) (lf 7379517371482252951582) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528037642313) (lf 725157614727577612) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1269787) (lf 3424565) (lf 7305604289999667413014) (lf 1269787)) (node (lf 3825541145) (lf 7379400274593406222360) (lf 9224480053213180903534) (lf 3825541145)) (node (lf 64327403610195) (lf 7600878305864728363048) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507191861423) (lf 891801247240732698) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 270353) (lf 3211631) (lf 127553684439066) (lf 270353)) (node (lf 4228309023) (lf 8855256894083166552088) (lf 4228309023) (lf 4228309023)) (node (lf 14564368537) (lf 9371846805035894243374) (lf 14564368537) (lf 14564368537)) (node (lf 1684415537855774774) (lf 1157533967831318578) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 11879686285) (lf 711654507528044572) (lf 9076743930354720194596) (lf 11879686285)) (node (lf 15503794375) (lf 8043555121041219354652) (lf 15503794375) (lf 15503794375)) (node (lf 8523604055) (lf 8855364999165921312826) (lf 8523604055) (lf 8523604055)) (node (lf 9372081034555501002938) (lf 9076437672385918910476) (lf 9372081034555501002938) (lf 9372081034555501002938)))))))
set_option maxRecDepth 524288 in
private def p40708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa5c13893ed836a06829f5d3eb0b2e199439f874125094fae93d93c98e7e19929dcc6770cea007a44ec1490042008c00693c9113a4ee481653e9926625229f3c08927bf4f6449253b980064ee244ed3c9004600840a4889d025a0324006800f27bd4f963388664a7c710d449a89310636215c13a8899054e034a9e0c35b27814f7e74a903b27be404a9f0c66f0cc94f7e39d829704e2031405f82cd27bb15fc07e53db91aa4f664ce888a8a5b14b42948638a7af0a5c13853d5a76a47529e9c8270cde1e9a9e8c54509f54f3e39f86650d724ed493f53cd939a242244ec003057e22729e5c6b90cc94f260968097278f11ac03453c58ce219d494846039086180c41253c3908620929e0c8450bba0ecc09c8915277f270445b53bd90921c6c9ddc3b3131e264448c53b9856a22729dbc46123a54ed628a84f8926b001400081191162217c49a8434913b034c44e885f11ae06aa9d9c949276326744db53af88d601ba9d6c63912aa27344ad53ab882a10129d4c297053640729d3c73b0cc94e9639d87a2928727344a153a384de09d439d873f052e482a9d0c46100d14e7e15181a2a7334da40d4496b92d61972315c8fd11fe21a4435891511720ecc3158138a72b235c9c9c98311394d5e428884d1096393c3728e489a33084c75b4d1790a2213c68c8d0d0cfe345a98fc73926ad139e0d2885110960f3c1de931f0d72139c385870d012608a2494c95912514cee99d843490b3216400544e789ce3be2433c8db09d2219c4a744e7a63e19bc7b984e7263e1ae4426884b0e7e0ef40d283cf10a24e6438882290ff6199c9c993950c9219042df8f610ce219bc0d2884f0c9e19041e583bd26823db43d580131dba0bac2ac82bf0a6e377a9ccd31f0d72139c39f884d10961fec2c3939307aa4e5432486410b7e11bc7a88049273224c442b892307e64e76292939b8a2a13da9ccc851109a10bc9cbc4470da14e569c983d5263e199c338866f09ce1ae4426884b0e7e1fec2c3818b0c9e19042da8551272a4e5c7b9852f09d2251c42b88d3124606a41f88f611cb321444278e58a72f2144425820b0e2211bc9c38f72a72b4c7c35c884d1096139c39f87fb0b6a3d629c9d31f0ce23d22431c00b10c3218c4305391a6560fba9c6c86711b53e7646d83f31eff219c49544e7a63e1ae40d2818b10a2213c426884b0c92190427387370cde1fec3fe93570e161e743cf8587063616fc2378525054e125c7bf826526c623c47ce938b90ae0f5449183f29eff3e247bf937d87b24e129bac9b51111139e1de931f0d722144426884b078a139c9ba535583164d540d644e7877a4c7c35c884d10960f14273937ca6ff0f540c58851109e1a7c350840703860fbc0d493659252256446c44e788de4dfc0d283bd07960b9498f858726ca16d424b84371e920f549c58fcd09ce215c491938c89cf251c273938f89fa0f929c5c3d50d72062c428884d10960adc9c5885711e2099418d87fd0cc21c3410581ad11b2218c494938d87de101c1f0538b87aa062c428884f11a6248c0d583f307de070c297840727121a9c7e15365877a4c7c35c884d1096192432083c526ca16fa9c4c851109e1a0c3428de8a70f0f649c34e598d061a1472c537fa63e1ae4426884b078a0ef49bf8f8926cb1cf49b2537f9f264c7c9c5937f09ba19243208587271216fa9c5c6b910a2213442583c5077a4dd69ba870aa7130f6423784971efe4e1e297938587e613a49c1c923270326d44a3537fa63e1ae4426884b078a0ef49bec33b100124ce4ce8932a63f213442583c5077a1ad498f88010ff61cfc19d485390a6002a9a6c18b2699233e43388cea6f7116c1f2537987b2139a9bbc6690cd63f942978fa4a643002c9908198a6eb19849b24dd18dda1b946e846df8dbe19729afc18b26bd4dce2979362a6e30f643a4874704c64d84273536f92b225324b7c96f0cb94db632e84e712df25bc9b5c98312954c7e98f86b50c9219042df936790a221349b353698cba234c4da896aa6cf1164368536586761ff29b1c3d909d209949b0c94d12b223da9afc21303594c7e35a85b5263d4d764da88f0a6b7072c0d5535983160adc99fc65d267e09929abc84f10960f2c1de879d0f3e1524171535591a6215c4788264a6a74c34478535184c223c442b88d303554d3e15a8eeea69b0adc132534b92de1972463c9b1118d4d269a3933f0cb94d1e1408262a68b14540625343a61e24ca9a0c84f109a145c3b2533f92de23d64c188f4a67b10cc99dc00b12664ce64ce8858a63f3da4428884d0da24c7c3568f50a63f111c2c3931ea66b1ddc6d1531fa66a216c4b6931f1ea14cde3ba8e4ca66b24cc77c8f5107ae01242195333909e213414c8766a65b4cb421a493792b224da998d32d08654cbe00b84a89a932144427884b1a9e35243728ce8a65b4c64499532ba63624c2994c84f109615143ce532787ae1972514c84f109628a451b877314654c961eb88511096365c6cd86e308694c8e14d8766a643231c4d88852a63f0f5c0c5865ca63b25ac98dc9b512454c6642d931792da19726aec84f109a35746c487491b154c563ce82db0aa54c4e00d82eaa623151c27d530f933a25b2986c9b511a54c2e1ea83d71f314c260c58f20a60f062c0d653058cee1e7a981c18d04c1138e1ec84e2a6030f3c1e581af03c9) (ReplayFast.packedGroup 6 0x2c8c1aa874905fa0a3c47e8869122a0ecc1bd83810226034c456942d936a2262a12c841109621344278b27164a2c8c1c2940b86aa0bf480ac749202905b6007800d02fe027c04e80230042009407f8149037a18ac0648071030205b40b78393072e0e6c31e863f0c2a18646538cad2846502c595807b166d508e5ab807b1721502e1dc8021001e502c0f686950d3a1e948ee940f8ee61ddc5dd540b8192329244ec34905e2097c1d9889d050d32b65b3807b1761329e5a9807b16ed329665081eb003a1072650c1d9082a007a63ccb5100f62db2632cafb00f62c0a315c0c900e20614444855d0c7a1914327857f0b0616142bc816f18a6329c6528cab17a6211c05b8c790e960bf4315875b0ba617546508cad06de0f4c0a2837300ca31941a89015851e0ecc44ec8fd138224523adc8470a122544434895d134e18e429a87b68c5709446328351051e23fc43588e303e906f60a480ff01920084011809d02fe01c4006800f037a1f3c3ad82ef076e0efca00889d16120c341838b0f162218ac1a093f8913b0efc1db831328160d04628475b837a22740a480c9004a0084011809f02fe1d6ca0d8b09281e4052a0ec5810f95405658a87cf025a0034a12800d001e508ca0e829506ba0a8458983272029509e08c8949115f2674457540f81920524a0d940ea84b03041de83b50a42148ca13881906b62c92a07c0210eb6009458a8097025a0304096901187b601a20dec14901fe03240128021004602740bf8071001a003c0de9011076e5004096940f078e0efc096830f0626314c6268353018a50ac62483db284a3152a15c1a10411509e1ed8b170bb604e445d886d127e113a808c00f001a05fc04e8021004a03243ad814928362c548089426a8531ad436b5427825a0304585835707b62c5ca12c5db0272501e45d886d11ca07e2808c02101921d6c0a48023001e00340bf809f004a06f444e940728362c2409694250336408480880c12842148ca0a5425a836508e09680bea8430cd4169873f04e9506e064941aa80f0524a03541f8d3a1f32a03c12d280e2c2405f941d0542404aa0ece9720463a541e981d520253a3635a86d49d1709441b2819b1d1a3a2c1e9541184a20d940cd8208a80f04b40648889280e15742bf85830b0a15e46328ca7194a32ac1ab85d7108e04e445b88b910d221ac4ae89530a5a140a315c3530c55500e0c288890c9e0f4a9fec139051e22e44d588fe9f7f1cdc332475b81fe01c40c093fd02d906f60de814901fe03240108023013a05fc038800d001e1d6c17783b7077e500419d93f9069a502c584830d060e2c3c3158b108eb73efc0de812d0292032401280210046025c038941128361d6c9fec0ff27fa0424a01541b911215fca0cc58307c5504609680ff01925004a08875b96122c5406080bf0eb65054a0bc3db00dd50560cd941386ca0a92a08c12d280e019a7dfc1bd025a052407f80c90042008c04e817f00e200340078fbf076e0efca00833b27f2502ca07cb09281b0c3405f540b869a0bbc187831306123134627862b84be0dd43158286a81319b43324fbf9f7e06f4096814901920094011809700ce03fc038940b076a0ee41dd940d0182502405f540d911218f42bf85830b0a05bc0628c53054a07b40f1866d0eca1b14332540ba802501c06080bf06ca502629182a4a80f0614444864f0afe160c0628c53280b0d9412883d29f7f04b47df5403877601c40b783970c7a183c30c888916c201ec5d55401830205b29ffc6b50cc94ff61dd807102de0e341cb863d0c3222249fdcb8900f62d529fac33b27ea05b458993cf19194fe6628831316254fde45e83b310de246a9fac181030a2c4a9f9cb43279e34aa9f7c181030a2c229f6cf411e7a0f4a9f5c82f0e194f8e78e8f2107a54f761c4833aa76f0a740eb81a0a75f02fc9ea80c4a49731bc9e78b0c837b06f4096814901920084007800524961cec39f8741275e482c900853301aa13a49c0d38111314ebe14b80bf018a068418993d4a49706f444e812d02920084038800f000a00049db924b275e01ec9f186a90d5a46f48ec93d78ce619929d7c0ff019200840118097001e00049ee82a701a6226442b88ad02320c6c13993af060a0d948de8f0d1e220b4c0b693d707a54f7607f8023012e09d413893eb275e0d7400793d723be3c34788833505260f4a9ebc24904a2312a925c1bd0292008400093d7054e034c44c8857115a046418d91f9852e09ca0dec89d025a032400781bd0b2e47e439f87412402492c14b81a1017e03140eb93d58afe22228fcc1bd0b2e161c09691f8a4870a5c05f51f9801e4f547dfc097040a019a0dec1bd0416227409680c9012e003c9db873f00d23efc22d91f89f7f1cfc92186611f7e09a49f6524388b6490a7dfc45b24863efc0e0829703ae02fc9ee80c4a76f04b404b800f00d24fbc9db53f18ce607029f7c12d012e01a444e80c927ae0a5c22d81a1036a0c1c05f80c51e4e4f729e7c1850b0603f2444c18501f906f644e812d02920324011809700d2111c2c380ff00e2003c22d88890cc24f3c2cb93f1037e06f40dc827518964fae0c0838d02d94f3e330921123a606fc9eb48898b0e003c9f586630d524fbc2cb93f1003a222423f8479279e49ba444c005000202242188889136a24c29f8d3b524254fbe331921123a6)) (q (ReplayFast.packedGroup 6 0x33dc67c8cf50ba2158c470c13311bf18e445b89c112b922b60bf88ad11be0d4c09888b7117221a4435891511fe0ecc14382b31a160e1466f48df97e201ec5f348ad99ba01ec67841418b960502315d3f7026107d61d981f5122a06f64e088e082db17242f285eb163e2c6c0a0c5f52899044e0bf809f013a008c0108149037a050403880c901fe0edca00816d16120c545918001001e0c3458783071622211c44e8113115a215c44c80d50ac64fe457a83cb077e0bbc31581430e8a1d2c3a48b1b164a17ac40c87ed04e20cea44ec375113918ae0bf809f013a008c0108025029206f40a08071019203fc1db940102da2c2418a8b23061a2c3c58a8af5077e0bbc000835106922c2c0898507115a2c5c42b889901aa158c1d58b1b0e96174c3ad43ab878e0edc038857b057a2c3403d8b1909960fe447181dd08390af60d8822882db0efc17780ff001e0004187831306120c5c5e38c4f189a317c05c8c570e9615a40a18351069231240898507115a315442b85d311321d6c06a4143908e0a3c47e8869122a269c1d982bd0f6d05060a18141076a0524010800f001a05fc04f809d0046009407f81bd0c5605b457a8183017a2c6c9fa8b0b07562c5c473835911be2c942f8814491bf025c1d5800f001a0084012817f013e027401180ff029206f4315816d15ea05041da814327ea01aa1d5c1490042003c006817f013e0274011802501fe06f4315816d15ea2c240a083b502864fd458580bd16360dcc58a80c900e213441d593bd16320fe447181a5036a06c4925943d06360e740fa861711be12c443986db11d6085aa1ec3b515ea03fc0c185ef028a00045898113071e22b4593885710862264a1e80d4a77b0ee41b98b1502fe01ec9258391073206c45888b2703d619f434d869d16422c8c37182f727790eae007800d02fe027c04e80230042009407f8149037a18ac0b68af5028605041da81830bde05149fa8b0b017a2c6c58a80c900e200041d5834b1626044c1c7838b115a2c9c925885700f6226458c80d507f250f62ff943d0c162c7c2e5944ca87b1344a19c46109554fd605e80ff126b0f94283c1830bde01940a24143801e00340bf809f013a008c010802501fe05240de862b02da2c540648141161e510c925807b16320ef41dc83b515ea060c584814316160d442838b21287a50cc0a285eb0bde2c6c4738b168a0f1a6c0d181ec828705041da81490042003c006817f013e0274011802501fe06f4315816d15ea060c9fa8b1b028605142e485e50bde17c458f8b17164a24d4422874d288a1f5c40689c3138a21ac4368953127e141c2cb844a82870524010816d001e00340bf809f013a008c01280ff037a18ac9fa8b1b162a03240a09443249601ec58c84cb077a2bd40c180010286019458b85d3126a511418d9447164e0e7442182a701a6226442b88ad022a17e4a268b1d0aea184432b544d8abe137c31c850328972574a24c9c112a1511e26583bd06e60e5430b8b110cae22742c08847164551161b980011626044c1c4838f115a2c44593885705e2210c44c83b301aa246c2af85ff12c721bc4b18638a8870e2ca218b12926b174c0a0837302da003c006817f013e02740118021004a03fc0a481bd0c56032400083ab06922c4c0898389071e0e2c4568b11164e492c42b807b113203542af85ff0eee18e44ad895d10e621a44e5893d2786208422586ab0b3624d29fac141077a0524010800f001a05fc04f809d0046009407f81bd0c5605b457a8183162a2c2406480710bd615ec9fa831b2886492c03d8b190996238c32b81b50c2e0e72a21c37307220e645888b272883210c44e53f5801e00340bf809f013a008c010802501fe05240de862b02da2c542bd81411612032403880011626044c1c4838f071622b45888b272496215c03d88991632035426583f911c614943bb841d03721a740ec85150f4a1fa68f7853123fd05060a48021001e00340bf809f013a008c01280ff037a18ac0b68af502820d9c0c18b151612032403880bd16363a2c58581f907a6092c925807b16321fa44738b170bde4fd40a248e78ba6239a9fac4cb07f2238c0ed841d08b647f631e84aa91c70fe400f47e980420094064802316122bd41b3818307a6092c92582591642003c00680bd1d162c2c58d80ff00020d2c1ac8b1302262c9445685f110ae226406a80d30a4a4fd414d829704d6206427b86b50fe21fa458f8b2709be1b943bb91fd23fe19bc38641f9909a213c5928b230baa0d643a385690a1207e44a989ab11c53a2e745942f80ca0f920a0c1490042003c006817f013e0274011802501fe06f4315816d161e2c545848af5285e0d1c1e0836b06de05045858b25287e2c5c1ed8b1b03461d340f6901d0d3a1db2a1fc5d911cf07e422788e7128325944a0542f82fe02740108149037a003c006809f0046009407f862b02da2c3ca178af503062c5458480c907a6094412c824b16162c849258351109201ec58c943d286605142e485eb0be22c6c592874d03f220444728991138950ce0c18143286550f64248351001a003c00085f30c16185c3088b1f164e2c741c286e52876034c44c8857115a044c3ee81f5104650d446f543b85e21ddca1cc3b3278650de4899435939a272aa19c4cb0cae50c62bd80c2a85f003c0008841109621344278b27164a) (q (ReplayFast.packedGroup 6 0x2c6403b8b5a969324541d942afa83605bc0898025004202740bf800d001e0abc1b983b5077a2d2458a807716ae0e641c5839119f2239a5a4d41b022600345a4900a971f32840d881ea9693030404b9010934b506c05f482581a22dda157d41b02de044c0128021013a05fc038800d001e269458a8aff00ee054c0aa807916ae2e4405f82af1692066c77a8824855f092c1ab8131116a22dc439886913962454114822f035e1b6c3848b73173e210c9e182af07652696a0d816f02260084006800f134a02fa5c3c4cb18aa195a4d2c0c9012e03044d28e851d12401c150829707a6403412581d520120b8c15a89cf962201dc5a949a5939e269477a49cf904a505a4d2c19b282d20960cd8ef328091e9600e84aa8a5b13d427b873d0b850ca6194807b00f231ba194cca300ee35da0b7c11301920084011809d013e05fc038800d001e0604412816f05de0edca0081750be6183c30a86190c360ca408d852d168a2cf459d8b3110860dec3ee87a506160c145a08b2d0ee20d2449dc821121350dc1d947a5968a210c59d814116722cbc44e80bd165914b61e383b700e20c34183831517d60af40bf8c79194e22749fd4329819201c40c083b702ea186c30a860f0c7617cc1e583bf02fe503457b8b45167a2cec42185d1028204cc59c88b5116e21cc434895512ba18e429685630b3e2d043e787d1139e2d0a0b7c82501920094010802300e21e941c9839702de2ccc595807b166e186426583f909624fc400f416f86521e941cd839707260e341de83b506e620940c080c9004a008404e809f02fe01c4006800f121218640b7811d195a2e7c5c38b5716e6239c5cb88430fba17e409f893b0cae15745c78b9b0ee60bdc5df8821139621cc48989a507661edc1a58745282a2d225c7c57d0aee2e4c0a08b94927717e442184cd09922e645c786e50b9a208c4e588731276113a67dc19b03d932b626583f9095612c435d8bf988b2110a484c7a507360e5c1c9838d077a0ee4412811301920094010809d02fe01c40078ca7284632b49fd8843113a31e4484863d0c7e18540b48bf9281e1e84679cca522cd242601088250f4a0e5c007817f013a0e349fd8393194e0e6c6568843113a31e4012942306520ef40c080c900e200340b789090aea1604a0787a1027640ea484c90909a22fa2632c7a127721e7c39c83fd0aa52fa605e83e4921304fc32b43298f4a0e6c1cb8393071a0ef41b988250302044c0128021004602740bf800d17d22ccc57b8b4516622cbc5958843069a01ec0988b37116a22dc30c84cb10e621a4484891507660bdc1558b41065216043ee87d30cae2cf42f18b4297d31e941cd8393071a0ef41da8373104a060408980c9004a008404e817f00e200345f48cf918ca1864679816e98cb0e6c1cb8393071a0ef41dc837318c933e657f8b9f170e2dcc421834d026222d445b887310d2242448a83b305ee0aac5cd83290f9e1f743e98b97173a1d7c2f1881899e733cc2bd80c099e7132c32b81290bbe0302632c17f194e508c65693fb18ca210c1a68131116e21a448a83b305ee33cc34e81ed0b020a8ca0f4cf3975a01ec5b148e791ce2e7a62ac41309552fce25584b1169b1aec38647a5904a060406480250042008c04e809f02fe01c4006800f280205d431d863d0c7e190430786150c32186c5a6811b18aa1e945a28b3d1676210c0a080bd16711e961b383d30192025c03894050496508c3d28bf319f209a46798cf7a7721e725f9cbf308d601aa3d2c24b27f632b41b38ca717f2503c5df813b19ee1e863d086610f4933de825901f056a07548154bbf84ea4e8c39a873f0fba1f4c40c8bbe98ab05fc62a8b2d168a2cdc598884300f622745958b2f03760b8c1758cdd8e7609ca62accdd10862fac62a8b9e99bb05fc66e824b18f24fec44e8ca719ee33e60da82e299ef09cc39d8cf3836a0baa66ec13d07a5315634e941f083a1f2c39786750f4e007413982e2969b0324038818102ea186c30a860f0c8218ec2f9882502260084011809f02fe00345f48b4d15ee2d1459e8b3b108617440a08133167222d445b887310d225544ae86390a5a158c2cf8b410f9e1f743e8876116622d0c1ae8818969b003c006809d00420324089882517d22d340389401030205d4307812897f31a74a0f841d0f961d545fbc6750f4d2d36038818102ea1864320817f06ba0f4c128824b18ca2d341ab940702612d365a3807b16992fce34e941f083a1f2c3a287550cea4ea43d3801d05c52fae4218847178521c6438896697d3209405f49cf8eba2062473c843113122b60d782e291332dcc5b5889d170d20960c081470192008c04e809f02fe01c4007941b05de0edc1e3830f06260c2418b940102ea17cc31e863f0c1e185430c861b115a209408d80b91132239c44e8d051a06050468048e79a2634540a08d10913333dc679814119e9209601188ad02260094010809d02fe0034094831b104a33bc5f78353113204c2456c843108e353a412c31b02260084011809d013e05fc038800d001e22b4412889902622fe45f98be917d60e04a1d86db045d22660078003116e22e4434886b122a23fc1d988e7050e0acc069826526ba2262473ccfb070233b2412c39f11ce2fe45f98beb17ee1dcc2b18229045e007436d841d104a19f44e787b917cf21ac4d448e786a6) (ReplayFast.packedGroup 6 0x512c2844b558996180c5b08141108a211c5b28b630ebe507a0fcc071171e07e25a6c8430b961f74598c639166220824e5c34f0fa617544e54b31a86a256a49dc24b0d3a507c3aa87cb03d606cc3d341f982fe01c463781f90c9e15d42c0857b163a2c8c58d884702822c7c0c18b8683f3132c42d8b1d12762c8c42380bd1636050458f8603077a07e47458b0a964b0fe40da801e9277132c427941f0ec2180c3af8b1b163e2c9442281408c07060c5c1441787ca17bc32b416d801e003404f809d004200940b78131055e044c0bf807102da054c0aa80790c0624ec2ae864f0aea16042bd8b55104a2d441258183082e2dec5dd8bb305e2211c3a5889d02862e2c1a38b30882f092c0c180d117022de442382fd16ce1d2c0a083d30eb62df42e9841716e920965d48b51104924ee12580c916b22d34265893b168e2d440c18bef16f62eec423889d17160d841c583d310961e845de8773194d2fbe0688b8116ce2fbc4258b850f421dc4653cf0717ef04ec7544bef83060f4c1cc838b170a2dc43b8889b16fa2e0e2f28ca696cf0bf4423834706de0ecc5c189150e9221a447e828e969b092c0c18b5116ee0bc45b38e87175a211c44e8b8906c20f4c4268b4d175d2d9e1cc838b176251045c44b5981922db45a38b5596de03445b48b5187223bca5a3c4cb0c220fd42a98559083a12c439c86690e06199249dc4cb0496213c34e941f1d0e32843e5841d0e5e0e641c88bf68c0701dc064817f00e231bc5a886030aba15d42c0857b16be2d8c5ae884705fa1d2c0a0875b16c2174c5df8b588c07132c03b815502a603240bf80710c062d8c42382fd10b62d7c06889cf168e24ec4268b65169b0d5480a493b830624ec32b4b478bca17ac5b0814116b924ee17e88470c16185c5b08b670ee2226c5aa8cad04a22d1c1a881f491370bf4423893a90b7132c30883f50ab2328420e84ab096219a442588511699180e03b815502a6060c0bf8071109e1a74a0f8ca10f961d145af876f01a22e1c4e78b610f122d9c421814116ba1d745f78b6482db003c006809f013a0084012816f02620abc089817f00e22c3c0b6820b0496510c7798b110c063a1c59146038262060c0b78021013a05fc0078001108e0bf444e8603162602241b0888b07a6216c426889b164a03541aa87490ac6050a779c24b1d1306bc114460385fa211c0c1889d16260d841e9884b109a21445938b2516420e043b983550dc624243014e878306213c34e83d303da32961b581a282db03240bf807118de05b49254bef86aa173c3e889cb904220344e589cd137905b6a18816c8b93141c58b416d83062c3ca128bef1646211c2658ca1163a1724652816d0cad329617e88470be6182c30b8b1f164e1dc41c28ca5195a2c4c49dc3490fba24ea656c18306c20e241e94ca5870a0bf4423825104b22c2c59083510dca50e2650c4cb0306184432b85eb0bde0f922e4cb0f030650945f78b23108e0bf426580c9163a158c6508b1b0e961d6c0a085c9194e2c7a650cb2316222c743ba837d108e132c58781830bd6195c2f98617164e1e84650825104b22c2c59083510dca50ea650ccf30276329480f4bef8b02507c315c52301850abe06493cf01720f8a099c52d0b7d04c60b78113004a0084011809d02fe003409982ef02620abc5998c5317de0c3c18b815319de328469442af85de0c34189831516d62c5457f8cad173504c609983c7076e0bbc0b7811301920084011809d02fe01c4006800f055e04c45848af700ee054c03c8b2b166e3a143158353165a0c141888b2f045e03443848b3b0aea18441fa8c650ab13a1626583cb078e210c4238849168a2d0459f870917e31a5c396413187960f24177817f012e01c41878309062e04c40a9807917e23a145c381249d0b3a140d090069d0b01a4689c3db018934461df83b706760d0467cc73f04e12fc66788d3719422fc2098cbc7189a317c6278353108e04c445b88b910d221ac48a88ff07660acc1434cad82a632861a988470c55238603d807916190abe0998313281904ce0b78113019200940108023013e05fc00682af02662ccc6298bef111205542ae857f0b0a348c69485d7108e2382099c2af02de044c0648021004605fc04b8071001a003c9e78b0900ee054c0aa8079165604cc59b4b3187160f4a4d2c7310cc904ce06493cf15ee269409980c10af62c2406483f9024a238c0dd860b165e14540688553167504ce7428e89200e3a1c0d0819f170e0a8414b8249167a0f4c80685d107320e2c1c88133168a2cc459788b50fba0ae443989cb1041269606493cf20220302157c16f004a0084038941b055e269458a807716ae092c0918c7987160af24d2cca1134a0abca0d816f019200940108c78994f182c32b4c7981820ee40388123024a0e2c63c8c6f98de2e5a5c3c4cb0c1631545c38657086e328e2bd83e499432694157941b02de00940108097018240446508123049600341ae8e951d2e0f4a5c7c24b171e06c40f14ca1819231bc5cb81230182032403884cb0af604942ef860b18f20f341e7865698f3182c1ae84cb0af60fe4255841d08761a542918ca50cca09ac15244178c16132c1de83bb0bc210dc32b84af0956105c11181ea98df01ec03c924a98ab177c2f083e4977f13441fc860b173310dc25548e787320e2c1c888e6972f)))) (q (q (ReplayFast.packedGroup 6 0x37b44268def0ca60f441e783cb078a0ef43a387491bb2369c05d80bd054a09d45c2834111361c4c05a81ed159e00b4685489b9096213c6f6857102fa21346f78c150bba0d6c07f8135116e21a44ae88511bd6210432983d1079e226c3638dcd00d212fc0598639011a022c6ea86051915226e426885108d61b62389c84b109e37b44268def10a20f3c1e282090da61b6432f86630d3e0f6c3b28dd90e8e3db2388c7130cbe1c421a3c73d068d226639f833904e921d61eb80470861216e39a9332904b214442686b30da11d6e27487038016252c4c1885c8c0719bc38545c98672048a2aec039082f23441d5c9b110e90d1e426884b0ff616e427342ef91b63dfc1f842af879e0ef400e8017045107e61e783bd0032004c11441f59096185c32b41738d321f320b7c2510336078a0b6c16d069e0d2c600416d97f60d646124155908e158c2fa863882a7237c09c41438c82212c5f94131877a19040b94113804a0084011809d013e05fc038800d001e05bc098811305de0f2c0b6814316122ccc03b807916562cdc74281531672105c2ae85750b022cec5a080d102822cbc59e8305165a1d2c3ad85d3177e2cd20a9c4cb0796060c06485eb0af6195c3088702828705b4064817f00e20c1c0fa834702a6055403c814316e6239c5c84143862a0c1c18682ef019207e415783ab0b9224ec5bd8b6f177615a43a5814306a22d3c1e383bf076e08a40eb942f041117262ba8b4687570c54183830d078e2db45bb8bad108e227463c8b88855f1494068893b16ee2da45c085690e961d6c42385d313962efc5ba41f9862a0c1c18683cb030603242f5857b07560abc2658b470cae2dec5b78bbb0c2e211c3d08bbd113a1dcc0fc8b8a855f0abc5d443ab8af617ac18a8307061a0f2c0c180c90a4a03445bb8b691702132c301865716fa185c3d08b850ee2226c5b881f983f204ec80f83f903ae007a1a3c071062a0c1c18683c702fe2c3c5888b23108e227463c93f8855f0ff444c41f9860e0c3468841f5860e05b4064807111c2273c5cb81f500ee03445ab8b5f0aea216a0fac16d11c22e5c18389cf062a0c341e583bf05de03240bf8b15161e2c8c423889d27f20eac58d85690e96050c1a88b0b03ea15d458e81410eb62c7c2e9811f0b9107d62658ca10c062c740a08b1e82db0f1c1df82ef02fe0c3c1898309062e07d40aa807903f233bc67e8d29108e227468680b91a4615a43a5814306a205b466c41f9862e0c24189830f07960bbc2c180b903f2132c30182af068e33d46a08d3b1a7a211c2b4874b0b962d62157c0d11a0a33b46808d090b9615a43a5875a83f30f1c1df82ef1a6e33c467f8d31108e15a43a5889d0286343c1a8816d19b507d618b830906260c3c1e383bf05de31346278c5f108e227405c93f918ae15a43a5814306a231240b6cd11027650aa089c13102de044c06480250042008c04e809f02fe01c4006800f02da07e45848b3300ee054c0aa807916562cdc0fa82af1082213442793f3168202f45ae8b38855f032415780bd082e15d4381cb3b01a22cbc0dd88e283eb032459681f51082213442793f328162d020facb2d1666132c0c180c9055e07d459c84170aba18f42ba858116762d04068814105fa1d2c5978b3d0eb60e442ea85d316862cd41b7843707a612ac25783f70e06087c33282eb0e760b8a20bcb390996180c1a38b3d02822cea0facb330af607d2157c847055e2d021a3c4cb0306184420b42af8996210c4248b45167e1c241278bf083eb2cb459984cb030603242f586570c2e18445a28b3b108603445978391055e0f4c124819d16520d441a38b4105fa07d21a3c3470276148c28a87cd203610542989016868f145429191610f9a14c420a915e855f2ccc1a3836b06de2ca49f9943f07b62cd20fcc183019205fc0388889279e02dc05c855d0c7a1914326864f0b0a15e46298cef1a4634a4692807700f21d2c42382fd01a205046708d210eb633f469385d50ba60e446958d1f06de10dc1e984af02660924384821f0276067417582e3203a1cd467b416d8262060c0b780c9004a008404e809f02fe01c400782af02da2c5403b815302aa01e45ab8b91049607e41b3882507a60e445b988e781a22e5420088998362007a412c841109a213c5ce8b9b017a2d745c941f98496060c5b588e703f20f4c420884d109e2e74a058b9a83f3239c125836106de2e744228e89113105b6007800d013e0274010802502de04c41578113019201c40b681f9104a15d45c78077019201c46378b5f01a22c944e7482580f205540a980c902fe01c45aa88251082213442780bd169a2d1c5d68baf174e2d762b48b60969b092c5a8884f10961e845a68b7b177a503c6534b4d909e212c32980c901a22e145c0877117ee33ca49dcb7901a22eca412c24b06ce060c06483d307320e2c1c8893b17d620945a38bb117122ddc5d68773017a2e9c2b48b4d17561794304865709a22e842e9863912ba21a449e844e904b0d9c0c1824b07a60e64064838b072224ec5f588250996180c05e89cb16f62eec5de8b8b17662edc2b4940f1699272e0688b7902822df249dc69d283e1d8449d87cb0e8a1d7c5a3876f175e2ec45c48ba7108a272a5aac15500ee03240bf807118de216c5af80bd16ba157c5aa8841109a213c5b28b6316c31d1c2ea8b598c72) (q (ReplayFast.packedGroup 6 0xd3c1ac8c471c2a356c28380ff023e046c7338cd50bf6270c31c814112b6257472e887310d222fc4a881590a06032426e85529387212c42788511cd6194c32084b9098e3934578808d095511c627e83e3080e4e3c2358459088e1754428884f109a21041e783c50e8e15a4284895112a621a4435895d1386204440483a908e21db43b282a30cc608243694471a61621047d28fb91d4a010c3578471272210c2238c47108ea18e24cdc9b5133509860c6884f109a212c397879d0f3e1d9c29282a704ee13949b0826090bb21740054b438572083a5a0c84f10960f2c1de82e305ca1cbc33a854f0f392cfe0c59350961f213c4268b0e967b02d45774b398d0a353259bc6811a592cd6427884d017202dc3b64b338eea396a596c84f109a212c73787751cbd2c961e783cb078a0ef400c9402964721444258bc11a9a00cc7154b1b9f264d3c79b492d8a460f9247ec65307a20f3c1e5892d03c50a2e3a4835505161eec47e89c1134d2c567dc85951fcd2c3e39a932295c30ad410743eb87d64c7432e4acf817a01b24e7c17b27f925a6428884f0cda0764350494b85ca0adc10748e792d21972180c043048b19749a1843080bf213c4258e3b10a238e442686d900be0914368865f28221a844738d2e848b2134425884f1c7638f46d6889d10a2213c42687670cc61b4209bc8b71382229202fc84f109638ec4268e3d10a238e402f87491b5a252c4e786811a5d017e42688510db20814427884b1c7638e41e783cb00be07b469786811fae1b4433182450ecd017e42688510db2012c4258e391082194c32083cf077a19f436888250d6a1adc09b8c3300be2b840bf8247098e1c744c9886f112a029c038822f095e360c03d8e32826f212c4268e3d1082192432083c5077a05ec2ee835b1022271c43788bd026e03fc1a085c31bf6042471b4245909a214436c884f109638ec71e8e3910820c041228681159e017c61985dd06b623fc408862f138a1c74585c86d131d2b3e427884b1c76214471c8681048a0c044208ae100d2131c38e898d10d626a43dd8569017a38d24e7c84d10a2012c425884f1c7638f471c88410ca60f441e787471c6a02f405d8c33174a05ec2ee835b027222dc434898b129634bc122802d0e3a2b8425c80b3011a38ca4a5c84b109a38f44278e3b0e8e38d41e588510db202f432983d1079e05bc034892d802a02ca46fc2050da515b61e7840f879607aa147c0191111083e147884b109e37b4428884d0da2083c2b4856d11be3762144c2470e39083e1078851109a0a3c36882891096213c6f68def10821924320894b0e8e1d246ec8da7017602f422c83db170a30546e5817d0bba0d6c2078869116e26fc09a880f01fe16fc6f385990b363ec2207c84b10a237ac261884f1bda0c0c0be88410c9e1904452892d134e03d420787b9019214dc3b785551bc5252e144884b109e37b44288deb109a37bc420865307a20f3c4a58c1502f617741ad88ff10220eb44df89c710d221bc4c588bd0e3a04e4263804b016a2b3a4a5c851109a0a3c36886d30512212c4278ded1bd621044a587bb135221ac4c68857159e272e12384c70e3926ce1aa881092970c0c17e8b85016e369a47fc35b0bba1eec40889a710bf27044df420f9096213c6f6820f1a160c0426e8851109a0a3c36886d3051237bc42085051bb2217c47f87bb0e92369c42b8acf005a02ec5c248578ca60f441e7885691ff2104426884b1bde213c6f6828909ba083c68583010a0a3764428828f0da215b446fc3db1b95217e42588511bd60914426828f0da21b4c14488410ca60f441e789a910d6263438e84c7159e215e03180b48a0b1d1c2b485d50f761414a2489a6841f083c389c7332681083e425884f1bda1c4c42881c3109a0a3c3698289149237bc1e5820f1b4e50543a0866504ea0c6c42b87470a2a376242bcfd70cda19a43338f351fca3f7c1a38fe703561aac46988d710ae217c4d9899f0fc61dfc2c3852509f5083e425884f1bda372c2b688511bd6130c42682891bde21041e783bd0e920bf47eb87bb0d3e19b433389a91e6a3f7c435898d0e3a083c1158d6e8e272144426828f0da21b4c425884f1bda37bc1e588ff0e261a54332874111bd1c4e425828f10a2213436888ff0512213c6f68def1fae1d243898da691ff213c426873311fd24ee36888ff87b61d9246fd415113a369a389c851109a0f3c1e58cfb0da50a2642588511bd6213c6f6867f1b961a04685867d051e21346f78841079e0f2c389825d0da61b441ed8dd90e8e17540f6818f0336369c1aa82fd0512204447f88d19356270a389c713109621446f5884f1bda19fc6e586811a160a3c4268def10820f2c36986d1282a369c3a4835507b637642b485d51022270c43589530a111c4e428884d051e1b44369884b1bd6213c6f6867f1b961a04685867d079e0f2c1ed8cfb0ed91b1e7ee8fb50b2a3f0a147c84b109e37b44268def10821c4c0c788d11b4e068c3a4835505fa1b1c1478dcd11fe176443589c31021234638988d10cbe212c4278ded10a237ac4268def1eda1d1c6ec88df07b61b640cd8d0b0d42239e3408f6091bf212c4278ded10a237ac6e5869f0cfe3d82468c663109e21341518766913b1d247b647138cc6213c42687130a461d92389c7131ed9226e00988888e271ad4331884b109e) (ReplayFast.packedGroup 6 0x19cc2a881eb117e3e7c7e18fdb0a5e38940b7caed0062350a0aac9530282194c327841d07c60f3c1e883e108d602d40b7845910a2213c426884b079605540f681eb076212fc7158adb02fe091c23a86e71afe06cc0d784f108ee3e943a487ab1b5612e47d444f190a2213c426884b1f721d243d58dab1f7a12e60cd88d10f3d11d642588511c5612e44208fdf1f463edc38c87490f6211d44c78dab10da02f44b08c2d0bba18e225fc851109619fc577840d10a2212c7d28749005e36f405d8bc087633e7c7da84771fa905be428884b1c36392c574867f1fae00bc3a48bb1017636c20aac6530c9e107442588bf1f3e3ed47ea84771c3634e40188ae88283254c428884f1096194c3278641079e0f2c1de814107c20f8c34f86a710e6116428a86670cda19a4254816f0aa208ac0aa8f49076212fc27886e71c560fa472d44f19096390c6d8874926ee3f2225fc84b1fbe3f1c7f187490a5e36d21d8cd7f1b1a0fa46ca415590a2213c4258e6b1c5e393472e8da307d21b9c7d1414182822144427884d1096194c3248641079e0ef40aa8e6b1cae0f6c28a805f0da2209435a86b7095216f47268e6708423e647db84830dce3afc6d18289802a08aa0aac67d12a60504428884b1082194c32783d1079e0f2c27881550512017c23583db016a39547288aeb02fe131c123871d131626344c7886910d621b44df88a7135224641d88db3097e1ecc3da830305ee2ed4107885781ca22223dac84b1082193c32087b90ede156406480f50f6a2ed23d9c84b1082193c1e585710f662ed444487b5816e037c0728c391986083c1ad837f076512fe4258841076236cc3da8811074e0d6c3dd8c390ae212fa3dac84b1082189c2ee87bb18720c0c25fc0b717690ec63a482fd1366189c3dd42898cfa254c428884f109a194c324864107a20f3c22386d907ca1b4441285150cbe1ad435b84a90d4216f425f87b510d2262c1d88857016a504444e88511096210456482891b79215e4268851088e1b642ec884f109621043278641079e0f2c0258205089e078c49f886d117627144d9879510ae154c2a882e10f3d215e6da80bd18751e561ad81388763194c32084a910a2212c42083b11cea39dc73c871d08ee392a0aac14112a613c433e8851109e213432986490c820f441e7879507b6145402f86d90da220942ec865f0d6a1adc25486a10b7a12fc3da886912ba262c0aa80b5040a23f20aac56310a2212c42081550bfa18e40bf83b10e3a2bba0aace4515d205fc0aa47b5897e17644258841127a26fc4d987b5089e11240258421282236c225fc851109612fc25a8e4a8f6b21444258e631b7612fca08804b089d1e562928851109a212c42086530c9219041e883cf1caa0f9422c846b016a2bac0bf84c7048e1c744c5898f10d221b445b896102aa394c27b85bd0b7e1ad43fe80ff023e30e42ee835b026913c633e8851109e213442588410796198433186a10da21b4c9b383db10ae3954575817f098e091c38e898b131a263c434886b10da26fc4d4896109e239440aa89891ca61f3c39f87f9282a380c6d983490e92202a278c84b1082193c32083cb09e215443b7873b0f2a50541078db305ee1d243da44f1909621041e584f10e82394ca0a85cf1b6626ce3a489b29313212c42086490c820f2c2b181551ca616f43a094151b661d2417e87ba82ab173c0aa495382822144427884d10962104329864f0c9219041e883cf125a148c22c846b07c6395472b8765016a107439787310e662bac33e85510b7a05fc26382470e3a3944729898f0b9e21b44b0815492a33e3c79a83cb077a3bac1718ae091a3198c36948bf90a2212c45f867f167122fe428884b166e38aa449c3cf079633ea439c851109e213434f865f0da518be45389ab12bd1636436889288e3193c1e5887282834e3c427884b0ca60f441e7846b08e205040bf80b515e10506427884b08e213f41f1938f08d6193c1e581410c4218bc2af856b1cba2f0c45f80ff1112212c42788511cd62104329864f07a20f3c06480e501be02d420e820f19aa2bc433e837f0b1922fe4258471109e05042af8e5d0ad62f0c317862110a239ac27e83e3271e11ac22c85d51082194c32786490c820f441e783c5028a311c1ad88bf0b861f3c40789bf10d2262c05a841d15e219f414448bf909e212c32786411cce22fc2ac85530e7213e245fc84b109e214473588410ca6193c1e883cf0192039406f80b5083a083c66a8af10cfa0dfc082858d848e1c740ac89890a07273445f414188e24e3c22c85d510822d142c68141138618e20a0d38f08b211c45a284fd07c611ac32483d1078a188c28181450281140e427884b10a2194c32786410a06399c4688cd50c0a393425484ab0d66024c38686670839234632783cb023a0304439c0db1111140e427884b0ca619042fb85fb1c9a335404884aa82831754427884b1082192432081411cce16fc2e184dd0f9e140c40788d112a5050627e884f1096210432083d1077a05042fd8e5d19aa05c406f80c08b1b1754427884b1082193c324864112b625744af887310d221ac45f88b712a226fc45385090a06203c3a684dd0f9e36fc2de8e670fae16642ca84df0b1a385409a8f011cba311c08d8553016e33540648bc302b20e8407a4b45909e212c2ea88410c9e19041e2839f06b6))) (q (ReplayFast.packedGroup 6 0x25744d387b70ede155472d85330a6a3a74051863883670f2c1de82e30cee0b9a058c8bd10de271c408409b9096214414583cf078a02c404d82091ab1026e426884b10a239b42ee817b013621a445b87950516194c1e883cf009e2cf20abc54905b61e82058c09b10d222dc426884b10a239b42ee817b0516213c735865307a20f3c05a8aef016239540ab87491b7a1e540278d59033606cc05d8b2283670a2c42588510ca60f3c1e880b515de213473685dd02f6026c43488b70f2a014402f80b107b639520abc8511096026c43489bf109a39b41ad85dd1082204206ec02d1a9902c64258851137e2134736835b0bba213c73588410e8e204204fc17b0271026e425885102f6213c73588a501362f042b8830301e9026e1e783cb078a0ef4a01828b1096214432983d1079e2cf4425884f10a239ac0d98e5b0ac62574460884d1cda17740bd884101360e8417b820f01ba334c3008639013e057204dc9a71096214404d8dbd109e39ac0d98e5b0ac602c44ae891511822134736835b0bba05ec42083c5077a0ecc23a87b70eea083c06e8cd30c020de431c8e1104ce0cec07f809f02ad02c6428884b075a090c1208d4d1ab2212c42788511cd6210423a80b10f7506ce4258851013636f44d38915109a39b41ad817b0516213c73588410ca60f441e780df01ca334c10782f706fe0ecc23a80bb016a39545778569048609043dd8d4d1ab202c633e88928137245446088a5109a212c4288e6d06b605ec145884f1cd6210432983d1079e0bf44368bc10a0a18842b18e5b0366037c0728cd3041e0dfc1d9815d00e202c4577887310a2212c32783cb0746026c0ae8cd301be2222439c84b10a2213c73585050ac6396c31088a510da2f0417e891511822134736835b02f60a2c4208e8301be0394669820f06fe0ecc04e815c8a0b212c42788511cd60bf44268e6d0e9221044d387b70ede1eec452886d178221cc426884b10a239b44278e6b0e9209dc1e583bd113a3bac3b685170a0a083c5878b2505c5227633e884b109e21447358277025a0a2c32983d1079e0f2c05a8aef00a2017c68988bf003207aa439c67d1096213c4288e6b05fa2134736874906b617741e783cb139e063c0f681d11a9921b617e817b0ae203d2435c84f109619dc16c873b0f3d1ece4c888dc8a0b212c42788511cd6193c3208eef0aaa2cca278c9ab114d12fe48b83b28973214442786670d3d11c61e783bd05790d66428884b109e19041e883cf07960ef400d8017003a05d40f58cd30cd612e434f8e5b07f2033472580791d5d0a2e4258851109a39b41e2828b06b60d541ac8c451b7a356409d80bd12690a2e425885108e22134736828b0bba17542ec8c451caa017c0308aef0897212c4288bc108030f6c0178e2a8517212c42788511cd611c45e083030ae221042258401002e00543d9867d05161ee43dd876f0e8a13c425f428b9096213c4288e6b08e22f04181857102fa012c4268e6d1082193c32083d107960ef44d389ad10d221bc45b88ab0f2a03d4622813b02e2334c06680cb1cb6083c2a982e309ba0974282828b0f6b395405e8dbc8f67194c32783cf079607ac20e8b2289e32144425864f0c820f2c1de855905d6396c067820e8803112c425885108e22f0432083d1077a05d4669840109e2033472d84b90f63212c428884d012639b2278c84b109e2144735847117820c0c2b8817d0096213473688410c92190477280f5097e22943a28869116e26fc3ca880d188a1f3c09d85c31da6166c73144018896118420044b990a2212c32983d1079e0ff40598e2b005e2bba200c84b10a219041de83d102ea334c2388bc1109e0f3c1e5892d097e033472d8401087e110425c865f003a0ff4591869f03d510063298641080212e425886bb088512fe425884f10a239ac2388bc1060615c40be804b109a39b477580f50e8e1d244528e551b7a21a405e88b70f2a311225cc84b10a219041de83d102ea334c4268e6d109e39ac327855309d616dc72a87471e0a3b2c0a48eea8897212c42788511cd611c45e083030ae205f4025884d1cda2104329864107a20324009801b01ea2294453886910d622dc49e895f0f2a311409d813119a612e431c85fb0c0a398c72584ab086e107c225805e8973212c4288653079e0f440598aef0c8212ec2608e4b2866017a238c04b109a212c4288e6d109e39ac420865307a20f3c0d9847101c2038c009816f19a6083c72d80b3188a05e417b837f0ac6180457785dd06b64f04052815288eb213442588511cda213c73587470e92395405d8dbc87632734481416f909a212c4288e6d109e39ac05c8b351caa1d1c0b741b3879e0f2c1e283bd280505be425884f10a239ac07080e3041e1e8472d87751fc905564d6814192ca22aa049c84f1096194c32783d1079e0f2c0a0841d07c211ac05a80931c5e2bc40188d4f03d6213c425802f164a2f0a049c6530c9e050420e83e30a2a0f84235845912a619041e783cb02aa12ac25486b302de07ac45f83cb079e05bc0f5865307a202d4327841d10963f5c3a4809315b634b46d5802d01762e7a0b7c851109619cc112870c81272144425816f0cde024c386416f9f863e7c425864f0c8215447ed852f02dd055632983cf07a2193c0a0841d07c211ac05a83e30a2a2144425864107960554359870b0cde) (q (ReplayFast.packedGroup 6 0x3db2575cf691ea2214442786530c820f3c1de822b165a19a433a8f611e9212a423b856d15822bac57741b39dba21441e783cb078a0ef49f681b3056a083c6e88d62965b005c592494b9ee60f3c1de83cb078a4f8c4a593ec964b3dcc1e783bd07960f149f18f691ea2194c32786411e9212a423b80131dba156417582bf0a6e373a591c6730ce219bc3338f610ada004c7a48f73079e0ef41e583c527c62144427864f0c823b742ac82eb057e14dc6ee8d030d02377a575caeb0dca34d472386851c2d2c3e69a8d370cfe3482579c84f109622fc6a74af1903a1bca45bc84f109622da577c851109e36246c3867f1aed2bb67ea8ee91f1620745a14aeb909e212c45f8e4c95d3390c3728e3e916f22dc57487730ee2359a574c84b109e22dc10787751b2925fe4da897e95c30f2c1de82e50136083a56dc67f1a812b264b9865c958f39a46a586851c512b06329864f0839273e426820f1b861f446e249c38fba1f5c07e49bf909603f46cd87d71ae926a63718ac700f231da4c7c6530c8219cc33c84a8922b194c3208915095d263637686e700bd25b64b6932693132b0456e807f154d257e0c5939892a701e403d8c7492a321444258cbf19721b9463849359df23d4442586490c823dec2e1859b103a391248bc65d263a0fba48ac65f0ca6190446886710955240e6bb8e1b0dca385a47ec6751ee523761948ad291170524044800b2672222a468c85110960f3c1de87110e1619cc11447578eae1992460c6ad0de210c449b8984917b183441f48b79ad64cd46c848ab89b6096c05948a789922e62452c4d10bc2195a38dc8490e35037e0c280df02e91d8e3b185e91031227642683110ebe1f2244ac35b101d224e39b866927fd21ce2ba86110996195a437c6b30e291ed625e844e8f631b3c1f2413982fe01442ed81388c5f05ec1ab804f02711806399851709f115a618185710c7218bc07a42ef8e6e1ff20a1c2ef035503f61e883cb0286004c32780fd002a1ec425c8851109e19041e783bd0f6a15a417586690e761a8430081e30aa621b614b8515018515a6425884d07a20f2c0a180130c9e03f45e287b10972213c6f78569109e212c32786410aa615643a086690f3d1ed6425884d07a20f2c0a180130c9e03f45e280150f6212e433e884f1cde19041de82e31bde1ed40678e5f0aa61564334931e8f6b15c4181817d108203d476f8ed711560adc4b289ad0f711ec63d88143109a212c1e886530c9e0f3c1e58015002610740f580fd1c6235440198bc48f63005c0a144b990a2213c3358471882a1a7a15ec67505790d667658ec50f563b4215ec739265107e633386a08287213442581431c620f44329864f079e0f2c0598af303f2006c07e802f178907e602f884d1096213c73781431c6219fc3298641057a3b147cf81f91f6a12ac23c8e4e857b212c4268653079e0f440598af3028621444278641077a1a9c25c84b1057a06c411842bd909a212c727805f1b4a1b9c43641f99096213432983cf07a202cc579805f109e39bc0a18e310cfe3b1404c83e108b63a7a0a1c8510ca6193c0fc83f90f6a1074333814310a2213c329864f079e0ef420e82bd0d4107e6425884d0f622bcc727835908e207e4436c84d1096393c4288da50e2201ec7644471909a212c72783590f622bcc42883d10c9e19041e583bd01fa05d45e28cd700f23b24016871108e23542434c96511290d66426884b00be213c3278641079e0ef436d86e71b4a08c459281bb003200745e28def18ca0d623dac6530c820fe425847b187a2194c1e780b28f2b091c26380a68c03213c42586690f390d662ac83588ad31e841ac45638e5e1416334866488eb1a5433240b18bba02c43ca4359909a212c59683591cbd05560be83030ae203d40aa87ba8897259445e44018e5e19921acc0cf1ddd037606e8c43184e043c5f240dd81ba327c0828e0a85fb3be47bd83271e810a2e9dd871c82df017c427884b1c2a1a0468e40dd8212040c668409b9e5e3f6c15b8f8a81270a8c104405f81360a2c02f80931d49017e425885100be311459a87b1109621445e08653079e0f4414580b515de0d6406e40939096214432983cf07a20a2c05a8aef01360264765884b10a2194c1e783d1051602d4577809b02de2f040168d4d01260f2c00a844b002625440f18297018505be425885100be311432783cb02dd024e42588510ca60f3c1e8828b016a2bbc02f8c450c9e0f2c0498d4d005a2f040b7c16f1111026e425885100be31144268e6d109e39ac3a387490f69024e42588510ca60f3c1e8828b016a2bbc04d892d109a39b44278e6b282236f43a48ea501323b2c00b80928137214442686d880bf0a2c426884b10a239b44278e6b0ca60f441e783cb078a0ef404d80c9016a500c5778bc105fa017c028802d1a9a24b475287491b7a504436c42fd9096213c4288e6b079e0ef41e283cb01360324a018bc10ca60f4414580b515de213473682fd0e8e100472a42fd85fa194c145884b109e214473583cf077a0f141e5809b0192500c5e083030ae20f4405a8aef025a2134736884111fe3a94017802d0cfa013c7158d4d1ab20f6c44980c685fb194c145884b109e214473583cf077a0f141e5809b0192500c5e083030ae20f4405a8aef109a39b41ad85dd02f6210432786410e8a1c4c40889bf10d2) (ReplayFast.packedGroup 6 0x4c40ab866b1ec1055e09881ad013601c4330865f109a212c32986410d0612c40ab8adb01ca16e43fd40e58c82194c04d80710962212c1e783bd04522c8c4a68d8d109a362c4288d8702aa19a40728f7282ab234c79740e58c82194c04d80710962213c6c4884107960ef43b78ab513722cdc17588d11b0a032413380e51aba05545ad415781361a0c59186410ca601c425883cf077a08a4330884d10960f1445f899f02ae0d043348275054e24546c68d8b1ae223443e98fea922b026c47ecf4909063da2468c84d109636346c58d71166e1f4c79c8b631f5922fe0d6865f117e0d1e1a38f20917f026c341894d16461904329807109620f3c1de822902ae19a47b489351ee51a0e09883d18cce3d82098c13111fa0f3c1de809b00e208a409883d11646138433e8ac087a319bc7b941318ede19f41e783bd013601c4114865f02622344591867b07fe1382098c3cf077a026c0388229122a04c433883f716461382098c99f026206b42db8661276906de427884d1c5a1f4471341318cfa0f3c1de809b00e208a41e88653078a04c41a08ac11ef602cc270884f158e22fc33f8683036d22fe56388bf109e21345798ad8961f19e43368ac095e728bc34087d31a5525463d5877c9247214457989230d0a1a0470b492390a2213c72386831c31234e04d894d261606b432f8347109e212c33d8f9f1faa3f747da86dd0fa2011c21a8931136a248c46983f326be149415387a082af1904329809b00e212c41e88131035a213c425867b158213847ea8b451e0625440a481571dd12b6e2db8444956b358c4dcc84f109636343b98d88933f06b4330865f109a212c2da87fa92e70f541f988db8efa249c36fc983133d139e4c189b8836f317c03b8ab4835b06dc0d686790cd615b20dbc1ad0cea3dcc0d6866b0cf219d404d8071077a0f3c3388231036e2c8c2738adb0dbe213c4258f2f1e6e236c5a78b0e91b721444278ce31b121a046c346df95b6139c04d81ad0cf219c45919309036e149403883bd079e08c442588b7054e4d7c46d891112e62cdc5a7805f146e1b7a5a7c851109e1dc43718d9c966f213c4258d8d0ee23622587c05f1b461a046754adb813606b433c8671164601c41de83cf046219ac1fb8b0e89cf06b43388f68836f06b433c83cf0cd60f2c0f5809b035a19e43388b2300e20ef41e782310cd606dc1fd8b0e836f026c0388679077a0f3c33882310cea19ac330865f109a212c1e58d95166e3cbc7ea8fdb103a22dc7ee84e705c906b60d6867715d6026c0d686730c8201c432786770aa20f3c1de822f03721904329809b00e219cc25881b70cda2d14327841d15b506de33b86730cda2144427884b1c7e390c72081b31fc63f543b986811b9e06dc6994b459f3e120c7ea4b3d968a390a59cc07b00fe2aa20d6c09b035a19bc5918071077a0f3c1188669158215b4587cf6109c3213c2704af390a2213c5874aeb96de3dca517c84f169e345a4a6caf316d63e8a0d6c1ad1ee5139e3fe833909cd138659c8b3d19d219fc67041ad8c9e19042a8809b00e20f3c1de822926122bac5918b6f116e0a9c3208653013601c425886610cbe2144427884d109636145178d8f1b2a364c6c886e31e663e8c7e381ad08f223647db8959088a25342c384e109fa1d1c3b28fde96473c841098f6895d7193c32085510cce2bac2b68b2316df3d642978f4896473d8456dc84f15b62c8a5b6c65f10a221341e783c5041211843684af388fe120c7cc4adb909e2bcc72c8ada95b332ac6bd807715b12dae23c8fb684cb06341324b6991e22d5e4da892307df0f541f74b2395e638843408d2495db19d41de83cb05ca19ac33883fb0a8e2c6c5ab8b2315d92d9e427884b00be399c3408d46939f273c4e1884d041e273c3e98de496cb2144426805f1cc21f4c7024b6387aa3e74983490390a2212c4814b61909a212c7128e1d0fa2388a5aec99d130126de3f19319136d2d660c6933e967321444278b3896af3ce47ee8b4d16452d560d688618016218446c4b4f8d0237d25a6cf95056a3bc25a3c7d326a92c96355881d133a26043794ae98cba002c430897092770c9c9aa41b390a2212c5748d84813724ec75b8015002e212c330865f109a1fec1e783bd07960f149f184e70b763d443fe83390ca619047a4809b0cde08ac7b484a908ee004c0d9409b9096198432f884d0ffa0f3c1de83cb078a4f8c27383390ff616ec984809b16492d166e787731c812bce4288af2965b22dc7ed409b8ce2199c42586610cbe21343fd85870ffa0c6c1e583c5077a0b9419d85b9158215b404d8b2300262c6e5968ed716360ae4791409b9f163e7c7ed809b26e63f0a49dcb451275252e40e894a958f22fc428884f158e1f4c68b8e0d0d0a37ca563c851109e21345634b458cbe4d9a579cd3f1cb2387a45fc84f1096017c45f8af30d0638ba5a1c7e3276613a259bc851109e2cda59ec6810d0635ea59ccd9d19ce1a146bc4aed95da3f6a59bcd9119ca1a046c74b3587aa0fcc599c00b124626d442a496f92de13a2591c851109e2c8c9c48dc70d023722596cb1b056e0afc76f4b2390a2213c6838d090cfe33f2575c6710cce2b024c7d369035524ee330865f10a2213c426884b1d6e3dec7a88b231ed22bac33686790cee263c7b08f491ee611dc40e805f1c9a19fc3d58e1b1276))))) (q (q (q (ReplayFast.packedGroup 6 0x2172661c73d09f213dc29c8c64997f200c3fe8395117932ee18587c895b71cf427b42ed88f22b6a174c2ed076e0ba256dcadb07dd32ae0e781aa994f10541f04ca18a2213e2641c73d0a2a13dc27c83df0a7210446324c798b0e14946294c778a2a0f8a637c3150f9131962d185ad0cad317e15f894c98af144c27b4c538e7a13ea626c0a900cd311e23c892907e5311613b930292db10c4499896c98870ce44cf4c3b880e0f7261cc43518674fa49bc4c2d92520fc2613c6b913492dae2cb8b6a982b1f243504c0185722eba5fbc3e509fa4de25f9c2bf01b1200618188708fff200433187fe96e307245b84bf189fa4dac2724bef89920f825f5c47707e52f9623b83ec978b003c4314bc3857e4c1a5e0d42d01b12efe46283b293071b7c4c14bbba65610d2576caed1341243e462890e976f111c9c74bb58aee1f225d9c58709d12ec64858b48975f0a049814bad880e2eae27e83e2974f07244af46858efa1a140d54ba5881a0fc25d0caed0cb92e7e1f083e5080e13f41f88b9da70613925cdc863173323dc9814b9386622e4a5cbc4d501652e4e19b83d2972316140614b8f8542068a5c5c7e50cc92e26416870a97070e4c0ba4b7d84ee098a5bcc2770ed12dde297853322152dce0e88b71801e06525b6c2a711312dae21a93e913552d3e272936126052d3610587170e1d017604c800d10b2220c02e4b4585ae09d25a1c2d711312cf60078198966f00440ca4b2d92d62c8e4cd877c961f0ae44a844ff930213fc31c4af3827601b2578c73f067209ca576d36f09c92b96995843095b710c44e6c407088e0f824e0c15f223d26d642a89b3a6360fc24d8c81b0ef126ae2cb84e8935311e41f9499d827603124cbc71913232c2c4ad49838efe13a440d85871009219e1ec886692fb0f645a1415382f6054a4bbc6ad264923061eb88c092eb1bb44d4456982fa15a2058c17b016123fe42288fe84c30f641304971831a4dc2470c8e1172d25960bd93c092b3026c9bf47b58ba61ed244ac8451129247e42389b282e7213c0b948ad860e22b2488c84f283d1eee42387ba8f73211c3dc413582f604d2410c8431041208e42188228f6f211c3db480b908a202a0cac18903290fb61ea83ec87e30f541f84199831206620cbc189032d064e0c48192814f05fc053471d90921c7207ac17d01e92036422880c902321144084809908a2022407c845101d10c61eb843088670f5c219442f87ae10ba21ac3d708691c66424871891d3247c47448c592ca2312005c911001523e648888f891432444450487f922221fa459c9591165227e4ac889e910b2564442487d92b221f2358c9910d6125164c88944927f264449f48ed932223b2472c99111c924164d58904927b270449e490b9382242a4aac9cd12a922c64c188b0910726744414967936a25da43bc9b510ed25864d8899692bb26c44ba46b192fa1ac232ec9710cb918e64b3863892b7258431c491b92ba18e248cc95b0c710ece48d83b290cb24641d9400b90ca002a42ac855001513961ec84e489d30f64274415982f205620adc17902b52b660c6934684c7063413141ab831606aa0d4c18b03510fce1ea83f282bb05e40ae40df8c2a037a453c60b114d22f642588bc8ec721343b14ac7909e50723cac17f0f29272e42489ca95830c34a0a49b9931a4d5a05ac187016902be0c380ae815b061c05640b3830e02ca0a2c183028926de04d931e82eb06040ba4171830205c2396c8510e59247635b93668f9b213c3e6483f909620fa3e5c84f0f951f2642787c88f8f213c3e347c5909e1f1241ec84b107920ee425883a9073212c41c4819909a2062455c1871155141e1b5850690e30ecc31c88711239267e09d81289227244c1d949818766247c48e415f82be04aa4a6c18b26b522fe1ea852f117d12ce32e930f130112b6109920e846712cc31f84ac845b08b41dc82329117011444549358d562bc2469c3d511a523ae4e688ea922b4c6c46448fd864e1f8a469c18b028523460c69362917f16549c241318136213c425864f0c8204c20abc157109e212c59e488f909e212c02f8e4d0cfe386a341c6ab103a26da207c6ab0d5e3eda177c84d10960bba1e8c05f10a221346ff87d31c910d1e98d88f08373256444741ad8a6e0fca098c73b262a1e7a04dc3cf079604c404d866b0cf207aa04dc1310372026a0aacb4d1e71026e04d83d102aa19f420740e5990601e4566409b826206e409883cf0796026c33581ea8137026c34186410ca601c425883cf035a04c432f83cb068e2b6c45f80e50cfa07aa45fc6610cbe213442583390ff90d1e426865f10a21b4c33083c5077a1a0c1a3834104e604c4207867d01ca066c5b64347835a197c1a3440f879e103c0984841997601dc57246838262199c339856c82af213c4258157266e083a0abc7710eee374a098c1310cda3d840988b0f0cf21904329809b00e219cc25888fd124504c60d6809b00e20f3c1e583bd045204c40ab83d102aa19c4335867515da2c8c1728b2c87a306b4330865f109a212c1e283bd0ffa1fec2dc833a82ab026c1e88b230c82194c03884b1079e0ef411481ad0cbe2144426884b07960f1419e868315b625346c68d8b1b0e35c40aa87d30cd23fac1728ab48d070f141de833d01360f4459186410ca601c425883cf04520bf448a8d7082af) (ReplayFast.packedGroup 6 0x34e40ab801d002e34621accd3502ae00743d580171a76213c3298641095e34646c4420f82ae03f404d86650d6a1aa4427884b041e0af43ce82d90a4a3d447bd83d726124d2c9b58f5906031654274424587ae16544b7420f9a6a3da4153820f01fa213c42693231ed9083e0ab80fd0136199435a86a90972213c4258f61048a3ef47e087ab103a29f4107424581fa026c33286b50d523dec1eb8f73041f213c42587ab103a1dec53d86df269503f60ab801d06b234e442688510cc61b440ab8d35109e212c324864108b212e407e873b0e7e1d042de8301048a3cdc7978f291e723cac3d5881d0b2a399a07ec84d10a2198c368846b08b234e407e898d088e34d41078737060209147488f231e52010c0c6896c86031ab42078fc0848b213442886630da211642768f50841f213442886630da211ac0ab84b908b20d6469c80fd131a111c42783cb077a0b9410786e50dd60c041228f871e523ed415b87ab1bd1091669c8157109a214433186d1088e03f4235820f131a1bac1eb84ed1d223c8c021818d048913b61eb884d10a2198c368846b1a7203f44c684470316197449b843100863a5a107c3cb077a0b9410743019e6e3ef4754818b07ae0c021acc1571eda1cd41ac8b410e5e1cc469c8b57041f2bbc1074359803a055a0aac18b262d03f60ab801d109a214433186d102ae05541ac80fd057a055c42586490c82116425c85bd1b361b1c02fc4b9109e212c6d1805f079e0f2c27640fd909e212c0aa8da300be055c1e783cb01fa12e42768fda81fb0d64427884b02aa368c02f884d10a2198c3688157079e0f2c22c84b901fa2b84276c68103d633aa07ec84b0c92190439a87410b7a366c07e8b151f9103f6427884b1b4603f43a487ab1abe3f7413589be86b3212c0aa8a3706b105561e583bd02aa1cf439b873f05ca0d641ec8a291f990d6642688510cc61b4423581570972116439f87370e7a1cc469c84471a6a3db41e583bd05ca0d647918e911e6e3cbc794818d111d0d6642783591f0e3ef47da82b70f5635aa1acc6530c9e19047b988b70aaa004c2578ab51a7611fc1ac41559a72213442886630da2111c0ab81550e761cd43a08d3d07b213b479c8feb1fce116425c846b03163f047ee8ead111f1ab43d580431a760912276cd3902aa1cec3a08d3d07b2213442886630da2192432086ab103a3cdc22c846b03163ef42de8ea90b2a010c32e893712ed05560ab83cb077a055400d82e282ab055400d815682ab34e442688510cc61b440ab884f1096192432084ed057a1cbc3d0888f190e05545a38d9f0fa2365c22c85bc968f0554292809b10a2213c42686e3168e36846c583f50d3e35f433f8f2f1dd20ad47c54b478dc6213c32486410fa22d1c6cc8d89086e16f2643cf8f1dd60ad479a4b478fa21d1c5a38f891e460f64271818b26de1b725a3c7d112e23b9c15a8f2a911f026c428884f109a35ac6b48d6d0dc6358c1fa869f1ac219fc7ee8fc31fae3e2c3e8897089db2144427884d0c9e190458d8d6b1ada2d1c40e88b70aaa13b4389888f1a7d2d1e58d8feb1f262d1c79b4b7f96fe03346434d3f9bae1b946b2405d807e017269ecfcd103a3f4268cc3cf07960f141de8d1927c52d5e7bd881d1ee51b7636e865c95df006c58d49b9a6c24de24b8c7d312e12566464930d03550f464b3868c82af34d40ab8f68836721840d541578366214404d884f0d3e101c48e930b09c2055c4b48f4908ee1ab41e849178862240e5ab893087a33c440c4891682af06cc428809b109e1a7c48e815709c2101c985930907a23d241f78e9712560034021800a8adb0f3c1e583c5077a25649f14157909e214404d81b30d42055c2b6488f8e8e3f9a2b6c851109a0f3c1e581e308d6081436c415789c2213c428809b03661a8469a891d109a11ac36886631e92194c32084a90136213c425864f08ee06d400c879f0ab2055c7b944e1923a3d420d9c91d1ea234d40d98f6887a311dc7a441b38ca6193c69a8641123a12a40d9841d120506ce48e86531a6a190425484071e9211dc0d98aef1ec106ce7b086531a6a190448e84a913723d2423b840710a2213c1e283bd09c2223c3728e471a7a06cc7bd83d1067a21ac2b641b388ee101c447864f0c823dcc3b887ab103a06cc7f387130aa134f642788511c8e026c426864f0c821ad436886d3134a1994235873d0e6e50442a88daf1c7e1d243b88fe49a772634428884f109636743718da29a7334d47b44d378d6e248e230844089c313844c68922920721444258903131a35e43718d7e9a6b026c428884b0d661c32699c6b30e1534c635b84409a5f1c2441f4d2d86161f2a695c14506ce030a694c5df0b85349e39f91f89a4700741164d218e7a16e427c4d1f96660fba68ec4070d45345e12680b49a274dbc2744d1188ee10c2687c52f07e50d1e1a393029a1b217c5a44d0b8a661392684c69d0ed1341e15b81aa9a0b0afc0d54d018cce199267fc5b918a533f615c826499f70d9412483d299ef3a7474d83d299eb1ae411193ea99e71eac3464cf1856e4c0a677c2770341311615b81ab03863112676c6df11ad311662281a08b3f4eb42cf4ce98e2e1a2a673c2a703552fce2998bf299cb14bc1f849099212208a670c29d0341336e27e8cd98b0e4de23f7c7ef0ed5335e29283f299ab101c1f14cd391ea)) (q (ReplayFast.packedGroup 6 0x1b5c36984d30e59320e32d8659001a2152634c0d907e63196450892a98c715cc618c61107a5309633788270f392e4e357859b08692e1e1eb932c96df4c3498d83f10eea06aa0d9c18b056a06ca5b3ccbb0f061e349ff4b658aee1f2a5b0c57309d615525abc6b90cce26925a3c54916831ce427b4911862a2442598c1bd03ed1e6e30983950f3620ea596c4591a612c6e12d80b4937f073c34689bf035504de09b80f4962b16143e64aef8b6a110a575c73727c12b8623583e0956b1c7c3338a5307321c2a529c6670e3e1c3a526c6470c8a18ec00a801d0ab2154c39c8a37145e17942f584f8946f17842f384f8945f01b40348253016514462888a29818a03041878888939f1c7c36a405f80be33ea4e1c05f190526e602f8cc2936f017c632498f80be2e4a452c05f114921ce02f8872931b017c5c3465780be32b21e9c05f0cad0d1602f83d286870d0c1da834492ef1ddc379497188de1112324c649199d25be0828c2492d300fc431491d83860682481c74109f522b63038387166121ae5ed80cb1609216ea1a882290a330c465981031bf1213e2dc8124909b2f24634810918c5212e0c5898e8f4b073c0d44143831614dc15f81428e27313c68180cd165d194e15a93028c9f101c1f746499c12040c62044ed808a13b2320c435126215b69ba80848973165c9bc44b3809210d21f5c4b312690f3e9a583cb91ea4c0a1e2c18b26d24d7a1dec81d12f90bf6299896e85df325463e80cf16250abe3e88c9e84c311e44818874836f1d049cd416f8a460f8a0afc77107d504c615c8b2c80bf0abc02f409b839606a202fcf490136017c2068f608137017c203809b10a2213c34f405f80be082c428884d079e0f141de81310972098436986d108d608244b4822b131a11bc2b68f4882633d8448e8f51036e09841e5865305de0974098867d00be2144426864102be19247bd816f035e4c044db864f0da6504417e46498ca60bbc098809b10a2213c426884b0f3e1ce43698f7b04ba05bc56082fd9eda3d64427884d0b2a0bf470387491c11057e32081b704c20f2c32982ef04ba04c404d8851109e21344258f6d02be1e7c39c86d31ef6270c4e78f5904be0bf4560816e85fb213c426884b1b6e36e44b88dba82bf0f2c12e81b704c2194c17782fd0c82017c1e783bd0c9206bc456815f045119261e581b704c2194c177864102de3dea320c1b704c20f2c32982ef04ba247402f809b109e212c32486410b7a1ce44db81bb0f3d194e12e818d0136213c426884b078a0ef418d833d06761cdc3fd879d0f3e161c2dc8525054e4d8c7ac43cb836e098404d83cf07960f141de86650e764fb21acc46f16c5098602f83cf077a1acc1ac41318e2604c4427884d0e5e1d9427e809b1eb209847a0413190d6216c09844e19372098a0dbc4e112ee06dc7b98a290d5a3da44c686b509ba017c04d86650e7e28bc1e7891d00be194c32083bd0f4a08a2517c46f1ee6082c1e783cb078a0ef411284a500264f8c7a48b6f16362d8a514c6b507ae017c04d8851109a212c1e783bd0da2111c23586651d2e1cfc0218f41031a2b244b688df11f211bc2c3898d0ffe08bc18d801319fa3b724dfd38d12f506de0db8f7a92ef06dc4bb8f7a931b026c428884b1a6525de7ac86b50e7a026c332494b802a08ba46fc3d7266122de153827704e1223e0e18cee904b1acc332416f904a05ba42dc05f0136214442583cf077a08ac11486b3094a1c2a0b7c16f13862d9a412c851109e213441289c30fa2383c70986811a3520964268b65104a1a046a287d31a292096427884d1cca1f4c70341b7836e017c1e783bd1ee6216c7b68359123a3d4404d885110961acc385846f104a3d2438988bf1eb12096412844710961acc04d88510e1611bc48e8f510d5e0f5c1e783cb078a0ef42528eb70cca21d439a893327da063498b485b923a3d4435783d700be026c428884f109a212c32986410f56216c40e8f690d661c2c237888f044a12ac75b83f5008e22dc0c68a6714ee3d043bb87d30cca290c1368a52916f24747a886af10a221349cb896c911f11bc1e783bd04524c24252865d081e3d2242dc7ab123a3d441eb805f01362144427884b079e0ef453d865d1252216c359870b08de223c11484a507de3d22447c84b0d66026c428870b123a017c3298641044a0fe4255485b879e0ef41ac464f90a2213446f41b7836e0abe157805e836f247498587cf00be026c427884d1096192432083c5077a193c7a88f730d5e1eac7168e2f103a1f4c0db8f6910b616f4359833d0e821992327c91d0f9e193c32486411eda1c4c2de855115d62d8242dc20b10a2213c42583cf07960f141de8a4d1bea37dc6f9896b0ee628bc98693071b8206bc9f146eb973a0fca363c7ab0ef113b60a48088881f24a41f74359851208ba02fc91d00bd0af627387e2841f084c0d44157808a218a07ec85f1235017e0ab8d35003a3da410780fd0ede017c4a540fd81fa026c33286b51ef5083e07e809b0cca1ad41078f7a848b063432e420f9ee6017c0ab80fd01361994354884f10960f3c1e583c5077a0af43ce852527da3d447ac818d0489017e0ab84b91ec2026c107884f109603f43cf8f731a72055c04d820f003a03f433286b509720f3c1e58359081e017c40e8fe71e72216c78c81e5039635243b98cde881f) (q (ReplayFast.packedGroup 6 0xa2403488668513061c0c083cd07760a2404a404d9b7a34dc0264bb9830206146ee8cc701962ee25dec181030a378c66480cb177936e629988d0996b03b400d8550963306040c28b19019e32d2026cda3030e06042c38867002e0254105801500990ef635583bc9823025475948679b723a52026c01310ce36fc26e86510c86154402684e9128e4c6c0c3818507e200c40198a8c90cf0eec1e482eb09ba19443218551030e060c74c8fa71dc23c9429982bf1821013626e86510c8615440268fa71dc23c942998867035101361dd83c905d6061c6df84e9128e4c6ca16930d03523a3c76a804d07e22b3401780d69b7f14bc2988eec9b7b19a43328da30e76192c32184dd0e6e17046ddc18303020f0c1dd8ba89b7300fc759404d830e06040c1818500992fa629882b511a121ae20381c30d490136435804d17d136de9b283ee98232b340268c109b47368c0c381831eaa16dc77b80411b6b4e8474a4db3830e060c0334db19e9a011c7594daf830e060c0344da39b46061c0c18069116936b67a680491ded36ae3de87669b4f0ad47924da58e7219926d1c46b116b3a540218f4c826b04d40ac85031169367e07a84f1097d04de1cf83a1026e027a448cbe71121367639a827099a7334c1324d9980ee39fa6bec205034535b614b81a09a2316642744be99552032c5464a759e4e0afc7714a5588f22cd251ac3050341289e3568d108ab7091c263871a8aaf156c31e8556943f0c1c12581af03d5286e18187b693cf186c0ba49e38b324de243cc45b07c1080610181fd068907ee0fd820106891d8e51a801d10f10da61b48762893312642204879946a005443c49e18cda1a8a3b6c7b10ed9277633b8fbe93af1aec24f844090f335b443c89e7031a42949298a351a72275c0cf81a303aa076492c840d13ba278492a86bb08b635fc49149e18cb609842238be900dd27760c690a50166133c6cf84791a6e49524ebc18d214a28d46b681fb13ae366403180b324b21364267840d14aa11e492a86bb0881275e6b681fb0402063451a8673143e4fb41118019225227740e081c303b2066c92c840d14360eac6be892113c2278c1f893cf019e275a50dc18d146a006489480030072289c01d49dd831a28d400c91291a720a9c0da839305ba286c4ec925f13ba11bc29b8a7513d600cc526887313c5366e1d580389afb21f41d5897912421a2c1f7871708de35f41cd8710944f063451a8d6d0ce6088c50d81d924b210340778a35036a030c6cd83ef07e201ec0678a269b3713f40c6892726d6145492b8a2b8a62139250dca35031a070400c82a707260b748948d7d24be14dc53a8c69005a01dc50d48799ada28d46cd88791b3a35d450f81fd1455368627e80c09457063492990a5205a28ac04c8a3513ce19cc35993ed0446070400c839305ba0e5489489d924be1c3426585370e3e10742ba89ea943f28d49db8d6c90f3063492990a5205a35b451a89e71a72366c5158407013219cc00380030cb6070c0ea81d703b200e492c887910fa0eac499897912421a2c1f782ed0e2e11bc92a86bb0e1e088c50f4d9d833e35b26cdc0ad03aa094c0cf49e7831a4294929925b0906279c6cd8d9d015e367e26c84cf14a9367651a8d6d031a101c206925903b219b445586a29b3728d46b6818d1b3249642068d6d012e0634852925b0906000c1f78921075608140cf81c3007136660ec866d033e22ac0fd86a31b2f13640594d95899e182c2584d718276048a4f3c9e71ada11ac6b84d9388c235c6102806a9ab308140cf49e7831a4294929925b090628d40038003205a28ac20383ef124224941d593d9013200dc4f38083099612c430889eb019a352600c912894eb14dc6ac4a2b946a35b40c6809913c6103492c81d907c6068405d89de943f35c41a249fb94ea27ec23f8483253527ee9548479253d27b604c8d4913da27ec50f49df8132275c4f1803313b927664ef8a0f1afa27624efca2b13be01fc4f34a2b80ee35f451542f785e20bdc51e4a75a17e42dc23b90b894bb076418881a0946b06340c5920c946328d453a8a310dda297253ac6e50dc628aa530c60d0fee20ea51aca6114ea1b9c51a4d918b0215f41f14a4794d61dd45234d8f8c2e36361ca883a9b1318241e98d858aea15cc1f14d8390e618441f1857307a535fe1f2844307c215ec30585df09960f4a452c609114935f603d8079140d30e62ca8c389af716549bc4d7983460c340cf4d7789ae1cb26bac19f06ca06826b8cd6d04062e3a472c8e5121935b60c4818d239d35ae2bb87cc9ad3185c41e4d2f8c2e34ba6b2ca4314ce1ddc53d4d5f8f56327c3464d5d8b2a353a6adc5b518a535661f98c6501ad22962ba88a49aa311fc21a4d4f886a35369f484e89447288c3408a7a9a9734b43c1866493f700b44fd4d4993ba1a044f74d4788ae104c1e94d45860e34fa6a1c6190c361c526a0c931086934fe128835f068934f60ec866d0d4934ee0ec819e9a730624786818d1e7a34d60c18185248534c64a784e49a3714c49be4ba9867a048a072c18715c60604554807f158a2ea406580e501920f241dd81bb05d534660c1818501812ea60c38181030a2ea45468079163933ee3a084f682870f540a14cef86d21b243b183e499d71b4c36a8369198717b440c4cad899a1bfc127872c993f24a44bc4c878cbe) (ReplayFast.packedGroup 6 0x13c468a80f51222052c63e8847076504de0c38ad1013e35540278241030a2e340c08c971c52177445d8c7d0ae20c0c4b2814b026d22ee3a2818715a2027c6aa82410eb238140c28b8d0ca20f240a9cdf30f99027e3a28101030e2b440c28b8d0302325c71486510792064c32488450bba1bfc1d68243048e345470281730d9a31f46fc85710982014404f81531172053427880f48dff064c32485dd030e2b440c08c970c8619543ac8e050d9a37e426080511176163449f80a7089a01c403b8079083e35cc6fe86ff095d22ee0c38ad1032619243ac8e050d9a37e408088bb02711d662ee88450202061c5688185171a060464b8e290ca20f240bb81831b3e131c63e87cd1c0619f44e589951616260401682f51a2a303c48887891be203742b7860712b5064e080818715a21b2c3678e051bf201442ed81931176027a0c9c18715a2131c12386430caa163449f8b0b0f2a113438c807108fe107c36d84af1bf904067148181192e04040c38ad1030a2e341e483c30c960f341ab835306b635546d48e090d8a00b401781931a2a37c43a2819b158220640f6873f08e9064e6aa86c51b52061c5688185171a294469c83c9079a00b401780211a2a37c4431819b119a07b40c984750eb23c52145c247098e0a2a71cc643077620f441d8e378e5e381a4c8c4c71322272a6e1c4c100a2246c49e844c901738a44058dc70e8a06040c181851b860374063818103062f441c385fb030e2a5457e8651079225bc64e85cf101226f44e29435161620843b787cb0cfa272c61086991c15202e6e387451c5219441e481870302060c0c28109021e2a3c57a8dc301ba1f742fc837b19962f8c1a7880b137a2714a1a8b0b10421dbc3e5867d13962f7c34c8e12999706140c180c6987b06040c18c3d0206332a56bce290ca20f243e58b1f030e1a6434b8e35005a00cc56b4e358302060c5fa810318b538ce719865107921f2c0c38ad1030a2e346f9c6991be538ce32a83cd0e5e1ef43968e078d664f826e1c643077620f441d87850d66100263ece2918fa381a324ce290302060c3244ccda6a606aa63ec18103063332607ce290302060c6e18c7d020a303a718c52f173d2e2e35a8b8a9c5f19dc3324d2f90061ffc39b8d2e9c571ad47154e2d8da21f943854e2b8e3e340471387e50da138a60c08183024e3bda713c6b30e3e199c3864e258e724f42711c6b31a0138861238718932f091c2638996900315c44004e1f903a1dfa70ec6b708c2110a70dc735053609ca70cc7bd0d3d35363de86a099a3353421947d78a5e1baa157c2af0fae1f4c66842af855e325a70bc85f101d38560178bd29c2700b45e34e1183020fd424b8c8d0cfe3eca707c02f191931460168c509c1700b45f6415182a2131c1238871076604bc43481410f2a052407a4151848e05426cfc2470ae20c0c1ad8e0b02a305440a68d9e9c1b050407a4e0b86b6177426382470ae20c0c438814b0ad1380e0c08c9703060e1c1bf80dd0f12370a6eec65103020bfc17d8c5b18f61d8448849d58ca20f240c089d5139220843b787c90e8a1d74701481f8ca2190c1e483bb0f0e1f2c6ee87c8901b06040c1837506f632143c480dc8ab706040c181030f1203740c38aab098e0d3432883c902ee22743e58cbb1bea333c3ff867d0e8a3fa440689c5138e2c2c4b1881f0ab51e26328864307920eec3c487cb1bba32ea701c80d199d031e3af875d018d37fe3b08c369bf7032c76d42c592260ec41624df78302060c08781090fae2f8a620c18703022a8c1238c98984706040c18c9b020a308a4b7c181030625ba61fc18703022a8c26384bb19321bec6484afd8302060c0c28afd020a2c4a18fc18702ee060c0c28c1f188230fc54e8b07187a0c7c19288450606091c2638981132a1c62666cc3f020633326fac1030bba333a58fc1810306061458f8103160d37ce0168d149bdf16344324bbf81960bd45df815c9bdb06040c187dd0fa6192264ec18103061f444b7c96f193937ae39d827497cb374c49583ee95cb11dc1f183e5080e111c5728be49bd30e6438382310cee20fa6f3c32d04e53796008844e823b04746f1c5e50289377641d8b57107d376618887610f99375e12980b48a3f011400545198a32147c1e94dd38316002a5b5c04916d537461b68dcf849208226e6c7370d6a20126e5cd110b32509a6e4c443099211126e3c6b50e62204c40146f98df23716266872c99df08146be846b0daa33bc36b4dc18a2a0f926dec3d708fe4cea6d1c939086936262f083e309a236226a2c45b087d10ee21d84371afd34961c481a31a8a0682631c41307c528de264873d146e1cf46298c6309f1332628583e2972b143429e84f4921f2cb4305844289330f649b6415b86f20cac487815a809b161c32586431b46137402685bf0b7a12640c181810b922e52663c66b082a1a8a5cacf3d0306004c76d818102460c6c00a80171e3a2fa47a244999b6201360c38183009a10dc034849910cd2b569c589468933004c24c804d08de368c2c3937d0a623b6a1dec533077912667a2804d086e10ec24c8daf10cd01366de86511b46332400b8013079a331c02683c9002a07ac32a841d0ca2137432185531db63d14298840d030e061456a8b95005a34926dfc299034136f6663804d1eb9332669b8866998f061c0c184390d76)))) (q (q (ReplayFast.packedGroup 6 0x373440286070e7e05745df80c905ce304a080c1850306027c5838bf51856031c63e83030ae225e460f818117ba0de45018e291a720f0c32588190e8a38e43dd80dd0c0e208c36e868a818f06140c18651018e2442053c183013e192405385d5186e060471485d910a206145838187153a00bc1ed8c2a814f060c04f8c1f0c920d3c42280b103022f741bc8185160e061c54e8e2902ee04043e980dd014e30d403c8605177e2004609878918f9029e3e78643077606040c18e290c92027c60f87d301ba20ec41e866f0db619441e480a70e02100418f87cd0f023402080c183013e307c1a78845016206045ee8379030a2c1c7148651079205dc40789bd138e2724a1a898105ea0c0c17d8c1318fa30343c480dd0c0e20844b1876f0ad637fc3e440b18306027c60f818117ba0de40c28b07030e2a74714865102ee0f3431a86290982131c25d8851187a30d436686bf0d9219240b680a7101e27244c082ff05ea0c0c5fa8c1318fa1a6437c8d4a814f38a4321818103060eec3e787d301ba1bec41e409f9c52027c0818181030e2aac58f8101026e02c419280a71bea192444a802f19522714585837718ea0dd4642802d18b6287c33e869b139630f2053ce29013e2c7c0818101026e02c44068c7d0ae206040c1837b01ba0ddc63a8375190a061c555834d0c8605dc32a8139187a131c0a8884d0d9e32cc02885db0326264c434894112c6029c226847d00e2107c65b8709095d064e0c381811556131c1e683bb0e3a388434086db18b6054e0d7822a82a3131c02781f7037a262c38e802d0cfa287c62d41398302061c55581830d921b2c659806f00a23a5209bc187030238a404f81031556060c4248845187a333c36486cb196601bc0288e708203061c0c08e29013e040c555864303060eec120823b048e213463a8c3d0d821b2c08086fd107a20fc097c737100504060c381811c52027c0818aab048e30f40c18241109a1b3465986cb1bea19241a682af112a271c225813881630604714809f02060d3458f817703060f0c32580b10c42189c2b2856b0ae215bc6628cc118fa32a440f8ddd01ba26044ea87cf1bda1d7440c40b1830238a404f8103163e060c05882f506060bec6428c7d18f61e2406e80fd0c9237d46f68895138e26f4a1a81010bfe33143c78ad70ab630f2080c187030238a404f8103155605dc4b184c7104230f43b78ad681fb19441e1864b113a1d7c6e688188163061c0c08e29013e040c555834d163e05dc0c1886513022d2458589c9277e00bc65480b1005a03f408088710bb6175c42883db19810406714809f0206060462d8ca9030e2aac1a68655079a187c0808719187a1a6c396812f0c92203c15786fb0dfa254c65b412f830e0604714809f02062aac0c186cb0c5e2132080c071030238a404f81030c86060c32a83bb0db6121465b84af09621adc1fa83f7198a17fc06e883d107e1cdc5c5880281fb05dc04f834d169202c44c089c910ca2c2c2c68187030238a40818aab0c86060c1dd812f014e187c0278051109a214436786cd0c9230f44078e210f9e0abc36d883c8163061c0c08e29013e040c555834d030613042638851187a1b34426804f1661027e71483c9030e06040bb81830caa0f341dd8185192e2e345688101013e02c409b8c7d108e15c407e8dc71c7203741c3860702a238140a9867d0e5a1b6c35981931bfa32b437c8d730802199411d80770e6a21945df88ed181e086c0d282e4832705dc7148181192e061c5688185171a04dc63e88470ae202c4080818301fa371c71c80dd070e05447028607013e12ec03c812f0482355436586490bba258c4e38810825f2194438858d025e029a07ec185171a04dc63e8571108e02c4080818715a2060464b8e2902ee060c1e1864b01fa38146cf81511c120e1c1c1837f103203746b98c0f0d6a1f94016802f1a2a37c423a8a1e81fb060464b8e290c86060c32a83cd077603f41c3838301ba35cc37e872d107a224c41f41738e6e4ffa07ec185171a04dc63e8571108e02c404f8101030e2b440bb81830caa0f340a9867d0e5a03f44c086ff139235540278ea300de1b2432485dd102103f60c28b8d026e31f42b88847013e04040c38ad10302325c71481770306090411d8d551ae6064c36686fd0c9237e406e85dd1022130430380fc82a7211c47f87bb1c1226bc36589810482355209bc0b1013e04040c38ad1030a2e347148651079205dc70181371cf61f3433e828b02a6381209bce291c0602c404f8101030e2b440c28b8d0302325c0bb81831b8e38e406e88431c66381412381511302189c2b589c91c0220443ae8e088163027c080818715a206145c68181192e38a40bb8183075e0bd418182fb181e31f46d4878901ba181c09b875f0ec2192470085dd0ad6204405889c7009e01444b18d5510a2131c3668e04826f06145c6830318fa0bd460782ff1a2a0eb432883c90786192c0b98b671c0a20643ac8648813f06145c686510786192c3a281371c12206404f82f50606303c5b38c7c813f061c568809f1aaa09040808185171a38a40bb84f10c62189c2b8862f18fa112c70183b289e3061c5688185171a38a40c08183005e37c427885db0bae21441ed8e0089e3061c5688185171a027c6aa802f1be209043a281010302325c714865102ee18bc45c844b005a) (q (ReplayFast.packedGroup 6 0xf240bb83cd0b9e264431c80b10cfa26040f683550336302a07ec183013a38a403d810515fa03f42e685cb183a060c60c818703062a5401783db182d03f60c38183013a38a403d8105152a029c61084c7048e28042fd810d013e2bf41818571108e34e40bb802d132e264448c896317da19f41d880b107660d4401080c718061b8457440c78306027471481051402061c54a810d013e2bf41818d3907920f3401081eb143e218c0d28c0f11ee032c13182c08163027c714809d15fa15c40c3818300f6041454a80a71842211c2fd8177132219f40168bed07060dfc6018a1f181d029e0c38183013a38a403d8105152a17ec04f8afd060615c44238643030205dc1dd80fd02022fb4053895b12c624fc4e3810317f609040638c190d9202c44b7816d0f9e1f4443880dd070620f437e8c02820703f40c38183152a2bf41e483cd0d9625bc48f8c0b033600bc0f6869b182d031e0c38183152a014c22740b181fa060c36686c902da203c4b740a7813a38a403d8105030604045f68187152a027c57e8303108e060426084bb098a306460d8c170d9a1a6c5fd80a7048203741c380c701610406714809d020a060c0c38a95005a2bf207ec1830b9e17344b786c9183102c60c38183152a05dc31484c118321b34364816d12de26044e4880e80f738a404e8afd030e0604551807b18a1028634089ca80f706040c38aa31c52060c32a83cd00f63104120823b109a31b43668c8f098203f405886fd0e5901ee04e818103062f442e881871546027c7148afd060615c4423817700f603742fc802f191a028406380fd0982131c25d8c8f1932324436686c9195a21344b78c6d06ae203c1c28d0c81fb38a404e81810306037406385f917a2174404f8afd0ae2211c3288643079205dc1e1864b077606144b189c7112a25bc40c86b51b9a201439f873d0ad20324173855505dd031e1e1864b0f9e206464e40a18302061c55181770cfa1a6c063407b813a06040c18bd10ba2061c551809f1c522bf42b8884702ee028403d867d0162031e4c88c988163190c1dd871f0d2220fc0b9883c80f706040c38aa30ca205dc32a83cd018e326439680a70db630fc37e8c91123231b44a1807b091200bc1f380b0818f190c1e48177079a0eec4cb86db107e20f435a87371c5e07aa050c1811c52027457e809f0c860eec2c885f70bea324464a80a1014e3264063883f107a1e443cb93fe818f06040c38aa30ca21954708802f0163107464640a78caa0f3437d872c814306042fa8c950c46190c1dd867d01421c7464c871f0d2220fc41e879127fd02860c0859303062f442e8818715462bf41e1864b131600bc42f8c8d112a1a544b78b8b1031027e04e8e290ca2061c0c08185013e04140848aa31626326c05380a11222383a050c0a7013a38a404f81050302042464d85d1030619541e687451b8e38e466580dd12de17e464e835b102226f4a1a80a10746310441186990db61cb2050c745013e38a404e8109020a060464d8ccb12de0d6c2e88811138a2c2c4de94350306371c71c80dd193a17e40538187154619441e480b1074220843b787cb0cfa1a64050871d193102c63a2809f1c52027408481050302326c665896f06b6174440889c90306371c71c80dd1086029c0bb898101620e0460740b1908606040c28b13030e2a8c32883c902ee0f341dd802f130232341c2869d18da1f2c0d7872f1c0e08aa053c09d1c52027c082818102120614589818718a22a8a050c4c7098a326434b8c8c813f0274714809f01422bf40c381831c162a52050c09d1c52061c0c08183030a043c5478e1315e9027e714809d013e194440589110142061c0c18afd152a00bc60b40a1813a38a40c38181030606140878a8f1c2a2bd204fc1810306308c0878be0813b027c0538e290306307c0c38a9d048e30f40c18187153a090c5fa823b181209045ff8185160e0f2432a83cd005e028404e8c2b0d3607b40f5872d040a089473f40a78302060c04f8bdd030a2c1c0c38a9d183e38a4053810300e2052403b8079181230d408080c7074e0d2460680fd18fa15c407a8183013e029c081807103022f740c38a9d00ee302403c8c350202307c0638349181a03f463e8e2906962ffc3658c3d01ba05440a780b106f2228c45494351616064c38e86811c6904061e683bb0e1208ba063c1510306027c0c08bdd030e2a740818077181238a40a78071014e307c0858379030a2c1c5018d390c8605dc1e6802d005e00845fa8c2b10c6031c63e88470606244c25f943517ce040435a819301ba1f946f486648327060c1e683bb1042208c3b986db182606bc11841518306061c04f8a9d03022f7471480a7183e042c0c28b07140634e41e1864b02a1040e0538183013e307c714818117ba042c0c28b07030e2a745018d390786192c08181518f9e206471c80dd0fb604e60108ae88207060c04f8c1f1c5206045ee810b030a2c1c0c38a9d140634e4016802117ea218c466810306960d245ff8195181a066c7864103830a060c04f8b07014e061c54e802d17ea00bc61580c718fa0c0c4238c1f1c5206045ee8d390216280c010886306f219441e481770caa0f341d98913097e2314a1a8be702021ad408187e508ea10740f581378cf21992081c6b50306027c60f818117ba0de40c28b071c520f240bb83bb01ba) (ReplayFast.packedGroup 6 0x15f427b455b918e23bc56c4509a85a035a278c59700924cf226dc2810ca5131e02489b4898b0d8c56444258d5e42d2211c423084a113225fc5950d5e126225dc2812161117e22f83d28913170403d4485864e1664270447d91124f3c2bc840488eb093c114444f929e278a226c70326f10bb602382ec889705fc6e144498d5a2b921fbc6ad1b790f3e0c683ce8263063409843b387b22e821d7c17f132d0eb60c6875a874f011c52a43a383124d221d0c17911590e7e0c6851e870f10446a343859afe11021bfc1891789040e333810286f31ccc62b436387aa374a1a7c30714690d3622c890e864b00fc641431f8d722baa17fc019149906b61ea81ac85eb131c71042ef8cd23862157c6691a9907a635b8bf883cf07a41e381e68517106c66442478ae2286a121c6b314a508f63048b6084771acc55a422580922e4a10dc6bd15dd079639b93d2837b1cdc61241af8ce633d204ec38f0139064e2be8dd882db0e6c4f3415f8b0224420a9c3171629054626d8b1a829f0e3c53041398e8209d2097c74104e504265b7868c820f33942978b9c82071c7c35041018b8e18ec2e240fd8a6e0fc206ec73b05b609c2063c7350ed102c62f18818814f092411440a586c61fb440c40a1847a1c6a04fc65f08a20f842658440813b1fdc306883c80f7190c0c08183077638a404e807b0212043c05280dd014e027c30f86230bee2f5c0508be3069e203c4e28b0b016220f441f86b5025d02c60c1818703022a3c36d86fb1c422f7a050c181030638a405280dd013a01ec0878109014e027c2fb8bd70bea2f6c0588b8b014102c632183bb0e0a1e5c41f40a18786192c05040a78786192c3e78df7014338e440c409f8302060c71480a501ba027c04e807b021206140878af50ae2061c54788470c8605dc1dd80b1073e0dd41bb8bcf1796040c0508be3101e271c4b184c1098e12ec5ea8bdf17ae1afc37e8d2f1079028604f88471c52027403d8109021e06040c2818315ea15c4058839f014a03741ba8bcf06ee2f2c081810111d20e8c0c38a8f02ee0f341dd80a712b62c2c07e8bd5020e21343658bdf132e0284063410780a607da07ec0a70302060c36480fd17bd040e0c081830786192c2e785cd0b962f8c5ea8bd90d86040c3838b8b0eae2062081c643077620f441f8799171503f60c1818703022a3c1e683bb01421c64063cbc70db6054a058c181030638a404f809d00f604240c2810f15ea0c0c2b88187151e211c0bb80c701fa21341a581010b9e17342e58be317aa2f6436480b117bd04064e4818102ee060c31c880f014e2f8a07ec183030e0604547817701fa18e426084c717aa1b345ef40fd8302060c08040c7813e38a404e807b021206040c28183021e2bd41818187151e211c0bb80fd109a031c080c5cf0b9a2f8c3678bd4818f38a40c18181013a01ec0878177013e211c0848187151e061457a830301fa213405280dd0ae2190c1e483cd0776031c5f180a712b62c2c36286cb17be091c4cb8991014221c436d867d178e0d2441e883f179a1f940cd86650cee079207ec34b04822602063c09f1c52027403d8109030206140c1810f15ea0c0c2b88187151e211c0bb834f101e26044e382470482258c5ef884d09821b345ea40a5813e38a404e807b021206040c28183021e2bd41818571030e2a3c42381770fba17e41bd80a517c6173c1a7880f138e27244b189810982131c1208bd517be1b3442640a580f60dec04e809f1c5204240c081850306043c57a8303030e2a3c4238177014a17342e58bd517b21b243678bdf109a0d2c058c28b0cfe0f6c5e940a59c52027403d8109021e029c1bd85f90fba027c0c0818503062bd42b889ff030e2a3c08888471a7205dc0528bd3123250d44aa882310421dbc3b88bdb016213742ce86ad027102c60c0818503062bd44ff8187151e34e432886430aa20fd45eb86e90271029e0c1818703022a3c26084c717aa1b245ef40a580f602747148109030206140c1810f15ea061c0178a8e80f70274714818703022bf40528105154600bc04e8181030638a403d8dc7014a041471c80dd0bf2282c0c38aa30ba21d1404f8afd0ae2211c69c8177191a029c22384c100a2370c4b1859b0b2e108421189ad138e3aac7e78c9114362024037873302be25bc362866507ee3eaa053c09d1c5202940828181030601ec6e38e3901ba17e408385d10e8a027c57e8181191e32345058187154615c469c802d0042218c05389a707b651242848c92814b38a404e8afd030e060c54a802f182e02942e685cb18320f6c60e40a5813a38a40c0818317a234e40c38a9515fa00840868a0110c600bc016807b1b8e38e406e83870bf61d1404f83030ae2211c0bb80a5014e26b44d78963130213042638c1918421b34364816c814f25e41818571108e34e40bb87bb0d161b744cb40a58306061c54a8e29013a2bf40178c17005a2fb40c08bd100f6371c71c80dd070e17ec04f8571108e05dc1238241047602946108bfb180624644b1869b0d960ec44e3896f123e031a03dc183013a38a403d810501fa2fec0c38a95014e30842638a010bf6043404f8afd0ae2211c69c8177004202c44b786cf183217344ad893f0892108c57440b1813a38a403d810503062bf40c38a95005a2fb407e8bfb014e308426382470bf6027c1818571108e))) (q (ReplayFast.packedGroup 6 0xf5c2fc43ad87b20eb21d7c849075d2f961ea8be48743210c1d0475d883e1d7210dc6bd043530866c483e494171af45054c1f8e7218ba1a6c6b70699171635d85c4983b0c3c1524c1b81ae171c9814c19827602fa59fc1a3167e067a5b0c63d0b7d0d7e1af833a8ff7204c3fd49e7831a279a4acc045214d202e0e589588223005c84d410f856a2d82086c149211d042e29882b5021e042c088810d1015043e15a8531031a21741d6810f08d9171e13b85c6982f2224322814493ab06344ea4c13803a49a2607c72f1b551bc63788b66981b204ca144c0b8e3e1a7a604c927125623d49c68c44949b14bc5264b67a6364c341f78b670351300e2988c03085610b468d4c03831a2cd421383ac8bb71af42ed485f8d7a217a5ffd1ed0d5a47aa5fdd2310d5a48aa087d393021e0362085c531021613a25fcc6691f7d293637d84e5128e253c98688f9149a33c25fad3cd06552fce3a986d2949b09dc12f8a4c8df714bc37d934c97db1acc92d4be78ae61e8a5f1c6b723a52f86021902e97bf05e40be80d280fb22849c6807c97bb14bc2724bd9a1de1ab486c4bd38092165c1d645038cde10020aec50302b92f4639787bd0ec92f3e3978e2e979b0ae46dc4bcba4de1abc9314bc58a62165423b937c978311dc45f4bbf8a6617523efc81d0fbd1d763ae86af23712eee35792fc9767011c01f904097431ab435792ba8967165c2594b9d899e2e6e12b80b2972f4e04272474f8f561d3a5c9c6611026371c3fe8c87077222f25c6c18b222d2de6356913296df1ab492d4b6b8d5e44e25b4c71f0d451f763ee87e296cf070c68e4b619afa356459fc27703862cfa5aac6ad24fd2d3e1cd883e96670ae42998b4e95571aac55546f18e2e1bc2598c73127fd2186430935e946f204c51b8dc6963f204c3b54b1b856e4d7a58ac03f20052c4e1058242960f4dbc1804afd8b7e01ea577d21d0d56485a576d1f10d5e4802575c049008a4342572d2710d5e4a1256acad5252d2b5e93d86ab24e92b5635792768c6b165c619863488db06342364ad1a30e1abc8bd475d8d5a1aac8d34489808e1d7219fc3bb0c960f0c19f848887ef011c1fb4ab5956a1abc3559148956b453c356915492b325640ca4a038c2620f2500c2b91405274635c8a00932b01140a48ab510b9254e93d873124ed208e0228149132a21720a6c9530f39052e2998bf317860afc688877f029605240a681ab104608e44e888ed043101f65f98bc300fa002a560c7a916f12ad69c980d895574d2c551c6df1c3d2a76023909a952b1af47df4a618f7a1e7252ac73f2795294e2cd843294a31af49e44a4d923a06aa51ac18d26d228d251bc7fb071e20fa51ac2b5079e223c0d54a1f8ed61d9450dc31116c9282e35c92749407440c15a917494031cf433249ff89b201a24f3c2b516a927160c481cb1389275615a8b9a9397084c044446d856a334a233c46708d927263568ac8938f012493b49c590c2083a249c4a309260f4a451c8a304c926f6356847f170d26d6356865c8bb716ec22143eb8d560faa225c5db0895269e0208ff6932f23640d548c188fe23024cac8b10231264e29982b915da25424c8c391045104c63d58533026125be15a935e92cb4e343fb4955864e49ba4a9c7a3072a35a24a1c2b91c3d18d602486349283012423c88011b45247e18587cc82e30e340b8491988f22eec4d449118a620f54574865d12524dbc3ed842909d11a2642488470d11243e21384e891ff18f40ba480b90160992477c5311355211642288470ea1222e1ea8479111523a623c8b6a91b70f54599878e91a30f541cf8479127221d2465c8db01f922ee2378cd6901b20343d34703831a0f5438148b98f1e4e0c51548ad89b64d4c3fb48a9a6ea020a451c119116623da44ec8f704c522569f383ee90d30f5424182131115217e2dd844490a30ad4426c1c9104325640cb481f8dce06a2408c7a90d19055e1ea81568c9f4c6c32747f783961fda406c81b0de5202e5e088f090134e545f9480187aa147a3fbc2b503551646495894f0b211fb615b88d28fcb14c43f2878e8217251c468942d021603623f2d38309d11f7647c89ba8c0b14c41ea8604889b165c024844c8fb714c41f947bb8a622b5451547038e0628aa3cbc5970bf2253c271478f8a620fc23c4c63b0c8a154a236c46d07a51d7e3058d288ebb0124841475b827603023acc1ab0066035a3abc8c70392065a036c067172e01b21b3c2a506ce030238ec3110f991c6e187857911111c6621290a8822f04b408b470986ba04e236ec36706ca1b741e0836706ca02cc033470790fa2332382c2d903811c0648a83ee8dff0b6c44c46fba6c21392374c92b07e11b865b482628dbb01b426a806688bf0e241a2445588aa117a365c6ad215d1b162228dc918611a5686986ad21c51a460c28183017d0f2e0cb83cb119519fe09185c28ca712ac30586111205192630884b08c73006483846358b2e10ca318c2d704e118be16c82708c47188c8574629839200ea313c52f0765188e35690a88c43177c2f384428c3f072c2ea46058bf2253c4d545f98092002a2fbc1cb19e5175e00d90708bab0afc0d58ced12a1173e1408cf08b8f03bc06145c5891a11542204593875624841f8459187e611bc5d984448b1b082c0d4456b857e07240d5421b8b6a086c51b84448ad3) (q (ReplayFast.packedGroup 6 0x82c124821f043a093c8ec908f08763234691801923a2441c241853b23ba0abc2b48ceb0d461adc2038233112a28fc06589f68ad31d8c3a093fe8a77120c3b18189000e06b449293d916ba022449a8a7a887706ec0f6c05f0cda1d8c0c480190e0a070488391dd002a0074153908f23a214dc0f687270e56096c8ec848318d2051c4ec864913d507b629b86a30d42101c3d488ca80bf1d8c33681bf0f8e34e4641819f1aea06841a2805f04aa1c140e086a3033a1a820dfc2d30a7604e20cec581197501ae38e806b0ec607b40ea819d04921c1400c825504a60ee469c87c703f606fc3a68015003a320c2b4843b0ce629540e085730e221e6c41d860d120515ce3b18d39131a15ca21dc7631a721bbc45e8a310ae610ec11947058cee1c12377d287206e27b485745698ad21bba2b9c903196615cc30885588ad315a414c87ab215a277c81a485794ce29043b98a6c833b1d8c14b819c8ddf42cc4ef903a8ad340e44ef90b085ff42cc8c28149226d0a664fe89ef005a28820cec1ed03aa06720f6cc930ec6323409787c70cae1d3405f41bf8e820bfc60f8193053235ac67d406b8e3a1f1c3b187411a7201ac17f867705b2307c0df813906ba07b41a2453b8716070217fc7cb16ca15a20dfc3c107721d8c0c4865b0cee0b6460f81390326005400e8cb319f6423c8e885870a4a24648e98a950b6e0d02035c18923ae1c743e387630e8234e432d81bf0dde0b6460f93050f4604e440d85250a9214ec2a2835d071e47441a28015211e05b420683f1124224941d58b5d00d60704105821f23b2120c379406b831200548478d390006070c125825104ae00e44ec809920260bfc03584c903e91bbe38e81bf0ec61d044128a0f037e06248eb87c70ec6215c09c86ef077207b61c581ed03811bbe3b1818923b2477400388bd0032005400e9107211e474429b848307e63264206892503862d740e086ef0416207444a8a7ba3be052444c915a90af06248eb81bf141e06243b182d3117a47648ee874110ae20749ff91de90af1d8c0c4885714f5283e0c48a0f193700748e84a0f83121d8c3a08631220e47748eb8537193606fc3b187410312199400a908f090611e48ec86bb23a506fe3b18a0f037e323264dc763191a0a9c0c489730f56476c28980c6944714dc3b1818909060fcc634892702921b7c8ad8e1f15e2477a507c1890ce6476433b91dd0cf247448eb87631a7200648838537193606fc00a8139211e103424183f1124a2d7465b88bd0dde20748ef821b113208cc8ad94010292283a377c65b14461bba65bc76303120e3c199838d1982456a45ec83f117a184c4814c9b83120064883867723ba19e48e881c3193314dc3b18189081a0fc4490895d0d1a215e3d5829b23b51f1e3b182c919351d363b1874d05920c3c64645798af215fc27b474d8ec61d3416b93d50ec61d3442b8cfa8e9b1d8c646874100321c6c05d84f68e3b1d8c0c491d5052e1d322bbc73b260a32642bb871c8e9b062c909818923aa32dc0ec927d03ae1d343b186fd0c5e1f1c9404cb7831206848ea47c7a5061f1c3d58a3c8e9b06248ea82770342062c909801904ee06248ea8d732502062c909874d18f649f43b1862f2506068c0eb87c70f56298c28d81d51a7244bc44480bf1b120dac1a282d304de290c1c6838f019632da317c73b0c5d362693e928125061f1c3d589fc9aff34fc0d14d7384ee06248ea86fd8ec61cd469c86fc8e9b09dc0c491d50ec634e43a687350df91d360c592130312475413b8c7b09fa1d8c06180c5250217c40a9874b0e9a29da2f8c5f106de20646be8af1028935a612b80b48d2f0ee41db869709ae1f2c3e68d559c6e1cb26a6cd4b259a166c8cb4d4b8b2e16548d0424d849a1c426a3c65f0da134be1b58208994b32941a24d1f8b2e04524cbc969132d347605e8af499eb094c12b819c99db099c65980bd0251215e18488568287073c206814288bf0c1422f4cd787b2218a669c8130d6a371c3fe860d0bbe16fa342c99b261a4c6c29782b70d0a3392166c2cd052609c2667c0bf018617ac0a247ed8a5e1fb2665c66b0cc90b2e646812f0342068c16582d51a7d215e2bc8856998b087c0ed81c093f306244fc8b770a6247ba3f4c7e9222533060a48cb7941228543b98a1899671d0427c46c58c421b12656c29701b932a616d87a6993b2d1c2a482db01ba02ec0764c9b85263232524cd650ee21dd452449eb942228b403b89ea99331cec16c86770f4d29ae5358a6d0fa6293a64bc2950ec532563a687471479324e14b8762992311bc5964c8f82460e4c13a4c8586923212646c74104e1321617c891293f327e452080cb1421320e39a82990dfb09c46928272855f1ef43978677002a06ec0d8879f055e1bf41cc824f045d31f698188f1263603f263dc1d9034131d62c087c498db1cc43b587650b020c443e54b898ce212845c444cf80d2133c0468a2e98b71c7c62bc6d50da231461b685e98bd22062362c5730d8931162068d1e9883177c2b9860907a530de61b83e2987f135c3684c3d867a0e3409248a5914a115c4398444986f0f9445284f890c3062c01f8860986b084c92d4c3385460682618c091025530ae0d2801e984b04ec0364c23807e404a4dec047137927261eb89c89233011c48c49b587ae26d2434c18b10d121261ea88628bf3) (ReplayFast.packedGroup 6 0x63455f807f154906360c3818111b9062e32181810306192c2df85bd0ff2048a0c4d32f0129050619d807a8273146c29083d281f703ec061410d8e7609c207ac31501e309440f54061871e0d0202fc1d705220682003cd910f95000e3b18003000e017c14b86fd01e21f143e481e10341017e00180070ec6017c26e8189031646f403080f5076e0efc164831719f209bc1a080bf0236006400e91070aae27e207ac189031646f464d800300c2001c0c491dd1e1e3c2c0c591bd0f521d8c02f84dd031a0f9c29780f50e8a1cd41388631054e441c2ab877d12e628ec4d08929113e4dbc3c780d901ae13a4272856f096e17ec17d85cb12c6240414640f580c2001c3e480f18afa2e42030c0070ec60c4414d8d910f91001e3b1805f1a720624003818b0e760b3403091bd05b218bc13a8295063603c41a29421003a0ccc00c91df23a2456c88385311b96005408640f180c206243b1818b237a18bc14d82d90cee1cec166805f000e006400a801d220e423c8e8853101e2199466291d909061bac27e844917c503c60c4818b237a0064883805f003a4744298876305b2475c2bb87cd081a1e1c2c08a5680c31d8c39d82cd1a720a5c66e8271071201aa001c00300c203c40c58763031246f414b8cdd0e760b3413883890346062c0c491bd1a720802078c18b031246f43b182970dfa486490d87ab242a06840f081df01ea04e417580f101c202fa09cc18b031246f43b18297034207840d1921b0dfa017c26e82d507120e545c693af04e6349c29985f10cc248745358557082a0f84366869e81eb062c0c491bd00be1d8c69c865b19f209bc90e831b00d60e3c199813922d614942cc8d1112fa25243b993b114721d243f040618ec6017c69c800700c20a5c9db862f0342050407a8cf904de4a6418d806b003a0ccc00c926d230a44dc00a853105fe372a0a0c763052e18bc9db805f09ba34e40d081a301ea09bc69f838f003a00642ab81399492215a07ac1d50ec60a5c9db82d701ea4eba030c0030ec6062409c814100c206ea0a0c1890ec6000c09c81410377476c063c523018d05060c481410032441a0a0c763027205041378cf90c5e09c40c491dd00be14cc064874509ba005400e908f0aae32dc42b8a3b10761d2431d80a5148d05060c48763027218bc8ee87ab23ae017c26e82d7220e14cc00e81b523a2155c51d874b1172101c3524139908e1d8c69c818905260a5414d91db00c204e416982d904ce0d148ee87ab0f5a06248eb81db0ec60b5c883805f05b2477429982351e1613740c5801d0376155c5168a4f143a0ddc0e987b30d42219412a834b144904e60c487630536476c030829300be137400c81390e761e8c9828613003a36142a941398312441c02f84dd23ba14cc00a801d0aae215c0b689f9017602e69e783e280c30624336867723ae1eac8ee40038ec606240c58003147a0a5c8de8061003202e2079c40d0d1a327c1f840b98ec60a5c07989fd031606248de876301721c6c33b93a481e706248838a43031646f43b180cb142a005405c816d0e764c12030c763147a0a5c0c4818b237a0b6405c400384ee000c502835300c2031405f80f301c20c249ea40f3831606248de827700be1d8c69c818d04e233e41378a430e76487417b81a10346486c14383131a7e23ec1b9838f06660ec41608d6522d6032411e859914e10186001827700c24edc06280bf0afe0a3a030c76304ee18bc05c400384ee1d8c001862f00c202e60c491dd00be137400c801d0aae2ddc53340618ec609dc00193b70dfa17c453b862f00c202e45318c95252a03cc0ea81a081e7017c26e87631a7203d41378361068a0e3c00e8d650032155a030c76304ee1bf42f88a7706aa000c0c4818d13fa0bec14388fb0762018407981390592075c18c41398ec634e407a826f14860d840658345071a285207ac76305a603c2079c1d519ea0a62078cd39194901863b18d39031a062c0d081a3276e07541b5834506e60b4c1608a42800709dc3b1805f031206340c591bd0dfa48642f88a77192a0d5453180b913fa0bec14388fb12020ec40a08003171a03d406e8565243613944a3899b0efa1de41c082c08007062c90c8763031246f42f88a77192a298c2f58f1b1e3e34e400180f301e2483c0308a590af60684208841507b6070c1e9921514b61a342f985d912f2258c43e84c100710186203802f13de0f840d184d500c2375a078c05f1172101c019802f07c228844f784d500c235a202fc7630312062c38e805f237a03c4148834f191903c60c5805f031246f43b1829700be062c0c491bd1a7203c438e82cb0ec503c6078818b0312017c8de876310da1c72078c7630e3a1d042bc8888814331941f8406b9afe068202fc7630e3a1d0469c8189031a062c3a687c700d619f4336805f03b2076c00c9107037e0d141b982d3191a04e41c78333071a0e2c00a915b211e05244fa8a09140e286407880cf14220a6c0f691dd05861e7c483869d0d322c2c5068a1309861b9405041ed8ede2ed465b41bf80be076c3b187c70e9a0a540978c8d0cae02fa02fc01d00be06243b18d390cda06fc3e381ed068a10ec8ee8019220e474415791d9043a00548478c9703820a9c511443b85b21c2460f42af8ec6087e3a08e22843b1d8c33681bf129607b602f87630cda1d340c4800703da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c240e9471d936623c2384c183030a145406046f588f226a4995842e8cb711641f041d383a63d522b9c08527b606a22a8c00f039207b62b9819683a7004c2a881810306074c09181250636161c0f6457195b2003c32d41d384ba1bbc0e98b2d0af113866d09378860715c418187b71c1a26b20f6cd1909fa07b427046e98d5a11dc48b4691881a3b0a2a8c25d0d220f9c3288643030206142a886e901d91bbe19f8a950af11ba61e483bb00320b92200c6b508011a467aa825d079206040c183bb030a030434884fd04ee006400d80131e4a3aec374852501da0a9c172930311e223dc986936f26be4de47d08587063e049419f46e98c86061c0c081830c9613944a788f904c60c6c03d81230b0e01342df83ad2742003474c4699882a0f8a33ec00d04791976005894e8cb708f447b46059b760cfe321833e8bb3002c37442f58cde1e7c37a869e80ff061c0c082f50bb2181402b8aa100fe2ada302c1870302060c549807f151d17660c0818300a601e40288bc885eb12a402882f48953061c0c18ab900ae2a620c6c67d0c8606040c1864b00ab16f409240218042176402a831f1a6a196a02ac055004219dc2ec83cd07761974117818d03b21c1434c93ff0cb506360c686510bb21954377841d0c8612a432e8db1030e060c75e8ec31d8e188c75d8605081a081448b8ad31852014473f418d879a0eec377865d045e06347a246ef803a015234cc7390e6e1a6232ec01500a9008602a80150cba0082173c5310a6e3f2a089c43512660b0a072c6731049008602a801900aa00741dd83c905ce194432186550aee12ac2ac8f451db636c40108f831d723e4423c853701ca044c11a40219b62176402a8f71030e061415c85370dde2dec5668021059506360c68f5c8ddf4c6c4cd877d0f521bbc1f88407081a34f476146ef93520fc4203840d1a7a3eca0c6c6510c8619541f3840d095610740c6467f97022dec3b88b848c631eac4df45dd92a206ee36f829880ab01540098f1d0c623d142ec8181030606ec37781231db6177469a867e8dfb0f0c32583bb0fe220646df833c8ddf06ec37786430c9619f42df86b90e7a1994333866f1db63d740a18f70837717640c0818307860eec0dd45dd8636161c3248f5517d23cf21acc20b06b10d6e06780d116190bd60c08183180a01dc5eb417787de002c49540558c62190c32a84ab0776029c6d886ef0bb20f241e183cd1e9a4f8c7a28eb30dfa0bd41028f4508f2060c0c38a99030208341088e9502ee262402a83e1080e2f920bbc2431eba1acc0c18187153239cc3288643079206040bb83bb0d9e1b3457387110e1e0d6c2ee866f10761f2c7b887cf1082203c3d78d0c85eb1bf423c86db0c8606040c183bb00ee2f5c1028e950d66014465786cf0d9a32f4388870f05ea32e237ec479040a061c5618183180a1b6c32183bb1d2a1acc0288d810d9e1b346c587110e1e361c17ac35b0bba19bc17a883b13161f3c70b46ef8c62176432183c9030e060c1e18655079a0eec254822b051208147a68f6527c63acc74a8605042630145618051079a0eec11586430caa12a41e48187078606147a68f6527c63d1475986ad0c0a084c1308b5b005e2b0a341c67114a918c632e86830cfa15e439e86310ce24f2a318c6311ec919f632183c30c960eec33e46838bb234d431886831ec91b066b18abd00f231aa341c67f0d051a6632183c30c960eec19e85bd00f51a0e33886430302060c32581250b7a062c9ff45798c860f0c32583bb0af118c631880171d6519fe0c0818307860eec4278ba88cfb0d042e1807a8cbb34d42ec46318bb234d432d86310caf19d40b946318c86195436d8071095e19441e6801b0c621cb433586c10cca195c32d873d0aaa4eaa32dc6430302060c1e1864b07760cf433f807a8caf190c0c081830786192c1dd87410e7e16f403d812506811926321864b0b7e0ce42de46318776190c36d883f0c62195403884af079a08ac1e48181030a0bac3248b5b18e237ec6b1463187920f0c1e683bb0c6119261e483bb05d6061c0c0847f12ea3eec53a8d6e8c63084c9f146278292060458c8c808c0b11dc23f8eba8bb317641e683c31b5e08222fcc47907dd17c61ec83d71f5d17661e183cd08d608222bcc33b15f915de1ea83d71f2d15ce11e88cc8007000c4cb456f800625a22b4c00319ad15960018c448aaf000c313407d800601f229dc0031555131600184c4897f000c25f451f8006272217ec00305f913c60018994898f000c4de44c3800626d2260c003128112de00189108933000c28f444d80064c8221dc0031115055e00181568847000c40044038006236a1fbc00310910fae00184f08767000c3cb43b1800611321d3c0030bf10e06001860486e7000c263436b8006108a1aac00315d10d4e00183a6869f000c1fb43298006126218cc003170d0bfe00183b285f7000c1f542f78006237a16bc0030d050b36001896c8597000c42a42c98006214a161c00310b10b06001885c855f000c564429980064d2a148c00311cd0a3e0019316851b000c32e4287800625aa11ec00310c5002e001800a846b000c59a421d8006208a0f6c2770d21076e0e881cf1e110176001805c83a7190c32a84030cde12c20dfc6430caa19ac33384b0837701ec09281ba831b061c0c0818c837734d419d418d8652) (ReplayFast.packedGroup 6 0x15644418ebb1d9a0f5429b800b1ab6164476042e385c60cfe0108db285c71c2410e82e309fa044c2bb807b11061d8c19f8fa71f363bfc7cb85330765087610e8ef6867f01ec3b182e7022615dc44182c126d613947aa42e380f6194401686430226156445e81411e8a36b43b181130aee01ec44182e705964c6c66a83f082831cf4279411385c60f0c1dd81410c86192c44a807b005a194432183c9079a0cfc2da85550a9e0d6c33086790cd607ac089435b867e190c016865100f616d42aa854f06b61fac33f8437882a0f8421b84048cff19541e6872d0af10d6e1ad86648a9f125c596433f85c60cfa1adc2e3117a1af419f42e39a6a190c016865100f61c242aa83c9079a0eec411873f003a0bac0f181130d72340417180310ec606040c2871285c70f341e481e30ec600c417180d1019e4fba171c7630302061459d80cb18b1044e1e483bb005a0bac32183cd107e08ac3488cc705c619fc2a7835b0dca044a33fc65107921f2c1dd8643107e1d8c33f8bbd1ace377c68186e50d023f4a33fc65107921f2c1dd8643107e060433f8c6b1916322437287711fc119fe32883c90f961d8c0c280cd0e9219fc59786811fb10b8e3b18181030a0b8c5bf8bb88d2319541e6872d0cd64ffa089c76303020614089885686b71d8c1ad8f308a9f1d8c0c08185177a03440678b2686b70afc7f042e38ec606040c28bb901a2033c59041138ec606040c2835a80f71c2477b8f550dde061c0c1807b2742087418f8112843b010474a411385c61bbc03d8113043a1cec35e8505005a194432183c90cee0b644d287cd0d2200742a9421d8e761af44418763079a0eec52886751eca08ac78e8f450a9e21a4759411385c61bbc03d86bd14a2220c3b1818703020f341dd86770cea08ac0898f1d1e8a14c411a886908de3042089c8830ec63e842988971046901ee37786430c9616fc6d6831f1e9a0f642cb807b08de220c7b286ad022501ee14483d90ec601ec18d88830b2e087475946ef87860eec38487b68d831dcc3ed4627910608f42b483d51f3515e622c86b70da10cfe384833e85c71c242bc802d07920eec46d82e311061d8c3288643078619541e6833f0e6e1af419d807b063e08ac36083d507ce154c2a78eb309623bdc31384831f8a3cc40858f8c8a9f061c0c08095086e153c1f046c18d82005c7a246c191b61b0433a86ee8d8300b41e483bb05c61d8c7be8da70d8115e6384857891b719dc38486ee917b190c32588958e1216fa0c4c643030e060432a81889107060c0c3888311174e8401080669107003474a486d8a6e1752431c7090aa521763c38f5490b310cc3578f7690af31cc0658b5e80af015c5424855830e060c0c2885315f2014c53f48498a6208d2400c8491001214e0c181851602061c0c28b4b009e2a22424c1870302060c4248bd5009e2a9a424c1870302060c02b8053151d211e298865290470f0c1dd87b786821eda407c5330ca520060c381810306319c5e4805115411fe60c3818315ba355c0278c2e8fe3060c0c28af900a22d2a3e3c6b327c91ede03d86430302060c32581230b811ece3578d5c8f5f4de41f784fd18751eb627e86ea8f371e6c02d46058302060c30281248f37220c16147978302060c09147878b6e1c9a3bcc52506a51d8e0168eda8e932e040668dde8d231cdc3d145fb85020f2a2e8d30d050d153e32886550a0a107221cc3ab05910d5e0e4855d0355074e1ea8105035106fe23f81358d5a12ca016c02d037e00846d98e94805b004c0164105a61a0b2a016ceb303a606fc010802d01920f240c3818103060f0c1e683bb003208a40f193e31e1a072404c8ab315222a7c5578aad0ba20d5c08285fb042204d20e9cd3503a5076e3338a54837f00b40f440318062076c796407f87920f3403f81eb034101fe0df8664806307240e78f12805b004c38481850302074c0168525003603b416d8f551ee214bc7a2402d830a19443218181005a0a9c65a80ed0a9e3d140e98031030a19443218181005a0a9c65a80ed0a9e1d2403f873b0d220fcc1f88483080e10343bc84391fa51a461ea80310e92013474a8763125501fe39d804d1cfe3aec00685d9080e10e4348402d83a60064018807f05b6006c0168eb28ef31aec33793a6805b1cec3288655005a107435b8504805b0f341dd82290e760f2421c81eb0ef206143cb878716a600b466f4797830e0614543803315611e1e0c0818500ee00bc58844398cd210e41f04779830e06045658d6100ee31fa21cc4390cc91d260c38183274101fe018818703064e841e681d3078601fc69a82088deb161c329c3d90e9103ae54d8abb00ae2b7a03fc1850ca2190c0c08cb5079a0eec00c82290062061c0c0818301d63acc74a807f01322ce454d8abb15c6015c21b8ade80ff061c0c18c07158a013c6a9403183a6190c0c081830c9600c42df85c90b7900c67a6801b0042074c00c804d0b0e0f240c38181078619541e683bb030a3d149f180130ca608a4759847900fe10bc37a89310a4a4c6c98680ed07de0a9c0d5803100662a2a03fc1870306111c03f806f1d291dce98d828683a7074c79e4763801a002a302c5b70b7618123a6c65d09c51d2632e84e88d833aec7928643030e060432a83cd07763e8411884b104261b022ecc3d50bb11cae11e8b988e4f06040c1812483a7)) (q (ReplayFast.packedGroup 6 0xcd619a8805072a09d2362c50f07c91a9e3688dd10da9014e1ea80528d37096434d8d76849b096c126469d88360f8a348c7c30309034618b85851111033e1c6817480c7135403140cd8b0a0c5c3e440cb819e032c59d80d1165d032e06580cd1a05033e62c8b09019e313a0afc69d02be1f2c397876a8d031f340f381eb04a24e7a33fc35d0716060a32ac73b1c0d19462ca82f68c971c7c6994189965a07a40c4865a8c93142c0c2464387f2132c20e46278312110a136c6bb08b609b2302c3d50ee633922f8c50b28310af615e82988ae7120c10985728b6b199c5b445a7a2364494297911c8b23111c166457796ce24c2248c4910309155629f81848a93072400781d28a53095410443cd8a2a0f3228cc5b9113233b457843858c16177c2858385030a06245f74121993a152403b812112050d860928361067913ce307861512050f1635583c489df1324270c41907c112be27b875f09f512a639985130799124e39e93fe88cf0efc1868cce88bf165418c44558002065a1e6c3cd09ed112e0d48437a6ca0fca1e9c5c50b4e0612010c02119050f360108c368273008409c43c980421b121e1c02118810eee010845e87670084452406b804201aa1c3c02108cd0e1601084928437008410d435b804211521a2c0210a3107ee01081fa84030084100433f80423082175c0211a490b9e0108d82851300841c3426d80420e12118c021138508be01089b883eb00844db418d8042263a0c5c02110e50626010898c830f00840fa418580420f4a0c1c02106890606023800a81d7008408980eb0439044e228844081d73104222409d88b22cb41fc83e080ff11641f2407b84aa35da03bc2db1bd5018e0318dd680af067c0d083e107c61b3435186a70cd215f43b083110f9101360fe8259033d00be2cb82f6805b1ab418c40218306061c445807f110601341ea823d11ee00bc0c0818300f60c6c01085c90d6a013444187631e7a33f42368f7113ba3c72010c021005a220c03f804d07aa002c49c84470226161c42c8f4c805b00bc3c38f55005a01fa028c677274d013e35a89dc806311e443a4021809e3acc01087091d36027474c802d8ec614c402688830dea044a010c09d009e00bc01686510c86061c0c0818300421e1c08985530b0e00c4596846f00ae01dc6588bdb00a22aa202bc3e1080e061c0c2805700ee03ac546407780ee1d8a075c183030a2c140288ba280af0f5402688830ec60334029c00b12560fb2010c02d0ca2190c32a802109562004029807910c61d8c4008057019a061c0c180ea813b0f9c03fc0310b0e044a02bc187030a214c02b8854809f00bc0c08183024a013c02688830ec6161c018807b0e1219247aa8531075a3cf2029c1830ff212a4029805117f901ee3cb802e809f1d8c01781130b0e00c44eb828908de1e1c02780778a623d52027c031009a220c11a40318062013602681128063220c03d80310aaa002c03d8031129e060c0c2870909c23e6a018c5250ec6013c066801d00fe00c401786430302060c32a83cd077600841158189095e08740928123013a0f241e681eb077608ac0c3818300ce067c03b4031803a061c1e4818103060f34010818b03d6067c0338031153e2f1c0c68c4880ff153c00b81830ec60334292802f03020f341dd823100fe0b9c092407f8caa0f3439683c903d6060c0c393a1005e06040928123013a01dc37e857880ef19541e6872d079207ac0c3818103060f0c0188209153e312c6308bc718ba0d6c624404f8c86195400b807700fe12bc0c5801d00420f341dd8229009d062e017818103061a640928e2309de062a027c185030e0f240c183cd03d6019c0cf803115ee2a0c5948b2b27de013c6cc407f804214941e683bb003a08a46d9807f043b19ac9d5407f8792061c0c08183079a06140f5819f00622bdc5418b2911c2087203bc02f0302060c2a781230306061c00b818503020f341dd822f03d201fc57a8a7f00ee2bea03fc02f0c0a02743b1802d0792061c1dd81850d6e116459683b301a201fc543826d026e199433a82ea80ff00bc3028183030e4e840c283c3079a0cfc02780510fe22dd4104826704da04dc03f43b3805e1e1c0c181872742107c3b183c903020f0c1e683bb030a2a045938b17108617fc028844b0a5233da1adc04f0dca3a8203bc0771d650cfe0c181871b690b9e3358436831b013c74a407b9e8a01ec0c181872742005c43388830ca62174017407b831a00bc0c0818300f60cfc45a85c9109e005c4418f9b075a3df203dc7090be236c40c1818500f60302171c54519fd08760278e7e831b1c240c641138e4e00ba03dc4fd1eaa220c3a6402f8dde3bdc03d8f7100f61944016864302261564171802f1ab61d8c0c181872742087444183c903020f0c1e683bb06b60b9c313823511b211bc04a820b002a2f0c9f1435b82263d12017c183030e0b8c9d0821d00f619440168643022615641ad83b3005e13cc2aac3d90e123e6a279c07b0ca200b432181130ab20b8c0c18187274208741ad83b3005e1d8c4418499129e1c247cd853309ca13f468c402f8ec6052444185370bb206040c38aa9030a00bc58e43b38ec60d6c0a48183030e0b8c9d0807b0ca200b432181130ab206047d38ea70e120b9c04c8aa886b71d8c0c1818705c64e8410e86bd00f6194401686430226) (q (ReplayFast.packedGroup 6 0x105e02182f687e711a4231818487d311440c243a998ea33243e243578e622c7a177cd27052e0bac67c42df83962082168c57d032634b413841e38f7a197c17786a504b2078a136c3d90521098639886b50ff5095e1ec86c08373145427a41a787aa0a320bfc6670c95044e245811281eb0a8c9cf8c3301ea1da20bec7a30f3e0e3c501417b89f613e40bcc53f0a1e061206ec29705d609c206ac2d91131034e1db83bf05260cf2050c0371e86125c05080371e8600d47a9851509ee33ec39c8f3b07c63dbc15c826d0c49028601b8f43006a3d4c05088970756189463b40a1806e3d0c01a8f530a8e3b64292817d02f20352043c741079900f639e83cc806f00d47a98515006a3d4c01e8ed9010e149427b873d1eea00dc749937b07c60f947a58407088e1abc1308592806f0f540be817f001a0f8c203803710ee0eac165892100860fbc6488f4a810f021c7a5937b1d26003466a817d02fe0ea2043c3e507aa111c043846b1d25021e0bd817f001a010c3cd403d82fa05e41f18407007a028406a403d806a3d4c292853716823dba01ac17d007a3b6401a8179010e3d0c06a942d128e4e4c49380658f1e101c5d58a2a807b004c758803d09fa0192047c17b02f2347a032ceb100ca011c0c48f4a80cb021c7a180191e3600d4032846f090611e47b18f4b0d76248c749800d06c634c201ec03d008e00fc047403d806a021c7a1803d00ca003423c808f9d264dec7a5406582fe05e404193df07e50166357845e807b0f640be817f059621dc66a8036806b021c7a185311db200640438f430a5e3dbc2988ed902fa05fc78d803d00ca3c2c00781c9006a21dc464816f1ed6065c13b828100b102061c6806a80cb00f41f183e1088e021c7a18f1b0a623b6429280d300ca067c0d180bb01da02f40be817b02fe29fc57f84d504ae0fa4059808f160501961f183e10bce021c7a185311db20f640be817b02fe05e4031806514fe2a3c54b840d07d23d6c54c84ef0c3215fc0c2406583de111c032808081a7021c7a1852f1ede14c476c83d9054e0b6c16f82d11e762cfc0f781fb01033a4c02e859280b3037479d403d880e3c6c0be817f00b2221c1d5803d006e070c0e4800d1e1635647494059880e3c6c04080871e8614bc7b785311db205fc0698f0b034e070c0d08277195a3cec98188f111ee4c6c1f7846f00b2164a0d3c17d02fe105c0d540d3801e0d5a040c4071e3606e40438f430a623b640be817f02f2069c0698037000202042c940d3810e034c7a141b9880e021c7a1817d02fe00f4069c3ab12420fbc23780d3165a3d2a069c0871e8614c476c84790b25021e0be817900363b640438407082a3d6c312887b10fa4e4c4bc80d501a6149429982a71ede19d400e8f1b039e0ad479d873b10221e8a043c01d00363b640438f6f0a6618b41f140879e360f8c33a801b1db218b42928405002e11bc75881b90a3614843198f3b056a021c7b1849189421242319c17d02f605e439d87a704e205b405d8d1c8c5b13f40be8179172e0352312c17d02fe101c20a803d1eb6073c00e8f1a882f105c01e459380263ac224bc01b1db10ea62c98036874b0a6c6ce426d90f64e4c5ef405992522214136847909063d2c7b186bb02f605fc0cf892303de3a4c01f800d00b109b60bf817901060fbc023803f080e3d2c43c8e9283730a9c0bf817908de021c7b183a511b206e413643a5854e11bc0438f6302fe05e41d2826d8106011c01f8f4b04da3a4a1d2c46f054e05f40bd817f27b224941d28f4303560fbc0e181c9080e3c2c1f181a107c2067c05d80bd00c629fa1d2d375054e11bc0438f6319563d6c33384971e960f5c41281ab03860ea47b783a51eea1abc14343a98f06040a043c17f02f2084c9af93db010d0e9623786370c6618b41d483a50c4a05fc0bc87310e7e1cf47b58f3b1ea60f641a38f43092e3d2c0238083111a4f6447a88d5058633c498381ab04ee247443843478a5e25cc1f986eb0e960d1a438c19105f208e47878f0b10e122d614b8cdc91570a5c6be48a99142268a36ec6dd0549229630485c287270e241c98122872f19fc1cb8122912b0ae463e488b8f5614dc15c88ca893f1acc69b8461040a364c24f88ab0da9220e0ef819e90e71cf4433c6672795218e897843b24e12176354828c8b2311e4023859107c9216632691fc85db24a449b82ec90af011c3568d5090ab00fc04c88a905950eee1ae83ba90a7182c2648184907f45e4206917e907320e4306861309e9208e2c087c890030f641654385882a19ac2a28739080a1a641c284fa8ff34e4c47a8c1a8fe315f45f347c38cd2298232ec65d09c91e361da83c104510ece28a93b50cc6110c1f183db09f213d433183b286170c2c3c687c28fd71cd43b4816f018609c418b80e1279d1f0e3498ac68497092c0f183b704511ede1258229076e07aa1e8c7ab07a20a1a3cbc26704d232fa3c3c6af0b360bda3b9c2b719551dc618981ea8e0310343808b728e0f1c1c01c476b87c20f8c26481388ec7030c18283668bdf17bc060436786ce030a067c125019e04a23b0c13b133e005c06781248ebf0adc318474d8d5e4a5a3a4c3c1078e0a92393c477081e130a389c0ab00d11c2628a8d208dfb145c69046f59a560302377c71b0181133e09d84ce8dcb229c1f243958626078a068c01301a1) (ReplayFast.packedGroup 6 0x13ae36281848793116435b83e509d60f221f9c3f308c637021f9c3f301de0f541eb8d850a4a145404383cd007a0f944b683e325361ccc96584692592062c96381850c26150c8a182b901ae22a444f87ab13424b0c4a1860982fe4b121f9cd850c1214541f983e48c130f541eb83d90a4a150430486110c2625d42a191430a2a0f541eb8cb325360ae41ea83d719664a6c01e86012596030c9638277260623c44cd8e1f12a24b140bf92c29153035c454877c92fb1ccc4124975a5be14fc964497385fe2eb430249718e7a06140fa854309f525b639c83cc92d71e4c6c6447d818a11f4060496989fa1fe24b1c01d242520ee3d28b4d12b5016e096805a8b4320ec114871488bb16ac2d043e988ba0fa24adc1cf0d1511f6187847c8bdf17bc37a494b9106060a4a4c1d503ae060a4a0c52f135124fe02480471fd924661538c8c922b1abc157491192022362484c82f122a2e92483c7ab0a5e03ca481c7ab01e70744079490187ae011c11e48fb808e11e40bb48e7803a40ba470c6af20611f1614d87c491bf0a546f348bf88f222fa46ec5150b2113b6109896f27b613b23e0d38d0351154e35786ad25ed0776331865f003207743e087a30df21a942ba855291b71acc4e7455b8ab6216a0b8c095002605c408d806883771eac0dd877a9197003432e46218c4215ec460c49d03091d2e3a5877c917b126c0c24439887200ea0c0c1810a3d225e1ec9264910b0adc442488d905e0dfc466480d854e2032443c2b7039622166668bae90f70adc42640b981760a7405c4871839e083a377c6ef018916862d0818490b70a0441748558ce2309a429c04704262302084c40d039e259c084484d801e21323b0c13b0ec2049431f8619145e0f6c202482f83a220ae0078196872f0ee41cb417787aa05da3fdccd3012515961ea856482630f6409843998ff60e623c3c0490f0d20a600688548d030c5434046518d5e1942408c6b318b5042e1ea810a90070f5c5e9472d8d6a1cb23fdc0c914011fae3578c3886d30da40d1467d87aa19f23efc6ab0fbd023e024808e8fbb012452947cb8e7632a219ac73f06691f1629187ea87a716c41e940fb853a03ea3e1c333191d1a5e2c086968b6f16dc1d947bf8e5e1f0a3dac2a305d51e6e35c8b888f2f199c60540c78536031a3c5c66d19891e162f088528ecb186c5a74759806a3d4a01bc0371e850dae1eb836a898b0f54262472d8e6228da1f5c3d707d50ec61eb83b086e70f5c1b946f98f46184c3cf46f795c211ac1028d591afa1a6c74683688db313645cd4369833e0f941f083690db21b5c359869a8cbb0f6432e445f88be0f0a349d31b0d1e0fc2348d18d056a45c2347d30d285a1d62014c02901ad193630886130e2916fe30886130e1516b628e809284570f0411545a98e924eba2d3c5a70b5248d429892488b5314cc29b922c873343e415b9102871345e4297917c86af2fd4489433b808e4952122c3d90ad20912188c46f063109560fa8c52829f16cc0c240938e62204c35a8765029e024c12a83110cca1a3c37c4311829e024c1ab83650e62204c3b2831104aa060c2df838f04c21ad41cc833b071216a42d645bf8d6a204c39887fd105620bc2df868f0cc916fe396864d0f950e661cc838b0ff916a6437866f0f96286c322863d0b5116b60a7809306ae0d9439888130eca0c4412a818306761ad4332868f0e5a191c31f864d0f9620ac3c582610b530d9415184f7041234dc2df4453900618343fe43bb8992214c0c382608127024c1c4c73110261d9435a816f0d2619921afc797197e0e2417240939026024c636816e8127204c35a86d106ae053c1b287310eca1efc1af83bb070e024a1ddc3570e62204c3b2814f06ca0c4435a86d10f7e114c1af8183105609842d687fd066e18241dd86750c7e10741f1445388a611740c285b1105209821afc14f07721cc440987650f7e1ad4368835708d2118c0c288290ffa09842d9835e87770c44398818307760e3c13087a70f9619145b0458584aa1cb21afc29b06bd0cee35a88130e6209540c6818310061ff44178831105616a419d864d0e521f2a19dc6910e590c5e2f0860903090bf61ec82fc829f1ad439886650d6a204c36987310eca1a3c18b88030ffa1e140a743178e62204c3b286b50da61a3c60684d306ae0d7414d86f70b0a0c5c3c28d5504c20ee42f081850b660cea37bc73110261d9435a86d30d1e303426986f707721cb46aa82ad02dd1bde1ab829b06ba1cc440987650d6a1b4c347831103061c8c37b879b04c11bde37b833a8f371e143e5863d146d1bde08f80c0829f1ad440986d3029e1bdc5c947838cea15142024769985a069a0bdc17b0ea316bc0c245598c12156432285c28ddf1bbc27b46c18fba33f234fc4591946196a325c459165a0d341f283e1099604e2017c447009200ba207c40f034d018e0318d690afb13641f043518276019a15dc66b082a1a7c2be8698855b2d5c6364241801e073c20685310f1e234c49082bb055a0eac463895d00722dcc0cb868b04821e541a88dee8513125424581390ed60a241f2407b90260f84606807b0da118de40986d28c670f541aa462d8e72381a312c0fd1252069a2c9c84312110c5e2c283170f95159e2e9856712b624fc3da44f985020a444b08750892f210c1bd885b1909117e31f864d0aa5)))) (q (q (ReplayFast.packedGroup 6 0x90c6c78e26917b1cd441248b5800a24549c681c91a0e45da2acccb30ab233ea1d1c005074522a698381ab0416070c713810310361ea43bd4629856e0afc87e40ef81de18a244bc6af230d220600d90fc90d72c9446a485d84ee0b7a428c73f27fd1bee26e873101261fec27e831b0df517ee15b85fa879f0a0415b83ce909b0afc32c484b839619621e5c2b70502072c1e54821850221ea3f1c1c9056e19623e8c1c90cb11ef613b884c8f4b006c15f90fa8f3f148c049479d881a100a3c4c7f9124d1dd61008ceb03451db637b86b319dd181620686048ea30a8c9cf85230ed90bfe002828d12521ef439787a30a4a0bfc1f884fd080e2f4436183dc8e9714bc4b9474788d62e7a396caa3124d06762da819d0205155e27e85568df320cc71340dd8e76037445a46a58a620ad446942f5800a07241578659119e0a9c41782770219078e334872f0f7a158c0f186a5076e0c1c18686f90f3e0bd46078b8b10791c2e6af8ce48dd3302437446ed8a5e10346af8ba48dd3293436bcbad19c91b0629982bf1a0a208446c88d726de1b7c3a58d0a8c131ea4304468f877e4eba32cc0051095142629b82b90a2a31dc3fc8407124e03f2019c00f05020ae429b8c01112a0f2c47880330a1103ce0798ac11211185600283ce8b8717942e14609a6364c341f8886b0355172e2038c76825f0a5c09745a3800a04149af459d8a8a0de22aec41518ed1536007885085d7001442e412f991a0bac097452d8f2e05fc3d489b08a1f111c20386e889d70adc15a914c899b1abc2ca841686c30d8409544af87720f0419e44a586ba0cf2251c00512bd10de21b81aa892b05ec93f448f89fa0ec2246c40d1b6e1e9222fc61712d5104e339897c80a7011c23c805284c3098430b872c87eb165420a83e10d32111c27e843327d235ea1edd12b002e41c21ecc20511b50d063ce891f0f4d00160028341112d0f5635b86d6868300141ea83d9013a4992115c38b04560d021ebc6bb087a0f0e24688bc87531334596418b8a26062c1bc436d864e098a0c5c18b07bd02c635b857903d202c436a42e98d6e315a132c48f118102c61b680b083eb42a410992108227050408941b79b8a2cb20bdd213042642aa0a8c50f02f209540bd84af08090506285841307bd044e0a0811308be1254275414187ea198c27b83e10822184427d4005800a3702099c2bf0c61016e250876a800b07d40a8800500b631dc2ce84d107b6104c3a884f48013167427a85af062e318c0c24005836e11641eb83d50cb20014863919500b604cc63b83db19f64a6c0dc8141007a25b42c385e10b864b2c964863d0c1a0c9c0049143083a0ba413288f327621f8c40e860885d30f5c1ea82b7003248aa004c00902920ae4451413380b61164323863f03721454099400580b611640028141837214542f0860b0265001663b821d003a006c20384d107b6104c0a08cfb036e11641eb83790b3a13dc27a852d0cc2198c39c860d05d20ea423580af000a21bc385820b0d920f0c86b92ed0b9641821e1c1b708b20f5c2a684a30f560f0c869809920b5128e1eb92ab22964bbc91f91a5057224ea002c45907ae00142a684a30b464bbc3d592e6800b06dc22c83d721ae4b94975924120c2026400244a3a5c24aa4974875f247906de02d81b70d82129c25185e30dd9128e2ae81b7099211641eb83d500b6185496184a5094619243474615836e132402d855d08b20f5c1ea86c1002e129c3248379258e1dac22c83d707aa157467d929b080e1852376c55d036e1e140dc46498bce1922360c1b700b6157422c85150d1f132427a860b265d15761eb845907b20f5400b92c0836f06dc0fac459112d06de28a83e3002611641ea83d7002e450c0db929b00b61344347841b02824b2c234818503720f5c1ea86590b0e18342d7817f232a13dc96283270e721574964414183ea0502347c45907aa0f5c00b805b0d1e0de4963468f802e11641eb83d52586101c0db929b00b618561eb83d5002a13dc91587390ebe4b222cec5e10b3905461eb845902a106de02d81b68abb20743604005800a21c40e7855c8c23142c22e453f8a7e494a2f1c41b0ed5172e04c83c28b4720742a68a6f0eea292a2cec5e709e9153653e8a690eee291229fc95522f1122e33083cc887f198c1e643f5887e14fc29c83e909160fd40bc83de887f14fc29c83e9087e121e20883e0887f14fc29c83e908ba10fa22fc11308ba10f21fdc3fd10f10fce3c4845b1246110c0c5845f07bd0f0e1e189e887931ccc50f85e30c010f0e4f8874713e50c5e20883e2822f045c062415187aa498a05ac66b1349028e39e85a3194101e605a8d6902a20f1c60a405b879236141eb83d907aa14941e188a9088e11a42358463062e06142f9854b0c22184c30a89750a7e153482c914512864b7402d83fb082a0f6c96c8c750f56297c5398a7d142e1f4453286ed0b9628cc2ce8d1712ae27c44a280a300f2121a02dc3d907ae41640048005003a48e415f8017015e43441f989db029227948d1868f024a220402d494382de0ff41e447d187ae0f645398a7d0fa2207453c92db0d9234ca454c3e5079236141f0841102f20f241e1889787ae0f6493846ed87ae0f64105886f0dda4b6a1f9c3d707b2416404c90d087871adc03f8113078607a21e4c3c907aa225a1e4c3c907e5) (q (ReplayFast.packedGroup 6 0x145c04949578a5e22ea1c4c1050cd246148bd81050cce19ac4e78957111a46041c488ba939f122c08249bd8cc222024abc1050cd645e248bc043201523e61f183e509a2160420e482f8a5e0d4a162c2b90c2904168bd88f9112e20bc162810521f6461c00e9179122e235629888d4922f45ec8be8739122e20948c04917a2f2172c39348f982e60b12375c52302de0f942038447122d1a4623b86eb09fa1122162d185105e26f4162917b020a273c44b915b230e43ec2ca85330602253c47c86910a460f94223895719a1273e4de82c5105e45ec8be917721f60ae48ad8897095226dc8c145598a5e194a162c9bd058a15648c2917b09ba225c1c4917911aa461a4e4cd13034d271638f86d285fb352c17e4559858a26f4082855922f9270e62381a68ab314542ac49bf8a660c024dec10510a20b148c2915b166245e48bb91830066006487d49b9801e0d524dbc2810c2926d6008835493670a040f649978b2a10d24bed36b0531131e2ca84c692eb16541a74957802a122248fc23518f210d245dc9a917d5224602383548ab300642ac482f803204123cac52517491a4687d91771802460a296c46f080e14b22a0c01521050296052826e8a2708f44d0437d96460a1a178c91f034d0b1600e810484db0ae43954105a2d6150426e897d020a1dbc8bd89570f2a22ec080851322b6225c1368291118e0a1c98681cb03ce26cc0d581a9058a26dc2ca834311223452162c37d1dfa3bec8c991910b2a20bc5b9840d05e20a1411b87e5058909b68b191b12366463414086af12ea09b2289c8bb0f2a255c4be917b0d22265c4da86af232626dc00b800f0a2623324dac9b50d2126de42d91ba936b0a44463917710b6460a4cbd17b12fa255c3ca88bb0d2245748b486af050e4c3465582b5003643da348d163236246cc8c682810d5e1854348801b220122ee0b981048fdf4c3498d88270d7206ac0d482a70416079445d87148f2b45ec082897d0f2a45fc3f7915a9123097c41747ef8e5e199435487450ede45e40e5800f081a00ea3cac10512ae25f439786650d5245fc8ad801b050e4c348bb87f721f5170e4b38286853711ac1f242478a460a6c3f78e1a80770a1c146835510ee259c4808043007600e4345868d048e22443ca4541a2fa04144cb87390a2a4ed45a384f70dde15042e149b3a31246744d8c85b119e0aba4d6c28726362e924d4d31b050d263625485450e72389427b850b131a34a24cbc1050e724ffa4cac2130945263e1538658931b18341a047bd854e1ef24c5c40d0e4d10d621a898992660b0a4bed15b12ae45ec08281730d86225c8bb918305020a444bac8c710551b0e2b1892d0a461b0c5e8489d847a2272327c6af0fd610d427e89310c9e0f8a4abc10522b64e9c354895692e711dc12b495f882a078a0bec73b02fa09d24abc73b110120ae0e4882a92ab1abc1aa4945884e08d249dd36b0581247e02383f6922b08f446c46e184ee1b82452c151050d22363569180800b001448a4439800a10e20f6c00503d906ee00281ba90c300145d345d1800a1742414c0051119060600281808bbb00142ee44f9800a13e23d2c00510510f4600283d0878b00141e2472b800a1caa2b8c0050ae1000e00280028adf00142b74777800a279a3b4c00518051bc600289d48d7f0014430407d800a01f229dc0050a7511b6002846c8c53001451a45c7800a2712278c00509e112660028498889b0014226439f800a0e7a0d9c00503650bee00282fa82ab00140aa42d7800a0b5a1bfc00506fd0b2e00282ca8593001416442c3800a0b0a160c00505810abe00282ae8533001414c4291800a0a42147c005051d0a36002828c850f0014143423d800a08f2005c00500150176002805c89c700145ac43cf800a4d621aac00506a90af613b8c0e82a325fc3784105a2d64614082915b02a20af435f917b09ba1d0c1e78005055e23e43b4859505324dac143930d0392171c68384e30c52006c8c44769a326173c8dd46bfa2f61afc357852307ca111c3e88651056e18a4023801321091afe8c982b715a21f422fdc40702dd0af60a8915b020a45ec2fd82bc89c714bc3b48bad09c50af600281c9001e1afc35789150fa2233c0cb8277000a0a9c357829926d61654137831b057a1ddc1804729888e0f9235fc6bf2376225c394475d87c61e5c2da851b18dd1ca6002800f03921b0488291a1050e4c6c4a0801321191afe35f86af0f4a1f4235fc00f039246ec360801b220917ee8ad810522f61cd41e788808b8f17ec35787d0879f20943ae4151820a456c002917b02a21afc2e391ad2356462c35783ce8b8f45ec00281c9001e31dc28a84070bf6245443f88cf0076171c0cb45fb801e07248c985fb23751afe8bd84a9235a462c35787e282a3021c8be41418cca105435f8729028205441ee451392024232238c1cf0cb10aee6638471057631ba1e4c51306f218041e488a4820b46148ad810516624ffc39f917f0396460c4429176820b04148c24551800a1542082d15b22f6041448f4881800a0abc46781c9001e1f4445b8196820b1ad459893c91102072449d8885233a04144a1c52f0e8d24ee49d91909103105457081050392003c3608885110124ee4109176820b00148c8900f0392003c02181051a0d247e01e917c921f251c48748f38a5e235658381a69183) (ReplayFast.packedGroup 6 0x42ac106864b134e03fc9328657075611ec8339043056e1cac11e8727050223dc4ac906488f70eac32b864b134e11ec294456784261ab44304529847a23dc4f6447b8cae1ad407f87310ff6215405a831b047a11ec47b92b3269a4bd223dc5c70d7e4ac415b92f287571a0c93f864b24e21cfc197c6ad1101083632589a7041a0eac7fa8ff70cae3ffc1978ff30d623fe40e588850f3e3ff2197c6571ffe192c7fb85971d0239f44d38a030d063fe47fd832f03961ab47fe82f706320f4419484bd08f6159a1d5c0ff0ad2002c47b897912720eac32b8529037e1ac42fb895905824dac2b4897911ee0ec44d584fd116e277c2e78281105241a24efd0452096072c4ef48b78ad2236445b904892b31cc43fd88550636411c9a6906a8bef1a0c81b45298cae15a447b88d901fe418429490411462173c519905e8a53280c34185288757413c0df9053063e415c1d884fd012641542e7903f03b60f8c82884070bed083632589a7041a0eac32b90a90b2e25643cf86b11442072451a89e5218528d6442880f145b006c8394a21a182439487889150ee5256632589a721520d5434186ca865f03fc19784470c460faa1d5d0a7041b192c4d389590756083245bc2c1116222dc0e581ab03da09dc12f8116916f276497c43ab85920eac1d884fd0392026466a80388d630ec427e8698850b22dc0d5420d8cae15bc47b88d901fe1f3c5168a31146619e42b788f711b2083414285cf050228849724285a5c64bb4141c1cb1a0d08362b788d900163e147c092ab254e072c04d82af03da084410686b105060a144324a338d6a1cc44d287fb10aa19d418d8a3325524d349754a338b8e4a9c58d92e494631ad433580b517f20aec38f867925524bac2e792e8945b280c3419275144b171c9394959934e002c49c856f12f223dc46c9263037e28944ac8a1d145a0ec427e8a310b9e0a040f681cb259e0c7c9694a31a53e4a7418f81cb2546277e4ef83e2945b4a8496a92d1063e072c68392d692b3269c9318959144b002c49c81bf05920eac2b788d90d6a2fe451283b109fa024c51589e5253e072404c875d080e00e2515d2a113b24b5a512c1db24d1288e35683549443072c0f649b3839626ca50fc6ad132914a682d85c720b9125e15b8b1b1a0e4d34678877f038a125a197c73f0ff62cc44098c0d065e14a46a34a1d891e024a4d3c049008a269a50dc00d0ac928660068099081a073c50bcd9b05911f06495820b03861f020c8c615032219621a3c2b7068d28562dd885f067230c23decaf10f7a2262507c6d5080e33a2225c1c9089524866cd892081cf16ec42f86bd01ce283a509c00b129e24ac0f44a1188b2176a507c73f0672283c30b8804941f226419c8b830255039e2dd88990672039c0954a0d881a256a504c0130311281e00d9106940b0034809448d8906084c2464a038cd62142434c2bf0a6e10da3d7c9ed16ae27aa26fd0ab10d249fa08bc4fd09be045a0f4c45903d22cb42c3846f0f5d28060f48b2d0b0e11bc9c349fd856e1caa4fcc013200527de494936f0dad27d63cf90b093e708f4466485d854e217236bc6d717b922de45b81ec93e323644ec455191b206ac1538cf904ee15424f7c66f0fdd27b692b92830b9e4a024f5d25725062c6c93f48a9856e22a245bc277116d27a635e862081d71a6414480ea93cf01040228ff093cb0a042a849df880e33ca49dc93b26f1189e27e862692b3256493389db839615a40f688d904ee06ac45bc2a719f1027e04f862090f3004c8954627812649aa310c87908b6189c491409f90f24dec491809f0c4122d602285c68e4f01142d14679801e072448a820e8a7f072c2068909116e234a1c4d1af0ce2466216bc2d713de45ec16891870e4e101c5d584be85fb010c008843485af27bc8bd86ad0db60b444e78389020a198445a86790ede276c8d08d4d0cf60bf416b90ff06362d1429f49db820a279c45ac9ef22f60b441c4810522b6276c8c2917f0d5a461c2ca82d7063622d40e58661131e09d2487c9eb236e19cc8ba467993ca467c33c9174907f46a4338919685a304144f682d113d11a168b78673235115062978685056e243c21b42d1939e45ec08282d113da277c8ad854122ee072c8be883f111a19bc8c288850df6460a41fc2870d0a20fc8c2403b8522231c0e5800f081a216c01d454193da277c08289cf05a2456c0e5866113e227cc8cd866f233e22148ce8d0711ae23d42a0934c93e727b44ef810522b6072c33a8671236e22143cf91b493e3463c338918893df273c8be49ed93da45ec4ef898b22f127b6082867922d6456c082867522f60b444ef851f271a072c8bb8d072309150618d87fa85a30b44082917b0a821ab44f44541820a0b442a089e893d719dc337917293d345ac33991808a83041416885410cee45aa2a0c38913d2041436d867b22f6273c143931b22f245f48c289410a811eb629787ad012527a616889e8937b11ac03d49738d5a25ca168c9bd139e0e24082915b13d645fc168883f8cde4602168c1cb0cc246148bc917d05a2460c41f870a85a3204c04982d1264527ae8ad89bd034a0e24082917b0db61ab433d82f513bd26f6082867122f622348ad89bd0209260e330865f26d6260a4f4c10513cf19e48b549e58cee19d48b649df871245fa4edc67522f127660e48d0693ab))) (q (ReplayFast.packedGroup 6 0x11e43ac831f0a92084c2b292868eb31594945458b8c960224168844b038e05741419279063e0f9c11981a524e649d411681cb0426120c0f38ce2850714bc17587bf0ade1d620aec64b01120b4422581c702ba162c3d7804708f20d4c165852519fe4a0c5fc831f0d520a0a3d7c64b24f225b4938458b84ba1dbc2c5890106a6236447b852519fe1eba2c5c7c91636162c93847c9856e236446b856f11ea2ebc9818277007a416437d92dc82bb1f243e5804711f6240420388d90a92084c449929116ae05723e5d2790cd22fe43548a0b0426120c45247c98a5e27dc3dfc2b70f9e236447b89a11a0e4c1c678934d0efe0714108827d10860cac050867885d7011c48088d911ee1efa0e3c2eb038e112c04480471202236447b87bf0f92195c023928b039606040f69291278a0a0461392948f9349b40c0831f24d11efe3e782b713fa341c9a6930704fa07140e58211065602847af8679a79a3212175c1c70896011c48088d913b219e41758bf88cf319e49488b570e4f279494a4689912649b20e3c44b0c96022416881c7007e498c32590310d1209dc14087268eb30adc939903103960b7c44282770e4f49dc37dc5231339071e0e3926305021bec93c8679141619d44d292768df708f44f846cb9c461b2a0fbc34b03ee2394195468980361534896461f933a336c4cf41c7847a23dc3e7844d03da4c0c13181c7038a0ac41a5832b1e9617de7a78bb08b1f006c801458b90e649d22a8c1c913dd112e007844a8a8335c4295c5b31705137e23f85870869112e29590a50a56192c04482d108961c2492b444b89be14ac2a8844b0e6e381c2a0444b8a56112c92c45518896137c29592590396154492f858b24ba1b04894801b0dda494a2c5c8550126494c27e84790fad154692c8541986a244404d44df8896192c92a864b01120b4444c82a715e209dc16f927289932fe492f444b8a56137c325854110e6154492b86b517f2429423c83e724be14bc264820b0895154629586b50aa21cdc66592528aa3137c295854124a6199c42a871f05751506852804716de0d52295c64b011214a63de82d089db26a44a0419d96a20672264ce27048638ac41684c90955137e325808905a21ef492a402d88ee00b2260c689122512f64048d04826b11dc09a44b388fe1ab443a44978092123e00781c9047a154223dc5370c3d10be3118354880311dc356891e84630a0483e422f8a2a08c4232822e87e324a45d24089807a0222154c2a924a90e8692f8d0522510c2e23f84ec85b744b426d927685530a1493942478c46150418f90b2818f1cfc0638247074a05bc18589a485074a0c93f86690801097e35c86671a024f2439b913e8233451c443914a816b111c5fb4089801e0222047c1cb1329022604790ab04be046405a864b011e49c4575828305961dbc3e7925724fa123c0444283a4e22bac1a98525058223d43b787cf24ae022441381e50f7e0a9c5d79280811323ec1a9856105964dd41b1898708f22d5493f84c111a2084c044425f823202d4325808f24e22bac142927d11f6101c57582cb06c6261c334825f0fde070c2da425f8cd20d4c292847916aa137c93f912f04261bcc40d87ca837f0bb4146415d87ce16d43cb81c3062a1f240df81a882330464325808f15d60b2c986815d24fa495c141928282bb2bac0ae41bf90b22c4a044c0890de612f42c583a082bb08f40ae925708f64a0a0aec2cb261a27aa08cc64b011e2bac08c828524f9046605a864b011e49c45758363130e1cfc941835308f2388c5aa927f042625dc393408f816a192c0df90a907e2023c08c873700920ec426284fd0d5a024c0ae866f27fd057687190bf136643aa08cc0b5037e192c85483f1011e0124142804906c6253c1c089ab098a41e429286ad05b60794871408f80920b04458808f0ad223644668363129e165c2ac90e71d9e072c4ed894d013607b40ca90c305520ac411b827d04be0e044d58913023214ac0ae43f1912642a402485970ab242ca1d5c6ad098906fe05a864b008a108c49c81bf07e20f7432583ab085d123e0e589ee875701141658a2524ea19bc1d587ee885f1f3c3ac9279085e49521f8c64b016a0114211893907ba06fc1f8447b93422364454442f82ae268447b88d9008a14bc2ac858f092d0fc60ab88f701fe1ad492a83f117f217da1f8c6fb0e621fec409927906362df4607420d8b2e13020dfc045050a108c495820d037e49cc943835312821494298928b07e244c2200c21302a108362118939008a08341eec47906d723ec2cb84b3080e10bc223836b09fa0f721f8c2db03c9083635a873f0846253c1068505084624ac93c852f1a1e0fc424184070eba49d2106c09309fa2f7493c8669080102d610680b521550a1611e8284816b192c1068aeb016a499423d925724fa072c45a81ed24fe0a0442a928088f7192c10680b515d6192c938927d12020a1646c8284816b1ad45759265140602d45fc8528841b083423d864b091e42a2358c01b22591a0e5fc9278891f083432586b1091e11ac1f284fd0762195c022856911ee236407f8683146617da341c0450ad223640df82850d064b82142c1cb050911ee235847a8d6301142b488f7091e280c3588a308bef495493c85cf24ed123e235926308f7123c1f243ab839649ca0dfc00b127206fc512420d841a) (q (ReplayFast.packedGroup 6 0xedc1cb432f8626119a15dc66b057505e628581788653012448b431588b20f5216fc4570d890b6e021893e85631ad431b42a98d5e1f72073ca1501cd0a7e2288486806b063c01a415f862a057a142c30506bd01ee35a807a84ff0e1433584a9057509f610e8ca70942192434c427ba43a011c4aa413f827e1442067c1850b4a13d42f580ce84bf01242cb8434839b0adc30a84e30bba06ec32c827f04f60dec2ff81cd0b25091e32591d28483073c5df41c5806a4762085c03523a900ee14f93ce806b003c01a810b0c9649cc0e28709007507161208035038a042c32582d100920b2c01d840104be27f4123425f8076071401a810b050227549444247a51615449434241806a0cba01dc25f006b091c01a82410c9644b201ac03b0026090401a81c50c961c2425482d1226a01244f240358076004c01a427980860d5201ac241006a44ba120c1cb038a00ec32580c9036622b43fb88d911ae23d413c8241050a09f416842858b72180416d427d9252005c4e392630f2a0de2120c24104f307143fb88d9113e0ad416f8277101607bc0e581b3115a00d401d864b0092010c168827919fe149406c8147109e04ec37e903884f34a04819899d15e604ec28e83a683c7130c93f41c5801e09e439e81e3038a192c13e840d24aa145438484f705a214941b9427d83c6173a13cc27903c707140f1873f04fa4e7429f427d83c6192c28c82d10216125c93941e3801e00d4085864b24e20a1493e41c5838a078c9294279806a495a0f1c00f0c9600ec197828503c5097e01a810b24f9090601a864b24e108de46c8979107508662cb819586522edc17b409b8d6a26f201ac00f0482065410c82370ab200ec038864b006a026c021804905a2004c801840d08d6112a11bc219032a0904085803b0ab2182210cc195048200ec325801309910656007825f065e072c120803b00e2192c0ca8013002e0f6c45681b30a9a49ac02482770a4626741684195806a097c1978241007601c404d8043002e40ba04dc1cb03da08f413c827d119a23644bc84c3032a026c0d582370562086447584c08483003c214810b0076192c1548071006a3cfc92c92550396005c92983a1008609021d0c531019208f4400823511b211dc1e783a087d70fac5db83b08553192c154848f009214a2154c0350852042c01d80710c9649cc7a782a90f7a0b44020824103c50a1632582850092136a214c429097600ec0099128897712ec00785c68c4f14bc4e44609802644c22e7c10b24b1171e32584db0092276a26dc2d115e2217444c44bb8216091c898443796da0b42214c64b048e44b21bed267003644c2197c10b0076005c9334283856a0642085c10b0e120a0a17fc6ad11750a0e01d810b01fe01c43258437002e004c12e84bb050649c489781c9056a06ac46c88d7125223d419784db08ee4a042fd83ee850713240e4800f05060ad4298842903650a0e00781c90506171c3e8837d055e0a9c89b88cf0e6e19a4282819705fe0a0489a45c78d52162c2e342838f9e0d5414186a90b8f2fe489b45598ed212da264d12d03920ad4298869311a623c4203816f05b512ee932912b03920ad40d588d911ae4dbc47a86890b9e189c6854437821610dc007803b0216004c00b864b0f7a49549299129039212ec35c8b5709921b0492e44bb96de12da225c1c902762bcc03481ef012e1c1c5b844378f7a495a1e7c9ef24b50e9e1c383778b66059c092410b801e00f4085864b05a20ddc9388049047a23dc511832e86ef192c168810b092e49c2197d27f16ae0c7c4f642eb808240c20e2c0170075042e00781c50c960b4408582eb0b2e012419783630ab224e409a8377063e1c9a1bbc89325210cbe01d80490ad2236447b80170d1209743b785cf14550bae32582d1143a042e0e2864b05a200ec12f810b002644b212fc64b0076078e00b9262838b003c32582d10076091c0e281e30b2e012489483a7101e24e417541e3838a165c024801703c60d8c2ac8939026a0e0412f9132838b495439f912d0f8a49dc0e488810d820712175c4c9002e1ae4929813524b5091e009803a83c71cfc0ed832f24d10716354868282bb00fc827403b801e00ea044c1cb056a196201dc44b0c960224168815d05d6078c01d8709215500ee85481c5048e00ec8564247a15242b40e58246838b1f3c141858b0389078e175815d0896192c04482d103c642a41bb85c7215633fc4398525117642ba1bbc437038b0adc3e783cf055e196430a938d038a09f498383770656028475a8678886f42a4855873d0d95078e3258089215210dc2e381a5055e0a34467892921660c7c857847707de101c0e481e30976065a2e3c6a917f242ca21bc7cf0506162c1be4429835610dc46c84291a250df629782b7079e0a1c14c837d0636260c304458b885a10ac9c342eb82ba0bac853865721650bae22582eb02ba42b40e5888513e90bae325844b02ba42a417590a70bae0ad40d290b30e6e257c36589b721610bae853841502de072444290b085070adc11e89fd11b223dc13e8d07260e4d340e2835506ee0cac356821911da24320e3c46b15c204ec20c8a2e82bb071c225864b01120b440ae828305d5152601e927c85d7152402382eb06a6149467f9283063e49f42e3927e8a931c24938428382ba071c225864b01120b44141858b008e) (ReplayFast.packedGroup 6 0x4ce0c880cb083e073495f800d209a1454004801d0d320f8c1e49229256e101c09992bc839b043c3b681cd0322032c2ae821104fe0034825427f857e003465588d91b820c5c49b8447055240320e6c191021e1db4065801d039908460069044839b003481241918322043c15a81c5967e06ee28a8dc1062e141c9a280b901810646087876d003a032c0a9c00d2045043e065810f02a505e615b819082a7003c883410f819605e40a9810f001e47948f491e708fe084c4358bc2821f06ec108810f240e17444b7410f80020ad408781c522b5002628a8dc1133a1d6c38d8008838b14546e080090a4a1fe414c41bb87960a0a0a9c1bb02a600748df41bb82f2054c10881bb003a47320ddc1bb003a472a0ddc2b9003a12a48e391c9103a06ec2ae91c482f3032c2548179038a073400791e923ce0bec8f141cd895205e436d800f04fe3c5c905920924060be40e6427f895205e415a86af04f711c48eb41c582a600748de4153801e032a087c149064e166c45140cb82a6175c13f827b02a6032c0e2873d0f8e4294087841f085d07160a98425019609ec0a98355214a043e087845082a7071432b815304ff04bc065415382a6011c065827b11221ab400d827f22a60b8c95c427f8d5a0d3c13f913c869f2de402381b285c70ad42d1929084ff0afc13f41b38366223c378427f9202236417140f1834203c40d1415382a60716065812f038a09fa185c71f057509fe44886af07e507160e2827e85c730d4983427f808e0f2c1aa41c58ce2071439c8824838b0f5413d8047019607144aa9298838b011c37882771202236448e8d04819709ec0658035211e0714065827b006a281a0e2c27b083e032c1718519139e052402382c327b20fec13f81c485c7011c13d827f019600d439e841f069e19d42a282e30036273c185910922220e7c356847f0426168c4c3880c8617107c17189cf008e00d40a482c327b20fec18591e487f7011c23f89ca8617107c17189cf006a0c2c8ec434f84f609fc0658035008e1cf41a783fb2226481498886ad09bd0fee01a91cf008e0adc1fd434f84f609fc0658035008e0d3c15f83fb8b4647621a7d1e708ce481213fc1530195055601a91ce82a719c44e840cb92da054c847827b02a609fc0aa80cb0e82220217dc005057e4e34655415384fe054c44886ad0d5e4bfa0a9c27b02a609fc06583cb05f61d041a782a7057e09c413b801b055e233c0cb81cb22610bee8ec82fb23bd0f2e35686af25250d3e1438659261a072c9af928684ff032c3a087c684fb1abc94c414182820aea0a9c0cb0cd61d0413f40cb819616740a94155883e12820a9c153214a05540a9834e82ab032c39987c682a7032c13d815304fa19c433583cb212e425484c8211103a0adc3998155050e14ec9d8899b0a4a1dec3d4861504ee1d9c40384fb0b0e1f7a1e5c27b07f611b41e543fba15a25941fd427d82a6032c13e908e879741ec840907f06f20adc292853a84fb09ec00d873304fa0f2c3f1907e879709ec15a87d08463145c4ce4153819609ec0a983cb0ce208c402381cb0366107c1aa8ab508db151c1bc43cb8e66006c4128231008e072c0d98a1f2265054e0a983ca88cf084c3bb43cb81961ccc13fc89104fb1aa433240cb8916032a118c89104231ab4357920682a719ac33885531121032e13d81a504fe08442a28739003608c413e90bd218a424483986af0396196415384f70f461e9c3f881530d0205b4065434f9742224213ec23107a908e60ff8d968463084413f8239069e09ec00d83cb07f608c484a906d0d5a0ad413e43fb8a3e0abc35790ee8463072c467938d032e1fdc11843cb803609ec83c90e9056a1abc13e434f9b4a1aa444842398c5a084613f827b0422006c11c8ba1055e4e3444890c3217a424462f9072847308e4247841f156a2242108c27f04f608441a790c3217a431484881cb000a4e346828a2c869f09fc108827b0036011c1a7895523d10d3e1a781cb11221abc8a092bf122234121a7c04712aa4ada108c27f0036084217cc6af23bd084613d82110473121c1fd86af21d243cc45690988423011c36d821106aa1abc8ac911522a20f2c8ab4211808e0ad4378846d12020b2c1a488d9134250b45ef835503661ddc35782f9047208441a79203241648243d589510ef614d42c9434f8fee0a0497d427f88ce429413f84671c4a161c1a7873917da332a233c27f0e72332c354801b04f622441fd907084ff006c13d827f092e119c20f827f092e2ad413d889120fe41f4410906c892f09fc13d8497174222448619091057e1f4224bc27f04f6107c247849709431abc5ec449787f609ea247c2b5008e168c37891d905022eec1aa4487a0fe41f48369081056e0a04357861484ff1c7c13f43fb856a0fea233d13d20e6450489f82fb88fe084c17d427d84f60abc32c938d039232ac849417985761a6413e872502f109f615d872504f9114602180471fe10c5e28a8dc1027e318c18b85550011112e357921c88530ae427843fb8c2a42c4140908e87e7006c89c43db8d5e4a3213dc01d04f50f5644883cf8d5e498213dd09b04f606042498671242d0e9e146890121350e8638f86b311b61b441018818828319ac0a0413f8c8a04fa1cbc03f14310dee0b7875c86e70fec1f942cf88b20ba2058c4590161077616781dc86bf))))) (q (q (q (ReplayFast.packedGroup 6 0x13f42c8448f8086003421a43a78c8a18f42de427b807e123a11ac03f0cf906ae23b86ad04bd05463368492826b120c11a40d78cd21adc9d34025804a4762015c53111d1009e44c8c430a561722012c02523aa09ec04391ce804b192c8e9847704f6473c26091bd004a441c5e285310fb6477c4928927125624cc9c9938d026a456c44c8339054e06ac06c80d7028e009c6b884bb1091009632591d304f6473c26091bd0d5a11dc25e815105ae04d412f893126360fbc0098025005615cc84741518c96474c25e827b239e13048de86ad08ee004c84783a70426475c26191dd0dfe19a48ef81510b2a3502261c4770a5e2f045b18b6d23bd130635684770032441c5e287db23be2494499813522b603544ab91dc894319b442842ed86a2022c6b8427b8c960bb4260910723a61ab425080470086423c8098049002a273c8de82b504f60a2c28a899d0eb60c3c44d44c1a3a6128425ec0470026423a250c51507ca143c1f144978eb60c3c36e448f801a02642b682ca85db4754250864b23a646f44b991070c96474c3568477091e4774009908f074e011c10982ed23ae1a4446c89850cd214949af86f3054e206c24b87a70e6e477a25dc043202512868ea849723be013c8ee848f8a5e192c8e9848f00861d1c80944978c96474c5e291070b2a11dc009908f008e193a247c52f0d21122e006808888bb31dc145841908ba0eca243c459125911c663b828b08320b7c0c2845d0a8606e2236c295275d119e2418d0e8883116c09d93a10afa28ba0c5c45905be062a217c1cf0dd90956285825487d3477c35591d88317062c59643db890601140bb43a7891a423a1c4c51526f50e1602081d3801a074a1b1c00d06a909fe0e7827e869f0fa422041e7965a1a7c321865a83a7073c206836317ca074c4bd86e712b5022620685d880b7016c01a81e704fa079c044805b006a078c007821d008e005c34c90f509fa0af64be8d7a843b002c4a78939194e1a6422384fd0439079e044841500b600d412e8009057a1aa40f38cca857b016c044803503c60e140e48d0711b24dbc00b801b0d3213f46858d7b2101022602d803503c602243579299006a107c00781c910f6341c13b88d911ae4dbc11e88f50092010c9a688970636187c0e2417980222402044c05b02f2005c00d89b9008e439c044907e82f3016c01a81e3083e0f9c15b8385002e006c0bc884b039243a483c80490086165425e8bcd057a3fe40a3831b1ae10af608282d70711087627284310a4a0d3a02dc05b003a486a02dc01d002e006c15e81e30d3213f400783a70d5a016c54e865c80b710542928533043a016c890434f88de087215ec01b002e007400781e3085e0af41a783da885f005c00e842f074f003c1d3442f802e007484d86ad0036007400781e3008e240446683d5223e448442d8671184e448a1f9c595008e203a15ed0a3057a449a1a7d36f1202428c85089bf20dd0af602383d483cf05bc3a141e38012475400481e707e6484c15e90330086003c0e489e5059608f4940930d1a0e4a0c71b81e2857b002400d912f0a9a09dc14086fb2501079e00491d5083e0d3c1f980090092107c12e921313ca00d40e4800f25020404942834315ca002c160859b064e26ec47a87e11a2a4d341b6880703ce0af49414425802a42aa1f9c1a507e50fee572835487e700244b143db8d5e0a321eac2b90a660b044b4865c87932d541e2c629225d0e6616b9180870b011c0bcc17906a90d3e00483e7020a0b5c41f43418006223c3954009802e002218bc32724f50bee8fb91f30ee64782171c6ad242d0a0e93c8231808640ea117c04320450716470903c83770f6c939419185f2474a0a6d135226226c488341418d4e330c3694119808640f2089c6db0d5a2b5a004c1130011043e006856e819f00fc80540cb807e408a004c0cf010e0022047c00d03650026004803d019649e40049255011e006c00482b9003a0714908408f822608bc08981bb02260a0c01a80090196023c08792ad0e8205043a0803525e24b940e5827f0f8e4baa087c55d006a032c00492e5003612a48a688ad25d9023e1418035019604643a0814102321d043e380090506006c01a810f2292451c55a808e821f00d493a810f24f504662ae82830012053400d84a90322046489d419189520afc0c892a72556172c31841918322273c15f800f046106460078190829b0a0c004801b006a12a4171913b229205348a742e385c6043c95492e1115a4ba2171c03525ce4abc45692ee828312a40a042838506044e22c811285530a9c13d428380120a0a118c54f039221ec442800304ee49dc118903085070074908427f84261aac251422f801242a20ddc00923a50646022823d11b215aa0a6c2b7078904ce41186a0821f0afc1e240cf80121ac2051c0452151002604380090036033c39e80a30e1214549da8adb0dde1bd429c8de3077e2222067c22f0013107c00480cb8cea0e144c686750a8a12a41c287390036389427b85a50b5e142c067834108221e0c248883d029a0edc3e64009803600243b68dc10376145418b81a3017217ba004c10f0196107c0998dc10012111c4e7800f0f0e4262099c00f001a3fba087c133225206443b6810e832304cc08780cb003a06446e083170376111c59f82b707321e1c8ac41cd856e2cfa0c8c00d2001) (q (ReplayFast.packedGroup 6 0x44c35487cf0e8a49c4229818b85964c6c1fb89790605044e42f85bb0d521cc45e7858304c100ce019818b0312045c15590b121520a0407f83e702260a441d18615118e0dd41538199032e07bc11f834b05e607c40f989b106aa42bc856821708a107ce14086150522231c0cb82f3074606641a5823f06ea0a1c98d828f16ba0f9c0d28477006e3ad485a898110ca26c44d788ed05fe0fbc10a85610de614ec3dc87d309f107c63e7832b006e3ad45d8411385021abc85a8cff0a4a054448490ac80670aac01981170316044c140804701fe0f9c1788901089a07b439586af11ee00dc11f82f306a62b64292834b06ea33fc0f84113855600cc0c58189008e044c4808ad5034d044e2008539251d00ce0c58189055607dc08981f3050220a493a9273003244b401992790e72388a089c2ab022e06240c581f7022607ce01f9031089e045a089c3e707ee0d540f9811283ef062493b418b831642ac0c5863903160aac0c48559215107ce3e7828101fe233447b8199032e2b645d7823f06ea0d2c179832b006e17da0e3d06120ba0c7c831418b8316012c1128281022e03fc0e38047120211340f6872b112223dc11f86af15b20dd40fb41c7822e062c00c8225050206241559271225a14c40e38534831708941558189022e0bf414080ff07ce062c0238901089a07b439588f7047e0bcc56c8375069600dc44886af03e33de41ab418b85020f9c01b903124e23d3c93d803f031611340f6872b0ae249cc0f881f303860bcc15383230cda070400c820b225a09ec4238703090211cc2c484fe85fb1f3c14080ff07ce0bf4027903124e20c8693c831d807e14aa17ec047120211340f6872b11ee266411f82f315b20d2c1ba803706564f344228912844b0894155818905fa49dc023847925024a5c56a899685fb11ac02792811c624a52112c2ab031208949409277252e40e456a84790b2a0bf2170c04708f20b262ca86af08690896027928124ee20bc94a42178f1630920f2c461099e34da08bc00f022d06ae22c8dc0822f045c8bb8117214a045c0c482ab0356495c92a8479008a108c2b281e51272496492d82250cda274493041aba4aa11e4022820d0356159435483cf17f249620f2c439055506ae02284231256253c36b893907ba4ab20c5c40d0ab9045e00781172106045c155818b21521224160936b09ce085c85881ab095242aa0d5d0a9100623bc2cb81ab0a4a14bc83890af216619cc39782e103ca1e9c85a8719103623f210bc2c9118e0b0447a828110b60db485690b5003241c41c081512155062e10b818b042e045c15590ab0d6e28045e790b2842f0aac08b82172162086c85a83270ab611748564217a15642c41408217216a0c9c242857109fa4dec4f342179402013c8594117842e12a410b82ab0312045a159cae5034d045e08b84e282af0064896411782ae23dc1cf8939008a0acc08b822506d5045e938927b064e0db413b811685670e7c49582b3063a11e4022855324fe08344a085650d524a442b19286863b17ec1ed42b38aa6161493a42178556062427182b3073e24e42a28217008a0a040f681c302ae23dc5d782a706da233493d885b251a19b40e08019041610ec89c4217808a055c39e8591080203940ab88f7175e011414081ed05e6113411f8ad9063a0c841f38037034a3d9c48988eb042e10ec00c91328b23233442d815124e51516022927708f208942b2929725121cf44338545251d0ace155818909c6055c47b80450566164c140836d24f60dae1b592848567164433986b902ae23dc46680450b260a045d781ed054e00640e181c10416218c1b5912d10b60acc34192728b27011493b836b25011646022858524fe0dac93a4585808a0d5435486ad24e2277429592788b0719cc35d86648873172c1ed4303881a0744672840d0d1a10e42018302813f197c04f44e3834a0b44082917b139e0b5c339890f09c6422445f91b886d711e4211893906d5089623c822485570aac64d438d824a0e3427d457d8eb630744ce42ab803a0aac853403b8a4605bc4ce803b0eb515ce28a87288a2f12a493544978e66145c377444f827612a424b42ab855600740c492631796003c448415d847a24040ae4117808a0b0c4578599089e045c329456d878e16a22b5c583083915760e8854d807e15322aad3790a42161c1eb45538ce6309a2a8c99d0afe30622a6c099142d0aae155801d24a510a60c09268856714cc21442ab993600742a6803d24ca40bc155879f24d50aae853801922560aac4f4926285570a040078f4701421f3c023872b0ae211340f6882907aa0acc155834b047e499c9368b490e6e141448586a907d60caa2a6c01d002200f48539265007e006489583d5009e49b22a3c00923a1151623b86ad001e247a22fc6b3104a1c3422f870e8a7711dc49a45398ce6274229ac90924e5114e4a9940924e50d1635a87310126204c22983448a5714bc32e8bad0bb10c5618a85850af114a6235892c8a3f012410c41958b2a065228ec2d7020a19cc8b242eb80920baa0f1d25703c649c2288c3cf24a9143e1e58ad689f70cf41ae868e89e300948e844e385ae1a1408244dfa4b62f0492f44dba25a44dc89c8bc1226504ce09986a28933080436a444f8932113a24bc515092e4d12264c72d17d5130e00690188983042c8e144bd8fd6) (ReplayFast.packedGroup 6 0x64212bc05123a1093e028802519350146015808700a108363a080e483cf002489541dd896e162c4078427109107462ca83108327007489540d5803a49b2028c00f0056014406a82c32156062412b40d580a20b040c480d504ae42aa06ac02b094249fc938898b24f901460288315058201440c4802b01aa064c0ccd0a921660bfc0ed88f32169064e161871881ab0b0406a8050830324ac4d18198822f0a3408b829881ab062401580d505861d2c93c82e125310356339802b01ca22f439f80d50136071418e813482fb2dac896413584fa49e206bc53106a60c8206acad500ea06ec357840d03a21c2c94c4075a4f249cc483927680a30b0401581350cee1cec02880d700ea00ac00c90af215241c423b825f178a138c06a90b480eb014403a802b0e760b6413a810d07ce14140ee867701ae060203ac67700561cec06b82d900320f9c03a84e301aa18bc0be819311f101d6022820d00ea14c489640d7a7fe143a028c1e70056035c00c90710a6201444d690ac83cf00ac02882d90e760f9c0f3850503ba043413a818184ee0064157828d119e24a40cb81c30e0a19fc12789e1080e1e3c1f78483226501463548050826b0b040c4813521664a440c09278826b00ac09a8623215e42a417f8bc1094242d209ac52f00560cac250850f02690cae29781350a5e00ac287835300ea14d4022827715e2138a17fc605215904d64e182fe80eb04d41a980750bb10b0600782c105e3007485342c1803a499417882c1062b00ac181c73b01c90b0600e82c10032062418142099a5e08241df846c860749bc936926307e644aa179cbcb24de49b4931926724d6011c32889cd07a106760ce88c084af095c1fd42f183120074160926524de49a42639262858300ac16082c38e7e0392160c189003a10a493142ab803a499a019c57907520c52015c033239e00cc015908e837b14dc38e8cfc82af11e425e405388f2055a018d1f123ea47cc8fb910d13262eb4445402b855600cc01283e70056014c018846b15c2104c35983e50a16204462b81ad8e421072018c1ad00a600ac1558033032206f40c891d3008e0b0c4998573006106f646e84c2835b00ac1558033004a0f9c35d81ad08b6171449184430c221b920d6c02b0b6e00ac1558033004a1aec1f3851505be1bd428a83b30dca17c42d5834e80a700ac15580330a720092015c03323aa006401981ad037a0b0402982ab05e2441c23c8191000214c40158d4f0a3a161c09d838d133d0bc601991d2837b06b416082ab0066009422d86bb0b8a248c2218a2f0936179422085c0835b06b401991d4835b006415582c1037a00cc012846b063e0f9471884fd23ee444c23c87ba80a706b40298189055600cc8f88aed05e1014e0d682ab0066062400c91d3008e11e41649115008e14c40298bad0e0506b6160803305560bcc18191f108f2011c01286b90596159498d91fb17f247fc0d68019221d0c0e1558033004a1ae431042f3855600cc01282c1037a0bcc570831f080e23ec8fb42f38a5e0d4c8e941bd855600cc01286b908b617141798923088618f42378587027200649c383df06e616040de8d1b22250b06160803314090b0601982c106060cac80d82ab08f2011c20f8033004a0f9c13d8565041647ec191c2431c4e185c191432b855611e4023841f006600941f382cb263625041649021241609ec2b292030416090c37c832389de12aa160c03323a600cc611803323aa0aac019802503ef0b049b581f686070aac0198303064647520fbc69f03ed0c8e012852b23ba1cdc00c8867220e1e748eb43038066308a17fc28d125249d493c846724e10bf681886ad206d0bce35e83d30886111424d835a8567435435690ea84c314c4297914c84af011c938423f837e4952112cb6f24a9085e4f39082842b49e471b927683ef11641f284fd0aa900ce007803283e711ac5708529027615b46cb8068813711ac40883e4806700cc04d90a4822f24a436f8198813700cc155809b03e6011c23c81171b82111c1e782cc822f07cc04d811705561de467f41f3822e00cc04d85b724a907c638f86b311b61b4c6758cc306de1a3a0c5c41f0a22011c930902d0b2a026432041578a621eca04dc03324ae026c01982ab08f2011c4248d48813700cc0c49254806f11dc2474033806612a41558037013642ac2ac8638813700dc0c490a8806f00cc254803680eb10349704037855600cc08b80ff00ea107c48080370566011c165931b12820d5420f86a90d5e143c2819298806f0f9c01b8047058624cc23c87cf01363d5c2b2927d0cda055c21a88750b9a062c2a9927e8317011c165931b17d623ec2fa840b0812167a0abc6a91349026e0238355008e288c165931b1282154c3548bcf252101d615580330c9649c404d835500ea49cc361874b24f1026e155809b0c9600cc938815724f61aa40c5803f11c207c44a1927083171d141fb82cb0316268498d9273033207c62819278833314bc687852d19c9055e93a8ad702ad044e01f903080eb0a34494887d00e9026e1558033022e026c089927106aa0a34494887d00ea49cc0ab8b5724e9055e241825702ad01d60e8840d007201d41f7411380660aac08b855310be1af42dd8dc90bb60f9c258863b0c7a0eea04dc1130d52066404d866d1349026e01f90310d521cc49eb809a8333))) (q (ReplayFast.packedGroup 6 0x6fc13a43538026044a197c2c900260cba1a7c19524c10cbe089819505d306fc85a4157a51a055c85642d5837e4292164d26f205e49949318227808606520f9c02f08b21a7c0c5c65b07ca0ba41d4841c82ef0e5c38c4081866609ba030c02f02be192c1648061010202be3b686a90a1e0714680871f001a1d0c3ba823b106a11bc7138177044e044a040c061067e0b24325815f005e1db41a58081002602ba0bdc00d091e0fac23b918082034954816832f22ed02be0d28233015e08b408090ab24e240cc93f8479013205ec56141018202062c0f9827ba062091485441f382ae16547f88037215d062e852925513f630d40c54101a4c242d4122903c81031db435986671c461c7c1d087430eea111c11d883508de389c105822716ce044c4988431206209ec8544061867e192c0af876d06960a5c0f981a30202080c1008ccf05aa03e41378185071602040308e27002608cc071861c867f118c27042c98c96057c017876d24de40bc93292630086003400990a712ea0b24934846f0d661c7c11d877483e7057c14b81f3034609bc16a8200805f148c9cf816f186624b415187510d9e00ba05bc123025602f405b833f01d90ca63318661044e20dc3864311801a14aa0a4c149036f116449681b68293006c0a4876d06220d4c00b834e85d70bac194917a869f0d3c28888e10226023c0be434f82260d3c089831c86a70c443e280dd052e06840e1835315aa2b9409a81bb177e05f21a9c1a5052e06840788313018613f40e180dd06a644bc426928286a712fc19dd12d109a49e2188c76d0622005c81e92612272044c0474311802e0a5c0d081c3034607f406e876d0696069418886a90a1e1c6433880f10f6e0edc18980c30a36124443785a10c261014203823920790c460d081c32272213494c41498036005c20a8699194e05bc28d852106a605243b6846302720d5c188912f2156495c819927f056a003435f431182260c4419d411388a2044c8544311862244b48549031056a0d0600683408677429492a833b0621052665386990a42146c20a816f002e1db4231813906ae4a1428790b524f640f4023814886af19ac185871f092220cc6994353882a05bc65380dd052e0aec36681a2869f0d8c819434786c6402a197c00d07d50c760ca8355001a40c213fd25b214a09fc92c41878696090c71384a709de178c0c342518c96082412791d503220942104c013004507c61a5809b0caa0dec20c841b03e208240c28221094e090a18cd12904be494a18ac1a1065e03c217fc043011d0be60218310859f010c33e425f850e097c14c41f3852e0ccc0f942a9931e09ba13ac0132155097e9b5931b00c90946143829926364dac8e88065220d093e00b80228497495c92f925d085e494a0edd39f1866076c1288770848b00fc0068244821f043c8174157808e055a123c0090a2d078e00481e2842f033c10b4239801a153210ec22f2421084e015824a83e7057c035405b831e016a067c045019d028e02480a283b70a8c315415f83c23382028c015005500be2c0815e804f090c11d878d014e0502011d08f05fe01440ed91d1005e009c325831d125a111c8ec821303e611fc259821d12624dd498680850046083a0f9c16f082a07ca10ec64b125a111c18e8989096507ce8f9887111b214a418a402f804e21542a7802f23a502d62ca800b129e24e405a8432805f153c013821d03e6456c0c8802f125907ce0f98a04843b153c0c8831d06a907ce00d803a804f076c01391d082972b84235813b00d208e45794115867222642a08c42804f091c01386ad23b2009c08a8671029604b4325825f2026475c8e7865723ba0c9498687728297009c08a86710c96097c8ed91cf0cae2b8418591dd080e1d7c8eb4027804e09d20a4c00d043904b620a831f06f5009e08a864b004e0b442cb8149008e04b418c40278276006c01381f282930454325824f02920b4415486db051a0abc14c801b113e4dbc9c686df23ba052c88342a98cae04520a4c115003605240f9424f882a2b820a4c2a9113104568ef82cf022a011c02c812d88fe476208ac2cf05f2093c3388347008e01642378595051a22cc25f84fd003611f4096813b22b604540a49106869711a429083e4868f0be413ac04704e90c4635783f4859f474c127854f07d20b3c14c936b0607116c1f0937b07f213f466c8d44859f153c1f48302836f153c03f8459059e329c0db8033078217a2181cc2304e9093e8e881db849e47540ed831106060d1c23c87ad23b90d1e01281db06220c0c35c850286572fcc0814311a3a6121c0edc311049e00ac260802b237a0c44325832b048e00941a391db239e47740ed852f1282475c49387ab26d61b7c3be89ab086d0d1e190831086570c4412384790642476c1a391dc86430c7c0124311849e47540c48310863b011c8e94315a032130c2b7417785961c7c3378177080e2d9c3cb820b0f02389a188d1d3060711e4023805923bd0bfe12791d485c318340bf42d982721a740c2424f8a8e06ac12740b18e3e02c2160c40d0ebd093e01e819111ba474a028d1bd0057014400e84f100560b04181824e8583014400484f1041a00aa13ec1a70a6e0fc212bc6af11a9093e028908f00a24754127805123b9093e00e824f00a200ac161818904ae064427691d284eb28141aa425f90a2) (q (ReplayFast.packedGroup 6 0x944572831480eb009c002825100ea026c06b8ad5037614440e28281039622b400881ed06a605f206bc027000a0944164825f016a03441a9814c81a313140089031032a40f205ad255205a010c1a7409b80ea009c0028251002e006c08989b915aa06ec28888ad02f901d63598027000a0d2c0d28ae1053611ac04d851b18ae1c8409c841d0e461acc3e384910e8620cc2a580b4804f192c0028251034a035c291816f0d8614a434c8407004e01d4287927f24e240cc932847700861baa03ac07501a2043408c83530506136c15b8ce50a5e1e2208cc1c9001e1fb45f2929108ee49e2086d02f24c6003c13c40d1a4a6495426f9260804f148c294833f06960b64711871f004e061c19484a7044205fc30d860d06c21bd41ca80d10205035e0028251034a035c287834d021a045e81981e324e2004402184c524c904361288005034a035c287834d03e60f9c08c829104be231c18e82a906a6010c89640d7867e0d2c16c8e23004e1d0c253883302fd02d63378715132208a434b87a0814f04ec4ff80ee81371acc570829b08d614a428d8c570e4203ba03ac511026a09d45e54027867e0d2c16c86b31c461c7c013852900ea185c713878d0426040c3a98dcf0da501d638f86b30476090c05382130655009e38f8e230d66026c3a186f90f1a373c0a040058c96009c12881a5000a143c14882af118e4e3403a927d24e249fc0e58a1f2156045c8198011032e09dc05a92831a0a0afa05acce7021901d63e28005004e09440d28075039602d408d850f0026005c06b825f09b5046e28782f4823349ec81e929324de004402183aa816b072c287829926d60abc9c6807d015f044c05781952526287c85a40afa4ea083c854407d8536052c27e8257073101d6287828f12660a349469273250e165442b90ad022e40d4021837e800b009c3e282510caa001456a8ae5037604d40e58bbf02fa006c2178bca800b1954013825100ea4a1493e92712506072c002938d1a0a44bc00d8013023501d632a86b3004e1f14128811900ea01f40e58291055e231c4ae938d002e02bc05a8b3703de066422384cd00260cea05ad039207640bc23d89f8815f004c057407da51a40d4113927280eb09443e280270caa0464359811300fa072c1488299118e25749b5817102ee004459b81ef016a0664223865100ea498a0ccca0f07c102d600d80b5067505de818903b1fe213b44df858f05e505c6157938d039649ec85a80af05d2006c179407da51a40d4939928b215a004400284ed00fa0df208cc6b315c20a6c235840709fa315c38b81190396170c3454119a51a0af493941178536146c2358ae10f8a03bc321863f09b2135c0348c57027602f43318273045605c2077c0170839009e325833f06960b6431e87c504a2069408b86a90a1e2b94333871f013619541ab81f1065e16fc0e2819d026a2f2c38c8027080e00440c0807d0c3221fc0be80ef01d9045e3e2834d03a2045c08c927124fe40cc23b8043050e0b3498d8176823309440e881170f8a0d3408c903100220a3412f912d06a615a208cc19908ee0a1c147931b12660fbc20383e307c213f422384bf0232289a0ccd037002206fc25b90af002644ca08bc3e70f8a19540f8811b0332045c0df927883a31f1412881d103e64994938927f002e159c85541f3869a094417c81f324c640c400b801102260d520f9c28f12660d34128835b002e07ca1adc11306b616543288857088e329c853435b8ace42d217cd27524d240dc17c929283a31f141a6833f06960b6431e81a506ae07c4937926524c6009c08981d0869b2b8414d809b080e105427e834d06b649c493f8477081d0d6e14d84fd15c2101c04d88b906b622e4143931b07de11dc241912d002642a21add2752266004c0df90ae869b49bc93282bd24c5009e38f86b3004d0cbe32a837a83e3004c0f84315a4fa495c4d89280855340b4154903882af499c939815704be1822183d26110b64a5a05fc1c9137202fc22a42bf802644ba11fc23f21490aa6140882a84eb07243f642578972278c93d411ba4ca49c40df90aa817f4a241409258815f44e4682929880c700dc030802f01ba0a5c0d081c301ae018c897927d250221b49414063805e018401b80dd052e06840e180d700c62b540dd817d026a14c42ea4063805e018401b80dd052e06840e180d70eda0694251820b052e06840d180dd062a03c40318307062609bc05f80c3023613f428d801f012a11bc05787bb09b5035e895926b24ce49945df926c815f190c253876a806f0d2c19f82d9069a057c030876d03e600dc942912f24e240cc021800d0366495c06e82971ada4a0c0d181c310d214dc15f84c9040211bc11d927e806f1db403081f306960cfc16c815f005e00dc354850f02fa07140578e230e3e003406e877501ae0ca438c40378eda01840f9803704be44b201bc02f0eda01840f9834b067e0b640af827505520cbc2ca8257200600dc899432fa27225cc94942a98eda1acc3338e230e3e0e843a187750652111c37c823b0226082c2378577086109d61a5815f0eda0a5c6b681a3275e070c1018201028a0ccc15441f3a4de40bc93292631796089a0bbc9cd07dd01863b6806103e609d45e581bb038a004c0bb4237881a286c167846f046d09d63b6806103e60d4c13a927b063a49c213ac2c9065e) (ReplayFast.packedGroup 6 0x42fa060d259091a496a057c003006a008c05780b5000600d4011807d023602be001831f00fa035c001807d063e02bc06780c1206a15240068a1281af42b484190af070a3fc2060c48d072e40da057c003006a008c06080af021a0c7c06b82db00fa0bbc0d281db023e04bc85d90c1085e430a097c12f2086073c0068005881a0012097c12f128214bc493936b135610bc8c8412f872e412a08fd2b1256a0844295411984964962086c003006a008c177822481af01f4001803500460bbc08640af80fa03040018035004606940ed80d705b61ab408c812f063e02bc08f90e121b60b0486f411f8dd23ffc873811f21e104be35682db21121a5415990dd1ff6047e0e7848b001a19f42068a1b023b17f429383b1142e25e428083af1419046606080d7000600d4011807d02320c7c08dc11b0dd249f41cb9032823740ec1cb928a82330b6c356847901db4a1c50d82fc81af000c03e80c1006a008c076862321a20c7c06b40c18232000c01a802301820bbc16a4119800600d401180c1022f0bbc92a410da54e41041cb90b88183000c01a80230182000c18f810d21563fc484190a90b2e05ea086c07d037e03b693983972061035e37490d681a34a948208311255902be84586e9210d01f604d807d0832101c0c48003006a008c0af82ef015e2d5c41180d124be429492b902d22ee0604006842281a3000c01a8023016a02fc2fc892b271a0d2c08182d90386163401b40af81360624001803500460bbc0578225017e03165aa86ad0dd24a42057c09b0312000c01a802305de02bc060c0b5037e02fe93886e924f102d685586e92165026e449800280fb062400180350046057c17783e307c213f435a846300ae2fe409c81c303be0dec04d8277054202ec0cd81831062029c0d283e7003e05ac11680b506364f7403e852501d902d60b5839d054e2cfa04dc003006a008c35a8bf906f60bbc0c4809b014f0894057409b80061ad401a802307c2068c1f18bf903de0dec22384fd0312026c311805d05f9026e04d80a70c6a42ac02e9032815f040492b40a7a106402c122917c813709ec938407d834a098c47888f7261a4dbc0d484e5092901e6100894a800701f43b6800280eb37040d185072689000e001807d0a2a0f8c2038dc109a2111c097896d001201d40578079083a026c2ba80c3037209dc0098587014e0024933925324da1d7c12340a7814e02d414382f7082e4c6c11880fd200502d62888135112a2daa053d27324f2050c8964079800601f46e0851507c625b4268807505160f3433084a900f2029c1a580c4814f14541f18dc109a204bc009813f05b2059c2d78361025613d41c582e7012901d603e80030a2a00241f18dc109a201d420e80fb034a04bc4b6809b018615d40dc86450dea030408f82a1023a007c05b82e5015e18f41e6896b10b219841c8886f0a1e0a9c2c38447014e143c0d28287261a4c1c0fa927480eb01f400181a502be14541f18dc109a204bc4b684a9087e00241a5807505b220e411680b5017e16bc27a8543003d02fe1a186f5279e03840b5839c816b1dd4100869b033d02be28a82df0b6e1bd405a809b08e24f3a03ec003010e000c28a829b000602bc05f8515001203440c883cd0696370423183e30e72111c03e841d0aea06e42c38287261a0bec25d82f680fb01f416c40d1800602bc05f8515001203441e68dc108c60f8c39c856b018609dc00780d70eae0a4206bc51110f604d2068c003015e31dc14584190696061403ec0c502ce16bc0098361076e01f2062c5150dea02d400993ce817f145416f80130b6e01f41c480b5877e1bd40a2830f018902be00184a90a2a00246e0829b08c60f8c05780b5013610741b3876301822e542ba83bf023a03b205ac0030a2a0a6c6e084590696118c16c8023015e150c0dc85af05d601d428789b8815f000c0048c2a814f114417b409b801215ac63b407d895214541b385f1111101d663b841906960b641e686610a2a0f9421f80090e3e16fc0dc88a705c1018e0e7840d0d490186386871509a612aa01bc2430c2e389a013c33f05b1001604c89210bf1000e3258003000a0524030876d004e143c0318036804f000c002814900c2009c5728037878a495a013c6b3000600140a4803700c21db41a5802700c606ec5e5817d0dd214c415a8135173e2cfc70386cd0d9e01d493d807d0f2220cc3c98de10b7a1f546ed407d8cde180c1ac870c80eb19bc3b681c50d66010c11b4063804e18a48969003044e44e2013c5110169001600181490c96018a001c64b004e001412880750a52026c001892d088e02bc03e850f02de101c1468291055e055c49480a712ba4e340e5868b0fee004c8959133103e0fba057c1c9002e143c157938d015d026e572811680071acc281892d088e05bc203852900fa026c0dd81c5026a072c00882b70fda000c5e580170e31026e294892d088e1acc281807d0e8a026c496844700fa05bc203828d055e055c494938d0fee029c009912b19ca44da053c11301a2429c817817924c5026e00d805b03920854426912c80fb495493084cd205901d6013800504a2026c03a850f05320a44157936b118e4e3403e80d7039202fc15483070022065c05387f70502053493b83530329029e00b827e80fb2b8414d846b00fa13f428d8257014e0e6204dc027000a)))) (q (q (ReplayFast.packedGroup 6 0x14bc4a283ac807f0004008c10f002219cc8de401181ea00fc08781010cce19cc33080110112027c079923a813f0d2c33886670cbe027c22c865b0d3e10741eb83c3075215e435380c6811319bc339864b24810046339866f2436040407a80890ce6004411789b52045004608080f5011219cc2c59023002214aa044c66f0ce62b84235840707ca13f4083921a807f04043388673011248dc01f922b097e13f435780ec807f19cc33881010112043c8e0809f204e11644eb803f002207da044c08908b219c449680b08113043c080866f0cce19cc08b921b0112493c35788d5023502262978119239a003c302858b0111046e927911f117e004c84f41198d5e1d2a079c52f12062e9491f892717e203ca087c10f0c96045e3399210821f19cc057822f0ce603d4080866f021b02bc0a9810b8a56486a080c6730002484a07dc013222d03d63388673241d011e023921081db0a6c0ca8043204d00fe813803f213903ae09d8013092d035e494936f03d103162ca80c4819f433c18f90cc818f1f9c38840038006364c6ac8d37002e2e72019c45900660f946288368818b16648bd40af8eda02bc08640bfa4f21ab494840b188b21a7c058818a814f0024929408d811a333a04dc13b187a267a046cc17275d000e0018d37011a364a047c5b51046040a03fd071008a43ea031cb1520e1000e24f8002806f08040cf40039a6e364c6ca8e1c8003000c01e8003006a00dc0118017006e0004001803523a100de01b800300c601fa01bc037034a000c04d82ef00fe023c32b92570036497492c925f048244a2047c00305de01fc01b81a50136057c34c8ca7082a02bc0968657067e015c15d813903be1b340d182a1017a060c05385b302d2049203fc03700060bbc000925280fb146c631403780fa005c001807d006e018e144829f0d7a01fc22c81390b6210f201bc003011e047c0898003011e00dc0d2809b018a018c15b80bf018e40cc1a090aa818f1dcc0e788d9047a00348018bbf2071031600d807c817f42b41a09034811f01f4001808f0d7a03aa047c07d034a000c04d803705761c5c653812d0d9a0734653844700362cfc15a84eb20fe214c8a9407d80d601f401b80010c9649b4933902f24c6010c3b9800d122901f632580af000201f4931902f008600340d9887880fb00dc000926d24c6429c15b8047167e08141a0902e806f192c00180d7006e000c18f80010cae01f493486ad0c5221e203ec003063e195c85392690d5a043c14640378006000432b92628003000c01a8037004a1ae4000873f018e3404085865523b6477421791d6800300dc0008155000500de035800305de000492b80370c96023c0d2800301360bbc00083e702320d2c00182ef02be030419f82d900fa16cc0b3812b016b0cdc0c682011105023e00182ef0002495c001864b063e0bbc00083e7044a0c64009803680fb08940804001800601f4085808f006e00040098003006a01f41f389430fd21d1a047c003006a0c8403ec00100d70a6c2358205159e35f2018c4650e2500060018035034a0004291816f0136009440986b90a060ab2000c003006a00048ea80370026000c01a8001004a192c060831f006212ec502852b23b90006001803700fa01ac0098001011e02fc81982ff225d023e0008003006e01f40358013063e0f249384001800600dc03e806b00261ba4000828300c740ec04791368003000c35a831f17f202d400080630ab20312031d27300c644b205ac0b5018a18a42ac800d05f90316899898b226102d693a927303a640c2035c5bb0d7a176c42f8dc908ae11bc24e809104ca1dac09c812b080e03ec18d83370dc201aa03ec003006a01f40128037016a030408591db23ba0adc29789f7134225448eb40c186960cfc16c882d094e05fa05ac003006a0c8203ec037002601f48be9033016a44ba03ec037002601f43749185207644dc05ac041011d01f63258003063e0bac35a8bf900fa02d44468b550d5a4a3c356928705fa03b4167800d039e103408e848a816b000c18f82fd0d6a2fe48bd927300060c7c1c2927480fb01f4001831f05d602d48c0821924fd02d603e80030d6a2fe41758477016a40cc50d927c816b0bac10c834680fb45ec00186b517f20c7c8189275070a49ca01bc07d0296069400180350046026c01b82ef214a000c03e8a11034a000c01a8023013600dc05a82ef07ce0464001803500460bbc0d2809b006e2ecc05a83e7018211e492b902d24be02644a0892527b202141058323186903060018035022e008a05ac64b000600d4011831f05de089411f409b8e62033c0604037800600d4011809b016a026c01b8003006a046c011409b806e026c0c48003063e044c8568ff1215242bc23b8a1a81370624001831f006e044c04d8479037e1ab4076409b80060c7c939848d24e900de0018035004601f404d8a11016a031404d8003006a008c0af80bf06960cfc1bd871f05b2101c41180370bf21f040fc40c58136000c01a8023017e03140df40c18a4603d2037c0bd0db201ba03ec003006a008c03e80c1023f0694086c6f70d7211ac1028d591af21b5412c81ea81af0c7c37b40cf8a4605bc61982a31a110306001807d006a008c057c6f708d60f6203ec0af000601f401a802305de0f9c0d281db01820c7c08c40c1a4b203047f99085070a) (q (ReplayFast.packedGroup 6 0x40018005222e112c20f813f063e486c29b81dd001a1d1c8114003814a002c00180390002001401b82970342068c0108203021e2bbc02f8949011a0b4c040403785de00e2007c05f0942040401b400b8072000400582ef016d002e0058039000204bc287820d15c9002e26e80390016019400082ef002a04ba005c0390016003c006802305de0a5c6be81c48017137404980390016386c1d287b500cb014403240938072000400280a3022645ec08a812f11560142005c03900020014896921124ee014400582ef052e024c4d1927b18f614cc40787d90d8e49ca049c2ef01ba04d2032c039000204bc09e813e807300e400e804880730194325917b0072143c5e585110126042c18b81bd026a18b457287e5018a49ea01cc64b0092001406c80f50072054429c927324c6089405f840d112a44b201cc04901b200e43398b310d52192c052808f00ca0014079846b05d6034407e92c1228a4b7c96e811b25b10346068929a81fb192c03282eb009219cc59886a9014a023c36d80f501b2498c0028107080e10341f1914725ca13f459940398c960194002926324e2098401c874705d503d613b8049014a01946be80050342068c0eb820301190366027804880cb192c049926301ea01240328071809e49e2032c0a500920194203840d021249ca032c0f50f9e019407f80fd124e1b7c9c98537014a495444a82b9037a09dc06c877f069235f4303811300e2056a07ac0a500ca03d4024410b814a0124203840d037604260ec805681eb1db40764093800a44b2032c64b00ca1c2402480050a1e2f2c288862d0826014409a80c715aa06ec08d912c80cb192c00280f308d6024c5e58ae5038a0034165800b2636253c032912c8127192c9388049009e192c079846b00a2001435480f509fa024c1f1840700721b6c047810722864a6c963926d209e499c15c8533001a045a083c049009e1f3c0028261020e44ec820800d0805041e00285d9001a071c82f90050236416a01cc0f308d600e207ac049009e192c079846b000a03d493182fd04c2232a07ac0f50092013c32580f308d6014400286a9011e1e7c083840d228e4a9c82d800d0e0503d6024804f0c9603cc2358051000a1aa407a808f0f3e041c13088b911964012083c00522864a6c963926d1326499a07ad263020e02fa079c04907c20f9420384fd01e6013c93180f524e101ce1f083e50af61aa40728673011e01cc20e40f5800a09845cf40f3800a2f2c57288b92259012600080418c96484201cc2fd017e0c44931400580320004325813f009203cc00080390082006c235864b000a0c7c175810b241d0126000803908d2118c02080490032484a079c00d000200e42358019204501264b8853d01e500e61f28039008300043258019025d00e600084fd0c96001401e80410092014416891bd0072484a039c6a909ae132c7164049808200f400084fd003202bc117800522d6484c0399022808300f4024831f0002192c002917b014a006491c80af248240a400680410a56006c91540a58c96000405b40498002012405240b780a24842052c64b00324842024c03d000213f4325800500921bdc4468b5505d60bf4039c597001a24ea024c6ad0c96001402882d1248e471c01cc0490b2e003c49d401181ea067a002c64b000a082400880a503de2dc4464930d10ee003c4668035047a0d4c01c80130e3100e60e481a9001e01cc01c840715c100460028051237a001402880b7025e004409f40b7800a0144097800500a2484405b800500a204fc0028051014a006c0f78109001e483c90a870116e610ac4f94109801e1aa4439920f242602245fc921a816f001405b40a5800a029404fc001013d0296325800500020294028813e814b02940848001001e192c0028051063e484402d921b241e022438492128213192c0028051000204ba074c001241d029650480a50a1e08945a180e9006a04fa074c005049e0462052c0050412001407480a5006a0042052c01b000a03a40098019025e1aa45e5810915ca00fc090866511b61aa44e285ed0e3e1cec39a819d19d60292090cbcb0376209439d8735026a10bc56a4109803204bc0e4800f0e82087c09081bb026a14fc20681090a4a23241bc819715aa09dc48c863080231cfc28c801127fd043654e921081d314448e78035016f014490640058032192c05b8001025e001408681fd04020634074410d800202dc09780050346067c0ef818d054201e4074c1610256048c2d985e5004d02de0868001025e0014057801301e2087484d801b04ee03a401f82fd0cf62fec00686ff241a2274395831b054e02dc0a387a508f24842074ccff1a4203a405e884e821b00040978493242605cc00d8001015e0874086920e827f0b8c908407b80f6118c1a2413d807e2952096c81704060a8409e8370800b000467081c303ae0c340f08d7d0026192c84d812d20464854006801b000a483a096c001247635f40009029003604b4915412f88964842096c40d0471047e00a8216823b063c028411b881a222a082c9cf007e041208cc02517fd045e2898950821f153c058410183aa08044a48817190d023ea048737011d03d64a48201171d023ea0481d90e62040c52e808e81e71cf412a84f681db005408940c783b206840728057020629743aa8822813f01448de40898b16) (ReplayFast.packedGroup 6 0x4ec03480ab0272022c1bb833d1ae1015632285e71451014e4cf835d0135007e28a801e80570d4426a8af2803f26743ad830f0276007c1a88af300aa135409285af0b4a17c40c2401f8092007c10280ea803f26743ad830f0276007c0158019033607ec377839306be19840e0401f809226741b2875b0012007c0718379040a15f2024c12700a6012202ac0db02760d44045806d11120ee447f405382764f1c0298587024a022c0a5405380aa306420f808515e2019c09a832d00a60ccc0c1831301ee0c6c09380010e6a1cec066899d0afe03bc0819213243a486c90b83bd222d019e0298055183204ec46f87c300ce09c2042c05300aa306409d8741191a237c3e180678612060a029c055183204ec1e3805300ce3232029c3c700aa04ec0298013275d014e20f805515e202144ce81270002306433083b90276426c08680950b0e049406d80df0ec2014a04ac13f088e0372042c05504e20f1c60c813b00cf03849d74053a42648749078053222d015620f813b05260a5405480670f86060c02a813e80cf1cfc135813480ab0ee40548095083e04ec033863d01f201540ba81ff1899015631e86450b920152033c0950176019c09d8125027604c2033c4470b0e1e141c385f30c1e18346b88267083e02a404a80bb024e000413b80b104ba04ec07f8a290192004c00d810d00460344498892f26ea231c042806703de2cf2042d09b083e043404b824d0146020c042838302b2029490988c3118a040448289d3005a0b1c9e18dd48153025405d812e812b0a54149813b0eb602543a0850d0f86060c09f838709e616bc09240958eb614843ad841f02960a54149813b0a3600c40c2837702ce04d409283330c16060c0548c4d0492025209fc13b00d2094c57941358276267c6b8860f0b7a19142ef875b0263036c514412f933a33ec071871a824f02c402840eb933a1d6c18780eb0afa504c1ae82ec8197408c065867c81df04ec0a5846b07c200c4077412398aa053a001c0031359048600182188233000c28f4117800606fa08ac0030589044e00186268217000c3124109800626c2083c00307d5040600184ec81fb000c46e40f5800604c2079c0030745037600182f681b3000c14c40d580060a3a068c0030865033e00186f2818b000c12f40bf800626da05bc003055d02c609d8297034230640d1831303f60ccc1c9826e814b12b491840a3814648ac23f92308147120c23c923c812700948e0408f82da04aa01bc00304f900be0158037005e42c2039c00d000900de00c82f10126023c039802b007a1d140198037014642b408d896d2165028e83b9079131641ea049c08f05e200ac0ec801912da015c0d0840704ee00dc83888952165023e1788189215242ac00c8073215e25cc838408d82260012044c169024d01ce01593b700e61acc33980e5005e0044111808d011207640da83e107c6118c28a81390a36193441b87cd0f421c343a186cd052e068a008d3b704020042044c02b003a01cc01780b10042044c1a580e500321acc1da8819011a02242318c3e811b088c01780e50ce606840cf81c104d20b7422f87430d9a3702044c003044600ac9db93cf080e42c433981c303b2107428d885907ca1bd40618715088e0a5c1c7883507361d0c095858701120f4417b90d68113432c83c90bd0a12439a039c03d00e642aa040c003050d01ce00e803d00de01cc015804f0d6a023c85990ad00061812039c003005601bc35a808f05861b6c86490b72196154c06790b10262006483a406fa14e013c85590b300de00ac297807303b212846ac80570342006420382770312044c04088950d2241da040c691217101ce03789f5000600ac2978557008700841f283e308b2101c0398ff921a6010c22440738006069c3d58299050e24a436f896707da1b1c371868680df437487680030e95019601f8c2680bf000c148403980060a3201bc087214900866be8d5915c211ac102806f0535002e0018632800b0d54001c00b00061ab420f8021000a00245e5853924d10016002800b006e4992002c0390042002c0028192807300840058003083e00e402f80210016000c356803724d2154c93540398042002c001841f0072017e00e8bca8073008400580030d5a304c010804f001600e429980d480730084005800300be00e44a384e509d213f421683e5059611ac00688e680bf1aa40108051011e002c155403993360084161804f001600dc9368b0f24a500de00e80218002000c0029117083e002c90780092426112c09f8855243219c432b830b14aa486c90a920d0a66264c15c84fd12a20a6c00b899b20460c9484d400b80420034001841f006e00e4005876d038900e6001841f0dee0bf2005c00b009e1aa401b800b011e0b0c010800d07ce00142a9807308d6400c81c902d206a046c81d403780a2002a010c00b00a2002c01b80210ce6124c354808f0586000c0028553063e00e4894912f011244da01cc003007207743b4925e8073495c93e928102364a0a01bc0210016000c35680050d522de44ee929103ba00f45aa4021800600841e5800b006e000c20f8ae501ca104c31687410e9a04d428880510236031c0dd4037800600145b54021800600145b5800303ba1da401083cb00050086001841f0a22000c20f86550269002e00180010896002c01e92128017))) (q (ReplayFast.packedGroup 6 0x25b49db851524da0f8c9e780c3001a09dc136402d801200c401691d080630474015c02b005f0024074402b804e000428a896d07c6486c203810a804f00ac013912c805b16dc16f851500ea0e2405c86f4804f009c10d91390002445c02885b700fe43ec193802d001a0e24801402d913a09dc03a4027802a009a015c1e70002445c07e801520e1009e000911680471b34099401ba2764a9c95680372535004616b810522e5003e0009210800f041c90840039422000c028800700220004908801b001e016c907400f801e000c02880012419006e000801100060144011801723810046000800300a200443cf92188023006c007800300a228449088007007a0044910924901b223d4600911d002600aa008c00f000601445089211000e004491381012136004c06291188023000c0288a11242200ac00d800f007a000c02886b5000e2844908801101f625cc01380c124a1009e15c80be80371ad4007800300a200f40038a11242200441f380230182024a008c3e7004e486400891bf004647148e5811b01f500461f38027243200449229223249a006c015402780ca19ec4d2401b81e602fc089831b0572161c4e040118022019490c81172136006c012c0c501f5006e084922080230f9c33d89a52432045c84d801101b223d400d80fb180225cc928401ba44a25cc0099118800f000c0288657000e000484d8a112422045c0744007800e195c007800300a2224c000879f2466470490f8109245d001e001805111260c7c01e8a11004a00d490880130022031488b4003807a000450880072422009c00d802d242a045c84d80131316000400185a7063e485a016c0070002006c00f902714220874039402b822e426a00dc00700020d2c00f8a112422003c35a865700fa005c0189023030a00ac00d814702c600b401f8d4308ea1e6a016d09b003e0874021800d013203549ec8083242611fc2109121101e494200dc02b069600c403e8185003e00040038a110cae408c00b800f24221ad40168331005e060c02684990f36111c00d8043a136007c10e800d01aa24cc2599247244a44841ea9250805f00b40008007002e426c1a5803100fa0614091801f204635e40f7801b005e0f84223805c805f0ffc47183fd27fe1fd430e402d806201f4091812a80570d2c018807d030a048c0138007076e0ee419b8831011203c40f587ff017a1ec40cf40278696057c01385b3016a04b403c816902550046922898b248d001e00e802b000e013c06380110a3600bc0d781ad07c100ae00c83e508d2118c1f18007009e031c01581d703aa0634016841d024606143cd882d0d921ffa016c007005607540eb818d07ca039450886b50c7a318c3398015036201843f9808e80570f940cf86cd035e0042003c04f000e1984398802b1a76076419f81fd0342015c20d8123005a0f9436693b7026500b605e8129276e0632015c6f7000e00540078a11009e1cc400c802b005a0034046402f80220cdc021402b8056005408b802e8087118c09c85b3011220c405e87ff0d9e068a01dc015005d00ae00e802a805b417c82d90612082401407a905880572844931804f001e00ac0ec8019034209dc929926d022a44aa015c04f000e49a439886b500be03544b08933002a01bc259844707ca0f8427e857b083a135c368880724d6499c3a7926c800f1bdc0278a110d6a502409b8011076e0ee419b800700f600540378233005602b404080d5022e25fc499926908fe215c2c3880510361d94067884124d6499c3d5926c80571ad4a048011066e01ec06c936b01024c6c09b8a1124ea01c4931927724e214bc5ee846709fa0054021400f8e7e4ffc01586732842003c028402b810e1cfc9ff8af111320ce435a813d00562054016803b0cf6009c2d988050eca04aa01dc6b515e22264016830500fa00c40918335262500c6208846307c100b600092130e7e4ffc19c80770cae22643cc8dcd0b0e03a409e80e72422007c10e80c5005a4482015c2850f321ff200fc04900620d44015803b003e014c60c80671ae212bc0598055076e226a02ac05300620d4409d80670056012401d8d71095e02cc00984fa80a7007c01d803100562bcc1a8804900a617840c2860f1ae2034c25283b900aa226c05940558076012402980310056007c57985e1030a183c6b8806b01a60d7415285230eb5007e2a8801f00a700ec0248052803f007c018803b15e611841d3403b80d201542d98031005601ac024801302720bb401d83310af901a60188af300d6015401585e10b6606142a880490b5a1d2461240558276049402a8067806200ac5798351133a30642a885e7030a059c0b180b3078e222202ac055133e0cdc198803106a201ac024806703060a9412d82b080cf00c41e38c2480ab04ec092803101160d42018c04900620ed402a899f066e026a02ac46b0062015431e863f00d604ec1db804900ce306444d8a2e80cf14a4a09405580aa191432385df0bc204ec5148013145d01560f28031076a015419b8d7102ca052a02ac01f009216f404d40318296004c033836500d6012409d80551ae213ec1bb8031007604e42be4055827601b402a806880db059c09d806d00620612036c06d00d6012403383650b5a146c2be4069811601a2036c167003e01240338365013616f40488d3680cf081c235899d0092) (q (ReplayFast.packedGroup 4 0x4c0068001213600e405780ca801b004c01080050016031401c801900c619f48014007802a0042002c005003a00040884005800e0074000809d008e0014006801f2045001e00e800122d601140039023007204849b78303001d001e000800d013a001a009c003013d004600b800b00020092001c18f00a2000400880131e3e0284001921d01b202049b5931b0036008c908802703d2002a013c0131e3e02840088003243a006c01181b72421008e06c936b097e194402c83010ba617f425a855f123624f46f280048037004400d80130072004400181b701ae002a008c009242601040c7841f0232004200dd211003e08ba009c0092425002e32592630026002493281190015004e817864b0002483c01c8015214e00340ae400b803e45e2004c08712da00f4005801b00a212a401380090016014425481d90cda34ec0d0829d00463702004c013001203f401d40278032002a00dc00b004e029a009c10f0065002e000920d005e00040d5921101fa004c84d40098012002c00d40138026002a013c0190015008600a8020801700ac028806b005a009c005896d006202dc450903b0a6e0ae4014810a80630034005c00b0056047c2db80ec8017002c016c031005a0024035902e80630144015402d806200248e88027005600b4025926317c2) (ReplayFast.packedGroup 1 0x9000a000c8198039000e002c00480050002484c11a842480070024002800323aa00040109212800f0024002800112c5001600380050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40708 : (runProg 6 (evenMask 217) (s40708,get4 s40708 0) p40708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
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
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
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
  have good : Claims4 f s40708 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3155,Z6919,(R u1 Z4 1)⟩,⟨Z1138,Z4147,Z7551,Z1138⟩,⟨(R u67 Z1809 67),Z5100,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u48 Z2408 48),Z5733,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R Z321 u3 3),Z3373,Z7067,(R Z321 u3 3)⟩,⟨Z1316,Z4734,(R (R Z7670 u21 21) u85 85),Z1316⟩,⟨Z1995,Z5250,Z1995,Z1995⟩,⟨Z2646,Z6031,Z2646,Z2646⟩⟩,⟨⟨Z620,Z3569,Z7301,Z620⟩,⟨(R u32 Z1431 32),Z4912,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2142,Z5356,Z2142,Z2142⟩,⟨Z2827,Z6320,Z2827,Z2827⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3821,(R (R Z7430 u21 21) u85 85),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1579 32),Z4999,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2285 112),Z5551,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3026,Z6501,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3234,Z6958,(R u4 Z152 4)⟩,⟨Z1184,Z4301,Z7581,Z1184⟩,⟨Z1873,Z5144,Z1873,Z1873⟩,⟨(R u48 Z2457 48),Z5776,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R u4 Z365 4),Z3430,Z7105,(R u4 Z365 4)⟩,⟨(R u74 Z1350 74),Z4769,Z7702,(R u74 Z1350 74)⟩,⟨Z2020,Z5268,Z2020,Z2020⟩,⟨(R Z2676 u114 114),Z6086,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z660,Z3642,Z7328,Z660⟩,⟨Z1478,Z4933,Z1478,Z1478⟩,⟨(R u98 (R u74 Z2180 74) 98),Z5374,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨(R u118 Z2869 118),(R (R Z6404 u21 21) u85 85),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z3856,Z7460,(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1628 32),Z5021,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2326,Z5584,Z2326,Z2326⟩,⟨Z3048,Z6586,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3264,Z6984,(R u1 Z199 1)⟩,⟨(R u32 Z1215 32),Z4489,Z7610,(R u32 Z1215 32)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5185,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u112 Z2475 112),Z5825,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3462,Z7125,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1381,Z4817,Z7769,Z1381⟩,⟨(R u48 Z2045 48),Z5293,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2764 118),Z6142,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R u74 Z714 74),Z3677,Z7352,(R u74 Z714 74)⟩,⟨(R Z1516 u85 85),Z4949,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2227,Z5405,Z2227,Z2227⟩,⟨(R u113 Z2939 113),(R (R Z6452 u21 21) u85 85),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z984 u81 81),Z3875,Z7492,(R Z984 u81 81)⟩,⟨(R u96 Z1649 96),Z5053,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2344,Z5653,Z2344,Z2344⟩,⟨Z3087,Z6628,Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z288,Z3325,Z7014,Z288⟩,⟨(R (R Z1278 u9 9) u57 57),Z4645,(R (R Z7642 u21 21) u85 85),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u118 Z1960 118),Z5207,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2512 113),Z5864,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u67 Z546 67),Z3528,Z7156,(R u67 Z546 67)⟩,⟨Z1406,Z4875,Z7804,Z1406⟩,⟨(R Z2104 u57 57),Z5330,(R Z2104 u57 57),(R Z2104 u57 57)⟩,⟨Z2791,Z6258,Z2791,Z2791⟩⟩,⟨⟨Z762,Z3761,Z7404,Z762⟩,⟨(R u96 Z1548 96),Z4974,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2247 48),Z5522,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z2988,(R (R Z6472 u21 21) u85 85),Z2988,Z2988⟩⟩,⟨⟨Z1030,Z4001,Z7514,Z1030⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5070,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2376 112),Z5696,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3130 u57 57),Z6694,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3179 u54 54),Z6933,(R u1 Z14 1)⟩,⟨(R Z1142 u85 85),Z4205,Z7565,(R Z1142 u85 85)⟩,⟨(R u4 Z1825 4),Z5110,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u112 Z2428 112),Z5745,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R Z326 u3 3),Z3384,Z7078,(R Z326 u3 3)⟩,⟨Z1329,Z4742,(R (R Z7675 u21 21) u85 85),Z1329⟩,⟨Z2002,Z5255,Z2002,Z2002⟩,⟨(R (R Z2650 u50 50) u51 51),Z6044,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z628,Z3589,Z7309,Z628⟩,⟨(R u96 Z1445 96),Z4921,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2162 u10 10) u34 34),Z5360,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z2833,Z6350,Z2833,Z2833⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3826,Z7435,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1599 96),Z5004,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2301,Z5563,Z2301,Z2301⟩,⟨Z3032,Z6508,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3249,Z6963,(R u4 Z156 4)⟩,⟨(R Z1195 u85 85),Z4375,Z7587,(R Z1195 u85 85)⟩,⟨Z1886,Z5149,Z1886,Z1886⟩,⟨(R u48 Z2462 48),Z5784,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z382,Z3436,(R (R Z7110 u21 21) u85 85),Z382⟩,⟨Z1362,Z4778,Z7708,Z1362⟩,⟨Z2024,Z5272,Z2024,Z2024⟩,⟨Z2681,Z6096,Z2681,Z2681⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3649,(R (R Z7332 u21 21) u85 85),(R (R Z669 u69 69) u73 73)⟩,⟨Z1489,Z4937,Z1489,Z1489⟩,⟨Z2193,Z5379,Z2193,Z2193⟩,⟨(R u118 Z2878 118),Z6420,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z3860,Z7470,(R (R Z959 u3 3) u51 51)⟩,⟨(R u32 Z1634 32),Z5030,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2331,Z5603,Z2331,Z2331⟩,⟨Z3052,Z6596,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u48 (R u32 Z3284 32) 48),Z6989,(R u1 Z212 1)⟩,⟨(R u96 Z1229 96),Z4509,Z7616,(R u96 Z1229 96)⟩,⟨(R (R Z1945 u34 34) u54 54),Z5193,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u112 Z2479 112),Z5833,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z512,Z3489,Z7138,Z512⟩,⟨Z1388,Z4837,Z7774,Z1388⟩,⟨(R u112 Z2058 112),Z5302,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u118 Z2774 118),Z6156,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z735,Z3701,Z7373,Z735⟩,⟨(R u32 Z1520 32),Z4956,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2231,Z5412,Z2231,Z2231⟩,⟨Z2959,(R (R Z6460 u21 21) u85 85),Z2959,Z2959⟩⟩,⟨⟨(R u4 Z992 4),Z3879,Z7498,(R u4 Z992 4)⟩,⟨(R u96 Z1653 96),Z5058,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2348,Z5669,Z2348,Z2348⟩,⟨Z3101,Z6644,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3331,Z7025,(R (R Z295 u66 66) u69 69)⟩,⟨Z1284,Z4683,(R (R Z7656 u21 21) u85 85),Z1284⟩,⟨(R u118 (R u98 Z1967 98) 118),Z5217,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u113 Z2603 113),Z5869,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u67 Z556 67),Z3534,Z7162,(R u67 Z556 67)⟩,⟨Z1410,Z4882,Z7812,Z1410⟩,⟨(R (R Z2109 u9 9) u57 57),Z5337,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2801,Z6272,Z2801,Z2801⟩⟩,⟨⟨Z766,Z3765,Z7410,Z766⟩,⟨(R u96 Z1558 96),Z4979,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2254 48),Z5528,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z2996 u114 114),(R (R Z6480 u21 21) u85 85),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z1039 u68 68),Z4023,Z7521,(R Z1039 u68 68)⟩,⟨Z1770,Z5075,Z1770,Z1770⟩,⟨(R u112 Z2386 112),Z5702,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3135,Z6710,Z3135,Z3135⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3184 u54 54),Z6946,(R u1 Z41 1)⟩,⟨Z1165,Z4229,(R (R Z7570 u21 21) u85 85),Z1165⟩,⟨(R u98 Z1845 98),Z5132,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2432 112),Z5749,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u67 Z344 67),Z3394,Z7084,(R u67 Z344 67)⟩,⟨Z1335,Z4752,(R (R Z7683 u21 21) u85 85),Z1335⟩,⟨Z2009,Z5260,Z2009,Z2009⟩,⟨Z2661,Z6052,Z2661,Z2661⟩⟩,⟨⟨Z638,Z3613,Z7316,Z638⟩,⟨(R u96 Z1452 96),Z4925,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2169 74),Z5366,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2837,(R (R Z6356 u21 21) u85 85),Z2837,Z2837⟩⟩,⟨⟨Z897,Z3830,Z7441,Z897⟩,⟨(R u96 Z1603 96),Z5013,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2310,Z5574,Z2310,Z2310⟩,⟨Z3037,Z6526,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3253,(R (R Z6974 u21 21) u85 85),(R u4 Z160 4)⟩,⟨Z1199,Z4405,Z7601,Z1199⟩,⟨Z1894,Z5160,Z1894,Z1894⟩,⟨(R u48 Z2466 48),Z5788,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z403,Z3446,(R (R Z7115 u21 21) u85 85),Z403⟩,⟨Z1371,Z4787,Z7712,Z1371⟩,⟨Z2028,Z5279,Z2028,Z2028⟩,⟨(R (R Z2705 u21 21) u54 54),(R (R Z6121 u21 21) u85 85),(R (R Z2705 u21 21) u54 54),(R (R Z2705 u21 21) u54 54)⟩⟩,⟨⟨(R Z692 u10 10),Z3663,(R (R Z7337 u21 21) u85 85),(R Z692 u10 10)⟩,⟨Z1502,Z4941,Z1502,Z1502⟩,⟨Z2204,Z5390,Z2204,Z2204⟩,⟨(R u113 Z2924 113),Z6434,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u67 Z968 67),Z3866,Z7476,(R u67 Z968 67)⟩,⟨(R u32 Z1639 32),Z5035,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2335,Z5631,Z2335,Z2335⟩,⟨Z3066,Z6604,Z3066,Z3066⟩⟩⟩,⟨⟨⟨Z262,(R u112 (R u96 Z3310 96) 112),Z7003,Z262⟩,⟨(R u96 Z1238 96),Z4535,Z7628,(R u96 Z1238 96)⟩,⟨(R u98 Z1951 98),Z5197,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u112 Z2483 112),Z5842,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z531,Z3498,Z7145,Z531⟩,⟨Z1396,Z4854,Z7784,Z1396⟩,⟨(R u112 Z2067 112),Z5306,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6164,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z740,Z3708,Z7387,Z740⟩,⟨(R u32 Z1530 32),Z4966,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2236,Z5417,Z2236,Z2236⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6464 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u4 Z1005 4),Z3884,(R (R Z7503 u21 21) u85 85),(R u4 Z1005 4)⟩,⟨(R u96 Z1657 96),Z5062,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2352 48),Z5683,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3108,Z6652,Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z300,Z3339,(R (R Z7056 u21 21) u85 85),Z300⟩,⟨(R (R Z1304 u73 73) u81 81),Z4697,(R (R Z7660 u21 21) u85 85),(R (R Z1304 u73 73) u81 81)⟩,⟨Z1978,Z5227,Z1978,Z1978⟩,⟨(R u113 Z2613 113),Z5879,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u4 Z573 4),Z3555,Z7170,(R u4 Z573 4)⟩,⟨(R u32 Z1414 32),Z4902,Z7817,(R u32 Z1414 32)⟩,⟨Z2121,Z5344,Z2121,Z2121⟩,⟨(R Z2810 u51 51),Z6292,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z773,Z3773,Z7417,Z773⟩,⟨Z1570,Z4991,Z1570,Z1570⟩,⟨(R u48 Z2261 48),Z5534,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3005,(R (R Z6486 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨Z1107,Z4039,Z7539,Z1107⟩,⟨(R (R Z1789 u3 3) u51 51),Z5080,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2390 112),Z5712,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3141,(R (R Z6889 u21 21) u85 85),Z3141,Z3141⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3207,Z6951,(R u67 (R u65 Z128 65) 67)⟩,⟨(R Z1172 u21 21),Z4249,(R (R Z7575 u21 21) u85 85),(R Z1172 u21 21)⟩,⟨(R u98 Z1856 98),Z5139,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u112 Z2436 112),Z5765,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u4 Z354 4),Z3424,Z7094,(R u4 Z354 4)⟩,⟨Z1342,Z4760,(R (R Z7687 u21 21) u85 85),Z1342⟩,⟨Z2016,Z5264,Z2016,Z2016⟩,⟨Z2672,Z6066,Z2672,Z2672⟩⟩,⟨⟨(R Z644 u9 9),Z3617,Z7321,(R Z644 u9 9)⟩,⟨Z1463,Z4929,Z1463,Z1463⟩,⟨(R u98 Z2176 98),Z5370,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z2864 u54 54),Z6400,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R Z908 u50 50),Z3848,Z7455,(R Z908 u50 50)⟩,⟨(R u96 Z1607 96),Z5017,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2314,Z5578,Z2314,Z2314⟩,⟨Z3043,Z6572,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3258,(R (R Z6979 u21 21) u85 85),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u32 Z1206 32),Z4421,Z7605,(R u32 Z1206 32)⟩,⟨Z1905,Z5177,Z1905,Z1905⟩,⟨(R u48 Z2471 48),Z5813,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u74 Z498 74),Z3454,Z7120,(R u74 Z498 74)⟩,⟨Z1376,Z4805,Z7728,Z1376⟩,⟨(R u48 Z2038 48),Z5288,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2718 113),Z6126,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z697 u10 10),Z3670,(R (R Z7342 u21 21) u85 85),(R Z697 u10 10)⟩,⟨Z1511,Z4945,Z1511,Z1511⟩,⟨Z2217,Z5396,Z2217,Z2217⟩,⟨(R u113 Z2933 113),Z6448,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u67 Z972 67),Z3870,Z7485,(R u67 Z972 67)⟩,⟨(R u96 Z1645 96),Z5043,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2340,Z5645,Z2340,Z2340⟩,⟨Z3077,Z6620,Z3077,Z3077⟩⟩⟩,⟨⟨⟨Z268,Z3321,Z7009,Z268⟩,⟨(R u96 Z1245 96),Z4577,(R (R Z7637 u21 21) u85 85),(R u96 Z1245 96)⟩,⟨(R u118 (R u98 Z1956 98) 118),Z5202,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R u49 Z2500 49),Z5857,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3505,Z7151,(R (R Z538 u3 3) u9 9)⟩,⟨Z1401,Z4865,Z7797,Z1401⟩,⟨(R u112 Z2074 112),Z5317,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z6245 u21 21) u85 85),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z747,Z3756,Z7397,Z747⟩,⟨(R u32 Z1534 32),Z4970,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2240,Z5505,Z2240,Z2240⟩,⟨Z2979,(R (R Z6468 u21 21) u85 85),Z2979,Z2979⟩⟩,⟨⟨Z1019,Z3981,(R (R Z7508 u21 21) u85 85),Z1019⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5066,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2362 48),Z5692,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3119,Z6666,Z3119,Z3119⟩⟩⟩,⟨⟨⟨Z309,Z3353,Z7062,Z309⟩,⟨Z1309,Z4723,(R (R Z7665 u21 21) u85 85),Z1309⟩,⟨Z1990,Z5237,Z1990,Z1990⟩,⟨(R u113 Z2617 113),Z5938,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u74 Z595 74),Z3561,Z7294,(R u74 Z595 74)⟩,⟨(R u32 Z1424 32),Z4906,Z7840,(R u32 Z1424 32)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5349,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2819,(R (R Z6304 u21 21) u85 85),Z2819,Z2819⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3799,(R (R Z7425 u21 21) u85 85),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1575 32),Z4995,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2275 112),Z5547,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6491 u21 21) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z1121 u54 54),Z4097,Z7545,(R Z1121 u54 54)⟩,⟨(R u67 Z1798 67),Z5087,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u48 Z2404 48),Z5720,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3150,Z6895,Z3150,Z3150⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3156,(R (R Z6920 u21 21) u85 85),(R u1 Z6 1)⟩,⟨(R u118 Z1139 118),Z4171,Z7556,(R u118 Z1139 118)⟩,⟨(R u67 Z1810 67),Z5104,(R u67 Z1810 67),(R u67 Z1810 67)⟩,⟨(R u48 Z2409 48),Z5737,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R Z322 u3 3),Z3375,(R (R Z7070 u21 21) u85 85),(R Z322 u3 3)⟩,⟨Z1322,Z4735,(R (R Z7671 u21 21) u85 85),Z1322⟩,⟨Z1996,Z5252,Z1996,Z1996⟩,⟨Z2647,Z6040,Z2647,Z2647⟩⟩,⟨⟨Z621,Z3572,Z7305,Z621⟩,⟨(R u32 Z1432 32),Z4913,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2158 u10 10) u34 34),Z5357,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z2829,Z6328,Z2829,Z2829⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3823,(R (R Z7431 u21 21) u85 85),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1580 32),Z5000,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2286 112),Z5558,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3029,Z6502,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3235,(R (R Z6959 u21 21) u85 85),(R u4 Z153 4)⟩,⟨Z1192,Z4309,Z7582,Z1192⟩,⟨Z1879,Z5145,Z1879,Z1879⟩,⟨(R u48 Z2458 48),Z5777,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u4 Z366 4),Z3432,Z7106,(R u4 Z366 4)⟩,⟨(R u74 Z1353 74),Z4773,Z7703,(R u74 Z1353 74)⟩,⟨Z2021,Z5269,Z2021,Z2021⟩,⟨(R Z2677 u114 114),Z6090,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3644,Z7329,(R (R Z665 u69 69) u73 73)⟩,⟨Z1479,Z4934,Z1479,Z1479⟩,⟨(R u98 (R u74 Z2182 74) 98),Z5375,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨(R u118 Z2870 118),Z6408,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z3857,Z7461,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1629 32),Z5023,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2327,Z5585,Z2327,Z2327⟩,⟨Z3049,Z6588,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R u48 (R u32 Z3274 32) 48),Z6985,(R u1 Z201 1)⟩,⟨(R u32 Z1218 32),Z4501,Z7611,(R u32 Z1218 32)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5186,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u112 Z2476 112),Z5827,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3463,Z7126,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1382,Z4818,Z7770,Z1382⟩,⟨(R u48 Z2047 48),Z5297,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 Z2768 118),Z6146,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u74 Z715 74),Z3680,Z7362,(R u74 Z715 74)⟩,⟨(R Z1517 u85 85),Z4950,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2228,Z5407,Z2228,Z2228⟩,⟨Z2942,(R (R Z6457 u21 21) u85 85),Z2942,Z2942⟩⟩,⟨⟨Z989,Z3876,Z7494,Z989⟩,⟨(R u96 Z1650 96),Z5055,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2345,Z5658,Z2345,Z2345⟩,⟨Z3092,Z6632,Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z289,Z3326,Z7015,Z289⟩,⟨(R (R Z1279 u9 9) u57 57),Z4661,(R (R Z7652 u21 21) u85 85),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u118 (R u98 Z1962 98) 118),Z5211,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u113 Z2515 113),Z5865,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u67 Z547 67),Z3530,Z7159,(R u67 Z547 67)⟩,⟨Z1407,Z4877,Z7805,Z1407⟩,⟨(R Z2105 u9 9),Z5332,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2795,Z6262,Z2795,Z2795⟩⟩,⟨⟨Z763,Z3762,Z7405,Z763⟩,⟨(R u96 Z1549 96),Z4976,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2248 48),Z5524,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z2991,(R (R Z6477 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨(R Z1036 u68 68),Z4009,Z7516,(R Z1036 u68 68)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5071,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2377 112),Z5697,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3131 u57 57),Z6696,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),(R Z3180 u54 54),(R (R Z6934 u21 21) u85 85),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1148,Z4211,Z7566,Z1148⟩,⟨(R u4 Z1827 4),Z5116,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u112 Z2429 112),Z5746,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u67 Z331 67),Z3385,Z7080,(R u67 Z331 67)⟩,⟨(R Z1330 u10 10),Z4743,(R (R Z7676 u21 21) u85 85),(R Z1330 u10 10)⟩,⟨Z2004,Z5257,Z2004,Z2004⟩,⟨(R (R Z2651 u50 50) u51 51),Z6046,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z632,Z3591,Z7311,Z632⟩,⟨(R u96 Z1446 96),Z4922,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u98 Z2164 98),Z5362,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2834,(R (R Z6353 u21 21) u85 85),Z2834,Z2834⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3827,Z7437,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1600 96),Z5006,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2304,Z5564,Z2304,Z2304⟩,⟨Z3033,Z6512,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3250,Z6969,(R u4 Z157 4)⟩,⟨(R Z1196 u85 85),Z4389,Z7597,(R Z1196 u85 85)⟩,⟨Z1887,Z5152,Z1887,Z1887⟩,⟨(R u48 Z2463 48),Z5785,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z383,Z3437,(R (R Z7111 u21 21) u85 85),Z383⟩,⟨Z1363,Z4779,Z7709,Z1363⟩,⟨Z2025,Z5274,Z2025,Z2025⟩,⟨(R u49 Z2692 49),Z6098,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3651,(R (R Z7334 u21 21) u85 85),(R (R Z670 u69 69) u73 73)⟩,⟨(R Z1490 u21 21),Z4938,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2200,Z5380,Z2200,Z2200⟩,⟨Z2885,Z6424,Z2885,Z2885⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z3861,Z7471,(R (R Z960 u3 3) u51 51)⟩,⟨(R u32 Z1635 32),Z5031,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2332,Z5616,Z2332,Z2332⟩,⟨Z3054,Z6598,Z3054,Z3054⟩⟩⟩,⟨⟨⟨Z247,(R u112 (R u96 Z3300 96) 112),Z6990,Z247⟩,⟨(R u96 Z1232 96),Z4511,Z7617,(R u96 Z1232 96)⟩,⟨(R Z1946 u34 34),Z5194,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u112 Z2480 112),Z5834,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z518,Z3493,Z7139,Z518⟩,⟨Z1389,Z4839,Z7775,Z1389⟩,⟨(R u112 Z2061 112),Z5303,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u118 Z2775 118),Z6160,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z736,Z3703,Z7374,Z736⟩,⟨(R u32 Z1521 32),Z4957,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2232,Z5413,Z2232,Z2232⟩,⟨Z2962,(R (R Z6461 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z993,Z3880,Z7499,Z993⟩,⟨(R u96 Z1654 96),Z5059,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2349 48),Z5671,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3103,Z6646,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3333,Z7032,(R (R Z296 u66 66) u69 69)⟩,⟨Z1287,Z4685,(R (R Z7657 u21 21) u85 85),Z1287⟩,⟨(R u118 (R u98 Z1969 98) 118),Z5223,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u113 Z2604 113),Z5870,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u67 Z558 67),Z3536,Z7167,(R u67 Z558 67)⟩,⟨Z1411,Z4888,Z7813,Z1411⟩,⟨Z2110,Z5339,Z2110,Z2110⟩,⟨Z2802,Z6284,Z2802,Z2802⟩⟩,⟨⟨Z769,Z3767,(R (R Z7411 u21 21) u85 85),Z769⟩,⟨(R u96 Z1559 96),Z4981,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2255 48),Z5529,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z2997 u114 114),(R (R Z6481 u21 21) u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z1040 u68 68),Z4025,Z7531,(R Z1040 u68 68)⟩,⟨(R Z1786 u51 51),Z5076,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2387 112),Z5704,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3137,Z6712,Z3137,Z3137⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u118 Z3189 118),(R (R Z6947 u21 21) u85 85),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1167,Z4237,(R (R Z7571 u21 21) u85 85),Z1167⟩,⟨(R u98 Z1846 98),Z5133,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2433 112),Z5750,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u67 Z345 67),Z3395,Z7089,(R u67 Z345 67)⟩,⟨(R u74 Z1336 74),Z4754,(R (R Z7684 u21 21) u85 85),(R u74 Z1336 74)⟩,⟨Z2010,Z5261,Z2010,Z2010⟩,⟨Z2662,(R (R Z6053 u21 21) u85 85),Z2662,Z2662⟩⟩,⟨⟨(R Z639 u9 9),Z3614,Z7318,(R Z639 u9 9)⟩,⟨(R u96 Z1456 96),Z4926,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u98 Z2170 98),Z5367,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2838,Z6378,Z2838,Z2838⟩⟩,⟨⟨(R Z905 u50 50),Z3831,Z7443,(R Z905 u50 50)⟩,⟨(R u96 Z1604 96),Z5014,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2311,Z5575,Z2311,Z2311⟩,⟨Z3038,Z6528,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3254,(R (R Z6975 u21 21) u85 85),(R u4 Z161 4)⟩,⟨(R Z1200 u85 85),Z4411,Z7602,(R Z1200 u85 85)⟩,⟨Z1896,Z5164,Z1896,Z1896⟩,⟨(R u48 Z2467 48),Z5795,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z404 u68 68),Z3447,(R (R Z7116 u21 21) u85 85),(R Z404 u68 68)⟩,⟨Z1372,Z4794,Z7714,Z1372⟩,⟨Z2029,Z5280,Z2029,Z2029⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z6122 u21 21) u85 85),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R Z693 u10 10),Z3665,(R (R Z7339 u21 21) u85 85),(R Z693 u10 10)⟩,⟨Z1504,Z4942,Z1504,Z1504⟩,⟨Z2205,Z5391,Z2205,Z2205⟩,⟨(R u113 Z2927 113),Z6436,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z969,Z3867,Z7478,Z969⟩,⟨(R u32 Z1642 32),Z5036,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2337,Z5637,Z2337,Z2337⟩,⟨Z3068,Z6606,Z3068,Z3068⟩⟩⟩,⟨⟨⟨Z263,Z3317,Z7005,Z263⟩,⟨(R u96 Z1241 96),Z4541,(R (R Z7634 u21 21) u85 85),(R u96 Z1241 96)⟩,⟨(R u118 Z1953 118),Z5198,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u112 Z2484 112),Z5846,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3500,Z7146,(R (R Z533 u3 3) u9 9)⟩,⟨Z1397,Z4860,Z7785,Z1397⟩,⟨(R u112 Z2070 112),Z5309,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6236,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z741,Z3710,Z7393,Z741⟩,⟨(R u32 Z1531 32),Z4967,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2237,Z5425,Z2237,Z2237⟩,⟨Z2973,(R (R Z6465 u21 21) u85 85),Z2973,Z2973⟩⟩,⟨⟨Z1011,Z3885,(R (R Z7504 u21 21) u85 85),Z1011⟩,⟨(R u96 Z1658 96),Z5063,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2359 48),Z5684,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3109,Z6658,Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z303,Z3341,Z7057,Z303⟩,⟨(R (R Z1305 u73 73) u81 81),Z4699,(R (R Z7661 u21 21) u85 85),(R (R Z1305 u73 73) u81 81)⟩,⟨Z1984,Z5229,Z1984,Z1984⟩,⟨(R u113 Z2614 113),(R (R Z5907 u21 21) u85 85),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u4 Z574 4),Z3557,Z7171,(R u4 Z574 4)⟩,⟨(R u32 Z1418 32),Z4903,Z7821,(R u32 Z1418 32)⟩,⟨(R Z2130 u97 97),Z5345,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z2813 u51 51),Z6294,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z774,Z3774,Z7419,Z774⟩,⟨Z1572,Z4992,Z1572,Z1572⟩,⟨(R u112 Z2269 112),Z5537,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3006,(R (R Z6488 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨Z1112,Z4043,Z7540,Z1112⟩,⟨(R (R Z1791 u3 3) u51 51),Z5082,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2401,Z5713,Z2401,Z2401⟩,⟨Z3143,Z6890,Z3143,Z3143⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3211,Z6952,(R u67 (R u65 Z129 65) 67)⟩,⟨Z1173,Z4257,(R (R Z7576 u21 21) u85 85),Z1173⟩,⟨(R u98 Z1858 98),Z5140,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u112 Z2437 112),Z5767,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z356,Z3425,(R (R Z7095 u21 21) u85 85),Z356⟩,⟨(R u74 Z1343 74),Z4762,Z7697,(R u74 Z1343 74)⟩,⟨Z2017,Z5265,Z2017,Z2017⟩,⟨Z2673,Z6074,Z2673,Z2673⟩⟩,⟨⟨Z647,Z3618,Z7323,Z647⟩,⟨Z1466,Z4930,Z1466,Z1466⟩,⟨(R u98 (R u74 Z2177 74) 98),Z5371,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨Z2865,(R (R Z6401 u21 21) u85 85),Z2865,Z2865⟩⟩,⟨⟨Z920,Z3852,Z7457,Z920⟩,⟨(R u96 Z1608 96),Z5018,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2315,Z5580,Z2315,Z2315⟩,⟨Z3044,Z6574,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3260,(R (R Z6980 u21 21) u85 85),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u32 Z1209 32),Z4445,Z7606,(R u32 Z1209 32)⟩,⟨Z1911,Z5182,Z1911,Z1911⟩,⟨(R u112 Z2472 112),Z5815,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u74 Z501 74),Z3455,Z7121,(R u74 Z501 74)⟩,⟨Z1377,Z4807,Z7729,Z1377⟩,⟨(R u48 Z2039 48),Z5289,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2719 113),Z6134,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u74 Z702 74),Z3671,Z7345,(R u74 Z702 74)⟩,⟨(R Z1513 u85 85),Z4946,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2218,Z5397,Z2218,Z2218⟩,⟨(R u113 Z2934 113),(R (R Z6449 u21 21) u85 85),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u67 Z979 67),Z3872,Z7487,(R u67 Z979 67)⟩,⟨(R u96 Z1646 96),Z5044,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2341,Z5646,Z2341,Z2341⟩,⟨Z3078,Z6622,Z3078,Z3078⟩⟩⟩,⟨⟨⟨Z269,Z3322,Z7010,Z269⟩,⟨(R u96 Z1247 96),Z4609,(R (R Z7639 u21 21) u85 85),(R u96 Z1247 96)⟩,⟨(R u98 Z1957 98),Z5203,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u49 Z2501 49),Z5859,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨(R u67 Z543 67),Z3506,Z7152,(R u67 Z543 67)⟩,⟨Z1402,Z4867,Z7799,Z1402⟩,⟨(R u112 Z2076 112),Z5319,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2787,(R (R Z6246 u21 21) u85 85),Z2787,Z2787⟩⟩,⟨⟨Z748,Z3758,(R (R Z7399 u21 21) u85 85),Z748⟩,⟨(R u32 Z1535 32),Z4971,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2241,Z5507,Z2241,Z2241⟩,⟨Z2982,(R (R Z6469 u21 21) u85 85),Z2982,Z2982⟩⟩,⟨⟨Z1022,Z3983,(R (R Z7509 u21 21) u85 85),Z1022⟩,⟨(R u98 Z1749 98),Z5067,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2363 48),Z5693,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3120,Z6668,Z3120,Z3120⟩⟩⟩,⟨⟨⟨Z310,Z3355,Z7064,Z310⟩,⟨Z1311,Z4725,(R (R Z7666 u21 21) u85 85),Z1311⟩,⟨Z1991,Z5242,Z1991,Z1991⟩,⟨Z2626,Z5943,Z2626,Z2626⟩⟩,⟨⟨(R u74 Z607 74),Z3563,(R (R Z7295 u21 21) u85 85),(R u74 Z607 74)⟩,⟨(R u32 Z1425 32),Z4907,Z7841,(R u32 Z1425 32)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5351,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2821,Z6305,Z2821,Z2821⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3800,(R (R Z7426 u21 21) u85 85),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1576 32),Z4996,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2279 112),Z5548,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6492 u21 21) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z1133,Z4105,Z7546,Z1133⟩,⟨Z1799,Z5091,Z1799,Z1799⟩,⟨(R u48 Z2405 48),Z5724,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3152,Z6897,Z3152,Z3152⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3157,Z6924,(R u1 Z7 1)⟩,⟨(R u118 Z1140 118),Z4177,Z7562,(R u118 Z1140 118)⟩,⟨(R Z1812 u97 97),Z5107,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2410 48),Z5743,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R Z323 u3 3),Z3378,Z7071,(R Z323 u3 3)⟩,⟨Z1325,Z4736,(R (R Z7672 u21 21) u85 85),Z1325⟩,⟨Z1997,Z5253,Z1997,Z1997⟩,⟨Z2648,Z6042,Z2648,Z2648⟩⟩,⟨⟨Z622,Z3575,Z7306,Z622⟩,⟨(R u96 Z1440 96),Z4915,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2159 u10 10),Z5358,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2830,Z6340,Z2830,Z2830⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3824,(R (R Z7432 u21 21) u85 85),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1581 32),Z5001,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2287 112),Z5560,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3030,Z6503,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3236,Z6960,(R u4 Z154 4)⟩,⟨Z1193,Z4345,Z7584,Z1193⟩,⟨Z1881,Z5146,Z1881,Z1881⟩,⟨(R u48 Z2460 48),Z5778,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R u4 Z372 4),Z3433,(R (R Z7107 u21 21) u85 85),(R u4 Z372 4)⟩,⟨Z1355,Z4774,Z7705,Z1355⟩,⟨Z2022,Z5270,Z2022,Z2022⟩,⟨(R Z2678 u114 114),Z6092,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3645,Z7330,(R (R Z666 u69 69) u73 73)⟩,⟨Z1482,Z4935,Z1482,Z1482⟩,⟨Z2189,Z5376,Z2189,Z2189⟩,⟨Z2872,Z6414,Z2872,Z2872⟩⟩,⟨⟨Z936,Z3858,Z7465,Z936⟩,⟨(R u32 Z1630 32),Z5028,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2328,Z5586,Z2328,Z2328⟩,⟨Z3050,Z6592,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u48 (R u32 Z3280 32) 48),Z6986,(R u1 Z205 1)⟩,⟨(R u32 Z1219 32),Z4503,Z7612,(R u32 Z1219 32)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5189,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u112 Z2477 112),Z5831,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3465,Z7127,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1383,Z4820,Z7772,Z1383⟩,⟨(R u48 Z2048 48),Z5298,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u118 Z2769 118),Z6148,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z721,Z3684,Z7370,Z721⟩,⟨(R Z1518 u85 85),Z4951,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2229,Z5410,Z2229,Z2229⟩,⟨Z2946,(R (R Z6458 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z990,Z3877,Z7495,Z990⟩,⟨(R u96 Z1651 96),Z5056,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2346,Z5661,Z2346,Z2346⟩,⟨Z3099,Z6638,Z3099,Z3099⟩⟩⟩,⟨⟨⟨Z293,Z3327,Z7019,Z293⟩,⟨(R (R Z1280 u9 9) u57 57),Z4663,(R (R Z7653 u21 21) u85 85),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u98 Z1963 98),Z5212,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z5866,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩⟩,⟨⟨Z548,Z3531,Z7160,Z548⟩,⟨Z1408,Z4880,Z7806,Z1408⟩,⟨(R (R Z2107 u9 9) u57 57),Z5334,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2796,Z6264,Z2796,Z2796⟩⟩,⟨⟨Z764,Z3763,Z7407,Z764⟩,⟨(R u96 Z1556 96),Z4977,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2249 48),Z5525,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z2993 u114 114),(R (R Z6478 u21 21) u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z1037,Z4011,Z7518,Z1037⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5072,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2378 112),Z5700,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3132,Z6704,Z3132,Z3132⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3181,Z6935,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1154,Z4213,(R (R Z7567 u21 21) u85 85),Z1154⟩,⟨(R u4 Z1828 4),Z5122,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u112 Z2430 112),Z5747,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u67 Z333 67),Z3386,Z7081,(R u67 Z333 67)⟩,⟨(R Z1331 u10 10),Z4745,(R (R Z7677 u21 21) u85 85),(R Z1331 u10 10)⟩,⟨Z2006,Z5258,Z2006,Z2006⟩,⟨(R (R Z2652 u50 50) u51 51),Z6048,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z633,Z3594,Z7312,Z633⟩,⟨(R u96 Z1450 96),Z4923,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2166 74),Z5363,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2835,(R (R Z6354 u21 21) u85 85),Z2835,Z2835⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3828,Z7438,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1601 96),Z5007,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2307,Z5565,Z2307,Z2307⟩,⟨Z3034,Z6518,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3251,(R (R Z6971 u21 21) u85 85),(R u4 Z158 4)⟩,⟨(R Z1197 u85 85),Z4397,Z7598,(R Z1197 u85 85)⟩,⟨Z1891,Z5156,Z1891,Z1891⟩,⟨(R u48 Z2464 48),Z5786,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨(R Z400 u68 68),Z3443,(R (R Z7112 u21 21) u85 85),(R Z400 u68 68)⟩,⟨Z1368,Z4784,Z7710,Z1368⟩,⟨Z2026,Z5275,Z2026,Z2026⟩,⟨(R u49 Z2693 49),Z6100,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z671,Z3653,(R (R Z7335 u21 21) u85 85),Z671⟩,⟨Z1498,Z4939,Z1498,Z1498⟩,⟨Z2202,Z5381,Z2202,Z2202⟩,⟨Z2891,Z6426,Z2891,Z2891⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z3863,Z7473,(R (R Z962 u3 3) u51 51)⟩,⟨(R u32 Z1636 32),Z5033,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2333,Z5624,Z2333,Z2333⟩,⟨Z3056,Z6600,Z3056,Z3056⟩⟩⟩,⟨⟨⟨Z249,(R u112 (R u96 Z3306 96) 112),Z6991,Z249⟩,⟨(R u96 Z1235 96),Z4513,Z7621,(R u96 Z1235 96)⟩,⟨(R Z1948 u54 54),Z5195,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u112 Z2481 112),Z5836,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z519,Z3495,Z7141,Z519⟩,⟨Z1390,Z4843,Z7781,Z1390⟩,⟨(R u112 Z2064 112),Z5304,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u118 Z2776 118),Z6162,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z737,Z3704,Z7375,Z737⟩,⟨(R u32 Z1522 32),Z4958,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2233,Z5414,Z2233,Z2233⟩,⟨Z2965,(R (R Z6462 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨Z996,Z3881,Z7500,Z996⟩,⟨(R u96 Z1655 96),Z5060,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2350 48),Z5679,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3104,Z6648,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3335,Z7054,(R (R Z298 u66 66) u69 69)⟩,⟨Z1293,Z4689,(R (R Z7658 u21 21) u85 85),Z1293⟩,⟨(R u118 Z1970 118),Z5224,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u113 Z2605 113),Z5871,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z561 u73 73),Z3540,Z7168,(R Z561 u73 73)⟩,⟨Z1412,Z4893,Z7815,Z1412⟩,⟨Z2112,Z5340,Z2112,Z2112⟩,⟨Z2807,Z6286,Z2807,Z2807⟩⟩,⟨⟨Z771,Z3769,Z7414,Z771⟩,⟨(R u96 Z1560 96),Z4983,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2259 48),Z5530,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z2998 u114 114),(R (R Z6484 u21 21) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z1041 u68 68),Z4033,Z7535,(R Z1041 u68 68)⟩,⟨(R Z1787 u3 3),Z5077,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2388 112),Z5706,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3138,Z6886,Z3138,Z3138⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u118 Z3192 118),Z6948,(R u67 (R u65 Z126 65) 67)⟩,⟨(R Z1169 u21 21),Z4241,(R (R Z7572 u21 21) u85 85),(R Z1169 u21 21)⟩,⟨(R u98 Z1847 98),Z5137,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u112 Z2434 112),Z5751,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R Z350 u69 69),Z3397,Z7091,(R Z350 u69 69)⟩,⟨(R u74 Z1339 74),Z4757,(R (R Z7685 u21 21) u85 85),(R u74 Z1339 74)⟩,⟨Z2014,Z5262,Z2014,Z2014⟩,⟨Z2664,(R (R Z6054 u21 21) u85 85),Z2664,Z2664⟩⟩,⟨⟨(R Z640 u9 9),Z3615,Z7319,(R Z640 u9 9)⟩,⟨(R u96 Z1457 96),Z4927,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u98 (R u74 Z2171 74) 98),Z5368,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨Z2839,Z6390,Z2839,Z2839⟩⟩,⟨⟨(R Z906 u50 50),Z3832,Z7453,(R Z906 u50 50)⟩,⟨(R u96 Z1605 96),Z5015,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2312,Z5576,Z2312,Z2312⟩,⟨Z3041,Z6532,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3255,(R (R Z6976 u21 21) u85 85),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1201,Z4417,Z7603,Z1201⟩,⟨Z1897,Z5167,Z1897,Z1897⟩,⟨(R u48 Z2468 48),Z5801,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R Z405 u68 68),Z3451,(R (R Z7117 u21 21) u85 85),(R Z405 u68 68)⟩,⟨Z1374,Z4796,Z7721,Z1374⟩,⟨(R u48 Z2032 48),Z5286,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z6123 u21 21) u85 85),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R Z694 u10 10),Z3666,(R (R Z7340 u21 21) u85 85),(R Z694 u10 10)⟩,⟨Z1505,Z4943,Z1505,Z1505⟩,⟨Z2208,Z5393,Z2208,Z2208⟩,⟨(R u113 Z2928 113),Z6440,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u67 Z970 67),Z3868,Z7483,(R u67 Z970 67)⟩,⟨(R u96 Z1643 96),Z5041,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2338,Z5642,Z2338,Z2338⟩,⟨Z3074,Z6608,Z3074,Z3074⟩⟩⟩,⟨⟨⟨Z265,Z3319,Z7006,Z265⟩,⟨(R u96 Z1242 96),Z4557,(R (R Z7635 u21 21) u85 85),(R u96 Z1242 96)⟩,⟨Z1954,Z5199,Z1954,Z1954⟩,⟨(R u112 Z2485 112),Z5849,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3501,Z7149,(R (R Z534 u3 3) u9 9)⟩,⟨Z1398,Z4862,Z7791,Z1398⟩,⟨(R u112 Z2071 112),Z5311,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6242,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z742,Z3733,Z7394,Z742⟩,⟨(R u32 Z1532 32),Z4968,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2238,Z5459,Z2238,Z2238⟩,⟨Z2976,(R (R Z6466 u21 21) u85 85),Z2976,Z2976⟩⟩,⟨⟨Z1016,Z3886,(R (R Z7505 u21 21) u85 85),Z1016⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5064,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2360 48),Z5686,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3113,Z6660,Z3113,Z3113⟩⟩⟩,⟨⟨⟨Z304,Z3351,Z7059,Z304⟩,⟨(R (R Z1306 u73 73) u81 81),Z4717,(R (R Z7663 u21 21) u85 85),(R (R Z1306 u73 73) u81 81)⟩,⟨Z1988,Z5230,Z1988,Z1988⟩,⟨(R u113 Z2615 113),Z5918,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z588 u10 10),Z3559,Z7172,(R Z588 u10 10)⟩,⟨(R u32 Z1419 32),Z4904,Z7828,(R u32 Z1419 32)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5346,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2815,Z6296,Z2815,Z2815⟩⟩,⟨⟨Z775,Z3793,Z7421,Z775⟩,⟨(R u32 Z1573 32),Z4993,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2273 112),Z5541,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3009,(R (R Z6489 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨(R Z1116 u21 21),Z4053,Z7543,(R Z1116 u21 21)⟩,⟨Z1796,Z5083,Z1796,Z1796⟩,⟨(R u48 Z2402 48),Z5714,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3144,Z6892,Z3144,Z3144⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3222,Z6956,(R u67 (R u65 Z130 65) 67)⟩,⟨Z1180,Z4289,(R (R Z7577 u21 21) u85 85),Z1180⟩,⟨(R Z1869 u68 68),Z5141,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2453,Z5774,Z2453,Z2453⟩⟩,⟨⟨(R u4 Z359 4),Z3427,Z7098,(R u4 Z359 4)⟩,⟨(R u74 Z1347 74),Z4763,Z7699,(R u74 Z1347 74)⟩,⟨Z2018,Z5266,Z2018,Z2018⟩,⟨Z2674,Z6076,Z2674,Z2674⟩⟩,⟨⟨Z648,Z3619,Z7325,Z648⟩,⟨Z1472,Z4931,Z1472,Z1472⟩,⟨(R u74 Z2178 74),Z5372,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z2866 u54 54),(R (R Z6402 u21 21) u85 85),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z3854,Z7458,(R (R Z930 u66 66) u81 81)⟩,⟨Z1624,Z5019,Z1624,Z1624⟩,⟨Z2316,Z5581,Z2316,Z2316⟩,⟨Z3046,Z6576,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3261,(R (R Z6981 u21 21) u85 85),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u32 Z1210 32),Z4457,Z7608,(R u32 Z1210 32)⟩,⟨(R Z1918 u97 97),Z5183,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u112 Z2473 112),Z5816,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u74 Z504 74),Z3456,Z7122,(R u74 Z504 74)⟩,⟨Z1379,Z4814,Z7731,Z1379⟩,⟨(R u48 Z2041 48),Z5290,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2724 113),Z6138,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u74 Z703 74),Z3672,Z7349,(R u74 Z703 74)⟩,⟨(R Z1514 u85 85),Z4947,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2219,Z5403,Z2219,Z2219⟩,⟨(R u113 Z2936 113),(R (R Z6450 u21 21) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u67 Z981 67),Z3873,(R (R Z7489 u21 21) u85 85),(R u67 Z981 67)⟩,⟨(R u96 Z1647 96),Z5046,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2342,Z5649,Z2342,Z2342⟩,⟨Z3080,Z6624,Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z270,Z3323,Z7012,Z270⟩,⟨Z1254,Z4633,(R (R Z7640 u21 21) u85 85),Z1254⟩,⟨(R u118 Z1958 118),Z5204,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z5861,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z544,Z3512,Z7154,Z544⟩,⟨Z1404,Z4868,Z7800,Z1404⟩,⟨Z2083,Z5327,Z2083,Z2083⟩,⟨Z2789,(R (R Z6248 u21 21) u85 85),Z2789,Z2789⟩⟩,⟨⟨Z749,Z3759,Z7400,Z749⟩,⟨(R u96 Z1546 96),Z4972,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2242,Z5513,Z2242,Z2242⟩,⟨Z2984,(R (R Z6470 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z1024,Z3985,(R (R Z7510 u21 21) u85 85),Z1024⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5068,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2364 48),Z5694,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3121,Z6672,Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z314,Z3357,Z7065,Z314⟩,⟨Z1312,Z4727,(R (R Z7667 u21 21) u85 85),Z1312⟩,⟨Z1992,Z5247,Z1992,Z1992⟩,⟨Z2628,Z6029,Z2628,Z2628⟩⟩,⟨⟨(R Z616 u68 68),Z3564,Z7296,(R Z616 u68 68)⟩,⟨(R u32 Z1426 32),Z4910,Z7850,(R u32 Z1426 32)⟩,⟨Z2136,Z5353,Z2136,Z2136⟩,⟨Z2822,Z6307,Z2822,Z2822⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z3806,(R (R Z7427 u21 21) u85 85),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1577 32),Z4997,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2280 112),Z5549,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6498,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u118 Z1134 118),Z4109,Z7548,(R u118 Z1134 118)⟩,⟨(R u67 Z1800 67),Z5094,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u48 Z2406 48),Z5727,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3153,Z6898,Z3153,Z3153⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3158,Z6932,(R u1 Z13 1)⟩,⟨(R u118 Z1141 118),Z4197,Z7563,(R u118 Z1141 118)⟩,⟨Z1818,Z5109,Z1818,Z1818⟩,⟨(R u48 Z2411 48),Z5744,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R Z325 u3 3),Z3382,Z7075,(R Z325 u3 3)⟩,⟨(R Z1328 u10 10),Z4739,(R (R Z7674 u21 21) u85 85),(R Z1328 u10 10)⟩,⟨Z1999,Z5254,Z1999,Z1999⟩,⟨(R (R Z2649 u50 50) u51 51),Z6043,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z627,Z3577,(R (R Z7308 u21 21) u85 85),Z627⟩,⟨(R u96 Z1444 96),Z4916,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2161 u10 10) u34 34),Z5359,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,⟨Z2831,Z6344,Z2831,Z2831⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3825,(R (R Z7433 u21 21) u85 85),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1582 32),Z5002,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2295,Z5562,Z2295,Z2295⟩,⟨Z3031,Z6504,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3248,Z6962,(R u4 Z155 4)⟩,⟨Z1194,Z4373,Z7586,Z1194⟩,⟨Z1885,Z5147,Z1885,Z1885⟩,⟨(R u48 Z2461 48),Z5780,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z377,Z3434,(R (R Z7109 u21 21) u85 85),Z377⟩,⟨Z1360,Z4775,Z7706,Z1360⟩,⟨Z2023,Z5271,Z2023,Z2023⟩,⟨(R Z2680 u114 114),Z6094,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R Z668 u69 69),Z3647,Z7331,(R Z668 u69 69)⟩,⟨Z1485,Z4936,Z1485,Z1485⟩,⟨Z2191,Z5377,Z2191,Z2191⟩,⟨Z2873,Z6418,Z2873,Z2873⟩⟩,⟨⟨Z941,Z3859,Z7467,Z941⟩,⟨(R u32 Z1632 32),Z5029,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2329,Z5597,Z2329,Z2329⟩,⟨Z3051,Z6594,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u48 (R u32 Z3283 32) 48),Z6988,(R u1 Z207 1)⟩,⟨(R u32 Z1221 32),Z4505,Z7614,(R u32 Z1221 32)⟩,⟨Z1924,Z5191,Z1924,Z1924⟩,⟨(R u112 Z2478 112),Z5832,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3488,Z7137,(R u74 (R Z511 u66 66) 74)⟩,⟨Z1386,Z4822,Z7773,Z1386⟩,⟨(R u48 Z2050 48),Z5299,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u118 Z2770 118),Z6154,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z724,Z3699,Z7371,Z724⟩,⟨Z1519,Z4952,Z1519,Z1519⟩,⟨Z2230,Z5411,Z2230,Z2230⟩,⟨Z2958,(R (R Z6459 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z991,Z3878,Z7497,Z991⟩,⟨(R u96 Z1652 96),Z5057,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2347,Z5668,Z2347,Z2347⟩,⟨Z3100,Z6640,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3328,Z7020,(R (R Z294 u66 66) u69 69)⟩,⟨Z1281,Z4681,(R (R Z7654 u21 21) u85 85),Z1281⟩,⟨(R u118 Z1966 118),Z5213,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u113 Z2602 113),Z5867,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u67 Z555 67),Z3533,Z7161,(R u67 Z555 67)⟩,⟨Z1409,Z4881,Z7807,Z1409⟩,⟨(R (R Z2108 u9 9) u57 57),Z5336,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2797,Z6268,Z2797,Z2797⟩⟩,⟨⟨Z765,Z3764,Z7409,Z765⟩,⟨(R u96 Z1557 96),Z4978,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2253 48),Z5526,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z2994 u114 114),(R (R Z6479 u21 21) u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z1038 u68 68),Z4017,Z7520,(R Z1038 u68 68)⟩,⟨Z1765,Z5074,Z1765,Z1765⟩,⟨(R u112 Z2385 112),Z5701,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3134,Z6708,Z3134,Z3134⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3182 u54 54),Z6943,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1155,Z4221,(R (R Z7569 u21 21) u85 85),Z1155⟩,⟨(R Z1839 u34 34),Z5127,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u112 Z2431 112),Z5748,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z335,Z3388,(R (R Z7083 u21 21) u85 85),Z335⟩,⟨(R Z1333 u10 10),Z4751,(R (R Z7682 u21 21) u85 85),(R Z1333 u10 10)⟩,⟨Z2007,Z5259,Z2007,Z2007⟩,⟨Z2659,Z6050,Z2659,Z2659⟩⟩,⟨⟨Z634,Z3595,Z7313,Z634⟩,⟨(R u96 Z1451 96),Z4924,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u98 Z2167 98),Z5365,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z2836,(R (R Z6355 u21 21) u85 85),Z2836,Z2836⟩⟩,⟨⟨Z883,Z3829,Z7440,Z883⟩,⟨(R u96 Z1602 96),Z5012,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2308,Z5573,Z2308,Z2308⟩,⟨Z3035,Z6524,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3252,(R (R Z6973 u21 21) u85 85),(R u4 Z159 4)⟩,⟨(R Z1198 u85 85),Z4399,Z7599,(R Z1198 u85 85)⟩,⟨Z1893,Z5157,Z1893,Z1893⟩,⟨(R u48 Z2465 48),Z5787,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z401 u68 68),Z3445,(R (R Z7114 u21 21) u85 85),(R Z401 u68 68)⟩,⟨Z1370,Z4785,Z7711,Z1370⟩,⟨Z2027,Z5277,Z2027,Z2027⟩,⟨(R u49 Z2698 49),Z6108,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z680,Z3661,(R (R Z7336 u21 21) u85 85),Z680⟩,⟨Z1499,Z4940,Z1499,Z1499⟩,⟨Z2203,Z5389,Z2203,Z2203⟩,⟨(R u113 Z2921 113),Z6428,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z967,Z3864,Z7475,Z967⟩,⟨(R u32 Z1638 32),Z5034,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2334,Z5628,Z2334,Z2334⟩,⟨Z3061,Z6602,Z3061,Z3061⟩⟩⟩,⟨⟨⟨Z261,(R u112 (R u96 Z3309 96) 112),Z7001,Z261⟩,⟨(R u96 Z1236 96),Z4529,Z7622,(R u96 Z1236 96)⟩,⟨(R (R Z1950 u34 34) u54 54),Z5196,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u112 Z2482 112),Z5837,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z522,Z3496,Z7143,Z522⟩,⟨Z1395,Z4848,Z7783,Z1395⟩,⟨(R u112 Z2065 112),Z5305,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u118 Z2780 118),Z6163,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z739,Z3706,Z7376,Z739⟩,⟨(R u32 Z1523 32),Z4960,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2235,Z5416,Z2235,Z2235⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6463 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u4 Z999 4),Z3883,(R (R Z7501 u21 21) u85 85),(R u4 Z999 4)⟩,⟨(R u96 Z1656 96),Z5061,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2351 48),Z5681,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3105,Z6650,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3337,Z7055,(R Z299 u66 66)⟩,⟨(R (R Z1301 u73 73) u81 81),Z4691,(R (R Z7659 u21 21) u85 85),(R (R Z1301 u73 73) u81 81)⟩,⟨Z1977,Z5225,Z1977,Z1977⟩,⟨(R u113 Z2612 113),Z5872,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z565,Z3553,Z7169,Z565⟩,⟨Z1413,Z4900,Z7816,Z1413⟩,⟨Z2115,Z5342,Z2115,Z2115⟩,⟨(R Z2808 u51 51),Z6288,(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z772,Z3771,Z7416,Z772⟩,⟨(R u96 Z1561 96),Z4985,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2260 48),Z5531,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z2999,(R (R Z6485 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨Z1095,Z4037,Z7537,Z1095⟩,⟨(R (R Z1788 u3 3) u51 51),Z5078,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2389 112),Z5707,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3140,Z6887,Z3140,Z3140⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u118 Z3193 118),Z6950,(R u67 (R u65 Z127 65) 67)⟩,⟨(R Z1170 u21 21),Z4243,(R (R Z7574 u21 21) u85 85),(R Z1170 u21 21)⟩,⟨Z1852,Z5138,Z1852,Z1852⟩,⟨(R u112 Z2435 112),Z5764,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z353,Z3422,Z7093,Z353⟩,⟨(R u74 Z1341 74),Z4758,(R (R Z7686 u21 21) u85 85),(R u74 Z1341 74)⟩,⟨Z2015,Z5263,Z2015,Z2015⟩,⟨Z2671,(R (R Z6056 u21 21) u85 85),Z2671,Z2671⟩⟩,⟨⟨(R Z643 u9 9),Z3616,(R (R Z7320 u21 21) u85 85),(R Z643 u9 9)⟩,⟨(R u96 Z1458 96),Z4928,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2172 74),Z5369,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2840,Z6397,Z2840,Z2840⟩⟩,⟨⟨(R Z907 u50 50),Z3842,Z7454,(R Z907 u50 50)⟩,⟨(R u96 Z1606 96),Z5016,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2313,Z5577,Z2313,Z2313⟩,⟨Z3042,Z6570,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3257,(R (R Z6978 u21 21) u85 85),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u32 Z1203 32),Z4419,Z7604,(R u32 Z1203 32)⟩,⟨Z1899,Z5173,Z1899,Z1899⟩,⟨(R u48 Z2469 48),Z5810,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u74 Z497 74),Z3452,Z7119,(R u74 Z497 74)⟩,⟨Z1375,Z4799,Z7722,Z1375⟩,⟨(R u48 Z2035 48),Z5287,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z6124 u21 21) u85 85),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z695,Z3668,(R (R Z7341 u21 21) u85 85),Z695⟩,⟨Z1508,Z4944,Z1508,Z1508⟩,⟨Z2209,Z5394,Z2209,Z2209⟩,⟨(R u113 Z2930 113),Z6444,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z971,Z3869,Z7484,Z971⟩,⟨(R u96 Z1644 96),Z5042,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2339,Z5644,Z2339,Z2339⟩,⟨Z3075,Z6616,Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z267,Z3320,Z7007,Z267⟩,⟨(R u96 Z1244 96),Z4565,(R (R Z7636 u21 21) u85 85),(R u96 Z1244 96)⟩,⟨(R u98 Z1955 98),Z5201,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u112 Z2487 112),Z5851,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3503,Z7150,(R (R Z536 u3 3) u9 9)⟩,⟨Z1400,Z4863,Z7794,Z1400⟩,⟨(R u112 Z2073 112),Z5312,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6244,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z746,Z3738,Z7396,Z746⟩,⟨(R u32 Z1533 32),Z4969,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2239,Z5473,Z2239,Z2239⟩,⟨Z2978,(R (R Z6467 u21 21) u85 85),Z2978,Z2978⟩⟩,⟨⟨Z1017,Z3973,(R (R Z7506 u21 21) u85 85),Z1017⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5065,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2361 48),Z5689,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3115,Z6664,Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z308,Z3352,Z7060,Z308⟩,⟨Z1307,Z4721,(R (R Z7664 u21 21) u85 85),Z1307⟩,⟨Z1989,Z5231,Z1989,Z1989⟩,⟨(R u113 Z2616 113),Z5922,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u74 Z594 74),Z3560,Z7293,(R u74 Z594 74)⟩,⟨(R u32 Z1420 32),Z4905,Z7839,(R u32 Z1420 32)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5347,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2818,(R (R Z6302 u21 21) u85 85),Z2818,Z2818⟩⟩,⟨⟨Z777,Z3794,(R (R Z7423 u21 21) u85 85),Z777⟩,⟨(R u32 Z1574 32),Z4994,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2274 112),Z5543,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3018,(R (R Z6490 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z4089,Z7544,(R (R Z1119 u21 21) u54 54)⟩,⟨Z1797,Z5085,Z1797,Z1797⟩,⟨(R u48 Z2403 48),Z5716,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3147,Z6893,Z3147,Z3147⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),Z3228,Z6957,(R (R u67 Z139 67) u68 68)⟩,⟨Z1181,Z4297,Z7579,Z1181⟩,⟨Z1871,Z5143,Z1871,Z1871⟩,⟨(R u48 Z2456 48),Z5775,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u4 Z360 4),Z3428,Z7101,(R u4 Z360 4)⟩,⟨(R u74 Z1349 74),Z4768,Z7701,(R u74 Z1349 74)⟩,⟨Z2019,Z5267,Z2019,Z2019⟩,⟨(R Z2675 u114 114),Z6080,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z654,Z3620,Z7326,Z654⟩,⟨Z1476,Z4932,Z1476,Z1476⟩,⟨(R u98 Z2179 98),Z5373,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u118 Z2867 118),(R (R Z6403 u21 21) u85 85),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z3855,Z7459,(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1627 32),Z5020,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2318,Z5582,Z2318,Z2318⟩,⟨Z3047,Z6580,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3262,Z6983,(R u1 Z195 1)⟩,⟨(R u32 Z1212 32),Z4481,Z7609,(R u32 Z1212 32)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5184,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u112 Z2474 112),Z5824,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3460,Z7124,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1380,Z4816,Z7732,Z1380⟩,⟨(R u48 Z2044 48),Z5291,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 Z2763 118),Z6140,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R u74 Z704 74),Z3675,Z7351,(R u74 Z704 74)⟩,⟨Z1515,Z4948,Z1515,Z1515⟩,⟨Z2226,Z5404,Z2226,Z2226⟩,⟨(R u113 Z2937 113),(R (R Z6451 u21 21) u85 85),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u67 Z982 67),Z3874,Z7490,(R u67 Z982 67)⟩,⟨(R u96 Z1648 96),Z5049,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2343,Z5651,Z2343,Z2343⟩,⟨Z3081,Z6626,Z3081,Z3081⟩⟩⟩,⟨⟨⟨Z287,Z3324,Z7013,Z287⟩,⟨Z1255,Z4639,(R (R Z7641 u21 21) u85 85),Z1255⟩,⟨Z1959,Z5205,Z1959,Z1959⟩,⟨(R u113 Z2511 113),Z5862,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z545,Z3527,Z7155,Z545⟩,⟨Z1405,Z4870,Z7801,Z1405⟩,⟨Z2084,Z5328,Z2084,Z2084⟩,⟨Z2790,Z6252,Z2790,Z2790⟩⟩,⟨⟨Z761,Z3760,Z7402,Z761⟩,⟨(R u96 Z1547 96),Z4973,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2243 48),Z5520,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z2985,(R (R Z6471 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨Z1028,Z3993,(R (R Z7511 u21 21) u85 85),Z1028⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5069,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2375 112),Z5695,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3126 u57 57),Z6692,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩⟩,⟨⟨⟨Z320,Z3359,Z7066,Z320⟩,⟨Z1314,Z4733,(R (R Z7669 u21 21) u85 85),Z1314⟩,⟨Z1993,Z5248,Z1993,Z1993⟩,⟨Z2645,Z6030,Z2645,Z2645⟩⟩,⟨⟨Z618,Z3566,Z7298,Z618⟩,⟨(R u32 Z1430 32),Z4911,Z7851,(R u32 Z1430 32)⟩,⟨Z2139,Z5355,Z2139,Z2139⟩,⟨Z2823,Z6314,Z2823,Z2823⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3820,(R (R Z7428 u21 21) u85 85),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1578 32),Z4998,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2281 112),Z5550,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6500,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u118 Z1137 118),Z4123,Z7550,(R u118 Z1137 118)⟩,⟨(R u67 Z1801 67),Z5097,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u48 Z2407 48),Z5728,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3154,Z6899,Z3154,Z3154⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40708 ok40708)
