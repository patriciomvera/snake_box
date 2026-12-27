import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s29977 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 828759099802173604) (lf 8855365009061525962828) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 130306960629963) (lf 7453223270889304653832) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930637) (lf 111061680865316) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552966797) (lf 7600959357463881646096) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987412517) (lf 1157509776025010188) (lf 64324987412517) (lf 64324987412517)) (node (lf 133605361377491) (lf 9224065668171392303116) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618382004) (lf 1098989367538040882) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10671562887) (lf 9371783745845017919518) (lf 10671562887) (lf 10671562887)) (node (lf 16980091061) (lf 1157532867380150308) (lf 16980091061) (lf 16980091061)) (node (lf 67626206978123) (lf 8707601871202370748430) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445872513899808129212) (lf 137452510462026) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10551960982613844549646) (lf 9371873826633658515502) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1026937276964839556) (lf 1126008769299300422) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 17114587351) (lf 7748380193164053757978) (lf 17114587351) (lf 17114587351)) (lf 3195173))) (node (node (node (lf 1171591) (lf 3285391) (lf 1171591) (lf 1171591)) (node (lf 11068316686594672459788) (lf 9371909873022863589454) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 52232104534087) (lf 9127215112) (lf 52232104534087) (lf 52232104534087)) (node (lf 9298240007368016167084) (lf 1062940778772709414) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96216999387271) (lf 9371702677753190219800) (lf 96216999387271) (lf 96216999387271)) (node (lf 135802505322663) (lf 1157509776159227918) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206611) (lf 9002758782482003574796) (lf 134705007206611) (lf 134705007206611)) (node (lf 135805189939383) (lf 7453376426261984362564) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1261056277933719577) (lf 9372026940224896368670) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12819292335) (lf 891803996489564198) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066907) (lf 1062927584633176078) (lf 122610245066907) (lf 122610245066907)) (lf 2105599)) (node (node (lf 1319057) (lf 8855364995867386429492) (lf 1319057) (lf 1319057)) (node (lf 1035945575865442438) (lf 17248698450) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2105567) (lf 9076680874462378754074) (lf 2105567) (lf 2105567)) (lf 3195187))) (node (node (node (lf 110510650499207) (lf 3187075) (lf 110510650499207) (lf 110510650499207)) (node (lf 1433647) (lf 9372081014206750490710) (lf 1433647) (lf 1433647)) (node (lf 936862535504150670) (lf 9076689871766028861448) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1648386739964330030) (lf 8707773021182350671910) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 26939175837705) (lf 9371702679952213475356) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416622745) (lf 17248141326) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748167) (lf 108861046964236) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979451) (lf 9003074065242245660740) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 3959676955) (lf 9372062974519473537064) (lf 3959676955) (lf 3959676955)) (node (lf 1564849) (lf 141300800766002) (lf 1564849) (lf 1564849)) (node (lf 8389369947) (lf 9076689875064563744782) (lf 8389369947) (lf 8389369947)) (lf 3293449)) (node (node (lf 1026919682631049348) (lf 9298239977124063477814) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7969930299079227113608) (lf 6124949611188743929864) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925351) (lf 137449289236506) (lf 1925351) (lf 1925351)) (lf 3227973))) (node (node (node (lf 1155085) (lf 6420151563962208682000) (lf 1155085) (lf 1155085)) (node (lf 7583703057) (lf 1157515273314795528) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 9224434961141814099976) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867093) (lf 945863679390810162) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 150638596341786) (lf 9372026939125384740892) (lf 150638596341786) (lf 150638596341786)) (node (lf 138001528610971) (lf 1157532866709061658) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385289) (lf 9224434963340837355532) (lf 5973385289) (lf 5973385289)) (node (lf 9372081034555501002938) (lf 134153707094086) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 10478020867438799962124) (lf 9372080991117006307372) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1459212463857270853) (lf 17248583748) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832738461) (lf 9003074035555431710734) (lf 14832738461) (lf 14832738461)) (lf 3522835)) (node (node (lf 1035927981531652230) (lf 9298140900131284402234) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128657491853515) (lf 9076437670186895654920) (lf 128657491853515) (lf 128657491853515)) (node (lf 893035) (lf 909817289648783396) (lf 893035) (lf 893035)) (lf 3342667)))) (node (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (node (lf 828759099802157192) (lf 9298122895628379537484) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 114912724033677) (lf 9076536749378697986056) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429734148749316948012) (lf 9224281854147646013476) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 918828892453732493) (lf 8043708236831480463376) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16443187381) (lf 141296639819788) (lf 16443187381) (lf 16443187381)) (node (lf 133055538446547) (lf 7305649320498383061004) (lf 133055538446547) (lf 133055538446547)) (node (lf 2023543) (lf 1062964968028782642) (lf 2023543) (lf 2023543))) (node (node (lf 14429659271) (lf 9371846796239801221150) (lf 14429659271) (lf 14429659271)) (node (lf 4228341807) (lf 17248321572) (lf 4228341807) (lf 4228341807)) (node (lf 50033349713947) (lf 7305658328797149446158) (lf 50033349713947) (lf 50033349713947)) (node (lf 8523833439) (lf 9224471026222716846154) (lf 8523833439) (lf 8523833439))) (node (node (lf 122608365592731) (lf 9150548926545760272430) (lf 122608365592731) (lf 122608365592731)) (node (lf 179225630408775) (lf 13557309514) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587295) (lf 9076545766473557393434) (lf 17114587295) (lf 17114587295)) (lf 3326245))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 11879686285) (lf 9298239990318203011150) (lf 11879686285) (lf 11879686285)) (node (lf 6375989319) (lf 1125974681821003784) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007367613317292) (lf 7748515307749944885286) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 113811198697607) (lf 8043618169236979400728) (lf 113811198697607) (lf 113811198697607)) (node (lf 3825655833) (lf 88520215904270) (lf 3825655833) (lf 3825655833)) (node (lf 16443416787) (lf 909804095509250060) (lf 16443416787) (lf 16443416787)) (node (lf 9150697582724241866934) (lf 9076689904751377694788) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1515673) (lf 7822203205952626606120) (lf 1515673) (lf 1515673)) (node (lf 17114325167) (lf 17248337958) (lf 17114325167) (lf 17114325167)) (node (lf 138003407855819) (lf 7305793436785970806798) (lf 138003407855819) (lf 138003407855819)) (lf 3187075)) (node (node (lf 160531650773029) (lf 9372080995515052818484) (lf 160531650773029) (lf 160531650773029)) (node (lf 40136939708425) (lf 1157562557281550418) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105565) (lf 8707755000186771390490) (lf 2105565) (lf 2105565)) (lf 3391797))) (node (node (node (lf 92918464454789) (lf 3277179) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879702671) (lf 9372081016405773746266) (lf 11879702671) (lf 11879702671)) (node (lf 1712209) (lf 8707773004689676255240) (lf 1712209) (lf 1712209)) (node (lf 140753663525072) (lf 115459861659686) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 82209907429036952849072136) (lf 9297996768450533867548) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622809) (lf 1098956382188871694) (lf 16711622809) (lf 16711622809)) (node (lf 16577667287) (lf 7748542315054057996300) (lf 16577667287) (lf 16577667287)) (node (lf 69827243499579) (lf 9224480030123436720196) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 102815008792731) (lf 9297969755648862617644) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548465) (lf 2105394) (lf 1548465) (lf 1548465)) (node (lf 6241820701) (lf 8707773007988211138574) (lf 6241820701) (lf 6241820701)) (lf 3326221)) (node (node (lf 161631296618535) (lf 8043699252721969889338) (lf 161631296618535) (lf 161631296618535)) (node (lf 972891882211803272) (lf 7748263089678137262088) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16443613413) (lf 9224470999834437779482) (lf 16443613413) (lf 16443613413)) (lf 3162439))) (node (node (node (lf 42334217805837) (lf 7600761199080276983824) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686383) (lf 74775448141832) (lf 16174686383) (lf 16174686383)) (node (lf 14027432081) (lf 639588116256112652) (lf 14027432081) (lf 14027432081)) (node (lf 1675407239156768852) (lf 1107993268392067122) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 12147957893) (lf 6862963501421172195358) (lf 12147957893) (lf 12147957893)) (node (lf 8389107771) (lf 1157540563290570778) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 7305604285601620901902) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 9076861042636729712710) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020239958028) (lf 7896026214343152943150) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 117111747322053) (lf 1157559257807093828) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087583) (lf 9224470993237368012814) (lf 6376087583) (lf 6376087583)) (lf 3473689)) (node (node (lf 22542605918217) (lf 7600977402648716738632) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 693629112761401352) (lf 59928551710789) (lf 59928551710789)) (node (lf 876619) (lf 7305793448880598712356) (lf 876619) (lf 876619)) (lf 3227987)))) (node (node (node (node (lf 13221601413) (lf 3260771) (lf 13221601413) (lf 13221601413)) (node (lf 128655344124076) (lf 9298239989218691383372) (lf 128655344124076) (lf 128655344124076)) (node (lf 8707854109071898132676) (lf 7453232278088559411208) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091597) (lf 137449960325156) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 43432789811215) (lf 9298275985030361579536) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 945844441829752844) (lf 1499191) (lf 1499191)) (node (lf 64327672045637) (lf 8707601870102859120652) (lf 64327672045637) (lf 64327672045637)) (node (lf 69826975031351) (lf 16375513138) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14429905031) (lf 9150512888952648220702) (lf 14429905031) (lf 14429905031)) (node (lf 8523341879) (lf 1125990077601628196) (lf 8523341879) (lf 8523341879)) (node (lf 121510733439179) (lf 8707610878401625505806) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445881521099733975230) (lf 137453047332946) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1318945) (lf 9372026949020989390894) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 1098989367538040865) (lf 127007486189767) (lf 127007486189767)) (node (lf 778321) (lf 909811792090644506) (lf 778321) (lf 778321)) (lf 3309863))) (node (node (node (lf 40133852274697) (lf 3342709) (lf 40133852274697) (lf 40133852274697)) (node (lf 15906218149) (lf 9372081009808703979598) (lf 15906218149) (lf 15906218149)) (node (lf 114912858300559) (lf 107761266884616) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523751503) (lf 9076680881059448520742) (lf 8523751503) (lf 8523751503))) (node (node (lf 927837190414786694) (lf 9371909843336049639448) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3825541145) (lf 891790796242821134) (lf 3825541145) (lf 3825541145)) (node (lf 16443416773) (lf 1098955282677383180) (lf 16443416773) (lf 16443416773)) (node (lf 113643749955258445950812216) (lf 9076707919149887209540) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14564139161) (lf 7527172394363048755240) (lf 14564139161) (lf 14564139161)) (node (lf 516153) (lf 1157562554328760358) (lf 516153) (lf 516153)) (node (lf 9224371956933029675210) (lf 8707745986390446866446) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3416479)) (node (node (lf 95119098552453) (lf 9298077847537477845046) (lf 95119098552453) (lf 95119098552453)) (node (lf 12101460473106039095304) (lf 17249026170) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1777825) (lf 9224281848650087874586) (lf 1777825) (lf 1777825)) (lf 3408193))) (node (node (node (lf 110512261177481) (lf 3416479) (lf 110512261177481) (lf 110512261177481)) (node (lf 105015105872015) (lf 88520082333708) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465169) (lf 115457848393736) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 129753513033766) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697059465) (lf 8043699236229295472668) (lf 114908697059465) (lf 114908697059465)) (node (lf 67624193450011) (lf 1157562552718147598) (lf 67624193450011) (lf 67624193450011)) (node (lf 14430134471) (lf 9224281840953506480140) (lf 14430134471) (lf 14430134471)) (node (lf 13946306040904549089338) (lf 9002920943954426413126) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 102265185861787) (lf 9371846803936382615596) (lf 102265185861787) (lf 102265185861787)) (node (lf 1515681) (lf 141303619682354) (lf 1515681) (lf 1515681)) (node (lf 14832853205) (lf 115458251046926) (lf 14832853205) (lf 14832853205)) (lf 3260687)) (node (node (lf 96218610196615) (lf 8043735281518988918842) (lf 96218610196615) (lf 96218610196615)) (node (lf 1486237360290627659) (lf 6051171642093026263048) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16443547813) (lf 7305658340891777351716) (lf 16443547813) (lf 16443547813)) (lf 3342663))) (node (node (node (lf 1207006484530167821) (lf 8043492064049366286352) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16174686377) (lf 945844441561317384) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 78074720927756) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 13288128562) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295474309) (lf 8043564129339985739806) (lf 14295474309) (lf 14295474309)) (node (lf 8389107757) (lf 17248239642) (lf 8389107757) (lf 8389107757)) (node (lf 16711885015) (lf 8707556835206096961550) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658419804) (lf 115462277578826) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14832345229) (lf 9298059828740921819182) (lf 14832345229) (lf 14832345229)) (node (lf 125907571875973) (lf 909835987185123398) (lf 125907571875973) (lf 125907571875973)) (node (lf 8523604047) (lf 7305649328194964455450) (lf 8523604047) (lf 8523604047)) (lf 3490077)) (node (node (lf 10920724719606218129416) (lf 9371873840927309676616) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 59929625468941) (lf 84671522357256) (lf 59929625468941) (lf 59929625468941)) (node (lf 1941739) (lf 7453376408669798318116) (lf 1941739) (lf 1941739)) (lf 3424597)))) (node (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 9372081008709192351820) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 882780298319118344) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 891803990382493734) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1216014782356914191) (lf 9371648634557661675544) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416639143) (lf 1157554856002420748) (lf 12416639143) (lf 12416639143)) (node (lf 119311307530437) (lf 747674507313201164) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204444672183) (lf 1108015258624950322) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 117659959230598) (lf 8855419026968287068190) (lf 117659959230598) (lf 117659959230598)) (node (lf 12819325111) (lf 882796790993436705) (lf 12819325111) (lf 12819325111)) (node (lf 121510733373595) (lf 891790796242960398) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056895) (lf 9224471044914414518380) (lf 1056895) (lf 1056895))) (node (node (lf 270353) (lf 9371765743541136310324) (lf 270353) (lf 270353)) (node (lf 1035945575865450695) (lf 1107996567665557578) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 106390194915959185433296928) (lf 1107970178647736346) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522857))) (node (node (node (lf 1188989886728896521) (lf 3424633) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 130304007577741) (lf 9298140915524447191126) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609439694991) (lf 7453376393276635529224) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523472943) (lf 8707755006783841157158) (lf 8523472943) (lf 8523472943))) (node (node (lf 26939175854093) (lf 6346391615862070296604) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639145) (lf 1157536164438687758) (lf 12416639145) (lf 12416639145)) (node (lf 65426781003847) (lf 107761535320076) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315055288) (lf 9002956971651933814852) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 50029859676187) (lf 9371873823335123632168) (lf 50029859676187) (lf 50029859676187)) (node (lf 466993) (lf 141300398063666) (lf 466993) (lf 466993)) (node (lf 9224362949183415074970) (lf 7748524301755060109326) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3547567)) (node (node (lf 810742502202318980) (lf 9371900852629469298742) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 110514274869385) (lf 1157560360539963508) (lf 110514274869385) (lf 110514274869385)) (node (lf 2900074) (lf 9224317877447106904090) (lf 2900074) (lf 2900074)) (lf 3522881))) (node (node (node (lf 7379454313395251101828) (lf 3359103) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288702993) (lf 1157502079175065608) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 9224317867551502254088) (lf 5436416017) (lf 5436416017)) (node (lf 16577880275) (lf 9224434977634488516646) (lf 16577880275) (lf 16577880275))) (node (node (lf 7674638256168252833928) (lf 8855419025868775440412) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16845873339) (lf 1157516374034399258) (lf 16845873339) (lf 16845873339)) (node (lf 5973401685) (lf 9224317869750525509644) (lf 5973401685) (lf 5973401685)) (node (lf 140204578791643) (lf 8707809067571555745862) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 119859250970779) (lf 9298140892434703007788) (lf 119859250970779) (lf 119859250970779)) (node (lf 2105505) (lf 141304022384690) (lf 2105505) (lf 2105505)) (node (lf 14832804045) (lf 129751902421006) (lf 14832804045) (lf 14832804045)) (lf 3440913)) (node (node (lf 819750800968704134) (lf 9298122885732774887482) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 120410416455883) (lf 7748272096877392019464) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781927) (lf 9076545771971115532324) (lf 16577781927) (lf 16577781927)) (lf 3195211))) (node (node (node (lf 95118293082253) (lf 6862999522521609830416) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873587) (lf 1157559253780561928) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 7453178237092054122508) (lf 6107619411) (lf 6107619411)) (node (lf 139104664330421) (lf 1126008766681628722) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 116558702772356) (lf 8855256897381701435422) (lf 116558702772356) (lf 116558702772356)) (node (lf 12685107357) (lf 747687708901818404) (lf 12685107357) (lf 12685107357)) (node (lf 14564368537) (lf 7305649321597894688782) (lf 14564368537) (lf 14564368537)) (node (lf 139105067245805) (lf 9224317903835385970762) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 52228882915343) (lf 7896134300734210031662) (lf 52228882915343) (lf 52228882915343)) (node (lf 1026937276964864197) (lf 13288874054) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14967070927) (lf 9224110711864247484442) (lf 14967070927) (lf 14967070927)) (lf 3440927)) (node (node (lf 101716168335497) (lf 9298276015816687157320) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724082829) (lf 9224065665972369047560) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 9002902910864219226148) (lf 1941613) (lf 1941613)) (lf 3539287))))) (node (node (node (node (node (lf 1097860) (lf 3440993) (lf 1097860) (lf 1097860)) (node (lf 792726454291169416) (lf 9298086866831360507980) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 121509793849485) (lf 7748371176069194350600) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727060930605) (lf 8707773020082839044132) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774704907479523460) (lf 9371846788543219826704) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11363716799950966136868) (lf 738678858970333196) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 119861130461395) (lf 6125057699778824273932) (lf 119861130461395) (lf 119861130461395)) (node (lf 9150688575524852891828) (lf 1107996566926999602) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12282224793) (lf 7527172388865490616350) (lf 12282224793) (lf 12282224793)) (node (lf 12684992669) (lf 891802896977936420) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195859) (lf 9002749776382260445198) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445872510601273245884) (lf 9076861044835752968266) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10671579279) (lf 9150539919346505515054) (lf 10671579279) (lf 10671579279)) (node (lf 1630279) (lf 1157562556476244038) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 91269800181786) (lf 14967038111) (lf 14967038111)) (lf 3227941))) (node (node (node (lf 11208351879) (lf 3309935) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865974057410572) (lf 9298140911126400680014) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5302214727) (lf 1062924286098292744) (lf 5302214727) (lf 5302214727)) (node (lf 8855504637150434525356) (lf 1098969576328544294) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 113809185431687) (lf 7600842268271616311320) (lf 113809185431687) (lf 113809185431687)) (node (lf 16577454263) (lf 738678859104550926) (lf 16577454263) (lf 16577454263)) (node (lf 14832804051) (lf 9224119711366920847372) (lf 14832804051) (lf 14832804051)) (node (lf 9372063017957968363734) (lf 7748524331441874059332) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10330573028833030774792) (lf 9372062969021915398174) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819292319) (lf 1157533967026012198) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356811) (lf 1098956382189010958) (lf 138003676356811) (lf 138003676356811)) (lf 2105597)) (node (node (lf 1351717) (lf 9371873829932193398836) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1157554860700041298) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 9224254827052323602458) (lf 1826977) (lf 1826977)) (lf 3277107))) (node (node (node (lf 92919001325703) (lf 3195259) (lf 92919001325703) (lf 92919001325703)) (node (lf 3154436111) (lf 9298239996915272777818) (lf 3154436111) (lf 3154436111)) (node (lf 999913480378728590) (lf 9224263824355973709832) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1974385) (lf 9002920926362240368678) (lf 1974385) (lf 1974385))) (node (node (lf 44533509398537) (lf 7379472334386467536924) (lf 44533509398537) (lf 44533509398537)) (node (lf 16711622837) (lf 1062927584633036814) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415315) (lf 9002902897670079692812) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732002875) (lf 9076861041537218084932) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 6107160603) (lf 9372080988917983051816) (lf 6107160603) (lf 6107160603)) (node (lf 1564833) (lf 115459526115378) (lf 1564833) (lf 1564833)) (node (lf 6241869853) (lf 9224263827654508593166) (lf 6241869853) (lf 6241869853)) (lf 3178765)) (node (node (lf 1368103) (lf 9372026953419035902006) (lf 1368103) (lf 1368103)) (node (lf 936859236700815496) (lf 630578717978099720) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1990887) (lf 9076861018447473901594) (lf 1990887) (lf 1990887)) (lf 3260741))) (node (node (node (lf 24740957921293) (lf 7600743184681767469072) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702701) (lf 747686057956655112) (lf 11879702701) (lf 11879702701)) (node (lf 14027448465) (lf 9224470989938833129480) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867061) (lf 13153894450) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10537345157) (lf 9372062967922403770396) (lf 10537345157) (lf 10537345157)) (node (lf 16845856923) (lf 891801247240732698) (lf 16845856923) (lf 16845856923)) (node (lf 8120901717) (lf 6051225688587089690638) (lf 8120901717) (lf 8120901717)) (node (lf 9372081034554964132026) (lf 135253218738246) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10478164982626875817996) (lf 7822230230848925761582) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 178125984563269) (lf 1157554859760517188) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376087639) (lf 9076861011850404134926) (lf 6376087639) (lf 6376087639)) (lf 3375385)) (node (node (lf 1384489) (lf 9371927876426256826426) (lf 1384489) (lf 1384489)) (node (lf 128657491869899) (lf 9224011622776840503304) (lf 128657491869899) (lf 128657491869899)) (node (lf 8255283307) (lf 945846087204618276) (lf 8255283307) (lf 8255283307)) (lf 3457357)))) (node (node (node (node (lf 13221568645) (lf 3162467) (lf 13221568645) (lf 13221568645)) (node (lf 12550791341) (lf 8855419052257054507084) (lf 12550791341) (lf 12550791341)) (node (lf 130306960629957) (lf 9224110701968642834440) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788191944845393964) (lf 115459727441956) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 918828892453707908) (lf 9150512881256066826256) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12685058213) (lf 882794047046451212) (lf 12685058213) (lf 12685058213)) (node (lf 1744981) (lf 7453223273088327909388) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 1108000964973576242) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14429905049) (lf 8043699237328807100446) (lf 14429905049) (lf 14429905049)) (node (lf 4228341791) (lf 1157554857613033508) (lf 4228341791) (lf 4228341791)) (node (lf 67626072694811) (lf 7453232281387094294542) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711704186634616894) (lf 9224480033421971603530) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12819095695) (lf 9371909855430677545006) (lf 12819095695) (lf 12819095695)) (node (lf 179226167279687) (lf 13557047370) (lf 179226167279687) (lf 179226167279687)) (node (lf 9371950412022486253726) (lf 9224119719063502241818) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3162407))) (node (node (node (lf 13356032135) (lf 3178869) (lf 13356032135) (lf 13356032135)) (node (lf 15906250925) (lf 9372026966613175435342) (lf 15906250925) (lf 15906250925)) (node (lf 5302181903) (lf 7305793433487435923464) (lf 5302181903) (lf 5302181903)) (node (lf 8523751531) (lf 107763280150566) (lf 8523751531) (lf 8523751531))) (node (node (lf 113811198828687) (lf 7527172385566955733016) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639543) (lf 141296774037518) (lf 8120639543) (lf 8120639543)) (node (lf 14564368581) (lf 945832893065084940) (lf 14564368581) (lf 14564368581)) (node (lf 9372063017957162926262) (lf 9224263857341322543172) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1777817) (lf 9371765736944066543656) (lf 1777817) (lf 1777817)) (node (lf 17114325151) (lf 1157554857747251238) (lf 17114325151) (lf 17114325151)) (node (lf 120410684874907) (lf 7453367389375915655182) (lf 120410684874907) (lf 120410684874907)) (lf 3252619)) (node (node (lf 160532187643941) (lf 7527109351664846848054) (lf 160532187643941) (lf 160532187643941)) (node (lf 44535120453641) (lf 17248911468) (lf 44535120453641) (lf 44535120453641)) (node (lf 1810593) (lf 9002902905366661087258) (lf 1810593) (lf 1810593)) (lf 3506491))) (node (node (node (lf 110510650499205) (lf 3309947) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819226791) (lf 9372063014101892137072) (lf 12819226791) (lf 12819226791)) (node (lf 5436465229) (lf 9002920909869565952008) (lf 5436465229) (lf 5436465229)) (node (lf 140753663525040) (lf 8707809049979369701414) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 82209907429036952849055752) (lf 9371783744745506291740) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1531963) (lf 1098956383061966862) (lf 1531963) (lf 1531963)) (node (lf 135804653068499) (lf 111060070252556) (lf 135804653068499) (lf 135804653068499)) (node (lf 13946306041455445885018) (lf 7748542346939895201862) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 120407194837147) (lf 9371765739143089799212) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548449) (lf 129753177489458) (lf 1548449) (lf 1548449)) (node (lf 8389369933) (lf 9002920913168100835342) (lf 8389369933) (lf 8389369933)) (lf 3162383)) (node (node (lf 161631833489447) (lf 8043708259921224646714) (lf 161631833489447) (lf 161631833489447)) (node (lf 1663051) (lf 8707493781512778776584) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 9224480007033692536858) (lf 15906676933) (lf 15906676933)) (lf 3211591))) (node (node (node (lf 1206988891270283277) (lf 9371648630159615164432) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 11879686313) (lf 891787497707937800) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 7231763265011608305676) (lf 14027399313) (lf 14027399313)) (node (lf 1675407239156768820) (lf 1126007667169984562) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 14295441541) (lf 8043555122140730982430) (lf 14295441541) (lf 14295441541)) (node (lf 4094074909) (lf 10335035418) (lf 4094074909) (lf 4094074909)) (node (lf 8120901657) (lf 7453178238191565750286) (lf 8120901657) (lf 8120901657)) (node (lf 68727732084845) (lf 9224434995226674561094) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361549) (lf 9150404811357684154414) (lf 10537361549) (lf 10537361549)) (node (lf 125907840344261) (lf 1107993271278157892) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054863) (lf 6125057707475405668378) (lf 6376054863) (lf 6376054863)) (lf 3490073)) (node (node (lf 31338833174537) (lf 9298077857433082495048) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336231399437) (lf 7231817306008113594376) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255266891) (lf 7453367401470543560740) (lf 8255266891) (lf 8255266891)) (lf 3277139)))) (node (node (node (node (lf 1351813) (lf 3309923) (lf 1351813) (lf 1351813)) (node (lf 15704899756) (lf 9372026965513663807564) (lf 15704899756) (lf 15704899756)) (node (lf 8117504253868195217548) (lf 8707610875103090622472) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091565) (lf 9076861023945032040484) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 43433863553039) (lf 9372062961325334003728) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424767508531) (lf 1157540562351046668) (lf 65424767508531) (lf 65424767508531)) (node (lf 12544200349672429731908) (lf 9002749775282748817420) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1684415537923154006) (lf 16509747250) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 100066162573446) (lf 9371873817837565493278) (lf 100066162573446) (lf 100066162573446)) (node (lf 4228243487) (lf 1157562554194542628) (lf 4228243487) (lf 4228243487)) (node (lf 138003542139091) (lf 9002758783581515202574) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153061709118423230) (lf 9224435001823744327762) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 270367) (lf 9298276001523035996206) (lf 270367) (lf 270367)) (node (lf 113812943986823) (lf 1098989368410800202) (lf 113812943986823) (lf 113812943986823)) (node (lf 761945) (lf 945840589646479386) (lf 761945) (lf 761945)) (lf 3326247))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 40134926016521) (lf 40134926016521)) (node (lf 12684992653) (lf 9372026969911710318676) (lf 12684992653) (lf 12684992653)) (node (lf 114912858267791) (lf 8707745983091911983112) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751471) (lf 7453376409769309945894) (lf 8523751471) (lf 8523751471))) (node (node (lf 927837191354310790) (lf 9372026936926361485336) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8120639529) (lf 891801246435426318) (lf 8120639529) (lf 8120639529)) (node (lf 9003002018649834406084) (lf 1125976880844259340) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872528070710125068344) (lf 9224281871739832057924) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1269787) (lf 9371846801737359360040) (lf 1269787) (lf 1269787)) (node (lf 516145) (lf 107756703334433) (lf 516145) (lf 516145)) (node (lf 8191345281055680184474) (lf 9002893891570336563214) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3449251)) (node (node (lf 99517145063557) (lf 9371864823832450269238) (lf 99517145063557) (lf 99517145063557)) (node (lf 12101460473106039078920) (lf 1157559260491448428) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2105553) (lf 115459056353306) (lf 2105553) (lf 2105553)) (lf 3440961))) (node (node (node (lf 110512261243017) (lf 3441021) (lf 110512261243017) (lf 110512261243017)) (node (lf 855780697969049742) (lf 141296773898254) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436448841) (lf 8707809033486695284744) (lf 5436448841) (lf 5436448841)) (node (lf 16846332147) (lf 134151559610406) (lf 16846332147) (lf 16846332147))) (node (node (lf 6493974569610265067656) (lf 9371864809538799108124) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 67623924949019) (lf 738678859909857306) (lf 67623924949019) (lf 67623924949019)) (node (lf 16577650899) (lf 115458116829196) (lf 16577650899) (lf 16577650899)) (node (lf 140204713140467) (lf 9076707920249398837318) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 119857371906203) (lf 8043699245025388494892) (lf 119857371906203) (lf 119857371906203)) (node (lf 2105529) (lf 135250735710258) (lf 2105529) (lf 2105529)) (node (lf 14832853197) (lf 8707809036785230168078) (lf 14832853197) (lf 14832853197)) (lf 3293455)) (node (node (lf 127005338443943) (lf 9150539925943575281722) (lf 127005338443943) (lf 127005338443943)) (node (lf 1486246156383649867) (lf 639585917232857096) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 15369543845) (lf 7453232293481722200100) (lf 15369543845) (lf 15369543845)) (lf 3457353))) (node (node (node (lf 86321394720901) (lf 8855193839290336739344) (lf 86321394720901) (lf 86321394720901)) (node (lf 16174686353) (lf 10805641224) (lf 16174686353) (lf 16174686353)) (node (lf 50033618231379) (lf 9002650696090946486284) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028021) (lf 1062958370958917682) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14295670941) (lf 8043591150937750011934) (lf 14295670941) (lf 14295670941)) (node (lf 8389107741) (lf 1157554856941944858) (lf 8389107741) (lf 8389107741)) (node (lf 14564384921) (lf 9002704740385986658318) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658288700) (lf 8707809069770579001418) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939724) (lf 9371846805035894243374) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125908377247941) (lf 1157536168196784198) (lf 125908377247941) (lf 125908377247941)) (node (lf 6375989279) (lf 7748371185964799000602) (lf 6375989279) (lf 6375989279)) (lf 3522845)) (node (node (lf 97318121824421) (lf 9371900862525073948744) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344827939109294114947084) (lf 8707556831907562078216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250187) (lf 7748524313849688014884) (lf 16846250187) (lf 16846250187)) (lf 3539285)))) (node (node (node (node (lf 1122439) (lf 3211631) (lf 1122439) (lf 1122439)) (node (lf 59926672416781) (lf 8043744299713359953998) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898083468) (lf 891787497708077064) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307497500845) (lf 909818389160411174) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1216014783430656015) (lf 6420178589958019465240) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 135802102669479) (lf 1157559254048997388) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771155) (lf 7231871351402665394188) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775308983) (lf 1126029657402867762) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 117659959279750) (lf 9150566932148176764958) (lf 117659959279750) (lf 117659959279750)) (node (lf 12819325103) (lf 882796797234806822) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139035) (lf 909805195020877838) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056893) (lf 9224480052113669275756) (lf 1056893) (lf 1056893))) (node (node (lf 1319071) (lf 8043618184630142189620) (lf 1319071) (lf 1319071)) (node (lf 963883583378350214) (lf 1157560357721391178) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1827037) (lf 1125984577425653786) (lf 1827037) (lf 1827037)) (lf 3391789))) (node (node (node (lf 1188989886728962057) (lf 3449251) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 103915460010125) (lf 9371927891819419615318) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439662223) (lf 7748524298456525225992) (lf 122609439662223) (lf 122609439662223)) (node (lf 1648386740367212622) (lf 9002902911963730853926) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 44531361898509) (lf 6862900449926877265948) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639129) (lf 945833995731091470) (lf 12416639129) (lf 12416639129)) (node (lf 65427317907527) (lf 9002893890470824935436) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153058410180837560) (lf 9224317900536851087428) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 3959660571) (lf 8855419032465845207080) (lf 3959660571) (lf 3959660571)) (node (lf 96718788214909369626001440) (lf 108862456250418) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224371956382669815962) (lf 108861181181966) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3383707)) (node (node (lf 1026919682631073957) (lf 9371909859828724056118) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 114912455598217) (lf 1157562559563251828) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892581) (lf 129752707727386) (lf 1892581) (lf 1892581)) (lf 3547567))) (node (node (node (lf 7379454317793297612932) (lf 3383707) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7583703085) (lf 725157614459142152) (lf 7583703085) (lf 7583703085)) (node (lf 7583965201) (lf 129751499767816) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 9224471006431507546150) (lf 16846315731) (lf 16846315731))) (node (node (lf 417819) (lf 9150566931048665137180) (lf 417819) (lf 417819)) (node (lf 138001394393243) (lf 88521021210650) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401673) (lf 129751768203276) (lf 5973401673) (lf 5973401673)) (node (lf 138005018534075) (lf 9002956972751445442630) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1286173) (lf 9298239971626505338924) (lf 1286173) (lf 1286173)) (node (lf 9445588753034933305504) (lf 945863684692525124) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353237) (lf 134149948997646) (lf 16980353237) (lf 16980353237)) (lf 3457297)) (node (node (lf 1035927981531660455) (lf 9371909862027747311674) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 129207314800843) (lf 78074452492296) (lf 129207314800843) (lf 129207314800843)) (node (lf 15503777959) (lf 9224119724561060380708) (lf 15503777959) (lf 15503777959)) (lf 3244363))) (node (node (node (lf 112710479126669) (lf 9371765723749927010320) (lf 112710479126669) (lf 112710479126669)) (node (lf 1378133375436881971) (lf 1157560353292206088) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1522266157846528083) (lf 7748326142271943819276) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 134705544077493) (lf 945866977925742642) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 116560313417880) (lf 9371765731446508404766) (lf 116560313417880) (lf 116560313417880)) (node (lf 16980091067) (lf 1157516374705487908) (lf 16980091067) (lf 16980091067)) (node (lf 14564270233) (lf 7453223274187839537166) (lf 14564270233) (lf 14564270233)) (node (lf 139105067245757) (lf 129755928952906) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10551960966121102983182) (lf 8855364992568851546158) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 954875284611965060) (lf 17248600134) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 17114587355) (lf 747682203894595610) (lf 17114587355) (lf 17114587355)) (lf 3490079)) (node (node (lf 97318121808009) (lf 9372062992111659581512) (lf 97318121808009) (lf 97318121808009)) (node (lf 121509793849541) (lf 6125057697579801018376) (lf 121509793849541) (lf 121509793849541)) (node (lf 68726792478797) (lf 9076689887159191650340) (lf 68726792478797) (lf 68726792478797)) (lf 3539291))))) (node (node (node (node (node (lf 9463472261) (lf 3473761) (lf 9463472261) (lf 9463472261)) (node (lf 828755251310133384) (lf 8855392030659290234956) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130305886871693) (lf 90169080578056) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722466349) (lf 9002920925262728740900) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918820095555379332) (lf 9298077826646756917264) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416622757) (lf 1157515273583230988) (lf 12416622757) (lf 12416622757)) (node (lf 133055269994707) (lf 738667308058443788) (lf 133055269994707) (lf 133055269994707)) (node (lf 9298262528114529304756) (lf 1126010965704917042) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14429708441) (lf 7600959365160463040542) (lf 14429708441) (lf 14429708441)) (node (lf 16980091053) (lf 1157536165915082788) (lf 16980091053) (lf 16980091053)) (node (lf 67626341195851) (lf 9224110705267177717774) (lf 67626341195851) (lf 67626341195851)) (node (lf 2089087) (lf 9224434997425697816650) (lf 2089087) (lf 2089087))) (node (node (lf 12819095707) (lf 9298113871936450363438) (lf 12819095707) (lf 12819095707)) (node (lf 47834058006599) (lf 1157540566511796298) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587343) (lf 8707610884998695272474) (lf 17114587343) (lf 17114587343)) (lf 3260709))) (node (node (node (lf 13355835527) (lf 3408241) (lf 13355835527) (lf 13355835527)) (node (lf 90673421238059478307602444) (lf 9371927887421373104206) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 43435743043599) (lf 1098953083654127624) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298240007368015970476) (lf 1107976775717503014) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 113811198713999) (lf 7527091320773662916632) (lf 113811198713999) (lf 113811198713999)) (node (lf 16577388711) (lf 1157515273717448718) (lf 16577388711) (lf 16577388711)) (node (lf 134704470319301) (lf 882782497342373900) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372063017957968363702) (lf 108864805060676) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10330573028833030774792) (lf 9372080983420424912926) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325175) (lf 1157536166049300518) (lf 17114325175) (lf 17114325175)) (node (lf 122610245001371) (lf 1107963581577969678) (lf 122610245001371) (lf 122610245001371)) (lf 2105593)) (node (node (lf 29140078370853) (lf 9372026952319524274228) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453701) (lf 1157559258746617938) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810649) (lf 7748524308352129875994) (lf 1810649) (lf 1810649)) (lf 3309875))) (node (node (node (lf 110512261111943) (lf 3219847) (lf 110512261111943) (lf 110512261111943)) (node (lf 4228243471) (lf 9372026973210245202010) (lf 4228243471) (lf 4228243471)) (node (lf 999913480378695822) (lf 7748542312855034740744) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 7584194641) (lf 9076707902657212792870) (lf 7584194641) (lf 7584194641))) (node (node (lf 82208726765350394861289480) (lf 9371765730346996776988) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416524441) (lf 1062938032275816462) (lf 12416524441) (lf 12416524441)) (node (lf 14564384979) (lf 9076689873965052117004) (lf 14564384979) (lf 14564384979)) (node (lf 68727731871803) (lf 9076897070334237114436) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 50031738740763) (lf 7527082324569524437036) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105535) (lf 141301337702450) (lf 2105535) (lf 2105535)) (node (lf 6241820749) (lf 7748542316153569624078) (lf 6241820749) (lf 6241820749)) (lf 3244301)) (node (node (lf 30239724216359) (lf 9372062982216054931510) (lf 30239724216359) (lf 30239724216359)) (node (lf 972888033719779464) (lf 7305541231908302716936) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1990891) (lf 9224434971037418749978) (lf 1990891) (lf 1990891)) (lf 3293509))) (node (node (node (lf 42333143965709) (lf 9371630615761105649680) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702697) (lf 74770146402312) (lf 11879702697) (lf 11879702697)) (node (lf 14027432137) (lf 9224479997138087886856) (lf 14027432137) (lf 14027432137)) (node (lf 66528305913909) (lf 1062957271447273522) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12147990681) (lf 9372080982320913285148) (lf 12147990681) (lf 12147990681)) (node (lf 1126004373065261210) (lf 1157533966220705818) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973385241) (lf 693632411296284686) (lf 5973385241) (lf 5973385241)) (node (lf 9298289549712696230074) (lf 137452242026566) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478164998020239958042) (lf 9371756733043346669614) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 178126521434181) (lf 1098986069003108385) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376087631) (lf 9224434964440348983310) (lf 6376087631) (lf 6376087631)) (lf 3408153)) (node (node (lf 26940786663461) (lf 9372062984415078187066) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 6051225685288554807304) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 11006263332) (lf 7315742795) (lf 7315742795)) (lf 3162451)))) (node (node (node (node (lf 1155205) (lf 3195235) (lf 1155205) (lf 1155205)) (node (lf 15772115117) (lf 9298140910026889052236) (lf 15772115117) (lf 15772115117)) (node (lf 121509793800333) (lf 747672308289945608) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873069) (lf 9076743930354720194596) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1171471) (lf 9371873810140984098832) (lf 1171471) (lf 1171471)) (node (lf 16443154597) (lf 1157532865769537548) (lf 16443154597) (lf 16443154597)) (node (lf 64327135158341) (lf 7748371178268217606156) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827109511223) (lf 1126015363751493682) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14429708423) (lf 8043708244528061857822) (lf 14429708423) (lf 14429708423)) (node (lf 8523341883) (lf 1157559255659610148) (lf 8523341883) (lf 8523341883)) (node (lf 67626072629275) (lf 7748380186566983991310) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153061709118619870) (lf 129756465823826) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 14966579343) (lf 9371927869829187059758) (lf 14966579343) (lf 14966579343)) (node (lf 179226167328839) (lf 17248632906) (lf 179226167328839) (lf 179226167328839)) (node (lf 778333) (lf 882790193923768346) (lf 778333) (lf 778333)) (lf 3211559))) (node (node (node (lf 1122313) (lf 3277173) (lf 1122313) (lf 1122313)) (node (lf 12684992677) (lf 9298276019115222040654) (lf 12684992677) (lf 12684992677)) (node (lf 6375989263) (lf 7453367386077380771848) (lf 6375989263) (lf 6375989263)) (node (lf 7584178255) (lf 8707745999584586399782) (lf 7584178255) (lf 7584178255))) (node (node (lf 783713206245908614) (lf 9371846792941266337816) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3825639449) (lf 882794047180668942) (lf 3825639449) (lf 3825639449)) (node (lf 16443449557) (lf 9395650572) (lf 16443449557) (lf 16443449557)) (node (lf 9372058511608756486326) (lf 7748542345840383574084) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12416393353) (lf 7600896320263237877800) (lf 12416393353) (lf 12416393353)) (node (lf 9371806279240076607646) (lf 1157559255793827878) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003407855771) (lf 7748515294555805351950) (lf 138003407855771) (lf 138003407855771)) (lf 3318163)) (node (node (lf 160532187676709) (lf 8043618185729653817398) (lf 160532187676709) (lf 160532187676709)) (node (lf 48933166948361) (lf 17248977012) (lf 48933166948361) (lf 48933166948361)) (node (lf 1777873) (lf 9224263834251578359834) (lf 1777873) (lf 1777873)) (lf 3350935))) (node (node (node (lf 110512261111941) (lf 3375485) (lf 110512261111941) (lf 110512261111941)) (node (lf 11745419407) (lf 9372081028500401651824) (lf 11745419407) (lf 11745419407)) (node (lf 5436465225) (lf 9076707886164538376200) (lf 5436465225) (lf 5436465225)) (node (lf 140753663295664) (lf 9002956955159259398182) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 79724190736521) (lf 7527172387765978988572) (lf 79724190736521) (lf 79724190736521)) (node (lf 67624059232307) (lf 1157559254183215118) (lf 67624059232307) (lf 67624059232307)) (node (lf 14967038163) (lf 9002920912068589207564) (lf 14967038163) (lf 14967038163)) (node (lf 13946306041455445884986) (lf 111063962566726) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 120409073885339) (lf 8043618180232095678508) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105533) (lf 141303082745906) (lf 2105533) (lf 2105533)) (node (lf 6241755165) (lf 9076707889463073259534) (lf 6241755165) (lf 6241755165)) (lf 3211535)) (node (node (lf 161631833538599) (lf 9298086856935755857978) (lf 161631833538599) (lf 161631833538599)) (node (lf 58829174317131) (lf 9002641686692668473352) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906676901) (lf 747687701452734500) (lf 15906676901) (lf 15906676901)) (lf 3227975))) (node (node (node (lf 1207006483456327693) (lf 7379409277394614468624) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 11879686289) (lf 891787501667663880) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 7305550241306580729868) (lf 16174948497) (lf 16174948497)) (node (lf 1675405039931916340) (lf 909835981346619442) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 14295670937) (lf 7379481342685233922078) (lf 14295670937) (lf 14295670937)) (node (lf 8389107765) (lf 10805788698) (lf 8389107765) (lf 8389107765)) (node (lf 14564384981) (lf 7748326143371455447054) (lf 14564384981) (lf 14564384981)) (node (lf 68727732084829) (lf 9224471024023693590598) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14832345243) (lf 8043618181331607306286) (lf 14832345243) (lf 14832345243)) (node (lf 112713432342661) (lf 1157560357318737988) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604055) (lf 738675004639838234) (lf 8523604055) (lf 8523604055)) (lf 3391773)) (node (node (lf 26940786647049) (lf 9371864833728054919240) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710733) (lf 7305604282303086018568) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846266603) (lf 7748515306650433257508) (lf 16846266603) (lf 16846266603)) (lf 3293523)))) (node (node (node (node (lf 1613957) (lf 3342691) (lf 1613957) (lf 1613957)) (node (lf 15704998060) (lf 9298276018015710412876) (lf 15704998060) (lf 15704998060)) (node (lf 8707800064226900869260) (lf 9002758780282980319240) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057627309) (lf 9224434976534976888868) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 43433863667727) (lf 9372080975723843518480) (lf 43433863667727) (lf 43433863667727)) (node (lf 65425170161715) (lf 10805673996) (lf 65425170161715) (lf 65425170161715)) (node (lf 12544308438262711230546) (lf 9076536751577721241612) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1684415537855774774) (lf 16778215474) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 117658348617862) (lf 8043735266125826129950) (lf 117658348617862) (lf 117658348617862)) (node (lf 8523341871) (lf 91270270042150) (lf 8523341871) (lf 8523341871)) (node (lf 121510733439131) (lf 9224119712466432475150) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153061708849987774) (lf 135255768875116) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 270365) (lf 9372062977818008420398) (lf 270365) (lf 270365)) (node (lf 127008023060679) (lf 1157559258209747018) (lf 127008023060679) (lf 127008023060679)) (node (lf 729169) (lf 10335174682) (lf 729169) (lf 729169)) (lf 3424553))) (node (node (node (lf 40134926082057) (lf 3277175) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906349229) (lf 9372062998708729348180) (lf 15906349229) (lf 15906349229)) (node (lf 122609439695047) (lf 9002893888271801679880) (lf 122609439695047) (lf 122609439695047)) (node (lf 7583948847) (lf 7748524314949199642662) (lf 7583948847) (lf 7583948847))) (node (node (lf 1187857) (lf 9372062965723380514840) (lf 1187857) (lf 1187857)) (node (lf 8120639513) (lf 891790800202547214) (lf 8120639513) (lf 8120639513)) (node (lf 1761367) (lf 7305793435686459179020) (lf 1761367) (lf 1761367)) (node (lf 136905641107641) (lf 115461874925636) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2080612379) (lf 9298077839840896450600) (lf 2080612379) (lf 2080612379)) (node (lf 499769) (lf 107762944606258) (lf 499769) (lf 499769)) (node (lf 9224371956933029675162) (lf 9224254820455253835790) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3482023)) (node (node (lf 125905424130181) (lf 8855364996966898057270) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912455614661) (lf 1157560360003092588) (lf 114912455614661) (lf 114912455614661)) (node (lf 1712289) (lf 8707809043382299934746) (lf 1712289) (lf 1712289)) (lf 3473729))) (node (node (node (lf 6198790635083801870468) (lf 3506557) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288719377) (lf 2105377) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 9002956938666584981512) (lf 5436448785) (lf 5436448785)) (node (lf 16443662547) (lf 135251071254566) (lf 16443662547) (lf 16443662547))) (node (node (lf 7674638256168252850316) (lf 9371873816738053865500) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11585104751533025091610) (lf 1157515274522755098) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16577650887) (lf 8707809035685718540300) (lf 16577650887) (lf 16577650887)) (node (lf 139105067229371) (lf 9224281872839343685702) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 981886983952629915) (lf 9371864818334892130348) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1450145) (lf 141303753916466) (lf 1450145) (lf 1450145)) (node (lf 16980353243) (lf 9002956941965119864846) (lf 16980353243) (lf 16980353243)) (lf 3375377)) (node (node (lf 127004935774343) (lf 9298113878533520130106) (lf 127004935774343) (lf 127004935774343)) (node (lf 1486246157188956235) (lf 7231763262812585050120) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1099008066820014244) (lf 7748380198661611896868) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3539273))) (node (node (node (lf 95117487743109) (lf 7379472327789397770256) (lf 95117487743109) (lf 95117487743109)) (node (lf 3691421747) (lf 17248092168) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 693631311784656908) (lf 5839167571) (lf 5839167571)) (node (lf 136905641205973) (lf 1098987168514752562) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14295670917) (lf 7527091324072197799966) (lf 14295670917) (lf 14295670917)) (node (lf 12685107381) (lf 1157559254988521498) (lf 12685107381) (lf 12685107381)) (node (lf 14564368585) (lf 738668407570071566) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672121417788) (lf 9002956974950468698186) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1302559) (lf 8855355985369596788782) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 945864784204152902) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523603999) (lf 90170288537626) (lf 8523603999) (lf 8523603999)) (lf 3359007)) (node (node (lf 101716168335525) (lf 9371909869724328706120) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912724082885) (lf 9002704737087451774984) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056427) (lf 108862657576996) (lf 2056427) (lf 2056427)) (lf 3359063)))) (node (node (node (node (lf 11208302727) (lf 3244399) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723173) (lf 8855401038958056620110) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695823) (lf 909801896485994504) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 945847186716246054) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1216014783430770703) (lf 7600770210677578252312) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16577405111) (lf 1107962482805096460) (lf 16577405111) (lf 16577405111)) (node (lf 14564368595) (lf 7748380185467472363532) (lf 14564368595) (lf 14564368595)) (node (lf 135805995245751) (lf 1126034055449444402) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1253401) (lf 9298140884738121613342) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 882796795087323174) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066955) (lf 945833992576712718) (lf 122610245066955) (lf 122610245066955)) (lf 1056889)) (node (node (lf 1319069) (lf 9371846808334429126708) (lf 1319069) (lf 1319069)) (node (lf 1035941177416278150) (lf 1157562556744679498) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1827033) (lf 107762474844186) (lf 1827033) (lf 1827033)) (lf 3457325))) (node (node (node (lf 84122371432583) (lf 3473785) (lf 84122371432583) (lf 84122371432583)) (node (lf 130303739076749) (lf 9372026971011221946454) (lf 130303739076749) (lf 130303739076749)) (node (lf 999913480378728646) (lf 108860778528776) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1648386740367212590) (lf 7748542329347709157414) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 26939175854089) (lf 8043492070646436053020) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622839) (lf 1157540562485264398) (lf 16711622839) (lf 16711622839)) (node (lf 12617996333166656897094) (lf 7453376395475658784780) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 2056315) (lf 129755526299716) (lf 2056315) (lf 2056315))) (node (node (lf 6107144219) (lf 9372026945722454507560) (lf 6107144219) (lf 6107144219)) (node (lf 1564861) (lf 141300532297778) (lf 1564861) (lf 1564861)) (node (lf 6241869909) (lf 8707754993589701623822) (lf 6241869909) (lf 6241869909)) (lf 3178761)) (node (node (lf 1026915284316102788) (lf 8855419040162426601526) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 119310502109321) (lf 1157562559697469558) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925349) (lf 134150754304026) (lf 1925349) (lf 1925349)) (lf 3178821))) (node (node (node (lf 7379454317793767399558) (lf 3539327) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3288670225) (lf 1157503178686709768) (lf 3288670225) (lf 3288670225)) (node (lf 14027448525) (lf 134149546344456) (lf 14027448525) (lf 14027448525)) (node (lf 1126035163149394130) (lf 891820483057057842) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 679963) (lf 9298140883638609985564) (lf 679963) (lf 679963)) (node (lf 12819325083) (lf 141297579343898) (lf 12819325083) (lf 12819325083)) (node (lf 8120901719) (lf 134149814779916) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034555501134042) (lf 9224317901636362715206) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 33537051025421) (lf 9372026947921477763116) (lf 33537051025421) (lf 33537051025421)) (node (lf 1613893) (lf 1157540566109143108) (lf 1613893) (lf 1613893)) (node (lf 14832803997) (lf 135249460641806) (lf 14832803997) (lf 14832803997)) (lf 3490065)) (node (node (lf 1035923583082487942) (lf 8855419042361449857082) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 119860593524939) (lf 8707502788712033533960) (lf 119860593524939) (lf 119860593524939)) (node (lf 135255433986214) (lf 882795691481907236) (lf 135255433986214) (lf 135255433986214)) (lf 3260747))) (node (node (node (lf 112711552868493) (lf 8043618164838932889616) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 1157503178955145228) (lf 1482805) (lf 1482805)) (node (lf 120410953392339) (lf 84671790792716) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040563618513108) (lf 13556596786) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 116560313385092) (lf 8043618172535514284062) (lf 116560313385092) (lf 116560313385092)) (node (lf 12685058221) (lf 90170758414372) (lf 12685058221) (lf 12685058221)) (node (lf 16711884953) (lf 7748371179367729233934) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345131196) (lf 134153975529546) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10551960982613844549658) (lf 9150512897748741242926) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1026932878649892996) (lf 1157559257941311558) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 14967070879) (lf 7231871359099246788634) (lf 14967070879) (lf 14967070879)) (lf 3522847)) (node (node (lf 101716168319113) (lf 9372081006510169096264) (lf 101716168319113) (lf 101716168319113)) (node (lf 130305886871749) (lf 738665109035188232) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792478765) (lf 9224263839749136498724) (lf 68726792478765) (lf 68726792478765)) (lf 3318163))))) (node (node (node (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (node (lf 828759099802173576) (lf 8855401037858544992332) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 130306155323589) (lf 8707601867903835865096) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 9076707901557701165092) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891648401540) (lf 9371864802941729341456) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702591025317) (lf 88520081686540) (lf 134702591025317) (lf 134702591025317)) (node (lf 133055538430163) (lf 7231862344203410636812) (lf 133055538430163) (lf 133055538430163)) (node (lf 9298276040562678857908) (lf 14093533234) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12282175623) (lf 8043681222930297585694) (lf 12282175623) (lf 12282175623)) (node (lf 4228341815) (lf 1157540563961659428) (lf 4228341815) (lf 4228341815)) (node (lf 67626072694859) (lf 7231871352502177021966) (lf 67626072694859) (lf 67626072694859)) (node (lf 8523833463) (lf 9076897073632771997770) (lf 8523833463) (lf 8523833463))) (node (node (lf 14966579355) (lf 9371900848231422787630) (lf 14966579355) (lf 14966579355)) (node (lf 1468220762757857351) (lf 13556596769) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14966972575) (lf 9002758790178584969242) (lf 14966972575) (lf 14966972575)) (lf 3309861))) (node (node (node (lf 1368199) (lf 3441009) (lf 1368199) (lf 1368199)) (node (lf 11879686309) (lf 9150666037728258162766) (lf 11879686309) (lf 11879686309)) (node (lf 5302214671) (lf 1107960283043086344) (lf 5302214671) (lf 5302214671)) (node (lf 9298226494919463764140) (lf 1125991174495420454) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 113810124955783) (lf 9371765728147973521432) (lf 113810124955783) (lf 113810124955783)) (node (lf 1107989974287311014) (lf 1157516373229092878) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14295916741) (lf 891789696731332620) (lf 14295916741) (lf 14295916741)) (node (lf 9372063017957968232630) (lf 8707755023276515573828) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1253513) (lf 7600842277067709333544) (lf 1253513) (lf 1253513)) (node (lf 12819226783) (lf 1157540564095877158) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356763) (lf 1125977980355887118) (lf 138003676356763) (lf 138003676356763)) (lf 2105585)) (node (node (lf 1315079681447624741) (lf 9372062981116543303732) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 48933166964805) (lf 1157560358258262098) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810641) (lf 108861986488346) (lf 1810641) (lf 1810641)) (lf 3326259))) (node (node (node (lf 84122371432581) (lf 3244411) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879702695) (lf 9372063002007264231514) (lf 11879702695) (lf 11879702695)) (node (lf 999912930287337614) (lf 111059801817096) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132188794928) (lf 9224281855247157641254) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 82209907429036952849072140) (lf 8043618171436002656284) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622825) (lf 1157554856136638478) (lf 16711622825) (lf 16711622825)) (node (lf 14564384967) (lf 9224263826554996965388) (lf 14564384967) (lf 14564384967)) (node (lf 69827243630651) (lf 9224471022924181962820) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 6107389979) (lf 8855247897879028072492) (lf 6107389979) (lf 6107389979)) (node (lf 1548473) (lf 1318962) (lf 1548473) (lf 1548473)) (node (lf 8389369941) (lf 111060204470286) (lf 8389369941) (lf 8389369941)) (lf 3293453)) (node (node (lf 1324087980348211239) (lf 9372080996614564446262) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 972891882211819656) (lf 7453115184498247565320) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 133056612319460) (lf 9076897047244492931098) (lf 133056612319460) (lf 133056612319460)) (lf 3342661))) (node (node (node (lf 42334217707533) (lf 7379400270195359711248) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702673) (lf 88519813251080) (lf 11879702673) (lf 11879702673)) (node (lf 16174948557) (lf 6051171644292049518604) (lf 16174948557) (lf 16174948557)) (node (lf 68727329169461) (lf 1098986069003108402) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295474329) (lf 8043537107742221467678) (lf 14295474329) (lf 14295474329)) (node (lf 4094124061) (lf 1157536165243994138) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 7231817309306648477710) (lf 8120901705) (lf 8120901705)) (node (lf 9372076526007534436538) (lf 9003074066341757288518) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 85837127663781805736280076) (lf 7600878309163263246382) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 178126521466949) (lf 1098986069875916868) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523604059) (lf 9076897040647423164430) (lf 8523604059) (lf 8523604059)) (lf 3424537)) (node (node (lf 31338833174565) (lf 9372080998813587701818) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388921869) (lf 6125012661583527231496) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007723) (lf 1125990074983792676) (lf 1007723) (lf 1007723)) (lf 3195219)))) (node (node (node (node (lf 11074117765) (lf 3228003) (lf 11074117765) (lf 11074117765)) (node (lf 12483674284) (lf 9150666036628746534988) (lf 12483674284) (lf 12483674284)) (node (lf 130305886822541) (lf 7231871349203642138632) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 9224317882944665042980) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25840603766799) (lf 9372026932528314974224) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098981675520925860) (lf 1157536164304470028) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327403610181) (lf 90169349013516) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440148023) (lf 15838576690) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14429905055) (lf 8855364983772758523934) (lf 14429905055) (lf 14429905055)) (node (lf 4228309023) (lf 1157560355171254308) (lf 4228309023) (lf 4228309023)) (node (lf 104575551798932480008470554) (lf 91268994875406) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153061709118619838) (lf 134154512400466) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 8191210140627843104910) (lf 9150666020136072118318) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 118211393167559) (lf 1157554860163170378) (lf 118211393167559) (lf 118211393167559)) (node (lf 778329) (lf 891797393312727066) (lf 778329) (lf 778329)) (lf 3227943))) (node (node (node (lf 22541666230281) (lf 3309941) (lf 22541666230281) (lf 22541666230281)) (node (lf 11611185293) (lf 9372062995410194464846) (lf 11611185293) (lf 11611185293)) (node (lf 114912858300615) (lf 7748515291257270468616) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584178223) (lf 9002893904764476096550) (lf 7584178223) (lf 7584178223))) (node (node (lf 927828394321764486) (lf 9371873814539030609944) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8120639541) (lf 1157532865903755278) (lf 8120639541) (lf 8120639541)) (node (lf 14832804037) (lf 1062926485121548300) (lf 14832804037) (lf 14832804037)) (node (lf 2039929) (lf 111063828348996) (lf 2039929) (lf 2039929))) (node (node (lf 14564139161) (lf 8043618178033072422952) (lf 14564139161) (lf 14564139161)) (node (lf 516157) (lf 1157560355305472038) (lf 516157) (lf 516157)) (node (lf 138003407790235) (lf 107761669537806) (lf 138003407790235) (lf 138003407790235)) (lf 3350935)) (node (node (lf 99517413531813) (lf 9371846809433940754486) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101460473106039095364) (lf 17248993398) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2105561) (lf 111061009776666) (lf 2105561) (lf 2105561)) (lf 3375425))) (node (node (node (lf 110511187435657) (lf 3391869) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819226767) (lf 9372081032898448162936) (lf 12819226767) (lf 12819226767)) (node (lf 7583965263) (lf 9224281838754483224584) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011597390000) (lf 9224317884044176670758) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 97316511015053) (lf 9371846795140289593372) (lf 97316511015053) (lf 97316511015053)) (node (lf 67624193450035) (lf 1157560353694859278) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804116164807) (lf 9076707888363561631756) (lf 135804116164807) (lf 135804116164807)) (node (lf 13946297033705294348346) (lf 8707773038774536716358) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 120409073901723) (lf 7527172396562072010796) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515697) (lf 134151224066098) (lf 1515697) (lf 1515697)) (node (lf 8389369885) (lf 9224281842053018107918) (lf 8389369885) (lf 8389369885)) (lf 3244303)) (node (node (lf 100617059377319) (lf 9371873833230728282170) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328519692063703115) (lf 5682236760618164142088) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16443547845) (lf 7231871364596804927524) (lf 16443547845) (lf 16443547845)) (lf 3293511))) (node (node (node (lf 1207006484530069517) (lf 7600770206279531741200) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11879653521) (lf 1157533965012746248) (lf 11879653521) (lf 11879653521)) (node (lf 8855378520966094717072) (lf 7748272099076415275020) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1675407238955171892) (lf 945864778902454322) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 12147990661) (lf 7600842271570151194654) (lf 12147990661) (lf 12147990661)) (node (lf 4094009373) (lf 10335821850) (lf 4094009373) (lf 4094009373)) (node (lf 14564384969) (lf 84671925010446) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084797) (lf 9224480031222948347974) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12684861581) (lf 7600959373956556062766) (lf 12684861581) (lf 12684861581)) (node (lf 117111478853765) (lf 1157562556342026308) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376054815) (lf 7231862351899992031258) (lf 6376054815) (lf 6376054815)) (lf 3473693)) (node (node (lf 10920724719606218145800) (lf 8855365006862502707272) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 59928551661581) (lf 7748326140072920563720) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 107763145932836) (lf 15906726091) (lf 15906726091)) (lf 3391829)))) (node (node (node (node (lf 13221798021) (lf 3178861) (lf 13221798021) (lf 13221798021)) (node (lf 15704998062) (lf 9372062994310682837068) (lf 15704998062) (lf 15704998062)) (node (lf 8707854109071898132620) (lf 9224119709167897591816) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 882796790993535014) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1215997190170869775) (lf 8043483061248158040088) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 65424633258023) (lf 17248124940) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308438262711230532) (lf 9224110704167666089996) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140204444672215) (lf 1099008059235991602) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 117659959279768) (lf 8043744273325080887326) (lf 117659959279768) (lf 117659959279768)) (node (lf 8523341855) (lf 141298384650278) (lf 8523341855) (lf 8523341855)) (node (lf 138003542139083) (lf 882783596854001678) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105473) (lf 137454792163436) (lf 2105473) (lf 2105473))) (node (node (lf 270361) (lf 9372080992216517935150) (lf 270361) (lf 270361)) (node (lf 127007083520135) (lf 1107996566926999585) (lf 127007083520135) (lf 127007083520135)) (node (lf 663585) (lf 1062934181702942746) (lf 663585) (lf 663585)) (lf 3457321))) (node (node (node (lf 1188989885655154697) (lf 3408249) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 15906218125) (lf 9372081013107238862932) (lf 15906218125) (lf 15906218125)) (node (lf 113813078204559) (lf 9076680864566774104072) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523702319) (lf 108862791794726) (lf 8523702319) (lf 8523702319))) (node (node (lf 9346855575561) (lf 9372080980121890029592) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639157) (lf 1157533965415399438) (lf 12416639157) (lf 12416639157)) (node (lf 65426915254343) (lf 7748515293456293724172) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445854497302812229816) (lf 8707809066472044118084) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 32437673631771) (lf 9371864816135868874792) (lf 32437673631771) (lf 32437673631771)) (node (lf 499745) (lf 107760797122610) (lf 499745) (lf 499745)) (node (lf 9224371956933029609626) (lf 7453376396575170412558) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3514795)) (node (node (lf 125906229502117) (lf 9150512902146787754038) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502125765) (lf 1157562559026380908) (lf 119310502125765) (lf 119310502125765)) (node (lf 9445732885817342951584) (lf 9076743924857162055706) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3506497))) (node (node (node (lf 7379382255801213173892) (lf 3539325) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288703017) (lf 141303619682337) (lf 3288703017) (lf 3288703017)) (node (lf 7583965257) (lf 9076743914961557405704) (lf 7583965257) (lf 7583965257)) (node (lf 16846348531) (lf 137450094542886) (lf 16846348531) (lf 16846348531))) (node (node (lf 7674638256168252850312) (lf 9371909845535072895004) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107355) (lf 747686059164614682) (lf 12685107355) (lf 12685107355)) (node (lf 9076798002144061571270) (lf 9002956940865608237068) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067032763) (lf 115462009143366) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 119859250954395) (lf 8855419034664868462636) (lf 119859250954395) (lf 119859250954395)) (node (lf 2105521) (lf 137449758998578) (lf 2105521) (lf 2105521)) (node (lf 14832853149) (lf 9224317870850037137422) (lf 14832853149) (lf 14832853149)) (lf 3408145)) (node (node (lf 127005875364007) (lf 8043744288718243676218) (lf 127005875364007) (lf 127005875364007)) (node (lf 1486246157188972619) (lf 7453124191697502322696) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16577781959) (lf 8707610890496253411364) (lf 16577781959) (lf 16577781959)) (lf 3162443))) (node (node (node (lf 112709673787525) (lf 7379481334988652527632) (lf 112709673787525) (lf 112709673787525)) (node (lf 3959857203) (lf 1157554855733985288) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 7305604284502109274124) (lf 6107603027) (lf 6107603027)) (node (lf 136905641074869) (lf 1107994367903711282) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 98966516727940) (lf 8043600158137004769310) (lf 98966516727940) (lf 98966516727940)) (node (lf 12685107373) (lf 1157562553523453978) (lf 12685107373) (lf 12685107373)) (node (lf 16711885013) (lf 7231862345302922264590) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792886373586534460) (lf 9076743951245441122378) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 34636696870927) (lf 9298077843139431333934) (lf 34636696870927) (lf 34636696870927)) (node (lf 125907840311429) (lf 1157540566243360838) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967070935) (lf 9076536759274302636058) (lf 14967070935) (lf 14967070935)) (lf 3408159)) (node (node (lf 97318121824393) (lf 9372026963314640552008) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306155323595) (lf 9076491713382424199176) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925323) (lf 8707755005684329529380) (lf 1925323) (lf 1925323)) (lf 3424599)))) (node (node (node (node (lf 13355786375) (lf 3260783) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 9298122896727891165262) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523139655) (lf 945830694041829384) (lf 44535523139655) (lf 44535523139655)) (node (lf 9298240007368016167116) (lf 11140481062) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 87420906365063) (lf 8043492068447412797464) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819292327) (lf 725164211931660302) (lf 12819292327) (lf 12819292327)) (node (lf 121510330785989) (lf 91268860657676) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204310323383) (lf 1126035154961088562) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1261038684137005064) (lf 9371927861033094037534) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 17114325179) (lf 1157532867514368038) (lf 17114325179) (lf 17114325179)) (node (lf 138003676356819) (lf 9529868302) (lf 138003676356819) (lf 138003676356819)) (lf 1056881)) (node (node (lf 1319065) (lf 9371864822732938641460) (lf 1319065) (lf 1319065)) (node (lf 1035945575462789254) (lf 14094180434) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1827025) (lf 8707745992987516633114) (lf 1827025) (lf 1827025)) (lf 3506477))) (node (node (node (lf 92918464454791) (lf 3506553) (lf 92918464454791) (lf 92918464454791)) (node (lf 8707709976289488437388) (lf 9372062999808240975958) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8191291231262545068174) (lf 9002902895471056437256) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1648379043382935598) (lf 111061815083046) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 44531361898505) (lf 9371657643955939688476) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416622761) (lf 10805690382) (lf 12416622761) (lf 12416622761)) (node (lf 12618104422856315822162) (lf 7748524300655548481548) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69827377979483) (lf 134153572876356) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 50031738724379) (lf 9298275998224501112872) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564857) (lf 111061479538738) (lf 1564857) (lf 1564857)) (node (lf 6241869901) (lf 9002902898769591320590) (lf 6241869901) (lf 6241869901)) (lf 3211529)) (node (node (lf 1026919682362613892) (lf 9371927874227233570870) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 972891882211819716) (lf 6051162634893771505672) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1990885) (lf 135250265948186) (lf 1990885) (lf 1990885)) (lf 3195205))) (node (node (node (lf 7379454317793767399556) (lf 5829855753602429288464) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7583703081) (lf 725164211529007112) (lf 7583703081) (lf 7583703081)) (node (lf 14027448521) (lf 137448081276936) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 909834881834975282) (lf 2007157) (lf 2007157))) (node (node (lf 679987) (lf 9371927859933582409756) (lf 679987) (lf 679987)) (node (lf 16845889723) (lf 882794047985975322) (lf 16845889723) (lf 16845889723)) (node (lf 5973401625) (lf 137448349712396) (lf 5973401625) (lf 5973401625)) (node (lf 9372081034555501134010) (lf 129755660517446) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 51129237069837) (lf 9372062976718496792620) (lf 51129237069837) (lf 51129237069837)) (node (lf 46734412161093) (lf 13154656324) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353229) (lf 137448483930126) (lf 16980353229) (lf 16980353229)) (lf 3358995)) (node (node (lf 1035927981128999046) (lf 9150566947541339553850) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128656686547147) (lf 9002650693891923230728) (lf 128656686547147) (lf 128656686547147)) (node (lf 1925227) (lf 891802890870865956) (lf 1925227) (lf 1925227)) (lf 3293515))) (node (node (node (lf 112711552835717) (lf 7527172381168909221904) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538661834789) (lf 725164211797442572) (lf 33538661834789) (lf 33538661834789)) (node (lf 133605092925651) (lf 8707556834106585333772) (lf 133605092925651) (lf 133605092925651)) (node (lf 9298276040563618513076) (lf 1062960569982206002) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 116560313417860) (lf 9297996769550045495326) (lf 116560313417860) (lf 116560313417860)) (node (lf 12685058205) (lf 141298250432548) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 90169483231246) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 135253487173706) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614550798350) (lf 9298086850338686091310) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1026937276696404100) (lf 1107994370789785670) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 14967038159) (lf 7305658335394219212826) (lf 14967038159) (lf 14967038159)) (lf 3178789)) (node (node (lf 6789194545579406164104) (lf 8043708269816829296716) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 112713566560397) (lf 7305649318299359805448) (lf 112713566560397) (lf 112713566560397)) (node (lf 59930564993069) (lf 7748542328248197529636) (lf 59930564993069) (lf 59930564993069)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p29977 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1acc331899908fe29d42cb887b005e03b445345978b660d641ab900888ff1c8439389c304be1c944e282b30bf21c5c01681f10f2a1e5c3998735104e1da4323859708ae116c09289af10f6013c45343958e2e1c8c39089c70e4a2714238878912560acc7e0900713721c9c4e1825f0be2187c2fc85b30b5e165426e84e70c8e26ec4d7882708fe0da439985c70f2a0e540f8802d0781402e39087271386097c39289c505661c8c2f8861f0c4217e438b85b306b20d5c41c883d0e661cd441387970c8e07c422d802d10f6402603e80d89f83198427185470d6612547e08836a00f1c9c39185f10c3e0f9431082190e421c944e289c7137212a42538bad16c2198c802d00106cd400e2dc880b0e521dfc0d650018f8e3ffe7b781ac8f131e247b1c6551ec53ff67c581ca9ff31e1c3e2c7fd0f891e2639087270e4617c431083531ffa3fe2397cb0916c2069c3c4872f06cd3ff63908725138a1c8c4e38ffb8cc62eb27fccfb713313fde41d8852809b013402980fc9feb01147f9c04d00053fc65d88fef971a141c5d04fed86c61ef62dc87bd1fd721044054fe98cc60a3c4cc4fe7869a0d141cb82e49f07196c7c14fe588462e0a7f1cba301be2d327f0c18302a53f7e2d985af002200141e4473d90821cf27eec48701e2054a7c1c7230e421b7429683968f271e4c7c1838a9fb713441d04fd980520e827ebc28d0cfd3f5639387230be2187a7e9c26b035e07fa7e8c71d09ba158c2cc4fc788ca3f1a29ec53d02d13efe103820504d63efa7e7c5a108891ea61a285a1031d0a0e3d48282920b2414299489b8126024444d4fc786d20f02546c45f0af23f347e385b707b213d41c04a8b95162a341ad464f8e4e193a7e6c5510aa60e02451c3d9087d227644e808f11453f2e3d8833a9f8f117c7e385b6920b120c242865b0a6d23b64828093012223b2482c905011e25ba7e4c1af04113f1e1db843e8d570e4c00146a78d4e170c3554fc58e72202229ec5990eda214440044738a7a11ca110c33b04421ec43cdc8510f3511ce2b184729f8706742b0808102e511ce26c84730b32124c4008fc190a21fba7dfc5d10381216642d88589f7b081c01583c69f4317b4313479d9f421e72541ca8515060d6a588cb1116260d6a7ddc6570b8d3ee62fa85c69f6f06bc17e828e9f6b0bf4135835a9f6717342e984109f630da41e44faf8bda171a7d6c55f0e053eae01580029f530a140fa81be90971ff44254ae58b722b940e44fa79e4a1f627cfc2f31f3d3e963c7874f90661d3a7d1c5f707c53e86414876e9f3f1c6c2a7833b02d21ec4428876c9f3b129c2434f9b90a220927ccc833108d3e5e11780829f2b216c3fa48179082205a7c9c28d03813e4639387230e4228c43198a289f1f16cc2d4801b0006002c002841a8e5719643954f7f9efe0e223e7c7fd0f9d3e360e481ab1f173dc43c5472f8e5e1f1a7c4cf5307113e1e39787929f0b1e4c1c68f838e5e1f423a6c8450e993e06268802902353de62128f789eff1f3c3fe87909efb002c0014f7b8026000a7bcc5e51ebb3d742dc47db90661f6a1cbc7230e4217d41cb86dd0cb63dd67ba8f7795d2036c5a24f7581be3dca56ecb410a122b727b7c72f0f112b5606e8ad493ab1c9c39189d4872f3dbc1cb8b451ee7037456e4f1f8e4e1c8c78f4f6f872e2a224dac6390c6626d27b5c01b00051fb63fe87ec9e8f019c54c4f238b7220443f5c8210fd53c7e118862095e716e4572c78d108a20324eac3fd0c3d274e392872313a6198c4ea4a8981be3c7a4a2c24303990e5e27f81c306a60d1432d8529072e1cac15389451e8e3dcc2f4872d01b63c84572494583860d141a9872b054e13fc5a085e91e8e1cb4791480f8022000a395c7250e423cfa1cbc5f50e4614a427f87270b7625145a085e9072e2d3430f83e51ecd0e5e5a085e90b7613fc54485b9101e3da439583e507d21f6c59c8f2300220df41cb800295132d042f48a89128f0fb47b349458bea196c29484ff03862bcc2fc8945128e036c5738a8f15013d8600980fe951f0fb47b449499e4a1e824a3c5bb0b6616a41ab83451ede003c1178411037a084c12985bb0b6616bc253800306fe011401283c6928b16ec1a9834d1ec60a3c4a28f731ed216ec1f283e901b63d8457049458b520d641a68173175a25147b483ed07d23dac54649458bf20d341ab823f0b5216cc20b87270e462c14547821f050225144a3860112912bce5798f7381b62b9a7b8c8410efd2bce2dd87270e4617a47b383e50c3e2bca7b7c357068a003c11780870426094c050800295e7036c5794f6d90821d0a7b5c015094e03fa7b4c5e51ecf1cb41ea4f659e4e1f6a7b1c7250e4612a433e47a390421e8a7b0c011094e0e02348c69113293d7e348868f145d3d764098f5b07ad3d367a683629eb71ff43ef472d8fbe16e439688129eb300940014f5788463d561eb838d1ea73ccc3ec4f5187d23d3e1ea83671e9b1f5c7a5c8410f793d263928721099e1a8a7a3c02909a212147a2c1191e8703ac0014f418522073279fc4d30d453cf601080029e77001479cc01900053cde2dc838d1e6b2034799c8450f953cc63958f2f901e16e2796cb7d08462e52795c4d109113ca6302860714853c9e419880e9e4b21143c64f2396822cf42f48f2188460f5a78fc0db15d13c7606f82a5164d) (q (ReplayFast.packedGroup 6 0x1a0413e87230e4e0e5410c87210e4a285c50c8bad0cc21a1c7ea85cb161240145b046878e461c9c11883948d031c8c3908725142e28644cf83b31ff518a601180028c4b0d8c7fc81a887671c9c39287230b9219fc2e2861e872b18a42de8624867313ac3b4428390521f4a0f8c6870b7e1a020bcc00b0411059e1ab83530402081c03cc0091e7101463908727138601444d784570e4a271439189c700f2252c301871704b6191c41387330ece059c45382b5032e139c09040798e421c9c4e183390e46271c3c487210e4a27140b388a7056a065c02889af09ce1c9c4e1817900f201f443d8261137e0e5203cc1790e421c944e28723138e01e4331899902ce229c15a8727138601444d784e708ae0ce42d985a906ae0d3420d823f06ba068c0d783b312561f5412f81f10e721e6203cc7210e4a27140b388a7056a1cbc39389c300a226bc273845706721c8c4e387170b6616a45d986b30c0220f44d987350fa605e41d9807906ba106a0bcc72102ce229c02889af005a00c42cb887a82cf05e43908725138a01444d784e706721c8c4e3871706ae0d344dc883901da039c4cc88c505da0abc3598167106e08fc39881a3050520e60bc87210e4a27143918839138d26e639781790e421c9c4e18725138a0ce439189c71296180c5d988398cc603b44cc407980c21c8439389c30e4a271402889af09ce115c38b82b50d6620e43998167032e1d64462807910f60984065416780c21c8439389c30e4a271402889af09ce1c8c4e387170ed2059c300887b00fa26ca397c65f02f2122c390872713861c944e28051135e139c19c8723138e16cc2d48bab0c0618044a589b31372106c030807d010221ec462816705660abc4958999035e1cba4dcc4b102f31c8439289c500a21c8c4e389b90cc205e400a837f0b9e2eb20bcc721137216a42d983390e421c8c4e38727138601444d788fb1366106c0308725138a0d5c1a98bab0c06252c03e807f010221ec462817905660ad4157892b114e26640d782090086000a47dc60106be2d8a028c3390e421c944e2872713861c8c4e385b30b5e014401688fb1366180480a89b90cc22ecc1e490198b9e405e00a8380a02b014401685b30b5e0f1c80a836f1fa54056390872713861c8c4e388fb13661804028802d067216cc2d7835906ae0f04014901501b22a6443d8065000603c44625015801a014401685af0b663f4c1e048fb80a200b419c85b30b5e16a447d83691f8e106c807c00d1fa523ee390872713861c944e288fb12560acc028802d06721c8c4e387170b6616bc2d489b90cc2138c2a386b3106e1cc43f7900f0c06252c24b835d08360f04809c07f1fa700a400148fb80a200b419c87250e4616cc2d7835706a623ec7e98bb3079208241b4836b051a1a1a808c00d00053f4e028802d06721c8439289c50e46271c2d985af0b520d641ab83530cc2198c4dc899906d23f1c079841b001a000c012802b01ae3f4c04148fb80a200b42d985af20220f220b3c7230e42271c179854f0e4e270c22d826103321c944e2871706b2059a0bcc7230e42271c179854f0e4e270c22d826103321c944e2871706b2198427181678d6620dc41c87310e661db43ac880302ce031c2cc813302f202343d488faa0231c8c39089c706d226e439289c50cc20dac39389c300a200b4301894b06ae0d4c10481af0d0e2eb27f4c0cb137f1d6439987578ece048a028c3390e421c9c4e18723138e16cc2d4900f0c0618044a589b31fd201444df841b00c201f4040887b118a0664130854f05e60e543ab87310eda05a27f4c7210e4e270c39189c70c06252c39289c506a60acc15a82af1fd224ac45389991fa603a43cbc0270005014653a87210e4a27144dc84e30e46271c33087170d6620f439a879710721ccc3ac87271386403c30089b30c06252c19c85b30b520d5c1a68051072a106c11f836b03462eb40f88687035e24aa1cac06100fa21ec0cc8394a01f0ce45d5500d8716402e1b290099e961f227f4c2b3056a24ac02988a680a3097c130892b00a221ea4dfc3390e421c9c4e18723138e0da43c4c9b30b2b18045d5439588b6032a19cc7210e4a271439189c706a60d3419c85cd0b923fa45d643398be217e43908725138a1c9c4e18723138e1c5c2d785a90c42187c1ca83390b26165427184e709d626e44d788a706d212cc32f80e7118a0bcc37b884f024e1cc42cb882510f609843234339872a1c9c39185f10c3e17e43908725138a271c38b85af0b52168419c865f0cc2198c4dc8999096603b407983fd114e23140cb854f05e61e24398876d109e059437a81330a6626fc803c50b137714345c247898e421c944e282b5032e1d9409043398bf21c8439289c50e4e270c39189c70e2e16cc1ac83570f1223140ca854f05e61da437b833905660ad442788551256229c3988737104a1dc4323816908ae116c03089af10f6014c06c47898e4e1c8c2f8861f0c4217e43908725138a270c38b87890d6620dc41c883f0e621ccc39b884f104e1dac4dd88a7032e0494016859710f63f06130845b0c8d26ee3918721138e1c5c07380e5137226642a3885185da1bda3c4c2b5055e229c07289988ed30bcc2a786b30dee20dc23fc851109d0e563908725138a1e2449582b308e21c9c39185f10c3e18844e387171f8226e4803900b072a) (ReplayFast.packedGroup 6 0x140e3928721066a238c17982e90a8e122c39187170b5216841a683450dee215439b877102ca04cc5d685c90cfa194c32a82e50a6a279409f8a46866b1c943908f3501ca269c3338bac85d31c943908195032e238c45a8f3501ca295c33389a6809f0d7c24587250e4216cc1ac8357002a172c207837f066a0ba40cb8199116a224c02780d885d31c8419a872505d2139445a80150916172c1bf85b30b5e049c1e3447390b61dd2174c33506be0ff400a835d0a8e1c5c174850308e61ca42cc447386be0d7400a83fd066a0ba4245840f0b520d641a685910aca05cc23945658e4a1c842d985a10aca291c3a189230ae610f451747438296000c08080f88acb1c9439085b30b4215942b48a2f124610fc053800288e7151c39287210e2e16a42d08473148e14cc29b84710d7a124c37a8ff70fe111ce24587250e421c5c2398569147e248c08280f88e530cdc00145038a8e1c9439087170b5216843ff880110061cec39887330eea1db43f7884f0ece125c24986f50cce11c435e89a70a62291c362850b0a0e140c4f2816515ce238c0a480e5124622d40be833102410ba639287210a8e1c5c1a6832f05e60ba417888e313ca257c7e18133029a05240018a47124615a419b85990ffe1cec3ba817c866f1c843928727149616cc2d0844f08b628bc44980a3087d0cd600a848b0b960dfc1af840f07fa0d741f285470e4a1c8c38b85b30b5e16841a983450cc2138c24b87ef0fe21cc43998765100220dc42986f70de20cd419b82f305e21ac434483c7005a0494394867d0caa135c3a1868f00a22d7415347438e42235c79a88b08e531c5c5be8b95153617ac7a183d30fae1ca43a180709e87107c210859886bf122c5a682b313720d7c3308bac86bf0d7c5b04bb5800e2d7600e8002969b172c80b435f8e4a1c842d985af06ba0d7c1df89fa942f1c943908a16958f1c943908353068a0a9c32885d7142f13543514a13824e04621d9c00700050ace4f683b3000e0acc00148c18e4e1c8c3908a131182293247dc0df16b9229e5a68bb506a60d1445343b3856626e434383b311f62586074800291f71c943918f4303e116562e881be87670d5c1a983b31ef608221d9c5b30b5e0f24391872114322eac30089fd116e285c4a142b3856623ec79a89ed00362b1c4dc835706a60ecc2ca828d041123ee39387230b92187c2e28960876727b400d82b31e6a2b1c4dc835706a60ecc47d85958b6616bc1e4859514313cd6392872301ce03940f848ad8b6616bc1e48721114222b2563c029158d2d4639187210b6616bc1e489fd165700c453a4ac78e461c842d985af146b0f0445089fc92c31c94391867f01e619f2159c01b05652306302896085670acc000835706a6230414685d1037e23ee0138206918300044dc88fb010a1a1c46048fb8e461c843938a4d0b660d641ab80d70142028c4cb86351461230639187210e4e29342d9835906ae0d3406c823f112a2584033860515310ace4f680010cbe26e439387250e4216cc2d782b301f2006c0148109020e0f0402888c10d0e292c4fd88fb14690ace4f6800113720acc07b801b158d284e393872114252b1e01380010b660d641ab80290042042408380d700a216bc2d983c10cbe1c9439083531f7e23044fd8941112629de0198a74918316bc2d983c10556228439387210e2e27dc46789f50c0213743b442b393da197c4dc828d01da006c01382b2914329d45b083a916f50ce639285af0b660f043908338856716cc2d783c906a60d5c0ff87250e42286430082b3067327ec45a8a1712810ace1a9835703fe1c8438b88a11266233c45682b3067122861a9835703fe1c8438b84e716122ca453a81e91182228415a876894331c9c39088b3127a27dc50bc03514e9284e300860712b927b6258901892ab0a94353493796a2037c5d248d38f120d8a443c3670f133fe40d5468191a6000c00d88d30f121a04393872114261c8c50c834d06ae08fc4aa860313da221c0018a9916160d4c53b80b7158e008c0ff8b2b03d224da4f6c35711a616cc1ac899f81b23ce406a48d38f121a04390872314321c9c5098357069a234c006823f12aa180c0038a7691a70034016835306ae1e24390899f126e07fc00086810e4628643938a130b6616a41ac834d047e03644aa88870c062a6403180b711a62b1c0b9824d041e0524056499f805a1e2434087210e4628643938a130b660d641ab834d001a08fc06c8955110e180c5858a99034a018c4cf80ef11a526e63c486810e420d5c1a689b9047e285c49b8f351fbe001403a89ed14ea00cc4434f358e42285c49b87891612000c0138b2903d2006c53a4bb3805e29d250bc7890d0226e41a68357047e271e1a982090402271600e89c3800a000a4dcc6810e421c8c50c87271372284a4dfc0451fe608224dcc9550c062eaa4d7cf350b7126662e88f92808b16cc2d7835706a601147de494b8056081a495c5d1051a004c0e048c581be2c9a453cb2b054e21ee14b80508f131a043928721142e1c8c50c872714262eac30189550f1217440db8bad0cc6267a3c4c6810e421c8c50c8bab0f122eb437587d597621f5432d883d974220e606f8b488fab17d439187210dbe0b8c3e9cb490f33036c57847898e461c947eb8b490caa037c5d0472f8b723d941e946818d021a1e2e48fd48d03))) (q (q (ReplayFast.packedGroup 6 0x153c0ca85a90b420ce40b2806502661a0420d84b1094e14d45d2850b148902f639087270b660d5c1ac80c301b2223c42787ef0eda1c8c52682f30a9e06543928a4b0e2e16a433084e30dee17e419c849700ca0d7420d868081771c843938723149a0bcc2a7819502d102e63908727032a1c945258765017222cc27582b5024102e606187210e4e16cc1ac83570172223c09380d881731c843928727149602f451e84dd10021ddc3918a4d0a9e0654061871701720cc415580510206049c490856f0b32060405f80bb14b102e641b87210e4e02e44d28725149602f451e84dd0e2e097c07486b10d1e01440838002817b1c8439380b9134a1ec43918a4d05e60654061872514961c5c2d9835906ae0414085892100a20aac187833b024e0364447825d04b224f40b3895c81731ec43bb87650e461c843938a4d05e60654061872514961c5c2d9835906ae0abc22788b30a96163c26e8a3d020a042c4908051061e0cec0c0808d01aa223c05c80bc8667042400140b98e4e1c8419980b90302041449040bd8e421c9c3928a4b0a96139c4fb84dd147a163c3b2844f11660abc3d887770e462934179819501861c5c082810b12420144187833b0302097405e893d00a629622a5c7210e4a1c9c52582af0e4629343318717106e1aca2a3c0271ef5113e157819509d60482214c2f3044909563928723094a195433e41d190761d9a062c7b30675030e80880c3004216cc1ac83570036035a061c01b0e421c9c44780c3116600a406289f70062008452e8a6f0e4e1c842d985a1088a10ac51540c5804200a42d785b30782113c7e780c50e421c9c44787251496030c45984eb032e01843918a4d0e2e28ac0e889910126095455b80c70852108c3ad8ab90e6a0ffc40289b90a9616620e8c357068a074412940c58e421c9c4478001018622cc0cb8061127a00bc12e801b1432151c399875901960314228808d14561aac2274547805e1c84392872714960ad427581970ead14f60cb8fe888b328cc07989a4889f1c8439385b306ae0d6406b888f0b5e1684228845908aa28ac4fb89b9087e0ffc1e040c380c21c8c3908727149a1c9452587170b660d641ab90110202006c08381090042096c49080510d4e28f406b88e103260aac18784dd0ade1a3c447854f05e63e7c29e80c314f5097e39187210e4e29343928a4b0cc2198c51980ed1349096e39187210e4e29343928a4b01ce3cd451986610e421c943938a4b020e042402886a7147a1a3c5dc42258e2e16cc2d4876d109e0ce437b80610bf2106a04fc83f00f7201c3b5404f8b5e16cc22783c100f6013c39387250e420d641ab88a113ee27ec4f98a55175a198c4ce80f301da03d446788ad056a0894499825f1766220c06c80d700c23e7c001809f014224241898972844b113c45085af0b660f04390872513f601ec5d68663133a1c9c391835706a608240b385cd0c421c8402785af0b66113c1e089f30e4a27ec03d85a10bde10f44f88225133a198c796422583461c8439389f70e4616cc2d480f3035e233c1ca8951032a153c179841304b60184112879d0671113e39287210b6616bc1ac835706a600542e583c706fa103c06c844f13f6224c53b89410f2e081a227c5cb002a16cc2d783c706fa0ff42d0843d00f616cc2d783c70b9600541bf835706b20df420780d9089e0ff4281cb7b08462e32227c72113e2223453a8bad0062198c45780ed13450d7e15286a486730bcc0b443378cc6214203dc5b30b5e172403d801509620ba61e3837e80f7228402787210b5e16cc1e089f3095220f2027c7250e461c842d985af0b42122c027807b0cc20ba41e08bad0b9219f4328865509ae2dec5b08a75175e2e841d484b913e90ba617483b2866b17c431042e9803601ec330848b05d22eb439387250e46172433e85c50c410ba62d9835706b2008406b804f0b5e0f0403d84e30cc2122c390871705d2041c02882ab066a03945bd8b6114ea1da41d488ce866b1c9439181f117590ba600080fd0b5e16cc1e08721115a059c4508883176624ca0b3c35706a63f2203dc04f06be151c24587270e4a1c8452582e9066a22d42728503000203e419b833900c21014040807b02d6257c449825b02ce1c9439087170b6616841ac87a9087e248c51785730122166406384e110090ce619b87250e421c5c2d985a906b20d5c1a6841302e617bc0998167067203541f18a2f1126052c0a6892313ca15cc048830b0b3205fc23987fe867316cc7e741678032008c0b38338866f1c843928727149616cc1ac8357089e116c19b8a2f1126101405180d48a070ecc281450f8ece20ec40145038e421c9445a85b30b5e0d641ab83c113f6404406c8b2b1125115e24580f8866b0ba43928721009e0d7c2a3833511c60bcc2818667134e03a422b800289c31cd43ad44578e4a1c84471872714961c5c2d985af0202248c2b283c113f604242708457147e15bc29e80610ad2143a2b2c7210e4a040449188e30b66168400c8565145e10fc1ec840502a6143a2b4c5b30b52104c392872102ea16440a983d9145d143e2d985a908260f2c39287210202248c2c88a2f07b2291c09c856915c2059424687730a1e1ce43fd45918e4a1c842d985af06b20d5c2b283c101b227ec44981090042024451f8385156d15963908725007a006444980911581) (ReplayFast.packedGroup 6 0x1c8c39082b302c603ac00388b70b2e058444a41638e4a1c8c0f882b30e42258445b8161112a0ecc2cb4161800600540038b5080fb003400182b3047a0ffc02787210e4601f444a845b04c2020447280610e4a293c197804f08b6066439187210e4a293c080892502c228c41ec8a490a8604e40b187730f7620247e8810914810586027845b04c21c8c3908161026e279c31a820b132d0cbe45b82b509d614f40168b50847b1c8439182b300fa225411e8337202105860cc80910ae6031c3aa875b10b620a43ba876f02fe0cbc0b0423d8e4a1c8c2d985a9047a0a3420884b103e10cde014801b05d31c8c39085b30b5e0d5c1a98209078e250c53b89fc81df404405cc0b9056603bc12ac01500050896268811481df16cc2d48413083617bc12e40e98b9e095205cc0b90266197c2d9835906ae0d341598003002603bc0038015047e03642fc80e90449027e0cb82b509d6048404f86b2844b0ba411240e98e4a1c8c07580e903e10ba602787250e461c8438b819706720cdc52782e911290ce602787250e421c5c471886b05d30ad41748fc0866f153c17986f702ca215419ac8070ee10ba60cb87250e461c8441288270e621ccc3b381210b2613ac527842911c5089602787230e421c5c4328899116e066422d82610a9e0bcc3238f9b04490abe2f38fec85572d5412fc0df174d096e2d985af028b0f241cd40b9869a0d1405c814505c906061ba841a828b02e41cb8653056606040a241af8b6616a412e85c70b9e106a0c0c5db165105162d985a9017606bc20b841b0bee173c2e340bb855e08342e340b98b520d341ac81730e420aac05c80bb0b86171410b82b303022bc407ac0f511be232c0a288be830316cc2d483590f5202ac12f839d08260db400140f58302240409c89e2817716a42d980bb0be217dc12d40bb855602e42d4834d06b205cc02787250e461c842d98357068a085410b82af0cfa171c2eb85db04a6097c07a8231082e229c4dc860101762394524813f13cd03d62d485b301ea12c420942af86ae0d342e885c9047d0aae39187210ca617d436f40b98b6616a42d085370a6a17dc32a8215042e0aac15785cf01710abe2d485a11ec614d2155c357068a03d41ef85d1086e171c2ed825284bf1c9439185b30b5210dc1ee83e30b7a17042e285ef073a19f41b4841a814f1c8c39080a684bb1c9c39185c90c41096e20b82b2835f1c9c39185c90669060609f8137123d03d61ab834d0d0e08fa061cb29175e0a5c5a4404f809e006c1d9804e814f17b4371404f84be030c02781811535013e07a80c30e421c9c05388e10b521c8c52687250b6603bc0d781f10962106c7e9804e835f1c8439380a711c203bc7e987270e42030c2d480a711c203cc07780f50e4629342d985af009e106c2e782e881df1c9439180ef01e207c20c0c0f50e421c9c2d9835706b2030c06c888f04be16a41a680a711c205cc2d78a79016e2b340c088b3006227dc79e8001002a104c20d83c10bde10dc1f1814b015d06063908727014e060447040f58e421c9c2d9835706b2030c06c888f04be029c47082b314f203d449e802f11660606071825b000503d606183590e421c9c159825f153616cc1ab80d9111e29e405b8acd01ea1c8c52681af13ee0974027818084bf1c8439380a711c21c8c526872514961984331845884bb1c8439385b306ae0d6406180d9111e029c4708a79006202dc4598acd01c63d620d7c7210e4e16cc1ab83590186036444780f505661c8c5268725149616bc0b389a50cc629e454d80b7159a06040278025000600541e4418181860d341ab823f020b004c79e40f59372030c39387230e4225741ca88c11e8d02f67ea823e81772b9c1f68a80809f17e402740b98b92106a053c7230e421c9c52682f30a9e06543928a4b0e2e16bc2d480b90e621db44278181017617e419b86f70dea269432f86611466097c07a8165116613ac15a81210ec61d9c39d87330fea200c05e895d0c1e186c001810513aa12cc23880a707b211f45158a3d0ad6166425e8451089a0e0c44789f70082013a053c1810e461c843938a4d05e602e4398884f0a9e1c5c05d85f90dea1c945258337134a1bdc3308a33032a1db40b2810501ea04cc05e895d0006183c1ac8a4507c604e449080a70f51041609986bd01861c9c39085b30b5216842098537094e401c52240bd8e461c843938a4d0a9e065405c87310eda1c5c3928a4b109e02ec2fc8337134a0bcc37b83390cc228cc07a80c30b660d641ab8063020902ee05c87310eda02ec390872701860d341ab80bd047e25742d9818106b2018c4478f8f01b1060605e80c30e4e1c841ab834d1372060411f895d118201a454c4181937202e4398884f0eda1c8c3908727149a0bcc2a7819501861c9452587170b660d641ab85f9066e1bdc4d28661146603d419c8065020b267c44740bd817a03b60048f6a817f174c1bf40bd81721cc43b687230e421c9c526854f032a030c3928a4b0b660d641ab80d9111e02f451980bf0cc6269419c806312ba06bc08280ed1431041606187210e4e16cc1ab835901b2223c3918a4d0a9e065405c87310eda0ce40328681017a28cc2d78fb0817f1c9c39080b90e6202f4519884f0eda1c8c52682f30a9e1c5c37986f70bf21af439087270b660d5c1ac80c301b2223c3918a4d05e6)) (q (ReplayFast.packedGroup 6 0x251444cc4b505221a9a3fac84f0fea22643448353068a0a9a44cc83d09a20f123fac84f0d1205ec04685b30b420d4c1a288a7088a1fd41538898914f213c34485c1042e20f40bd808d0b6616841a98345054e3f9c22288990ece228e29583e2913322644b348a18cc2261a44cc7250e422604346897c912b1a2c4db4893821603ea447c7230e4214a436e4835904220d2424c8211091220e00180eb022903561ac85b306ae01d406a48818a5e0e5a435c201040e0024432c01f000521462158b7a909f05ec423c243165120de0f18ae48edf1dbc597481596f62ebc25c8ba08feb10ac591476f964612e45934767884e10ac5b9460387d23da20bdc5c30b821c8c39087670dbe0b8c3b787210b86170439187670dba05ec2ed83590b660d5c12680230426000c40a85290c061fd40588009045e036240ac7670e42170c2e087230dbe0b8c7ba476782f6176c2e185c10b6616841a6834515820934011821700060b9440a81830e621d9c21e4815869a0d142e0817b1582093410b82e50046000c2ec85db0b5e168426b81830eff045402380ac86df01d411f425b8b723fac3bf417b8b8617043918721102a05ec2eb85c30b5216841a98345054e1d8c0128003106e1344242848904b60e6c21b84dd0a6d096e1c8836f04b520fe1558707176120de2eb82ab106e1c1c3aa48378bae030a413c0070791096e003825a81c7038c0a84825904a26ec57448258a16141c573481b8e4e1c8c0278a430d8227720bdc5c30b821c8c390817b102b1b7c1718743872e1d0a408c5e10eb51fee3d487cc8ff3082c31047f58b8216ec393872306b216cc2d485a106ae0d3421e80b100ea036411f800b0826187a2b2c7270e4215923f7c7230e42287c51086bf14351ec67bf81cc8d631c8c39086b10cf2276c35f89d88f5320cc40e479d8bce1c1c2b741818b6616a40c047938e0e1b423bec60113711d5e3de83668e772bc45c687338bd614341eb46b18e461c8435889d68adf1b44798884682f705ec2ee87330ade1a8659e80df16ed15be39980210e4a1c8439d818300061d5c35086a7022a0a440238393048215bc3bacf1d162d1dc640a85e70b711a860108003030612d43508113008e02bc20e875c8ecb231458b475d8bce3cda023c00d06b216cc1ab80468eaf1ccc3aa473b9eea1cce39287210e661dc42d985a10d421d940c1843d0ead1cce2e087250e420d341a282e5042e090426986a705221cec594856f8bce1aaa26ec0210eb905ee2e085b30b420d5c1a68345156e2aac3b18253088a085c172876d0266170410b868914a6170c39387250e4211c43ba86a10eca122455c814f084615cc399856f02f61df43dd87f9097e13743bbca2f12fa18cc51347338e4e1c8439989788eeb1c94390877189a61a9a3b1c76315a11dbe55580db15411db606f8abc8ed72af406f8aaa8ed31f3c1c647678a563f723b2c5c30a5612223b1c34506a60a9c5538acf15561c1c43d475d8306046a363c6c30d8e01f23adc8110b711d5e1ac85b306ae008408a8003015e0034023c04701b11d565ac80df17511d0e56c80db162d1cee57b80db16b11ce60058f6a8e6f2bcc0e547358a061c1c32043c58e4a1c841e24733944218cc50e43c5878a1ccc346868b12d11cce3908725078a0144347898a8e6300840c180b28e531c1c06146f7908a206a061c353068a0a9c06180508d673e140e646b194721b0451d46ab95e60732348c8150b711a1e4228681901a16e233cc6c90d8a01f2333c18302b119963078a250d82288a323c0051ed518e614b8b588c6b00441be460f8e461c844e589cf0d7e2732301c5b30b42176c21e45978c62278a2c8c6390c6a013a2b9c7270e42244c487863311dd15a65068a0b0c06254a2b2c96f13e218cc4f7405f91da220202ec05f00020172092c195056204922a5c26d01a911b62bd8714878b25ac348898884e711b413980d687870f0c2d683c48a871174451450f88ca154c2db44978cf2156c37f44598e460b0c33986b688a30bcc37a444f89de15fc22f85b6872700840564169833201942a6816886731954254848682470ad427585990a1e048203ec12300fa006600c83b280fb048c01087210e4601f43928a4f067222dc4b089a9000603ac51b866517590ce639087230b660d5c1ac833901b222541c98b508673003419c44298cae1b7a1eec79303950e4e00a833980060084091433786f60dfc2e58416865f093410b423d8bae08f2174c00d01f9048e091807d175a2c24391872106a60d341478b49050226a2159c5f10b9a3c7a091c013024508f632c8f4882c30ffc04241238006006c01487230e4216cc2d08ac116f6048c5c6843f084a28c2091c7210e4616cc1ab835901ae225409189fd00022b0453a82e9114202dc2e9837d07fe2a5a091c1230e421c8c0b08a30835f201c3ae41618e461c840278357068a18d44cb802704a5048e2d985a107261112077c197024501f6159807d02c203bc2dd85bd0b7e40440d740ef81de001c0b0800281df058407787230e4216cc2d783c713fa22840b1c4b1002a0dfa0b0c07d0e461c84000899906b216cc1ab80290042006c06b823c80fb1c94391807d02c2058c0f8828d00521c8c39083590b660d5c010801b01aa08f6174889482c7058401484b102c21c8c39085b30b5e006c51a41618006) (ReplayFast.packedGroup 6 0x200e420882a8b73204c2dc459990121662400c8050b311ffe40185988f6f20042cc47b58ffe166219dc7b706751d7e3da833a81c31d7c07047618ec20382427c7070bce19020bec19302f905fe0c9817e8193066406445438af2150a236c72108d9125e39184968a9706842a541618022058205fc017017d212e0148fda904b014450b482389ea3f1a40ec00f1f2d206e3918fac902b0afc7db480d80263ea2405c5911f2103660d080d881a7068406940d78342035a0b9c19d02e51936393864c8c971c9c32546498e4e19223d9c5ef13a91c0e39187028d771c9435d47158e421c5235cc7250d711ade39286b6831f066c0c747138e421c4a388c7210e211c3e390870e8e1b1c8438647018e461c0237fc7230dfd1bf639186fc84e7068413947958036284a0f7c1ef06761ecc41d87948f730cec2cc8fc50f711fd606f8dcc8f5f1ebc19d47ef86761eec3dc47df830602ba3eac02507411f4e2f584b90a0e3d52223c5b91e4e2072220c4470b3e11023e5c3e906c51e362f485e1171d1dfe2f483d28eeb16fc242476f854e13723b6c3ff047d1d9e11f8212808f011c5bd472b84b606a203ac80b0b71011e02887250e4201d402386591e7d183e12680230165011e03a804700a21c94390860f0cae1a9415287748c1f1cac30784b50eaa179c3b385b9101a21143e5838d08561db23b3caab08563cda307c0750c1e1c9439089548e5701d4028860f0d630a942b2467987c6053c059460f808e1d9203ac0750fa90aae36e81b189fe3d7203ac7210b6616841a683450d7a0aac03a85f70d6206c41728217049a11145a48baf15e22b0438382d30856273a03ac5a10e5616cc21e8047165201d433c860f09fe179c7ae8b8c8e57011c2d985a1087a2ca435e834d068a0b9435086790e5612d43ae472b808e0aac2d985a1087a2ca435e834d068a0b9435086790596179c0138003171a2ebc383872b09fe0f5c3a9c6d110961f7a395c7210e4a28bc03e8353069a122432a8013051e2eb433189a28d0f17c411b82148cf31d9c2118ab8836317dc02885b30b420d5c1a988a3088a093401185650e56084c0ee8003021e06c41acc209009202b203ac05106b216cc1ab824d004602c410781dd000601d402480d885571af402385b30b5e16a42d084d7055617dc34342ab902a1ac42d785a109ae16cc33c8217049a0aaa33cc5af0b42135c35e85b3069a0d14172872b0557111433c8707055519e6390867914411cae126802303061dfc00146b1808e2ca2343c43d0a621a1c40a86b08e533d4c1eb46b18b66168421e86bd069a0d143f786b10ece108c1728ab90d43093439846878b52168435e85310b5e135c3b78b2508461fba332c02702351596126802303c1011e41e8565008e16f47c18bb083ab07541cb459785c6085a2b2cb7b008e16fc02887250e421ca435286a3052212d42f385b9101a21143e5878d071a16440e64429a0160e22023c753085217dc02380510b8e195c028872b0ea9011e3a980510e561a843a98051085217dc2e3865703861cac2d485a106ae0d142b2821704a6165c1f185350306011a2cbc5f7042e090420e86648acb1d4c02884290bee171c3958fe70bce165c1f1814f008e159433cc42b0ed51596028872b0b722034422856504861daa2cbc75300a23f9c21485f70b8e107433c40478042000c05780470b2d19e62d985a1088a00840c180030b2e011c05682410ccb15942f386868b2f044c34e811488531d4c02887250e4216cc2d0843d0b2e10a42e285f50d4a1a8c5ce8b83052212d4088810f1fca1acc120824301662b42214c5970ea619945d887230e4210a2332c5970ea601443958fe705c61d522cbc75300a21cac350875300a21cac3e985a90b421af429885b3087a183c3b3842316822ae433385a90b421af42988721104a2b9c40d82d30b2d183e30786790cc91f4e2d080510e5616cc21e87d308462e1406f8b408fa71af41a6834505ca179c028872b0b72203442285650482090c398876a8ccb1c8c39086648ea7070c39387250b6616841a983450ea617d42fb8b7b087a0a9c3948b9d16b22ef47f280c3052e26d444a47998e0e2eba3a9c83d1f062ec4394cbaf03861ca239ac0510e5515ce24683648acb1c9439087cb0f1a0e3444c81cc83ab1c8c39082e311021b8a0d3c281034d074e56a8b0682f71ff43a940bd800e3daa028c35706a6014405e85db10d502f62d085b302f602343fa844500a2074c0ea883d0b8216ec2d4835706a60d3410987d31146000c0d882090016001420980bc83af001c104408f9226023c44640d59222023c4454051907a05ec04685c30b821c8c39085b30b421fd42ed85d9088a2ebc4288b4901aa09040eb8799114601445d882e30dbd01465c685e916f61c1c028873481ab1fd42ed85a10b6605ec04684450bb22ebc42888a70b821c8410982170aca1f4c1718bb10e0e24e44c080270006076406a888d011e29dc2b9810300b9014602888230f9e213a453c5db0b6616bc1df83c7003a3df23fac17b011a0d5c1a282530fe9225644a86b2909f1c943908f5f07191fd63fa884f0bae2eba427cb29109e170410b883d02f6023439387230e4216cc2d08fe7088a228c3b3898112fe25ec0bd8767107a17047c187250e4217745bd8bb1171a18ac35f83d70fb221143e5878d071a)))) (q (q (q (ReplayFast.packedGroup 6 0xc5439387230b6616844e089b5137a110c2b385410d7e02343788b9d109a14242398af702fe060c47c416786c2059c32a88fa82cf0144023802b03ba1c9c39185bf0b8a188430f872507fa103c0b343758b7e1c8c39385c50c3e0d845b483fd172a0cdc2c883e502f317a4397416782f20ee41b4816703e105e62588178866f16fc39187270b8a187c40a840f008e0ff40288847005607742d985a111420e740bc844306ea3cf20bcc5b30b520d5c1a980bf02f20cda450c815008e0144423802b03ba0d5c1a983b90566082240ac04706c2205449e88a116d924f611e88fa91431c1c5b7865b11f5224e329865116de1c1c5b6481580a2011c423802b03ba0d8439387230b7e171431087250e4201f44ca881516d208dc05c48158cbe198c40a8964908f0d842df87230e4e171430f80470e4a1c842d785a9108e01f44ca8893127a08f432888a10e4216a42d083fd0a623fc44c6493d908e030a450cb690966228243dcb1f06a60d14153887b1671211e42388938b8a2ca42cb8396908f0d84023805106a60d1449e8ac711260a9c11e802907420e7c42388fb91f62ce2423c5bf0e461c9c2e2861f0b661684423493d808e24f426a84d1107d24f6023802906c216fc39187270b8a187c02887250e4216cc2d083a1078a1a9c1cf8b6d108f0db41fe8f3d088518e6598863917790d86023802906c11dae594824315810d8615983608e6b13541d04361947228d41ae804706c21cd43b5823d10791dae028865d0ecb000c49e85b30b5e209a39ac05113fa1714423436180a20d4c1a287350cae0d840ee82a68e6b0a4451c85bf0e461c9c2e2861f080a188451a821907ca011c0288353068a224c1d0839f086e0e8c4c281dd054e1cd43b58765128a265c3c8498580a2224c1cf81e307463fd41b187c10f8e1d147b781a9150a2a944458a6091271a74268865c86c316a41ae85af146a196c25985bf0e461c9c2e2861f0c42011c51c8405102a078c10c83e500a20d34118821705c605cc1b083a311260e7a1b0c98506c23dda4c2c62516190d8624683610f8e3dbc0d4898381be2bfa423c1d516511d8e423876292c7260c4c2866312c528ee5d38707175128e61ae87270e4616fc2e286210c3e16cc2d4841300fe000a51ac35d0e4e1c8c2df85c50c42187c02385b30b5228d48098412946f00a405c4a358b7e1c8c39385c50c3e10140238029008e02e432986510f331e645d84a338c5616e2517cffd035128ae79281ca944f108c2f487599f120f4a064c0c9056a13ac3ac81d101dd28961f2872e931f164439387250e42263c3188994944717bc20283de8f67172c3d94a21a0120e2250fc5a10042111250eca7503d22ca24e3c357138d286e2f783de943305cc17f80fc942f154429b4a1387be02ac4fd4a0d802e0df24fec02b03c127ee193818e93ef2ab455785b69283196c4a049f584ce03624f9c4b9071927c606d8e60906f20dc0dc49ef88460f4a4f3c3a3073d1f863a487e093cb0a5c0e549e3896a276e245848493b312d44ebc52d1241275620e838c939f385c4e6c0db1af9272e27f833892ab0fa44aa49bb99de26de06d8d1e93530bf4131835a934f2a4c548835a934b3cbc2dc87db0f9e20624d1cd1707522f4a4cfc0db1d0d267621283d293330ea45f849978f8a0d8a4c8c0df1a3d262e25c838a9313056c038498781be388a4bec3a3096a0e7a4bcc2a7022518161e986050c7d25ce27f892112df12d4467496b81b6377a192c6e50dbe0c9423649698dce1b7417d870292cf13442424819884a20641c4496187d2257e79785b90fb61f144aac3d509fe25524aec4b507152556243895189160d9a422c41d1089250e2688920928314b4243493d89a20e7a49cc4a3090d20861d188209267205c03a451f8a26147c2db4925894a1212491c3d709fe1222490c65b091111de79785b90fb61f1423b40cf819e020a489c5b9084a1da2488c4230e5d243e06f8cf49213009c0ee48ef81ba239606f8d8e8dc70d8c03787490f8d1b8637185c50dc1238e231843c91c307a40d448df935e233a46bc45d06f9233e211838c8f5713fc1eb477b82fa1dec3d548cb852e0732462c01506f923064d7838a917f122c1c048b787d21cba3e5c7bd0f9522d614081ac9167049c003805a916307a4572447786ce11dc1ea48af81be3972456c1830725229e1f482e18a123d9a16dc2db05c1227620e872e913711a406b42e185c20d6a44cc4fd01f9225614581c08da71b4c2e3440d881a0e02446c3ed111702dc037488187520e2a410c821073921ae06f8dde90b7078c0d4485183c60772422c39d07460d8a420c3050e0520ee1f488339e9a0f4a416c0dd1af520ae2e983809053174c00b8380904310741e9481987a60e8c1f2837c902705ac0ab480787da0f4a3fec00f00051eee212838c832f05ac00680fe8177014405d4123832e048a3d6c89b113904962728124813f1c7404f44518e3611420cac2bf1f6905960ca81648e171c6438540cb8332032a063c199018d04860cb8120823f065c08f46f38e361bca378c71b0de11bd638d86f48ec31eec3b047738f761dca3bdc8070ef51e9e3d687a68e931eb43a447478ffa1d1a3a0c7fd0e811f8e41487e28fef20ec3fb47f190761fc2070c85b01c12026410882c900b20cc40c474590661d1239fc8450e7d) (ReplayFast.packedGroup 6 0x6b43dbc2811691029e2f8804d171a0f4c1e885eb09fe029c5d847b3846e104a3bbcb610ee20d8c7a5876f00e91dc60268b8d0e4e1c8c1f283eb072a08dc54b476f809a1dae2f48b8c8ecb16fc412476383521d567c581c88e8717242e3473b85c61a1a363c5cb06da3f52157c1d30005097e00f89c2809b011c3d9804d16c1030e32d888e809b012c2f781d3009a01443aa80c3073a0e841ef8fa3074612d41f284ff06c61f0c3e287eb0a8216e43b1852f1eed030e2d487b30b5e013432f87550966097c2e685ef0096074c02887430432186c10580c307c213fc1578763091a1cec3c386c70bce2c4a157c0510b7201d439d8f71055d1b1e0d689d30d8e2ec23a1c5ef009601343aa825f0b7e1c9c391839507ca0f64053841d048220943b287a91762213c2f38743174d1d963e08f2f06ce12343b1c5e717511d5602581d30f6601443b246638bce16e212fc2b3009a097c39387230bde188410c861f07ca012c0e980510cc61d541b18367074612341ce8ba907b2029a3aac755009a17bc39187270c3e0f94310821904be198c3e38f6f035a0a045d88b450bde029c2978f728eab01342f787230e4e187c1f286210432097c1a683570cc60d4c1a28b071622029c2978ad48cc7179c3314743891a1d5a331c5b900ea1f147b88367091a0abe58388b51689097e39387230bde188410c861f07ca013402581d300a20acc2e3865b09a20e7c1d182af16262d64140825da0020d8a05dc3a109023e8a026c04d0176012c12f80470bce10741208f2f0f52213c12e8bb8878b1f3c1c4425f8096097c0e9804684bf013405d85e70f662da4028825f14350ee610c81a884bf0f94023839d07463fb212ec23d126d02ee02385ef0e461c9c2e4861f080a012c0e980b90e0e02ea0ffc5b30b5216841ab83e30a6a3cf40c183b9015d074e1ab8345004a00ac12940bb83a619445aa865504bd01362f787270e4601342e4825d0c3e101405d81d30caa1d520e9c5ef0b9201442e340bb8e461c8432980bb0dbd01365dd85ef014e030c1ec804c8187012c39387230e420e5430f820b0b7e1b7a053c04b0e4e1c8c39086dd014e16fc3fc404d9f4614bc2948af501ba2e92025c04b0bde030c02380510566171c109861b07c201340e98b0f047a260c58341d389fe085c16581d30f3a2c4a0e9c5970a52074a026c04b0bde011c06180510b8e084c30d83e109fe0f7c21b82170596071405d82b30f661c9439085af0b520d5c1a9834d068a07fc56686630d462ee41e2879d177614a414782a7096600ac0ee839f009a08221e2c05113fa0f141218b2c8cc7134449b41ff80961ecc0ff8b608c6f16bc2d4847d096518be12181c883ff011c061862f0c6e075401485af008e030c02585ef00a2171c3d985b307920d4c1ab82b30412084c30d83e103ba0e7c50e847d03fd18de24589668c5f012c2f78047018601442e382130c360f8410c8217038a02ec3d985af0b5212cc317801f005628740d481ff091a198a0ffc35705660d4c0ff8047009617bc06180510b8e084c30d83df086e1dac494462f89fe084c10c80511742123439d8787035a09f43a185b90c6e18bc02747438e4a1c8c4b1473b8fda1f14246854112fa0d92331cf6f0cc61dc45d446638b2e3dda2a0c48d08f5075600f83b28097011c0e282b300960d4c1ab80510056077410485b30b42150422181d48a830d4c1ab862b041107567f9839c838b17c411b82128097012c2c882b3008e030c2f880510b8e17242e587270e4616cc2d785a90b42104c1ca8219038a110c0ea880b0a82198c121839715a22ae44fb8aa114fa14dc28683eb13fd198e5928afb165a17a433190028a83165c4128762838b164402887250e420d4c1a285410d461dbc3a181c50b723d6c39d8bb08a8318ac2a084d11ee9150601283570b6603642a0462b804a0eca025c047018617c402885c70b92172c15985b306ae18ac0128213046e1ddc20e80b1073a036402580028eef2e345b08a970de317a431cc3eb0e5d18ae02885b30b42110c31c801f073a0e8c0ea87270e461c84378898112fe25ec5b08bad0c56198419b46f1971a19e62138ac08c730d5c1a98201171a2ca453a8ac1161207a421389268acf17342e34541830602b21dcc04b01b10dd623f87b686c3054403980ac866f1ef41b2431582ce1a520eac98f0e4e1c94390877682ff1bbc3dc4167906a1d6a061c04702ce16fc39187270b8a187c1fe8051018600ac0ee86210b6616841ab8353046208241dc800b073a3ce4221416780a2011c061802b03ba078c4fe829102ce0d8439387230b7e1714310821904622c0410b81a905961e1459c87a3050209ea061c33706c21c9c39185bf0b8a188430f80470b6616bc2d485a1069a0d140618b1f046e090c20989f703aa10dc01282170cf20b92061c5bf0e461c9c2e2861f07fa030c32b817f038b17a42f38b9c82ff16fc39187270b8a187c1fe817f1719030e2df87230e4e171430f83fd171a16fc39187270b8a187c1f283370186164431b872e82ff16fc39187270b8a187c19b85911449059e1b0837502ce05fc328889310f62db20bfc04706ea059c56386510caa194c19b87270e4616fc2e286210c3e0ff42078a370b52168429885f9147605fc319872706ae0d4c31c8707165e2e6c0e28507127608c4100417f8c66)) (q (ReplayFast.packedGroup 6 0x12c1a680291ef6404411f40b9808e00ac00180150172011c015800300a216cc2d780e9104e0e7a074c04506a6004c015805106ae1a740eb81de8173011c015804f008a000c2e2804b069a0d142cb821505ca02e432e852b09a222842419011030102e6023802b0006003405c80e9107d165e001804b06ae0d34009800d047d16461af891c8ad304e44644045809e011402885038bee171a1cbc66f1ffe20c21bbc78906c906d621b83e2809f013c1bb83970a0606d21cbc04b0b6616a420b8011082106d61bb800d06ee012c1ab834d104a06d42fa8215168a0b8c54441b5872e01140288fb90bea085417186db036a2a2456e404f809e2ec2281c0451015139e32b8fb8876323444858137139104fe45c88eb027e23a21d7c5f505c608521cbc045009e012c3f58bb6847b141c7b341b58e4e1c8c0da895312b218044ab41b584321c9c3918f29036903a60228f6280fb005c0de404f808e013c11e804b17562ebc0748bad0dd61c1c03e40e9808e013c11e8baf00962eac5c685b30b5203a42088b6107d21c1c4dc404f809e00341bbc3770005013e5c685eb1fde0ebc5c6804b0b6616a420b804706ee01140288f67072e013c2459016875f17ac025835706a60d341a28ba3128e269a1cbcf2308f612d41d0841d1eb90dde014804686e317d42cb436b89aa0a9a1afc9e1026e2372157c00d010d0aae0758118836b1c9c391856880b31794397404f86ae0d4c1a68345055e0fb454583e9055d01160278059008a0aac0da8002855f012c5b183eb15310aae027805906a60d5c4df405980b224da141c21f0e55074e12d81aa80b3013c02c85b30ece06d42d080470ede3d642214059809e1d9c3b58059008e1dbc20e804b16160d5c1a9834d068a1cbc1f689c715050166027805906ae0d4c1008219009e1d9c2de80470ede1dc410940598ece1dac03a8f7110b6013e3b3804b0f1a140c31b804f00b20f940e98b09171a0fa41f68b61152e173c0088bad06f6122c03a88030f6e19ba0e9c63700b2011c49b83e916c20dc47e940598ece2e34027807d0b22011c2df80510e4a1c8c390805903a6280c50a838f0d4628243458bae83a71d9c02585b30b520dac2084059809e01f415586330b22011c3b3804b0e4a1c8c2d985a90b420a0c5168a15127e264c4fc844308220ddc0e980a500b229dc4484283809e01f41558633008e1d9c02587230b6616a414189eb12e210441bb82ae850718dc1558a55009e01f431986450b22011c1c1804b0ece1e3438b84e706be0a0c797893d0fb62ec41e787090a0220021afc04b0e4616cc2d485a1075e0ec41ae8411140625dc49a8443014a00cc44242ab8b661d9c2d087230e4e013c2c88a290886011c31b8503009616a415585cf082228443be8936855700943b3804b0e4e1c8c1ab834d0556284433c835f00c20fb411f8b05043e256a1afc0250c610aae3b3804b0b6616a420b841100c218c2027c9370b661d9c2d4804b072e104431b804f0c0226e4155893d0f310aae31b804f0c0216cc3b385a900960e5c20889b90f1a16fc02887250e421a94148835f124d013e02789370ece012c2c882aa809f013c49b8397008e18dc3cc804f0b661d9c2d4804b08221c9c2d0823d0a622d845d883e90d7e282a33cc04b0ba90e5e2818637008e16442e78679072d0aae3c687210e4616fc2de82aa872f1d9c2df85bd00a21c9c391872106a60d345848bad0dd62ec436f82e316920a3c1cb82811652268401587648cf3173c2c8863700961d9c3c685bf0b7a1c8c3908601171a2eb43758bb10dba13fc49d45918b22107402380510cf200941ce8371000519e633c89368c63203c54b45918ece012c39387230b6616a4208894b137216443188a10929724dc31b877d87d22d822c8c6370b661d9c2d4804b08221df42c8841d008e1e34028872712ea074c1ce83a31fda2d823bec6310ef924de3b38b8c888f111c42747658ee20772159c02b03bd059e0b382b28a07140c31bc04b1755140e3b38b8d0b661d9c2d48fb30ba2174c2df85bd0e4e1c943918721175a2d841f489b90a061d945d7870717621b7449e8a11141e24dc3458637140d24f639087230b7e16f436e84ff00961d9c3c6863112771cb41e745038b661d9c2d48fb31372012c3c687270b4210f428183d314023d6c51949378e4e1c945078661140924ce0b5808a907324cc305476790721d9c5d0492982d603fa1afc72500a21c842df835e924f2ca431986aa92032bcc4a248fb83d20f7247cc17b0139228629583e0913b1afc480476780a21d9c425804691270ffc1ef47678ece1344023488f895212123b3c5bf0912223c00183d90a5612142de804b0b420d5c1a68883002600345098766911f16cc0148a1e90f710943ac484780560e7a412c013047d2056117800f0379202e02887f98cb63ee23f5c0511f72196c7f147778012000a3b8c5b30b420934221476f80a20d5c1a9839d003e252a363c47302f91a4e014839c85671c1c349404d900601d2025c04d00962e32053c00d1f55012e023804b014e172c7ea83e50bd22272053c047009610745b0876f0ee21cba025c0a70746012c02881d30739029e3bb80a701d220f2053cbad008e1ddc0258051014e074c1ce86c70005029e1598b090eee172c7ea87270e4617c4310821907ca107405387d71ee2) (ReplayFast.packedGroup 6 0x24bc4d6899b0d921a644ee80f508b615d42d7819f11520674463819b11fa064432f86770ce627441af854909ca0dd2274c13b0b6a0d5438f847f8c9e2772092c13b0de60bcc42e819f1152067446381a110fa066c47e85690b620d440c8833b1f9601ec23f84e9125e00bc09289d10a9e1aea274c13b0de60bcc42e856909d11bce0cd88fd033a0c5c18780f50d3226b2179c19d0276231c0cd88fd069616ac17582f3133623fc1af44e9833e22a40ce88c7033623f42d8819106763f2c03d847f0b5e153c4e884e5024100c603d84e90061153e32f867106be153c379485d834221f413086c913b91fde2d8819b05620ab447388f30cee16ba35bc5b106a2066c42e88570e161a2435b865f0ce21fda34bc5a306861a5c38a491b83360674183830d11ee1a6407a48ff8ce61c0a34cc5a306861a6438a48bd8bea1b923fbc6f3123900c601880ee827704ec0cd819d0283050445e44bf8ffe1fdc25f45698d7a168c1a187130ad1236e46d81371235227e09b854f1239225e0cd819d033e227c09b88968d9316d41aa864e8ad3066c0ce80f50b560d2c35e87010d7e15a40cd88fd033a04d446346bf8336067436486c10b2115a60cd819d0d7e15a447f4a39804e077a3a9c5e905a6143439987070ea528de4c780c2946b098c11f497b942625ea519c24d03b928b60a58a298aae05ca512c5f707bd287e16186770d75287613680d8943713e42594a1587fa0f82509c39f08be0e822fec5fd0cdd284632b85ed0dcd11761f0845d07c5283e1fb88a0941717b432986f90dc928262e984a7202d281e24580fe940b16243884a038aa602fc232893a9403228c29589ff8b8a1222206c24f049202ea008c011081905162ce859f028927f6165821493f317c42e688c292d317cc4b449f7876e0dfa31bc45d0cb60d3432d89210c6e121a1e6c363079a0e224f7c5e100e927ae24e84c50905221605b809b110a01aa4a9c5a10af20f82236c6530bea1be437286df065211b2464c5f7067a0b7c4a988c893c30904427436b86a2066c1a1819f0052044c1b5811493a7179c57240af804202ba4e4c19b033e009c1528112938327045ba49c78342066c0128437015d27062958ae28eab07a43aa88e0937f07a431249bd95c60ea452f42258336067c11248398dd620e24dcc00d1529031609081d1018926d620283950dae0f824d4c2bb03bd269e15f82b703bd152e02a805b08d6152a371c3eb0dc5268602d805509de11ac06149978bd227ba4cac4550a8a1ffa4c9c2b904ca073c103498f89ea13b41cf44978602125a4c6c43707bd26162ec8fba9307009c14f81e0930315e4222497f8ba606fa4bec22f042925ee1e4839e92b7256c4bbc427085639b24bac5550e0125c623180d8836700040d981dc883307d416082bb037206ec000841892cb1c043424963842a085c1168227049602ea4adcd190846346a4acc22f042608541a988b880d3157c0344957845e08c420d49538bee252e194831f042d1c8e2fb83210e45251e194882491931b8437386530e05224600b85d30bee22440e081bd042a0bd4464406980d21c0449fc2fb042924f62fb882b90560f7a49dc577018613bc27680be926f06542bf80bf09da030a415c0170ba620ac1f08a0d09ea15e42a8845f018524d62fb83df1f460e741d081d78aee075a493c3eb06c523ae11885cd0c4d23a62c189fa9173003c117881510ce22e40e0437586ea1bca46ec2410425230e0008215042606f40e0889105ea230a45cc2f5117123461718156919317dc395821311870c6c45cc265017522460e082bf037922167b6874a90eb00240fe81be90cf08bc0078815057e070233cc02b0cf1216e73883a91cc5147e145851e907f135408c483d80560e8220cc5bb03bd105620c85a7082920c635286ad09e21aea3b6c3fd0ed9209e1d48362904b161438a480b858a044a400c01d03f207623f5c5db13f91ede2bc857f09111e6e10b82f704251e662428a170911075e27781d68f1b109c1eb47898be2171a3bec2350ee30b6410a42af846e0aba3b7c5f70ed7176c015821703ba1d9e109831905721c9a3b2c2170e4e084a39ac4410056161c22084430bb6117c087839e8e5717dc10a472784d60bdc05d472583ba07642e087238632085a38bc0230e2d1c860d0819b0e2f0934056444f8bae113a384c3e506cd1b6e00a80f88d47188431183010d3b157c37f468b88c209a432646798bb60e72324c6210c8b119c326463789da18d62bf80c28c6714a41f0436f84da0dba318c0d904ce084a2dbc4f10d7116ce2698659090916be16386ba8b531e6c11145a187fa286a034c3050c3a1c02033c06700ca01a443a40679186019c433459789de13ec08c451f82de143e00680f6889f00a439a435b89fa1aea1abc40f0c690d4e109831b04290d362a98559090d0d16045808504da035a022c04513510b6e022851e83ff011416d41d7808a143a0cac045089d06060228a8c81d301140ca40c3808a16da05dc04506b502e6326864904d201de1158212809f011410981dd03c208ac15c835a808b013c02285f3018620f2028c01d1ef501361f2841d07bd012e026866a808f0b2c10b4045809e011c02285c500a216a42d0804b086e00947d183df073a02ec29a8f3d030607fc03b80ae809701142e28357068a02e402382530426))) (q (q (ReplayFast.packedGroup 6 0x140438085043206a40f1848501ce01722a6c5bd0eae0f941ef841d0b721f141b283a30d223dbc3e785bf0a9a0a0468c83a9071a12d4242800d010e021410c80e70352078c02e8bd28d130ea41b2456d8ada403c3388d3b0b721f141b283a90c8e2f6a338c5e91a8d15b6807856c86bf0bac2028687046e071405c835304a60e541af8349018915b62b686710d12178433b8d528d1316e43e283650752191c5ec46718ce217842c78677880a288c1758579088a19ce23182ae8ce316e43e280df06ca0ea43238bd28c9f15442ac83e08c6f17842f38d111a2a1a1c11b81c505be0d7c13482528c0b18146aa46338916003407f816b19d2036c68c463189a216ec2dc87c506ca00a44f3456d8ada34e230bc4c5093a12121e6cd4505d204740938bd9075207a401d873f0e7a1efc34087c90799185600683328c2714a424345af8b5e00341d481e901fa184608e803a8c1b13142424333866603f2302c00d01ba24a467945ff86ca40244c545fd9a42036c67885fb85c614b440945af817a2f622d4c1e911c2072410c88dc844b14a4112863707c5164e27b84848b231544061458f81be34822c6c9fd04f515b606f900f1a3115a626a839f80520e7a2a7c0db19c5139e273853a872f0a042a6839706ce1f1c3e18f6f101217f40d643978bfe17ec1cb454d8eb61a443ab88091ede19bc30381ac8a930a4413d453b8bca0fa43ab45398a7217ac2f18d488a73353c2f28d6489d7036c67444e7891616ca272c21509c30d4c172445b81ba339222cc0df1a4511561d481e906ed03be11980ee88a3100c061444783ae0f8a1f9c529044a0bac2018968809f17c402743b18bca18120b3c5e702cd0d8600083608723179445b438f833226521afc5ed13690d6e18d88b886af1dac3f541238e3a048a19dc65512490cd61fe89528663092c392430d943a18c2184c76f0fd50c1e2f8856885a3008c51942058bde28520b1c5cf02c5080e102834f04050b2611889f8856b17bc5074261801a24ca12cc5f50ef908962f98632844717dc1f040c7804e031a0d7c4f7143d0646014822482d3176c41e415f865628120a3c5db108d0506164835a827f172c1ab413d8bee085a09ac5d31419049627f84b5091103d6182855b0e0103be2fa8770819714ec2cd853881931ea43c740c78bb20a940f040c58aaa1bfa03dc2fb0daa1bfa032cd3b0846351a018c35f0062051c018835f027a0d7c018819b033a050c45d4031833a00c4463835f03360502018c35f018a17e40cd8135112e04dc03d806500620cc4168891b0a9e13ac0638591113e114442981d101de0d7c09a813703360684438889700f60194018830911e20c1c06488f6818f0d7c09a8897026e01ec03280310336067418680f5061223c418388f7034221c417380c50bf2031c30b80cb027e18642d183430e261c5434f84e68197116c03182230f3e06bc06580c9805a00bc4c988e6818f16d41aa864c80cb06840cd835f026a04dc43880c5033a1c7c38d8617123a1844309890b01120194528407b8342066c1af8135026e21c406285a3033a0d0c12c8261027e185c306861300f61c4c38a86570dc901ee0d0819b06be04d409b887104c2185c062819d04b204fc30a890b0c26227c2c882e70bf203242288855066a05a2018c19b06be04d409b82e7112e06440ce834b0b5600c42c7859309be13942758917122a153c34b87f701ea1fbc35b86bd0d7e19c437f403183360d7c09a8137112e03142fc819d00620aa415a82ad11ee153c479869901ea01ec2c8889f0d7e11444268859018e15b448b869b0b5d031e38586890b5d01ee06285b1069616ac22c867314221bfa018c1a103360d7c09a813710e20b9c44b85b1032206742da875f1f960cec3f1807b0062241c22a80c7024a1ee42a68549076203bc48a802d1f6104961af8135026e066c483858d011a066c1af8135026e068443880c50bf2168c0ce85b5068610b44868443088a0f2c2f7838f0722245c2b680f50e261c5432b86e5088e242c03283f2818f064409a82e71f9611543f788570ebe13840d0819b06be04dc43880c50bf2168c0ce834302be031c2c6806300ca04fc1d8861d0b221bd435e812488ab06840cd835f026a04dc43882e7018a17e40ce845508b60ec430b8615027e018c2d4415f8ebe1ee4270815f018d04d61af819b026a23f230bc19b033a236409b89188b5f16c41a886b88a9f0d7c2a789de8b230d7c0cd819d0b2115a611882108a9f066c0ce88da8a7b06740cf848b01f513a60cd819f0002045223fc0270229111e2f686170da50c2e37286e10cae209216ac30b0ef60b521bac5e7088d0d7e0cd819d02aa2bb2189c5f1042d0c3e32c84d309110bce32c84cf09110bbe383869485d717bc20283e0856312940bbc655090d05764de89be8277178c41c41258e26032606486c50d82247a064c89d11f903160cd819d02aa2bb4064814701890326062819b033a032409e88ba8193050c062c13b0b6a0d5423f819f027622a409289df09d60ad4274819d118e068443e835103220d54130845b0192031417582ef02ba266c4a6853d005a00bc7e4892e8193067c45481a110fa066c47e817706260c3c064896d135a00b40178993125d031613080c4824b13a409d819f115206740d0887d033623f42b485b105e6049415882a9055a) (ReplayFast.packedGroup 6 0x946168824d04a21d92223c437004a111a3eac4370fa9214e012885293771be47d048db8bea236a400c299100121762f9885c8fdf17cc3f749b58bd237c2150c4ed0d510946150825103c126b62f48d4e8e3f178c38f499b8bce379a4cac5e71c4d264e4a386e692db179c70446cb8e0e1b2a11ac5f1046a0b5c10a496984de035a48bc5ef122d259e0f1862e86570cac38a49538ca63ee2177c5e705dd239e37c88e71415253637c8684925f225440680ba92530a5c4a2492583c6072a491c5e71cb121662d885ab0966216248fc5e90bce3c1248ecc790bd6320248dc5e90bce36c248cc5e717f1245e21784350186100428c83e0922b100428c822292231e440e5490d8b021c4a1dcc3b9041d229e2f288a6888f0e7422383a0906b05cc07d42ef8eb620d41774895845a2252223c9c7086e111c4c6490b84822b92483c22f125523fe11781c091fb17d410b48f78d0603d607a867e91e702ec20682dd041d23c64d3804491cf1b7418f871491b72564117834c91b309341ab48c78d0a19f416185b6917b0e8c1cd48bb883a0f9451248b98bca3d4245bc5e71e2522a62f48690913f0fa42f28820913b3b7c2e48ee0913710ec21980c290431f147ad882106c5225e29782ea90fb17a4438c4271eb9217629783e090b3067c1a5819d06a20a3c07d48578c3222f242ac2811dcd214e21b89c712691ca621287290f75214677e85cf1d5d213670085d11df9211e72885c91ca51fc677d85cd1c0112563f88494907b3bec2e48efc90731d1c3c348259b7a17246dd481b9cc6174c6f2480b86060852372c5d10b9a16fc2de852f075e0b8c1f0822d0dc9201610381b88edf122c3b747f794561efa3f7c52f07c51f8e1d4879e8f97148c22241fd83fa1f0e14281b88f7b08bc1d7429b853607823dcc5e11d1d1d9e2de85bb049a15941688767065d1e7e5108826818f0934063477d83ba078415c82088ef717842f38e148ee30ea41c4476f875210a2372c81b0dc91dae1d1837a8ebf08a410a47198af2285a33cc3a3083a19e2043d00f010d1bce0b580f88d8b169c2ac83448ce30f8c1ef85770aa614d2318c2670117020c44d808a810f0f3404345fd851e0bfc07c45718bd2237a1a6c19d0342020a0f2c2ff05fa1b140f243118bc61ef20f2c34905fe0bf406b808281130bf417a872a810f021c37986711a76356c38c8571091607940448941137502262df8485090e15dc11b868705ea03140448537029a0a3c00681e7858203e2044c34d0aae0e540458089000a09ca0f2ccff091607944a081e70bfa179431841e799fe079413e80751ee206b410c85bd04260d4c077828f069e094a0f2c491091e16fc245848709fe121425a827d0b7a14e403a875b0d2216e47b888491f0e1f3c0d681ab071608640f281e7074a0c42392c46908210c461c68539042a084c1658241039a0c444678d4e8e3f1bac36747198ae216fc245848709fe342c385c5e908463d7237ac5bf090e13fc301460b835a182c40287828ae334ec2df848b090a12d4243852919fe15c4511841d071a3ccc34086ef8bce357a2b8c5bf0916121c294863704fa16fc243852b0a5201d47b881ad043216f4395835305ea0b92188c6d10d9e1bac38c857106221bbc56187b88de726446a846d5888211ba0b7c00d02de08cc04146d38b5a1b2620883448d8b022c234808288a30fe422844c18b7e16ec26046c19ede090442881aa8d7f1b5c35f44c18982263c24246bf85f61bfa085c027024e04a408581df03c2099410446b78bca0ea43e5469f8bc20fa4488469b8a1a3d9a31ac3e308ba18d2339c0db0ce51a6601382991016077a34bc5bf090d19ce675842319d118de2f085e71ac918ce2f085b88c2b067c0ce80f68c0b099c06b45af86521c4a2b6c4d30d5114f61d48bda87e717a42dc4087810e0f36013901086bf0864165872a82e3193c2594087810e05c41af83f309160f342f481970c610f3624586330b721f3c2df8485096a0ba4467838b0752049c5eb435f82e2122c1af86050916123468683cd201e34e21afcd03091a33f20b8c17106be0fce24585bf12cd0d7e1f9853d0b7a17842f3835f1ac914f624585bf090a12d4245853d0b721f3c2df85bd090e144428e852b098a030c1fc83df083a15b41c68ce88adb036c25a841d071a34620b8c56d02e2185480785ae8c2b16f42f08615091a0d7c6b046158b7a354c1afc405144619cc1af45af891616e43a08605091612342d78d3882e314f424585bf0b7a344c31b848d1a1a003424282e901fe121c25a84f302e2147406183f907be10742178f371a1115b624585bf1a06123467e861513b5021e043856d0bd217842f38d491a9e08dc1d7863199d6036c68d456d8ada18c4338469589a20e7a338c0870ce215b40438d3b0b721f3c79787db0b7e351c21188cf096a248a2a6c8cf036312d40d88488810f15b42de8cff010e15342f085e70d2a288c217835e8d2b16f456282251ac9153604385bd0eae0f941ef842f06be0d742ea4087810e0fcc2f085e70cee35921f9c5bf0b7a0fcc29483e308ba161422240878b7e16f42dc87570d221f3c3e283e51ede0d941f083df0746147420e844508c60abc2a68d3f07520e340438bde8a9b16f43ab83e507be10742dc87c506ca0e8c3488f6f0f9e16fc2a68d3d07520e345ee8087896a)) (q (ReplayFast.packedGroup 6 0x295c4368191077e018c0e7876d00be019c013802106a20d0c15385b309162d7c5c48abf06ab109421441cf8342067c38a405f90da018c1a1834b005e14a429582e50b6a295c2d5872b00be21b401780631e7a019c01385b50b62295c0c883bf0eda073c1ed8354839f21b40318f3d032216d42d189c680cf21b4031861b005d018e0d0819b14a21c5c436802f00c614ac06d8aec80c721b452b8191000e168c2da843f0b620efc0cd819d0b561db44dc80610826018c06d8aed02a2082c4de4063937206840ce8067119a21fc031894e81230f6408b402f90da295c0c885b1034216d40cf83bf005e006c0038056805f0d2c018834314aa21b4172892109a625e40c885a30b6a00bc2228fa280bf255c03f83b2805f21b40c88a570eda16d42d883bf069600c41a18a5505ca248426989790cb6121c24584b50b46066c0cf843f1196009c50e802f00be1ecc3df402f834206742da85ab039e082c00189b900c2019c209802f0122296a465c86d06860d2c0188a5505ca196c49084d312f206442d185b5087e295c3b68487091612d41c587c90fa23d2c7c3805f04820d945b588cb163525e61a881a103360d0c0cf80210e2e25e202fc76d0b6a16c41df805f06ca2ab252cc5b10b6a0efa52bc6db10d929560cd819d02a51b6e0ce819f094e1b6a529c4a70b652946436835103360d0c0cf800109d2293e08984d3054d2936215838893d3026c7d281c890db037c5cf435586aa0d0c129886c938f11141ef447f8b62168c1a8819b0686067c26b847f054d21662d885ab096606740cf80f900262162498c02904a9240e2e7895287bb001c0d0819f00aa015c0f183a307b922ae0c884d316fd02460d0819b10fe240c04889e8805f06840cf8931115600bc43f49bd8b6216d41e3876d10db017c55f47b39e662afc3dd8b888edb21b45af46dd88561b745b847158036015a36ec423084e2aca30dc19b033a067c08a83d988fa03e21d9cb3506a206741a5819f01be2d6c30a80f909520a3a106c5a3033606742d5815302a20b8c298415d804e0834013800300fe057400a8adf01b62cd20aec0270006066c0ce815302a20b8c0ae852b002a186a0aec07f0b4616ac5ad815d0a61083603f80df04aa2cd20aec34b06aa1db203fc07f0766006c03fc7b306ba16d42d5895707ca08341ec807f02ba036c5a3445781ba2d0a057c1a1033602ba0aec21908ae1b7453f8adb02ba2a7c06f888b173e1d143e08191137a0d8a0aec1a10336271c38b815c8dbb17dc4518b9f01be2d1a22bc5f7149901fe3d9820d07b20d742da85ab12ae0f9403f80030052000c010845682bb2b5c52f815d15a5115e2fb871508ae1b74526ca5314bd1b762da835d0b620f0410c86dd14a226fa36ec19b033a2c0c5518ad307520544105805e88af1b7422b80db15f9115e526819d033e07a422b88868e2b000c527871494a7228c53880df14cd29461d489c101be2cea527c0030432009c59088270f8e3dbc57c81ad149b09f430a47b386ba186e2da85ab0f661042106c19b033a054c106807f0c361b7452f4715804e298a36ec0db14cd186e1f2819b033a054c0018fa3005210743f18ae301b62cea106c031041a082c1ae85b50b56255c1a58355047e186c30e86dd00421b747d185a30b6a00a422246dd833606740a9803106ba06841a58343015a0b9436e86530cb6216236ecfa30b4616d41a185030dba1c542eb84449497004c525405f8342066c02f4a4b851a1852476c7c5104d21de2d8819d0b56067c30a80f9051a12ca436ca7307522de202fc8ed00be21dc04a886c80bf06840cd805e8eb30ea43ac4a49825612b407c4a47895612bc061483f805220fa098c013026203f2522c2c712eb09ac103489989ee22620f0c97503c20c9c05d4a4387d63d3a2dbc4f9022d164e35c85b70b2525d60ef826503c10c962f6832489431bf44ba84a10e01290627984f9090928fe13780d8947b342c2118d0886470c8c08c4a3b86021bfa51cc021023128de00d8112946717340de4a2b8b76170430f41fb844e07ec0de44a1894205da0f9c84f0e0e07ca2a5c01b000e049c2a54a21854a28e24fdc0f701fa15740b947eb83d23e32373c5f50dcd1cd622087350b0e27ec3f54a1f946e111250ec027022525fe00b897e942b17dc4b14a11899a1222505c64f141523ae2f888ea903f154c1ec85368da317dc10941f38da2212440f40cb83e6032a0d9c2470365202e4058150941f255c51241f38a6a154c51241b383e606ca189c313047d076601181d883b7076c2e082128367089c50785c10b7a06ca507c227048e084a051c08508c6028c1a2455b8c46187c182855b0dfd28362e185c107c2121c2448559141713b431a49fd93fa0dfa502c551095214d2501c3eb1ecd19fe1f583d487c70adc15e867e83af075c1fd819507c527f61c081d7090d277613189dc8b2b0a342ca49f988ba158420d49e782d6022a47dc3a911f5246e1e5891a844b17cc1124829940620a244ac013112907f600981fc866b17bc19a45698bae15a24aac5e512a9277e165815893bb0564193825293a305ac0a848d985820a3a45dc0490ef91c86015872111b10a6e37c86dc806700cc03742518bb2008c1268721053609423f2c231125506ce0dd81b303791d9e01187210ecd0e1e3f387e51e663d2c1c388bb06c5) (ReplayFast.packedGroup 6 0x5ac1308a4908a214940c3815291af17247864631911e172406f8f0d111e173c06f85e111ae3ad2041c6310105235e44780df11ae0fa477848d7911e037c46b89011fd9245e006816b010524062dd83a3073e3b5a479c0bd187519ee07c867b01ed235e44780df11ae0ea4478c0bd18a1235e4478543106b037c778454386c61f043ed899685c316fc170848885d30ba441a443f8af200042a1837b0702117c2df843f090a14440ca4137826e0592020c46b0082035a466c57908851bf637e8305127d1a5e24f9017093e1a5a465c2fb0175230e2bd853091570b1c05d489b85be02ea448c2e506360712447c655111d0f061e0843b02892226010901090ff134424148778ab2119406144cb8cb2132c24442f585ea0c6c05d486f81be03746c8486d8bee1fbc29782e3061521a60d980bb05ba14ca42cc9af1315210e000849909f629042df837e9073118c51f482b86920cf4129820e9053062c0c180ab042e1e6c17244e98b2211742688029086e10d4241864f09d1202e215824313d11ffe3ff8c0c900f060c08947ff982a0a045fd47e99bca07a470f42218b620dfa0f5c1e903d60882191c323031d1f9e2468e8c8f67060c0a841e783ce0a3a24ac4950ffd00be00a84a7005d1e8601382a509a63d142d9476f8af205123b6c5db02d2284c2bc80c28ecb15e42a8849908ae030c0c088d68e4f0e842e184848e3300840c181148e2b0fac2f584250e5d1b7616b880a8db7179c4804675824e04520fcc297039a252413d41f783ee07e405d4635890a1c64244461f868e0afc4fd461b8a0e3d72017c02f090918567c281c8805f00bc4fe45b5805e23c22d8c02f148d16ae0178a0a8b4700bc31a4591805e2832299c02f1429075e01781d689d300bc50f41e1805e078226bc02f125d13060178916892f00bc479447f805e256222bc02f11350896017822488a300bc2284413805e258a164c02f0591103601789a087bb00bc20643db805e20a21ecc02f0ec90ece0178726870f00bc49d4377805e230a1adc02f06b50dae017893686af00bc4484351805e24f21a6c02f12690c260178308869700bc1ab4343805e20aa027c02f009d0116017804485b700bc16d41ff805e07fa0cac02f03290606017818081d300bc07440c3805e030a05dc02f01750b86014802f0b760e842bc8a13090a13042c8420d8b76009c15281df0d520b1c33a84f70d7507ce2f482e0839f13342908488834320e4445419f8bda261203ec5d300f906762f185b88337172c1bf419188461cca0aec3fd0bde187a09cc5c9137502be00380f88123122c7a7408f87460dda031c2311465017e2f28806806b090c1ba403183d206aa017c02f017a299c02f8b3b006a0d2c1a18063006229547d182e515b6107406e8b430db6196c59a876f090d01fe245842880c700bc02f8b3b017a299c01a85f70b4606840cd834b0b6a0d0c0318b430a5614a436d82e5166a085c10a83a9048201fc1ef841d011e0a443d88b150e2e1112047c19b033a067c08b811308fa019e00080f880c713fc017805f167602f45338035033606740cf847101ba2b6c297815116ae0b2c03184b508ea13a408b81150c2a03e4013827d092e2c540338b3510ee115457e4067805e00d479e8aa9033e067407c861506a20d2c258828f169e019c421871f16960ff4475406785220242031c19b033a00d401780dd15b60544165805f1676067c0318b35002a03e424584b108f62d3c3f387e91e663e641c6871f083a16845a54063806a11c401780bd14ce017c59d85b10b46066c0ce819f06ba0ea442c8a4b15fa0e1c23d848b01f20004274811309ae0a444e488fb1629017e01a802f0336067c0c880291686045408984b509aa0a445a980dd15b6295429782ef16ad00d60178035017a299a01ac02f006a2a1c0d0819d00c62cec4dc808507ca2cfc02f8aa9084a0d3411b8b4b0bca0f4c3eb8f71103a2bf410c88e102ba2c52031c02f006a403c543405f8342066c02f4035805e06840cd80351552017e38b836b00c500d603384ff005e2cfc2d181a1033606742da819f011a023c56d8151041a0b8c0c88b57167610fc2f5842500be0f5c08b81150fb20a44013801b1e663c9458a8a67039602dc01a8388811f019c27f802f167e168c0cd85ab033e04cc2998191167610942f4805f07ae045c08a87d90522009c79289451629019e0178a5515b6019c0c8845680cf067c0cd802f011e2c540d08717155228741528a5515b62cfc2d185b5167611fc21f842500ce02dc53380070db629640e7408f805e295456d8b3f0b46066c2da819f03860dac59d8063155210fc2128067016e299c00d8a37022a0a4425a83dc80cf06840cd819d10d221bc09c888880c7168c2da843d015d00d601a886280bf12d401781910e522cea017c02f10da06440cd819f00be2874152819b033a018c06d8ae300ce0b2c0a8406781b62b8c0468b7f08e2168c0d0819b0b6a0d0c52a84ff138214b45b8843f17021c442f586dd0e0e023c0f940638342066c38b8ab280bf21b40c8802f1642017c03180211566019c3d080919e4a2512033c86d032200bc590805f14a2066c0ce80db15c618540a8827d059609ea031c86d06a2066c1a1819f149e045202fc02f10da066c0cf8291052e22ac08b402f90da066c0ce819f005e018c04885b50b62))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfac76b8f0f19a60a0432390110042009c0f3848b09c509761f881370066037c76b8f0f050202f462883a906c609743e282190b7217ac1d78f108fe70ea40f488d28ea3122c22a43f1866604dc1f887508f07109c69c43c588460f141f9475181be3b5c70585bf0b7a16ec2b38f0d0d3e3bc21f8c333026e037c01483f11ef637fa1f8d0110b7617a403a8f4b1ef632341f588450e5d0d7e71a900f19390cce09b835d006616ec06f835f1e1e02f462883a906661e1c3a88f0d0b9a382c14081ab03c607a4724802712120cc412381df046a0fc23a8c5f9033a17543728f108e9702f462c466b8bc222da271cc5108aa39220f3c16b001a079c0cb4447801a065c0b5802103cf07940f3435f81be0d7c76b80291ef6382a1afc03301be0dcc05e813706ba00cc2de85bb01be3b5c223802909c63544628901119a602dc1a6841d098204ac2638119022a0a440ba80990e961d447b887a3035a0d7c13d44e383461752249c3e510b90fc614c80ba866716f4026c7cf0f8a0e240268362843b14bc46841eb80523dea051c001014504de0f580df026e174c75a413783d6037c09b8eb50b963c3209bc1eb01be382c0f5803301be0ccc75c8281017a30bc09b8e2903d206ac3c08f711e4a01d40e485e304820dc475d413783d6037c10e80bd185e00cc75c82810bf2009c8088cb7043e06b43c3874707e23aec2f1813687e332dc05e8c2f0b7a14bc42e845d07ca106c445816d1fc234b209bc0df00663ae4140821f035a1e1440487831f321e1c3a387810e9a16f4375860b0cde19ac1f283f109c61d9c1f083df092634b427f841d0fe602dc38f877300d602641738136866707ac01980df06660dce1408f0e8667005405e81eb006616f406f82cf0432087c1b98939179223743f542cf926e06b210ec1eb066600cc06f8ef51d5a174c2e58dff1de60a042f090030b963bcc2e98dff0432087c1b98cc883d70ccc2df876b03d6087416785e31f3a14b478042cf843a172c490421d8ed60ccc75741ed817a30b20f5c76b066607ac2e58eae83d70ccc3b5885112423abc3b585bf0ba62e1c5c58e01002a3e7414084ff0a5a3c0403a8f2f1ee23e6405e8797035606b438f8c471c7e07b410f821d059e07aa490c76b06663bea3b5c5bf0a5624842444333866624f44b1896f12f216fc00a8f9d094e13fc24284b50ed525e62e585bf0bd63e742968f1692df258c2e5833301be3c324b1c0df1d6a17a44b1454d8b721f3c2df854c92c724f42dc87cf12de16e47ad85bf091213fc7904949817a303a49ec93d129224f44b0c0df1d6924f619980df0b9624f44acc9311db124f62e582e11dbd0cce49e83331ee2179403a494f804224fe0c18882841b16fc269820d0b6524f606f893f1d6a179449f893d129200cc2df894f00263cf42dc8d330f9e3de409287ba929f179449f893d129216fc2dc87cf129e122c4ac8961096a275c24484ff00263de479e8d3492c31eec0828d2e92b317947978f990b721f3c03a88030b7e1bac33782770e3e13fc4b78488929f179449f85b90f9e25242df896f090925261708ea4927b24fc019893c928b3cf40788fe0927f174c49f894505c237d24a2c93f002a174c06f8fd31be524fe2e980df1c16005479e85d30bca16fc7ce84a709fe121425a872919fd0b8626882e0925f109402c4333806624bc13e8281127e00cc06f8f0f002a16fc2538333090924fe0d1893d8bf21752497c1ad0432087c497493b848e02ea497c1a30bf200cc2df80df0baa0dcc6698f9d034617e42ea85e5125d24e63cb8c9c925f13fc0d1837319a6148428a892e86e7005479e864702d60984045837306920d3c14780fe925f16fc00a84a71e7a121425a84c509a2030c42b8cc10e5231c242bc40904c1213628a8938902f0ebc171852d10ad1dae2dc8f670f9e0f943b5838a8cf7129c4a04631843e400a309c4a9128101be2f285bf12c100ce019863109a224bc01986310b9e036c0378d9d0cf60ce44908cb909fe2a3c757406f925e00cc31884b50b7e036c0378da7067212a427f86031b5e184c6e085e30b721f3c44086f5817a2fc2304ca1901f101be49780330c6212d42e485cf0cbe248437a8ecd109a0ce426284cd0cf614b428a80c31996105478083ef043e178c03a85b91eda3d2c40b87cf00de0d8c304838d016a0e8c321841d08dd1bd601984a9125e1bd4019492f806618c42e485cf0cbe036c75e8dbb067212a449089410cf613fc41e8f1719b617ac50149218b7e16f429585ab090d00ce2e480df00663c3246bc4f301f1189605e8c2e806702f406f85d11c1618c406d8db30cf6334c10f85cf1d6a16f42dd8c5111ae18941d48ed7005200cc2238d5113de24067b6888a806716ec1d185cf1d6a0ea476b839d083a1744705821f0bc23bc441083d30f0e1f5c0d48f6d006519ee006901102d6042433d48d78b9e3ad42de83e507d20fbc49d8ef08c63173c2de80df111e18c446b8921125e3ad405e8c51120218941f283ef12770f7c49a8cd28c4b174470585cf1d6a26fc724802720221894669490187522402312c5bb0c4a0d8c4df81e30f8239243a2888b05a23542049c1c9012600e249bcf7113dd24d60069011014705ac051492f81b6037c4478db29243036c06f888f1b66086406f888f0c62235c2e88e0b1242087c6694921801a) (ReplayFast.packedGroup 6 0x360c045c1e90115042e013810b01fa03e44d38110826f020c02dc0db1b39015602d805508d60efa091c127000e006c243848501fa03e426682ff0aae0a3c15f840c823f17f407e411185fe0a3a048c0150f2d022e14b81a4810f0fbc10f860a810702f4041825d0ed6311c045825d010e12d4041876b026e0ea4048838b01821f247a5836506c6122c1f289410fe206741f78e0919a2004c1178932812304dc04583a90106024412e876b01821e1c0d681ab0432078c0f485bd0b7638fc0138850811709740418110810f020c12e82e10ed63b3412e876b0106275c09b80870116179c627408b84ba1dac04189d70b7e12142458091026e0ea41b280c108521efc3d2882f1e660e2c045811f02463c0412e876b010616fc242848b0122178c41e866d0cde1abc36185490435048e7858e450bc6115478185cd1c0d047e12e876b0106275c2df84850916024408f8f00811715ac12e85bf090a122c09b83a906ca1efc39f80330ed6020c4eb84890a42145424e80c30892253c0488027041a4044045811f0856353a08fc5e3107a19b4337868f0d8609ea045cf071e163534667866d0cde1bb405b8123006d021e2dc80c10752311a041c11f0116024412e81370066064c32390110bf6008404185b90a9a030421283a917ba17340434083a022009c01086470b7a17ac0b5800d038e020c10941c7845e08dc0f38c611c2a1d4472c4193884615342f5819308520e2424587c912823d2c1b183eb19bd064e2f583a9017a317c0bec35f0d26000a045c08b04ba04dc1708cc107d617a41f8411f84ba01bc09b408b826e0974170808b0b7e16f42dd85670325022e019813704ba0b84048811f0116071c12e82e1055a0a44323809104ba0b84019829702fa06ac3c2880905da122c223901085db19b43578ee3043716fc2dd856c838f022c13c829104ba0b842df85bb2022009c6e882971bf6134c35689d709121c146fe84ff0bd615ba045c64704ba0b8409b8033038e086c808800d02d62114010808b00de08dc6fb41c78122097417081c7055b0f3471b41c78c8e05f40d2cffd035505f60f48c3c823f191c6fc8373202200343cb80211c76079c0f4848b110e0fa444e409184ba0b8409b80330b7e09f413a8091023e05f40d281c704360a04808800d02d6065c07b848b0212275c2448eed09fe17ac7a8889c84370b84808800d02d61e5c01080f71ba233e408489d70db637f20e3cc890502330a0d2c5bf0b7a16ec2b382e1032701bc76f417d823e024413a825d026e16fc2de85bb02fa159c0c983a9034a191c0378c5a834b01bc66d41938b7e16f42dd8567032601bc06085b90bd633843498f7a8327003c00180270b7e16f42dd856700de03043c885b90bd6064c3de8e588327003c13e8193039505f608f809104ba04dc019817d0502069406083f2834b33741d4864718b905f608f809104fa097409b803302fa0ea46478647180905f60be85bf00de030464885b90bd6205c64b417da022065c010848b06aa021a08fc09104ea09f412e876b026e00cc08f817d034a0a046458647202200340b58c0101ee0ea408480c113ae16e43f885e31c1106963b58ccd1c0a191c8088c4b004e0ea472180c103d224420bec76b02fa0ea46658647188d05f6009879701821e442df85bd0b76159c3b580131ef60694349817c834b09f40e58ccb0327078c11781b8823f0974088c2e10ed63b32048c25d05c21dac0488ecd012209743b58137006616f40888281017a312c1d480c10f0e1e442dc85a91c861e5c1af85e71e11044608f8110818316fc3e787c501820e2a0bece41033a391a08fc76b0fe20fbc05e8f7b188e1a4c41383111e0104463b580bd18020ea43f883ef104e1efc3e28f33033a0e2c4ec8e08818312d44ed8364812304dc1f5827504ee09f412e82e10ed600cc2df85bd01b60ccc00080210036009c34980910a860a04060810901fa03dc245815b06ce1efc3e08f250e8a01c410c81a5042609040e388468183122424284ff09160d9c7a787bf0f8e17ac7928f6f1cb616a463140918d260fac030835d0bf2179420a86fd0182122424284ff012103061f584cd09a60424088810d135623d44d888a505ba064c38d82ed055a1c444d98575062e05f43bc847303a21ebc08f81210182086c1d686e28a8718642a1469393ae14b4171810d02b1186630c8df50e2a33fa30cc5bf0b7a16ec2b38edf0e2a35622a1c5bf0b7a16ec70885671e2d0cce09b83eb04ba000c19983f10bd60d7c7bd8e1087e316fc4af4333826e0974170803305020cca1e8c4ff1ecd0d7e4a0852d05c603c40ab433380060ccc1af4373817a30fa1afc00718b90cce1f58ee10752150a12ec03301be0fc41b9825d01be04dc1f883830052186419983d106be3dbc454435f8b7a16ec0d581ad03c607a410c885106bd0f4601485bb07d622dc3c387c51eb620841b185eb07461a4c2b4841d07a213fc78885bf0b7a0dc41718992916f16f42dd81ab035a078c0f482191c9221460ef8299042a084c16e82d712751866199825d005204dc06f9011017a2f241f583f3005216fc2de85bb0f8a20841b185e50bd60e8c6298c590d2615a41d7837105c6251c30c86de811f023c02b484586920d3c1474333866620d212ec33301be097477844e3817a311212ec3f1034604dc01980df04ba)) (q (ReplayFast.packedGroup 6 0x11941b483b7070e120a2fcc015094e17e234dc8a9094e154c2bc89048cfb005c16442c38b860c0435c834705862592180c5c30d360c0433e47df80421f7a459c5530ab2120a455c0250735181623486048e0317043ea430186021c02454c4a709050ed62e28486826b0ed409a4203804e006c101449f8b9e195446385550561004624f8010914b0eec06146a587f61a923aeca250eba088a44ec88d0bde13041ef488d8bde10041fb84670b4510be5128223085e1992443c7071cd50b6e32d80c305b6284243bcf2b09a2170c7ec486986e217d436e893a89bf176c24284df0911218e2958590879330a42f18c22873316742bb83c90731199628e866490c310041fb80c290bf00cc70e48519bba036c6b7484781be35b2422cc93091a321a189c32106320d0419e8313041d21062f88720907b078c168480b816e202a2dbc4ed0b6d20e613588aa8f6f178448f42f58b7e1eda022c249049e011417a821489bf00ac26f40af824e02ba419c5eb0d2117fe24685fe905f1694304482589164032411c4b5111d207e06f8cd2902f12d427f87288e3b185c02a471b806632b2247c3a90ae50e9e24783a706c919a638d871d0cd11fee3c387910b511fc600689e689e713cc23347c78636232a30ec021016512f6182861d14690e162b5838509b612f2342c5c90d0a189c384c48b0e111f0625880fc8f7b155c46147af88ba0f8420080c2887310e406147ad816a01aa285c2c5135114262848e8d0a1a39ea284c5090a163a1235fc2410695199628880c287831afc1b48823004a0f022a8c2a50cc9137e2a8898f09bd079e01081e68783167c1e047858bd23d5a261c22d098508f62f5823c8edb17b43c246cb8bce1b2a26fc02b0ed904c6142813089af004c26b41d78a56075a090c4df02410b2616480028ceb006c33a415d8b9605723d2c579103d07ee00481fa8f1b003c46d45498cb2152235fc4f510ed16262aa86be8657162419547858ca6239a26bc1b309ad1de612380768ed317dc449421f843e23823b2c26706a6094a318c3270642044a17ec70305f915f627688d681ff12cc07f432981ce054217ec32906361b7a0c7c57d063a053c0c741398ca61be431885c90cfa0b0c09c82fd0bda08ac05d82df0dbe23f4194804488cf154c2bb80c2812b1eb4431885f012a218209cc5c90df217b4310813908ce17b405c475d8af2145c21780c28ea310ac3ae43878a42030a1b5c35107ea0fec1c3836b1f451c560148a128a2b145425184828dc3172c1fe85a1066a1b82388c65909111b8680b88c508be16c21adc5cd0d0e0d6c0e2456d8ada213a2afc2150dc2157c42047059eda3d2c038836702b6281a37ec21f11190c8e19181148ddb33dc0f48bd480970a0402546e39bba037c6f646c3886600941da839a8d4b0fd406146318ca617244a642ab80020a94155429b8ca617b414d444f889e13542eb86590a9216cc1708f2b0eca18c20ebc01503ad143e146892b06aa2914341431f8d521a9418f890c88fb05ac28740fb88fa053407d46af8b9e1954017469b8b76170c34146938c6610ac3b4466d88620f7a318c029131e25ea30dc65b005d186625a848b0905182e2d184888bfb060c2fdc127146d17e63ba837e8bab0fd42d840a381460f7a2cbc5eb0c351656010880e8b1b0fb402c45838bd6109430d40a588c602922c0c55d096515d62f48c008adf143430142738aee14da06bc27301ae11a4311456d8ff60e322b3c5e90f19152600085438bae133c1d0c489090a0aa61d08a130af215444c780c282430aa409040778be201da25ec7b51f2a12f227bc70d0af6160424144c3844e252c05d447384ca0d3c1a085f507b10ece18c81c1037e0ae41d942a189ee0a8222ac4250711112632c8487090a144426180c2888f00040ebc4a71f3a17142df83e103ae0dfa206c5830b0e28020ebc369090e120c2e281d687e30fbc41340a5814a18121e9c4270bd20fac1e943bf856e0a9c19e828e875b17ac34d435f802622540df81c104d602ea159c5db05650d560098594866709bc0694317858a081a188c80d112a21a20c9c68100ea3c947b8819303950bfe1f5883285db1794318411f81fa0adc08f42bf8bc21a047998a4c822300a41cf8675022a04ac1e440ed88460e22041c59712f500ce06d808301be36cc04180db05c2369c088803303be0afc07680c11b5e06741128dc081db0afc0378110806703b401942bf806616fc2de85bb0ace020c06d8dba811f0a444924033806604441ae808f0ba9079e1c988390165023e04180db1aea023c2fc808301b60a04412408f8106036c6ba81e705c2044404180db011e0ab605e81df9332369a047c1e705c2020c06d8da7011e079c01381110b7a16ec06087870f4a06ac0d681e30432077c148858c84bb042c24241c781be071a047c08f03cd086e00d88b283cf037c04181c781b636ca0c9c2750355015600d8007024e015209bc3ef0ead023e170811106ba020c01985bf01b636f46ba8d831b4e0a0409b8489090a1544245849d08aa2fc400d8007024e19d402a857d0646078c06180d1011d04de17080db0106369c0198dbd050204441ae84b5098a134c6df829711f62fc400d8007024e01540f181a48223020c01985bf0b76037c06d81370ba636f46ba8db30502005425384850b66048c6df8bf10216) (ReplayFast.packedGroup 6 0x360c1548dbf0bd20f663408f251b2a0a5c49487c119de2fc479d894b18f90b6e27f84851eba122c20e88bd066d0aa60178d9c83a7126416d417f8486213a085c339079e223a00fc5e9084616e47ae87cf12e5001600f80050d62042c0e98daf073233941ec8d9a82170aa4002c3b9000a074c0bf8daf003e246c08544bb802a3cf2252c10f031a1e6224fc54d10310f663b6887c853f0b442b2824d05320a7c1ec43d19e6617a434043b99b2a0e6606f8db284bb129c24283cf1f39042e00a825d094e16fc80b810b07ca0f44454425d802a129c12e433b884e165a176c79d00ea0b2c7b883b8800b24846d980050553007400f421188520e2424587cd090e1f6c3d5420d884a1d447ae84b509fe1c42023cf330ee10076269820c800b36cc6df8d9d1b5e001400e89631aea011c2dc8f5b0f8a36546d38dbb07d20aa41b1899d0caa077c6778dbd1e760a0417640479b5e001400e8963003e0e8402385c50e41012e38b824d05a209bc45d8002803b36746d7801f000a35d400e891b009636ba027c0270be209344c1879b009d012e6e080271b4e36545778aeb0d223dbc3ad87a30b723d6c2f881c3124a1e2432a8dbd0502012c108824d202233bc1e98c7c803b36bc002891b003e210402340058cb636bc00287f9122223a449d85e512760aa449940058cb6007c6d785ed0b8e23a42f4865b0bda171c1cc801d12961c6c001800506750e6632d85ed0b8e00ac4a590110e35007600e833b83be16e40608da685e70a0436042f1884a1dc2023c4d110961a5438a88cd0746253a00fc9211b66007c5298046803f24846ce8db31b5e007c02384e71b750aa61f485b912961f147ad8c7d104e26741548bf0803f36cc0e980471b5e19643c4801f1b8217ac6d385b91296030438d864703bd0aa679d8cee803f133c32c82f30c6a12141548a17003e0e62158c6590741074e4908936834b00347ac41238502074a023cd831b7e24846ba8123008e0ac46d98daf059a246c00a81a517e216e47ad86811e66369c6ca803310323ce467741a5834a0a5c6ca41a5834a17ac3e042cd8eea134434d884a856336cc091817f008d06960f48d9b1b920a5c14081a484e7108c3e9417f894a0cec158849f04e500462f8840f002208dc343807b0c4d048e0238daf05e2048c4818dc7059a370c2f2860102fd0b36166865b12190bb66dd82ed18f9048e49082f1008e36bc346893d059a12ec7dc80330246364a25dcdbb17e212ec6ca468d9206011a300c6911ede07a44a681aa8977179445f44918502022a1e7c4ff096a1e12178c8db108d0b362e58fae808f011c4728daf1afa36846d185eb1ade363414b87c117d620cc7c389290032339a14ac5eb0e0e108c365863b0c020f3a149c5070c05011e490804684af0fac41041ef81be366a023c0471b7d05fe05e8bf6808f011c6c1404b850217ac03a8f71035a06ac12b875b10920a4c14a817f03de0bc4166804b0d1a1b320bfc29505260a042f580751ee206b40d582570b721f141d387cf11021a243b884bb0d1e124420f817f0095011e4728db31b5e35d43d3889f12c6011a44fc89f12c717ac2f28dc4913f16e46ca8dbb052e1f045f8801f113d1e9e6d7891b0f4d257e2e487888f4f17c434086911e4a3dbc3d38d95052e073412081c5042231f414083eb1ece272c6de40478d023c944b1895f12ca171432a804692cb1a0479289630b723d6c03a8f4b1296259400d8955202231fa4b2c5b91eb601d47a5895517e5258e0f489e51b1e1adc6cb495f9252257a108c27b035a0b2c10c821092bf363c5f48425003618e44e18c74808f1a447b786811e4a16a44af82970f4e02f45fa81cd05020904023827a92bf339400c8be8929f0cdc245887e929b0a046cc494b87d6257a49ec65b1b6524ee0198d9691cb23946df490d921a36da472c91f11c924e60f1821a91cb239449b453b891a14ea46fc4b911bd23966d788e5097215c249bcdb3124a1fe2499c0331b1d24960198d94923f247c490c0df1b29236e46d87f8923f247c01987f91b65247e6c9891185c21fe2486c0df1b3123a60198d8c917f07a414b87368f8307a439b46d9822623a408c46118232078c30846ad8bb22882029c28d02c6014c12d46a982761bac1f288bf0cdd17fe2e986510962143a12dc0170f81087e12d821e89fb175c26a8029107e25ec27e86a88af70ea42ff420d8bb219642d982a5041a1c4435685c70af61b6450b490988561b0208fc015023d048e253812291f7170c01743a189a200a41d048f584820dd2473c5c509bd1b062f383750d821a4246ec48b09fe21fa43ac28510e9211e4238d7291b700cc6b648d7884e0e42469c24313a523462f2875a914b0ef445248cb87ca0e8c513406580ca10ac2138ecc9187108c31c48b7979630cc1f58c4891673e140e5482d905a38723b6c5070a1a364a2c2c659090e16ac388429b853616143b64701814a28922e7c68b072911261a48252876b0ed445044398cb2112428e848686f327fc450430588c216820cac5cf094a0cec0ca8378840b005438084a7032a0dea0aec5cb0bde057410283050c4510c62188438860b0c14062477589a21c0600a84a70eea0e021cec00107be17041ce43998b3e0e6234bc5110d2d0606512818104451ae6380898c876f174c40a43879d0a1bac73f43699166))) (q (q (ReplayFast.packedGroup 6 0xd8a1b2c3eb0dbd0806100865b09a200a41c28f2b090a13fc24585e900ea3d747a5841d07360e8c1b2887d1a0d1b0e00982c88bf7170c2fd8f2a8d2f19544af467592f61674221425f8bb6212c26887150886161c12f8110889b16e43e2869510960e8c20e836511ba3d721c2c65b05c200ba1bec44d0709044638a8110802316fc008418183020df2180c5bb0601187e00980fc82bb0ff40ae45ff858a187a274c4e910ed157e02985fe89eb17bc3d743c189ea0f022a1c5770edd144e32c854280a7014c1aa43798a560de2287c3fb0d2d01560d18054889f17d42af439f8ba2143a12fc5db09a20e7c0f982cc840324c41e584d10402176c0b48715034e1cd408842019a1e395c715842704020fac1f48c9f1ca2097c0e2844f04820dd472a436981b63772100c77f1eb6198a0f9c4d106d21dd20d3c4d10e2a00a4221859d030e19d44bd412d8b3e1b2202ac12d010201542898ef080ab069c096809d038607cc1c186c302fa0b8c010818304aa274475a8cd300aa1cec62841f3834e027404081f3034e04b43b181e904011b0e0d38081049107ce06d81f28bfb17a45214513834e0204181c17d0493036c15442018bd2064a0f9c52d0551069e10081f3013a00840d382551cc5069e2fa865b034e17b2100c12d1d0d074e32d8f2b0a26134436181d283e707cc096809d0bd23a1c738865b00420b8479584ff2022186c6568a031cc507ce0408e7c825b037c0964055800e049c02a847303e50156093800700aa086c2d284ef09ea1c6430441f38402187c15c85fc825b02740f980811cfa037415482e306e20ebc0c181510482093c1248219060602ec3aa85e911be3084749812d053a28da0f9c09d03e639c43cac02504a907ce73881f3013a069465641f38102027473e8e6307d617a40f98f67055213fc17186668dbf20842dc432b86561b7a3c5c5e9084611e2296c52d128a25023afc1e903251cee1d481e907d61fcc1b182750fed1ce61f58cae88ef0fac23b44798d023d747998479071919ee27f87471312055a31acf251ee216a2318c5e91295069e3fd81a70f8a20ca2a5c5b90f9e1dc2193c5e11891080e06e82a8834f18d444040e982fa30ea071c61b1aa102762a58631070603a40718081013a0aa4193867b084a069c13c82e302fa095439c844104061e9c49641a7810219ec2128371075e05f41208219039a1ec439c878b07461e9c7b88163034e3c3a33dc67b1de118c60748081013a0aa4193817d12623b5a074c0e90a97020404e82a9064e05f46a8432781be038a131c0df1a8903a6040809d055203a40718263064e0b8c39d817d01be3adc006881309fe3f4c7bc8ea2864f17d41718371075e03bc3af817d04320904006881313a2146c19380bb025211f43798755056e0a2461684b309da1e52131c081013a0aa407480e304c6037c2fa82e30e7603bc3af817d1e1a003440989d109fe061445c80bb091604a4379426381be05f477841a1830a2742074c0e30102027415480e902fa207a074c0e30102027415480df04c60dc41d7817d1d6a086412083eb03423144093801b0a96001c31881e301d21c143c581c88ec731440ea8ed6834307a40d0426386e209041d781c304c6037c10c8755188a152c0f18762811f086c047879483430fac0d081a884c714b442040e39a3e038c040809d04c60aa2420c2e306e227741d7446d85c611b41b8426383860b8c1b883af04c6094c19381590bf713fc43e40e38102346c0718081013a0aa41b883af04c6086412082e30706070c129895b06420c9c0a8816b02b632a444285fb1839038e040809d0552070c736802905c60dc41d7800304c6094c19380e30c611dfe213877e84230ea41084833896a276c3444211884617a4108409d813a26da413c0db1cf9159e2e5802e813b036c05e80810ace07a404e8e7c8acf036c610409d8486109c317879102f63d6c04e81430acd1fae7a589508ceb134433a47d3848617a457247d18fa23e1c31747ab848617a445847a783d231423c4c0db1cf51cb606f8c1c8d8303744f8458181ee160407e44cf87a63e9c317439987a617a439640ab875201343194081873202ac297885d0fde020425e4399844a1a34267878903861b041cc81c30d82364a3c4c4bd01551e1614087ea8157133c3c284cf0d1a02aa3c2c225073114a62948942815708946c9408185c60dc41d780ab01020552349c4b90d251b0642e84030a5e225c2f982e306e223243af82528d1b1a34360821d90ba087404083ae8d83037c360475d8bc2370a36bc1e9145d1b062678d948d63106c34dc59b08891a3606f84cf1b2a12f6297885d05c60dc41d78159097a0614436407784b202ec1ee807689cf139c346468f87520132346c6a50eb918d63e787fa8c0302f45f045ed817a30822e3c3a9009a1fea049c1e90ee20ea404944cf81ba133a291c76504250bae175840514461a1c0e282370dae173a1dfc2a7077e0d1c17444e7886a148c7d144cf844a267a1ecc0db1ce50ee606d8e6e855b35c42eb8d7685530ee4002c0050b8616ec1548d75093237040028daf07b2175c6d384231b8217ac3408f33055a0e221ecc5eb07b2360c2ed84cf1b4d0f666df85c307b112666d784990009133e21185e90b7218e43e78c7d0ee227145f844998932007c6d344999aea170c2dd85d70bb6) (ReplayFast.packedGroup 6 0x5761828383032a05746f74069860a0e0c33c8deb1bc238247038e0300661c1c12a84a70d5e00bc01084f7202e38142e284410bf601a43758a308cf30c141c185f7032a18ec21fc8510697005425382550a1e111c21f851d0ed20d2a0cac4bb1bba036c0b68d6e82bb06540ae45898caa1a5c2c885110a3a1624166463b8a56228c450845d088a166c20681d70bb3054c0b5841a847f17dc011832f049a0a7c368879b10c60b9419f834106620c74104823f019a1c5a227c947089d15462f4847886330ea418c41e18bb2009c2a881190a160782306c5f70c1918ae24681368c23179c36f460d846e10140e28765055d117e1118fa308ba1ac212cc3e90fc5040e12c802106e2060c1ee8129022501760c68103087a117c02e45a18b7201341d4801917f90c161828de480ef17d4197824d05be200403b444f889e194c3734335843a071a182c0df1c1505762d0833502ba0c14222433d8bee0cf41a482530f3517ee211842b19f5087610e84bc8baf03246e945cf8042134c49f85b28b5f0ea42c6c6811e660e2c4f1833689bf137c18740c9925203240bf458989361832294cc0b0752289c1f58889192d14564a284868a2716ac2444379896a2092086c52b202205ac4f58153081a043422883788557134c15585b282db14ac4a28fe113d6120c243816d0b8a168a26fc4ff0e15124e249836289bb009c15286110d59135606f8de089a30ea415f446d89fe0c3a12ec25d002a129c2df838111960dfa21dc74f0e9a1f343ec88188867129c5a643c1817a302a0bfc42b02fd0e6e21589f282c300541ff816b126a05841a2889308d616f446243858d7620c42ce85ae832b0ff4287819486c316242e7434b944a182442186a48657127421c4195832a168218cc04d0b710b864fa87de859b17bc218886107bd020e2eb856909aa0a9404142bb81be0a0e01a8e0b016702cc01a85e903aa1e9c0c940b3926200d472481d5050602cc15d42838056176c39082d1049a17d44c1877d069209ac137820f0e2e060c17240b3806a071c0598282857700ac01a8d2d0bd20e148088c6e84af00ac12a40b384ae00ac2ed85e9084e40440594283806a38a46f685db005617a415d8d2d05a2013c0f18eb720220a0c65b42bb806a00ac21382571d6e40442c68cb684af109c2ed85f1046a1de41a586bf049602ec34c817511f20fca11cc5e908ed074e4948fa70efd069e14b82ee82d30b8c1b883af0bea11b451a86dd0df60caa0a3c0df1b0105160ad80ae81b3109c0bc40b38b720e4401a825719a900d62688035004a137c05984370faa1ae41cd85c307821212059c0b301b205146d740b389be134401a87190166176c0b481470e2a10ec27d85150185051641380d98472069c0e183cb09be02cc16681a70386137c05980d91b1a074c735850d006a00941e584d10bd23d7420e814481b3069c0e184df05c202ce01a80250a2613440c18f3d0e32137415d82a706820c8418c80b307260d8421980d885c307ac1704369804a3dea170c3cb0ab5069e170836903a60f2c22481a685c300d4012825505c10c4e38c84dd05760c4c15342e186d238aa166c2e111f60b3226fc62b00690da6268803511ce1c820e9c035004a14a40e9836900aa3dec700436983a614a4268865b09be38fa0e9c239006a00947bd803509a2196c26f848503a638ac02a89d70a520da40024549801e23fa274c5e91c8111362f4896c889317a42f38e46885f178449142db85b618ea1d6c3eb07590e86117852310390c6e2fb86d10e560c6c22484e085a7178409b42ad82fa097e06d8dae806b07ac01a40eb8056176c2268168813b036c70d4035806a3f4c04e88630741027601a8fd30742170c0754035813a00d473e40eb8b22147400084d101d5027604e8fd3085e00d46a3408785021bac043409d9fa6027412f82d3070613a41d0886301b60ab2274c225052e1b6c1d088630dbd0b4e16985490cf23762169c4e90cf20e84431859105a635aa274c2250cf2376a12fc0351c0102767e9854904be027434a854909d21b6c14b80db0742218c6df44e98a9213a41d088630bf513a600089291e4a1a042ef84d1074213a42e188630a3a03ae07584848d2b00d434a86db052e3bfa34ac0351e01097e7e9842f04bd0b4e27f82d30f3910be112800109a20e842e188630b22121428e832309f210bc33287a508ca0e6a33cc5db074110d6184873506990e8600084d107421c5434a884b0b8a10d4274852b0cf2199212fc03504be38fa39ac241083a0dd2075c0eb06451c9e43186968dbf036c6bc46c981b62f3a33ac52b067117ee06d8dca8ab7036c002449981b63782226ca130ce9051643b8727028a285a221c65509520e7a16dc6430ab500d60f58034856306fc4ba81c0847317a40d3c02909a211342e182db091100d60d3803500aa04461e5817d0932036c6f240e78796044201ac2391a3e039c11c85d7034e3a4c01a8e948473039c2eb81a70bf6357467f85e9052e1f040ea8bda82ab08e402041118bd626b2073c2b1034e070c1e584d100521c5442588cd088621fc2c38f81022a0aec153831901ce05540884035884e00d2100c5e50bd63c6a0f9c5e50bd63a6a0d3c2010bb60f2c42581a70e6a044626882cd0221069e1e585db10961a540f981a68cf313ec191438587d601d47a5872f0cf2)) (q (ReplayFast.packedGroup 6 0x3462ed802b069a10741848241016e02d604d874f1e5d02c601a802b0bb6316421a808318ad025e11a84c101a202ea03bc5e70bd2313a02ec5590965015e2f9852f10ba27e40ab4007800e39c40038257006a3a1c02b80dd055237940ea80eb00ba0a6415981e3075e08640d48f7100ea17a473e405d86e2091c12588690412043c1594057806a1a347434007800e015c06f805d1be5018606d8d7080af00d402b80350669015e06f8110800f024402e800700ae037c015901105060cd4664405781be0f3465f400780ba036c06f8033000e176c0ea8953066a0a0c01585db00c21af448f8c451a8a3bd41b883af05c602dc14082410496091c10c85b5035a034c3c0878710f21d343a3809b012e01ac21682e705a9001e6d28ea31a7208741d780271d9608641f5877f000e1f5c48080e8800f049c00383eb0bd2109c1e982ff0fae0e8c7b68f4b00ae0d9c05a848b028a01b202ec0db009f05f411282a88097031c01182ab0c51008e063803502fe008c738404985320762011c17f009e0f2c024805d049a17d410980c70c521e6c32d802300ee012c0e283f31eb606344cb8bc307d63062025c0350bd2012c1b785b901621f3c3e28f5b083a25540ee40778092031c3b3861a80bb093447e82df0bea084c3cd80c70c5200d401181f703b201dc1b7871700ba02c20eecc19036b216c1c4418d8422398a025cc2304223992024c0c7006a013c1e58049018e18a402783cb004606d4025829f0aca063408785c50f3105fe063804f07960c9a027c17f1cfa031c0bf855b018e14b411f817f018e00d40278629009206d20bfc0c7044a05fc0ee423f858608fc1818e7c85870b0c11f80c7006a0c943db8f2f0d223e647b782d11d0a3a0c1c387070d9a0b2c126832f041e170410c883d03510b463db86911ede0a0412681ad035608640f182130b820b42161c2c3047e3a040638327806a01242ad423f818e089411f43018752275c1bc894085870b0c1808e7d05860c0406386130ab50c0e18180c6864b00146f84301844a031a161c0c7060212a42dd8655090e12141618555118d0b0e2dd865505850c0606386550602031c01a80230aca012c02484a4860308fc06342c386020b0c35a8592860b17a477a42e18bd2178477940c7849a031c1708371038e3a1a176c5e9064d0b8612680c706e207fa101c0dd17d107fe06e892083cf1be42e4865307c607fc19240d7910e39a2063c0d704060b842ed82ed05520964182824d05a2078c06387890506079a182c20305da044417042ed85da0b8610180d700460b84154901104b2095419883b91e5e1f6c182433184b23b7477c8cd911863aea182c0db032239ea176c5db10a5080e17080d704050b8606b81dc83df03740f740d78046404400c80d684b317a42f38ef8822304446f141b5849a008c2e081b5065d079e7468e8b0a120bb20eec24d004617dc314813d036b1e6c172833f06820cc418e8358832b1a040238c5082ff08fc431804e82230a0c6ff40cb804a17dc21b81b5131a19c406588ab0a860db47ac40d783060772068c02b0bb6142c2638299023101a60348dfa80e70b8439840698bce1e4a024c62900e6060c38b81dd009203442e182d0806f02dc01b4005860a00140888305032a00166f281e7000a01a4182817f04b217c40e282370d0e0d4c06b876504a60d241e0c9171121035e0bf8259038a090411b85f10bd2108c3bc89c50a9e035c397820d06ea0f9406d82611aed035e06d80331af2035c48b425982fe17a41e68259087e1a7c6eb80c9041a384a12cc423017a340412c8bd082ff0f042d0856d0bd2108c3978681041a0fac37b8c8302fe32522b6c5e9084615b22d0c4230bd215b45da85e9191e30141f583a910f515b631c8c66878317a46828c9707d621ec1d483c0887f1a7c70a41e79bca079c0028069060a02f421f452987ca11142bf80750fd6120a21fce111c02179c2f885290a9e01d42dc87511e9610fc25a852b11421c24241454f8a962f42294c41d0856228c2a741e7817a1dec00280690a5215b40f345298a5233ea0f3c305070617dc31d86811e661dc40f3456d883a10ac2fd8a251a022f441f288ed0c6514a670184d1180113de2fb863a800b00146f242498142245a002c0190042000c03484f7049214a400680690bd20c1400286590b4100160348305000a302464a80ad87520fac51340058042108c1e583830ea600141898183096a13342b682410e62238c0564529803214a2124c60f09ee09340e28019049110f6286870a81a31a840c185150af21c5c068843c8c1f13dc0348019111217a421186810b723ccc7ad8771180e017c5df45a18b5e3012124c3cb03ba060c12444f780d213dc4cd85a0809b0ea402686628b4337842fb85a089ef13dc00c8e010be201a4182816d087e18442dc44f7860a01a43bd8019111213dc7018c011916175e31987c507e113de00c85f702da16e421fc04d0752079e06d8be480d30c14034817d10a201a4182825d060a06560be8225093200120aec5f702b901a603481951bdd0776010824d0c1e1c5c0f3846303ba1704186407383063cf4307871708c601cc21e85211fc1065612e830480d301a40ca8deb14a60c120cac069060a0e0c2fb815d032a10fa0aec52b0b0901a6034815d1bd637847048e070976095467d80270bad) (ReplayFast.packedGroup 6 0x10ac2f384290fce3a720a1c3a90706067c3b887c91e96124c0a141b5800e0e0c72f85e70cee12f473541578106001c60e8c1f01c210ac2dc87cf13e60e3461384b5021f0a9411a81e081c3077408781b48157024400380a7010602ac12b85e9084a098c070854b1cc9038623884250266055c5998b3702fa39ac3a88f5d057e140428284db075603843da426398321a7c61142578bd2109412b82630aa23a22131c42502ae05d62a88e6081570244053800704c610ac61080ab02ea3082131c091014e020c13180070706067c10e8e5f1cfe1f8c1f783cd195109ce2f08e7e84c7087460e4175870605d42dc40ab8bbe1edc2f38e6b01563a6a12bc551183d091e2f38e8483bb179c61441b19d3e178c74c419f883a1fbc4bb41958bd2057e212847881e3357c1398d50814f057c07880a7000e042c123415f814e057c32a808301e2001c33a8bd70d5e34ac1d483010b1a05a62f38d4e82bf03c404180070122037c6a285f7043a2f640ee8d2c81e3029c00380f10216057a0b2c4250362244a092c571024a1c2a0afc0a701e2020c003817d0cea3c044118750821f172429787ef033e0a6a078c083014e001c07880df0122043c2dc87cf028a3ad2087cc2f08560652078c0f101be179c78840f18066037c329821d079a0b840cf816881730e2c25a84dc814f03c405380b90106001c6a3815f0502351c019810f01ce01d47b881ad04323cbc3d487db00ea200c21185710e16265c25a84ff07ca1c4424484830b8a122c109866f04821ba430386410c4e35943838d6282bf05f46b485eb004e09548088d33118631ca078c00704ae020c05380f1050200cc08784250bd21c2c2b880750e5e13fc25a8f7110060f9424484830e2206b42e185c50916086433786e90c0e189c78b8f15004e2422087c9d7096a15c2078c00704ae020c05380b90266013c1c184410bd21094099870b0b721cbc27f853f0f9e3d6c4678455096a158c26d845309061c4424485c304ba043c131814516ca2d9c7628599004e220c48487070ee6000c0af827f01e2059446a4263986a009c1e990111799095e00380830172029c623825701223c042f385b90f9e051475742578266013a053c0070172029c131824781be2f6401382551a5a0ea41e240a78106001c04880df048e029c1408eb5084a17a4461872f00ea16e41f28f710f9e06b40a2821904c22f22053c007048e024406f80b9014e3ae4212830505fe0f3466b424781be02e4778423f935e0512108ccd5016e314a0ecc5e9134902e6041800701720762023c41d008d08261d4852b0d120d8c24583e5076902e62958225070613dc11182350d3a1de429585f708ba3e8c431876b004e02e43be84450c421034105815883ef0f9420e879e83b30244041800703b2037c6968bd90bee06d40eec04d1aad07660ec8091000e037c75a80df03ba17dc0268f1083bb316421585e70329011e02387be83b3020c0dac1b5112e12f20dac4bd10ba100c3f7852f0be603bc17188c90e060c2a0c6c88f102e0ce20abc425075220ea0a1ce811cf6123c72f40e987fa10ca041c0831b2a03a40418d1e81d3055c003808301d202442158e7d0bd206340a1865b0e1616e428687cf028a39aa0a1c42b1cfa17a40c68211004e40440a18ca4831b306401390110c722f0a0a1c5b9016e1c2c0bd8143013103a604180e901ba398473d8007183e05de1e8814481d3020c00380dd183e39ec2128015004e203c65580b701d23a242e584250bd210ec04c81430e15059e2ef85c50b5d055e04180071842055c0b3822502ee17dc0bfc04d1d2905de11283831cd6198c21581758f9e06d20b3c3830695055e04180dd1d0d05162158770805f16f42e2802e821f3b1c3b88c62814f31541d48eb88107001c06d82a90706071c1a582250bee2fc46e085e706323672036cc4f07523aca034c4250e65001e5da80a70106001c67c810f1be205140138bff1bfa377c21382551bd2037c6f99011191202dc1f583d30fb21f5c3ee874d1eda212404c809b111601b40ba82410432056c10781530f420b2c27f8068821f020c053810f1be6051401385f70a5611744518003088a10342bf815301e2120a0a2c0a7010625ac6b8410f814e020c43540eb801a1bcc46c8196814f020c0538e7081a325dc2cb40a78106001c0538d4301b633a406f8d39004e404463687a11a822ac455a82551a52179c33187070f8a3d6c7978f9901a234dc1f5867f129618e449383670a0219541be8d3f05de059c13c86610d99034629585f71f4602d42c28591083a34fc1798d40814f029c041800701a23b341e680911982109c2f586391d4903a602f87e10df9034676a802704aa40447558399198d02d632a851302ed02c638385e70c79029e05380df01062ed406d8ed7004e17dc6d3815d114618ec4318ee3083a1de447a877c814f020c0038ee4812f13ec1e340838106025c68f40838106025c01a8e868107025c05880830056404405385e71cfa11dc65640a78056095419d8e5e8107029c05a81d50bb600ac1ae843501063a4a05ac1d50056176c12b8ca518320c241a680b70bce090420e80b48163001c74a8097812e00d406f8d50812f025c01a80df05063bc204bc257000e075406f80b101d2176c015834d0612091c125803501a2071c04b866a81d300d4015901119a5)))) (q (q (q (ReplayFast.packedGroup 6 0xf1c2d2859d13d604ac277841702aa241206cca53001502362f285eb03e6080463084911e31002e0e180d90302005479e80d9034602342e98015001619f40918ef31e26354c2f589a512b1048e09180d90346023406f89311ce5048e06c800b034602342c782790b060a6a005c0d90346023400a82c91e1a036400a82c90346023400580df1fa639ca005c0d906a20d5c11383f506d6174c44a80150706002c0918177088a1a942d884fb1f4604c430f80f9017605340a5872304fd048e44a81230a4a061c05d8159050a04a41d981168017036400a835107fe070c1ab800b0706089c1fd836b0bee174c44a817304ae0a1426180bb0e460674255812b01f1002e1a88357044e0dac2fb85d3112a21d40058221098602ec2ce87230339048e0c4825a81b3048c06c86e101a217dc3358691056623c2091c0151e7a048a15fc5e71d35067635d86a70cba0672091c0bd01b2034437080df024618dc1e485e103d2234c74d41238bee1a4415980df0bd9036606c812301a202f449881630746005479e8ecd188e01946a381e90fa20e2211ecbd701923132076c045042503660688123047a09644f683e502c60e8c00a8f3d01b23cbc34087db1e661dfc0768d3881b327b41f280b301b2347211ec9ed07ca08f400a8f3d13da0f940b183a3126217a479786810fb63ccc3bf80ed1a85048e06880151e7a0afc09182591a8a090c45884e282470afc06880bd002a3cf4161872d002a3cf40f482d101ce346c0918d4a85a307a446942c39e123a146a78c4f04861e1215fc0151e7a03441618259017a0afc5ec87a70fa50afe0f482be8587005479e80d1017a17a4161850705a221c45ed42d183d21eac6ad81231a3d0b0e6af87ab18bd0afe0c98e868577037c61442b39ede3e1c2d442ab825203f2152cecf0bc63b5214fc25f1cd90a6e06f8e9a84ff05440ac80f301ca0f6c08b427981be39fa12bc5d3002a095a13ac0df01ba365a139cf3d006d08263ca8036811b0234104426388b2355212bc25712fd06060298180841312ec10442578bfe0ac2104cd51097626420fbca8f18d9034625d8036811b070c04680370ba6082449881f700a61974068819d8bba140a068c1f700a6005412b80d104c6178c2e9827f134a037c0ce40d184c6178c2e989a501a107de0e1818104e60f2c1a8835707ca08640fb85e3053d07de152829b03ed09ce12b85e30386060413988351cf9095e13c8274830324ac1aa818104d60c5a104c08d006e24c414f82090386157c00a825706a20d5c1f28219054b04ec74880df1e1d095e12b8efc844300541fd83f5114a088214fce950537037c7884209841209e213fc5e50ba6269406880df1db508262e980150386157c2f2820884f317942e98015134a078473c426384ea098c12b80df1d0109d677c80df1d0909ce2e980150411098e12b8ef484b7149416e815884af174c40888d31012078c0df81bd04fa08643544247844e083616e80ba8413269400a80d101be3b6c0cec5e30d021bdc4688809033a3d6c2e9808d0f06090c36d83b104ea1aa2068c3cb01a239ba0fbc5d31d0a30a42fb835106ae11fc79783e5043232cc3a2888a83c3037c76e40cb806a032a0eec5e91185002e0058864822300d408840118caa00420e7c1a3057502ce0d180b283030a3412d4155801a1bca025c04b000d008e0118006818f031c0034037806e055467e8035000a33e20aac90f006f055c00281551be6001c6ea80370102044201bc15702aa00140038dd51c1e37cc2f385b90e821b6c14881d51806378c14b8e0d201e20fc2b48c8d023a0e8c01b412d8b3604b20aac155030106d62e581b482ab001443581cf000e037c0ea8de703ba234a09fd011027e103c0b5808502aa09820e7c1cf02fd07763f48bfc839f037c00381d517fa1fa43e941b5881612bc80b419f8bc604da0c0c0070fe905fe04084d482ef06042ea837e82eb10947ae416983ae0d2a0abc005006a37d2023c0471ab903c625c81950ea2313a023c0f11a8d001e0038047000905162f085e719c104e632a874281cf039c0b4410f9e660e6a02fc42500bd03861f7813a808f2ed402340d7839e030a05cce810bd63a72055c4251e5e1a043ed8f33093d029e2f48246812317a4139408387da24ba03fc5e11d2d011e02383cb000e029c03f8bd30706256c2f480910a96345a023c0a700fe346c0418007014e01fc5e98383015614ac0eb89a31a2e011c104863b0f7e1714799895d091102ae00380a700fe020c5e98d1d0122268c68b810f1a4e179c03a868110b21cf479980b91a4901fe003807f084a02ac04880a70106038409c8143003e17a40c68e6b0bd210940b2872f0a9a3d744898681041a17141f284ff096a1bdc06b82db090504e60038083014e0244055807f01c205dc09c41438bd2152a09cc42502e903863c58c1f0f4230643c58c1f0bd21094613817d18520dd44618241038a2f0a03fc08300fe02ac0488007014e0e0c0708e630752011c4bb814508521f3c2458941048e16e2023c5ef0412011c45140e18106001c1c18c19183a0ad42f7852b01c2228c29488a0821f1fbc0fb885c80ff02ac04880a70106001c0ab807f047e01fc0038e61085616e43e7838d13e612d40878e6880ff001c2ef81b50752050c03f817f048d01fe1c18139033e01fa0a1c3a90286) (ReplayFast.packedGroup 6 0x2f4a0e9c5df0bee037c4ad854b0bd903c602b81891d0608fc07841b5836a1a8a0e3cfa30446117434d8956836b193432285a7147623aa029c0bd00a50676172831d026f18741c984630619014e0098f3d00a5034610b8247042501fe36882470279014e00581c300fe014c2dd85bd0b7e1744009813701a2089c0dc8265042504de14e812901fa0a842c040d1840e06e411684c301a202ea029c07f003e004c0e08231026e05dc0e1801f0026070411880530282225400981c1037e15240058145058a0ae407e80f70b0215742d685b712ae28b41114145802607041188219037e078c2a4801f06be0b740c28637028a04f40a8824102b607243c8874700d6037c05b83c8826f01fc09b8013037e15240e081c304d604d209bc1c3003e004c03f81c10462014c0df800b026e0cfc16382c5057203f42c0859d09da1c4c3534137826e004c0df81e3003e066e1af819585ba2b9439b8241052206140ac81510f7a0cb209bc013037e078c0058137058a0ae407e80f70b022b942db8241029204f209bc013037e078c1af82dd121604f203fc01f051a0a1403f81370b7616f42df85cd036e1edc3408f25042608541208f41032904de03f8137003e037c053414185921eda09bc07f051a0504477813702bf057c437414180fe0a2c142801f029602ec15181408297004c1648227037a078c137891701be06d20a0c18505ba05640a8855701ca14c42bb811680ff0a14146801f0026002c16481410b7616fc0db872b0da209040ca8291039a1e4479287c50d02037c03f814b079106561c2831e828305040b4801f009b17dc00982c901be1784611804d1d3505de0bb81ee82fb178463041778bc609d20a0c285051617dc009800306ee089c05d84c308fe0a3400f814102d3037c73841418b721fb43408f330e4617dc347816902ee1a9c0a086bb035e20ba0bbc4b513aa19c20b4c18505ba05640a884ff01ca045c25a854118b904de2dc87c501be04da029c28d06aa24ac2e880130ca2014a0a5c85b0ae504de5e98d23091e346207ac01306920d1c145823b1009014e158839f058e03d200fc053044a007a037cc6d026e34f200fc01f029617340298035001605a472e8e6d00de39ca0b4c0330297014c01a800b0f1a007c0a58e5d1cda329c08283991a31052e00f805302fa00d408284eb00a605f43fc825f006a070c2ee846d10f9007e029814b003e39f20a5c0530cb60494156805281df00d479e8d3680a7014c048c14b1d0d015e0b48d2080a707ac0098f3d0122014c37281fe80a7004c04882c90016070c3c6805300ae0d52029c14b02ee004c04882c90f1a002c0298275195a17843158e90812305dc2fa814b00260654164819d0ba2066c077822f042609041ee8285012220da0cec01305921e3473e819b12560a3410c8e8f0bca0fa403a87051959066e73e8e8f0bca3a443158cac832b05dc0a5819d1cfa347c2e6819b045e0ebc0ca8e73114e363a0cec1770296004c164819c836b256c0da83911a42133c65741b59cda346c654880b183906763c68e7d03373a3c2f28d1f02be11dc65341898122256c39783910e71060673689f31d0505de0a5800b1cc505a6691853b1a35052e0f580df02963b5a02bc0bd08e6081c02b85fe8297037c0a5801305923cf478680bd1aa21344628414b8016258202bc2e300ad04d62ff8206826307f405d4123912a07ec43a80ba823f060c010811281c73b44767862b197903661f5899681a30a8c418408d9a523a847538ea9196a0fb40e9408381b62fba029c5f30a5e21743f7845d088a161c2cd85d88017002c02a80530c36174c06840538106014c00580550411020e041800b0ba6014c04684e68107005479e80d900a617a40418e870ba6023400581c301ba365442084ff0a36149c7b380c307ca04d2029c08300a639c206cc08300a624c473640bf89fe2a3a046c015095627da041c93100a6037c76b40538976002c02a80370ba61e340e1800b00aa00dc046801501060b8c1d782c901c608640298c691a42346c2f28a8f07da19ec2dc4053838600540058055006e174c0468053059222541d7822701b2038c04181d91d0639ec3498e7e80a7194c0294083811a002c0e180e3010602fa071c52f1081020e00a800b00aa00dc164883501be334c0418f0c81b30dc42fa86571082094c7e682fc80a712c4029839e811b071c04640bf80aa00dc2e980df01c502360ff8e868023072c0e4829104820cb2005c00b0022023404bc5d3005e11fa046c011002a002c2538035017e02345048465078e169404b82c9082d02be15285e50bd63baa04bc4a7002a143c0eb80970c1102360058011094e02fc5048465002a023416484a7015d023600580110ba6282411084cd011902be20b8561015d025e2538035002a025c2fc837f06f616fc2798f9c811b0054253808d0bf222a41de8664811b0eec1fa837a8023005413980151e7a04c41e5800b0d5e129c01a8015011a159c00881b50866101c0cd80bd078e16744f5812b09de047c29b408d82620f2c005803501b21abc00a80bd024602340198e710156347a098c0151e7a002c35784a7006a00540b481310ace00440da8433080e066c05e83c70b3a27ac09584ef120a047e08f811701f208d45164131801600d40b480bd1cfa00cc091c4a7006a00541c0837f08ca)) (q (ReplayFast.packedGroup 6 0x20c04f85df00c614e204fc06f003600d4275806f0291020e0098065003e006c0378035059218dc2dc814109d501be005801b006a0f0c00f8013059202e4041805d0916052c29c806f0a7a0cda041c01b006a004c05c82c9112a002c077814b088202ec20a80d680cb0354032807f90ce0132032c0d50386006c2218035003e004c158809f0bbe11fc041806301b604c403f80ae80c711fc009823100ca018a041c09f0bbe070c00982b101aa006c44a801f09ca089c26180bb0e4603c407e8082813f03540e1801b0886225401a801f0026038c07080ed040e018c04f40ed8682089c17281bd04ca0c1c04f40e1806a0382071c0d5003600d407186811e66036c0ef80ec81c7070c00982b101aa006c44a801f0bee1394261822701761c8c078869101c616e2078c4d30b6606bc35340d58036007c00980f5003600d4009800b059202e41e1816901aa006c01a801301720b2400583c3112a052c220841501ae02ec04880f081ab006c01a801300160b2405c83c301aa05a61a7828502520174069815f837e127425182b9029610540af80c30c961b520afc4cd030e045a06ac01b006a004c05c82c900160f0c44a814b082a110406b80bb0122035206bc013000602e411381bd06ee0ccc13885c508de213430b80d6829700d427b41498b723d6c00f8149179e2f5c0c88be28293006c01a86730a9505062fb868f0d9103be00d803500260b2405c82dd030a056427f852b028203bc0fb8d3c8283004c44a801f0036024416e818502b21484386852b09fe054407a8f2f1f3216e47ad86810dee1a447c382c90022078c0df80e502822f5c5f18601052a2f720a0c2dd030a05640b385af01a212041908116826b36b42f18da88107006c01a801f0bce020a098cdaf0bd62fe203fcdaf123a109403f40fd803e004c16480fd021f036c48c40fd8bbe1a3c3c880db12521d7207ac5df006a0b2431d814081c30b242fb847f09ca086406d8dab1b5236b40708c7681e3006c01a80b905ba1a440c28f8702b214ac4948ed307323312076c4551b5d038e7c385f70d1e24a406d8bf681ab006c00f82dd030a056427f852b02ea08fc11e8c4e813f036c6d788d71b51024616e84d30b660a8c0c28329022d020e06d8dac80ff0fac3f14071845e25f480880f50426138412480b880bb004c14282aa8037006c04840439cd6178c732401b8036002c06f8e628037007c009804300ba08bc038801b0b7a1394001851f007a05ba038c05d045e010c00f81c3013e006e00d805d003e010c0098f3d06b619ac3488f87102a078c03580db1d1a234c68e406b8c5e33b202fc1b50381017605e810500260b240f580430036007c02e805f01b63a342f18e8880bf36e42f18db480bb006c021805d00d616e406d8f5b00be33b2035ce6f1d12307c35b8e7a80bf31ec6da8da500be36ba02ec5f70b7201747378319183d017604180db0d1e3692021c0bd0026002c035822f120e02e40b58261008601c47b080f709f20172035c0131fa601aa038c5bd036e0a14076406b80d6006c0198e8680d7041403580130592006c7788c511dae1adc786406b80260b2400d801f0cd6004c00185f706ee0864164801b00e20a14094806b01ed01c600980030bee0ddc1138219112a0b2400d807f0176082c0c2815100d7056c348874901aa038c035807107de0842071cbc9063232fa06acbd9063234e204fc5bd013d02e6117801304c2245c3f8826f0c0a06f42de8212803707ac00d409f81ea1392026c013050a17fc0df404787ba02ec0c58136808708bc009816b019e225443384968037004c79e801f0026070c02385bd009a006c117901109ca0a2c07a851f008606e2026c0470b7a070c026801b045e245c130821306a6099c098860480a73bbc2f18ee8809b08b416b882a8037011c2e68053003e006c3db804c8037011c2de80130006173400d8169013e037c3dc409f8b721a3c06f8c2080af07cc73f85e31d0901363408f3301be256c0c48180808f02f444a801f0026002c023804d0a920704118805711de027c06f81f310dd027e06f815f08b5015e00989fb0bee04ac04f8a2900ae05c47b0409f8bee071a02bc5f714523d843278a050b3e15e4507404d808e014c00f81c3009a027c02b88ee813f0a3404ac0130be208c4031835b00cb1a8c138813480af0a3400f80df00ae057c0d883c90af602e2026c04711de004c16485f7003e037c0bb83190405011e0b4804d00a6038c078810f0016152400982c9082a197c0df8333038209ac0f1801f038611040a5833f058e0b1438782530786192c07e80f7042e11bc256855d029a0524061858b096a011c03280950c2a027c06a414b803e004c16487b7037e078c0cd414586323082087c1c3002607040df826b0016071c087833f058a094c07b814d042d043e00981bf03c622540688145121503c6009804d0a92014c00f865d0592070c2ee85030f6e03c2071c013009a06fc0f181c10592225400f85df0b8a17dc07188f7032a20e2071c5f70bbe004c02685490592014c00f80f0809b004c164801f051a0134071847f01be39d46538e731cf212340cf40e380260b24146804d112a0a142ef85f7029602ec16e818513a2038c06f818881e3037c078404d83a611fc009828d0592014c00f80df009a0504078404d809a0c643408c27021e) (ReplayFast.packedGroup 6 0x84c1d7824107ba00dc10a82dd0176099413482670092029403b807100de1bba03bc5df075e003c11a803301be1884311869d0e4e0342037c01b0bbe01bc3fd4071801e177c38d86210c461a7439385e701be3362024c00f0036177c22480e70ff617a403780e1009101be00d81e902f6014e05b809b0c5a21ca024c5e719a1010e3988971115900ae361800f8bbe01c40298043029202740fa800f06e20b8c29787ef10ba1ab4227400f8056177c021814900a6003c038402b8bbe010c0a4805300e202740fa8347044a00ac2d385ad02e60124009828506aa03fa024c5ad0b3e1a941a1402b80a601c42ef80430292027419f802b144a3e8c28b841b0ba6135a015c5df008605247bd85df0086052403b85d30092014c038802b00dd01de03880430bbe0524029880d013901be3e5845e8093177c021814900a601c404e81f5049a0122021c06f01be010c2f08e2080df014c02180d300e1014e029804300e2177c217815902920234019831080a7036c0464043801601bc00d80710bbe01dc3fd80530d1e004404080db008501be03f85e3003601c42ef80770ff6014c347815f00220204005806f02ba14ac7648e6b016a022c1408ec680ff01fc00d80710bbe01dc3fd80530d1e004404080c880ff01fc00880710102036c0ac407f803601c42ef80770ff6014c347815f0f9e0044040815d114614ac20e80b5071a12d403f80431d861244760405382be00d403b801100e2020400d85df02d205c409a815d0a56014c73980b510aa022a0b8c15f006a0f640b4c15f006a004403880810bc605a46d680db1cf105a60af803500ee004403880810036177c0ae852b00a639e405a808b05023bb20afc01100e2020433580df011905662f385e11b890326005804280ef004403880810ef501c62f485e11df501460d982310b9a1b4439580510f8e07d40dd8287036901462e682310c9223aa00dc07700e203240ac842f00a201c400d415980ee1b0c06440d78da21a2c31040778022179c0388077017a036c61440c98bbe052403885e701ad01de2f380770bbe052403880d680ef03240388169019201dc0af8171006a01c40ac80370bbe090c05e891902ba228c393852b056a30a46328c63088a0a040c389df03f105c6038874a82d302f45f1415f817a01c415d4159817a01c40be4077817a01da064c0c9003201da064c0190191043e0028dfc819301c42f38c29021e01c406f816d18b101de03b80718bbe01c406481498292001a007c09d03ea08bc00787c28193151c038409d836603f4299407180e2050404e80bd0191054611280ee828f02f45e041418022020204ec071013a089417584bd01dd02760388231044a0ebc0774071813a01c404e85df0366050407e84128283027402882ed04620d6c2e683af009903f616c889a80e3004407e8071028102762ef81470bd202740a4804e813b17a4003804f9c36027406f804f1c7905261288022828f015409881d50ae9051670c80df1c6905062f48c10826300144da40fd8bc213a207ac0db1c4103ce0058d3481e3361c6c2813b1b1503be41680db028d03b6211875881c710e419584a301c6030a072c3e113020f7a071c665099503862f88687046e148c0b783c081af02f460b40d584ba385a066c5f700b6060c20e89e1026d02960e2840514460abc30680cd0149034e11285e11c9503462f38e4e8193178460940bf8bce362a05cc5e7194502be05e8c1a813f00446ef409580220012048c2cd0a2213d2041ca2504461444218405785c6199c420403f845e1cac007803f068e022402b403f8bee1ff44be822f001e022417c81b9007e207203fc52b115101c600482c880cb17142df847e80b717bc02d83de80bb01cc23487de80b70fdc039405786920bdc402401f82d60e82008c0bd020a004200dc5e10bce3182008c0110b9a16fc00d801f001601740468065003e00442e6805d011a068c40d805700ba070c00f80110b7a006c2e68035001639c40388035028a016a02bc05d0386007c00885bd003601c42e6800b03461dac02b406580ca345a02bc81b00ae00d40414065806a2f4c2d78d1880bb00cc008c05d00fe019400f801100260b24046c5e1057d019600d8011006a004c005806517a6345c68c81670b7211fc3e28c6907e20b2469040658386007c00d805d08860044009800b00ca0ac404a8e630016007c00d805d002200d402d8691102a3e1c4b3405b80b60a7c6c78e790ade39ca02dc5b90f8a016c2128c1d1cfe0fc4654405b80b61cbc2a58391116d020e4ad818900b5019600d8011006a002c2fb8e63028a39c2031c6eb0d950176008801b006a007c009800b059202e402e8013059200d444a80f5029601944ad80bb05ba06140ac84ff1eba016e72f8e6d0a963072008c0110016018c02d406f9b46178c6cf4011803600d4009800b059202e4008805d869e0a14094805d01a60f0c0af40118016018c00d801301720b2444a814b00ca02ec16e8185002205646988c6b017e34aa032c013059202e40a58415006a11041e180d68023002c05c801b00260b2444a814b003e03d401a82dd01220614046815902a213fc290870d00ca109439483d7096a1f64792801103c606fc07980e5090a045c2e2832101a1019675980c91d61018e032806f00fe019400f81c30036110c03780130562))) (q (q (ReplayFast.packedGroup 6 0xdc10c805a81fb04a408089d105ee08a41064097846e245c13086050389021e48b846904c1015e0068003012e222402b8086812f05ac117881d00ca0d6c1308097109a1c9207cc197143611f207bc10102a503ae0b5800d010a09b4130406f8dd201ba01ec917007a270a043c00d01d6065c0aa812703c90006000808681e700040ba40ed80020d92073c001031902ae00080aa81cb00040b240d380020c52068c0010b1903360008336819300040c940bf80021f0205cc001043d02de000899c814f000433f40a580021d5a04ec00110f5022e0008690810300043ad4075800201d203fc0011e5d01de000863e80e300041ea406f80021b3a035c0010c79017e711805f00d638ea02fc05f1c7e388c0378e2f01be0974726406f80be38fc0378d0f084e02f40338c1480df00040388ca100be38fc25d8e2f07d601bc71d80ed00323052038c595000238bc0378e3b00be38fc79d8c150846152a037ce2300d700d4035405f930e393402f80bd1829017e00080351c7617dc02f83191c5d01ae06f8e4c80cf00042a5405f83ae361c06d8e2280b700048014057911e04240aa4053800216ba028c42b084e38ca027c0051ba1013600088c08093000439b404780022b92015c0010d55009e00085b8803b00047f6401b80021a02003c01b000e004400b87971a25006e00d8d3f006a098a00dc2631a66001c0088d13004e1e843bb80011ace16e43e7847115962b245ef83a90a96220419b8fed0ad6112c25b85450929001e6918001000e344c01b80bd0ebe2f7a007c3a91d5d0006007801b00aa00042f480a7000200ac12f401b805600042f48daf001e004424c400f801e0004027400f8002177c007802b003a006c23f81488037003c0158001003a177c0a4804d00261f940d982310036017a00ec5cd018e0074011401b8366135c07e824b060d000600786e1008e014401580570092036c4ca80010056011c00d800f00a2029416480571e7a012406d806f0bbe014c0f4805b0d1e01c44058ca480b7011c02b802b0092036c02d405780023f4a029c01b0bbe014a024c0510036177c05f804900a700443fd806e8003003c02380510056006c01685df00ae1b8400080cb00a601bc3fd804901b6016c34785e71cd5016e2f38e788093179c00d85df1b461a3c6d64001808e014401580530056011c0078057006e019c028831b04320cf402480010036177c3fd808100b61f3c1488241027a0b9418e811b096a2234512841d071a090c2f38d4280cf00ac02380510636086402b8037003600d407781e911c2016c3c08f2500ce036c06f806a80cf090c038405b8eaa006a02bc0011ef5014600785df00a20522024c59d0b5a0004023802b0bbe04ac0248323098e13142228670809300ac023812b002616742d685a50002003c02485350b121314195849d02321c8c1df40498056011c095800f014a1694000801b005a177c7d18829026e044c08a824f0091014e05f80db132901262d584c9054e0d1c15b82e8808f050401581510056003c2ef8149004e027411882990832084c12686d8805700ac02b821d00a6012402b8077008e01fc045805b001e08ac11a821903521e0479281c9048204f416e80bb01020a443c387c50bbe04a405b85ad0b3a039422283e51f460d9c0a7814d0916019c08940b7801e0124115823500ae01fc045821900ee06a43c08f250392090409e82dd017604a402d835d01020a4448a80470bbe02dc00080b9022e061c0c784f48173003c2ef888d0b4622840a680f901ee0a2425940b78232044c0c785a280a7003c024822b046a015c03f808b043201dc0d487811e4a0724120813d05ba02ec0408291005204a4029405b8bce022c02380f3009201fc045821900ee016c0d4408b8092086403b807f03521e1c0078237008e015c015804b0115023668380b71935022e05c85e700361d1c2ef8d1511160f944508e4f01be265203fc0770056012c00d81e90bce395a02dc7811e4a18ba029c119098e2272023c05702da060c03b801b005a00ac02580490432003c2ef8235046e08ac48a8047026e016c2188241025e014c08f82910102179c03f40818dae006a03bc057003600b40158049001e00dc10e823700b610dc037c5e7021d010e021826d1159015e0078049045601bc00d805703d2086447087811e4a0724120802d046e010c02a862f01cd015e0078049045608dc11a801b00de00b4015804b0432177c01b80470086113409880570482082c081811109fe146c25d87b305220a740f3815b039a0c4c3c884b5098e1d1c3f6845708f61f7c3d6884480df00ac025804f889200ac02585e9009d01262ef83af0426085416e8049069e09042ef802b0292003c00d802d04a600840c180530bce17a40378915014a05b402d8431083a10dc0978115023e12d4148807700ff037c72740778d660782037c1830042177c01581490036113422487fb0f9e002c0948eb3022a12d44408ed501be00d412c4053830600842ef802b0292003c00d802d014e26544cd8915014a016c0f48431083a10dc0e4812f0f1e045408f87a9096a132414888b31cee033473c40498bbe085416e821304820ebc0158149001e08d400d83dd017600dc132826904ce0124052806f132a1fec0f4817b00e2179c0298cb280e3179c693406f801e177c0158149046a) (ReplayFast.packedGroup 6 0x5601a85f7007a0054017c0bd1836004e0098008802b00240058015007a17dc00b802f114214ac1f280270f8a00fc1b3848b090627ac446402f807a005c01a80bd005d00fe01a80bd185500f60048011006a00f200ac009002200d400a803d806e377c0b68060802b005405e85f7007a027401a8017005d00f600c8017006a30f200bc01f0011005600a80191112005a00ac009006a050473c801511a607a4057402f81b62fb200bc009006a39cc60d80b9194d005601a8d18802701d431a801a801b09040154009801a004c3cb8008801b012c004c00901de0024056802f002e003471f8073002a0774714402f815a00240178e29002e003471f8f3d1a1e217c0ec402f815a002400b800d1c7e03bc0ee8072802f00bc00b807d001a38fc00b81cf1c3d00be0178017001a015c71f402f83d6005e0a28009806a38dc0068e3f0012042c02f4009801a002400b802f0067000c154402f817a003471f842301b630340a180d4802f00240068e3f010215c43858125101212d427f865b0cb2120c72b848b0a1a19a415480231a1e021401387cf1eb6343c00b870b0a1a252458c8c9b011a00f4718401787a60bc40a34009820a0024019865b1cae019432c802f001a38fc6878017001a38fc6878423163a2c646078e171c62326c0468753007b108c2b8802706ea03cc0bc8563096e05ec122850107ce1ed43638098801300cc032802f006a003471f800900f2014401e8c9b02f20fb41648e2c807b01e46878009001a02ac71f4033801a00f2017c00d1c7e04940068e3f00ca009c7ad80d9001a38fc2118067028d003602d8033001a05b40a5400d80b6003401780c3139e009c05e800d00b600d401980c30bee00fc06d8d7f0d1e2f9a01fcc991c4238642eb8c0c801b02f4061805b044a00fc0068037202201bc111851d0a2201ac11982190006022c7b781ad035209f4027805f0502028a027ca05111e0424174400d80b601bc11184ff144a089401980c300d608cc2508219007e404472b80350bee020c33680a9009e038c09e82cb011612740068f6f035a09f444c81f100be22d403b406f80b6030c035840307f20f9410c8225000600cc2fb806f0caa017c72b813b01ea03c2037c6170cca182a035c003202208942fb821300d605bc272406b81421814380405b8176030c72440338176030c724807b018603a402d80330e4e273202dc2250bee009c3e2805b043201ac10a86550e4e139417d80890d09016e01a80b10186089472b8081109217dc02d809104fa017c05a81390b9213fc28e80c710c21994512846104ee01bc51540c78caa126c34184f1090902c636180c3009d0246140805a80f7030c70f40778f3a3892035c0330432031c1f283f7014a122c0358485090e1314233406b8432031c1fb80c3044a395c01983e5014a122c21c84010bee084c10a82410122006c37b807b0c42190c05880db00ee01ac20e870711463622058c0b11c49031e0678222812316fc06386170121033e51285f704260d8410a40c78a3a0bd47d140918186089436184f5012221842888665006e0cf451284610dfe0e5410c805b0186017c1408e1e81471fa43ff40338186017c07486c31b9e08942fb808b1ede385c14080db035a35f410c80331142228c11a869d0145030e2fb8547029102ee05684710a8e031a056c0df1c3d01ce0018c9c805f005412a850f088e00bc25381d70a3a182442186a5040a0f7a02ec7df00ba01cc235839c814717dc06b403f800600fa04ec0350c75025e00886ec80a3014451e402380460c4a043c0350e39021600a80aa80fb01f41b487f480fb07ac01b40718bee171a02ccdf3002238d202bc0350506387201fc5f7007e08bc272404599623a0461280ad1ccd010611c8c84807b049471f4017802e02aa00fc1e90191000e001816b003e011402b803d095e01044e8815305c60b74298859f00fa011401e84b1000601044e882e302d6054c27f82cb0916003402b813f0016007c06380371c7e017c02c83e500e21f5c3ee88031092021414080df0cde392c3758e4e810b388438f8e2680b305ac0208153003e011401e84af0006274417185310b3e015c00680bd06890106022803d101e040423e81870b62215c1178409001a05ac042805704520104462800b0f2e00dc10c813f00660164710407d903a174c1db812312d1016613e82ce807b01144078155020205540cb82c1001a011402b813f101e002c00f89d105ae0b7405d80eb04520f942048917007a25a4302810700fa076c807828f1c7e343c0b184270746027402c8e3880af1654022c00d008a1e5c04b404580ae191c00f800302d600340aa847d008a08a4119823701760adc144811f0d8a1b4c259404588fa0554323801f122e09840438559082207142f88605008a008415b8806812f015c00f816b001a04a404b82e305ae02ec0758229010e033c07084110aa603dc808409793a20404808405785ba068200fc16b001a17dc444801f02a63e8c22e85871fa6111200fc889202217dc00f814f0e5625f407e401f8a4a146444485f72022000c0b5800d0dba1e5c05e80a302c21144524857d025603e408b82b7003e0a3a001c10d111202f402b849d0946129c006816b012e04b40618087045e015c00684a702d6025c096849d0946030c043800d000603f607e847d04fa)) (q (ReplayFast.packedGroup 6 0x17c4009400d801e037c00280070012004401b800f034a0102001c00d001207a40078075008e3dc412081a904321b4400985f110de037c73f8003017232a2006c00f001200440bf8005000e00240088037004a00b400a80cb2022003200ac00900221354007c0150bee004c0074015801e00542e28012802b0004004800f000a001c016835d002a39ec05f8297052213f477b4015800200140078015000e00a405980130b8203b40018caa802b000400280070012003c0f4805500220aa400a80b31d1a1db40008009008e0eb430182411956071474440158002002400781e9019239ea007c005000e00240088111000a001c0048011006e06940168141001a032a002c00900220014033801b07520024007801500320d8c0f48f330e7e3c941c58093007600e40e584b509b215ac08e8291003a0e3c0e88120803b000451c8aba80331f14013401587520332007c3a9019a0ea423a804c801b10dc02e8f58800f002400580010032003406e80df000d00360068015003a329c00a800f0bee00bc04f8008801f005400480111bbe0054004805500fe1f6c736800f1cf1007600080199cde005606f80010012070c02c801711e5003e28380a6801b00044578ea2800f000c6c74001803a000400380e7007a005475f80090022000400e8015000e109400680bd0796050c06d82a90de2000c5e6400d802a00cc32a8e90800f003400a80070caa00ca006c001001a2224022800f0b8a17c43188cda801f007c01a888900120044021818300461b740078667090200ca007c009001e01544448019007e082c120802109ca0f740c1812902260a440154045801a222405e8001003a1adc00a80330caa07745e640359112003400085b309160c3c27f85fd002a12a466e400d802a003c004800d0be2002c00c8889006a16cc2548ec1186a02e465d4035803e00342e288890012007400083cb0022036c1548023079e1452006c021003e00240078055006a195400c84a9111e0ce4444803f0086060c36e83dd051204a407d880705220af400686828087002400083cb0022156a01fc213042e1e6c021819c806b00f4007801f002a006400b8c34803f0064004800b002a007400083cb1112042c0224015806a003c0138f5b00363ccc004801100020f2c00a82a9003e007402a800b017a00fc21e8d2705e230a201fc009002200041e580150552007c00e800f00aa39ac0348d16806b0004004801107960054154801f001e007402a800b017a222401a80130b8a049201acc1918520eb45e14015817a000c00780350266007c00e800900aa000423880270f8a3d6c1d3801514ca30a45348bc30de2029c3b08421083e14042cc4035803e003c004800b0063000c05e8ca5183202e400985f11cc9007e007801d00020f2c0048011050201d47b8801f0062196407280db055202f400781ab0012002c2e780968063003c1408035003e002400580751ee202f40188c36806b01d47b880810f46002414b81ad005609ec10c82410596083a00fc01f0b8a00ce00081250039007e00780910432002403a8f71050200c400e80010796009c3e283a70022084c10a80db04820b2c15481f905ae137c004801d00363c9412081cd0522000c0008471003e18041ee8129023d007e0138f5b00361d34799842501e61eec22a80b701361bc42b183a50a7e066454e84be803b0024005801d0012003c03a8f71003e0a04018803f006a0074004800f00aa009c7ad87c500020f2c0088471017a29ac5368c4301b60aa40018bc50c621bc449380a70cb21404620837d034d007e01a803306e60074004801f001d00ce00e8009001e007c254801d001200cc14b8048806712a40198049806a16cc05e8c408067223c25a80d30012003c02a8035017a1c1c621401d806a39c200ac1670025003600485bd001a085a007c0090022055a000c009002200540028001001e17dc00985ec801f0024005800f000217dc05e80131861003e00a8009000217dc038800f01b61bd2007c01b1e66228c450852b083a0f941c6861901490006028804f0012012400d8f251cfa003c00a801d07460ea400080530b66134c245808f18920e5c625400180363c940048055002227940f1800101b600ca000c3a907460d7410d804b189601b40008bc680a7002402a8f071e063c2c62680010c8e333a00ec04f0012006c7998e7d002a11c4068804d019a00741c486590ad61364225854500a60a5c5cb8b99097d014e0048051017e013c004805100aa0124066848b002a013425a848309fe034432c80811092003c05e8c491896313c0318c4c8093005402786550012014c0688c470746015c49c804880af39f4004800f1df6013c14b8eff0b66191c24582d31995013e01e8eae801f013c007801510460132007c04f0d5e005400780bd188d013e2f8800900a2005402b835d1cfa016c1d183a91dfa0a0404880c90432078c109821504820b2c0fc805f0cb2013a02fc21b1899016e00a805100ae39f400d8f33004e11c406080cd003a01341c4848b09b215141f284b50ad6112c241805b17262e4424a405b8be2002402a80110122036c10c82a90c4e08d40624057801201442f8800b002607b2028c015012a0022027c087188d012e10d8c48807b002c0044015802a00d401e80bd187100f601a80151cda0024008801f1be1) (ReplayFast.packedGroup 2 0x12002c00080030d82000401e8003000e398400280170c49001e06f803d000636340048031000b002400580010006002400886e28007000c2f680030002037c4784003801e001400380030472403c004800d00aa004c007801719660a4c6574013801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29977 : (runProg 6 (evenMask 217) (s29977,get4 s29977 0) p29977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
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
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h52 h55 h57 h69 h74 h75 h85 h89 h97 h116 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s29977 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1037 u116 116),Z5792,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1958,Z6798,Z1958,Z1958⟩,⟨Z2748,(R (R Z7540 u52 52) u116 116),Z2748,Z2748⟩⟩,⟨⟨Z293,Z4860,Z293,Z293⟩,⟨Z1316,Z6044,Z1316,Z1316⟩,⟨Z2121,Z6945,Z2121,Z2121⟩,⟨Z2995,(R Z7709 u89 89),Z2995,Z2995⟩⟩,⟨⟨(R u75 Z543 75),Z5267,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u96 Z1558 96),Z6364,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2303,Z7090,Z2303,Z2303⟩,⟨Z3208,(R (R Z7807 u52 52) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R Z749 u11 11),Z5565,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R Z1763 u97 97),Z6598,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2433 112),Z7416,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3489⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3823,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R Z1116 u21 21),Z5827,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1988,(R (R (R Z6833 u52 52) u89 89) u116 116),Z1988,Z1988⟩,⟨Z2782,(R Z7583 u89 89),Z2782,Z2782⟩⟩,⟨⟨Z332,Z4951,Z332,Z332⟩,⟨Z1404,Z6112,Z1404,Z1404⟩,⟨Z2168,Z6968,Z2168,Z2168⟩,⟨Z3045,Z7733,Z3045,Z3045⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5309,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1603 96),Z6414,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2334,(R Z7123 u89 89),Z2334,Z2334⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5628,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1817 u97 97),(R (R Z6632 u52 52) u116 116),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2475 112),Z7451,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3555⟩⟩,⟨⟨⟨Z174,Z3866,Z174,Z174⟩,⟨Z1148,Z5862,Z1148,Z1148⟩,⟨(R Z2026 u119 119),Z6854,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u55 (R Z2813 u51 51) 55),Z7607,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨Z365,Z5087,Z365,Z365⟩,⟨(R u96 Z1451 96),(R (R Z6148 u52 52) u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2217,(R (R Z7003 u52 52) u116 116),Z2217,Z2217⟩,⟨Z3109,Z7760,Z3109,Z3109⟩⟩,⟨⟨(R u9 Z630 9),Z5416,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1645 96),(R Z6504 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2351 48),Z7143,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3357⟩,⟨⟨(R Z934 u81 81),Z5703,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1866,Z6718,Z1866,Z1866⟩,⟨(R u113 Z2511 113),(R (R Z7478 u52 52) u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3635⟩⟩,⟨⟨⟨Z247,Z4737,Z247,Z247⟩,⟨(R u32 Z1221 32),Z5976,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),Z6877,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2958,(R Z7690 u89 89),Z2958,Z2958⟩⟩,⟨⟨(R (R (R u9 Z429 9) u10 10) u11 11),Z5189,(R (R (R u9 Z429 9) u10 10) u11 11),(R (R (R u9 Z429 9) u10 10) u11 11)⟩,⟨Z1508,Z6312,Z1508,Z1508⟩,⟨(R u48 Z2253 48),Z7030,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3154,(R (R Z7784 u52 52) u116 116),Z3154,Z3154⟩⟩,⟨⟨(R Z692 u10 10),Z5508,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6548 u52 52) u116 116),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2389 112),Z7164,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3410⟩,⟨⟨(R Z988 u81 81),Z5745,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6746,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u55 (R u49 Z2682 49) 55),(R Z7514 u89 89),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1041 u116 116),Z5805,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1963,Z6804,Z1963,Z1963⟩,⟨(R Z2757 u50 50),Z7545,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z297 u69 69),Z4878,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u74 Z1349 74),(R Z6060 u89 89),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6950,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2999,(R Z7713 u89 89),Z2999,Z2999⟩⟩,⟨⟨(R u75 Z547 75),Z5276,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u32 Z1574 32),(R (R Z6380 u52 52) u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2313,Z7098,Z2313,Z2313⟩,⟨(R u55 Z3225 55),Z7816,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z766,Z5574,Z766,Z766⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6606 u52 52) u116 116),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),Z7421,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3496⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3830,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u85 Z1124 85),Z5833,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u55 Z1994 55),(R Z6838 u89 89),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z2786,Z7590,Z2786,Z2786⟩⟩,⟨⟨Z345,Z5007,Z345,Z345⟩,⟨(R u32 Z1419 32),(R Z6126 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2172 74),(R Z6984 u89 89),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3049,Z7739,Z3049,Z3049⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z5333,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1607 96),(R (R Z6428 u52 52) u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2338,Z7128,Z2338,Z2338⟩,Z3318⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5652,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1822,Z6652,Z1822,Z1822⟩,⟨(R u112 Z2479 112),Z7456,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3564⟩⟩,⟨⟨⟨Z179,Z3870,Z179,Z179⟩,⟨(R u85 Z1177 85),Z5868,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2030,Z6858,Z2030,Z2030⟩,⟨(R (R Z2887 u116 116) u119 119),(R (R Z7612 u52 52) u116 116),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨Z378,Z5146,Z378,Z378⟩,⟨(R u96 Z1458 96),Z6157,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2225 75),Z7009,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3121,Z7768,Z3121,Z3121⟩⟩,⟨⟨Z647,Z5441,Z647,Z647⟩,⟨(R u96 Z1649 96),(R (R (R Z6512 u52 52) u89 89) u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2361 48),Z7147,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3380⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5720,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1870 u116 116),Z6724,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2553 113),Z7487,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3642⟩⟩,⟨⟨⟨Z267,Z4760,Z267,Z267⟩,⟨(R u96 Z1236 96),(R Z5987 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2071 112),(R Z6890 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7695 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z499 74),Z5211,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1523 32),Z6324,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),Z7073,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3158,Z7789,Z3158,Z3158⟩⟩,⟨⟨(R Z697 u10 10),Z5526,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1749,Z6560,Z1749,Z1749⟩,⟨(R u48 Z2405 48),Z7171,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3436⟩,⟨⟨Z992,Z5753,Z992,Z992⟩,⟨Z1930,(R Z6782 u89 89),Z1930,Z1930⟩,⟨(R u55 (R u49 Z2693 49) 55),Z7522,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3771,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5812,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1971,Z6810,Z1971,Z1971⟩,⟨Z2774,(R (R Z7556 u52 52) u116 116),Z2774,Z2774⟩⟩,⟨⟨Z309,Z4901,Z309,Z309⟩,⟨Z1360,Z6074,Z1360,Z1360⟩,⟨Z2153,Z6954,Z2153,Z2153⟩,⟨Z3018,(R (R (R Z7720 u52 52) u89 89) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u75 Z558 75),Z5289,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u32 Z1579 32),Z6398,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2326,Z7102,Z2326,Z2326⟩,⟨Z3260,(R (R Z7822 u52 52) u116 116),Z3260,Z3260⟩⟩,⟨⟨Z777,Z5583,Z777,Z777⟩,⟨Z1797,Z6617,Z1797,Z1797⟩,⟨(R u48 Z2458 48),(R Z7436 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3505⟩⟩,⟨⟨⟨Z159,Z3849,Z159,Z159⟩,⟨(R u85 Z1128 85),Z5837,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2007,(R (R Z6842 u52 52) u116 116),Z2007,Z2007⟩,⟨(R u55 Z2795 55),Z7595,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R Z349 u69 69),Z5046,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u32 Z1430 32),Z6133,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2182 74),(R Z6989 u89 89),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3075,Z7746,Z3075,Z3075⟩⟩,⟨⟨(R u74 Z607 74),Z5373,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1628 32),Z6448,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2342,Z7132,Z2342,Z2342⟩,Z3331⟩,⟨⟨Z921,Z5678,Z921,Z921⟩,⟨(R Z1843 u52 52),(R (R Z6672 u52 52) u116 116),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2483 112),Z7467,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3615⟩⟩,⟨⟨⟨Z186,Z3875,Z186,Z186⟩,⟨Z1191,Z5879,Z1191,Z1191⟩,⟨(R u48 Z2039 48),(R (R Z6863 u52 52) u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2921 113),(R (R Z7618 u52 52) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z386,Z5160,Z386,Z386⟩,⟨Z1482,Z6168,Z1482,Z1482⟩,⟨(R u75 Z2230 75),Z7015,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R Z3131 u57 57),Z7773,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5472,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1653 96),(R Z6524 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2375 112),(R (R Z7152 u52 52) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3386⟩,⟨⟨Z968,Z5733,Z968,Z968⟩,⟨(R (R Z1893 u5 5) u33 33),Z6734,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2557 113),Z7492,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4779,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1245 96),Z6002,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2083,(R (R Z6895 u52 52) u116 116),Z2083,Z2083⟩,⟨Z2984,(R (R (R Z7699 u52 52) u89 89) u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u74 Z503 74),Z5230,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1534 32),(R (R Z6328 u52 52) u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2274 112),Z7077,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3179,(R (R Z7797 u52 52) u116 116),Z3179,Z3179⟩⟩,⟨⟨(R u74 Z715 74),Z5549,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1754,Z6570,Z1754,Z1754⟩,⟨(R u48 Z2409 48),Z7402,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3456⟩,⟨⟨(R Z1015 u52 52),Z5767,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1944,(R (R Z6787 u52 52) u116 116),Z1944,Z1944⟩,⟨(R u113 (R u85 Z2714 85) 113),Z7531,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,Z5816,Z1095,Z1095⟩,⟨Z1975,(R Z6829 u89 89),Z1975,Z1975⟩,⟨Z2778,(R Z7579 u89 89),Z2778,Z2778⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4920,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u75 Z1394 75),Z6084,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2164,(R Z6960 u89 89),Z2164,Z2164⟩,⟨Z3032,(R Z7725 u89 89),Z3032,Z3032⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5303,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1599 96),Z6409,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2330,(R Z7119 u89 89),Z2330,Z2330⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7847,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5597,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1812 u97 97),Z6623,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2471 48),(R Z7442 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3515⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3860,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1137,Z5855,Z1137,Z1137⟩,⟨Z2018,Z6848,Z2018,Z2018⟩,⟨(R u55 Z2807 55),Z7600,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z356,Z5058,Z356,Z356⟩,⟨(R u96 Z1444 96),Z6140,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2203,(R (R Z6995 u52 52) u116 116),Z2203,Z2203⟩,⟨(R Z3103 u116 116),Z7751,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z622,Z5396,Z622,Z622⟩,⟨(R u32 Z1636 32),(R Z6496 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2346,Z7138,Z2346,Z2346⟩,Z3339⟩,⟨⟨(R Z930 u81 81),Z5692,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1848,Z6704,Z1848,Z1848⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7473,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3619⟩⟩,⟨⟨⟨Z190,Z3880,Z190,Z190⟩,⟨(R u32 Z1215 32),Z5956,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2048 48),Z6868,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2933 113),Z7626,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z405,Z5183,Z405,Z405⟩,⟨(R u85 Z1501 85),Z6300,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2243 48),Z7021,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3145,Z7777,Z3145,Z3145⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5501,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1657 96),(R Z6532 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2385 112),(R (R Z7158 u52 52) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3394⟩,⟨⟨(R Z983 u81 81),Z5741,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1899,Z6741,Z1899,Z1899⟩,⟨(R u113 Z2616 113),Z7499,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3663⟩⟩,⟨⟨⟨Z287,Z4827,Z287,Z287⟩,⟨(R u9 Z1266 9),Z6020,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u9 Z2096 9),Z6938,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2991,(R Z7704 u89 89),Z2991,Z2991⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5254,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1548 96),Z6350,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2281 112),Z7086,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3189,Z7802,Z3189,Z3189⟩⟩,⟨⟨Z739,Z5560,Z739,Z739⟩,⟨(R Z1759 u97 97),(R (R Z6578 u52 52) u116 116),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2429 112),Z7410,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3463⟩,⟨⟨Z1023,Z5786,Z1023,Z1023⟩,⟨Z1954,Z6792,Z1954,Z1954⟩,⟨Z2734,Z7536,Z2734,Z2734⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3760,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R Z1038 u116 116),Z5794,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1959,Z6799,Z1959,Z1959⟩,⟨Z2749,Z7541,Z2749,Z2749⟩⟩,⟨⟨(R Z294 u69 69),Z4867,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1333 u10 10),Z6046,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6946,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2996,(R Z7710 u89 89),Z2996,Z2996⟩⟩,⟨⟨(R u75 Z544 75),Z5268,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1559 96),Z6366,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2307,Z7092,Z2307,Z2307⟩,⟨Z3210,Z7810,Z3210,Z3210⟩⟩,⟨⟨(R u75 Z761 75),Z5569,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1765,Z6600,Z1765,Z1765⟩,⟨(R u112 Z2434 112),(R (R Z7417 u52 52) u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3824,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1119 u21 21),Z5830,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u55 Z1989 55),(R Z6834 u89 89),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2783,(R Z7585 u89 89),Z2783,Z2783⟩⟩,⟨⟨Z333,Z4971,Z333,Z333⟩,⟨(R u75 Z1405 75),Z6114,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u74 Z2169 74),Z6970,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3046,Z7734,Z3046,Z3046⟩⟩,⟨⟨(R Z590 u11 11),Z5311,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1604 96),Z6416,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2335,(R Z7125 u89 89),Z2335,Z2335⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z883,Z5631,Z883,Z883⟩,⟨Z1818,Z6636,Z1818,Z1818⟩,⟨(R u112 Z2476 112),Z7452,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3559⟩⟩,⟨⟨⟨Z175,Z3867,Z175,Z175⟩,⟨(R u55 Z1167 55),Z5864,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z2027 u119 119),Z6855,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2840,Z7609,Z2840,Z2840⟩⟩,⟨⟨Z372,Z5092,Z372,Z372⟩,⟨(R u96 Z1452 96),Z6149,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2218,Z7006,Z2218,Z2218⟩,⟨Z3114,Z7761,Z3114,Z3114⟩⟩,⟨⟨(R u9 Z631 9),Z5417,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1646 96),(R Z6506 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2352 48),Z7144,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3372⟩,⟨⟨Z936,Z5704,Z936,Z936⟩,⟨(R Z1867 u116 116),(R Z6720 u89 89),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2512 113),Z7481,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3637⟩⟩,⟨⟨⟨Z261,Z4743,Z261,Z261⟩,⟨(R u96 Z1229 96),Z5978,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2065 112),Z6882,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2959,(R (R (R Z7691 u52 52) u89 89) u116 116),Z2959,Z2959⟩⟩,⟨⟨(R u74 Z496 74),Z5191,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u85 Z1512 85),Z6314,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2254 48),Z7068,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3155,(R (R Z7785 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R Z693 u10 10),Z5514,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6552,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2402 48),Z7165,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3432⟩,⟨⟨Z989,Z5746,Z989,Z989⟩,⟨(R (R Z1923 u69 69) u97 97),Z6747,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u49 Z2686 49),(R Z7515 u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3765,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1070 85),Z5807,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1967,Z6805,Z1967,Z1967⟩,⟨(R Z2759 u50 50),(R (R Z7546 u52 52) u116 116),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R Z298 u69 69),Z4880,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u74 Z1350 74),Z6062,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2136,Z6951,Z2136,Z2136⟩,⟨Z3005,(R Z7716 u89 89),Z3005,Z3005⟩⟩,⟨⟨(R u75 Z548 75),Z5280,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1575 32),Z6384,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2314,Z7099,Z2314,Z2314⟩,⟨Z3234,Z7817,Z3234,Z3234⟩⟩,⟨⟨(R u75 Z767 75),Z5576,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6607 u52 52) u116 116),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2453,Z7422,Z2453,Z2453⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1125 85),Z5834,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u55 Z1996 55),Z6839,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 Z2789 55),(R (R Z7591 u52 52) u116 116),(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨Z346,Z5012,Z346,Z346⟩,⟨(R u32 Z1420 32),(R Z6128 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2177 74),(R Z6985 u89 89),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3050,Z7740,Z3050,Z3050⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5362,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1608 96),Z6432,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2339,Z7129,Z2339,Z2339⟩,Z3322⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5654,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1825,(R (R Z6656 u52 52) u116 116),Z1825,Z1825⟩,⟨(R u112 Z2480 112),Z7458,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3595⟩⟩,⟨⟨⟨Z180,Z3871,Z180,Z180⟩,⟨(R u85 Z1185 85),Z5870,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2032 48),Z6860,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2888 u116 116) u119 119),Z7613,(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z379,Z5147,Z379,Z379⟩,⟨Z1466,Z6159,Z1466,Z1466⟩,⟨Z2227,(R (R Z7010 u52 52) u116 116),Z2227,Z2227⟩,⟨(R Z3126 u57 57),Z7769,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z648,Z5453,Z648,Z648⟩,⟨(R u96 Z1650 96),(R Z6514 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2362 48),Z7149,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3382⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5727,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1871,Z6726,Z1871,Z1871⟩,⟨(R u113 Z2554 113),Z7488,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4767,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1238 96),Z5993,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),Z6891,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7696 u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z500 74),Z5217,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1531 32),(R (R Z6325 u52 52) u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2261 48),Z7074,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3163,Z7790,Z3163,Z3163⟩⟩,⟨⟨(R u74 Z702 74),Z5529,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1750,Z6562,Z1750,Z1750⟩,⟨(R u48 Z2406 48),Z7398,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3437⟩,⟨⟨Z997,Z5759,Z997,Z997⟩,⟨Z1931,Z6783,Z1931,Z1931⟩,⟨(R u49 Z2698 49),Z7523,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3773,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5813,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1972,Z6813,Z1972,Z1972⟩,⟨Z2775,Z7559,Z2775,Z2775⟩⟩,⟨⟨Z310,Z4902,Z310,Z310⟩,⟨Z1364,Z6076,Z1364,Z1364⟩,⟨(R Z2158 u10 10),Z6956,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z7721 u52 52) u89 89) u116 116),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5291,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1580 32),Z6400,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2327,Z7104,Z2327,Z2327⟩,⟨(R Z3261 u119 119),Z7826,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5584,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1798,Z6619,Z1798,Z1798⟩,⟨(R u48 Z2461 48),(R Z7437 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3506⟩⟩,⟨⟨⟨Z160,Z3854,Z160,Z160⟩,⟨(R u85 Z1129 85),Z5849,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2010,Z6843,Z2010,Z2010⟩,⟨(R u55 Z2796 55),Z7597,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R Z352 u69 69),Z5053,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1431 32),Z6134,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2183,(R Z6991 u89 89),Z2183,Z2183⟩,⟨(R Z3078 u52 52),Z7747,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z618,Z5381,Z618,Z618⟩,⟨(R u32 Z1629 32),(R Z6493 u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2343,Z7134,Z2343,Z2343⟩,Z3333⟩,⟨⟨Z923,Z5679,Z923,Z923⟩,⟨(R Z1844 u52 52),Z6680,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2484 112),(R (R Z7468 u52 52) u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3616⟩⟩,⟨⟨⟨Z187,Z3876,Z187,Z187⟩,⟨(R Z1199 u119 119),Z5882,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2041 48),Z6864,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2924 113),(R (R Z7620 u52 52) u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z400,Z5164,Z400,Z400⟩,⟨Z1485,Z6294,Z1485,Z1485⟩,⟨(R u75 Z2231 75),(R (R Z7016 u52 52) u116 116),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3132,Z7774,Z3132,Z3132⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5476,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1654 96),(R Z6526 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2376 112),Z7153,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3388⟩,⟨⟨Z969,Z5735,Z969,Z969⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6737 u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2558 113),Z7493,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3656⟩⟩,⟨⟨⟨Z284,Z4795,Z284,Z284⟩,⟨(R u96 Z1247 96),(R (R Z6006 u52 52) u116 116),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2084,Z6898,Z2084,Z2084⟩,⟨Z2985,(R Z7700 u89 89),Z2985,Z2985⟩⟩,⟨⟨(R u74 Z504 74),Z5242,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1535 32),Z6332,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2275 112),Z7079,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3181,Z7798,Z3181,Z3181⟩⟩,⟨⟨Z721,Z5550,Z721,Z721⟩,⟨Z1755,Z6572,Z1755,Z1755⟩,⟨(R u48 Z2410 48),Z7404,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3458⟩,⟨⟨Z1016,Z5773,Z1016,Z1016⟩,⟨Z1948,Z6788,Z1948,Z1948⟩,⟨(R u113 Z2724 113),Z7532,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3820,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1111,Z5823,Z1111,Z1111⟩,⟨Z1976,(R Z6830 u89 89),Z1976,Z1976⟩,⟨Z2779,(R Z7580 u89 89),Z2779,Z2779⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4923,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1395,Z6092,Z1395,Z1395⟩,⟨Z2165,Z6961,Z2165,Z2165⟩,⟨Z3035,(R Z7726 u89 89),Z3035,Z3035⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5304,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1600 96),Z6410,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2331,(R Z7120 u89 89),Z2331,Z2331⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7848,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5603,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1813 u97 97),Z6624,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2472 112),(R Z7443 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3528⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3861,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1138,Z5856,Z1138,Z1138⟩,⟨Z2021,Z6849,Z2021,Z2021⟩,⟨(R u55 (R Z2808 u51 51) 55),Z7602,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩⟩,⟨⟨Z357,Z5062,Z357,Z357⟩,⟨(R u96 Z1445 96),Z6143,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2206,Z6998,Z2206,Z2206⟩,⟨(R Z3104 u116 116),Z7753,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u9 Z624 9),Z5408,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1642 32),(R Z6498 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2347,(R (R Z7139 u52 52) u116 116),Z2347,Z2347⟩,Z3341⟩,⟨⟨(R Z931 u81 81),Z5697,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1857,Z6708,Z1857,Z1857⟩,⟨(R u113 Z2506 113),(R (R Z7474 u52 52) u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3620⟩⟩,⟨⟨⟨Z191,Z3881,Z191,Z191⟩,⟨(R u32 Z1216 32),Z5958,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2050 48),(R (R Z6869 u52 52) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2936 113),Z7631,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5184,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1502,(R Z6306 u89 89),Z1502,Z1502⟩,⟨(R u48 Z2247 48),(R (R Z7022 u52 52) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3150,Z7779,Z3150,Z3150⟩⟩,⟨⟨Z671,Z5504,Z671,Z671⟩,⟨(R u96 Z1658 96),Z6542,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2386 112),(R (R Z7160 u52 52) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3395⟩,⟨⟨(R Z984 u81 81),Z5742,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1911,(R (R Z6742 u52 52) u116 116),Z1911,Z1911⟩,⟨(R u113 Z2617 113),Z7500,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3665⟩⟩,⟨⟨⟨Z288,Z4848,Z288,Z288⟩,⟨(R (R Z1276 u17 17) u57 57),Z6024,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6939,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2992,(R Z7705 u89 89),Z2992,Z2992⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5257,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1549 96),Z6352,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2286 112),Z7087,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3191,(R (R Z7803 u52 52) u116 116),Z3191,Z3191⟩⟩,⟨⟨(R Z746 u11 11),Z5562,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R Z1760 u97 97),(R (R Z6580 u52 52) u116 116),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2430 112),(R Z7412 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3465⟩,⟨⟨Z1027,Z5787,Z1027,Z1027⟩,⟨Z1955,Z6793,Z1955,Z1955⟩,⟨Z2742,Z7537,Z2742,Z2742⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3761,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1039 u116 116),Z5798,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1960,(R (R Z6800 u52 52) u116 116),Z1960,Z1960⟩,⟨Z2750,Z7543,Z2750,Z2750⟩⟩,⟨⟨(R Z295 u69 69),Z4874,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u74 Z1347 74),Z6048,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6948 u89 89),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2997,(R Z7711 u89 89),Z2997,Z2997⟩⟩,⟨⟨(R u75 Z545 75),Z5269,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1560 96),Z6372,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2309,Z7094,Z2309,Z2309⟩,⟨Z3211,Z7811,Z3211,Z3211⟩⟩,⟨⟨(R u75 Z762 75),Z5570,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1770,Z6604,Z1770,Z1770⟩,⟨(R u112 Z2435 112),Z7418,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3827,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1121,Z5831,Z1121,Z1121⟩,⟨Z1990,(R Z6836 u89 89),Z1990,Z1990⟩,⟨Z2784,(R Z7586 u89 89),Z2784,Z2784⟩⟩,⟨⟨Z336,Z4993,Z336,Z336⟩,⟨(R u75 Z1406 75),Z6116,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2170,(R Z6982 u89 89),Z2170,Z2170⟩,⟨Z3047,(R (R Z7735 u52 52) u116 116),Z3047,Z3047⟩⟩,⟨⟨(R Z591 u10 10),Z5312,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1605 96),Z6420,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2336,(R Z7126 u89 89),Z2336,Z2336⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z894,Z5649,Z894,Z894⟩,⟨Z1819,Z6644,Z1819,Z1819⟩,⟨(R u112 Z2477 112),Z7454,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3560⟩⟩,⟨⟨⟨Z177,Z3868,Z177,Z177⟩,⟨(R u55 Z1168 55),Z5865,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R Z2028 u119 119),Z6856,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u55 Z2843 55),Z7610,(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z374,Z5137,Z374,Z374⟩,⟨(R u96 Z1456 96),Z6150,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2219 75),Z7007,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3115,Z7766,Z3115,Z3115⟩⟩,⟨⟨Z634,Z5434,Z634,Z634⟩,⟨(R u96 Z1647 96),(R Z6508 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2359 48),Z7145,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3375⟩,⟨⟨Z941,Z5706,Z941,Z941⟩,⟨(R Z1868 u116 116),Z6722,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2515 113),Z7482,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3639⟩⟩,⟨⟨⟨Z262,Z4750,Z262,Z262⟩,⟨(R u96 Z1232 96),(R Z5985 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2067 112),Z6883,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2962,(R Z7692 u89 89),Z2962,Z2962⟩⟩,⟨⟨(R u74 Z497 74),Z5192,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1515 u89 89),Z6316,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2255 48),(R Z7071 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3156,(R (R Z7786 u52 52) u116 116),Z3156,Z3156⟩⟩,⟨⟨(R Z694 u10 10),Z5520,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6557,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2403 48),Z7166,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3433⟩,⟨⟨Z990,Z5751,Z990,Z990⟩,⟨Z1924,Z6779,Z1924,Z1924⟩,⟨(R u49 Z2687 49),(R (R (R Z7516 u52 52) u89 89) u116 116),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3767,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1077 85),Z5809,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1968,(R Z6807 u89 89),Z1968,Z1968⟩,⟨Z2764,Z7550,Z2764,Z2764⟩⟩,⟨⟨Z300,Z4882,Z300,Z300⟩,⟨(R u74 Z1353 74),Z6064,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2144,Z6952,Z2144,Z2144⟩,⟨Z3006,(R Z7717 u89 89),Z3006,Z3006⟩⟩,⟨⟨(R u75 Z556 75),Z5287,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u32 Z1576 32),Z6392,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2315,Z7100,Z2315,Z2315⟩,⟨(R Z3258 u119 119),(R (R Z7818 u52 52) u116 116),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u75 Z768 75),Z5580,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6608 u52 52) u116 116),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2456 48),(R Z7434 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3500⟩⟩,⟨⟨⟨Z141,Z3847,Z141,Z141⟩,⟨(R u85 Z1126 85),Z5835,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u55 Z1997 55),Z6840,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u55 Z2790 55),Z7592,(R u55 Z2790 55),(R u55 Z2790 55)⟩⟩,⟨⟨(R Z347 u69 69),Z5020,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u32 Z1425 32),Z6130,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2178 74),(R (R (R Z6986 u52 52) u89 89) u116 116),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3051,Z7741,Z3051,Z3051⟩⟩,⟨⟨(R u75 Z599 75),Z5365,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨Z1624,Z6440,Z1624,Z1624⟩,⟨Z2340,Z7130,Z2340,Z2340⟩,Z3326⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5658,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1833,(R (R Z6664 u52 52) u116 116),Z1833,Z1833⟩,⟨(R u112 Z2481 112),Z7460,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3613⟩⟩,⟨⟨⟨Z183,Z3873,Z183,Z183⟩,⟨(R u85 Z1186 85),Z5871,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2035 48),Z6861,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2891 u116 116) u119 119),Z7615,(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z380,Z5148,Z380,Z380⟩,⟨Z1473,Z6160,Z1473,Z1473⟩,⟨(R u75 Z2228 75),Z7013,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3127 u57 57),(R (R Z7770 u52 52) u116 116),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z654,Z5459,Z654,Z654⟩,⟨(R u96 Z1651 96),(R Z6516 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2363 48),Z7150,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3384⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5730,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1874,Z6728,Z1874,Z1874⟩,⟨(R u113 Z2555 113),(R Z7490 u89 89),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4774,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1241 96),Z5995,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),Z6892,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7697 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z501 74),Z5225,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1532 32),(R (R Z6326 u52 52) u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2269 112),Z7075,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3164,Z7795,Z3164,Z3164⟩⟩,⟨⟨(R u74 Z704 74),Z5537,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1751,Z6564,Z1751,Z1751⟩,⟨(R u48 Z2407 48),(R Z7400 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3452⟩,⟨⟨Z1001,Z5760,Z1001,Z1001⟩,⟨Z1934,Z6784,Z1934,Z1934⟩,⟨(R u113 Z2712 113),Z7524,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3774,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5814,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1973,Z6815,Z1973,Z1973⟩,⟨Z2776,Z7560,Z2776,Z2776⟩⟩,⟨⟨Z320,Z4903,Z320,Z320⟩,⟨Z1373,(R (R Z6078 u52 52) u116 116),Z1373,Z1373⟩,⟨(R Z2159 u10 10),Z6957,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7722 u52 52) u89 89) u116 116),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5293,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1581 32),(R Z6406 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2328,Z7106,Z2328,Z2328⟩,⟨(R Z3262 u119 119),(R (R Z7835 u52 52) u116 116),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5585,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1799,Z6620,Z1799,Z1799⟩,⟨(R u48 Z2465 48),(R (R (R Z7438 u52 52) u89 89) u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3510⟩⟩,⟨⟨⟨Z161,Z3855,Z161,Z161⟩,⟨(R u85 Z1130 85),Z5851,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2014,Z6845,Z2014,Z2014⟩,⟨(R u55 Z2797 55),Z7598,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z353,Z5055,Z353,Z353⟩,⟨(R u32 Z1432 32),Z6135,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2189,Z6992,Z2189,Z2189⟩,⟨Z3094,(R (R Z7748 u52 52) u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u9 Z619 9),Z5388,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1632 32),(R Z6494 u89 89),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2344,Z7136,Z2344,Z2344⟩,Z3335⟩,⟨⟨Z925,Z5683,Z925,Z925⟩,⟨Z1845,Z6684,Z1845,Z1845⟩,⟨(R u112 Z2485 112),Z7469,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3617⟩⟩,⟨⟨⟨Z188,Z3878,Z188,Z188⟩,⟨(R u32 Z1209 32),(R (R Z5930 u52 52) u116 116),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),Z6866,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2927 113),(R (R Z7621 u52 52) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z403,Z5171,Z403,Z403⟩,⟨(R Z1490 u21 21),Z6296,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u75 Z2235 75),Z7017,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3138,Z7775,Z3138,Z3138⟩⟩,⟨⟨(R Z667 u73 73),Z5480,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1655 96),(R Z6528 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2377 112),Z7155,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3392⟩,⟨⟨Z972,Z5736,Z972,Z972⟩,⟨(R (R Z1896 u5 5) u33 33),Z6738,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2574 u116 116),Z7494,(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3660⟩⟩,⟨⟨⟨Z285,Z4803,Z285,Z285⟩,⟨(R u9 Z1257 9),(R (R Z6008 u52 52) u116 116),(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u9 Z2087 9),(R Z6935 u89 89),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z2986,(R Z7702 u89 89),Z2986,Z2986⟩⟩,⟨⟨(R u74 Z505 74),Z5249,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1546 96),Z6340,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2279 112),(R Z7084 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3182,Z7800,Z3182,Z3182⟩⟩,⟨⟨Z724,Z5555,Z724,Z724⟩,⟨Z1756,Z6574,Z1756,Z1756⟩,⟨(R u48 Z2411 48),(R (R Z7405 u52 52) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3460⟩,⟨⟨Z1017,Z5778,Z1017,Z1017⟩,⟨Z1951,Z6790,Z1951,Z1951⟩,⟨(R u113 (R u85 Z2725 85) 113),(R (R Z7533 u52 52) u116 116),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3821,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1113,Z5824,Z1113,Z1113⟩,⟨Z1977,(R Z6831 u89 89),Z1977,Z1977⟩,⟨Z2780,(R Z7581 u89 89),Z2780,Z2780⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4929,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u75 Z1396 75),Z6095,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u74 Z2166 74),Z6964,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3041,(R Z7731 u89 89),Z3041,Z3041⟩⟩,⟨⟨Z565,Z5305,Z565,Z565⟩,⟨(R u96 Z1601 96),Z6411,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2332,(R Z7121 u89 89),Z2332,Z2332⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5616,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1814 u97 97),Z6628,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2473 112),(R (R Z7447 u52 52) u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3531⟩⟩,⟨⟨⟨Z172,Z3862,Z172,Z172⟩,⟨Z1140,Z5859,Z1140,Z1140⟩,⟨(R Z2024 u119 119),(R (R Z6850 u52 52) u116 116),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u55 (R Z2809 u51 51) 55),Z7605,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨Z359,Z5068,Z359,Z359⟩,⟨(R u96 Z1446 96),Z6144,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2211 u11 11),Z7001,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3105,(R (R Z7754 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R u9 Z625 9),Z5414,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1643 96),(R Z6500 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2349 48),Z7140,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3351⟩,⟨⟨(R Z932 u81 81),Z5698,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1859,Z6712,Z1859,Z1859⟩,⟨(R u113 Z2507 113),(R (R Z7476 u52 52) u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3632⟩⟩,⟨⟨⟨Z192,Z3886,Z192,Z192⟩,⟨(R u32 Z1218 32),Z5960,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),(R (R Z6871 u52 52) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2942 u89 89),(R Z7688 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5185,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u85 Z1506 85),(R Z6308 u89 89),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2248 48),(R (R Z7024 u52 52) u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3152,Z7781,Z3152,Z3152⟩⟩,⟨⟨Z679,Z5505,Z679,Z679⟩,⟨Z1712,Z6544,Z1712,Z1712⟩,⟨(R u112 Z2387 112),(R (R Z7161 u52 52) u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3397⟩,⟨⟨(R Z985 u81 81),Z5743,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6743,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2626 u116 116) u119 119),(R Z7512 u89 89),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩,Z3666⟩⟩,⟨⟨⟨Z289,Z4854,Z289,Z289⟩,⟨Z1307,Z6032,Z1307,Z1307⟩,⟨Z2110,(R (R Z6940 u52 52) u116 116),Z2110,Z2110⟩,⟨Z2993,(R (R (R Z7706 u52 52) u89 89) u116 116),Z2993,Z2993⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5263,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1556 96),(R Z6358 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2287 112),Z7088,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3206,(R (R Z7805 u52 52) u116 116),Z3206,Z3206⟩⟩,⟨⟨(R Z747 u11 11),Z5563,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R Z1761 u97 97),Z6592,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2431 112),Z7413,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3467⟩,⟨⟨Z1029,Z5788,Z1029,Z1029⟩,⟨Z1956,(R Z6795 u89 89),Z1956,Z1956⟩,⟨Z2743,Z7538,Z2743,Z2743⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3763,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1040 u116 116),Z5803,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1962,Z6801,Z1962,Z1962⟩,⟨Z2754,Z7544,Z2754,Z2754⟩⟩,⟨⟨(R Z296 u69 69),Z4875,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1348,(R Z6058 u89 89),Z1348,Z1348⟩,⟨(R (R Z2134 u73 73) u97 97),Z6949,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2998,(R (R (R Z7712 u52 52) u89 89) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u75 Z546 75),Z5272,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u32 Z1573 32),Z6376,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2312,Z7097,Z2312,Z2312⟩,⟨(R u55 Z3222 55),Z7815,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R u75 Z763 75),Z5571,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6605 u52 52) u116 116),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2436 112),Z7420,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3495⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3828,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u85 Z1122 85),Z5832,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u55 Z1993 55),(R Z6837 u89 89),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2785,(R Z7587 u89 89),Z2785,Z2785⟩⟩,⟨⟨Z344,Z5001,Z344,Z344⟩,⟨(R Z1408 u89 89),Z6120,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u74 Z2171 74),(R Z6983 u89 89),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3048,Z7736,Z3048,Z3048⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z5332,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1606 96),Z6424,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2337,(R Z7127 u89 89),Z2337,Z2337⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5651,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1820,Z6648,Z1820,Z1820⟩,⟨(R u112 Z2478 112),(R (R Z7455 u52 52) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3561⟩⟩,⟨⟨⟨Z178,Z3869,Z178,Z178⟩,⟨(R u85 Z1175 85),Z5867,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2029 u119 119),(R (R Z6857 u52 52) u116 116),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z2866 u52 52),Z7611,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z377,Z5143,Z377,Z377⟩,⟨(R u96 Z1457 96),Z6152,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2224 75),Z7008,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3120,Z7767,Z3120,Z3120⟩⟩,⟨⟨(R u9 Z637 9),Z5439,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1648 96),(R (R (R Z6510 u52 52) u89 89) u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2360 48),(R (R Z7146 u52 52) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3378⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5707,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R Z1869 u116 116),Z6723,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7486,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3641⟩⟩,⟨⟨⟨Z263,Z4758,Z263,Z263⟩,⟨(R u96 Z1235 96),(R Z5986 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2070 112),Z6887,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2965,(R Z7694 u89 89),Z2965,Z2965⟩⟩,⟨⟨(R u74 Z498 74),Z5203,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1522 32),Z6320,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),Z7072,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3157,Z7788,Z3157,Z3157⟩⟩,⟨⟨Z695,Z5524,Z695,Z695⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6559,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2404 48),Z7170,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3434⟩,⟨⟨Z991,Z5752,Z991,Z991⟩,⟨Z1928,Z6780,Z1928,Z1928⟩,⟨(R u55 (R u49 Z2692 49) 55),(R Z7521 u89 89),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3769,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5811,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1969,Z6808,Z1969,Z1969⟩,⟨Z2770,Z7551,Z2770,Z2770⟩⟩,⟨⟨Z308,Z4900,Z308,Z308⟩,⟨(R Z1355 u89 89),Z6072,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2150,(R (R Z6953 u52 52) u116 116),Z2150,Z2150⟩,⟨Z3009,(R (R (R Z7718 u52 52) u89 89) u116 116),Z3009,Z3009⟩⟩,⟨⟨(R u75 Z557 75),Z5288,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1578 32),Z6396,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2317,(R (R Z7101 u52 52) u116 116),Z2317,Z2317⟩,⟨(R Z3259 u119 119),(R (R Z7820 u52 52) u116 116),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z774,Z5581,Z774,Z774⟩,⟨Z1796,Z6612,Z1796,Z1796⟩,⟨(R u48 Z2457 48),(R Z7435 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3501⟩⟩,⟨⟨⟨Z158,Z3848,Z158,Z158⟩,⟨(R u85 Z1127 85),Z5836,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2004,Z6841,Z2004,Z2004⟩,⟨(R u55 Z2791 55),Z7594,(R u55 Z2791 55),(R u55 Z2791 55)⟩⟩,⟨⟨(R Z348 u69 69),Z5035,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u32 Z1426 32),Z6132,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2180 74),(R Z6987 u89 89),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3052,(R (R Z7742 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨(R u75 Z601 75),Z5368,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1627 32),Z6444,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2341,(R (R Z7131 u52 52) u116 116),Z2341,Z2341⟩,Z3328⟩,⟨⟨Z920,Z5671,Z920,Z920⟩,⟨(R Z1839 u52 52),(R (R Z6668 u52 52) u116 116),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 Z2482 112),(R (R Z7462 u52 52) u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3614⟩⟩,⟨⟨⟨Z185,Z3874,Z185,Z185⟩,⟨(R u85 Z1188 85),Z5872,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2038 48),Z6862,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2892 u116 116),Z7617,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z382,Z5156,Z382,Z382⟩,⟨Z1479,Z6164,Z1479,Z1479⟩,⟨Z2229,Z7014,Z2229,Z2229⟩,⟨(R Z3130 u57 57),Z7771,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z660,Z5464,Z660,Z660⟩,⟨(R u96 Z1652 96),(R Z6522 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2364 48),Z7151,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3385⟩,⟨⟨Z967,Z5731,Z967,Z967⟩,⟨(R Z1892 u33 33),Z6733,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2556 113),Z7491,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4776,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1244 96),Z5996,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2079,Z6894,Z2079,Z2079⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7698 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z502 74),Z5227,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1533 32),(R (R Z6327 u52 52) u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2273 112),(R (R Z7076 u52 52) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3165,Z7796,Z3165,Z3165⟩⟩,⟨⟨(R u74 Z714 74),Z5543,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1753,Z6568,Z1753,Z1753⟩,⟨(R u48 Z2408 48),Z7401,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3455⟩,⟨⟨(R Z1014 u52 52),Z5764,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1943,Z6786,Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R (R Z7525 u52 52) u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3810,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5815,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1974,Z6817,Z1974,Z1974⟩,⟨Z2777,(R Z7578 u89 89),Z2777,Z2777⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4916,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1375,(R (R Z6080 u52 52) u116 116),Z1375,Z1375⟩,⟨(R Z2162 u10 10),Z6958,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3031,(R Z7724 u89 89),Z3031,Z3031⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5298,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1582 32),(R Z6408 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2329,(R Z7118 u89 89),Z2329,Z2329⟩,⟨Z3264,(R (R Z7836 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5586,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1801,Z6621,Z1801,Z1801⟩,⟨(R u48 Z2469 48),(R Z7439 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3512⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3859,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u85 Z1131 85),Z5852,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2016,Z6846,Z2016,Z2016⟩,⟨(R u55 Z2802 55),(R (R Z7599 u52 52) u116 116),(R u55 Z2802 55),(R u55 Z2802 55)⟩⟩,⟨⟨Z354,Z5056,Z354,Z354⟩,⟨(R u96 Z1440 96),Z6136,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2197,Z6994,Z2197,Z2197⟩,⟨Z3101,Z7749,Z3101,Z3101⟩⟩,⟨⟨Z621,Z5389,Z621,Z621⟩,⟨(R u32 Z1634 32),(R Z6495 u89 89),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2345,Z7137,Z2345,Z2345⟩,Z3337⟩,⟨⟨Z927,Z5684,Z927,Z927⟩,⟨Z1846,Z6688,Z1846,Z1846⟩,⟨(R u112 Z2487 112),Z7472,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3618⟩⟩,⟨⟨⟨Z189,Z3879,Z189,Z189⟩,⟨(R u32 Z1212 32),Z5942,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2047 48),Z6867,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2930 113),(R (R Z7622 u52 52) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z404,Z5182,Z404,Z404⟩,⟨(R u85 Z1500 85),Z6298,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2236,Z7019,Z2236,Z2236⟩,⟨Z3141,(R (R Z7776 u52 52) u116 116),Z3141,Z3141⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5499,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1656 96),(R Z6530 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2378 112),Z7157,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3393⟩,⟨⟨Z980,Z5738,Z980,Z980⟩,⟨(R (R Z1897 u5 5) u33 33),Z6740,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2615 113),Z7496,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3661⟩⟩,⟨⟨⟨Z286,Z4816,Z286,Z286⟩,⟨(R u9 Z1260 9),Z6012,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u9 Z2090 9),Z6937,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2988,(R Z7703 u89 89),Z2988,Z2988⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5253,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1547 96),Z6348,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2280 112),Z7085,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3184,Z7801,Z3184,Z3184⟩⟩,⟨⟨Z738,Z5557,Z738,Z738⟩,⟨Z1757,Z6576,Z1757,Z1757⟩,⟨(R u112 Z2428 112),Z7409,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3462⟩,⟨⟨Z1021,Z5785,Z1021,Z1021⟩,⟨Z1953,Z6791,Z1953,Z1953⟩,⟨(R u113 (R u85 Z2726 85) 113),Z7534,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3822,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,Z5826,Z1114,Z1114⟩,⟨Z1978,(R Z6832 u89 89),Z1978,Z1978⟩,⟨Z2781,(R (R (R Z7582 u52 52) u89 89) u116 116),Z2781,Z2781⟩⟩,⟨⟨Z331,Z4932,Z331,Z331⟩,⟨(R u75 Z1403 75),Z6110,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2167,(R (R Z6965 u52 52) u116 116),Z2167,Z2167⟩,⟨Z3043,(R Z7732 u89 89),Z3043,Z3043⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z5306,(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨(R u96 Z1602 96),Z6412,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2333,(R (R (R Z7122 u52 52) u89 89) u116 116),Z2333,Z2333⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5624,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1815 u97 97),(R (R Z6630 u52 52) u116 116),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2474 112),Z7448,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3533⟩⟩,⟨⟨⟨Z173,Z3863,Z173,Z173⟩,⟨Z1147,Z5861,Z1147,Z1147⟩,⟨Z2025,Z6853,Z2025,Z2025⟩,⟨(R u55 (R Z2810 u51 51) 55),(R (R Z7606 u52 52) u116 116),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨Z360,Z5072,Z360,Z360⟩,⟨(R u96 Z1450 96),(R (R Z6146 u52 52) u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2212 u11 11),Z7002,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3108,(R (R Z7756 u52 52) u116 116),Z3108,Z3108⟩⟩,⟨⟨Z628,Z5415,Z628,Z628⟩,⟨(R u96 Z1644 96),(R Z6502 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2350 48),Z7142,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3352⟩,⟨⟨(R Z933 u81 81),Z5701,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1865 u116 116),Z6717,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2508 113),(R (R Z7477 u52 52) u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩⟩,⟨⟨⟨Z193,Z4734,Z193,Z193⟩,⟨(R u32 Z1219 32),Z5970,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2061 112),(R (R Z6873 u52 52) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2946,(R Z7689 u89 89),Z2946,Z2946⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5186,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u85 Z1507 85),Z6310,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2249 48),(R (R Z7026 u52 52) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3153,(R (R Z7782 u52 52) u116 116),Z3153,Z3153⟩⟩,⟨⟨Z680,Z5507,Z680,Z680⟩,⟨Z1723,(R (R Z6546 u52 52) u116 116),Z1723,Z1723⟩,⟨(R u112 Z2388 112),(R (R Z7162 u52 52) u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3401⟩,⟨⟨(R Z986 u81 81),Z5744,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6745,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2681,(R Z7513 u89 89),Z2681,Z2681⟩,Z3668⟩⟩,⟨⟨⟨Z292,Z4859,Z292,Z292⟩,⟨Z1312,Z6042,Z1312,Z1312⟩,⟨Z2112,Z6941,Z2112,Z2112⟩,⟨Z2994,(R Z7707 u89 89),Z2994,Z2994⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5266,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1557 96),(R Z6360 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,(R (R Z7089 u52 52) u116 116),Z2295,Z2295⟩,⟨Z3207,(R (R Z7806 u52 52) u116 116),Z3207,Z3207⟩⟩,⟨⟨Z748,Z5564,Z748,Z748⟩,⟨(R Z1762 u97 97),Z6594,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2432 112),Z7414,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3488⟩,⟨⟨Z1036,Z5791,Z1036,Z1036⟩,⟨Z1957,Z6797,Z1957,Z1957⟩,⟨Z2744,Z7539,Z2744,Z2744⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29977 ok29977)
